#!/usr/bin/env python3
"""Parse a Lean file into top-level declarations (shared by the check tools).

Each declaration: kind (theorem/lemma/def/...), name, docstring, labels (book labels
`lNN:kind:slug` found in the docstring, with their "(part: ...)" qualifier), binders
text, type (statement) text, body, start line. No Lean is run; this is text parsing
of the house style (docstring, then the declaration, `:=` ending the statement).
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:noncomputable )?"
    r"(theorem|lemma|def|abbrev|structure|instance|example|axiom|opaque)\b\s*([^\s:({\[]*)",
    re.M)
LABEL_RE = re.compile(r"`?(l\d\d:[a-z]+:[A-Za-z0-9-]+(?::[A-Za-z0-9-]+)*)`?")


def _part_after(doc: str, pos: int) -> str:
    """Balanced "(part: ...)" qualifier starting at doc[pos:] (after optional spaces)."""
    rest = doc[pos:]
    stripped = rest.lstrip()
    if not stripped.startswith("(part:"):
        return ""
    off = len(rest) - len(stripped)
    depth = 0
    for i, c in enumerate(stripped):
        depth += c == "("
        depth -= c == ")"
        if depth == 0:
            return stripped[: i + 1]
    return stripped


def leading_labels(doc: str) -> list[tuple[str, str]]:
    """The labels a docstring *starts* with: `` `l13:thm:x` (part: …); `l13:thm:y` … ``
    (or "prose after `l13:def:x`" for a claim stated in the prose after a definition).
    Labels cited later in the docstring are references, not the declaration's labels."""
    out, pos = [], 0
    m0 = re.match(r"\s*prose after\s+", doc)
    if m0:
        pos = m0.end()
    while True:
        lm = re.compile(r"\s*`?(l\d\d:[a-z]+:[A-Za-z0-9-]+(?::[A-Za-z0-9-]+)*)`?").match(doc, pos)
        if not lm:
            return out
        part = _part_after(doc, lm.end())
        out.append((lm.group(1), part))
        pos = lm.end()
        if part:
            pos = doc.index(part, pos) + len(part)
        sep = re.compile(r"\s*(?:;|,|and)\s*").match(doc, pos)
        if not sep:
            return out
        pos = sep.end()


@dataclass
class Decl:
    kind: str
    name: str
    line: int
    doc: str
    header: str           # everything from the keyword to the top-level `:=`
    binders: str
    type: str
    body: str
    labels: list[tuple[str, str]] = field(default_factory=list)  # (label, part)

    @property
    def primary_label(self) -> str | None:
        return self.labels[0][0] if self.labels else None


def _split_header(header: str) -> tuple[str, str]:
    """Split `name binders : type` at the first top-level colon after the binders."""
    depth = 0
    for i, c in enumerate(header):
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == ":" and depth == 0 and header[i:i + 2] != ":=":
            return header[:i], header[i + 1:]
    return header, ""


def _top_level_assign(text: str, start: int) -> int:
    """Position of the `:=` that ends the statement. A `let`/`have` inside the statement
    owns the next top-level `:=` (`let A : T := e` is part of the statement)."""
    depth, i, owed = 0, start, 0
    while i < len(text):
        c = text[i]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and re.match(r"(?<![\w.'])(?:let|have)\b", text[i:i + 5]) and \
                (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'")):
            owed += 1
        elif c == ":" and text[i:i + 2] == ":=" and depth == 0:
            if owed:
                owed -= 1
                i += 2
                continue
            return i
        elif text.startswith("\n\n", i) and depth == 0 and text[i + 2: i + 3] not in " \t":
            return -1
        i += 1
    return -1


def strip_comments(text: str) -> str:
    text = re.sub(r"/-(?!-|!).*?-/", "", text, flags=re.S)   # block comments (not docs)
    return re.sub(r"--[^\n]*", "", text)


def parse(path: Path | str) -> list[Decl]:
    text = Path(path).read_text(encoding="utf-8")
    out: list[Decl] = []
    # docstrings and block comments: a line inside one that starts with `theorem` (a sentence
    # wrapped after "Chetaev's") is prose, not a declaration
    spans = [(c.start(), c.end()) for c in re.finditer(r"/-.*?-/", text, flags=re.S)]
    for m in DECL_RE.finditer(text):
        if any(a < m.start() < b for a, b in spans):
            continue
        kind, name = m.group(1), m.group(2)
        # docstring immediately before
        before = text[:m.start()].rstrip()
        doc = ""
        if before.endswith("-/"):
            j = before.rfind("/--")
            k = before.rfind("-/", 0, len(before) - 2)
            if j >= 0 and j > k:
                doc = before[j + 3:-2].strip()
        eq = _top_level_assign(text, m.end())
        header = text[m.start():eq] if eq >= 0 else text[m.start():text.find("\n\n", m.start())]
        hdr_wo_kw = header[m.end() - m.start():]
        binders, typ = _split_header(hdr_wo_kw)
        end = text.find("\n\n", eq if eq >= 0 else m.end())
        body = text[eq + 2:end].strip() if eq >= 0 else ""
        labels = leading_labels(doc)
        out.append(Decl(kind, name, text.count("\n", 0, m.start()) + 1, doc, header.strip(),
                        " ".join(binders.split()), " ".join(strip_comments(typ).split()),
                        body, labels))
    return out


def binder_list(binders: str) -> list[tuple[str, str, str]]:
    """[(bracket, names, type)] for `(a b : T) {c : U} [inst]`."""
    out, i = [], 0
    while i < len(binders):
        c = binders[i]
        if c in "({[⦃":
            close = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[c]
            depth, j = 0, i
            while j < len(binders):
                if binders[j] in "({[⦃":
                    depth += 1
                elif binders[j] in ")}]⦄":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            inner = binders[i + 1:j]
            if ":" in inner and c != "[":
                names, typ = inner.split(":", 1)
                out.append((c, names.strip(), typ.strip()))
            else:
                out.append((c, "", inner.strip()))
            i = j + 1
        else:
            i += 1
    return out


if __name__ == "__main__":
    import sys
    for d in parse(sys.argv[1]):
        print(d.kind, d.name, d.line, d.labels, "|", d.type[:80])

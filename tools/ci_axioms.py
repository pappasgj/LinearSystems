#!/usr/bin/env python3
"""Axiom gate (standard library only; used by CI).

    python3 tools/ci_axioms.py [--json OUT]      (default OUT: .lake/axioms.json)

For every theorem and lemma of the library `LinearSystems/**/*.lean` and of the book layer
`LinearSystemsBook/Ch*.lean`, runs `#print axioms` through `lake env lean` and classifies it:
  proved       only the standard axioms propext, Classical.choice, Quot.sound (or none);
  sorry        depends on sorryAx;
  nonstandard  depends on any other axiom.
Exit status 1 unless every theorem is proved. Run `lake build` first. Results are written as
JSON (by default to .lake/axioms.json, where tools/status.py and tools/library_status.py read
them).
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_decls as LD   # noqa: E402  (stdlib only)

ROOT = Path(__file__).resolve().parent.parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def module_of(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def mask_comments(text: str) -> str:
    """`text` with every comment (`-- …`, and `/- … -/` blocks, nested, including doc comments
    `/-- … -/` and `/-! … -/`) and every string literal replaced by spaces. Newlines are kept,
    so line numbers do not change. Only code is left to match `namespace`/`end` against."""
    out, i, n, depth = list(text), 0, len(text), 0
    def blank(a: int, b: int) -> None:
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "
    while i < n:
        if depth:
            if text.startswith("/-", i):
                depth += 1; blank(i, i + 2); i += 2
            elif text.startswith("-/", i):
                depth -= 1; blank(i, i + 2); i += 2
            else:
                blank(i, i + 1); i += 1
        elif text.startswith("/-", i):
            depth = 1; blank(i, i + 2); i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            blank(i, j); i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            blank(i, min(j + 1, n)); i = j + 1
        elif text[i] == "'" and i + 2 < n and (text[i + 2] == "'" or text[i + 1] == "\\"):
            j = text.find("'", i + 2)           # char literal 'x' or '\n' (not a primed name)
            j = n if j < 0 else j
            blank(i, j + 1); i = j + 1
        else:
            i += 1
    return "".join(out)


def full_names(path: Path) -> list[str]:
    """Fully qualified names of the theorems/lemmas of `path`. `namespace`/`end` are read from
    the code only: a comment or doc-comment line starting with "namespace" is not one."""
    text = mask_comments(path.read_text(encoding="utf-8"))
    ns_at: list[tuple[int, str]] = []
    stack: list[str] = []
    for i, line in enumerate(text.splitlines(), 1):
        m = re.match(r"^namespace\s+(\S+)", line)
        if m:
            stack.append(m.group(1))
        elif re.match(r"^end\s+(\S+)", line) and stack and line.split()[1] == stack[-1]:
            stack.pop()
        ns_at.append((i, ".".join(stack)))
    out = []
    for d in LD.parse(path):
        if d.kind in ("theorem", "lemma") and d.name:
            ns = ns_at[d.line - 1][1]
            out.append(f"{ns}.{d.name}" if ns else d.name)
    return out


def book_results(path: Path) -> set[str]:
    """The theorems of `path` whose docstring starts with a book label (`full_names` order)."""
    decls = [d for d in LD.parse(path) if d.kind in ("theorem", "lemma") and d.name]
    return {n for n, d in zip(full_names(path), decls) if d.labels}


def failing(res: dict[str, dict]) -> list[str]:
    """Keys of the results that fail the gate: every theorem must be proved."""
    return [n for n, r in res.items() if r["status"] != "proved"]


def run(files: list[Path]) -> dict[str, dict]:
    res: dict[str, dict] = {}
    for f in files:
        names = full_names(f)
        labeled = book_results(f)
        if not names:
            continue
        src = f"import {module_of(f)}\n" + "".join(f"#print axioms {n}\n" for n in names)
        with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT / ".lake", delete=False) as t:
            t.write(src)
        try:
            p = subprocess.run(["lake", "env", "lean", t.name], cwd=ROOT, capture_output=True, text=True,
                               timeout=1800)
        finally:
            Path(t.name).unlink(missing_ok=True)
        out = p.stdout + p.stderr
        # Each answer: "'X' depends on axioms: [a, b]" or "'X' does not depend on any axioms"
        for n in names:
            m = re.search(rf"'{re.escape(n)}' depends on axioms: \[([^\]]*)\]", out)
            if m:
                ax = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
            elif re.search(rf"'{re.escape(n)}' does not depend on any axioms", out):
                ax = []
            else:
                res[f"{f.relative_to(ROOT)}:{n}"] = {"file": str(f.relative_to(ROOT)), "name": n,
                                                    "status": "error", "axioms": [], "detail": out[-400:]}
                continue
            st = "sorry" if "sorryAx" in ax else ("nonstandard" if set(ax) - STANDARD else "proved")
            res[f"{f.relative_to(ROOT)}:{n}"] = {"file": str(f.relative_to(ROOT)), "name": n, "status": st,
                                                "axioms": ax, "book_result": n in labeled}
    return res


def main(argv: list[str]) -> int:
    files = sorted((ROOT / "LinearSystemsBook").glob("Ch*.lean"))
    files += sorted((ROOT / "LinearSystems").rglob("*.lean"))
    res = run(files)
    out = Path(argv[argv.index("--json") + 1]) if "--json" in argv else ROOT / ".lake" / "axioms.json"
    out.write_text(json.dumps(res, indent=1) + "\n")
    bad = failing(res)
    for n, r in res.items():
        print(f"{r['status']:12s} {n}  [{', '.join(r['axioms'])}]")
    print(f"{len(res)} theorems; {len(bad)} failing")
    for n in bad:
        print("FAIL", n, res[n]["status"], res[n].get("detail", "")[:300])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

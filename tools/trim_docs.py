#!/usr/bin/env python3
"""Trim a doc-gen4 output directory to this project's own pages.

doc-gen4 documents every imported module, Mathlib included (over 1 GB). This script keeps the
pages of the LinearSystems and LinearSystemsBook modules and doc-gen4's own files (index, style,
scripts, search, navbar), and deletes the pages of the dependencies (Mathlib, Batteries, Aesop,
Init, Lean, Std, ...). Every link into a deleted page is rewritten to the same path in the official
Mathlib documentation, which hosts all of those modules; a link to a page doc-gen4 never generated
(a Mathlib docstring naming a test file, e.g. `MathlibTest/...`) goes to that source file on
GitHub at the Mathlib revision pinned in lake-manifest.json. The navbar and the search index are
trimmed to this project's modules and declarations, so search returns no dead entries.

Usage:
    python3 tools/trim_docs.py DOC_DIR            # trim in place (run from the repository root)
    python3 tools/trim_docs.py DOC_DIR --check    # verify: every local link resolves

The output depends only on the input, so CI can run it after `lake build ...:docs`.
"""

import argparse
import json
import posixpath
import re
import shutil
import sys
from pathlib import Path

OURS = ("LinearSystems", "LinearSystemsBook")
UPSTREAM = "https://leanprover-community.github.io/mathlib4_docs/"
SOURCE = "https://github.com/leanprover-community/mathlib4/blob/{rev}/{path}"
DATA = "declarations/declaration-data.bmp"

ATTR = re.compile(r'\b(href|src|data-path)="([^"]*)"')


def is_local(url: str) -> bool:
    return not (url == "" or url.startswith(("#", "/", "data:", "mailto:", "javascript:"))
                or re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", url))


def resolve(page: str, url: str) -> tuple[str, str]:
    """The doc-root-relative path of `url` on `page`, and its fragment (with `#`, or '')."""
    path, _, frag = url.partition("#")
    full = posixpath.normpath(posixpath.join(posixpath.dirname(page), path)) if path else page
    if path.endswith("/") and full != ".":
        full += "/"
    return full, ("#" + frag if _ else "")


def root_of(path: str) -> str:
    first = path.split("/", 1)[0]
    return first[:-5] if first.endswith(".html") else first


def dependency_roots(doc: Path, data: dict) -> list[str]:
    roots = {m.split(".", 1)[0] for m in data["modules"]}
    return sorted(r for r in roots if r not in OURS
                  and ((doc / r).is_dir() or (doc / f"{r}.html").is_file()))


def trim_navbar(html: str, dropped: set[str]) -> str:
    """Remove the module-list entries (top-level `<details>` blocks and plain links) of the
    dropped roots."""
    out, i = [], 0
    entry = re.compile(r'<details class="nav_sect" data-path="\./([^"/]+)\.html">'
                       r'|<div class="nav_link"><a href="\./([^"/]+)\.html">[^<]*</a></div>')
    tag = re.compile(r"<details\b|</details>")
    while True:
        m = entry.search(html, i)
        if not m:
            out.append(html[i:])
            return "".join(out)
        name = m.group(1) or m.group(2)
        if name not in dropped:
            out.append(html[i:m.end()])
            i = m.end()
            continue
        out.append(html[i:m.start()])
        if m.group(2):  # a plain link
            i = m.end()
            continue
        depth, j = 1, m.end()
        while depth:
            t = tag.search(html, j)
            depth += 1 if t.group(0) == "<details" else -1
            j = t.end()
        i = j


def trim_data(data: dict) -> dict:
    def ours(link: str) -> bool:
        return root_of(link.removeprefix("./")) in OURS

    decls = {k: v for k, v in data["declarations"].items() if ours(v["docLink"])}

    def insts(table: dict) -> dict:
        return {k: [x for x in v if x in decls] for k, v in table.items() if k in decls}

    modules = {k: {**v, "importedBy": [x for x in v["importedBy"] if root_of(x) in OURS]}
               for k, v in data["modules"].items() if root_of(k) in OURS}
    return {**data, "declarations": decls, "instances": insts(data["instances"]),
            "instancesFor": insts(data["instancesFor"]), "modules": modules}


def mathlib_rev(manifest: Path) -> str:
    pkgs = json.loads(manifest.read_text(encoding="utf-8"))["packages"]
    return next(p["rev"] for p in pkgs if p["name"] == "mathlib")


def trim(doc: Path, manifest: Path) -> None:
    rev = mathlib_rev(manifest)
    data = json.loads((doc / DATA).read_text(encoding="utf-8"))
    dropped = dependency_roots(doc, data)
    for r in dropped:
        shutil.rmtree(doc / r, ignore_errors=True)
        (doc / f"{r}.html").unlink(missing_ok=True)
    gone = set(dropped)

    def rewrite(page: str, text: str) -> str:
        def sub(m: re.Match) -> str:
            attr, url = m.group(1), m.group(2)
            if not is_local(url):
                return m.group(0)
            path, frag = resolve(page, url)
            if root_of(path) in gone:
                return f'{attr}="{UPSTREAM}{path}{frag}"'
            if (attr == "href" and root_of(path) not in OURS and path.endswith(".html")
                    and not (doc / path).exists()):
                return f'{attr}="{SOURCE.format(rev=rev, path=path[:-5] + ".lean")}"'
            return m.group(0)
        return ATTR.sub(sub, text)

    for p in sorted(doc.rglob("*.html")):
        page = p.relative_to(doc).as_posix()
        text = p.read_text(encoding="utf-8")
        new = rewrite(page, trim_navbar(text, gone) if page == "navbar.html" else text)
        if new != text:
            p.write_text(new, encoding="utf-8")
    (doc / DATA).write_text(json.dumps(trim_data(data), ensure_ascii=False,
                                       separators=(",", ":")), encoding="utf-8")
    print(f"removed {len(dropped)} dependency roots: {', '.join(dropped)}")


def check(doc: Path) -> int:
    """Every local href/src resolves to a file, and every local fragment to an id on its page."""
    ids: dict[str, set[str]] = {}

    def ids_of(page: str) -> set[str]:
        if page not in ids:
            ids[page] = set(re.findall(r'\bid="([^"]*)"', (doc / page).read_text(encoding="utf-8")))
        return ids[page]

    bad, n, upstream = [], 0, set()
    for p in sorted(doc.rglob("*.html")):
        page = p.relative_to(doc).as_posix()
        for attr, url in ATTR.findall(p.read_text(encoding="utf-8")):
            if url.startswith(UPSTREAM):
                upstream.add(url)
            if not is_local(url) or attr == "data-path":  # data-path: a navbar key, not a link
                continue
            n += 1
            path, frag = resolve(page, url)
            target = "index.html" if path == "." else path + "index.html" if path.endswith("/") \
                else path
            if not (doc / target).is_file():
                bad.append(f"{page}: {attr}={url}")
            elif frag[1:] and target.endswith(".html") and frag[1:] not in ids_of(target):
                bad.append(f"{page}: {attr}={url} (no such anchor)")
    data = json.loads((doc / DATA).read_text(encoding="utf-8"))
    for name, d in data["declarations"].items():
        path, frag = resolve("index.html", d["docLink"])
        if not (doc / path).is_file() or frag[1:] not in ids_of(path):
            bad.append(f"search index: {name} -> {d['docLink']}")
    for line in bad[:50]:
        print(line)
    print(f"{n} local links, {len(data['declarations'])} search entries, "
          f"{len(upstream)} distinct upstream links; {len(bad)} dead")
    return 1 if bad else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("doc", type=Path)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--manifest", type=Path, default=Path("lake-manifest.json"))
    a = ap.parse_args()
    if a.check:
        return check(a.doc)
    trim(a.doc, a.manifest)
    return 0


if __name__ == "__main__":
    sys.exit(main())

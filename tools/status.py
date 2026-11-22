#!/usr/bin/env python3
"""Write STATUS.md: a per-chapter summary over the book's labeled results (definitions
excluded), the category of each result, and one row per book-labeled theorem.

    python3 tools/status.py [--axioms .lake/axioms.json]

The labeled results of the book (label, chapter, kind, number, title) are listed in
`labels.json`. Axioms come from tools/ci_axioms.py (run it first, or this script runs it).
Categories of a labeled result:
  fully proved      every declaration carrying its label is proved (standard axioms only);
  partly proved     some are;
  stated, proofs pending  it has declarations and none is proved;
  not stated        no declaration carries its label.
Columns of the declaration table: chapter, label, declaration, file, stage, axioms, where
stage is `proved` (standard axioms only) or `stated` (proof pending).
Helper lemmas (docstring starting "Helper") are counted, not listed.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_decls as LD   # noqa: E402
import ci_axioms as CA    # noqa: E402

ROOT = Path(__file__).resolve().parent.parent

CATEGORIES = ["fully proved", "partly proved", "stated, proofs pending", "not stated"]


def labels() -> list[dict]:
    """The labeled results of the book, in book order (`labels.json`)."""
    return json.loads((ROOT / "labels.json").read_text(encoding="utf-8"))


def category(decls: list[dict]) -> str:
    """Category of one labeled result, from the declarations carrying its label."""
    if not decls:
        return "not stated"
    n_proved = sum(d["proved"] for d in decls)
    if n_proved == len(decls):
        return "fully proved"
    return "partly proved" if n_proved else "stated, proofs pending"


def load_axioms(argv: list[str]) -> dict:
    """The axiom-gate results (`--axioms PATH`, default .lake/axioms.json; run if missing)."""
    ax_path = Path(argv[argv.index("--axioms") + 1]) if "--axioms" in argv else ROOT / ".lake" / "axioms.json"
    if not ax_path.exists():
        subprocess.run([sys.executable, str(ROOT / "tools" / "ci_axioms.py"), "--json", str(ax_path)],
                       cwd=ROOT, check=False)
    return json.loads(ax_path.read_text()) if ax_path.exists() else {}


def collect(axioms: dict) -> tuple[list[tuple], int, dict[str, list[dict]]]:
    """(declaration rows, helper count, declarations per book label)."""
    rows, helpers = [], 0
    by_label: dict[str, list[dict]] = {}
    for f in sorted((ROOT / "LinearSystemsBook").glob("Ch*.lean")):
        names = dict(zip([d.name for d in LD.parse(f) if d.kind in ("theorem", "lemma") and d.name],
                         CA.full_names(f)))
        ch = f.stem[2:4]
        for d in LD.parse(f):
            if d.kind not in ("theorem", "lemma"):
                continue
            if not d.labels:
                helpers += 1
                continue
            full = names.get(d.name, d.name)
            a = axioms.get(f"{f.relative_to(ROOT)}:{full}", {})
            proved = a.get("status") == "proved"
            for l, _ in d.labels:
                by_label.setdefault(l, []).append({"name": d.name, "proved": proved})
            lab = "; ".join(l + (f" {p}" if p else "") for l, p in d.labels)
            ax = ", ".join(a.get("axioms", [])) if a else "(not run)"
            rows.append((ch, lab, f"`{d.name}`", str(f.relative_to(ROOT)),
                         "proved" if proved else "stated", ax))
    return rows, helpers, by_label


def summary(by_label: dict[str, list[dict]]) -> list[str]:
    """Per-chapter summary, then one row per labeled result."""
    L = ["## Summary by chapter", "",
         "Over the labeled results of each chapter (`labels.json`), definitions excluded. A result",
         "counts as *fully proved* when every declaration carrying its label is proved (standard",
         "axioms only), *partly proved* when some are, and *stated, proofs pending* when it has",
         "declarations and none is proved.", ""]
    L += ["| Ch | Results | " + " | ".join(c[0].upper() + c[1:] for c in CATEGORIES) + " |",
          "|" + "---|" * (len(CATEGORIES) + 2)]
    items = labels()
    details = []
    total = {c: 0 for c in CATEGORIES}
    for ch in sorted({it["chapter"] for it in items}):
        cnt = {c: 0 for c in CATEGORIES}
        mine = [it for it in items if it["chapter"] == ch]
        for it in mine:
            decls = by_label.get(it["label"], [])
            cat = category(decls)
            cnt[cat] += 1
            details.append((ch, it["label"], f"{it['kind'].capitalize()} {it['number']}", it["title"], cat,
                            f"{sum(d['proved'] for d in decls)}/{len(decls)}"))
        tot = len(mine)
        L.append(f"| {ch} | {tot} | " + " | ".join(f"{cnt[c]} ({100 * cnt[c] / tot:.0f}%)" for c in CATEGORIES) + " |")
        for c in CATEGORIES:
            total[c] += cnt[c]
    n = len(items)
    L.append(f"| **All** | {n} | " + " | ".join(f"{total[c]} ({100 * total[c] / n:.0f}%)" for c in CATEGORIES)
             + " |")
    L += ["", "### Results by label", "",
          "| Ch | Label | Book | Title | Category | Proved / declarations |", "|---|---|---|---|---|---|"]
    L += [f"| {ch} | {lab} | {num} | {title} | {cat} | {pd} |" for ch, lab, num, title, cat, pd in details]
    return L + [""]


def main(argv: list[str]) -> int:
    rows, helpers, by_label = collect(load_axioms(argv))
    L = ["# Status", "", "Generated by `tools/status.py`; axioms by `tools/ci_axioms.py`. Do not edit by hand.",
         "CI regenerates it and fails if the committed copy is out of date.", ""]
    L += summary(by_label)
    L += ["## Declarations", "",
          "| Ch | Label | Declaration | File | Stage | Axioms |", "|---|---|---|---|---|---|"]
    L += [f"| {' | '.join(r)} |" for r in rows]
    L += ["", f"{len(rows)} labeled theorems; {helpers} helper lemmas not listed.", ""]
    (ROOT / "STATUS.md").write_text("\n".join(L), encoding="utf-8")
    print(f"STATUS.md: {len(rows)} rows")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

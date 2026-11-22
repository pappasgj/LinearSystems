# Contributing to LinearSystems

Thank you for your interest. LinearSystems is meant to grow into a shared, machine-checked foundation
for control theory, and contributions of every size help.

## Reporting a problem

The most valuable report is a **statement that looks wrong**: a Lean statement that does not say what
the mathematics says, a missing hypothesis, a quantifier in the wrong place, or a result that holds for
a trivial reason. Proofs are checked by Lean; statements are checked by people, so this is where a
careful reader helps most. Open an issue with the **Statement looks wrong** template, and name the
declaration and, if it formalizes the book, its label (for example `l13:thm:kalman`).

Build failures, confusing names and inconvenient interfaces are welcome too, with the **Bug** template.

## Proposing a new result

New results beyond the book, such as transfer functions, H₂ and H∞ norms, linear matrix inequalities,
or nonlinear stability, are welcome. Open an issue with the **New result** template first, with the
statement in mathematical notation and, if you have one, a draft Lean statement, so the statement can
be discussed before work on the proof begins.

## Pull requests

A pull request is accepted when:

- `lake build` succeeds with no `sorry` and no new warnings;
- `python3 tools/ci_axioms.py` passes: every theorem uses only Lean's standard axioms;
- new definitions and theorems follow Mathlib's
  [naming conventions](https://leanprover-community.github.io/contribute/naming.html) and have
  docstrings; modeling choices are recorded with `DECISION:` in the docstring;
- new material goes in the `LinearSystems/` module for its topic (see [`LIBRARY.md`](LIBRARY.md)), and
  nothing in `LinearSystems/` imports the book layer or the tutorial.

Proofs do not need to be short or elegant to be accepted; a proof that compiles and passes the axiom
check is correct.

**The book layer is fixed.** Statements in `LinearSystemsBook/` are the reviewed statements of the
book's results and are not changed by pull requests; their proofs may be improved. If you believe one
of them is wrong, please open an issue instead.

## General results for Mathlib

Results that are not specific to control, such as facts about the matrix exponential or the Jordan
form, belong in Mathlib, where every Lean user benefits from them. Contributions that move such results
upstream are especially welcome.

## Questions

For questions about Lean and Mathlib, the [Lean Zulip chat](https://leanprover.zulipchat.com) is the
best place to ask.

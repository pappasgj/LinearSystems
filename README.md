# LinearSystems: archive of the original formalization

[![CI](https://github.com/pappasgj/LinearSystems/actions/workflows/ci.yml/badge.svg)](https://github.com/pappasgj/LinearSystems/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)

> [!IMPORTANT]
> **Please use [ControlLib](https://anandgokhale.github.io/ControlLib/).**
> The theory in this repository is now part of ControlLib 1.0, an open Lean library for control theory by
> Anand Gokhale, George J. Pappas and Francesco Bullo. This repository is no longer developed. It is kept
> for the worked examples of the book, which are not in ControlLib.
>
> **ControlLib:** [website](https://anandgokhale.github.io/ControlLib/) ·
> [blueprint](https://anandgokhale.github.io/ControlLib/blueprint/) ·
> [source code, version 1.0](https://github.com/AnandGokhale/ControlLib/tree/v1.0) ·
> [how to use it](https://georgejpappas.org/book/#/lean)
>
> **The book:** [book page](https://georgejpappas.org/book/) ·
> [overview of the book in Lean](https://georgejpappas.org/book/#/overview) ·
> [all results, side by side with their Lean code](https://georgejpappas.org/book/#/library)

## What this is

LinearSystems 1.0.0 is the original [Lean 4](https://lean-lang.org) formalization of the graduate textbook
*Linear Systems Theory: From Linear Algebra to the Kalman Filter* (G. J. Pappas, Pella Press, 2027), on top
of [Mathlib](https://github.com/leanprover-community/mathlib4). All 667 labeled results of its 26 chapters
(364 theorems, propositions, lemmas and corollaries, and 303 worked examples) are stated and proved, using
only Lean's standard axioms.

The theory was incorporated in ControlLib 1.0 with some adaptations, so names and some definitions differ
between the two libraries. The worked examples use the names of this one.

## To build your own results

Use ControlLib. In your project's `lakefile.toml`:

```toml
[[require]]
name = "ControlLib"
git = "https://github.com/AnandGokhale/ControlLib"
rev = "v1.0"
```

The steps are at [georgejpappas.org/book](https://georgejpappas.org/book/#/lean). To find the ControlLib name
of a result of the book, look it up in [Book results in Lean](https://georgejpappas.org/book/#/library).

## To work with the examples

The examples are in [`LinearSystemsBook/`](LinearSystemsBook), one file per chapter, together with the other
results of the chapter. Each one carries the book's label in its docstring; for example, the cart on a line,
Example 13.1, is `l13:ex:cart` in [`Ch13.lean`](LinearSystemsBook/Ch13.lean). They can also be read, beside
the text of the book, in [Book results in Lean](https://georgejpappas.org/book/#/library).

To run them, [install Lean](https://lean-lang.org/install/) and then:

```bash
git clone --branch v1.0.0 https://github.com/pappasgj/LinearSystems
cd LinearSystems
lake exe cache get     # precompiled Mathlib
lake build             # builds and checks every proof
```

A successful build has checked every proof. Two scripts, which need only Python 3, check the rest of the
claim:

```bash
python3 tools/ci_axioms.py      # every theorem uses only Lean's three standard axioms, and no sorry
python3 tools/status.py         # rebuilds STATUS.md, one row per labeled result
```

## What is in the repository

| | |
|---|---|
| [`LinearSystemsBook/`](LinearSystemsBook) | The results and worked examples of the book, one file per chapter. |
| [`LinearSystems/`](LinearSystems) | The library they rest on, now superseded by ControlLib. Guide: [`LIBRARY.md`](LIBRARY.md). |
| [`LinearSystemsTutorial/`](LinearSystemsTutorial) | A tutorial, written for this library's names. |
| [`STATUS.md`](STATUS.md), [`LIBRARY-STATUS.md`](LIBRARY-STATUS.md) | Status of every labeled result, and of every library module. |
| [`DICTIONARY.md`](DICTIONARY.md) | Each concept of the book and the Lean definition that represents it here. |
| [`tools/`](tools) | The checking scripts. |

Where the book leaves a modeling choice open, the choice is recorded in the docstring as a `DECISION`.
Built with Lean `v4.36.0` and Mathlib at commit `fc4f59e`.

## Citing

Please cite ControlLib and the book:

```bibtex
@misc{AG-GJP-FB:26-ControlLib,
  author       = {Anand Gokhale and George J. Pappas and Francesco Bullo},
  title        = {{ControlLib}: A Formal Library for Control Theory in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/AnandGokhale/ControlLib}},
  note         = {Version 1.0.0}
}

@book{pappas2027linear,
  author    = {George J. Pappas},
  title     = {Linear Systems Theory: From Linear Algebra to the Kalman Filter},
  publisher = {Pella Press},
  year      = {2027},
  isbn      = {979-8-9984760-0-6}
}
```

## Contributions and contact

Please send new results, corrections and questions about the library to
[ControlLib](https://github.com/AnandGokhale/ControlLib). For the worked examples, write to George J. Pappas,
University of Pennsylvania, [pappasg@engineering.upenn.edu](mailto:pappasg@engineering.upenn.edu).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).

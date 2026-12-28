# LinearSystems

**A Lean 4 library for linear systems theory, machine-checked from linear algebra to the Kalman filter.**

[![CI](https://github.com/pappasgj/LinearSystems/actions/workflows/ci.yml/badge.svg)](https://github.com/pappasgj/LinearSystems/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue)](LICENSE)
<!-- DOI badge: add on release, e.g. [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.XXXXXXX.svg)](https://doi.org/10.5281/zenodo.XXXXXXX) -->

> [!NOTE]
> **The theory in this library is now part of [ControlLib](https://anandgokhale.github.io/ControlLib/)**,
> an open Lean library for control theory by Anand Gokhale, George J. Pappas and Francesco Bullo. It was
> incorporated in ControlLib 1.0 with some adaptations, so names and some definitions differ.
> **For new work, please build on ControlLib.**
>
> **ControlLib:** [website](https://anandgokhale.github.io/ControlLib/) ·
> [blueprint](https://anandgokhale.github.io/ControlLib/blueprint/) ·
> [source code, version 1.0](https://github.com/AnandGokhale/ControlLib/tree/v1.0) ·
> [how to use it](https://georgejpappas.org/book/#/lean)
>
> **The book:** [book page](https://georgejpappas.org/book/) ·
> [overview of the book in Lean](https://georgejpappas.org/book/#/overview) ·
> [all results, side by side with their Lean code](https://georgejpappas.org/book/#/library)
>
> This repository is the original formalization of the book, and the home of its 303 worked examples, which
> are not in ControlLib. The book pages above show ControlLib's code for the definitions and results, and the
> code here for the examples.

LinearSystems formalizes state-space theory for control in [Lean 4](https://lean-lang.org), on top of
[Mathlib](https://github.com/leanprover-community/mathlib4): state-space models and their responses,
stability, controllability and observability, the Kalman decomposition, realization and model
reduction, state feedback and observers, output regulation, linear–quadratic optimal control, and
estimation through the Kalman filter and linear–quadratic–Gaussian control.

Its scope is set by the graduate textbook *Linear Systems Theory: From Linear Algebra to the Kalman
Filter* (G. J. Pappas, Pella Press, 2027). **All 667 labeled results of its 26 chapters**
(theorems, propositions, lemmas, corollaries and worked examples) are stated in Lean and proved, using
only Lean's standard axioms. Each Lean statement was reviewed against the book by its author.

The library stands on its own: it is organized by topic and named by Mathlib's conventions, and it can
be used without the book. The book comes out on January 1, 2027. At
[georgejpappas.org/book](https://www.georgejpappas.org/book/), every result also has a page
showing the book's statement beside its Lean statement.

## A first look

The cart on a line, `ẋ₁ = x₂`, `ẋ₂ = u`, is controllable, and the Kalman rank test proves it:

```lean
import LinearSystems
open Matrix LinearSystems

def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

-- The Kalman rank test (Theorem 13.6 of the book), for any horizon T > 0
example {T : ℝ} (hT : 0 < T) : ControllableOn A B T ↔ (ctrbMatrix A B).rank = 2 :=
  controllableOn_iff_rank_ctrb A B hT

-- With one input it is a determinant test, and Lean computes the determinant
theorem cart_controllable {T : ℝ} (hT : 0 < T) : ControllableOn A B T := by
  rw [controllableOn_iff_det_ctrb A B hT]
  simp [ctrbMatrix, A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
```

The full walk-through, from the model to minimum-energy control and observability, is
[`LinearSystemsTutorial/GettingStarted.lean`](LinearSystemsTutorial/GettingStarted.lean); every line of
it is compiled by CI.

## Installation

**1. Install Lean.** Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager, and
the Lean 4 extension for [Visual Studio Code](https://code.visualstudio.com). See
[Lean's installation guide](https://lean-lang.org/install/).

**2a. Use LinearSystems in your own project.** Add it to your project's `lakefile.toml`:

```toml
[[require]]
name = "LinearSystems"
git = "https://github.com/pappasgj/LinearSystems"
rev = "v1.0.0"
```

Your project must use the same Lean version: copy this repository's
[`lean-toolchain`](lean-toolchain) into it. Then fetch the dependencies, with Mathlib already compiled:

```bash
lake update
lake exe cache get
```

and write `import LinearSystems` (or a single module, such as
`import LinearSystems.Structure.Controllability`) at the top of your file.

**2b. Or download and check everything.**

```bash
git clone https://github.com/pappasgj/LinearSystems
cd LinearSystems
lake exe cache get     # precompiled Mathlib
lake build             # builds and checks every proof
```

## Checking the claims

A successful `lake build` has checked every proof. Two scripts, which need only Python 3, check the
rest of the claim:

```bash
python3 tools/ci_axioms.py      # runs #print axioms on every theorem
python3 tools/status.py         # rebuilds STATUS.md, one row per labeled result
```

The first confirms that every theorem uses no `sorry` and no axiom beyond Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`). The second regenerates [`STATUS.md`](STATUS.md); if it
is unchanged, every count in this README is confirmed. Continuous integration runs both on every
change.

## What is in the repository

| | |
|---|---|
| [`LinearSystems/`](LinearSystems) | **The library**, organized by topic: `Foundations` (matrix exponential, spectra, Jordan form, linear ODEs, singular values, probability), `Model`, `Structure`, `Stability`, `Feedback`, `OptimalControl`, `Estimation`. 51 modules, about 280 definitions and 620 theorems. Guide: [`LIBRARY.md`](LIBRARY.md). |
| [`LinearSystemsBook/`](LinearSystemsBook) | **The book layer**: one file per chapter, every labeled result of the book stated as approved, usually proved by a one-line appeal to the library. Every declaration carries the book's label (e.g. `l13:thm:kalman`) in its docstring. |
| [`LinearSystemsTutorial/`](LinearSystemsTutorial) | The getting-started tutorial. |
| [`STATUS.md`](STATUS.md), [`LIBRARY-STATUS.md`](LIBRARY-STATUS.md) | Status of every labeled result, and of every library module. |
| [`DICTIONARY.md`](DICTIONARY.md) | Each concept of the book and the one Lean definition that represents it. |
| [`tools/`](tools) | The checking scripts. |

Where the book leaves a modeling choice open (for example, the class of admissible inputs), the choice
is recorded in the docstring as a `DECISION`.

Built with Lean `v4.36.0` and Mathlib at commit `fc4f59e`.

## Citing

If you use LinearSystems, please cite it (GitHub's **Cite this repository** button gives the details
from [`CITATION.cff`](CITATION.cff)) and the book:

```bibtex
@software{linearsystems,
  author  = {George J. Pappas},
  title   = {{LinearSystems}: A {Lean} 4 Library for Linear Systems Theory},
  version = {1.0.0},
  year    = {2026},
  url     = {https://github.com/pappasgj/LinearSystems}
}

@book{pappas2027linear,
  author    = {George J. Pappas},
  title     = {Linear Systems Theory: From Linear Algebra to the Kalman Filter},
  publisher = {Pella Press},
  year      = {2027},
  isbn      = {979-8-9984760-0-6}
}
```

## Contributing

Reports of a statement that looks wrong, new results, proofs and improvements are welcome; see
[`CONTRIBUTING.md`](CONTRIBUTING.md). Questions about Lean are best asked on the
[Lean Zulip chat](https://leanprover.zulipchat.com).

## Contact

George J. Pappas, University of Pennsylvania — [pappasg@engineering.upenn.edu](mailto:pappasg@engineering.upenn.edu).
For problems with a statement or the code, please open an issue.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).

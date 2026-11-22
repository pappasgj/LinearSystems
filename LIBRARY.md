# LinearSystems: a Lean library for linear systems theory

The design of the library: its two layers, its modules, what goes in it, and the design decisions
behind it.

## Goal

Two layers in one repository:

- **`LinearSystems`, the library.** Definitions and theorems organized by topic, named and stated
  for people who have never seen the book. Free to generalize, rename and restructure.
- **`LinearSystemsBook`, the book layer.** One file per chapter. Every labeled result keeps its
  *approved statement, byte for byte*, its book label in the docstring and its current name; its
  proof is usually a one-line appeal to the library. STATUS.md and the "machine-checked" claim
  attach to this layer.

The key property: the reviewed statements stay literally valid, because the book layer's statements
do not change. The library can evolve underneath without re-review, and CI proves that the book
layer still follows from it.

## Library layout

```
LinearSystems/
  Foundations/
    Matrix.lean           ranks, kernels, block and permutation bookkeeping
    LinearMaps.lean       linearity, null space and range, rank–nullity, matrix representations (Ch. 2)
    OperatorNorm.lean     induced operator norms                                (Ch. 2)
    InnerProduct.lean     adjoints, orthogonal complements, least squares       (Ch. 3)
    SVD.lean              singular values and the singular value decomposition  (Ch. 4)
    JordanForm.lean       existence of the Jordan form                          (Ch. 4)
    MatrixFunction.lean   functions of a matrix, power series                   (Ch. 6)
    MatrixExp.lean        the matrix exponential: derivative, transpose, similarity, bounds
    Spectrum.lean         complexification, spectrum, Hurwitz and Schur matrices,
                          Rayleigh–Ritz, Lyapunov operator
    Integrals.lean        admissible inputs, energy, interval-integral lemmas
    LinearODE.lean        linear ODEs, state-transition matrix (Peano–Baker)    (Ch. 7, 8)
    ODEContinuation.lean  uniform local existence, uniqueness and continuation of
                          solutions confined to a compact set                   (Ch. 9)
    Probability.lean      random vectors, covariance, Gaussian vectors, the normal CDF (Ch. 23–26)
    Numerics.lean         certified numerics: Taylor bounds of sin and cos      (Ch. 24)
  Model/
    System.lean           systems, signals and their properties                 (Ch. 5, 6)
    LTI.lean              the LTI model (A, B, C, D), solution, output, dual    (Ch. 5, 7)
    DT.lean               discrete time: x(t+1) = Ax(t) + Bu(t) and its output  (Ch. 5)
    Linearization.lean    equilibria, Jacobians, linearization                  (Ch. 5, 9)
    PhasePortrait.lean    phase portraits of planar systems                     (Ch. 7)
    Sampled.lean          sampled-data systems                                  (Ch. 7)
    LTV.lean              time-varying systems on Φ(t, τ)                       (Ch. 8)
    LTVExamples.lean      helpers for the Ch. 8 examples                        (Ch. 8)
  Structure/
    Controllability.lean  ControllableOn, reachability operator, Gramians, Kalman rank,
                          PBH, minimum energy, discrete and time-varying versions (Ch. 13)
    Observability.lean    observability, its Gramians and matrices, reconstruction (Ch. 14)
    Duality.lean          observability ⇔ controllability of (Aᵀ, Cᵀ)          (Ch. 14)
    CanonicalForms.lean   controllable and observable companion forms           (Ch. 13, 14)
    Kalman.lean           reachable and unobservable subspaces, Kalman decomposition (Ch. 15)
    Stabilizability.lean  stabilizability, detectability, PBH tests             (Ch. 15)
    Realization.lean      Markov parameters, Hankel matrices, minimality        (Ch. 16)
    BalancedTruncation.lean Hankel singular values, balanced truncation, error bounds (Ch. 16)
  Stability/
    LyapunovSolutions.lean solutions under a Lyapunov function: trap sets,
                          convergence, exponential bound                        (Ch. 9)
    Lyapunov.lean         Lyapunov stability, Lyapunov functions and equations,
                          the indirect method                                   (Ch. 9, 10)
    LaSalle.lean          ω-limit points, LaSalle's invariance principle        (Ch. 9, 10)
    Chetaev.lean          Chetaev's instability theorem                         (Ch. 10)
    Inertia.lean          the inertia theorem (Ostrowski–Schneider)             (Ch. 10)
    LTI.lean              LTI stability: exponential and eigenvalue criteria    (Ch. 10)
    LTV.lean              stability of time-varying systems, Floquet theory     (Ch. 11)
    BIBO.lean             bounded-input bounded-output stability, L₂ gain       (Ch. 12)
  Feedback/
    StateFeedback.lean    state feedback, pole placement                        (Ch. 17)
    OutputFeedback.lean   observer-based output feedback, separation            (Ch. 18)
    OutputRegulation.lean output regulation                                     (Ch. 19)
  OptimalControl/
    Riccati.lean          Riccati equations                                     (Ch. 20–22)
    LQRFinite.lean        finite-horizon LQR                                    (Ch. 20)
    LQRInfinite.lean      infinite-horizon discrete-time LQR                    (Ch. 21)
    LQRContinuous.lean    continuous-time LQR                                   (Ch. 22)
    ScalarMatrix.lean     1 × 1 matrix arithmetic for scalar examples           (Ch. 21, 23, 25)
    LQStochastic.lean     linear–quadratic control with stochastic disturbances (Ch. 23)
    LQG.lean              linear–quadratic–Gaussian control                     (Ch. 26)
  Estimation/
    Observers.lean        observers                                             (Ch. 18)
    LinearEstimation.lean optimal linear and Gaussian estimation                (Ch. 24)
    KalmanFilter.lean     the Kalman filter                                     (Ch. 25)
```

**Layering**: a module imports only from its own layer or lower
ones,

    Foundations ← Model ← Structure ← {Stability, Feedback, OptimalControl, Estimation}

so Model never imports Structure; `dtState` lives in `Model/DT` for this rule. One exception:
`Model/LTI` imports `Structure/CanonicalForms` for the companion matrices `ccfA`, `ccfB`, `ocfC`.

Observers belong to `Estimation/`: Ch. 18 is split between `Estimation/Observers` (first half) and
`Feedback/OutputFeedback` (second half).

Chapter 1 (vector spaces) is mostly bridges between the book's definitions and Mathlib's; it stays
in the book layer. Helper lemmas that are general facts (continuity, integrability, `Fin.rev`
bookkeeping) go to `Foundations/`.

## What goes in the library

Rule:

> The library contains definitions and general results: theorems, propositions, lemmas,
> corollaries, and general facts stated inside book examples ("part: general"). Worked examples
> (specific systems, numbers, applications) stay in LinearSystemsBook, where their proofs call the
> library. Library names describe the mathematics; the book label stays in the docstring as
> provenance only.

How it is applied:

- **Applications.** There is no Applications area: worked examples and
  applications of the theory (gradient descent, heavy ball, DMD: `l05:ex:gd`, `l05:ex:heavyball`,
  `l05:ex:dmd`) live in LinearSystemsBook, with their proofs and helpers next to the examples.
- **Examples.** A result whose label is `lNN:ex:…` stays in the book layer, unless its part note
  is `(part: general)`; then that general statement is in the library.
- **Names.** Library names describe the mathematics (Mathlib conventions); the book label is
  provenance in the docstring. The book layer keeps its approved names.

## Design decisions

**D1. Pair-level API first, a system structure on top.** Control theory states results about pairs
(`(A, B)` controllable, `(A, C)` observable), and every approved statement already does. The
library keeps that as the primary API:
`LinearSystems.ControllableOn (A : Matrix n n ℝ) (B : Matrix n m ℝ) (T : ℝ) : Prop`.
On top, a thin structure for users who want one object:
```
structure LTI (n m p : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  C : Matrix (Fin p) (Fin n) ℝ
  D : Matrix (Fin p) (Fin m) ℝ
```
with `Σ.Controllable := ControllableOn Σ.A Σ.B` and so on, `Σ.dual`, and later
`Σ.transferMatrix`. No statement changes shape, and users still
get a modern interface.

**D2. Namespaces by topic, not chapter.** `LinearSystems.ControllableOn`,
`LinearSystems.gramian`, `LinearSystems.kalman_rank`, … replacing `LinearSystems.Ch13.*`. The book
layer uses `LinearSystemsBook.Ch13.*`, with the names under which its statements were reviewed.

**D3. `Fin n` for states, any finite type for inputs and outputs.** The Kalman matrix stacks
`B, AB, …, Aⁿ⁻¹B`, so the state dimension is naturally a number: states stay indexed by `Fin n`.
Inputs and outputs have no such reason: they may be indexed by any `Fintype` (`ι`, `κ`
with `[Fintype ι] [DecidableEq ι]`), so users can index inputs by actuator and outputs by sensor.
The book layer instantiates them at `Fin m`, `Fin p`, so its statements are unchanged. Generalizing
the state index is not planned.

**D4. Continuous and discrete time side by side**, same file, parallel names: `ControllableOn` /
`ControllableIn`, `gramian` / `ctrbMatrixN`, `IsHurwitz` / `IsSchur`.

**D5. Book DECISIONs become library documentation.** The input class (`MemLp u 2` on (0,T]),
"controllable" meaning for every horizon, a.e. equalities: documented once in the library module
docstring, referenced from the book layer.

**D6. One norm convention.** Euclidean quantities stay dot products (the sup-norm trap). The
`linftyOpNormedRing` instance used to define `expm` stays local to `MatrixExp.lean`.

**D7. License and documentation.** Apache 2.0, as Mathlib; API documentation built with doc-gen4.

**D8. Time-varying systems have a place from the start.** `Model/LTV.lean` is built on the
state-transition matrix Φ(t, τ) (Ch. 8: Peano–Baker, properties, forced response), with time-varying
controllability/observability Gramians in `Structure/` alongside the LTI ones. Wherever cheap, LTI
results are derived as the special case Φ(t, τ) = e^{A(t−τ)}, so the LTV chapters (8, 11, the LTV
parts of 13–14, finite-horizon LQR in 20, the Kalman filter in 24–25) extend the library instead of
adding a parallel API.

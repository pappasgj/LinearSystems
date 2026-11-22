/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Integrals
import LinearSystems.Structure.Observability
import LinearSystems.Model.LTV
import LinearSystems.Foundations.OperatorNorm
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Stability.Lyapunov
import LinearSystems.Foundations.SVD
import LinearSystems.Stability.LTV
import LinearSystems.Structure.Kalman

/-!
# Bounded-input bounded-output stability

Bounded-input bounded-output stability.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch15.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.

Inputs and outputs are indexed by any finite types `ι`, `κ` (LIBRARY.md, D3); the book
layer instantiates them at `Fin m`, `Fin p`. States stay indexed by `Fin n`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `isBIBOStable` (book l12:def:bibo for LTI systems): there is a gain `η`
such that
for every bounded input `u` on `[0, ∞)`, the zero-state response satisfies
`‖y‖_∞ ≤ η ‖u‖_∞`.
DECISION: start time `t₀ = 0` (the book: for LTI systems uniformity in `t₀` is automatic);
inputs square-integrable on every `[0, T]` (`Admissible`, the Ch. 13 input class) and bounded by
`M`; the vector norm is Mathlib's sup norm (the book: "norms are arbitrary", any fixed norm). -/
def IsBIBOStable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (D : Matrix κ ι ℝ) : Prop :=
  ∃ η : ℝ, ∀ u : ℝ → ι → ℝ, (∀ T, Admissible T u) → ∀ M : ℝ, (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
    ∀ t, 0 ≤ t → ‖forcedOutput A B C D 0 u t‖ ≤ η * M

/-- Dictionary entry `ltvImpulseResponse` (book l12:def:kernel; module `Stability/BIBO`): the
impulse response matrix `H(t, τ) = C(t)Φ(t, τ)B(τ)` of `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u`,
with `Φ` the approved `stm`. The book defines it for `t ≥ τ`; every statement uses it there. -/
noncomputable def ltvImpulseResponse (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (t τ : ℝ) : Matrix κ ι ℝ :=
  C t * stm A t τ * B τ

/-- Dictionary entry `ltvZeroStateOutput` (book l12:def:kernel, §12.2 (l08:thm:response); module
`Stability/BIBO`): the zero-state response
`y(t) = ∫_{t₀}^t H(t, τ)u(τ) dτ + D(t)u(t)` from `x(t₀) = 0`, defined by the formula (as the
approved `forcedOutput`); l12:def:kernel's "so that" is the theorem that it is
`C(t)x(t) + D(t)u(t)` for the solution `x` with `x(t₀) = 0`. Junk (integral `0`) only for a
non-integrable integrand, which piecewise continuous coefficients and inputs exclude. -/
noncomputable def ltvZeroStateOutput (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) (t₀ : ℝ) (u : ℝ → ι → ℝ) (t : ℝ) :
    κ → ℝ :=
  (∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t

/-- Dictionary entry `IsUniformBIBOGainBound` (book l12:def:bibo; module `Stability/BIBO`): `η`
is a uniform BIBO gain bound of `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` for the vector norms `Nu`
(on inputs) and `Ny` (on outputs): for every `t₀ ≥ 0` and every piecewise continuous input `u` on
`[t₀, ∞)` with `Nu(u(t)) ≤ M` for `t ≥ t₀`, the zero-state response has `Ny(y(t)) ≤ ηM` for `t ≥
t₀`. DECISION: `‖u‖_∞ ≤ M` is written as a bound `M` (equivalent to the book's `‖y‖_∞ ≤ η‖u‖_∞`, the
bound being monotone in `M`); "the gain" (the smallest `η`) is `IsLeast {η | IsUniformBIBOGainBound
…} g` and "gain at most `g`" is `IsUniformBIBOGainBound … g` (equivalent: the set of bounds is
closed and upward closed). -/
def IsUniformBIBOGainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) (Nu : (ι → ℝ) → ℝ) (Ny : (κ → ℝ) → ℝ)
    (η : ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    ∀ M : ℝ, (∀ t, t₀ ≤ t → Nu (u t) ≤ M) →
      ∀ t, t₀ ≤ t → Ny (ltvZeroStateOutput A B C D t₀ u t) ≤ η * M

/-- Dictionary entry `IsUniformlyBIBOStable` (book l12:def:bibo; module `Stability/BIBO`): the
time-varying system is uniformly bounded-input, bounded-output stable: it has a uniform BIBO gain
bound. DECISION: in Mathlib's sup norm on inputs and outputs (the book's `‖·‖_∞`; the property does
not depend on the norms). The LTI, `t₀ = 0` notion is the approved `IsBIBOStable`. -/
def IsUniformlyBIBOStable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) : Prop :=
  ∃ η : ℝ, IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η

/-- Dictionary entry `IsBIBOGainBound` (book l12:def:bibo ("the smallest such `η` is the gain"),
LTI form; module `Stability/BIBO`): `η` is a BIBO gain bound of `ẋ = Ax + Bu`, `y = Cx + Du` in the
sense of the approved `IsBIBOStable` (whose body this is, so `IsBIBOStable A B C D ↔ ∃ η,
IsBIBOGainBound A B C D η` is `Iff.rfl`). The gain of an LTI system is `IsLeast {η | IsBIBOGainBound
A B C D η}`. -/
def IsBIBOGainBound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (D : Matrix κ ι ℝ) (η : ℝ) : Prop :=
  ∀ u : ℝ → ι → ℝ, (∀ T, Admissible T u) → ∀ M : ℝ, (∀ t, 0 ≤ t → ‖u t‖ ≤ M) →
    ∀ t, 0 ≤ t → ‖forcedOutput A B C D 0 u t‖ ≤ η * M

/-- Dictionary entry `dtImpulseResponse` (book §12.4 (before l12:thm:dtbibo); module
`Stability/BIBO`): the discrete-time impulse response matrix `H(t, τ) = C(t)Φ(t, τ + 1)B(τ)`, `t >
τ`, with `Φ` the approved `dtSTM`. -/
def dtImpulseResponse (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (t τ : ℤ) : Matrix κ ι ℝ :=
  C t * dtSTM A t (τ + 1) * B τ

/-- Dictionary entry `dtZeroStateOutput` (book §12.4 (l08:thm:response); module
`Stability/BIBO`): the discrete-time zero-state response `y(t) = ∑_{τ=t₀}^{t-1} H(t, τ)u(τ) +
D(t)u(t)` (sum over `Finset.Ico t₀ t`, approved `conv-dtltv-solution`). -/
def dtZeroStateOutput (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (D : ℤ → Matrix κ ι ℝ) (t₀ : ℤ) (u : ℤ → ι → ℝ) (t : ℤ) :
    κ → ℝ :=
  (∑ τ ∈ Finset.Ico t₀ t, dtImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t

/-- Dictionary entry `IsUniformBIBOGainBoundDT` (book l12:def:bibo "with integer times" (§12.4);
module `Stability/BIBO`): `η` is a uniform BIBO gain bound of the discrete-time system, in Mathlib's
sup norm (the book's `‖·‖_∞`): for every integer `t₀ ≥ 0` and every input with `‖u(t)‖ ≤ M` for `t ≥
t₀`, the zero-state response has `‖y(t)‖ ≤ ηM` for `t ≥ t₀`. -/
def IsUniformBIBOGainBoundDT (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (D : ℤ → Matrix κ ι ℝ) (η : ℝ) : Prop :=
  ∀ t₀ : ℤ, 0 ≤ t₀ → ∀ u : ℤ → ι → ℝ, ∀ M : ℝ, (∀ t, t₀ ≤ t → ‖u t‖ ≤ M) →
    ∀ t, t₀ ≤ t → ‖dtZeroStateOutput A B C D t₀ u t‖ ≤ η * M

/-- Dictionary entry `IsUniformlyBIBOStableDT` (book l12:def:bibo with integer times,
l12:thm:dtbibo; module `Stability/BIBO`): the discrete-time system is uniformly BIBO stable. -/
def IsUniformlyBIBOStableDT (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) ι ℝ)
    (C : ℤ → Matrix κ (Fin n) ℝ) (D : ℤ → Matrix κ ι ℝ) : Prop :=
  ∃ η : ℝ, IsUniformBIBOGainBoundDT A B C D η

/-- Dictionary entry `IsISSWith` (book l12:def:iss; module `Stability/BIBO`): `ẋ = A(t)x +
B(t)u` satisfies the input-to-state bound with constants `M`, `μ`, `γ` in the vector norms `Nx`
(state) and `Nu` (input): for every `t₀ ≥ 0`, every piecewise continuous input `u` with `Nu(u(t)) ≤
U` for `t ≥ t₀` and every solution `x` on `[t₀, ∞)` (approved `IsLTVForcedSolutionOn`, any `x(t₀)`),
`Nx(x(t)) ≤ Me^{-μ(t - t₀)}Nx(x(t₀)) + γU` for `t ≥ t₀`. "`γ` is an ISS gain" is `∃ M μ, 1 ≤ M ∧ 0 <
μ ∧ IsISSWith A B Nx Nu M μ γ`. DECISION: the norms are arguments ("ISS in the `2`-norm" is `Nx = Nu
= √(v ⬝ᵥ v)`); `‖u‖_∞ ≤ U` as a bound, as in `IsUniformBIBOGainBound`. -/
def IsISSWith (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (Nx : (Fin n → ℝ) → ℝ) (Nu : (ι → ℝ) → ℝ) (M μ γ : ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    ∀ U : ℝ, (∀ t, t₀ ≤ t → Nu (u t) ≤ U) →
      ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x →
        ∀ t, t₀ ≤ t → Nx (x t) ≤ M * Real.exp (-μ * (t - t₀)) * Nx (x t₀) + γ * U

/-- Dictionary entry `IsISS` (book l12:def:iss; module `Stability/BIBO`): `ẋ = A(t)x + B(t)u` is
input-to-state stable: there are `M ≥ 1`, `μ > 0`, `γ ≥ 0` with `IsISSWith`. DECISION: in the
Euclidean norm on states and inputs (the property does not depend on the norms). -/
def IsISS (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ) : Prop :=
  ∃ M μ γ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 ≤ γ ∧
    IsISSWith A B (fun v => Real.sqrt (v ⬝ᵥ v)) (fun v => Real.sqrt (v ⬝ᵥ v)) M μ γ

/-- Dictionary entry `IsBIBS` (book l12:def:iss; module `Stability/BIBO`): `ẋ = A(t)x + B(t)u`
is bounded-input, bounded-state: there is `γ` with `‖x(t)‖ ≤ γ‖u‖_∞` for `t ≥ t₀ ≥ 0` along every
zero-state solution (`x(t₀) = 0`) under a piecewise continuous input. DECISION: Euclidean norms, as
`IsISS`. -/
def IsBIBS (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ) : Prop :=
  ∃ γ : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    ∀ U : ℝ, (∀ t, t₀ ≤ t → Real.sqrt (u t ⬝ᵥ u t) ≤ U) →
      ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = 0 →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ γ * U

/-- Dictionary entry `IsL2GainBound` (book l12:def:l2gain; module `Stability/BIBO`): `γ` is an
`L₂` gain bound of `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u`: for every `t₀ ≥ 0` and every piecewise
continuous `L₂` input on `[t₀, ∞)` (`MemLp u 2` on `(t₀, ∞)`), the zero-state response is `L₂` on
`(t₀, ∞)` and `‖y‖_{L₂} ≤ γ‖u‖_{L₂}`, with `‖v‖_{L₂} = (∫_{t₀}^∞ v ⬝ᵥ v)^{1/2}` (Euclidean, as a dot
product). DECISION: the output's `L₂` membership is part of the claim (otherwise its integral would
be the junk value `0`); inputs piecewise continuous, as every signal of the chapter; `t₀ ≥ 0`, as in
l12:def:bibo and l12:def:iss. The `L₂` gain
is `IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound …}` (nonnegative: with no inputs every `γ` is a bound). -/
def IsL2GainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) (γ : ℝ) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → ι → ℝ, IsPiecewiseContinuousOn (Set.Ici t₀) u →
    MemLp u 2 (volume.restrict (Set.Ioi t₀)) →
      MemLp (ltvZeroStateOutput A B C D t₀ u) 2 (volume.restrict (Set.Ioi t₀)) ∧
      Real.sqrt (∫ t in Set.Ioi t₀,
          ltvZeroStateOutput A B C D t₀ u t ⬝ᵥ ltvZeroStateOutput A B C D t₀ u t) ≤
        γ * Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t)

/-- Dictionary entry `IsFiniteGainL2Stable` (book l12:def:l2gain; module `Stability/BIBO`): the
system is finite-gain `L₂` stable: it has an `L₂` gain bound. -/
def IsFiniteGainL2Stable (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) ι ℝ)
    (C : ℝ → Matrix κ (Fin n) ℝ) (D : ℝ → Matrix κ ι ℝ) : Prop :=
  ∃ γ : ℝ, IsL2GainBound A B C D γ

/-- Helper (l12:pro:uesbibo): `‖M‖_∞ ≥ 0`. -/
theorem matNormInf_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ matNormInf M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Helper (l12:pro:uesbibo): `‖Mv‖_∞ ≤ ‖M‖_∞‖v‖_∞`. -/
theorem norm_mulVec_le_matNormInf {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    ‖M *ᵥ v‖ ≤ matNormInf M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (matNormInf_nonneg M) (norm_nonneg v))).2
    fun i => ?_
  rw [Real.norm_eq_abs, mulVec, dotProduct]
  calc |∑ j, M i j * v j| ≤ ∑ j, |M i j| * ‖v‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) (abs_nonneg _))
    _ = (∑ j, |M i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ matNormInf M * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i) (norm_nonneg v)

/-- Helper (l12:pro:uesbibo): `‖MN‖_∞ ≤ ‖M‖_∞‖N‖_∞`. -/
theorem matNormInf_mul_le {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) : matNormInf (M * N) ≤ matNormInf M * matNormInf N := by
  refine Real.iSup_le (fun i => ?_) (mul_nonneg (matNormInf_nonneg M) (matNormInf_nonneg N))
  calc ∑ k, |(M * N) i k| ≤ ∑ k, ∑ j, |M i j| * |N j k| :=
        Finset.sum_le_sum fun k _ => by
          rw [Matrix.mul_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    _ = ∑ j, |M i j| * ∑ k, |N j k| := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ j, |M i j| * matNormInf N := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left
          (le_ciSup (f := fun j => ∑ k, |N j k|) (Set.finite_range _).bddAbove j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * matNormInf N := by rw [Finset.sum_mul]
    _ ≤ matNormInf M * matNormInf N :=
        mul_le_mul_of_nonneg_right
          (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
          (matNormInf_nonneg N)

/-- Helper (l12:thm:iss): `‖M‖₂ ≥ 0` for rectangular `M`. -/
theorem matNorm2_nonneg_rect {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ matNorm2 M :=
  Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Helper (l12:thm:iss): `‖Mv‖₂ ≤ ‖M‖₂‖v‖₂` for rectangular `M`. -/
theorem sqrt_mulVec_le_matNorm2_rect {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ matNorm2 M * Real.sqrt (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  have h := le_ciSup (bddAbove_matNorm2_ratio M) ⟨v, hv⟩
  rwa [div_le_iff₀ (sqrt_dotProduct_self_pos hv)] at h

/-- Helper (l12:pro:uesbibo, l12:thm:iss): `∫_{t₀}^t Ke^{-μ(t - τ)} dτ ≤ K/μ`. -/
theorem integral_exp_le {K μ t₀ t : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ) (ht : t₀ ≤ t) :
    (∫ τ in t₀..t, K * Real.exp (-μ * (t - τ))) ≤ K / μ := by
  have _ := ht
  have hF : ∀ τ, HasDerivAt (fun s => K / μ * Real.exp (-μ * (t - s)))
      (K * Real.exp (-μ * (t - τ))) τ := fun τ => by
    have h1 := (((hasDerivAt_id τ).const_sub t).const_mul (-μ)).exp.const_mul (K / μ)
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ)
    ((by fun_prop : Continuous fun τ => K * Real.exp (-μ * (t - τ))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have : 0 ≤ K / μ * Real.exp (-μ * (t - t₀)) := by positivity
  linarith

/-- `l12:def:kernel` The impulse response matrix `H(t, τ) = C(t)Φ(t, τ)B(τ)` (the
`ltvImpulseResponse`), so that the zero-state response is
`y(t) = ∫_{t₀}^t H(t, τ)u(τ) dτ + D(t)u(t)`:
for piecewise continuous coefficients and input on `[t₀, ∞)` and the solution with `x(t₀) = 0`,
`C(t)x(t) + D(t)u(t)` is that integral (the `ltvZeroStateOutput`) for every `t ≥ t₀`. -/
theorem ltvZeroStateOutput_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A) (hB : IsPiecewiseContinuousOn (Set.Ici t₀) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici t₀) C) (hD : IsPiecewiseContinuousOn (Set.Ici t₀) D)
    (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (x : ℝ → Fin n → ℝ)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀) A B u x) (hx₀ : x t₀ = 0) :
    (∀ t τ, ltvImpulseResponse A B C t τ = C t * stm A t τ * B τ) ∧
    ∀ t, t₀ ≤ t → C t *ᵥ x t + D t *ᵥ u t =
      (∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t := by
  have _ := hC
  have _ := hD
  refine ⟨fun t τ => rfl, fun t ht => ?_⟩
  have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u hA hB hu t₀
    Set.self_mem_Ici 0
  dsimp only at hvc
  rw [hvc.2 x (by rwa [Set.inter_self]) hx₀ t ht ht, mulVec_zero, zero_add]
  congr 1
  have hP : IsPiecewiseContinuousOn (Set.Icc t₀ t) (fun τ => (stm A t τ, B τ, u τ)) :=
    ((isPiecewiseContinuousOn_of_continuousOn
      (stm_snd Set.ordConnected_Ici hA (Set.mem_Ici.2 ht)).1).prodMk (hB.prodMk hu)).mono
      Set.Icc_subset_Ici_self
  have hint := hP.intervalIntegrable_vec ht
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ) =>
      q.1 *ᵥ (q.2.1 *ᵥ q.2.2)) (by fun_prop)
  have h := ((Matrix.mulVecLin (C t)).toContinuousLinearMap).intervalIntegral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp [ltvImpulseResponse, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (l12:thm:smallgain): the triangle inequality for finite sums under a norm. -/
theorem IsNorm.sum_le {X ι : Type*} [AddCommGroup X] [Module ℝ X] {N : X → ℝ} (hN : IsNorm N)
    (s : Finset ι) (f : ι → X) : N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(hN.2.1 0).2 rfl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hN.2.2.2 _ _).trans (add_le_add le_rfl ih)

/-- Helper (l12:thm:smallgain): a norm of a piecewise continuous signal is bounded on every
`[a, b] ⊆ I`. -/
theorem IsNorm.exists_bound_of_pwc {k : ℕ} {N : (Fin k → ℝ) → ℝ} (hN : IsNorm N) {I : Set ℝ}
    {e : ℝ → Fin k → ℝ} (he : IsPiecewiseContinuousOn I e) {a b : ℝ} (hab : Set.Icc a b ⊆ I) :
    ∃ K, ∀ s ∈ Set.Icc a b, N (e s) ≤ K := by
  have hC : ∀ i, ∃ C, ∀ s ∈ Set.Icc a b, |e s i| ≤ C := fun i =>
    (he.comp (continuous_apply i)).exists_bound hab
  choose C hC using hC
  refine ⟨∑ i, C i * N (fun j => if i = j then 1 else 0), fun s hs => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ (e s)]
  refine (hN.sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hN.2.2.1]
  exact mul_le_mul_of_nonneg_right (hC i s hs) (hN.1 _)

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): `‖M‖_∞ ≤ b · maxᵢⱼ |mᵢⱼ|`. -/
theorem matNormInf_le_card_mul_norm {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf M ≤ b * ‖(Matrix.of.symm M)‖ := by
  refine Real.iSup_le (fun i => ?_) (by positivity)
  calc ∑ j, |M i j| ≤ ∑ _j : Fin b, ‖(Matrix.of.symm M)‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm (Matrix.of.symm M) i)
    _ = b * ‖(Matrix.of.symm M)‖ := by simp

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): `maxᵢⱼ |mᵢⱼ| ≤ ‖M‖_∞`. -/
theorem norm_le_matNormInf {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖(Matrix.of.symm M)‖ ≤ matNormInf M :=
  (pi_norm_le_iff_of_nonneg (matNormInf_nonneg M)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (matNormInf_nonneg M)).2 fun j => by
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
        (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): a norm on `p × m` matrices is bounded by a multiple of
`‖·‖_∞`. -/
theorem IsNorm.exists_le_matNormInf {a b : ℕ} {N : Matrix (Fin a) (Fin b) ℝ → ℝ} (hN : IsNorm N) :
    ∃ c, 0 < c ∧ ∀ M, N M ≤ c * matNormInf M := by
  set K := ∑ i : Fin a, ∑ j : Fin b, N (Matrix.single i j 1) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hN.1 _
  refine ⟨K * a + 1, by positivity, fun M => ?_⟩
  have hM : M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hentry : ∀ i j, |M i j| ≤ matNormInf M := fun i j =>
    (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans
      (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
  calc N M = N (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) := by rw [← hM]
    _ ≤ ∑ i, N (∑ j, M i j • Matrix.single i j (1 : ℝ)) := hN.sum_le _ _
    _ ≤ ∑ i, ∑ j, |M i j| * N (Matrix.single i j 1) := Finset.sum_le_sum fun i _ =>
        (hN.sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => hN.2.2.1 _ _))
    _ ≤ ∑ i, ∑ j, matNormInf M * N (Matrix.single i j 1) := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hentry i j) (hN.1 _)
    _ = matNormInf M * K := by simp [hK, Finset.mul_sum]
    _ ≤ (K * a + 1) * matNormInf M := by
        have := matNormInf_nonneg M
        have hK1 : K ≤ K * a + 1 := by
          rcases Nat.eq_zero_or_pos a with ha | ha
          · subst ha; simp [hK]
          · have : (1 : ℝ) ≤ a := by exact_mod_cast ha
            nlinarith
        nlinarith

/-- Helper (l12:thm:bibo, l12:thm:dtbibo): `‖·‖_∞` is bounded by a multiple of any norm on `p × m`
matrices (equivalence of norms, by compactness of the unit sphere). -/
theorem IsNorm.exists_matNormInf_le {a b : ℕ} {N : Matrix (Fin a) (Fin b) ℝ → ℝ} (hN : IsNorm N) :
    ∃ c, 0 < c ∧ ∀ M, matNormInf M ≤ c * N M := by
  obtain ⟨c₁, hc₁, hle⟩ := hN.exists_le_matNormInf
  let F : (Fin a → Fin b → ℝ) → ℝ := fun x => N (Matrix.of x)
  have hsub : ∀ x y : Fin a → Fin b → ℝ, F x - F y ≤ c₁ * b * ‖x - y‖ := fun x y => by
    have h1 : F x ≤ F y + N (Matrix.of (x - y)) := by
      have := hN.2.2.2 (Matrix.of y) (Matrix.of (x - y))
      simpa [F] using this
    have h2 : N (Matrix.of (x - y)) ≤ c₁ * b * ‖x - y‖ := by
      have := hle (Matrix.of (x - y))
      have h3 := matNormInf_le_card_mul_norm (Matrix.of (x - y))
      calc _ ≤ c₁ * matNormInf (Matrix.of (x - y)) := this
        _ ≤ c₁ * (b * ‖x - y‖) := mul_le_mul_of_nonneg_left h3 hc₁.le
        _ = c₁ * b * ‖x - y‖ := by ring
    linarith
  have hF : Continuous F := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / (c₁ * b + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hxy := hsub x y
    have hyx := hsub y x
    rw [dist_eq_norm] at hy
    rw [norm_sub_rev] at hxy
    have hb : c₁ * b * ‖y - x‖ < ε := by
      have : c₁ * b * ‖y - x‖ ≤ (c₁ * b + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h2 : (c₁ * b + 1) * ‖y - x‖ < ε := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
      linarith
    constructor <;> linarith
  by_cases hS : (Metric.sphere (0 : Fin a → Fin b → ℝ) 1).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin a → Fin b → ℝ) 1).exists_isMinOn hS
      hF.continuousOn
    have hx₀ne : x₀ ≠ 0 := by
      intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hx₀; exact zero_ne_one hx₀
    have hc₀ : 0 < F x₀ := lt_of_le_of_ne (hN.1 _) fun h => hx₀ne ((hN.2.1 _).1 h.symm)
    refine ⟨b / F x₀ + 1, by positivity, fun M => ?_⟩
    by_cases hM : (Matrix.of.symm M) = 0
    · have : M = 0 := by ext i j; exact congrFun (congrFun hM i) j
      subst this
      simp [matNormInf, (hN.2.1 0).2 rfl]
    · have hnM : 0 < ‖(Matrix.of.symm M)‖ := norm_pos_iff.2 hM
      have hu : ‖(Matrix.of.symm M)‖⁻¹ • (Matrix.of.symm M) ∈
          Metric.sphere (0 : Fin a → Fin b → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnM.ne']
      have h1 := hmin hu
      have h2 : F (‖(Matrix.of.symm M)‖⁻¹ • (Matrix.of.symm M)) =
          ‖(Matrix.of.symm M)‖⁻¹ * N M := by
        have := hN.2.2.1 ‖(Matrix.of.symm M)‖⁻¹ M
        rw [abs_of_pos (inv_pos.2 hnM)] at this
        exact this
      change F x₀ ≤ F _ at h1
      rw [h2, le_inv_mul_iff₀ hnM] at h1
      have h3 := matNormInf_le_card_mul_norm M
      have h4 : (b : ℝ) * ‖(Matrix.of.symm M)‖ ≤ b / F x₀ * N M := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
        nlinarith [Nat.cast_nonneg (α := ℝ) b]
      have h5 : 0 ≤ N M := hN.1 M
      nlinarith
  · refine ⟨1, one_pos, fun M => ?_⟩
    have hM : (Matrix.of.symm M) = 0 := by
      by_contra h
      exact hS ⟨‖(Matrix.of.symm M)‖⁻¹ • (Matrix.of.symm M), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_pos_iff.2 h).ne']⟩
    have : M = 0 := by ext i j; exact congrFun (congrFun hM i) j
    subst this
    simp [matNormInf, (hN.2.1 0).2 rfl]

/-- Helper (l12:lem:causal): truncating a piecewise continuous signal after `T` keeps it piecewise
continuous. -/
theorem IsPiecewiseContinuousOn.ite_le {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) (T : ℝ) (z : E) :
    IsPiecewiseContinuousOn I (fun t => if t ≤ T then f t else z) := fun a b => by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine ⟨insert T S, fun t ht htS => ?_, fun s hs hsI => ⟨?_, ?_⟩⟩
  · rw [Finset.mem_insert, not_or] at htS
    rcases lt_or_gt_of_ne htS.1 with h | h
    · refine (hc t ht htS.2).congr_of_eventuallyEq ?_ (by simp [h.le])
      filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds h)] with s hs
      simp [show s ≤ T from hs]
    · refine (continuousWithinAt_const (b := z)).congr_of_eventuallyEq ?_
        (by simp [not_le.2 h])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs
      simp [not_le.2 (show T < s from hs)]
  · by_cases hsT : s ≤ T
    · have hfl : ∃ l, Tendsto f (𝓝[I ∩ Set.Iio s] s) (𝓝 l) := by
        by_cases hsS : s ∈ S
        · exact (hl s hsS hsI).1
        · exact ⟨f s, Tendsto.mono_left (hc s hsI hsS)
            (nhdsWithin_mono _ Set.inter_subset_left)⟩
      obtain ⟨l, hl'⟩ := hfl
      refine ⟨l, hl'.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [show t ≤ T from ht.2.le.trans hsT]
    · refine ⟨z, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge hsT))] with t ht
      simp [not_le.2 (show T < t from ht)]
  · by_cases hsT : s < T
    · have hfr : ∃ r, Tendsto f (𝓝[I ∩ Set.Ioi s] s) (𝓝 r) := by
        by_cases hsS : s ∈ S
        · exact (hl s hsS hsI).2
        · exact ⟨f s, Tendsto.mono_left (hc s hsI hsS)
            (nhdsWithin_mono _ Set.inter_subset_left)⟩
      obtain ⟨r, hr'⟩ := hfr
      refine ⟨r, hr'.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hsT)] with t ht
      simp [show t ≤ T from (show t < T from ht).le]
    · refine ⟨z, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [not_le.2 (lt_of_le_of_lt (not_lt.1 hsT) ht.2)]

/-- Helper (l12:thm:smallgain): a gain bound is nonnegative. -/
theorem IsUniformBIBOGainBound.nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) ι ℝ}
    {C : ℝ → Matrix κ (Fin n) ℝ} {D : ℝ → Matrix κ ι ℝ} {Nu : (ι → ℝ) → ℝ} {Ny : (κ → ℝ) → ℝ}
    (hNu : IsNorm Nu) (hNy : IsNorm Ny) {η : ℝ} (h : IsUniformBIBOGainBound A B C D Nu Ny η) :
    0 ≤ η := by
  have := h 0 le_rfl (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    1 (fun t _ => by rw [(hNu.2.1 0).2 rfl]; exact zero_le_one) 0 le_rfl
  simp only [ltvZeroStateOutput, mulVec_zero, intervalIntegral.integral_zero, add_zero] at this
  rw [(hNy.2.1 0).2 rfl] at this
  linarith

/-- `l12:def:bibo` Uniform BIBO stability (the `IsUniformlyBIBOStable`: some `η` has
`‖y‖_∞ ≤ η‖u‖_∞` for every `t₀ ≥ 0` and every bounded input, zero state); the smallest such `η`
(the gain) exists. -/
theorem exists_isLeast_uniformBIBOGainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsUniformlyBIBOStable A B C D) :
    (IsUniformlyBIBOStable A B C D ↔ ∃ η : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ M : ℝ, (∀ t, t₀ ≤ t → ‖u t‖ ≤ M) →
        ∀ t, t₀ ≤ t → ‖ltvZeroStateOutput A B C D t₀ u t‖ ≤ η * M) ∧
    ∃ g : ℝ, IsLeast {η | IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η} g := by
  refine ⟨Iff.rfl, ?_⟩
  set S := {η | IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η}
  have hne : S.Nonempty := h
  have hlb : ∀ η ∈ S, 0 ≤ η := fun η hη => by
    have := hη 0 le_rfl (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      1 (fun t _ => by simp) 0 le_rfl
    simpa [ltvZeroStateOutput] using this
  refine ⟨sInf S, ?_, fun η hη => csInf_le ⟨0, hlb⟩ hη⟩
  intro t₀ ht₀ u hu M hM t ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ le_rfl)
  obtain ⟨η, hη⟩ := hne
  rcases hM0.eq_or_lt with h0 | hpos
  · have := hη t₀ ht₀ u hu M hM t ht
    rw [← h0] at this ⊢
    simpa using this
  · rw [← div_le_iff₀ hpos]
    exact le_csInf ⟨η, hη⟩ fun η' hη' => (div_le_iff₀ hpos).2 (hη' t₀ ht₀ u hu M hM t ht)

/-- Helper (l12:thm:dtbibo): `‖M‖_∞ ≤ ∑ᵢ ∑ⱼ |mᵢⱼ|`. -/
theorem matNormInf_le_sum {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf M ≤ ∑ i, ∑ j, |M i j| :=
  Real.iSup_le (fun i => Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Helper (l12:thm:dtbibo): the sign vector of row `i` of `M`, `vⱼ = sgn mᵢⱼ` (`+1` at `0`). -/
noncomputable def rowSign {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) : Fin b → ℝ :=
  fun j => if 0 ≤ M i j then 1 else -1

/-- Helper (l12:thm:dtbibo): `(M sgn(row i))ᵢ = ∑ⱼ |mᵢⱼ|`. -/
theorem mulVec_rowSign {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
    (M *ᵥ rowSign M i) i = ∑ j, |M i j| := by
  simp only [mulVec, dotProduct, rowSign]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : 0 ≤ M i j
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.mp h)]

/-- Helper (l12:thm:dtbibo): `‖sgn(row i)‖_∞ ≤ 1`. -/
theorem norm_rowSign_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
    ‖rowSign M i‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases h : 0 ≤ M i j <;> simp [rowSign, h]

/-- Helper (l12:thm:biboltv): `‖M + N‖_∞ ≤ ‖M‖_∞ + ‖N‖_∞`. -/
theorem matNormInf_add_le {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf (M + N) ≤ matNormInf M + matNormInf N :=
  Real.iSup_le (fun i => by
    calc ∑ j, |(M + N) i j| ≤ ∑ j, (|M i j| + |N i j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = ∑ j, |M i j| + ∑ j, |N i j| := Finset.sum_add_distrib
      _ ≤ matNormInf M + matNormInf N := add_le_add
          (le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i)
          (le_ciSup (f := fun i => ∑ j, |N i j|) (Set.finite_range _).bddAbove i))
    (add_nonneg (matNormInf_nonneg M) (matNormInf_nonneg N))

/-- Helper (l12:thm:biboltv): `M ↦ ‖M‖_∞` is continuous. -/
theorem continuous_matNormInf {a b : ℕ} :
    Continuous (fun M : Matrix (Fin a) (Fin b) ℝ => matNormInf M) := by
  have hL : ∀ M N : Matrix (Fin a) (Fin b) ℝ,
      matNormInf M - matNormInf N ≤ b * ‖Matrix.of.symm (M - N)‖ := fun M N => by
    have h := matNormInf_add_le N (M - N)
    rw [add_sub_cancel] at h
    linarith [matNormInf_le_card_mul_norm (M - N)]
  have hc : Continuous (fun x : Fin a → Fin b → ℝ => matNormInf (Matrix.of x)) := by
    refine Metric.continuous_iff.2 fun x ε hε => ⟨ε / (b + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt, dist_eq_norm] at *
    have h1 := hL (Matrix.of x) (Matrix.of y)
    have h2 := hL (Matrix.of y) (Matrix.of x)
    have e1 : ‖Matrix.of.symm (Matrix.of x - Matrix.of y)‖ = ‖y - x‖ := by
      rw [norm_sub_rev]; rfl
    have e2 : ‖Matrix.of.symm (Matrix.of y - Matrix.of x)‖ = ‖y - x‖ := rfl
    rw [e1] at h1; rw [e2] at h2
    have hb : (b : ℝ) * ‖y - x‖ < ε := by
      have : (b : ℝ) * ‖y - x‖ ≤ (b + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h3 : ((b : ℝ) + 1) * ‖y - x‖ < ε := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
      linarith
    constructor <;> linarith
  exact hc

/-- Helper (l12:thm:biboltv): the clamp `max(-1, min(1, kx))` has `x·clamp(kx) ≥ |x| - 1/k`. -/
theorem abs_sub_inv_le_mul_clamp {k : ℝ} (hk : 0 < k) (x : ℝ) :
    |x| - 1 / k ≤ x * max (-1) (min 1 (k * x)) := by
  have hk' : 0 < 1 / k := by positivity
  by_cases h1 : 1 ≤ k * x
  · have hx : 1 / k ≤ x := by rw [div_le_iff₀ hk]; linarith
    rw [min_eq_left h1, max_eq_right (by norm_num), abs_of_pos (hk'.trans_le hx)]
    linarith
  · by_cases h2 : k * x ≤ -1
    · have hx : x ≤ -1 / k := by rw [le_div_iff₀ hk]; linarith
      rw [neg_div] at hx
      rw [min_eq_right (by linarith), max_eq_left h2, abs_of_neg (by linarith)]
      linarith
    · rw [not_le] at h1 h2
      rw [min_eq_right h1.le, max_eq_right h2.le]
      have : |x| ≤ 1 / k := by
        rw [abs_le]; constructor
        · rw [← neg_div, div_le_iff₀ hk]; linarith
        · rw [le_div_iff₀ hk]; linarith
      nlinarith [mul_self_nonneg x]

/-- Helper (l12:thm:biboltv): `|max(-1, min(1, y))| ≤ 1`. -/
theorem abs_clamp_le (y : ℝ) : |max (-1) (min 1 y)| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `l12:thm:biboltv` With piecewise continuous coefficients, the system is uniformly BIBO stable
iff there are `β`, `d` with `∫_{t₀}^t ‖H(t, τ)‖_∞ dτ ≤ β` for all `t ≥ t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d`
for all `t ≥ 0`; in that case the gain is at most `β + d`.
DECISION: coefficients piecewise continuous on `[0, ∞)`; "in that case" is: for every such `β`,
`d`, `β + d` is a gain bound (`∞`-norms on inputs and outputs). -/
theorem isUniformlyBIBOStable_iff_kernel_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D) :
    (IsUniformlyBIBOStable A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) ∧
      ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) ∧
    ∀ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) →
      (∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) →
      IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (β + d) := by
  have _ := hC; have _ := hD
  -- `τ ↦ H(t, τ)` is piecewise continuous on `[t₀, ∞)`
  have hH : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      IsPiecewiseContinuousOn (Set.Ici t₀) (fun τ => ltvImpulseResponse A B C t τ) := by
    intro t₀ t ht₀ ht
    have hsub : Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.2 ht₀
    have hΦ : ContinuousOn (fun τ => stm A t τ) (Set.Ici 0) :=
      (stm_snd Set.ordConnected_Ici hA (Set.mem_Ici.2 (ht₀.trans ht))).1
    exact ((isPiecewiseContinuousOn_of_continuousOn (hΦ.mono hsub)).prodMk (hB.mono hsub)).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ => C t * q.1 * q.2)
      (by fun_prop)
  have hgain : ∀ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) →
      (∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) →
      IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (β + d) := by
    intro β d hβ hd t₀ ht₀ u hu U hU t ht
    have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU t₀ le_rfl)
    have hd0 : 0 ≤ d := (matNormInf_nonneg _).trans (hd 0 le_rfl)
    have hint : IntervalIntegrable (fun τ => matNormInf (ltvImpulseResponse A B C t τ) * U)
        volume t₀ t :=
      ((hH t₀ t ht₀ ht).mono Set.Icc_subset_Ici_self).intervalIntegrable_comp ht
        (g := fun M => matNormInf M * U) (continuous_matNormInf.mul continuous_const)
    simp only [ltvZeroStateOutput]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ β * U + d * U := add_le_add ?_ ?_
      _ = (β + d) * U := by ring
    · refine (intervalIntegral.norm_integral_le_of_norm_le ht
        (Eventually.of_forall fun τ hτ => (norm_mulVec_le_matNormInf _ _).trans
          (mul_le_mul_of_nonneg_left (hU τ hτ.1.le) (matNormInf_nonneg _))) hint).trans ?_
      rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hβ t₀ t ht₀ ht) hU0
    · exact (norm_mulVec_le_matNormInf _ _).trans
        (mul_le_mul (hd t (ht₀.trans ht)) (hU t ht) (norm_nonneg _) hd0)
  refine ⟨⟨fun ⟨η, hη⟩ => ?_, fun ⟨β, d, hβ, hd⟩ => ⟨β + d, hgain β d hβ hd⟩⟩, hgain⟩
  -- necessity
  have hη0 : 0 ≤ η := by
    have := hη 0 le_rfl (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      1 (fun _ _ => by simp) 0 le_rfl
    simpa using (norm_nonneg _).trans this
  have hD : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ η := by
    intro t ht
    refine Real.iSup_le (fun i => ?_) hη0
    have hy := hη t ht (fun _ => rowSign (D t) i)
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1
      (fun _ _ => norm_rowSign_le _ _) t le_rfl
    have hyi : ltvZeroStateOutput A B C D t (fun _ => rowSign (D t) i) t i = ∑ j, |D t i j| := by
      simp [ltvZeroStateOutput, mulVec_rowSign]
    calc _ = ltvZeroStateOutput A B C D t (fun _ => rowSign (D t) i) t i := hyi.symm
      _ ≤ ‖ltvZeroStateOutput A B C D t (fun _ => rowSign (D t) i) t‖ :=
          (le_abs_self _).trans (norm_le_pi_norm _ i)
      _ ≤ η := by simpa using hy
  refine ⟨p * (2 * η), η, fun t₀ t ht₀ ht => ?_, hD⟩
  set H : ℝ → Matrix (Fin p) (Fin m) ℝ := fun τ => ltvImpulseResponse A B C t τ with hHdef
  have hHI : IsPiecewiseContinuousOn (Set.Icc t₀ t) H :=
    (hH t₀ t ht₀ ht).mono Set.Icc_subset_Ici_self
  -- each row: `∫ ∑ⱼ |Hᵢⱼ| ≤ 2η`
  have hrow : ∀ i, (∫ τ in t₀..t, ∑ j, |H τ i j|) ≤ 2 * η := by
    intro i
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set k : ℝ := (m * (t - t₀) + 1) / ε with hk
    have hk0 : 0 < k := by
      have : 0 ≤ (m : ℝ) * (t - t₀) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      positivity
    set g : Matrix (Fin p) (Fin m) ℝ → Fin m → ℝ := fun M j => max (-1) (min 1 (k * M i j))
      with hg
    have hgc : Continuous g := by fun_prop
    set u : ℝ → Fin m → ℝ := fun τ => g (H τ) with hu
    have hupwc : IsPiecewiseContinuousOn (Set.Ici t₀) u := (hH t₀ t ht₀ ht).comp hgc
    have hub : ∀ s, t₀ ≤ s → ‖u s‖ ≤ 1 := fun s _ =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
        rw [Real.norm_eq_abs]; exact abs_clamp_le _
    have hy := hη t₀ ht₀ u hupwc 1 hub t ht
    rw [mul_one] at hy
    -- the `i`-th output component
    have hvint : IntervalIntegrable (fun τ => H τ *ᵥ u τ) volume t₀ t :=
      hHI.intervalIntegrable_vec ht (g := fun M => M *ᵥ g M) (by fun_prop)
    have hcomp : (∫ τ in t₀..t, H τ *ᵥ u τ) i = ∫ τ in t₀..t, (H τ *ᵥ u τ) i := by
      have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p => ℝ) i)
        ).intervalIntegral_comp_comm hvint
      simpa using this.symm
    have hsi : (∫ τ in t₀..t, (H τ *ᵥ u τ) i) ≤ 2 * η := by
      have hyD : |(D t *ᵥ u t) i| ≤ η :=
        (norm_le_pi_norm _ i).trans ((norm_mulVec_le_matNormInf _ _).trans
          ((mul_le_mul (hD t (ht₀.trans ht)) (hub t ht) (norm_nonneg _) hη0).trans
            (le_of_eq (mul_one η))))
      have hyi : |ltvZeroStateOutput A B C D t₀ u t i| ≤ η :=
        (norm_le_pi_norm _ i).trans hy
      simp only [ltvZeroStateOutput, Pi.add_apply] at hyi
      have h1 := (abs_le.1 hyi).2
      have h2 := (abs_le.1 hyD).1
      linarith
    have hpt : ∀ τ, ∑ j, |H τ i j| - m / k ≤ (H τ *ᵥ u τ) i := fun τ => by
      simp only [mulVec, dotProduct, hu, hg]
      calc ∑ j, |H τ i j| - m / k = ∑ j, (|H τ i j| - 1 / k) := by
            rw [Finset.sum_sub_distrib]; simp [div_eq_mul_inv]
        _ ≤ ∑ j, H τ i j * max (-1) (min 1 (k * H τ i j)) :=
            Finset.sum_le_sum fun j _ => abs_sub_inv_le_mul_clamp hk0 _
    have hint1 : IntervalIntegrable (fun τ => ∑ j, |H τ i j| - m / k) volume t₀ t :=
      hHI.intervalIntegrable_comp ht (g := fun M => ∑ j, |M i j| - m / k) (by fun_prop)
    have hint2 : IntervalIntegrable (fun τ => (H τ *ᵥ u τ) i) volume t₀ t :=
      hHI.intervalIntegrable_comp ht (g := fun M => (M *ᵥ g M) i) (by fun_prop)
    have hmono := intervalIntegral.integral_mono_on ht hint1 hint2 fun τ _ => hpt τ
    rw [intervalIntegral.integral_sub
      (hHI.intervalIntegrable_comp ht (g := fun M => ∑ j, |M i j|) (by fun_prop))
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hmk : (t - t₀) * (m / k) ≤ ε := by
      rw [hk, div_div_eq_mul_div, mul_div_assoc', div_le_iff₀ (by
        have : 0 ≤ (m : ℝ) * (t - t₀) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.2 ht)]
    linarith
  -- sum over rows
  have hintR : ∀ i, IntervalIntegrable (fun τ => ∑ j, |H τ i j|) volume t₀ t := fun i =>
    hHI.intervalIntegrable_comp ht (g := fun M => ∑ j, |M i j|) (by fun_prop)
  calc (∫ τ in t₀..t, matNormInf (H τ)) ≤ ∫ τ in t₀..t, ∑ i, ∑ j, |H τ i j| :=
        intervalIntegral.integral_mono_on ht
          (hHI.intervalIntegrable_comp ht continuous_matNormInf)
          (hHI.intervalIntegrable_comp ht (g := fun M => ∑ i, ∑ j, |M i j|) (by fun_prop))
          fun τ _ => matNormInf_le_sum _
    _ = ∑ i, ∫ τ in t₀..t, ∑ j, |H τ i j| := intervalIntegral.integral_finsetSum fun i _ => hintR i
    _ ≤ ∑ _i : Fin p, 2 * η := Finset.sum_le_sum fun i _ => hrow i
    _ = p * (2 * η) := by simp

/-- Helper (l12:thm:bibo): every norm on `p × m` matrices is continuous. -/
theorem IsNorm.continuous_matrix {a b : ℕ} {N : Matrix (Fin a) (Fin b) ℝ → ℝ} (hN : IsNorm N) :
    Continuous N := by
  obtain ⟨c, hc, hle⟩ := hN.exists_le_matNormInf
  have hL : ∀ M M' : Matrix (Fin a) (Fin b) ℝ,
      N M - N M' ≤ c * b * ‖Matrix.of.symm (M - M')‖ := fun M M' => by
    have h := hN.2.2.2 M' (M - M')
    rw [add_sub_cancel] at h
    have h1 := hle (M - M')
    have h2 := mul_le_mul_of_nonneg_left (matNormInf_le_card_mul_norm (M - M')) hc.le
    linarith
  have hcN : Continuous (fun x : Fin a → Fin b → ℝ => N (Matrix.of x)) := by
    refine Metric.continuous_iff.2 fun x ε hε =>
      ⟨ε / (c * b + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt, dist_eq_norm] at *
    have h1 := hL (Matrix.of x) (Matrix.of y)
    have h2 := hL (Matrix.of y) (Matrix.of x)
    have e1 : ‖Matrix.of.symm (Matrix.of x - Matrix.of y)‖ = ‖y - x‖ := by
      rw [norm_sub_rev]; rfl
    have e2 : ‖Matrix.of.symm (Matrix.of y - Matrix.of x)‖ = ‖y - x‖ := rfl
    rw [e1] at h1; rw [e2] at h2
    have hb : c * b * ‖y - x‖ < ε := by
      have : c * b * ‖y - x‖ ≤ (c * b + 1) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h3 : (c * b + 1) * ‖y - x‖ < ε := by
        rwa [lt_div_iff₀ (by positivity), mul_comm] at hy
      linarith
    constructor <;> linarith
  exact hcN

/-- Helper (l12:thm:bibo): the impulse response `t ↦ Ce^{At}B` is continuous. -/
theorem continuous_impulse (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : Continuous fun t => C * expm A t * B :=
  (continuous_const.matrix_mul (continuous_expm A)).matrix_mul continuous_const

/-- Helper (l12:thm:bibo): a continuous matrix function times a bounded admissible input is
interval integrable on `[0, t]`. -/
theorem intervalIntegrable_mulVec_of_admissible {k : ℕ} {F : ℝ → Matrix (Fin k) (Fin m) ℝ}
    (hF : Continuous F) {u : ℝ → Fin m → ℝ} (hu : ∀ T, Admissible T u) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → ‖u t‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => F τ *ᵥ u τ) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matNormInf.comp hF).continuousOn (s := Set.Icc 0 t))
  have hmeas : AEStronglyMeasurable (fun τ => F τ *ᵥ u τ) (volume.restrict (Set.Ioc 0 t)) := by
    have hF' : Continuous fun τ => Matrix.of.symm (F τ) := hF
    have hg : Continuous fun q : (Fin k → Fin m → ℝ) × (Fin m → ℝ) => Matrix.of q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hg.comp_aestronglyMeasurable
      (hF'.aestronglyMeasurable.prodMk (hu t).aestronglyMeasurable)
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas (K * M)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => ?_)
  have h1 := hK τ (Set.Ioc_subset_Icc_self hτ)
  rw [Function.comp_apply, Real.norm_eq_abs] at h1
  calc ‖F τ *ᵥ u τ‖ ≤ matNormInf (F τ) * ‖u τ‖ := norm_mulVec_le_matNormInf _ _
    _ ≤ K * M := mul_le_mul ((le_abs_self _).trans h1) (hM τ hτ.1.le) (norm_nonneg _)
        ((abs_nonneg _).trans h1)

/-- Helper (l12:thm:bibo): the zero-state output as a convolution with the impulse response. -/
theorem forcedOutput_zero_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin m → ℝ) (t : ℝ)
    (hint : IntervalIntegrable (fun τ => (expm A (t - τ) * B) *ᵥ u τ) volume 0 t) :
    forcedOutput A B C D 0 u t =
      (∫ τ in (0)..t, (C * expm A (t - τ) * B) *ᵥ u τ) + D *ᵥ u t := by
  unfold forcedOutput finalState
  rw [mulVec_zero, zero_add]
  congr 1
  have hint' : IntervalIntegrable (fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ)) volume 0 t := by
    simpa only [mulVec_mulVec] using hint
  have h := ((Matrix.mulVecLin C).toContinuousLinearMap).intervalIntegral_comp_comm hint'
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (l12:thm:bibo): for a nonnegative `g` integrable on `(0, ∞)`,
`∫_0^t g ≤ ∫_0^∞ g` for `t ≥ 0`. -/
theorem intervalIntegral_le_integral_Ioi_of_nonneg {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) (hg0 : ∀ s, 0 ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0)..t, g s) ≤ ∫ s in Set.Ioi 0, g s := by
  rw [intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hg (ae_of_all _ fun s => hg0 s)
    (Eventually.of_forall Set.Ioc_subset_Ioi_self)

/-- Helper (l12:thm:bibo): a continuous nonnegative `g` with bounded integrals `∫_0^t g ≤ K`,
`t ≥ 0`, is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_of_intervalIntegral_le {g : ℝ → ℝ} (hgc : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) (K : ℝ) (hK : ∀ t, 0 ≤ t → (∫ s in (0)..t, g s) ≤ K) :
    IntegrableOn g (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded K 0 (b := id)
    (fun T => hgc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) tendsto_id ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [id, Real.norm_eq_abs, abs_of_nonneg, hg0]
  exact hK T hT

/-- Helper (l12:thm:bibo): an integrable `‖Ce^{At}B‖_∞` gives the gain bound
`∫_0^∞ ‖Ce^{At}B‖_∞ dt + ‖D‖_∞`. -/
theorem isBIBOGainBound_of_integrableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (hg : IntegrableOn (fun t => matNormInf (C * expm A t * B)) (Set.Ioi 0)) :
    IsBIBOGainBound A B C D ((∫ t in Set.Ioi 0, matNormInf (C * expm A t * B)) + matNormInf D) := by
  intro u hu M hM t ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hgc : Continuous fun s => matNormInf (C * expm A s * B) :=
    continuous_matNormInf.comp (continuous_impulse A B C)
  have hint := intervalIntegrable_mulVec_of_admissible (continuous_expm_shift_mul A B t) hu hM ht
  rw [forcedOutput_zero_eq A B C D u t hint]
  have h1 : ‖∫ τ in (0)..t, (C * expm A (t - τ) * B) *ᵥ u τ‖ ≤
      ∫ τ in (0)..t, matNormInf (C * expm A (t - τ) * B) * M :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (ae_of_all _ fun τ hτ => (norm_mulVec_le_matNormInf _ _).trans
        (mul_le_mul_of_nonneg_left (hM τ hτ.1.le) (matNormInf_nonneg _)))
      (((hgc.comp (continuous_const.sub continuous_id)).mul continuous_const).intervalIntegrable
        _ _)
  have h2 : (∫ τ in (0)..t, matNormInf (C * expm A (t - τ) * B) * M) =
      (∫ s in (0)..t, matNormInf (C * expm A s * B)) * M := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun s => matNormInf (C * expm A s * B)) t,
      sub_self, sub_zero]
  have h3 := intervalIntegral_le_integral_Ioi_of_nonneg hg (fun s => matNormInf_nonneg _) ht
  have h4 : ‖D *ᵥ u t‖ ≤ matNormInf D * M := (norm_mulVec_le_matNormInf _ _).trans
    (mul_le_mul_of_nonneg_left (hM t ht) (matNormInf_nonneg _))
  have h5 := mul_le_mul_of_nonneg_right h3 hM0
  calc ‖(∫ τ in (0)..t, (C * expm A (t - τ) * B) *ᵥ u τ) + D *ᵥ u t‖
      ≤ ‖∫ τ in (0)..t, (C * expm A (t - τ) * B) *ᵥ u τ‖ + ‖D *ᵥ u t‖ := norm_add_le _ _
    _ ≤ ((∫ t in Set.Ioi 0, matNormInf (C * expm A t * B)) + matNormInf D) * M := by
      rw [h2] at h1; linarith

/-- Helper (l12:thm:bibo, l12:pro:gain): a sign input shows that every gain bound `η` has
`∫_0^t ∑ⱼ |hᵢⱼ(s)| ds + ∑ⱼ |dᵢⱼ| ≤ η` for every row `i` and every `t ≥ 0`. -/
theorem integral_rowSum_add_le_of_isBIBOGainBound (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    {η : ℝ} (hη : IsBIBOGainBound A B C D η) {t : ℝ} (ht : 0 ≤ t) (i : Fin p) :
    (∫ s in (0)..t, ∑ j, |(C * expm A s * B) i j|) + ∑ j, |D i j| ≤ η := by
  have hij : ∀ (a : ℝ) (k : Fin m), Continuous fun τ => (C * expm A (a - τ) * B) i k :=
    fun a k => (continuous_apply k).comp ((continuous_apply i).comp
      ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)))
  set u : ℝ → Fin m → ℝ := fun τ =>
    if τ = t then rowSign D i else rowSign (C * expm A (t - τ) * B) i
  have hmeas : Measurable u := by
    refine Measurable.ite (measurableSet_singleton t) measurable_const ?_
    refine Measurable.of_eval fun k => ?_
    simp only [rowSign]
    exact Measurable.ite (measurableSet_le measurable_const (hij t k).measurable)
      measurable_const measurable_const
  have hb : ∀ τ, ‖u τ‖ ≤ 1 := fun τ => by
    simp only [u]
    split_ifs
    · exact norm_rowSign_le _ _
    · exact norm_rowSign_le _ _
  have hadm : ∀ T, Admissible T u := fun T => by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hb)
  have hy := hη u hadm 1 (fun τ _ => hb τ) t ht
  have hint := intervalIntegrable_mulVec_of_admissible (continuous_expm_shift_mul A B t) hadm
    (fun τ _ => hb τ) ht
  have hint2 := intervalIntegrable_mulVec_of_admissible
    (F := fun τ => C * expm A (t - τ) * B)
    ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)) hadm
    (fun τ _ => hb τ) ht
  rw [forcedOutput_zero_eq A B C D u t hint, mul_one] at hy
  set y := (∫ τ in (0)..t, (C * expm A (t - τ) * B) *ᵥ u τ) + D *ᵥ u t with hy_def
  have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ t := by
    rw [ae_iff]; simp
  have hi : y i = (∫ s in (0)..t, ∑ j, |(C * expm A s * B) i j|) + ∑ j, |D i j| := by
    rw [hy_def, Pi.add_apply, intervalIntegral_eval
      (fun k => ⟨integrable_pi_iff.1 hint2.1 k, integrable_pi_iff.1 hint2.2 k⟩) i]
    congr 1
    · rw [intervalIntegral.integral_congr_ae
        (g := fun τ => ∑ j, |(C * expm A (t - τ) * B) i j|) ?_]
      · rw [intervalIntegral.integral_comp_sub_left
          (fun s => ∑ j, |(C * expm A s * B) i j|) t, sub_self, sub_zero]
      · filter_upwards [hne] with τ hτ _
        simp only [u, hτ, ↓reduceIte]
        exact mulVec_rowSign _ _
    · simp only [u, ↓reduceIte]
      exact mulVec_rowSign _ _
  have h1 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
  rw [Real.norm_eq_abs] at h1
  linarith [le_abs_self (y i)]

/-- Helper (l12:thm:bibo): BIBO stability iff `‖Ce^{At}B‖_∞` is integrable on `(0, ∞)`. -/
theorem isBIBOStable_iff_integrableOn_matNormInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    IsBIBOStable A B C D ↔
      IntegrableOn (fun t => matNormInf (C * expm A t * B)) (Set.Ioi 0) := by
  refine ⟨fun ⟨η, hη⟩ => ?_, fun hg => ⟨_, isBIBOGainBound_of_integrableOn A B C D hg⟩⟩
  have hij : ∀ (i : Fin p) (k : Fin m), Continuous fun s => (C * expm A s * B) i k :=
    fun i k => (continuous_apply k).comp ((continuous_apply i).comp (continuous_impulse A B C))
  have hrow : ∀ i, Continuous fun s => ∑ j, |(C * expm A s * B) i j| :=
    fun i => continuous_finsetSum _ fun j _ => (hij i j).abs
  refine integrableOn_Ioi_of_intervalIntegral_le
    (continuous_matNormInf.comp (continuous_impulse A B C)) (fun s => matNormInf_nonneg _)
    (p * η) fun t ht => ?_
  calc (∫ s in (0)..t, matNormInf (C * expm A s * B))
      ≤ ∫ s in (0)..t, ∑ i, ∑ j, |(C * expm A s * B) i j| :=
        intervalIntegral.integral_mono_on ht
          ((continuous_matNormInf.comp (continuous_impulse A B C)).intervalIntegrable _ _)
          ((continuous_finsetSum _ fun i _ => hrow i).intervalIntegrable _ _)
          fun s _ => matNormInf_le_sum _
    _ = ∑ i, ∫ s in (0)..t, ∑ j, |(C * expm A s * B) i j| :=
        intervalIntegral.integral_finsetSum fun i _ => (hrow i).intervalIntegrable _ _
    _ ≤ ∑ _i : Fin p, η := Finset.sum_le_sum fun i _ => by
        have h1 := integral_rowSum_add_le_of_isBIBOGainBound A B C D hη ht i
        have h2 : 0 ≤ ∑ j, |D i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
    _ = p * η := by simp

/-- `l12:def:bibo` (part: general) For constant coefficients the time-varying notion agrees with the
LTI one: `ẋ = Ax + Bu`, `y = Cx + Du` is uniformly BIBO stable (piecewise continuous inputs, every
`t₀ ≥ 0`) iff it is BIBO stable in the approved sense (`Admissible` inputs from `t₀ = 0`).
Library lemma. -/
theorem uniformlyBIBOStable_const_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStable (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
      IsBIBOStable A B C D := by
  have hc : ∀ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ),
      IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => M) := fun M =>
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hgc : Continuous fun s => matNormInf (C * expm A s * B) :=
    continuous_matNormInf.comp (continuous_impulse A B C)
  have hint : ∀ t₀ t : ℝ, (∫ τ in t₀..t,
      matNormInf (ltvImpulseResponse (fun _ => A) (fun _ => B) (fun _ => C) t τ)) =
      ∫ s in (0)..(t - t₀), matNormInf (C * expm A s * B) := by
    intro t₀ t
    simp only [ltvImpulseResponse, stm_const_eq_expm]
    rw [intervalIntegral.integral_comp_sub_left (fun s => matNormInf (C * expm A s * B)) t,
      sub_self]
  rw [(isUniformlyBIBOStable_iff_kernel_bound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D)
    (hc A) (hc B) (hc C) (hc D)).1, isBIBOStable_iff_integrableOn_matNormInf]
  constructor
  · rintro ⟨β, d, hβ, -⟩
    refine integrableOn_Ioi_of_intervalIntegral_le hgc (fun s => matNormInf_nonneg _) β
      fun t ht => ?_
    have := hβ 0 t le_rfl ht
    rwa [hint, sub_zero] at this
  · intro hg
    refine ⟨∫ s in Set.Ioi 0, matNormInf (C * expm A s * B), matNormInf D,
      fun t₀ t _ ht => ?_, fun _ _ => le_rfl⟩
    rw [hint]
    exact intervalIntegral_le_integral_Ioi_of_nonneg hg (fun s => matNormInf_nonneg _)
      (sub_nonneg.2 ht)

/-- `l12:pro:uesbibo` If `‖Φ(t, τ)‖_∞ ≤ Me^{-μ(t - τ)}` for `t ≥ τ ≥ 0` (uniform exponential
stability) and `‖B(t)‖_∞ ≤ b`, `‖C(t)‖_∞ ≤ c`, `‖D(t)‖_∞ ≤ d` for all `t`, the system is uniformly
BIBO stable with gain at most `cbM/μ + d`.
DECISION: UES as its transition-matrix bound with `μ > 0`; coefficients piecewise continuous on
`[0, ∞)`; the bounds on `B`, `C`, `D` for `t ≥ 0` (the only times that enter). -/
theorem isUniformlyBIBOStable_of_stm_exp_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (M μ b c d : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNormInf (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hb : ∀ t : ℝ, 0 ≤ t → matNormInf (B t) ≤ b) (hc : ∀ t : ℝ, 0 ≤ t → matNormInf (C t) ≤ c)
    (hd : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) :
    IsUniformlyBIBOStable A B C D ∧
    IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (c * b * M / μ + d) := by
  have _ := hA; have _ := hB; have _ := hC; have _ := hD
  have hb0 : 0 ≤ b := (matNormInf_nonneg _).trans (hb 0 le_rfl)
  have hc0 : 0 ≤ c := (matNormInf_nonneg _).trans (hc 0 le_rfl)
  have hd0 : 0 ≤ d := (matNormInf_nonneg _).trans (hd 0 le_rfl)
  have hM0 : 0 ≤ M := by
    have := hΦ 0 0 le_rfl le_rfl
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
    exact (matNormInf_nonneg _).trans this
  have hgain : IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖)
      (c * b * M / μ + d) := by
    intro t₀ ht₀ u hu U hU t ht
    have _ := hu
    have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU t₀ le_rfl)
    simp only [ltvZeroStateOutput]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ‖ ≤ c * b * M * U / μ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le ht
        (g := fun τ => c * b * M * U * Real.exp (-μ * (t - τ)))
        (Eventually.of_forall fun τ hτ => ?_)
        ((by fun_prop : Continuous fun τ =>
          c * b * M * U * Real.exp (-μ * (t - τ))).intervalIntegrable _ _)).trans ?_
      · have hτ0 : 0 ≤ τ := ht₀.trans hτ.1.le
        calc ‖ltvImpulseResponse A B C t τ *ᵥ u τ‖
            ≤ matNormInf (C t * stm A t τ * B τ) * ‖u τ‖ := norm_mulVec_le_matNormInf _ _
          _ ≤ matNormInf (C t) * matNormInf (stm A t τ) * matNormInf (B τ) * ‖u τ‖ := by
              gcongr
              exact (matNormInf_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (matNormInf_mul_le _ _) (matNormInf_nonneg _))
          _ ≤ c * (M * Real.exp (-μ * (t - τ))) * b * U := by
              have he := (Real.exp_pos (-μ * (t - τ))).le
              exact mul_le_mul (mul_le_mul (mul_le_mul (hc t (hτ0.trans hτ.2)) (hΦ t τ hτ0 hτ.2)
                (matNormInf_nonneg _) hc0) (hb τ hτ0) (matNormInf_nonneg _)
                (mul_nonneg hc0 (mul_nonneg hM0 he))) (hU τ hτ.1.le) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hc0 (mul_nonneg hM0 he)) hb0)
          _ = c * b * M * U * Real.exp (-μ * (t - τ)) := by ring
      · exact integral_exp_le (K := c * b * M * U)
          (mul_nonneg (mul_nonneg (mul_nonneg hc0 hb0) hM0) hU0) hμ ht
    have h2 : ‖D t *ᵥ u t‖ ≤ d * U :=
      (norm_mulVec_le_matNormInf _ _).trans (mul_le_mul (hd t (ht₀.trans ht)) (hU t ht)
        (norm_nonneg _) hd0)
    calc _ ≤ c * b * M * U / μ + d * U := add_le_add h1 h2
      _ = (c * b * M / μ + d) * U := by ring
  exact ⟨⟨_, hgain⟩, hgain⟩

/-- `l12:thm:bibo` `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable iff its impulse response is
absolutely integrable, `∫_0^∞ ‖Ce^{At}B‖ dt < ∞`, in any matrix norm; in that case
`‖y‖_∞ ≤ (∫_0^∞ ‖h(t)‖_∞ dt + ‖D‖_∞)‖u‖_∞` for every bounded input.
DECISION: "in any matrix norm" quantifies over every `N` with `IsNorm N`; "`< ∞`" is
integrability of `N(Ce^{At}B)` on `(0, ∞)`; the bound is the gain-bound form, for every input of
the approved `IsBIBOStable`. -/
theorem isBIBOStable_iff_integrableOn_impulse (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    (∀ N : Matrix (Fin p) (Fin m) ℝ → ℝ, IsNorm N →
      (IsBIBOStable A B C D ↔ IntegrableOn (fun t => N (C * expm A t * B)) (Set.Ioi 0))) ∧
    (IsBIBOStable A B C D →
      IsBIBOGainBound A B C D
        ((∫ t in Set.Ioi 0, matNormInf (C * expm A t * B)) + matNormInf D)) := by
  refine ⟨fun N hN => ?_, fun hs => isBIBOGainBound_of_integrableOn A B C D
    ((isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs)⟩
  rw [isBIBOStable_iff_integrableOn_matNormInf]
  have hgc : Continuous fun t => matNormInf (C * expm A t * B) :=
    continuous_matNormInf.comp (continuous_impulse A B C)
  have hNc : Continuous fun t => N (C * expm A t * B) :=
    hN.continuous_matrix.comp (continuous_impulse A B C)
  obtain ⟨c₁, -, h₁⟩ := hN.exists_le_matNormInf
  obtain ⟨c₂, -, h₂⟩ := hN.exists_matNormInf_le
  constructor
  · intro hg
    refine (hg.const_mul c₁).mono' hNc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (hN.1 _)]
    exact h₁ _
  · intro hg
    refine (hg.const_mul c₂).mono' hgc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (matNormInf_nonneg _)]
    exact h₂ _

/-- `l12:pro:gain` For `m = p = 1`, `h(t) = Ce^{At}B`, `d = D`, the gain of a BIBO stable LTI system
is `η = ∫_0^∞ |h(t)| dt + |d|`. If `h` does not change sign and `d = 0`, the gain is
`|∫_0^∞ h|`, the absolute value of the limit of the unit step response.
DECISION: "does not change sign" is `h ≥ 0` on `[0, ∞)` or `h ≤ 0` there; the unit step response is
the zero-state output for `u ≡ 1`, and its limit is `∫_0^∞ h`. -/
theorem isLeast_bibo_gain_siso (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (hs : IsBIBOStable A B C D) :
    let h : ℝ → ℝ := fun t => (C * expm A t * B) 0 0
    IsLeast {η | IsBIBOGainBound A B C D η} ((∫ t in Set.Ioi 0, |h t|) + |D 0 0|) ∧
    (((∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∨ (∀ t : ℝ, 0 ≤ t → h t ≤ 0)) → D = 0 →
      IsLeast {η | IsBIBOGainBound A B C D η} |∫ t in Set.Ioi 0, h t| ∧
      Tendsto (fun t => forcedOutput A B C D 0 (fun _ => ![1]) t 0) atTop
        (𝓝 (∫ t in Set.Ioi 0, h t))) := by
  intro h
  have hmat : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, matNormInf M = |M 0 0| := fun M => by
    simp [matNormInf]
  have hhc : Continuous h :=
    (continuous_apply 0).comp ((continuous_apply 0).comp (continuous_impulse A B C))
  have hg : IntegrableOn (fun t => |h t|) (Set.Ioi 0) := by
    have := (isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs
    simpa only [hmat] using this
  have hgain := isBIBOGainBound_of_integrableOn A B C D
    ((isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs)
  simp only [hmat] at hgain
  have hleast : IsLeast {η | IsBIBOGainBound A B C D η} ((∫ t in Set.Ioi 0, |h t|) + |D 0 0|) := by
    refine ⟨hgain, fun η hη => ?_⟩
    refine le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi 0 hg tendsto_id).add_const
      |D 0 0|) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := integral_rowSum_add_le_of_isBIBOGainBound A B C D hη ht 0
    simp only [Fin.sum_univ_one] at this
    exact this
  refine ⟨hleast, fun hsign hD => ?_⟩
  subst hD
  have hhi : IntegrableOn h (Set.Ioi 0) :=
    (integrable_norm_iff hhc.aestronglyMeasurable).1 (by simp only [Real.norm_eq_abs]; exact hg)
  have heq : (∫ t in Set.Ioi 0, |h t|) = |∫ t in Set.Ioi 0, h t| := by
    rcases hsign with h0 | h0
    · have e1 : Set.EqOn (fun t => |h t|) h (Set.Ioi 0) := fun t ht =>
        abs_of_nonneg (h0 t (le_of_lt ht))
      rw [setIntegral_congr_fun measurableSet_Ioi e1,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi
          fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => h0 t (le_of_lt ht))]
    · have e1 : Set.EqOn (fun t => |h t|) (fun t => -h t) (Set.Ioi 0) := fun t ht =>
        abs_of_nonpos (h0 t (le_of_lt ht))
      rw [setIntegral_congr_fun measurableSet_Ioi e1,
        abs_of_nonpos (setIntegral_nonpos measurableSet_Ioi
          fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => h0 t (le_of_lt ht)),
        MeasureTheory.integral_neg]
  refine ⟨?_, ?_⟩
  · have e : (∫ t in Set.Ioi 0, |h t|) + |(0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0| =
        |∫ t in Set.Ioi 0, h t| := by
      rw [Matrix.zero_apply, abs_zero, add_zero, heq]
    rw [← e]
    exact hleast
  · refine (intervalIntegral_tendsto_integral_Ioi 0 hhi tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    change (∫ x in (0)..t, h x) = _
    have hu : ∀ T, Admissible T (fun _ : ℝ => (![1] : Fin 1 → ℝ)) :=
      fun T => admissible_of_continuous continuous_const T
    have hM : ∀ s : ℝ, 0 ≤ s → ‖(fun _ : ℝ => (![1] : Fin 1 → ℝ)) s‖ ≤ ‖(![1] : Fin 1 → ℝ)‖ :=
      fun _ _ => le_rfl
    have hint2 := intervalIntegrable_mulVec_of_admissible
      (F := fun τ => C * expm A (t - τ) * B)
      ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)) hu hM ht
    rw [forcedOutput_zero_eq A B C 0 _ t
      (intervalIntegrable_mulVec_of_admissible (continuous_expm_shift_mul A B t) hu hM ht),
      Pi.add_apply, intervalIntegral_eval
      (fun k => ⟨integrable_pi_iff.1 hint2.1 k, integrable_pi_iff.1 hint2.2 k⟩) 0,
      zero_mulVec, Pi.zero_apply, add_zero]
    have e : (fun τ => ((C * expm A (t - τ) * B) *ᵥ (![1] : Fin 1 → ℝ)) 0) =
        fun τ => h (t - τ) := by
      funext τ
      simp [h, mulVec, dotProduct]
    rw [e, intervalIntegral.integral_comp_sub_left h t, sub_self, sub_zero]

/-- Helper (l12:cor:hurwitz): `|mᵢⱼ| ≤ ‖M‖₂` for a rectangular `M`. -/
theorem abs_apply_le_matNorm2_rect {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a)
    (j : Fin b) : |M i j| ≤ matNorm2 M := by
  have hcol : M *ᵥ Pi.single j 1 = fun k => M k j := by ext k; simp [mulVec_single]
  calc |M i j| = √(M i j * M i j) := (Real.sqrt_mul_self_eq_abs _).symm
    _ ≤ √((M *ᵥ Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single j 1)) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hcol]
        exact Finset.single_le_sum (f := fun k => M k j * M k j)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    _ ≤ matNorm2 M * √((Pi.single j 1 : Fin b → ℝ) ⬝ᵥ Pi.single j 1) :=
        sqrt_mulVec_le_matNorm2_rect _ _
    _ = matNorm2 M := by simp

/-- Helper (l12:cor:hurwitz): `‖M‖_∞ ≤ ab‖M‖₂`. -/
theorem matNormInf_le_mul_matNorm2 {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    matNormInf M ≤ (a * b : ℝ) * matNorm2 M :=
  (matNormInf_le_sum M).trans <| by
    calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin a, ∑ _j : Fin b, matNorm2 M :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_apply_le_matNorm2_rect M i j
      _ = (a * b : ℝ) * matNorm2 M := by simp; ring

/-- Helper (l12:cor:hurwitz): a Hurwitz `A` has `‖e^{At}‖₂ ≤ Me^{-μt}`, `t ≥ 0`, with `M ≥ 1`,
`μ > 0`. -/
theorem exists_matNorm2_expm_le_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t) :=
  (isGloballyExponentiallyStable_linear_of_asymptotic A
    (isAsymptoticallyStable_linear_of_isHurwitz A hA)).2

set_option linter.flexible false in
/-- Helper (l12:pro:converse): if `‖e^{At}‖_∞` is integrable on `(0, ∞)`, `A` is Hurwitz. -/
theorem isHurwitz_of_integrableOn_matNormInf_expm (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IntegrableOn (fun t => matNormInf (expm A t)) (Set.Ioi 0)) : IsHurwitz A := by
  intro μ hμ
  by_contra hre
  replace hre := not_lt.1 hre
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ A) μ).2 ((mem_spectrum_iff_det (toℂ A) μ).1 hμ)
  have hexp : ∀ t : ℝ, toℂ (expm A t) *ᵥ w = Complex.exp (t * μ) • w := by
    intro t
    rw [toℂ_expm, exp_smul_mulVec_of_pow_mulVec_eq_zero (toℂ A) μ 1 w
      (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
    simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  set W := ∑ j, ‖w j‖ with hW
  have hpos : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hWpos : 0 < W := hpos.trans_le
    (Finset.single_le_sum (f := fun j => ‖w j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖w i‖ ≤ matNormInf (expm A t) * W := by
    intro t ht
    have h1 : 1 ≤ ‖Complex.exp (t * μ)‖ := by
      rw [Complex.norm_exp]
      exact Real.one_le_exp (by simp; nlinarith)
    have h2 : ‖w i‖ ≤ ‖(toℂ (expm A t) *ᵥ w) i‖ := by
      rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul]
      nlinarith [norm_nonneg (w i)]
    have h3 : (toℂ (expm A t) *ᵥ w) i = ∑ j, ((expm A t i j : ℝ) : ℂ) * w j := by
      simp [mulVec, dotProduct, toℂ]
    have hrow : ∀ j, |expm A t i j| ≤ matNormInf (expm A t) := fun j =>
      (Finset.single_le_sum (f := fun j => |expm A t i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
        (le_ciSup (f := fun i => ∑ j, |expm A t i j|) (Set.finite_range _).bddAbove i)
    calc ‖w i‖ ≤ ‖(toℂ (expm A t) *ᵥ w) i‖ := h2
      _ ≤ ∑ j, ‖((expm A t i j : ℝ) : ℂ) * w j‖ := by rw [h3]; exact norm_sum_le _ _
      _ ≤ ∑ j, matNormInf (expm A t) * ‖w j‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hrow j) (norm_nonneg _)
      _ = matNormInf (expm A t) * W := by rw [hW, Finset.mul_sum]
  have hc : IntegrableOn (fun _ : ℝ => ‖w i‖ / W) (Set.Ioi 0) := by
    refine h.mono' (continuous_const.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_of_nonneg (div_nonneg hpos.le hWpos.le), div_le_iff₀ hWpos]
    exact hbound t (le_of_lt ht)
  rw [integrableOn_const_iff] at hc
  rcases hc with hc | hc
  · simp at hc
    rcases hc with hc | hc
    · exact hi hc
    · exact hWpos.ne' hc
  · simp at hc

/-- `l12:cor:hurwitz` If `A` is Hurwitz, that is, if the origin of `ẋ = Ax` is asymptotically
stable, then `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable for every `B`, `C` and `D`.
DECISION: both readings of the hypothesis are stated (`IsHurwitz A`, and asymptotic stability of
the origin of `ẋ = Ax`, approved Ch. 9 notion); every `B`, `C`, `D` of any sizes. -/
theorem isBIBOStable_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsHurwitz A → ∀ (m' p' : ℕ) (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) ∧
    (IsAsymptoticallyStable (fun x => A *ᵥ x) Set.univ → ∀ (m' p' : ℕ)
      (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) := by
  have key : IsHurwitz A → ∀ (m' p' : ℕ) (B : Matrix (Fin n) (Fin m') ℝ)
      (C : Matrix (Fin p') (Fin n) ℝ) (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D := by
    intro hA m' p' B C D
    obtain ⟨M, μ, hM, hμ, hb⟩ := exists_matNorm2_expm_le_of_isHurwitz A hA
    rw [isBIBOStable_iff_integrableOn_matNormInf]
    have hC0 := matNormInf_nonneg C
    have hB0 := matNormInf_nonneg B
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hμ) 0).const_mul
      (matNormInf C * ((n * n : ℝ) * M) * matNormInf B))
      (continuous_matNormInf.comp (continuous_impulse A B C)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (matNormInf_nonneg _)]
    have he : matNormInf (expm A t) ≤ (n * n : ℝ) * (M * Real.exp (-μ * t)) :=
      (matNormInf_le_mul_matNorm2 _).trans (mul_le_mul_of_nonneg_left (hb t ht0) (by positivity))
    calc matNormInf (C * expm A t * B) ≤ matNormInf (C * expm A t) * matNormInf B :=
          matNormInf_mul_le _ _
      _ ≤ matNormInf C * matNormInf (expm A t) * matNormInf B :=
          mul_le_mul_of_nonneg_right (matNormInf_mul_le _ _) hB0
      _ ≤ matNormInf C * ((n * n : ℝ) * (M * Real.exp (-μ * t))) * matNormInf B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC0) hB0
      _ = matNormInf C * ((n * n : ℝ) * M) * matNormInf B * Real.exp (-μ * t) := by ring
  exact ⟨key, fun h => key (isHurwitz_of_isAsymptoticallyStable A h)⟩

/-- `l12:pro:converse` (part: (i)) With `B = I` and `C = I` (and no feedthrough), `ẋ = Ax + u`,
`y = x` is BIBO stable iff `A` is Hurwitz. -/
theorem isHurwitz_of_isBIBOStable_minimal (A : Matrix (Fin n) (Fin n) ℝ) :
    IsBIBOStable A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 ↔
      IsHurwitz A := by
  refine ⟨fun hs => isHurwitz_of_integrableOn_matNormInf_expm A ?_, fun hA =>
    (isBIBOStable_of_isHurwitz A).1 hA n n 1 1 0⟩
  have h := (isBIBOStable_iff_integrableOn_matNormInf A 1 1 0).1 hs
  simpa only [Matrix.one_mul, Matrix.mul_one] using h

/-- Helper (l15:cor:bibo): a function integrable on `(0, ∞)` stays integrable there after a
shift `t ↦ t + s` with `s ≥ 0`. -/
theorem integrableOn_Ioi_comp_add {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {s : ℝ}
    (hs : 0 ≤ s) (hg : IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn (fun t => g (t + s)) (Set.Ioi 0) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s) (f := g) (s := Set.Ioi s)
  rw [Set.preimage_add_const_Ioi, sub_self] at h
  exact h.2 (hg.mono_set (Set.Ioi_subset_Ioi hs))

/-- Helper (l15:cor:bibo): if `(A, B)` is controllable and `‖Ce^{At}B‖_∞` is integrable on
`(0, ∞)`, then `t ↦ Ce^{At}x` is integrable on `(0, ∞)` for every `x`. -/
theorem integrableOn_mulVec_expm_of_controllableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hc : ControllableOn A B 1)
    (h : IntegrableOn (fun t => matNormInf (C * expm A t * B)) (Set.Ioi 0)) (x : Fin n → ℝ) :
    IntegrableOn (fun t => C *ᵥ (expm A t *ᵥ x)) (Set.Ioi 0) := by
  let V : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {x | IntegrableOn (fun t => C *ᵥ (expm A t *ᵥ x)) (Set.Ioi 0)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, mulVec_add] at ha hb ⊢
        exact ha.add hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, mulVec_smul] at ha ⊢
        exact ha.smul c }
  have hmem : ∀ s : ℝ, 0 ≤ s → ∀ v : Fin m → ℝ, (expm A s * B) *ᵥ v ∈ V := by
    intro s hs v
    change IntegrableOn (fun t => C *ᵥ (expm A t *ᵥ ((expm A s * B) *ᵥ v))) (Set.Ioi 0)
    have heq : ∀ t, C *ᵥ (expm A t *ᵥ ((expm A s * B) *ᵥ v)) = (C * expm A (t + s) * B) *ᵥ v :=
      fun t => by simp only [mulVec_mulVec, expm_add, Matrix.mul_assoc]
    simp only [heq]
    have hb := (integrableOn_Ioi_comp_add hs h).mul_const ‖v‖
    refine hb.mono' ?_ (ae_of_all _ fun t => norm_mulVec_le_matNormInf _ _)
    exact (((continuous_impulse A B C).comp (continuous_id.add continuous_const)).matrix_mulVec
      continuous_const).aestronglyMeasurable
  by_contra hx
  have hV : V < ⊤ := lt_top_iff_ne_top.2 fun hV => hx (by
    have hxV : x ∈ V := hV ▸ Submodule.mem_top
    exact hxV)
  obtain ⟨f, hf0, hfV⟩ := V.exists_le_ker_of_lt_top hV
  set w : Fin n → ℝ := fun i => f (Pi.single i 1) with hw
  have hfx : ∀ y, f y = w ⬝ᵥ y := by
    intro y
    conv_lhs => rw [pi_eq_sum_univ y]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, hw, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, w ᵥ* (expm A s * B) = 0 := by
    intro s hs
    funext j
    have := hfV (hmem s hs.1 (Pi.single j 1))
    rw [LinearMap.mem_ker, hfx] at this
    rw [Pi.zero_apply, ← this, mulVec_single_one]
    rfl
  have hw0 : w = 0 := by
    have hr := (controllableOn_iff_rank_ctrb A B one_pos).1 hc
    exact (rank_eq_iff_vecMul _).1 hr w
      ((vecMul_ctrbMatrix_eq_zero_iff A B w).2 (vecMul_pow_eq_zero A B w one_pos hz))
  exact hf0 (LinearMap.ext fun y => by rw [hfx, hw0, zero_dotProduct, LinearMap.zero_apply])

/-- Helper (l15:cor:bibo): a controllable and observable `(A, B, C)` whose impulse response
`‖Ce^{At}B‖_∞` is integrable on `(0, ∞)` has `A` Hurwitz. -/
theorem isHurwitz_of_integrableOn_impulse_minimal (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (hc : ControllableOn A B 1)
    (ho : ObservableOn A C 1)
    (h : IntegrableOn (fun t => matNormInf (C * expm A t * B)) (Set.Ioi 0)) : IsHurwitz A := by
  intro μ hμ
  by_contra hre
  replace hre := not_lt.1 hre
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ A) μ).2 ((mem_spectrum_iff_det (toℂ A) μ).1 hμ)
  have hCw : toℂ C *ᵥ w ≠ 0 := fun h0 =>
    (pbh_eigenvector_obs A C 1 one_pos).2 ⟨μ, w, hw0, hw, h0⟩ ho
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hCw
  have hexp : ∀ t : ℝ, toℂ (expm A t) *ᵥ w = Complex.exp (t * μ) • w := by
    intro t
    rw [toℂ_expm, exp_smul_mulVec_of_pow_mulVec_eq_zero (toℂ A) μ 1 w
      (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
    simp
  set c := ‖(toℂ C *ᵥ w) i‖
  have hpos : 0 < c := norm_pos_iff.2 hi
  have hint := integrable_finsetSum Finset.univ fun j _ =>
    ((integrableOn_mulVec_expm_of_controllableOn A B C hc h (Pi.single j 1)).norm.mul_const
      ‖w j‖)
  have hbound : ∀ t : ℝ, 0 ≤ t →
      c ≤ ∑ j, ‖C *ᵥ (expm A t *ᵥ Pi.single j 1)‖ * ‖w j‖ := by
    intro t ht
    have h1 : 1 ≤ ‖Complex.exp (t * μ)‖ := by
      rw [Complex.norm_exp]
      exact Real.one_le_exp (by simp; nlinarith)
    have h2 : c ≤ ‖(toℂ C *ᵥ (toℂ (expm A t) *ᵥ w)) i‖ := by
      rw [hexp, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
      nlinarith [norm_nonneg ((toℂ C *ᵥ w) i)]
    have h3 : (toℂ C *ᵥ (toℂ (expm A t) *ᵥ w)) i =
        ∑ j, (((C * expm A t) i j : ℝ) : ℂ) * w j := by
      rw [mulVec_mulVec, ← toℂ_mul]
      simp [mulVec, dotProduct, toℂ]
    have hent : ∀ j, |(C * expm A t) i j| ≤ ‖C *ᵥ (expm A t *ᵥ Pi.single j 1)‖ := by
      intro j
      have : (C *ᵥ (expm A t *ᵥ Pi.single j 1)) i = (C * expm A t) i j := by
        rw [mulVec_mulVec, mulVec_single_one]
        rfl
      rw [← this, ← Real.norm_eq_abs]
      exact norm_le_pi_norm _ i
    calc c ≤ _ := h2
      _ ≤ ∑ j, ‖(((C * expm A t) i j : ℝ) : ℂ) * w j‖ := by rw [h3]; exact norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hent j) (norm_nonneg _)
  have hcI : IntegrableOn (fun _ : ℝ => c) (Set.Ioi 0) := by
    refine hint.mono' continuous_const.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    rw [Real.norm_of_nonneg hpos.le]
    simpa using hbound t (le_of_lt ht)
  rw [integrableOn_const_iff] at hcI
  rcases hcI with hcI | hcI
  · exact hpos.ne' (by simpa using hcI)
  · simp at hcI

/-- `l15:cor:bibo` BIBO stability and hidden modes. `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable
iff `A₁₁` (of a Kalman basis) is Hurwitz; in particular, if `(A, B)` is controllable and
`(A, C)` observable, it is BIBO stable iff `A` is Hurwitz. Library form of
`LinearSystemsBook.Ch15.bibo_iff_hurwitz` (same statement), placed here so that
`l12:pro:converse` (ii) can use it. -/
theorem isBIBOStable_iff_isHurwitz_kalman (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsKalmanBasis A B C P →
      (IsBIBOStable A B C D ↔
        IsHurwitz (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P)))) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) → (∀ T : ℝ, 0 < T → ObservableOn A C T) →
      (IsBIBOStable A B C D ↔ IsHurwitz A)) := by
  refine ⟨fun P hP => ?_, fun hc ho => ?_⟩
  · have hio := io_map A B C P hP
    have hK := kalman_pairs A B C P hP
    dsimp only at hio hK
    rw [isBIBOStable_iff_integrableOn_matNormInf,
      integrableOn_congr_fun (fun t ht => by rw [hio.1 t (le_of_lt ht)]) measurableSet_Ioi,
      ← isBIBOStable_iff_integrableOn_matNormInf _ _ _ D]
    refine ⟨fun hs => isHurwitz_of_integrableOn_impulse_minimal _ _ _ (hK.2.1 1 one_pos)
      (hK.2.2.2 1 one_pos) ((isBIBOStable_iff_integrableOn_matNormInf _ _ _ D).1 hs),
      fun hA => (isBIBOStable_of_isHurwitz _).1 hA _ _ _ _ D⟩
  · exact ⟨fun hs => isHurwitz_of_integrableOn_impulse_minimal A B C (hc 1 one_pos)
      (ho 1 one_pos) ((isBIBOStable_iff_integrableOn_matNormInf A B C D).1 hs),
      fun hA => (isBIBOStable_of_isHurwitz A).1 hA _ _ B C D⟩

/-- Helper (l12:pro:converse): integrability on `(0, ∞)` survives a shift `t ↦ t + s`, `s ≥ 0`. -/
lemma modal_integrableOn_shift {f : ℝ → ℂ} (hf : IntegrableOn f (Set.Ioi 0)) {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun t => f (t + s)) (Set.Ioi 0) := by
  have h := (measurePreserving_add_right volume s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s) (f := f) (s := Set.Ioi s)
  have hpre : (fun t : ℝ => t + s) ⁻¹' Set.Ioi s = Set.Ioi 0 := by
    ext t; simp
  rw [hpre] at h
  exact h.2 (hf.mono_set (Set.Ioi_subset_Ioi hs))

/-- Helper (l12:pro:converse): `‖e^{λt}‖ = e^{Re λ · t}`. -/
lemma modal_norm_cexp_mul (l : ℂ) (t : ℝ) : ‖Complex.exp (l * t)‖ = Real.exp (l.re * t) := by
  rw [Complex.norm_exp]; simp

set_option linter.flexible false in
/-- Helper (l12:pro:converse): for `λ ≠ μ` some `s > 0` has `e^{λs} ≠ e^{μs}`. -/
lemma modal_exists_exp_ne {l μ : ℂ} (h : l ≠ μ) :
    ∃ s : ℝ, 0 < s ∧ Complex.exp (l * s) ≠ Complex.exp (μ * s) := by
  set z := l - μ with hz
  have hz0 : z ≠ 0 := sub_ne_zero.2 h
  by_cases him : z.im = 0
  · refine ⟨1, one_pos, fun he => ?_⟩
    have h1 := congrArg (fun w => ‖w‖) he
    rw [modal_norm_cexp_mul, modal_norm_cexp_mul] at h1
    have hre := Real.exp_injective h1
    simp only [mul_one] at hre
    exact hz0 (Complex.ext (by simp [hz, hre]) him)
  · refine ⟨1 / (2 * Real.pi * (|z.im| + 1)), by positivity, fun he => ?_⟩
    set s : ℝ := 1 / (2 * Real.pi * (|z.im| + 1)) with hs
    have hs0 : 0 < s := by positivity
    have h1 : Complex.exp (z * s) = 1 := by
      rw [hz, sub_mul, Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
    obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h1
    have h2 := congrArg Complex.im hN
    simp at h2
    -- h2 : z.im * s = N * (2 * Real.pi)
    have h3 : |z.im * s| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hs0, hs]
      have hp : 0 < 2 * Real.pi * (|z.im| + 1) := by positivity
      rw [mul_one_div, div_lt_iff₀ hp]
      have h9 : 9 < Real.pi * Real.pi := by nlinarith [Real.pi_gt_three]
      nlinarith [abs_nonneg z.im, Real.pi_pos]
    have hN0 : N = 0 := by
      by_contra hN0
      have h4 : (1 : ℝ) ≤ |(N : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
      rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h3
      nlinarith [Real.pi_pos]
    rw [hN0] at h2
    simp at h2
    rcases h2 with h2 | h2
    · exact him h2
    · exact hs0.ne' h2

set_option linter.flexible false in
/-- Helper (l12:pro:converse): if `c_i e^{λ_i t} + ∑_{k ∈ S} c_k e^{λ_k t}` (distinct `λ`) is
integrable on `(0, ∞)` and `Re λ_i ≥ 0`, then `c_i = 0`. -/
lemma modal_coeff_eq_zero (lam : Fin n → ℂ) (hlam : Function.Injective lam) (i : Fin n)
    (hi : 0 ≤ (lam i).re) (S : Finset (Fin n)) :
    i ∉ S → ∀ c : Fin n → ℂ, IntegrableOn (fun t : ℝ => c i * Complex.exp (lam i * t) +
      ∑ k ∈ S, c k * Complex.exp (lam k * t)) (Set.Ioi 0) → c i = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ c h
    simp only [Finset.sum_empty, add_zero] at h
    by_contra hc
    have hconst : IntegrableOn (fun _ : ℝ => ‖c i‖) (Set.Ioi 0) := by
      refine Integrable.mono' h.norm aestronglyMeasurable_const
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, modal_norm_cexp_mul]
      have : 1 ≤ Real.exp ((lam i).re * t) :=
        Real.one_le_exp (mul_nonneg hi (le_of_lt ht))
      nlinarith [norm_nonneg (c i)]
    rw [integrableOn_const_iff] at hconst
    rcases hconst with h0 | h0
    · simp at h0; exact hc h0
    · simp at h0
  | insert j S hj ih =>
    intro hiS c h
    have hij : i ≠ j := fun e => hiS (e ▸ Finset.mem_insert_self _ _)
    have hiS' : i ∉ S := fun e => hiS (Finset.mem_insert_of_mem e)
    obtain ⟨s, hs, hne⟩ := modal_exists_exp_ne (hlam.ne hij)
    set c' : Fin n → ℂ := fun k => c k * (Complex.exp (lam k * s) - Complex.exp (lam j * s))
    have he : ∀ k (t : ℝ), Complex.exp (lam k * ((t + s : ℝ) : ℂ)) =
        Complex.exp (lam k * s) * Complex.exp (lam k * t) := fun k t => by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have hint : IntegrableOn (fun t : ℝ => c' i * Complex.exp (lam i * t) +
        ∑ k ∈ S, c' k * Complex.exp (lam k * t)) (Set.Ioi 0) := by
      refine ((modal_integrableOn_shift h hs.le).sub
        (h.const_mul (Complex.exp (lam j * s)))).congr_fun
        (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply, Finset.sum_insert hj, he]
      have hsum : ∑ k ∈ S, c' k * Complex.exp (lam k * t) =
          ∑ k ∈ S, c k * (Complex.exp (lam k * s) * Complex.exp (lam k * t)) -
            Complex.exp (lam j * s) * ∑ k ∈ S, c k * Complex.exp (lam k * t) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [c']; ring
      rw [hsum]
      simp only [c']
      ring
    have h0 := ih hiS' c' hint
    simp only [c', mul_eq_zero, sub_eq_zero] at h0
    exact h0.resolve_right hne

set_option linter.flexible false in
/-- Helper (l12:pro:converse): entries of the complexified impulse response as a sum of modes. -/
lemma modal_impulse_entry (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (lam : Fin n → ℂ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : IsUnit V.det) (hAV : toℂ A * V = V * diagonal lam) (t : ℝ) (a : Fin p) (b : Fin m) :
    (((C * expm A t * B) a b : ℝ) : ℂ) = ∑ i, Complex.exp (lam i * t) *
      (toℂ C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * toℂ B) a b := by
  have hA : toℂ A = V * diagonal lam * V⁻¹ := by
    rw [← hAV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
  have h1 : (((C * expm A t * B) a b : ℝ) : ℂ) = (toℂ (C * expm A t * B)) a b := rfl
  rw [h1, toℂ_mul, toℂ_mul, toℂ_expm, show NormedSpace.exp ((t : ℂ) • toℂ A) =
    V * diagonal (fun i => NormedSpace.exp ((t : ℂ) * lam i)) * V⁻¹ from
    exp_diag (toℂ A) V lam hV hA t]
  have h2 : V * diagonal (fun i => NormedSpace.exp ((t : ℂ) * lam i)) * V⁻¹ =
      ∑ i, Complex.exp (lam i * t) • vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
    simp [mul_comm, mul_left_comm]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- `l12:pro:converse` (part: (ii)) If `A` has `n` distinct eigenvalues `λᵢ` with eigenvectors `vᵢ`
(the columns of `V`) and left eigenvectors `wᵢᵀ` (the rows of `V⁻¹`), the system is BIBO stable iff
`Re λᵢ < 0` for every `i` with `Cvᵢwᵢᵀ B ≠ 0`.
DECISION: `AV = V diag(λ)` with `V` invertible over `ℂ`, `λ` injective; `C`, `B` enter as
`toℂ C`, `toℂ B`.
The book derives the "only if" half from `l15:cor:bibo`; the Lean proof argues directly
from the modal expansion `h(t) = ∑ e^{λᵢt} Cvᵢwᵢᵀ B`. -/
theorem isHurwitz_of_isBIBOStable_distinct (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V.det)
    (hAV : toℂ A * V = V * diagonal lam) :
    IsBIBOStable A B C D ↔ ∀ i : Fin n,
      toℂ C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * toℂ B ≠ 0 → (lam i).re < 0 := by
  set G : Fin n → Matrix (Fin p) (Fin m) ℂ :=
    fun i => toℂ C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * toℂ B with hG
  have hent := modal_impulse_entry A B C lam V hV hAV
  have hc : Continuous fun t => C * expm A t * B := continuous_impulse A B C
  have hcab : ∀ a b, Continuous fun t => (C * expm A t * B) a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hc)
  rw [isBIBOStable_iff_integrableOn_matNormInf]
  constructor
  · intro hint i hGi
    by_contra hre
    push Not at hre
    apply hGi
    ext a b
    have hab : IntegrableOn (fun t => (C * expm A t * B) a b) (Set.Ioi 0) := by
      refine Integrable.mono' hint (hcab a b).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      exact (Finset.single_le_sum (f := fun j => |(C * expm A t * B) a j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ b)).trans
        (le_ciSup (f := fun i => ∑ j, |(C * expm A t * B) i j|) (Set.finite_range _).bddAbove a)
    have hcx : IntegrableOn (fun t : ℝ => G i a b * Complex.exp (lam i * t) +
        ∑ k ∈ Finset.univ.erase i, G k a b * Complex.exp (lam k * t)) (Set.Ioi 0) := by
      refine hab.ofReal.congr_fun (fun t _ => ?_) measurableSet_Ioi
      refine (hent t a b).trans ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    simpa using
      modal_coeff_eq_zero lam hlam i hre _ (Finset.notMem_erase i _) (fun k => G k a b) hcx
  · intro h
    have hdom : IntegrableOn (fun t => ∑ a, ∑ b, ∑ i, Real.exp ((lam i).re * t) * ‖G i a b‖)
        (Set.Ioi 0) := by
      refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun i _ => ?_
      by_cases hGi : G i = 0
      · simp [hGi]
      · exact (integrableOn_exp_mul_Ioi (h i hGi) 0).mul_const _
    refine Integrable.mono' hdom
      (continuous_matNormInf.comp hc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (matNormInf_nonneg _)]
    refine (matNormInf_le_sum _).trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum
      fun b _ => ?_)
    have h1 : |(C * expm A t * B) a b| = ‖(((C * expm A t * B) a b : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hent]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, modal_norm_cexp_mul]

/-- `l12:thm:dtbibo` (part: time-varying) The discrete-time system is uniformly BIBO stable iff
there are `β`, `d` with `∑_{τ=t₀}^{t-1} ‖H(t, τ)‖_∞ ≤ β` for all `t > t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d`.
DECISION: integer times; the bound on `D(t)` for `t ≥ 0` (as l12:thm:biboltv). -/
theorem isUniformlyBIBOStableDT_iff_kernel_bound (A : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℤ → Matrix (Fin p) (Fin n) ℝ) (D : ℤ → Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStableDT A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ < t →
        ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) ≤ β) ∧
      ∀ t : ℤ, 0 ≤ t → matNormInf (D t) ≤ d := by
  constructor
  · rintro ⟨η, hη⟩
    have hη0 : 0 ≤ η := by
      have := hη 0 le_rfl (fun _ => 0) 1 (fun _ _ => by simp) 0 le_rfl
      simpa using (norm_nonneg _).trans this
    refine ⟨p * η, η, fun t₀ t ht₀ htt => ?_, fun t ht => ?_⟩
    · -- row-by-row sign inputs
      have hrow : ∀ i, ∑ τ ∈ Finset.Ico t₀ t, ∑ j, |dtImpulseResponse A B C t τ i j| ≤ η := by
        intro i
        set u : ℤ → Fin m → ℝ := fun τ =>
          if τ < t then rowSign (dtImpulseResponse A B C t τ) i else 0 with hu
        have hub : ∀ s, t₀ ≤ s → ‖u s‖ ≤ 1 := fun s _ => by
          simp only [hu]
          split_ifs
          · exact norm_rowSign_le _ _
          · simp
        have hy := hη t₀ ht₀ u 1 hub t htt.le
        have hyi : dtZeroStateOutput A B C D t₀ u t i =
            ∑ τ ∈ Finset.Ico t₀ t, ∑ j, |dtImpulseResponse A B C t τ i j| := by
          simp only [dtZeroStateOutput, Pi.add_apply, hu, lt_irrefl, ite_false, mulVec_zero,
            Pi.zero_apply, add_zero, Finset.sum_apply]
          refine Finset.sum_congr rfl fun τ hτ => ?_
          simp only [(Finset.mem_Ico.1 hτ).2, ite_true, mulVec_rowSign]
        calc _ = dtZeroStateOutput A B C D t₀ u t i := hyi.symm
          _ ≤ ‖dtZeroStateOutput A B C D t₀ u t‖ := (le_abs_self _).trans (norm_le_pi_norm _ i)
          _ ≤ η := by simpa using hy
      calc ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ)
          ≤ ∑ τ ∈ Finset.Ico t₀ t, ∑ i, ∑ j, |dtImpulseResponse A B C t τ i j| :=
            Finset.sum_le_sum fun τ _ => matNormInf_le_sum _
        _ = ∑ i, ∑ τ ∈ Finset.Ico t₀ t, ∑ j, |dtImpulseResponse A B C t τ i j| :=
            Finset.sum_comm
        _ ≤ ∑ _i : Fin p, η := Finset.sum_le_sum fun i _ => hrow i
        _ = p * η := by simp
    · refine Real.iSup_le (fun i => ?_) hη0
      set u : ℤ → Fin m → ℝ := fun τ => if τ = t then rowSign (D t) i else 0 with hu
      have hub : ∀ s, t ≤ s → ‖u s‖ ≤ 1 := fun s _ => by
        simp only [hu]
        split_ifs
        · exact norm_rowSign_le _ _
        · simp
      have hy := hη t ht u 1 hub t le_rfl
      have hyi : dtZeroStateOutput A B C D t u t i = ∑ j, |D t i j| := by
        simp [dtZeroStateOutput, hu, mulVec_rowSign]
      calc _ = dtZeroStateOutput A B C D t u t i := hyi.symm
        _ ≤ ‖dtZeroStateOutput A B C D t u t‖ := (le_abs_self _).trans (norm_le_pi_norm _ i)
        _ ≤ η := by simpa using hy
  · rintro ⟨β, d, hβ, hd⟩
    have hβ0 : 0 ≤ β := (Finset.sum_nonneg fun τ _ => matNormInf_nonneg _).trans
      (hβ 0 1 le_rfl one_pos)
    have hd0 : 0 ≤ d := (matNormInf_nonneg _).trans (hd 0 le_rfl)
    refine ⟨β + d, fun t₀ ht₀ u M hM t ht => ?_⟩
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ le_rfl)
    have hsum : ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) ≤ β := by
      rcases ht.eq_or_lt with h | h
      · rw [h, Finset.Ico_self, Finset.sum_empty]; exact hβ0
      · exact hβ t₀ t ht₀ h
    simp only [dtZeroStateOutput]
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ β * M + d * M := add_le_add ?_ ?_
      _ = (β + d) * M := by ring
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ τ ∈ Finset.Ico t₀ t, ‖dtImpulseResponse A B C t τ *ᵥ u τ‖
          ≤ ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) * M :=
            Finset.sum_le_sum fun τ hτ => (norm_mulVec_le_matNormInf _ _).trans
              (mul_le_mul_of_nonneg_left (hM τ (Finset.mem_Ico.1 hτ).1) (matNormInf_nonneg _))
        _ = (∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ)) * M :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ β * M := mul_le_mul_of_nonneg_right hsum hM0
    · exact (norm_mulVec_le_matNormInf _ _).trans
        (mul_le_mul (hd t (ht₀.trans ht)) (hM t ht) (norm_nonneg _) hd0)

/-- Helper (l12:thm:dtbibo): the transition matrix of a constant `A` is a power of `A`. -/
theorem dtSTM_const (A : Matrix (Fin n) (Fin n) ℝ) (t τ : ℤ) :
    dtSTM (fun _ => A) t τ = A ^ (t - τ).toNat := by
  simp [dtSTM_eq_map, List.map_const', List.prod_replicate]

/-- Helper (l12:thm:dtbibo): for constant coefficients the kernel sum over `[t₀, t)` is the
partial sum `∑_{k < t - t₀} ‖CA^kB‖_∞`. -/
theorem sum_matNormInf_dtImpulseResponse_const (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (t₀ t : ℤ) :
    ∑ τ ∈ Finset.Ico t₀ t,
        matNormInf (dtImpulseResponse (fun _ => A) (fun _ => B) (fun _ => C) t τ) =
      ∑ k ∈ Finset.range (t - t₀).toNat, matNormInf (C * A ^ k * B) := by
  simp only [dtImpulseResponse, dtSTM_const]
  refine Finset.sum_nbij' (fun τ => (t - (τ + 1)).toNat) (fun k : ℕ => t - 1 - k)
    (fun τ hτ => ?_) (fun k hk => ?_) (fun τ hτ => ?_) (fun k hk => ?_) (fun τ _ => rfl)
  · simp only [Finset.mem_Ico, Finset.mem_range] at hτ ⊢; omega
  · simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
  · simp only [Finset.mem_Ico] at hτ; omega
  · simp only [Finset.mem_range] at hk; omega

/-- Helper (l12:thm:dtbibo): the constant-coefficient discrete-time system is uniformly BIBO
stable iff `∑_k ‖CA^kB‖_∞` converges. -/
theorem isUniformlyBIBOStableDT_const_iff_summable_matNormInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (D : Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
      Summable (fun k : ℕ => matNormInf (C * A ^ k * B)) := by
  have hg0 : ∀ k : ℕ, 0 ≤ matNormInf (C * A ^ k * B) := fun k => matNormInf_nonneg _
  rw [isUniformlyBIBOStableDT_iff_kernel_bound]
  simp only [sum_matNormInf_dtImpulseResponse_const]
  constructor
  · rintro ⟨β, d, hβ, -⟩
    refine summable_of_sum_range_le (c := β) hg0 fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have := hβ 0 1 le_rfl one_pos
      simp only [Finset.sum_range_zero]
      exact (Finset.sum_nonneg fun k _ => hg0 k).trans this
    · have := hβ 0 N le_rfl (by exact_mod_cast hN)
      simpa using this
  · intro hs
    exact ⟨∑' k, matNormInf (C * A ^ k * B), matNormInf D,
      fun t₀ t _ _ => hs.sum_le_tsum _ fun k _ => hg0 k, fun _ _ => le_rfl⟩

/-- `l12:thm:dtbibo` (part: LTI) For `x(t + 1) = Ax(t) + Bu(t)`, `y = Cx + Du` the criterion is
`∑_{k ≥ 0} ‖CA^kB‖ < ∞`, which holds in particular whenever every eigenvalue of `A` lies in
the open unit disk.
DECISION: `‖·‖` is any fixed norm on `p × m` matrices (`∀ N, IsNorm N`, as in `bibo_lti`). DECISION:
the LTI system is the time-varying one with constant
coefficients; "`< ∞`" is `Summable`; the unit-disk condition is `IsSchur A` (approved). -/
theorem isUniformlyBIBOStableDT_const_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    ∀ N : Matrix (Fin p) (Fin m) ℝ → ℝ, IsNorm N →
      (IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
        Summable (fun k : ℕ => N (C * A ^ k * B))) ∧
      (IsSchur A → Summable (fun k : ℕ => N (C * A ^ k * B))) := by
  intro N hN
  obtain ⟨c₁, hc₁, h₁⟩ := hN.exists_le_matNormInf
  obtain ⟨c₂, hc₂, h₂⟩ := hN.exists_matNormInf_le
  have hiff : Summable (fun k : ℕ => matNormInf (C * A ^ k * B)) ↔
      Summable (fun k : ℕ => N (C * A ^ k * B)) :=
    ⟨fun h => (h.mul_left c₁).of_nonneg_of_le (fun k => hN.1 _) fun k => h₁ _,
      fun h => (h.mul_left c₂).of_nonneg_of_le (fun k => matNormInf_nonneg _) fun k => h₂ _⟩
  refine ⟨(isUniformlyBIBOStableDT_const_iff_summable_matNormInf A B C D).trans hiff,
    fun hA => hiff.1 ?_⟩
  have hT := (tfae_isAsymptoticallyStableDT_linear A).1.out 3 2
  obtain ⟨M, ρ, -, hρ0, hρ1, hb⟩ := (tfae_isAsymptoticallyStableDT_linear A).2 (hT.1 hA)
  refine (((summable_geometric_of_lt_one hρ0.le hρ1).mul_left
    (matNormInf C * ((n * n : ℝ) * M) * matNormInf B))).of_nonneg_of_le
    (fun k => matNormInf_nonneg _) fun k => ?_
  have hC0 := matNormInf_nonneg C
  have hB0 := matNormInf_nonneg B
  have he : matNormInf (A ^ k) ≤ (n * n : ℝ) * (M * ρ ^ k) :=
    (matNormInf_le_mul_matNorm2 _).trans (mul_le_mul_of_nonneg_left (hb k) (by positivity))
  calc matNormInf (C * A ^ k * B) ≤ matNormInf (C * A ^ k) * matNormInf B :=
        matNormInf_mul_le _ _
    _ ≤ matNormInf C * matNormInf (A ^ k) * matNormInf B :=
        mul_le_mul_of_nonneg_right (matNormInf_mul_le _ _) hB0
    _ ≤ matNormInf C * ((n * n : ℝ) * (M * ρ ^ k)) * matNormInf B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC0) hB0
    _ = matNormInf C * ((n * n : ℝ) * M) * matNormInf B * ρ ^ k := by ring

/-- `l12:def:iss` Input-to-state stability (the `IsISS`: constants `M ≥ 1`, `μ > 0`,
`γ ≥ 0` with `‖x(t)‖ ≤ Me^{-μ(t - t₀)}‖x(t₀)‖ + γ‖u‖_∞` for every solution, every `x(t₀)`, every
bounded input, `t ≥ t₀ ≥ 0`; `γ` an ISS gain) and bounded-input, bounded-state (the
`IsBIBS`: `‖x(t)‖ ≤ γ‖u‖_∞` along the zero-state response).
DECISION: Euclidean norms (the book leaves the norm free; the notions do not depend on it). -/
theorem isISS_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) :
    (IsISS A B ↔ ∃ M μ γ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 ≤ γ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ U : ℝ, (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) →
        ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x →
          ∀ t, t₀ ≤ t → √(x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) + γ * U) ∧
    (IsBIBS A B ↔ ∃ γ : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ U : ℝ, (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) →
        ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = 0 →
          ∀ t, t₀ ≤ t → √(x t ⬝ᵥ x t) ≤ γ * U) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- `l12:thm:iss` (part: (i)–(iii)) For `ẋ = A(t)x + B(t)u` with `‖B(t)‖₂ ≤ b` for `t ≥ 0`:
(i) if `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` (UES), the system is ISS in the `2`-norm with the same `M`, `μ`
and `γ = Mb/μ`; (ii) conversely, ISS implies UES; (iii) if it is ISS in the `2`-norm with gain `γ`
and `‖C(t)‖₂ ≤ c`, `‖D(t)‖₂ ≤ d`, then `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is uniformly BIBO
stable with gain at most `cγ + d`.
DECISION: coefficients piecewise continuous on `[0, ∞)`; UES as its transition-matrix bound with
`μ > 0` (in (ii), in the `2`-norm); "ISS in the `2`-norm with gain `γ`" is `IsISSWith` with
Euclidean norms and some `M ≥ 1`, `μ > 0`; the gain in (iii) is measured in the `2`-norm. -/
theorem isISSWith_of_stm_exp_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b) :
    (∀ M μ : ℝ, 0 < μ →
      (∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) →
      IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ (M * b / μ)) ∧
    (IsISS A B → ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) ∧
    (∀ (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (M μ γ c d : ℝ),
      IsPiecewiseContinuousOn (Set.Ici 0) C → IsPiecewiseContinuousOn (Set.Ici 0) D →
      1 ≤ M → 0 < μ → IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ →
      (∀ t : ℝ, 0 ≤ t → matNorm2 (C t) ≤ c) → (∀ t : ℝ, 0 ≤ t → matNorm2 (D t) ≤ d) →
      IsUniformlyBIBOStable A B C D ∧
      IsUniformBIBOGainBound A B C D (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) (c * γ + d)) := by
  have hb0 : 0 ≤ b := (matNorm2_nonneg_rect _).trans (hb 0 le_rfl)
  have hsub : ∀ {t₀ : ℝ}, 0 ≤ t₀ → Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := fun h => Set.Ici_subset_Ici.2 h
  refine ⟨fun M μ hμ hΦ => ?_, fun hiss => ?_, fun C D M μ γ c d hC hD hM hμ hiss hc hd => ?_⟩
  · have hM0 : 0 ≤ M := by
      have := hΦ 0 0 le_rfl le_rfl
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
      exact (matNorm2_nonneg _).trans this
    intro t₀ ht₀ u hu U hU x hx t ht
    have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
    have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u
      (hA.mono (hsub ht₀)) (hB.mono (hsub ht₀)) hu t₀ Set.self_mem_Ici (x t₀)
    dsimp only at hvc
    rw [hvc.2 x (by rwa [Set.inter_self]) rfl t ht ht]
    refine (sqrt_dotProduct_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (sqrt_mulVec_le_matNorm2 _ _).trans
        (mul_le_mul_of_nonneg_right (hΦ t t₀ ht₀ ht) (Real.sqrt_nonneg _))
    · have hI := sqrt_intervalIntegral_le ht (g := fun τ => stm A t τ *ᵥ (B τ *ᵥ u τ))
        (h := fun τ => M * b * U * Real.exp (-μ * (t - τ))) (fun τ hτ => ?_)
        ((by fun_prop : Continuous fun τ =>
          M * b * U * Real.exp (-μ * (t - τ))).intervalIntegrable _ _)
      · refine hI.trans ((integral_exp_le (mul_nonneg (mul_nonneg hM0 hb0) hU0) hμ ht).trans
          (le_of_eq ?_))
        ring
      · have hτ0 : 0 ≤ τ := ht₀.trans hτ.1
        have he := (Real.exp_pos (-μ * (t - τ))).le
        calc Real.sqrt ((stm A t τ *ᵥ (B τ *ᵥ u τ)) ⬝ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ)))
            ≤ matNorm2 (stm A t τ) * Real.sqrt ((B τ *ᵥ u τ) ⬝ᵥ (B τ *ᵥ u τ)) :=
              sqrt_mulVec_le_matNorm2 _ _
          _ ≤ (M * Real.exp (-μ * (t - τ))) * (b * U) :=
              mul_le_mul (hΦ t τ hτ0 hτ.2) ((sqrt_mulVec_le_matNorm2_rect _ _).trans
                (mul_le_mul (hb τ hτ0) (hU τ hτ.1) (Real.sqrt_nonneg _) hb0))
                (Real.sqrt_nonneg _) (mul_nonneg hM0 he)
          _ = M * b * U * Real.exp (-μ * (t - τ)) := by ring
  · obtain ⟨M, μ, γ, hM, hμ, -, h⟩ := hiss
    refine ⟨M, μ, hμ, fun t τ hτ hτt =>
      matNorm2_le_of_bound _ _ (by positivity) fun v => ?_⟩
    have hsol : IsLTVForcedSolutionOn (Set.Ici τ) A B (fun _ => 0) (fun s => stm A s τ *ᵥ v) := by
      obtain ⟨hc, S, hS, hd⟩ := isLTVSolutionOn_stm_mulVec hA hτ v
      exact ⟨hc, S, hS, fun s hs hsS => by simpa using hd s hs hsS⟩
    have := h τ hτ (fun _ => 0) (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 0
      (fun _ _ => by simp) _ hsol t hτt
    simpa [stm_self] using this
  · have hc0 : 0 ≤ c := (matNorm2_nonneg_rect _).trans (hc 0 le_rfl)
    have hd0 : 0 ≤ d := (matNorm2_nonneg_rect _).trans (hd 0 le_rfl)
    have hγ0 : 0 ≤ γ := by
      have := hiss 0 le_rfl (fun _ => 0)
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1 (fun _ _ => by simp)
        (fun _ => 0)
        ⟨continuousOn_const, ∅, by simp, fun s _ _ => by simpa using hasDerivWithinAt_const _ _ _⟩
        0 le_rfl
      simpa using this
    have hgain : IsUniformBIBOGainBound A B C D (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
        (c * γ + d) := by
      intro t₀ ht₀ u hu U hU t ht
      have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u
        (hA.mono (hsub ht₀)) (hB.mono (hsub ht₀)) hu t₀ Set.self_mem_Ici 0
      dsimp only at hvc
      obtain ⟨⟨hxf, hxf0⟩, -⟩ := hvc
      set xf : ℝ → Fin n → ℝ := fun t => stm A t t₀ *ᵥ 0 + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)
      rw [Set.inter_self] at hxf
      have hxf0' : xf t₀ = 0 := hxf0
      have key := (ltvZeroStateOutput_eq A B C D t₀ (hA.mono (hsub ht₀)) (hB.mono (hsub ht₀))
        (hC.mono (hsub ht₀)) (hD.mono (hsub ht₀)) u hu xf hxf hxf0').2 t ht
      have hx := hiss t₀ ht₀ u hu U hU xf hxf t ht
      simp only [hxf0', dotProduct_zero, Real.sqrt_zero, mul_zero, zero_add] at hx
      beta_reduce
      simp only [ltvZeroStateOutput]
      rw [← key]
      refine (sqrt_dotProduct_add_le _ _).trans ?_
      calc _ ≤ c * √(xf t ⬝ᵥ xf t) + d * √(u t ⬝ᵥ u t) :=
            add_le_add ((sqrt_mulVec_le_matNorm2_rect _ _).trans
              (mul_le_mul_of_nonneg_right (hc t (ht₀.trans ht)) (Real.sqrt_nonneg _)))
              ((sqrt_mulVec_le_matNorm2_rect _ _).trans
              (mul_le_mul_of_nonneg_right (hd t (ht₀.trans ht)) (Real.sqrt_nonneg _)))
        _ ≤ c * (γ * U) + d * U :=
            add_le_add (mul_le_mul_of_nonneg_left hx hc0) (mul_le_mul_of_nonneg_left (hU t ht) hd0)
        _ = (c * γ + d) * U := by ring
    refine ⟨⟨(c * γ + d) * Real.sqrt m, fun t₀ ht₀ u hu U hU t ht => ?_⟩, hgain⟩
    have hU' : ∀ s, t₀ ≤ s → √(u s ⬝ᵥ u s) ≤ Real.sqrt m * U := fun s hs =>
      (sqrt_dotProduct_self_le_sqrt_card_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (hU s hs) (Real.sqrt_nonneg _))
    calc ‖ltvZeroStateOutput A B C D t₀ u t‖
        ≤ √(ltvZeroStateOutput A B C D t₀ u t ⬝ᵥ ltvZeroStateOutput A B C D t₀ u t) :=
          norm_le_sqrt_dotProduct_self _
      _ ≤ (c * γ + d) * (Real.sqrt m * U) := hgain t₀ ht₀ u hu _ hU' t ht
      _ = (c * γ + d) * Real.sqrt m * U := by ring

/-- `l12:thm:iss` (part: LTI) In particular, for `ẋ = Ax + Bu`: `A` is Hurwitz iff the system is
input-to-state stable, and in that case it is bounded-input, bounded-state. -/
theorem isISSWith_const_of_expm_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B)) ∧
    (IsHurwitz A → IsBIBS (fun _ => A) (fun _ => B)) := by
  have hcA : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcB : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hiss := isISSWith_of_stm_exp_bound (p := 0) (fun _ => A) (fun _ => B) hcA hcB (matNorm2 B)
    (fun _ _ => le_rfl)
  have hH : IsHurwitz A → ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ IsISSWith (fun _ => A) (fun _ => B)
      (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ (M * matNorm2 B / μ) := by
    intro hA
    obtain ⟨M, μ, hM, hμ, hb⟩ := exists_matNorm2_expm_le_of_isHurwitz A hA
    exact ⟨M, μ, hM, hμ, hiss.1 M μ hμ fun t τ _ hτt => by
      rw [stm_const_eq_expm]; exact hb _ (sub_nonneg.2 hτt)⟩
  refine ⟨⟨fun hA => ?_, fun h => ?_⟩, fun hA => ?_⟩
  · obtain ⟨M, μ, hM, hμ, h⟩ := hH hA
    exact ⟨M, μ, _, hM, hμ,
      div_nonneg (mul_nonneg (by linarith) (matNorm2_nonneg_rect B)) hμ.le, h⟩
  · obtain ⟨M, μ, hμ, hb⟩ := hiss.2.1 h
    have hlim : Tendsto (fun t => M * Real.exp (-μ * t)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hμ)).const_mul M
      simpa [neg_mul] using this
    have ht : Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => matNorm2_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hb t 0 le_rfl ht
      rwa [stm_const_eq_expm, sub_zero] at this
    have he := isAsymptoticallyStable_linear_iff_expm_tendsto A
    dsimp only at he
    exact isHurwitz_of_isAsymptoticallyStable A (he.1.2 ht)
  · obtain ⟨M, μ, -, -, h⟩ := hH hA
    refine ⟨M * matNorm2 B / μ, fun t₀ ht₀ u hu U hU x hx hx0 t ht => ?_⟩
    have := h t₀ ht₀ u hu U hU x hx t ht
    rw [hx0] at this
    simpa using this

/-- `l12:cor:ltiiss` For `ẋ = Ax + Bu` the following are equivalent: `A` is Hurwitz; the system is
ISS; the system is ISS for every input matrix `B`. If `A` is Hurwitz with
`‖e^{At}‖₂ ≤ Me^{-μt}`, an ISS gain is `γ = M‖B‖₂/μ`.
DECISION: "every input matrix" ranges over every `B'` with any number of columns; `μ > 0`, the
bound for `t ≥ 0`; "an ISS gain" is: for some `M' ≥ 1`, `μ' > 0`, Euclidean norms. -/
theorem isISS_const_iff_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B)) ∧
    (IsISS (fun _ => A) (fun _ => B) ↔
      ∀ (m' : ℕ) (B' : Matrix (Fin n) (Fin m') ℝ), IsISS (fun _ => A) (fun _ => B')) ∧
    ∀ M μ : ℝ, 0 < μ → IsHurwitz A →
      (∀ t : ℝ, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t)) →
      ∃ M' μ' : ℝ, 1 ≤ M' ∧ 0 < μ' ∧ IsISSWith (fun _ => A) (fun _ => B)
        (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M' μ' (M * matNorm2 B / μ) := by
  have h3 := fun (B' : Matrix (Fin n) (Fin m) ℝ) => isISSWith_const_of_expm_bound A B'
  refine ⟨(h3 B).1, ⟨fun h m' B' => (isISSWith_const_of_expm_bound A B').1.1
    ((h3 B).1.2 h), fun h => h m B⟩, fun M μ hμ _ hb => ?_⟩
  have hcA : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcB : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have h := (isISSWith_of_stm_exp_bound (p := 0) (fun _ => A) (fun _ => B) hcA hcB (matNorm2 B)
    (fun _ _ => le_rfl)).1 M μ hμ fun t τ _ hτt => by
      rw [stm_const_eq_expm]; exact hb _ (sub_nonneg.2 hτt)
  refine ⟨max M 1, μ, le_max_right _ _, hμ, fun t₀ ht₀ u hu U hU x hx t ht => ?_⟩
  have h' := h t₀ ht₀ u hu U hU x hx t ht
  beta_reduce at h' ⊢
  calc √(x t ⬝ᵥ x t)
      ≤ M * Real.exp (-μ * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) + M * matNorm2 B / μ * U := h'
    _ ≤ max M 1 * Real.exp (-μ * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) + M * matNorm2 B / μ * U := by
      gcongr
      exact le_max_left _ _

/-- Helper (l12:thm:isslyap): the derivative within a set of the quadratic form `x(t)ᵀ P x(t)`
for a symmetric `P` is `2 x(t)ᵀ P x'(t)`. -/
theorem hasDerivWithinAt_dotProduct_mulVec_self {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ}
    {s : Set ℝ} {t : ℝ} (P : Matrix (Fin n) (Fin n) ℝ) (hPt : Pᵀ = P)
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun r => x r ⬝ᵥ (P *ᵥ x r)) (2 * (x t ⬝ᵥ (P *ᵥ x'))) s t := by
  have hPx : HasDerivWithinAt (fun r => P *ᵥ x r) (P *ᵥ x') s t := by
    refine hasDerivWithinAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact HasDerivWithinAt.fun_sum fun j _ => (hasDerivWithinAt_pi.1 hx j).const_mul (P i j)
  have h : HasDerivWithinAt (fun r => ∑ i, x r i * (P *ᵥ x r) i)
      (∑ i, (x' i * (P *ᵥ x t) i + x t i * (P *ᵥ x') i)) s t :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (hasDerivWithinAt_pi.1 hx i).mul (hasDerivWithinAt_pi.1 hPx i)
  have hsym : x' ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ (P *ᵥ x') := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt, dotProduct_comm]
  have hd : x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x') = 2 * (x t ⬝ᵥ (P *ᵥ x')) := by
    rw [hsym]; ring
  rw [← hd]
  simpa only [dotProduct, Finset.sum_add_distrib] using h

/-- Helper (l12:thm:isslyap): the Cauchy–Schwarz inequality `v ⬝ w ≤ ‖v‖₂‖w‖₂`. -/
theorem dotProduct_le_sqrt_mul_sqrt {k : ℕ} (v w : Fin k → ℝ) :
    v ⬝ᵥ w ≤ √(v ⬝ᵥ v) * √(w ⬝ᵥ w) := by
  simpa only [dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v w

/-- Helper (l12:thm:isslyap): along `ẋ = Ax + Bu`, with `AᵀP + PA = -Q` and `q‖x‖₂² ≤ xᵀQx`,
`2xᵀP(Ax + Bu) ≤ -q‖x‖₂² + 2‖PB‖₂‖x‖₂‖u‖₂`. -/
theorem lyapunov_iss_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (hPs : Pᵀ = P) (hlyap : Aᵀ * P + P * A = -Q) (q : ℝ)
    (hq : ∀ x : Fin n → ℝ, q * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) ≤
      -q * (x ⬝ᵥ x) + 2 * matNorm2 (P * B) * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := by
  have e1 : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) :=
    calc x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = (A *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by rw [hPs]
      _ = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
          rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hQx : x ⬝ᵥ (Q *ᵥ x) = -(2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x)))) := by
    have h := congrArg (fun M => x ⬝ᵥ (M *ᵥ x)) hlyap
    simp only [add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec,
      e1] at h
    linarith
  have hcs : x ⬝ᵥ (P *ᵥ (B *ᵥ u)) ≤ matNorm2 (P * B) * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := by
    rw [mulVec_mulVec]
    calc x ⬝ᵥ ((P * B) *ᵥ u)
        ≤ √(x ⬝ᵥ x) * √(((P * B) *ᵥ u) ⬝ᵥ ((P * B) *ᵥ u)) := dotProduct_le_sqrt_mul_sqrt _ _
      _ ≤ √(x ⬝ᵥ x) * (matNorm2 (P * B) * √(u ⬝ᵥ u)) := by
          gcongr; exact sqrt_mulVec_le_matNorm2_rect _ _
      _ = matNorm2 (P * B) * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := by ring
  rw [mulVec_add, dotProduct_add]
  have := hq x
  linarith

/-- `l12:thm:isslyap` Let `A` be Hurwitz, `Q = Qᵀ > 0`, `P > 0` with `AᵀP + PA = -Q`,
`λ_min`, `λ_max` the extreme eigenvalues of `P`, `q = λ_min(Q)`. Along every solution of
`ẋ = Ax + Bu`, `V(x) = xᵀPx` has `V̇ ≤ -q‖x‖₂² + 2‖PB‖₂‖x‖₂‖u‖₂`; with `‖u‖_∞` in the Euclidean
norm and `r = (4‖PB‖₂/q)‖u‖_∞`, `‖x(t)‖₂ ≤ √(λ_max/λ_min) max{e^{-(q/(4λ_max))(t - t₀)}‖x(t₀)‖₂, r}`
for all `t ≥ t₀`; in particular the system is ISS with `M = √(λ_max/λ_min)`, `μ = q/(4λ_max)`,
`γ = √(λ_max/λ_min)·4‖PB‖₂/q`.
DECISION: eigenvalue lists with repetition (approved `conv-lyapunov-equation`); `V̇` is the
derivative of `V(x(t))` within `[t₀, ∞)` at every `t` where `x` has derivative `Ax + Bu(t)`;
`‖u‖_∞` as a bound `U`. -/
theorem isISSWith_of_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (hQ : Q.PosDef) (hP : P.PosDef)
    (hlyap : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i))) :
    let lmin := ⨅ i, lamP i
    let lmax := ⨆ i, lamP i
    let q := ⨅ i, lamQ i
    (∀ (t₀ : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → ∀ t, t₀ ≤ t →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici t₀) t →
      ∃ V' : ℝ, HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) V' (Set.Ici t₀) t ∧
        V' ≤ -q * (x t ⬝ᵥ x t) + 2 * matNorm2 (P * B) * √(x t ⬝ᵥ x t) * √(u t ⬝ᵥ u t)) ∧
    (∀ (t₀ U : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x →
      (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) → ∀ t, t₀ ≤ t →
        √(x t ⬝ᵥ x t) ≤ √(lmax / lmin) *
          max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀))
            (4 * matNorm2 (P * B) / q * U)) ∧
    IsISSWith (fun _ => A) (fun _ => B) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
      √(lmax / lmin) (q / (4 * lmax)) (√(lmax / lmin) * (4 * matNorm2 (P * B) / q)) := by
  intro lmin lmax q
  have _ := hA
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs lamQ hlamQ
  have hqi := (definite_eigenvalue_test Q hQs lamQ hlamQ).1.1 hQ
  have hq0 : 0 ≤ q := Real.iInf_nonneg fun i => (hqi i).le
  set c := matNorm2 (P * B)
  have hc0 : 0 ≤ c := matNorm2_nonneg_rect _
  have hpt : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ), 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) ≤
      -q * (x ⬝ᵥ x) + 2 * c * √(x ⬝ᵥ x) * √(u ⬝ᵥ u) :=
    lyapunov_iss_pointwise A B P Q hPs hlyap q fun x => (hbQ x).1
  have part2 : ∀ (t₀ U : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x →
      (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) → ∀ t, t₀ ≤ t →
        √(x t ⬝ᵥ x t) ≤ √(lmax / lmin) *
          max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)) (4 * c / q * U) := by
    intro t₀ U u x hu hx hU t ht
    have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have : IsEmpty (Fin n) := by rw [hn]; infer_instance
      have h0 : x t ⬝ᵥ x t = 0 := by simp [dotProduct]
      rw [h0, Real.sqrt_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left (by positivity))
    have hmin : 0 < lmin :=
      ciInf_pos_of_forall_pos hn lamP ((definite_eigenvalue_test P hPs lamP hlamP).1.1 hP)
    have hmax : 0 < lmax := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    have hqpos : 0 < q := ciInf_pos_of_forall_pos hn lamQ hqi
    obtain ⟨hxc, S, hSfin, hder⟩ := hx
    set r := 4 * c / q * U with hr
    have hr0 : 0 ≤ r := mul_nonneg (div_nonneg (by linarith) hqpos.le) hU0
    set L := lmax * r ^ 2 with hL
    set k := q / (2 * lmax) with hk
    have hk0 : 0 ≤ k := by positivity
    set V : ℝ → ℝ := fun s => x s ⬝ᵥ (P *ᵥ x s)
    have hVc : ContinuousOn V (Set.Ici t₀) :=
      (show Continuous fun v : Fin n → ℝ => v ⬝ᵥ (P *ᵥ v) by fun_prop).comp_continuousOn hxc
    -- above the level `L`, `V` decreases at rate `k`
    have hneg : ∀ s, t₀ ≤ s → L < V s →
        k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))) ≤ 0 := by
      intro s hs hLs
      set w := √(x s ⬝ᵥ x s)
      have hw0 : 0 ≤ w := Real.sqrt_nonneg _
      have hww : w ^ 2 = x s ⬝ᵥ x s := Real.sq_sqrt (dotProduct_self_nonneg_real _)
      have h1 : 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))) ≤
          -q * w ^ 2 + 2 * c * w * √(u s ⬝ᵥ u s) := by
        rw [hww]; exact hpt (x s) (u s)
      have h2 : V s ≤ lmax * w ^ 2 := by rw [hww]; exact (hb (x s)).2
      have hrw : r < w := by
        by_contra h
        push Not at h
        have : w ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hw0 h 2
        have : lmax * w ^ 2 ≤ L := mul_le_mul_of_nonneg_left this hmax.le
        linarith
      have h3 : 2 * c * w * √(u s ⬝ᵥ u s) ≤ 2 * c * w * U :=
        mul_le_mul_of_nonneg_left (hU s hs) (by positivity)
      have h4 : 2 * c * w * U = q * r / 2 * w := by
        rw [hr]; field_simp; ring
      have h5 : k * V s ≤ q / 2 * w ^ 2 :=
        calc k * V s ≤ k * (lmax * w ^ 2) := mul_le_mul_of_nonneg_left h2 hk0
          _ = q / 2 * w ^ 2 := by rw [hk]; field_simp
      have h6 : q * r / 2 * w ≤ q / 2 * w ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hqpos.le (sub_nonneg.2 hrw.le)) hw0]
      linarith
    -- monotonicity of `e^{k(s - t₀)} V(s)` above the level `L`
    have hmono : ∀ a b, t₀ ≤ a → a ≤ b → (∀ s ∈ Set.Ioc a b, L < V s) →
        Real.exp (k * (b - t₀)) * V b ≤ Real.exp (k * (a - t₀)) * V a := by
      intro a b ha hab hLs
      have hsub : Set.Icc a b ⊆ Set.Ici t₀ := fun s hs => Set.mem_Ici.2 (ha.trans hs.1)
      have hpwc : IsPiecewiseContinuousOn (Set.Icc a b) (fun s => (s, x s, u s)) :=
        ((isPiecewiseContinuousOn_of_continuousOn continuousOn_id).prodMk
          ((isPiecewiseContinuousOn_of_continuousOn hxc).prodMk hu)).mono hsub
      have hfi : IntervalIntegrable (fun s => Real.exp (k * (s - t₀)) *
          (k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))))) volume a b :=
        hpwc.intervalIntegrable_comp hab
          (g := fun z : ℝ × (Fin n → ℝ) × (Fin m → ℝ) => Real.exp (k * (z.1 - t₀)) *
            (k * (z.2.1 ⬝ᵥ (P *ᵥ z.2.1)) + 2 * (z.2.1 ⬝ᵥ (P *ᵥ (A *ᵥ z.2.1 + B *ᵥ z.2.2)))))
          (by fun_prop)
      have hgc : ContinuousOn (fun s => Real.exp (k * (s - t₀)) * V s) (Set.Icc a b) :=
        (by fun_prop : Continuous fun s => Real.exp (k * (s - t₀))).continuousOn.mul
          (hVc.mono hsub)
      have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
        (fun s => Real.exp (k * (s - t₀)) * V s)
        (fun s => Real.exp (k * (s - t₀)) *
          (k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))))) hab
        (hSfin a b).countable hgc (fun s hs => by
          have hs0 : t₀ < s := ha.trans_lt hs.1.1
          have hxd := (hder s (Set.mem_Ici.2 hs0.le)
            (fun h => hs.2 ⟨h, Set.Ioo_subset_Icc_self hs.1⟩)).hasDerivAt (Ici_mem_nhds hs0)
          have hVd := (hasDerivWithinAt_dotProduct_mulVec_self P hPs
            hxd.hasDerivWithinAt (s := Set.univ)).hasDerivAt Filter.univ_mem
          have hE : HasDerivAt (fun s => Real.exp (k * (s - t₀)))
              (Real.exp (k * (s - t₀)) * (k * 1)) s :=
            (((hasDerivAt_id s).sub_const t₀).const_mul k).exp
          exact (hE.mul hVd).congr_deriv (by ring)) hfi
      have hle : (∫ s in a..b, Real.exp (k * (s - t₀)) *
          (k * V s + 2 * (x s ⬝ᵥ (P *ᵥ (A *ᵥ x s + B *ᵥ u s))))) ≤ 0 := by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_nonpos measurableSet_Ioc fun s hs =>
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (hneg s (ha.trans hs.1.le) (hLs s hs))
      linarith
    -- the level bound `V(t) ≤ max (e^{-k(t - t₀)} V(t₀)) L`
    have hclaim : V t ≤ max (Real.exp (-k * (t - t₀)) * V t₀) L := by
      by_contra hcon
      push Not at hcon
      have hLt : L < V t := (le_max_right _ _).trans_lt hcon
      have hEt : Real.exp (-k * (t - t₀)) * V t₀ < V t := (le_max_left _ _).trans_lt hcon
      set K := Set.Icc t₀ t ∩ V ⁻¹' Set.Iic L
      rcases K.eq_empty_or_nonempty with hKe | hKne
      · have h := hmono t₀ t le_rfl ht fun s hs => by
          by_contra h
          push Not at h
          have hsK : s ∈ K := ⟨⟨hs.1.le, hs.2⟩, h⟩
          rw [hKe] at hsK
          exact hsK
        rw [sub_self, mul_zero, Real.exp_zero, one_mul] at h
        have h' : V t ≤ Real.exp (-k * (t - t₀)) * V t₀ := by
          rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
          exact h
        linarith
      · have hKc : IsClosed K :=
          (hVc.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc
            isClosed_Iic
        have hKb : BddAbove K := bddAbove_Icc.mono Set.inter_subset_left
        have hs₀ := hKc.csSup_mem hKne hKb
        have h := hmono (sSup K) t hs₀.1.1 hs₀.1.2 fun s hs => by
          by_contra h
          push Not at h
          have hsK : s ∈ K := ⟨⟨hs₀.1.1.trans hs.1.le, hs.2⟩, h⟩
          exact absurd (le_csSup hKb hsK) (not_le.2 hs.1)
        have hVs₀ : V (sSup K) ≤ L := hs₀.2
        have h2 : Real.exp (k * (t - t₀)) * V t ≤ Real.exp (k * (t - t₀)) * L :=
          calc Real.exp (k * (t - t₀)) * V t ≤ Real.exp (k * (sSup K - t₀)) * V (sSup K) := h
            _ ≤ Real.exp (k * (sSup K - t₀)) * L :=
                mul_le_mul_of_nonneg_left hVs₀ (Real.exp_pos _).le
            _ ≤ Real.exp (k * (t - t₀)) * L := by
                gcongr
                exact hs₀.1.2
        have := le_of_mul_le_mul_left h2 (Real.exp_pos _)
        linarith
    -- back to `‖x‖₂`
    set M := max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)) r
    have hM0 : 0 ≤ M := le_max_of_le_left (by positivity)
    have hE : Real.exp (-k * (t - t₀)) = Real.exp (-(q / (4 * lmax)) * (t - t₀)) ^ 2 := by
      rw [sq, ← Real.exp_add, hk]
      congr 1
      field_simp
      ring
    have hx0 : x t₀ ⬝ᵥ x t₀ = √(x t₀ ⬝ᵥ x t₀) ^ 2 :=
      (Real.sq_sqrt (dotProduct_self_nonneg_real _)).symm
    have hA1 : Real.exp (-k * (t - t₀)) * V t₀ ≤ lmax * M ^ 2 := by
      have hV0 : V t₀ ≤ lmax * (x t₀ ⬝ᵥ x t₀) := (hb (x t₀)).2
      calc Real.exp (-k * (t - t₀)) * V t₀
          ≤ Real.exp (-k * (t - t₀)) * (lmax * (x t₀ ⬝ᵥ x t₀)) :=
            mul_le_mul_of_nonneg_left hV0 (Real.exp_pos _).le
        _ = lmax * (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)) ^ 2 := by
            rw [hE, mul_pow, ← hx0]; ring
        _ ≤ lmax * M ^ 2 := by
            gcongr
            exact le_max_left _ _
    have hA2 : L ≤ lmax * M ^ 2 := by
      rw [hL]
      gcongr
      exact le_max_right _ _
    have hxx : x t ⬝ᵥ x t ≤ lmax / lmin * M ^ 2 := by
      have h1 : lmin * (x t ⬝ᵥ x t) ≤ V t := (hb (x t)).1
      have h2 := hclaim.trans (max_le hA1 hA2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hmin]
      linarith
    calc √(x t ⬝ᵥ x t) ≤ √(lmax / lmin * M ^ 2) := Real.sqrt_le_sqrt hxx
      _ = √(lmax / lmin) * M := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM0]
  refine ⟨fun t₀ u x _ _ t _ hxd =>
    ⟨_, hasDerivWithinAt_dotProduct_mulVec_self P hPs hxd, hpt _ _⟩, part2,
    fun t₀ _ u hu U hU x hx t ht => ?_⟩
  have h := part2 t₀ U u x hu hx hU t ht
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
  have hr0 : 0 ≤ 4 * c / q * U := mul_nonneg (div_nonneg (by linarith) hq0) hU0
  have ha0 : 0 ≤ Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) := by positivity
  beta_reduce
  calc √(x t ⬝ᵥ x t)
      ≤ √(lmax / lmin) * max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀))
          (4 * c / q * U) := h
    _ ≤ √(lmax / lmin) * (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) +
          4 * c / q * U) :=
        mul_le_mul_of_nonneg_left (max_le_add_of_nonneg ha0 hr0) (Real.sqrt_nonneg _)
    _ = √(lmax / lmin) * Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) +
          √(lmax / lmin) * (4 * c / q) * U := by ring

/-- `l12:def:l2gain` The `L₂` norm `‖u‖_{L₂} = (∫_{t₀}^∞ ‖u(t)‖₂² dt)^{1/2}`; finite-gain `L₂`
stability (`IsFiniteGainL2Stable`: some `γ` has `‖y‖_{L₂} ≤ γ‖u‖_{L₂}` for every `t₀` and every
`L₂` input, zero state); the smallest such `γ` (the `L₂` gain) exists.
DECISION: "every `t₀`" is every `t₀ ≥ 0`, as in l12:def:bibo and l12:def:iss.
DECISION: the `L₂` gain is the least *nonnegative* bound (with no inputs, `m = 0`, every real `γ`,
negative ones included, is a bound, and the set has no least element). -/
theorem exists_isLeast_l2GainBound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsFiniteGainL2Stable A B C D) :
    ∃ g : ℝ, IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound A B C D γ} g := by
  set S := {γ | 0 ≤ γ ∧ IsL2GainBound A B C D γ}
  obtain ⟨γ, hγ⟩ := h
  have hmono : ∀ γ γ', γ ≤ γ' → IsL2GainBound A B C D γ → IsL2GainBound A B C D γ' :=
    fun γ γ' hle hb t₀ ht₀ u hu hu2 => ⟨(hb t₀ ht₀ u hu hu2).1,
      (hb t₀ ht₀ u hu hu2).2.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))⟩
  have hne : S.Nonempty := ⟨max γ 0, le_max_right _ _, hmono _ _ (le_max_left _ _) hγ⟩
  refine ⟨sInf S, ⟨le_csInf hne fun _ h => h.1, ?_⟩, fun η hη => csInf_le ⟨0, fun _ h => h.1⟩ hη⟩
  intro t₀ ht₀ u hu hu2
  obtain ⟨γ₁, hγ₁⟩ := hne
  refine ⟨(hγ₁.2 t₀ ht₀ u hu hu2).1, ?_⟩
  set U := Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t)
  rcases (Real.sqrt_nonneg _ : 0 ≤ U).eq_or_lt with h0 | hpos
  · have := (hγ₁.2 t₀ ht₀ u hu hu2).2
    have hU : U = 0 := h0.symm
    rw [show Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) = U from rfl, hU, mul_zero] at this
    rw [hU, mul_zero]
    exact this
  · rw [← div_le_iff₀ hpos]
    exact le_csInf ⟨γ₁, hγ₁⟩ fun γ' hγ' => (div_le_iff₀ hpos).2 (hγ'.2 t₀ ht₀ u hu hu2).2

/-- Helper (l12:thm:boundedreal): the derivative of the quadratic form `x(t)ᵀ P x(t)` for a
symmetric `P` is `2 x(t)ᵀ P x'(t)`. -/
theorem hasDerivAt_dotProduct_mulVec_self {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hPt : Pᵀ = P) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (2 * (x t ⬝ᵥ (P *ᵥ x'))) t := by
  have hPx : HasDerivAt (fun s => P *ᵥ x s) (P *ᵥ x') t := by
    refine hasDerivAt_pi.2 fun i => ?_
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 hx j).const_mul (P i j)
  have h : HasDerivAt (fun s => ∑ i, x s i * (P *ᵥ x s) i)
      (∑ i, (x' i * (P *ᵥ x t) i + x t i * (P *ᵥ x') i)) t :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hx i).mul (hasDerivAt_pi.1 hPx i)
  have hsym : x' ⬝ᵥ (P *ᵥ x t) = x t ⬝ᵥ (P *ᵥ x') := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hPt, dotProduct_comm]
  have hd : x' ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ x') = 2 * (x t ⬝ᵥ (P *ᵥ x')) := by
    rw [hsym]; ring
  rw [← hd]
  simpa only [dotProduct, Finset.sum_add_distrib] using h

/-- Helper (l12:thm:boundedreal): the pointwise dissipation inequality
`2 xᵀP(Ax + Bu) ≤ -|Cx|² + γ²|u|²` implied by the bounded-real matrix inequality. -/
theorem boundedReal_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) ≤ -((C *ᵥ x) ⬝ᵥ (C *ᵥ x)) + γ ^ 2 * (u ⬝ᵥ u) := by
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.1
  set v := Bᵀ *ᵥ (P *ᵥ x)
  have e1 : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) :=
    calc x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = (A *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by rw [hPt]
      _ = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
          rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have e2 : x ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ x)) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose]
  have e3 : x ⬝ᵥ (P *ᵥ (B *ᵥ (Bᵀ *ᵥ (P *ᵥ x)))) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, hPt]
  have e4 : x ⬝ᵥ (P *ᵥ (B *ᵥ u)) = v ⬝ᵥ u := by
    rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, hPt]
  have hM : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))) *ᵥ x =
      -(Aᵀ *ᵥ (P *ᵥ x) + P *ᵥ (A *ᵥ x) + Cᵀ *ᵥ (C *ᵥ x) +
        (γ ^ 2)⁻¹ • (P *ᵥ (B *ᵥ (Bᵀ *ᵥ (P *ᵥ x))))) := by
    simp only [neg_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have h0 := hineq.dotProduct_mulVec_nonneg x
  rw [star_trivial, hM, dotProduct_neg, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_eq_mul, e1, e2, e3] at h0
  have hvu : 2 * (v ⬝ᵥ u) ≤ (γ ^ 2)⁻¹ * (v ⬝ᵥ v) + γ ^ 2 * (u ⬝ᵥ u) := by
    have hg : 0 < γ ^ 2 := pow_pos hγ 2
    have hg1 : (γ ^ 2)⁻¹ * γ ^ 2 = 1 := inv_mul_cancel₀ hg.ne'
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have key : (γ ^ 2)⁻¹ * (v i - γ ^ 2 * u i) ^ 2 =
        (γ ^ 2)⁻¹ * (v i * v i) + γ ^ 2 * (u i * u i) - 2 * (v i * u i) := by
      linear_combination (-2 * u i * v i + γ ^ 2 * u i ^ 2) * hg1
    nlinarith [mul_nonneg (inv_nonneg.2 hg.le) (sq_nonneg (v i - γ ^ 2 * u i))]
  rw [mulVec_add, dotProduct_add, e4]
  linarith

/-- Helper (l12:thm:boundedreal): `v ⬝ v ≤ k ‖v‖²` in the sup norm. -/
theorem dotProduct_self_le_card_mul_sq {k : ℕ} (v : Fin k → ℝ) : v ⬝ᵥ v ≤ k * ‖v‖ ^ 2 := by
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin k, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm v i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (v i), abs_mul_abs_self (v i)]
    _ = k * ‖v‖ ^ 2 := by simp

/-- Helper (l12:thm:boundedreal): `‖v‖² ≤ v ⬝ v` (sup norm below the Euclidean norm). -/
theorem sq_norm_le_dotProduct_self {k : ℕ} (v : Fin k → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v) (norm_le_sqrt_dotProduct_self v) 2
    _ = v ⬝ᵥ v := Real.sq_sqrt h0

/-- `l12:thm:boundedreal` For `ẋ = Ax + Bu`, `y = Cx`, `γ > 0`, and `P = Pᵀ ≥ 0` with
`AᵀP + PA + CᵀC + γ⁻²PBBᵀP ≤ 0`: for every `x(t₀) = x₀`, every input and every `T ≥ t₀`,
`∫_{t₀}^T ‖y‖₂² ≤ γ²∫_{t₀}^T ‖u‖₂² + x₀ᵀPx₀`; in particular the zero-state response has
`‖y‖_{L₂} ≤ γ‖u‖_{L₂}`: the `L₂` gain is at most `γ`.
DECISION: inputs piecewise continuous on `[t₀, ∞)`, `x` any solution on `[t₀, ∞)`; `≤ 0` is
`(-·).PosSemidef` (approved `conv-negdef`). -/
theorem isL2GainBound_of_boundedReal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef) :
    (∀ (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → x t₀ = x₀ →
      ∀ T : ℝ, t₀ ≤ T →
        (∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
          γ ^ 2 * (∫ t in t₀..T, u t ⬝ᵥ u t) + x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ := by
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.1
  have part1 : ∀ (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → x t₀ = x₀ →
      ∀ T : ℝ, t₀ ≤ T →
        (∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
          γ ^ 2 * (∫ t in t₀..T, u t ⬝ᵥ u t) + x₀ ⬝ᵥ (P *ᵥ x₀) := by
    intro t₀ x₀ u x hu hx hx0 T hT
    obtain ⟨hxc, S, hSfin, hder⟩ := hx
    have hpwc : IsPiecewiseContinuousOn (Set.Icc t₀ T) (fun t => (x t, u t)) :=
      ((isPiecewiseContinuousOn_of_continuousOn hxc).prodMk hu).mono Set.Icc_subset_Ici_self
    have hf'int : IntervalIntegrable
        (fun t => 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ u t)))) volume t₀ T :=
      hpwc.intervalIntegrable_comp hT
        (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => 2 * (q.1 ⬝ᵥ (P *ᵥ (A *ᵥ q.1 + B *ᵥ q.2))))
        (by fun_prop)
    have hyint : IntervalIntegrable (fun t => (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) volume t₀ T :=
      hpwc.intervalIntegrable_comp hT
        (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => (C *ᵥ q.1) ⬝ᵥ (C *ᵥ q.1)) (by fun_prop)
    have huint : IntervalIntegrable (fun t => u t ⬝ᵥ u t) volume t₀ T :=
      hpwc.intervalIntegrable_comp hT
        (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => q.2 ⬝ᵥ q.2) (by fun_prop)
    have hVc : ContinuousOn (fun t => x t ⬝ᵥ (P *ᵥ x t)) (Set.Icc t₀ T) :=
      (show Continuous fun v : Fin n → ℝ => v ⬝ᵥ (P *ᵥ v) by fun_prop).comp_continuousOn
        (hxc.mono Set.Icc_subset_Ici_self)
    have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => x t ⬝ᵥ (P *ᵥ x t))
      (fun t => 2 * (x t ⬝ᵥ (P *ᵥ (A *ᵥ x t + B *ᵥ u t)))) hT (hSfin t₀ T).countable hVc
      (fun t ht => hasDerivAt_dotProduct_mulVec_self P hPt
        ((hder t (Set.mem_Ici.2 ht.1.1.le)
          (fun h => ht.2 ⟨h, Set.Ioo_subset_Icc_self ht.1⟩)).hasDerivAt
          (Ici_mem_nhds ht.1.1))) hf'int
    have hmono := intervalIntegral.integral_mono_on hT hf'int
      ((huint.const_mul (γ ^ 2)).sub hyint)
      (fun t _ => boundedReal_pointwise A B C γ hγ P hP hineq (x t) (u t)
        |>.trans_eq (by ring))
    rw [intervalIntegral.integral_sub (huint.const_mul _) hyint, hFTC,
      intervalIntegral.integral_const_mul] at hmono
    have hVT := hP.dotProduct_mulVec_nonneg (x T)
    rw [star_trivial] at hVT
    simp only [hx0] at hmono
    linarith
  refine ⟨part1, fun t₀ _ u hu huL2 => ?_⟩
  have hcA : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => A) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcB : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcC : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => C) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcD : IsPiecewiseContinuousOn (Set.Ici t₀) (fun _ : ℝ => (0 : Matrix (Fin p) (Fin m) ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici (fun _ => A)
    (fun _ => B) u hcA hcB hu t₀ Set.self_mem_Ici 0
  dsimp only at hvc
  obtain ⟨x, hxs, hx0⟩ : ∃ x : ℝ → Fin n → ℝ,
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x ∧ x t₀ = 0 :=
    ⟨_, by simpa only [Set.inter_self] using hvc.1.1, hvc.1.2⟩
  set y := ltvZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) t₀ u with hydef
  have hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t := by
    intro t ht
    have h := (ltvZeroStateOutput_eq (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) t₀
      hcA hcB hcC hcD u hu x hxs hx0).2 t ht
    simp only [zero_mulVec, add_zero] at h
    rw [hydef]
    unfold ltvZeroStateOutput
    simp only [zero_mulVec, add_zero]
    exact h.symm
  have hyc : ContinuousOn y (Set.Ici t₀) :=
    ((show Continuous fun v : Fin n → ℝ => C *ᵥ v by fun_prop).comp_continuousOn hxs.1).congr
      fun t ht => hy t ht
  have hyyc : ContinuousOn (fun t => y t ⬝ᵥ y t) (Set.Ici t₀) :=
    (show Continuous fun v : Fin p → ℝ => v ⬝ᵥ v by fun_prop).comp_continuousOn hyc
  -- `u ⬝ u` is integrable on `(t₀, ∞)`
  have huu : IntegrableOn (fun t => u t ⬝ᵥ u t) (Set.Ioi t₀) := by
    have h2 := (memLp_two_iff_integrable_sq_norm huL2.aestronglyMeasurable).1 huL2
    refine (h2.const_mul (m : ℝ)).mono'
      ((show Continuous fun v : Fin m → ℝ => v ⬝ᵥ v by fun_prop).comp_aestronglyMeasurable
        huL2.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    have h0 : 0 ≤ u t ⬝ᵥ u t := Finset.sum_nonneg fun i _ => mul_self_nonneg (u t i)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact dotProduct_self_le_card_mul_sq (u t)
  -- the partial bound
  have hpart : ∀ T, t₀ ≤ T → (∫ t in t₀..T, y t ⬝ᵥ y t) ≤
      γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t := by
    intro T hT
    have h1 := part1 t₀ 0 u x hu hxs hx0 T hT
    rw [mulVec_zero, dotProduct_zero, add_zero] at h1
    have hcongr : (∫ t in t₀..T, y t ⬝ᵥ y t) = ∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        rw [hy t ht.1]
    have h2 : (∫ t in t₀..T, u t ⬝ᵥ u t) ≤ ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set huu
        ((ae_restrict_mem measurableSet_Ioi).mono fun t _ =>
          Finset.sum_nonneg fun i _ => mul_self_nonneg (u t i))
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    rw [hcongr]
    exact h1.trans (by gcongr)
  have hyy : IntegrableOn (fun t => y t ⬝ᵥ y t) (Set.Ioi t₀) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) t₀ (b := id)
      (fun T => ((hyyc.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop t₀] with T hT
    have hn : ∀ t ∈ Set.uIcc t₀ T, ‖y t ⬝ᵥ y t‖ = y t ⬝ᵥ y t := fun t _ =>
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (y t i))
    rw [id_eq, intervalIntegral.integral_congr hn]
    exact hpart T hT
  have hlim : (∫ t in Set.Ioi t₀, y t ⬝ᵥ y t) ≤ γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t :=
    le_of_tendsto (intervalIntegral_tendsto_integral_Ioi t₀ hyy tendsto_id)
      (by filter_upwards [eventually_ge_atTop t₀] with T hT using hpart T hT)
  have hmeas : AEStronglyMeasurable y (volume.restrict (Set.Ioi t₀)) :=
    (hyc.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).2 (hyy.mono'
    ((show Continuous fun v : Fin p → ℝ => ‖v‖ ^ 2 by fun_prop).comp_aestronglyMeasurable hmeas)
    (Eventually.of_forall fun t => ?_)), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sq_norm_le_dotProduct_self (y t)
  calc Real.sqrt (∫ t in Set.Ioi t₀, y t ⬝ᵥ y t)
      ≤ Real.sqrt (γ ^ 2 * ∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) := Real.sqrt_le_sqrt hlim
    _ = γ * Real.sqrt (∫ t in Set.Ioi t₀, u t ⬝ᵥ u t) := by
      rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ.le]

/-- `l12:lem:causal` If a system is uniformly BIBO stable with gain `η`, then for any input `u` and
any `T ≥ t₀`, `sup_{t₀ ≤ t ≤ T} ‖y(t)‖ ≤ η sup_{t₀ ≤ t ≤ T} ‖u(t)‖` for the zero-state response.
DECISION: `η` is any gain bound in the norms `Nu`, `Ny` (the least one is one, and the claim is
monotone in `η`); `t₀ ≥ 0`, inputs piecewise continuous on `[t₀, ∞)`, coefficients on `[0, ∞)`; the
right-hand supremum as a bound `U`. -/
theorem ltvZeroStateOutput_truncation (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (Nu : (Fin m → ℝ) → ℝ) (Ny : (Fin p → ℝ) → ℝ) (hNu : IsNorm Nu) (hNy : IsNorm Ny) (η : ℝ)
    (hη : IsUniformBIBOGainBound A B C D Nu Ny η) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (T : ℝ) (hT : t₀ ≤ T) (U : ℝ)
    (hU : ∀ t ∈ Set.Icc t₀ T, Nu (u t) ≤ U) :
    ∀ t ∈ Set.Icc t₀ T, Ny (ltvZeroStateOutput A B C D t₀ u t) ≤ η * U := by
  have _ := hA; have _ := hB; have _ := hC; have _ := hD; have _ := hNy
  intro t ht
  set v : ℝ → Fin m → ℝ := fun s => if s ≤ T then u s else 0
  have hU0 : 0 ≤ U := (hNu.1 _).trans (hU t₀ ⟨le_rfl, hT⟩)
  have hbd : ∀ s, t₀ ≤ s → Nu (v s) ≤ U := fun s hs => by
    by_cases hsT : s ≤ T
    · simp only [v, hsT, ↓reduceIte]; exact hU s ⟨hs, hsT⟩
    · simp only [v, hsT, ↓reduceIte]; rw [(hNu.2.1 0).2 rfl]; exact hU0
  have h1 := hη t₀ ht₀ v (hu.ite_le T 0) U hbd t ht.1
  have heq : ltvZeroStateOutput A B C D t₀ v t = ltvZeroStateOutput A B C D t₀ u t := by
    unfold ltvZeroStateOutput
    congr 1
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      simp [v, hs.2.trans ht.2]
    · simp [v, ht.2]
  rwa [heq] at h1

/-- `l12:thm:smallgain` Let `𝒢₁` (`D₁ = 0`) and `𝒢₂` be uniformly BIBO stable with gains `η₁`,
`η₂` measured consistently (one norm `N₁` for `r₁`, `e₁`, `y₂`, one norm `N₂` for `r₂`, `e₂`, `y₁`),
connected in feedback, `e₁ = r₁ + y₂`, `e₂ = r₂ + y₁`. If `η₁η₂ < 1`, the interconnection is
uniformly BIBO stable from `(r₁, r₂)` to `(e₁, e₂)`, and hence to `(y₁, y₂)`, with
`‖e₁‖_∞ ≤ (‖r₁‖_∞ + η₂‖r₂‖_∞)/(1 - η₁η₂)` and `‖e₂‖_∞ ≤ (‖r₂‖_∞ + η₁‖r₁‖_∞)/(1 - η₁η₂)`.
DECISION: the loop is the pair of zero-state relations `e₁ = r₁ + 𝒢₂e₂`, `e₂ = r₂ + 𝒢₁e₁` on
`[t₀, ∞)`, `t₀ ≥ 0`, for piecewise continuous loop signals (well-posedness is prose, §12.7); gains
as gain bounds; `‖r_i‖_∞` as bounds `R_i`; "hence to `(y₁, y₂)`" is `‖y₁‖ ≤ η₁·(bound on e₁)`,
`‖y₂‖ ≤ η₂·(bound on e₂)`.
DECISION: the loop is the state-space interconnection with `D₁ = 0`; the closed-loop signals are
assumed to exist (the implicit reading of the book). -/
theorem small_gain {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : (Fin m₁ → ℝ) → ℝ) (N₂ : (Fin m₂ → ℝ) → ℝ) (hN₁ : IsNorm N₁) (hN₂ : IsNorm N₂)
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) r₁ → IsPiecewiseContinuousOn (Set.Ici t₀) r₂ →
      IsPiecewiseContinuousOn (Set.Ici t₀) e₁ → IsPiecewiseContinuousOn (Set.Ici t₀) e₂ →
      (∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) →
      (∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) →
      ∀ R₁ R₂ : ℝ, (∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) → (∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) →
      ∀ t, t₀ ≤ t →
        N₁ (e₁ t) ≤ (R₁ + η₂ * R₂) / (1 - η₁ * η₂) ∧
        N₂ (e₂ t) ≤ (R₂ + η₁ * R₁) / (1 - η₁ * η₂) ∧
        N₂ (ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) ≤
          η₁ * ((R₁ + η₂ * R₂) / (1 - η₁ * η₂)) ∧
        N₁ (ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) ≤ η₂ * ((R₂ + η₁ * R₁) / (1 - η₁ * η₂)) := by
  intro t₀ ht₀ r₁ e₁ r₂ e₂ _ _ he₁ he₂ hl₁ hl₂ R₁ R₂ hR₁ hR₂ t ht
  have hη₁ := h₁.nonneg hN₁ hN₂
  have hη₂ := h₂.nonneg hN₂ hN₁
  have hsub : Set.Icc t₀ t ⊆ Set.Ici t₀ := fun s hs => hs.1
  obtain ⟨K₁, hK₁⟩ := hN₁.exists_bound_of_pwc he₁ hsub
  obtain ⟨K₂, hK₂⟩ := hN₂.exists_bound_of_pwc he₂ hsub
  have hne : (Set.Icc t₀ t).Nonempty := ⟨t₀, le_rfl, ht⟩
  set a := sSup ((fun s => N₁ (e₁ s)) '' Set.Icc t₀ t)
  set b := sSup ((fun s => N₂ (e₂ s)) '' Set.Icc t₀ t)
  have ha : ∀ s ∈ Set.Icc t₀ t, N₁ (e₁ s) ≤ a := fun s hs =>
    le_csSup ⟨K₁, by rintro _ ⟨s, hs, rfl⟩; exact hK₁ s hs⟩ ⟨s, hs, rfl⟩
  have hb : ∀ s ∈ Set.Icc t₀ t, N₂ (e₂ s) ≤ b := fun s hs =>
    le_csSup ⟨K₂, by rintro _ ⟨s, hs, rfl⟩; exact hK₂ s hs⟩ ⟨s, hs, rfl⟩
  have hy₂ := ltvZeroStateOutput_truncation A₂ B₂ C₂ D₂ hA₂ hB₂ hC₂ hD₂ N₂ N₁ hN₂ hN₁ η₂ h₂
    t₀ ht₀ e₂ he₂ t ht b hb
  have hy₁ := ltvZeroStateOutput_truncation A₁ B₁ C₁ (fun _ => 0) hA₁ hB₁ hC₁
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) N₁ N₂ hN₁ hN₂ η₁ h₁
    t₀ ht₀ e₁ he₁ t ht a ha
  have hab : a ≤ R₁ + η₂ * b := csSup_le (hne.image _) (by
    rintro _ ⟨s, hs, rfl⟩
    change N₁ (e₁ s) ≤ _
    rw [hl₁ s hs.1]
    exact (hN₁.2.2.2 _ _).trans (add_le_add (hR₁ s hs.1) (hy₂ s hs)))
  have hba : b ≤ R₂ + η₁ * a := csSup_le (hne.image _) (by
    rintro _ ⟨s, hs, rfl⟩
    change N₂ (e₂ s) ≤ _
    rw [hl₂ s hs.1]
    exact (hN₂.2.2.2 _ _).trans (add_le_add (hR₂ s hs.1) (hy₁ s hs)))
  have hpos : 0 < 1 - η₁ * η₂ := by linarith
  have ha' : a ≤ (R₁ + η₂ * R₂) / (1 - η₁ * η₂) := by
    rw [le_div_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hba hη₂]
  have hb' : b ≤ (R₂ + η₁ * R₁) / (1 - η₁ * η₂) := by
    rw [le_div_iff₀ hpos]; nlinarith [mul_le_mul_of_nonneg_left hab hη₁]
  have htt : t ∈ Set.Icc t₀ t := ⟨ht, le_rfl⟩
  exact ⟨(ha t htt).trans ha', (hb t htt).trans hb',
    (hy₁ t htt).trans (mul_le_mul_of_nonneg_left ha' hη₁),
    (hy₂ t htt).trans (mul_le_mul_of_nonneg_left hb' hη₂)⟩

/-- `l12:cor:smallgainrobust` If `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` (UES) and `‖F(t)‖₂ ≤ β` with
`β < μ/M`, then `ẋ = (A(t) + F(t))x + r` is uniformly BIBO stable from `r` to `x` with gain at most
`(M/μ)/(1 - βM/μ)`.
DECISION: UES as its transition-matrix bound, `μ > 0`; `A`, `F` piecewise continuous on `[0, ∞)`,
`‖F(t)‖₂ ≤ β` for `t ≥ 0`; the system from `r` to `x` is `B = C = I`, `D = 0`; the gain in the
`2`-norm. -/
theorem isBIBOStable_feedback_of_small_gain (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ β : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hFβ : ∀ t : ℝ, 0 ≤ t → matNorm2 (F t) ≤ β) (hβ : β < μ / M) :
    IsUniformlyBIBOStable (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) ∧
    IsUniformBIBOGainBound (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) (fun v => √(v ⬝ᵥ v))
      (fun v => √(v ⬝ᵥ v)) ((M / μ) / (1 - β * M / μ)) := by
  have hM0 : 0 ≤ M := by
    have := hΦ 0 0 le_rfl le_rfl
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
    exact (matNorm2_nonneg _).trans this
  have hβ0 : 0 ≤ β := (matNorm2_nonneg _).trans (hFβ 0 le_rfl)
  have hk : β * M / μ < 1 := by
    rcases hM0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_lt_one hμ]
      have := (lt_div_iff₀ h).1 hβ
      linarith
  have hk' : 0 < 1 - β * M / μ := by linarith
  set g := (M / μ) / (1 - β * M / μ) with hg
  have hg0 : 0 ≤ g := div_nonneg (div_nonneg hM0 hμ.le) hk'.le
  have hAF : IsPiecewiseContinuousOn (Set.Ici 0) (fun t => A t + F t) :=
    (hA.prodMk hF).comp (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      q.1 + q.2) (by fun_prop)
  have hI : IsPiecewiseContinuousOn (Set.Ici (0:ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hgain : IsUniformBIBOGainBound (fun t => A t + F t)
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => 0) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) g := by
    intro t₀ ht₀ r hr R hR t ht
    have hsub : Set.Ici t₀ ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.2 ht₀
    have hR0 : 0 ≤ R := (Real.sqrt_nonneg _).trans (hR t₀ le_rfl)
    -- the closed-loop zero-state solution
    have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici (fun t => A t + F t)
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) r (hAF.mono hsub) (hI.mono hsub) hr t₀
      Set.self_mem_Ici 0
    dsimp only at hvc
    obtain ⟨⟨hxs, hx0⟩, -⟩ := hvc
    rw [Set.inter_self] at hxs
    set x : ℝ → Fin n → ℝ := fun t =>
      stm (fun t => A t + F t) t t₀ *ᵥ 0 +
        ∫ τ in t₀..t, stm (fun t => A t + F t) t τ *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ r τ)
      with hxdef
    have hy : ∀ s, ltvZeroStateOutput (fun t => A t + F t) (fun _ => 1) (fun _ => 1) (fun _ => 0)
        t₀ r s = x s := fun s => by
      simp only [ltvZeroStateOutput, ltvImpulseResponse, hxdef, mulVec_zero, zero_add,
        zero_mulVec, add_zero, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec]
    rw [hy]
    -- x solves ẋ = Ax + (Fx + r)
    set w : ℝ → Fin n → ℝ := fun τ => F τ *ᵥ x τ + r τ with hwdef
    have hw : IsPiecewiseContinuousOn (Set.Ici t₀) w :=
      ((hF.mono hsub).prodMk ((isPiecewiseContinuousOn_of_continuousOn hxs.1).prodMk hr)).comp
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
          q.1 *ᵥ q.2.1 + q.2.2) (by fun_prop)
    have hxA : IsLTVForcedSolutionOn (Set.Ici t₀ ∩ Set.Ici t₀) A
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) w x := by
      rw [Set.inter_self]
      obtain ⟨hc, S, hS, hd⟩ := hxs
      refine ⟨hc, S, hS, fun s hs hsS => (hd s hs hsS).congr_deriv ?_⟩
      simp only [hwdef, Matrix.add_mulVec, Matrix.one_mulVec]
      abel
    have hvcA := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) w (hA.mono hsub) (hI.mono hsub) hw t₀
      Set.self_mem_Ici 0
    dsimp only at hvcA
    have hxeq := fun s (hs : t₀ ≤ s) => hvcA.2 x hxA hx0 s hs hs
    -- maximum of ‖x‖ on [t₀, t]
    have hcont : ContinuousOn (fun s => √(x s ⬝ᵥ x s)) (Set.Icc t₀ t) :=
      (by fun_prop : Continuous fun v : Fin n → ℝ => √(v ⬝ᵥ v)).comp_continuousOn
        (hxs.1.mono Set.Icc_subset_Ici_self)
    obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 ht) hcont
    set S := √(x s ⬝ᵥ x s) with hSdef
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hbound : S ≤ M / μ * (β * S + R) := by
      nth_rewrite 1 [hSdef]
      rw [hxeq s hs.1, mulVec_zero, zero_add]
      have hK : 0 ≤ M * (β * S + R) := mul_nonneg hM0 (by positivity)
      refine (sqrt_intervalIntegral_le hs.1
        (h := fun τ => M * (β * S + R) * Real.exp (-μ * (s - τ))) (fun τ hτ => ?_)
        ((by fun_prop : Continuous fun τ =>
          M * (β * S + R) * Real.exp (-μ * (s - τ))).intervalIntegrable _ _)).trans ?_
      · have hτ0 : 0 ≤ τ := ht₀.trans hτ.1
        have he := (Real.exp_pos (-μ * (s - τ))).le
        have hxτ : √(x τ ⬝ᵥ x τ) ≤ S := hsmax ⟨hτ.1, hτ.2.trans hs.2⟩
        rw [Matrix.one_mulVec]
        calc √((stm A s τ *ᵥ w τ) ⬝ᵥ (stm A s τ *ᵥ w τ))
            ≤ matNorm2 (stm A s τ) * √(w τ ⬝ᵥ w τ) := sqrt_mulVec_le_matNorm2 _ _
          _ ≤ (M * Real.exp (-μ * (s - τ))) * (β * S + R) := by
              refine mul_le_mul (hΦ s τ hτ0 hτ.2) ((sqrt_dotProduct_add_le _ _).trans
                (add_le_add ((sqrt_mulVec_le_matNorm2 _ _).trans
                  (mul_le_mul (hFβ τ hτ0) hxτ (Real.sqrt_nonneg _) hβ0))
                  (hR τ hτ.1))) (Real.sqrt_nonneg _) (mul_nonneg hM0 he)
          _ = M * (β * S + R) * Real.exp (-μ * (s - τ)) := by ring
      · exact (integral_exp_le hK hμ hs.1).trans (le_of_eq (by ring))
    have hSg : S ≤ g * R := by
      rw [hg, div_mul_eq_mul_div, le_div_iff₀ hk']
      have : M / μ * (β * S + R) = β * M / μ * S + M / μ * R := by ring
      nlinarith
    exact (hsmax ⟨ht, le_rfl⟩).trans hSg
  refine ⟨⟨g * Real.sqrt n, fun t₀ ht₀ r hr R hR t ht => ?_⟩, hgain⟩
  have hR' : ∀ s, t₀ ≤ s → √(r s ⬝ᵥ r s) ≤ Real.sqrt n * R := fun s hs =>
    (sqrt_dotProduct_self_le_sqrt_card_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hR s hs) (Real.sqrt_nonneg _))
  calc ‖ltvZeroStateOutput _ _ _ _ t₀ r t‖ ≤ √(ltvZeroStateOutput (fun t => A t + F t)
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ => 0) t₀ r t ⬝ᵥ ltvZeroStateOutput (fun t => A t + F t)
        (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun _ => 0) t₀ r t) := norm_le_sqrt_dotProduct_self _
    _ ≤ g * (Real.sqrt n * R) := hgain t₀ ht₀ r hr _ hR' t ht
    _ = g * Real.sqrt n * R := by ring

end LinearSystems

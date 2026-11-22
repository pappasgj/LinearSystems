/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Integrals
import LinearSystems.Model.System
import LinearSystems.Foundations.Spectrum

/-!
# LTV

Time-varying systems: the state-transition matrix Φ(t, τ), the Peano–Baker series, fundamental
matrices, periodic systems and Floquet theory.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 08 statements (`LinearSystemsBook/Ch08.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `dtSTM` (book l08:def:dtstm; module `Model/LTV`, beside the continuous-time
`stm`, because it is the transition matrix of a time-varying system; `Model/DT` keeps the LTI
`dtState`): the discrete-time state transition matrix `Φ(t, τ) = A(t-1)A(t-2)⋯A(τ)` for integers
`t > τ`, `Φ(τ, τ) = I` (the list `[A(τ), …, A(t-1)]`, reversed, multiplied left to right). DECISION:
for `t < τ`, where the book gives no definition, the value is `I` (junk); every statement assumes
`τ ≤ t`, and the inverse `Φ(s, t) = Φ(t, s)⁻¹` of l08:pro:dtstm (v) is written out there. -/
def dtSTM (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  ((List.range (t - τ).toNat).map fun k => A (τ + k)).reverse.prod

/-- Dictionary entry `IsLTVSolutionOn` (book l08:thm:peanobaker (proof: "which is what a
solution of an equation with piecewise continuous coefficients means"), l08:thm:zi; module
`Model/LTV`): `x` solves `ẋ = A(t)x` on the set `I` (an interval in use): `x` is continuous on `I`
and has derivative `A(t)x(t)` within `I` (one-sided at an endpoint) at every point of `I` outside a
set `S` with finitely many points in every bounded interval (the jumps of `A`). At points of `S`
only continuity is required; the book's one-sided derivatives there follow from the integral form.
-/
def IsLTVSolutionOn (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x I ∧ ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
    ∀ t ∈ I, t ∉ S → HasDerivWithinAt x (A t *ᵥ x t) I t

/-- Dictionary entry `IsLTVForcedSolutionOn` (book l08:thm:forced, l08:pro:cob; module
`Model/LTV`): `x` solves `ẋ = A(t)x + B(t)u(t)` on `I`, in the sense of `IsLTVSolutionOn`:
continuous on `I`, with derivative `A(t)x(t) + B(t)u(t)` within `I` off a set with finitely many
points in every bounded interval (the jumps of `A`, `B`, `u`). -/
def IsLTVForcedSolutionOn {ι : Type*} [Fintype ι] (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ) (u : ℝ → ι → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x I ∧ ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
    ∀ t ∈ I, t ∉ S → HasDerivWithinAt x (A t *ᵥ x t + B t *ᵥ u t) I t

/-- Dictionary entry `IsLTVMatSolutionOn` (book l08:thm:peanobaker, l08:def:fundamental; module
`Model/LTV`): the matrix function `X` solves `Ẋ = A(t)X` on `I`: every column of `X` solves
`ẋ = A(t)x` on `I` (`IsLTVSolutionOn`). Columnwise, so no matrix norm is involved. -/
def IsLTVMatSolutionOn (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ j, IsLTVSolutionOn I A (fun t i => X t i j)

/-- Dictionary entry `IsFundamentalMatrix` (book l08:def:fundamental; module `Model/LTV`): `X`
is a fundamental matrix of `ẋ = A(t)x` on `I`: it solves `Ẋ = A(t)X` on `I` and is invertible at one
time `t₀ ∈ I`. -/
def IsFundamentalMatrix (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsLTVMatSolutionOn I A X ∧ ∃ t₀ ∈ I, IsUnit (X t₀).det

/-- Dictionary entry `peanoBakerTerm` (book l08:thm:peanobaker; module `Model/LTV`): the `k`-th
term `Π_k(t)` of the Peano–Baker series of `A` from `τ`: `Π_0 = I`,
`Π_{k+1}(t) = ∫_τ^t A(s)Π_k(s) ds`, i.e. the ordered iterated integral
`∫_τ^t A(s₁)∫_τ^{s₁} A(s₂) ⋯ ∫_τ^{s_{k-1}} A(s_k) ds_k ⋯ ds₁` (oriented integrals, so also for
`t < τ`). -/
noncomputable def peanoBakerTerm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0 => fun _ => 1
  | k + 1 => fun t => matIntegral (fun s => A s * peanoBakerTerm A τ k s) τ t

/-- Dictionary entry `peanoBaker` (book l08:thm:peanobaker; module `Model/LTV`): the Peano–Baker
series `Π(t, τ) = ∑_k Π_k(t)`. A junk value (`0`) where the series is not summable;
l08:thm:peanobaker proves it summable (indeed uniformly convergent) when `A` is piecewise continuous
on an interval containing `τ` and `t`, the hypothesis of every statement that uses it. -/
noncomputable def peanoBaker (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑' k, peanoBakerTerm A τ k t

/-- Dictionary entry `stm` (book l08:def:stm; module `Model/LTV`): the state transition matrix
`Φ(t, τ) = Φ_A(t, τ)` of `ẋ = A(t)x`. DECISION: the book defines `Φ(t, τ) = X(t)X(τ)⁻¹` for any
fundamental matrix `X`, which presupposes existence (l08:thm:peanobaker) and independence of the
choice (l08:pro:welldefined); to avoid a choice-dependent or junk value, `stm` is the Peano–Baker
series `Π(t, τ)`, which l08:pro:welldefined proves equal, and the book's definition is the theorem
`stm_spec` (`Φ(t, τ) = X(t)X(τ)⁻¹` for every fundamental matrix). Meaningful when `A` is piecewise
continuous on an interval containing `t` and `τ`; it depends only on `A` between `τ` and `t`. The
LTI `stmLTI A t τ` is the case of constant `A`. -/
noncomputable def stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  peanoBaker A t τ

/-- Dictionary entry `IsLyapunovTransformation` (book l08:def:lyapunov, l08:cor:reducible;
module `Model/LTV`): `P` is a Lyapunov transformation on `I`: `P(t)` is invertible for every
`t ∈ I`, differentiable in the book's convention (§8.6: continuous on `I`, with a derivative `P'(t)`
within `I` except on a set with finitely many points in every bounded interval), and `P`, `P⁻¹` and
`Ṗ` are bounded on `I`. Real or complex entries (`𝕂`; l08:cor:reducible needs complex `Q⁻¹`).
DECISION: "bounded" is an entrywise bound `‖·‖ ≤ c` (all matrix norms are equivalent, and this
avoids Mathlib's sup norm on vectors); `Ṗ` is bounded where it exists. -/
def IsLyapunovTransformation {𝕂 : Type*} [RCLike 𝕂] (I : Set ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) 𝕂) : Prop :=
  ContinuousOn P I ∧ (∀ t ∈ I, IsUnit (P t).det) ∧
    ∃ (S : Set ℝ) (P' : ℝ → Matrix (Fin n) (Fin n) 𝕂) (c : ℝ),
      (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
      ∀ t ∈ I, (∀ i j, ‖P t i j‖ ≤ c ∧ ‖(P t)⁻¹ i j‖ ≤ c) ∧
        (t ∉ S → ∀ i j, HasDerivWithinAt (fun s => P s i j) (P' t i j) I t ∧ ‖P' t i j‖ ≤ c)

/-- Dictionary entry `IsPeriodicLTV` (book l08:def:periodic; module `Model/LTV`): `ẋ = A(t)x` is
`T`-periodic: `T > 0`, `A` is piecewise continuous on `ℝ`, and `A(t + T) = A(t)` for all `t`. -/
def IsPeriodicLTV (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) : Prop :=
  0 < T ∧ IsPiecewiseContinuousOn Set.univ A ∧ ∀ t, A (t + T) = A t

/-- Dictionary entry `monodromy` (book l08:def:periodic; module `Model/LTV`): the monodromy
matrix `M = Φ(T, 0)` of a `T`-periodic system. Its Floquet multipliers are `spectrum ℂ (toℂ M)` and
a Floquet exponent of `μ` is any `ρ : ℂ` with `exp(ρT) = μ` (convention `conv-floquet`). -/
noncomputable def monodromy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  stm A T 0

/-- Helper (no book label, l08:pro:dtstm): induction over integers `t ≥ s`. -/
theorem int_induction_from {s : ℤ} {P : ℤ → Prop} (h0 : P s)
    (h1 : ∀ t, s ≤ t → P t → P (t + 1)) : ∀ t, s ≤ t → P t := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = s + k := ⟨(t - s).toNat, by omega⟩
  clear ht
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := h1 (s + k) (by omega) ih
    rwa [Nat.cast_succ, ← add_assoc]

/-- Helper (no book label, l08:def:dtstm): `dtSTM` as a product over `List.range` in `ℕ`. -/
theorem dtSTM_eq_map (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (t τ : ℤ) :
    dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (τ + k)).reverse.prod := by
  simp [dtSTM, ← List.map_eq_flatMap, List.map_map, Function.comp_def]

/-- Helper (no book label, l08:def:dtstm): `Φ(τ, τ) = I`. -/
theorem dtSTM_self (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (τ : ℤ) : dtSTM A τ τ = 1 := by
  simp [dtSTM_eq_map]

/-- Helper (no book label, l08:pro:dtstm (iii)): `Φ(t+1, τ) = A(t)Φ(t, τ)` for `τ ≤ t`. -/
theorem dtSTM_succ (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {t τ : ℤ} (h : τ ≤ t) :
    dtSTM A (t + 1) τ = A t * dtSTM A t τ := by
  have hN : (t + 1 - τ).toNat = (t - τ).toNat + 1 := by omega
  have hk : τ + ((t - τ).toNat : ℤ) = t := by omega
  rw [dtSTM_eq_map, dtSTM_eq_map, hN, List.range_succ, List.map_append, List.reverse_append,
    List.prod_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, hk]

/-- Helper (no book label, l08:def:dtstm): `Φ(t, τ)` as the product `A(t-1)⋯A(τ)` for `τ ≤ t`. -/
theorem dtSTM_eq_prod_of_le (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (τ : ℤ) :
    ∀ t, τ ≤ t →
      dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (t - 1 - k)).prod := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  have hN : (t + 1 - τ).toNat = (t - τ).toNat + 1 := by omega
  rw [dtSTM_succ A ht, ih, hN, List.range_succ_eq_map]
  simp only [List.map_cons, List.prod_cons, List.map_map]
  congr 1
  · simp
  · refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
    simp only [Function.comp_apply]; congr 1; push_cast; ring

/-- Helper (no book label, l08:pro:dtstm (ii)): `Φ(t, s)Φ(s, r) = Φ(t, r)` for `r ≤ s ≤ t`. -/
theorem dtSTM_mul (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {s r : ℤ} (hrs : r ≤ s) :
    ∀ t, s ≤ t → dtSTM A t s * dtSTM A s r = dtSTM A t r := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  rw [dtSTM_succ A ht, dtSTM_succ A (hrs.trans ht), Matrix.mul_assoc, ih]

/-- Helper (no book label, l08:pro:dtstm (iv)): `det Φ(t, s) = ∏_{s ≤ τ < t} det A(τ)`. -/
theorem dtSTM_det (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (s : ℤ) :
    ∀ t, s ≤ t → (dtSTM A t s).det = ∏ τ ∈ Finset.Ico s t, (A τ).det := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  rw [dtSTM_succ A ht, det_mul, ih, ← Order.succ_eq_add_one,
    ← Finset.insert_Ico_right_eq_Ico_succ ht, Finset.prod_insert (by simp)]

/-- Helper (no book label, l08:pro:dtstm (v)): `Φ(t, s)⁻¹ = A(s)⁻¹⋯A(t-1)⁻¹` for `s ≤ t`. -/
theorem dtSTM_inv (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (s : ℤ) :
    ∀ t, s ≤ t →
      (dtSTM A t s)⁻¹ = ((List.range (t - s).toNat).map fun k : ℕ => (A (s + k))⁻¹).prod := by
  refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
  have hN : (t + 1 - s).toNat = (t - s).toNat + 1 := by omega
  have hk : s + ((t - s).toNat : ℤ) = t := by omega
  rw [dtSTM_succ A ht, Matrix.mul_inv_rev, ih, hN, List.range_succ]
  simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
    List.prod_nil, Matrix.mul_one, hk]

/-- Helper (no book label, l08:pro:dtstm): `Φ(a, b)` is invertible when every `A(τ)`,
`b ≤ τ < a`, is. -/
theorem isUnit_det_dtSTM (A : ℤ → Matrix (Fin n) (Fin n) ℝ) {a b : ℤ} (hba : b ≤ a)
    (h : ∀ τ, b ≤ τ → τ < a → IsUnit (A τ).det) : IsUnit (dtSTM A a b).det := by
  rw [dtSTM_det A b a hba, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro τ hτ
  rw [Finset.mem_Ico] at hτ
  exact (h τ hτ.1 hτ.2).ne_zero

/-- `l08:def:dtstm` For integers `t ≥ τ` the state transition matrix of `A(·)` is
`Φ(t, τ) = A(t-1)A(t-2)⋯A(τ)` for `t > τ` and `Φ(τ, τ) = I`.
DECISION: integer times (`ℤ`, the standing assumption `l08:standing:26`); `dtSTM` is
the ordered product; the statement writes it as the list `[A(t-1), …, A(τ)]` multiplied left to
right. -/
theorem dtSTM_eq_prod (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    (∀ τ, dtSTM A τ τ = 1) ∧
    ∀ t τ : ℤ, τ < t →
      dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (t - 1 - k)).prod :=
  ⟨dtSTM_self A, fun t τ h => dtSTM_eq_prod_of_le A τ t h.le⟩

/-- `l08:thm:dtresponse`; `l08:thm:response` (part: discrete time) For every `t ≥ t₀`,
`x(t) = Φ(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} Φ(t, τ+1)B(τ)u(τ)`
and `y(t) = C(t)Φ(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} C(t)Φ(t, τ+1)B(τ)u(τ) + D(t)u(t)` (empty sum zero).
The system is linear (`l06:def:linear`), and its response map decomposes into the zero-input part
`x₀ ↦ C(t)Φ(t, t₀)x₀` and a zero-state part linear in `u`.
DECISION: `x` is any solution from `t₀` (`x(t+1) = A(t)x(t) + B(t)u(t)` for `t ≥ t₀`), `y` any
signal with `y = Cx + Du` for `t ≥ t₀`; the response map `S t₀ x₀ u t` is the output formula;
"linear" is the approved `IsLinearResponse ⊤ t₀ (S t₀)` (all inputs: sums are finite). -/
theorem dtLTV_response (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℤ → Matrix (Fin p) (Fin n) ℝ) (D : ℤ → Matrix (Fin p) (Fin m) ℝ) :
    let S : ℤ → (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun t₀ x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    (∀ (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (y : ℤ → Fin p → ℝ),
      (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) →
      (∀ t, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) →
      ∀ t, t₀ ≤ t →
        x t = dtSTM A t t₀ *ᵥ x t₀ +
          (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) ∧
        y t = S t₀ (x t₀) u t) ∧
    (∀ t₀, IsLinearResponse ⊤ t₀ (S t₀)) ∧
    (∀ t₀ x₀ t, S t₀ x₀ 0 t = C t *ᵥ (dtSTM A t t₀ *ᵥ x₀)) ∧
    (∀ t₀ x₀ u t, S t₀ x₀ u t = S t₀ x₀ 0 t + S t₀ 0 u t) ∧
    ∀ t₀ (α₁ α₂ : ℝ) (u₁ u₂ : ℤ → Fin m → ℝ) t,
      S t₀ 0 (α₁ • u₁ + α₂ • u₂) t = α₁ • S t₀ 0 u₁ t + α₂ • S t₀ 0 u₂ t := by
  intro S
  refine ⟨fun t₀ u x y hx hy => ?_, fun t₀ α₁ α₂ x₁ x₂ u₁ _ u₂ _ t _ => ?_, fun t₀ x₀ t => ?_,
    fun t₀ x₀ u t => ?_, fun t₀ α₁ α₂ u₁ u₂ t => ?_⟩
  · have hxt : ∀ t, t₀ ≤ t → x t = dtSTM A t t₀ *ᵥ x t₀ +
        (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) := by
      refine int_induction_from (by simp [dtSTM_self]) fun t ht ih => ?_
      have hsum : ∑ τ ∈ Finset.Ico t₀ (t + 1), dtSTM A (t + 1) (τ + 1) *ᵥ (B τ *ᵥ u τ) =
          A t *ᵥ (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) + B t *ᵥ u t := by
        have hI : Finset.Ico t₀ (t + 1) = insert t (Finset.Ico t₀ t) := by
          rw [← Order.succ_eq_add_one, Finset.insert_Ico_right_eq_Ico_succ ht]
        rw [hI, Finset.sum_insert (by simp), dtSTM_self, one_mulVec, mulVec_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun τ hτ => ?_
        rw [Finset.mem_Ico] at hτ
        rw [dtSTM_succ A (by omega), ← mulVec_mulVec]
      rw [hx t ht, ih, hsum, dtSTM_succ A ht, mulVec_add, ← mulVec_mulVec]
      abel
    exact fun t ht => ⟨hxt t ht, by
      rw [hy t ht, hxt t ht]
      simp only [S, mulVec_add, mulVec_sum]⟩
  · simp only [S, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum]
    module
  · simp [S]
  · simp only [S, Pi.zero_apply, mulVec_zero, Finset.sum_const_zero, add_zero, zero_add]
    abel
  · simp only [S, mulVec_zero, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, zero_add]
    module

/-- `l08:pro:dtstm` For all integers `t ≥ s ≥ r`: (i) `Φ(t, t) = I`; (ii)
`Φ(t, s)Φ(s, r) = Φ(t, r)`;
(iii) `Φ(t+1, s) = A(t)Φ(t, s)`; (iv) `det Φ(t, s) = det A(t-1)⋯det A(s)`; (v) `Φ(t, s)` is
invertible iff every `A(τ)`, `s ≤ τ ≤ t-1`, is; then `Φ(t, s)⁻¹ = A(s)⁻¹A(s+1)⁻¹⋯A(t-1)⁻¹`, and
with `Φ(s, t) := Φ(t, s)⁻¹` the composition rule (ii) holds for all triples of times at which the
matrices are defined.
DECISION: the extended `Φ` of (v) is the local `Φe a b` (`dtSTM A a b` for `b ≤ a`, else
`(dtSTM A b a)⁻¹`), "defined" is `Def a b` (`b ≤ a`, or every `A(τ)`, `a ≤ τ < b`, invertible),
so no junk inverse enters the extended rule. -/
theorem dtSTM_props (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    let Def : ℤ → ℤ → Prop := fun a b => b ≤ a ∨ ∀ τ, a ≤ τ → τ < b → IsUnit (A τ).det
    let Φe : ℤ → ℤ → Matrix (Fin n) (Fin n) ℝ := fun a b =>
      if b ≤ a then dtSTM A a b else (dtSTM A b a)⁻¹
    (∀ t s r : ℤ, r ≤ s → s ≤ t →
      dtSTM A t t = 1 ∧ dtSTM A t s * dtSTM A s r = dtSTM A t r ∧
      dtSTM A (t + 1) s = A t * dtSTM A t s ∧
      (dtSTM A t s).det = (∏ τ ∈ Finset.Ico s t, (A τ).det) ∧
      (IsUnit (dtSTM A t s).det ↔ ∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det) ∧
      ((∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det) →
        (dtSTM A t s)⁻¹ = ((List.range (t - s).toNat).map fun k : ℕ => (A (s + k))⁻¹).prod)) ∧
    ∀ t s r : ℤ, Def t s → Def s r → Def t r → Φe t s * Φe s r = Φe t r := by
  intro Def Φe
  refine ⟨fun t s r hrs hst => ⟨dtSTM_self A t, dtSTM_mul A hrs t hst, dtSTM_succ A hst,
    dtSTM_det A s t hst, ⟨fun hu τ h1 h2 => ?_, isUnit_det_dtSTM A hst⟩,
    fun _ => dtSTM_inv A s t hst⟩, fun t s r hts hsr _ => ?_⟩
  · rw [dtSTM_det A s t hst, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at hu
    exact isUnit_iff_ne_zero.2 (hu τ (Finset.mem_Ico.2 ⟨h1, h2⟩))
  simp only [Φe]
  by_cases hst : s ≤ t <;> by_cases hrs : r ≤ s <;> by_cases hrt : r ≤ t <;>
    simp only [hst, hrs, hrt, ite_true, ite_false]
  · exact dtSTM_mul A hrs t hst
  · omega
  · -- s < r ≤ t
    have hu := isUnit_det_dtSTM A (le_of_not_ge hrs) (hsr.resolve_left hrs)
    rw [← dtSTM_mul A (le_of_not_ge hrs) t hrt, Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.mul_one]
  · -- s ≤ t < r
    have hu := isUnit_det_dtSTM A hst fun τ h1 h2 => hsr.resolve_left hrs τ h1 (by omega)
    rw [← dtSTM_mul A hst r (by omega), Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hu, Matrix.one_mul]
  · -- r ≤ t < s
    have hu := isUnit_det_dtSTM A (le_of_not_ge hst) (hts.resolve_left hst)
    rw [← dtSTM_mul A hrt s (le_of_not_ge hst), ← Matrix.mul_assoc, nonsing_inv_mul _ hu,
      Matrix.one_mul]
  · -- t < r ≤ s
    have hu := isUnit_det_dtSTM A hrs fun τ h1 h2 => hts.resolve_left hst τ (by omega) h2
    rw [← dtSTM_mul A (by omega) s hrs, Matrix.mul_inv_rev, Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.mul_one]
  · omega
  · -- t < s < r
    rw [← Matrix.mul_inv_rev, dtSTM_mul A (le_of_not_ge hst) r (le_of_not_ge hrs)]

section PeanoBakerHelpers
open Set

/-- Helper (no book label, l08:thm:peanobaker): entries of `Π_{k+1}(t) = ∫_τ^t A(s)Π_k(s) ds`. -/
theorem peanoBakerTerm_succ_apply (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) (t : ℝ)
    (i j : Fin n) :
    peanoBakerTerm A τ (k + 1) t i j = ∫ s in τ..t, ∑ l, A s i l * peanoBakerTerm A τ k s l j := by
  simp [peanoBakerTerm, matIntegral, Matrix.mul_apply]

/-- Helper (no book label, l08:thm:peanobaker): `∫_{t₀}^t (s - t₀)^k / k! ds = (t - t₀)^{k+1} /
(k+1)!`. -/
theorem integral_pow_sub_div (t₀ t : ℝ) (k : ℕ) :
    ∫ s in t₀..t, (s - t₀) ^ k / k.factorial = (t - t₀) ^ (k + 1) / (k + 1).factorial := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun s => s ^ k),
    integral_pow, sub_self, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ]
  push_cast
  field_simp

/-- Helper (no book label, l08:thm:peanobaker): each `Π_k` is entrywise continuous on `[t₀, t₁]`,
with `|Π_k(t)_{ij}| ≤ (nM)^k (t - t₀)^k / k!` when `|A(s)_{ij}| ≤ M` there. -/
theorem peanoBakerTerm_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ} (h01 : t₀ ≤ t₁)
    (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) (k : ℕ) :
    (∀ i j, ContinuousOn (fun t => peanoBakerTerm A t₀ k t i j) (Icc t₀ t₁)) ∧
    ∀ t ∈ Icc t₀ t₁, ∀ i j,
      |peanoBakerTerm A t₀ k t i j| ≤ (n * M) ^ k * ((t - t₀) ^ k / k.factorial) := by
  induction k with
  | zero =>
    refine ⟨fun i j => continuousOn_const, fun t _ i j => ?_⟩
    simp only [peanoBakerTerm, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    obtain ⟨hc, hb⟩ := ih
    have hg : ∀ i j, IntegrableOn (fun s => ∑ l, A s i l * peanoBakerTerm A t₀ k s l j)
        (Icc t₀ t₁) := fun i j =>
      integrable_finsetSum _ fun l _ => (hAi i l).mul_continuousOn (hc l j) isCompact_Icc
    refine ⟨fun i j => ?_, fun t ht i j => ?_⟩
    · have := continuousOn_primitive_interval (μ := volume) (a := t₀) (b := t₁)
        (by rw [uIcc_of_le h01]; exact hg i j)
      rw [uIcc_of_le h01] at this
      simpa only [peanoBakerTerm_succ_apply] using this
    · rw [peanoBakerTerm_succ_apply, ← Real.norm_eq_abs, ← integral_pow_sub_div,
        ← intervalIntegral.integral_const_mul]
      refine norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs => ?_)
        ((by fun_prop : Continuous fun s : ℝ => (n * M) ^ (k + 1) *
          ((s - t₀) ^ k / k.factorial)).intervalIntegrable _ _)
      have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1.le, hs.2.trans ht.2⟩
      calc ‖∑ l, A s i l * peanoBakerTerm A t₀ k s l j‖
          ≤ ∑ l : Fin n, M * ((n * M) ^ k * ((s - t₀) ^ k / k.factorial)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (hAb s hs' i l) (hb s hs' l j) (abs_nonneg _) hM
        _ = (n * M) ^ (k + 1) * ((s - t₀) ^ k / k.factorial) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Helper (no book label, l08:thm:peanobaker): entrywise bound `C` gives `‖X‖ ≤ nC` (`linftyOp`
norm). -/
theorem norm_le_of_abs_entry_le (X : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, |X i j| ≤ C) : ‖X‖ ≤ n * C := by
  rw [Matrix.linfty_opNorm_def]
  have : ((Finset.univ : Finset (Fin n)).sup fun i => ∑ j, ‖X i j‖₊) ≤ (n * C).toNNReal := by
    refine Finset.sup_le fun i _ => ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
    calc ∑ j, (‖X i j‖₊ : ℝ) ≤ ∑ _j : Fin n, C :=
          Finset.sum_le_sum fun j _ => by rw [coe_nnNorm, Real.norm_eq_abs]; exact h i j
      _ = n * C := by simp
  have h2 := NNReal.coe_le_coe.mpr this
  rwa [Real.coe_toNNReal _ (by positivity)] at h2

/-- Helper (no book label, l08:thm:peanobaker): the Weierstrass bound `‖Π_k(t)‖ ≤ n (nM(t₁ - t₀))^k
/ k!`. -/
theorem peanoBaker_summable_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) :
    ∀ k, ∀ t ∈ Icc t₀ t₁, ‖peanoBakerTerm A t₀ k t‖ ≤
      n * ((n * M * (t₁ - t₀)) ^ k / k.factorial) := by
  intro k t ht
  have hb := (peanoBakerTerm_bound A h01 hM hAb hAi k).2 t ht
  refine (norm_le_of_abs_entry_le _ (by positivity) fun i j => (hb i j).trans ?_).trans le_rfl
  rw [mul_pow (n * M : ℝ), mul_div_assoc]
  have : 0 ≤ t - t₀ := by linarith [ht.1]
  gcongr
  linarith [ht.2]

/-- Helper (no book label, l08:thm:peanobaker): the Peano–Baker series converges, uniformly on `[t₀,
t₁]`. -/
theorem peanoBaker_tendstoUniformlyOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) :
    (∀ t ∈ Icc t₀ t₁, HasSum (fun k => peanoBakerTerm A t₀ k t) (peanoBaker A t t₀)) ∧
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, peanoBakerTerm A t₀ k t)
      (fun t => peanoBaker A t t₀) atTop (Icc t₀ t₁) := by
  have hu : Summable fun k : ℕ => (n : ℝ) * ((n * M * (t₁ - t₀)) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hb := peanoBaker_summable_bound A h01 hM hAb hAi
  exact ⟨fun t ht => (hu.of_norm_bounded fun k => hb k t ht).hasSum,
    tendstoUniformlyOn_tsum_nat hu fun k t ht => hb k t ht⟩

/-- Helper (no book label, l08:thm:peanobaker): the entries of `Π(·, t₀)` are continuous on `[t₀,
t₁]`. -/
theorem peanoBaker_continuousOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) (i j : Fin n) :
    ContinuousOn (fun t => peanoBaker A t t₀ i j) (Icc t₀ t₁) := by
  have hU := (peanoBaker_tendstoUniformlyOn A h01 hM hAb hAi).2
  have hC : ContinuousOn (fun t => peanoBaker A t t₀) (Icc t₀ t₁) := by
    refine hU.continuousOn (Frequently.of_forall fun N => ?_)
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (peanoBakerTerm_bound A h01 hM hAb hAi k).1 i j
  exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hC)

/-- Helper (no book label, l08:thm:peanobaker): the integral equation `Π(t, t₀) = I + ∫_{t₀}^t
A(s)Π(s, t₀) ds`. -/
theorem peanoBaker_integral_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (i j : Fin n) :
    peanoBaker A t t₀ i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j + ∫ s in t₀..t, ∑ l, A s i l * peanoBaker A s t₀ l j := by
  have hS := (peanoBaker_tendstoUniformlyOn A h01 hM hAb hAi).1
  have hent : ∀ s ∈ Icc t₀ t₁, ∀ a b,
      HasSum (fun k => peanoBakerTerm A t₀ k s a b) (peanoBaker A s t₀ a b) := fun s hs a b =>
    Pi.hasSum.1 (Pi.hasSum.1 (hS s hs) a) b
  have h1 := (hasSum_nat_add_iff' 1).2 (hent t ht i j)
  simp only [Finset.range_one, Finset.sum_singleton, peanoBakerTerm_succ_apply] at h1
  have hIoc : uIoc t₀ t ⊆ Icc t₀ t₁ := by
    rw [uIoc_of_le ht.1]; exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hb : ∀ k, ∀ s ∈ Icc t₀ t₁, ∀ a b,
      |peanoBakerTerm A t₀ k s a b| ≤ (n * M * (t₁ - t₀)) ^ k / k.factorial := by
    intro k s hs a b
    refine ((peanoBakerTerm_bound A h01 hM hAb hAi k).2 s hs a b).trans ?_
    rw [mul_pow (n * M : ℝ), mul_div_assoc]
    have : 0 ≤ s - t₀ := by linarith [hs.1]
    gcongr
    linarith [hs.2]
  have h2 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := t₀)
    (b := t) (F := fun k s => ∑ l, A s i l * peanoBakerTerm A t₀ k s l j)
    (f := fun s => ∑ l, A s i l * peanoBaker A s t₀ l j)
    (fun k _ => n * M * ((n * M * (t₁ - t₀)) ^ k / k.factorial))
    (fun k => ?_) (fun k => ae_of_all _ fun s hs => ?_)
    (ae_of_all _ fun _ _ => (Real.summable_pow_div_factorial _).mul_left _)
    intervalIntegrable_const
    (ae_of_all _ fun s hs => hasSum_sum fun l _ => (hent s (hIoc hs) l j).mul_left _)
  · have e := h1.unique h2
    simp only [peanoBakerTerm] at e
    rw [← e]; ring
  · exact (integrable_finsetSum _ fun l _ => (hAi i l).mul_continuousOn
      ((peanoBakerTerm_bound A h01 hM hAb hAi k).1 l j) isCompact_Icc).aestronglyMeasurable.mono_set
      hIoc
  · calc ‖∑ l, A s i l * peanoBakerTerm A t₀ k s l j‖
        ≤ ∑ _l : Fin n, M * ((n * M * (t₁ - t₀)) ^ k / k.factorial) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul (hAb s (hIoc hs) i l) (hb k s (hIoc hs) l j) (abs_nonneg _) hM
      _ = _ := by simp; ring

/-- Helper (no book label, l08:thm:peanobaker): `Π(t₀, t₀) = I`. -/
theorem peanoBaker_self (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) : peanoBaker A t₀ t₀ = 1 := by
  unfold peanoBaker
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    ext i j
    simp [peanoBakerTerm, matIntegral]

/-- Helper (no book label, l08:thm:peanobaker): where `A` is continuous within `[t₀, t₁]`, `Π(·,
t₀)` has derivative `A(t)Π(t, t₀)` (entrywise) within `[t₀, t₁]`. -/
theorem peanoBaker_hasDerivWithinAt (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ M : ℝ}
    (h01 : t₀ ≤ t₁) (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc t₀ t₁, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁)
    (hAt : ContinuousWithinAt A (Icc t₀ t₁) t) (i m : Fin n) :
    HasDerivWithinAt (fun u => peanoBaker A u t₀ i m)
      (∑ l, A t i l * peanoBaker A t t₀ l m) (Icc t₀ t₁) t := by
  have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
  have hfi : IntegrableOn (fun s => ∑ l, A s i l * peanoBaker A s t₀ l m) (Icc t₀ t₁) :=
    integrable_finsetSum _ fun l _ => (hAi i l).mul_continuousOn
      (peanoBaker_continuousOn A h01 hM hAb hAi l m) isCompact_Icc
  have hcw : ContinuousWithinAt (fun s => ∑ l, A s i l * peanoBaker A s t₀ l m)
      (Icc t₀ t₁) t := by
    refine tendsto_finsetSum _ fun l _ => ?_
    have hA' : ContinuousWithinAt (fun s => A s i l) (Icc t₀ t₁) t :=
      ContinuousAt.comp_continuousWithinAt (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i l)
        (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X i l).continuousAt hAt
    exact hA'.mul (peanoBaker_continuousOn A h01 hM hAb hAi l m t ht)
  have h := intervalIntegral.integral_hasDerivWithinAt_right (a := t₀) (s := Icc t₀ t₁)
    (t := Icc t₀ t₁)
    ((hfi.mono_set (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable)
    ⟨Icc t₀ t₁, self_mem_nhdsWithin, hfi.aestronglyMeasurable⟩ hcw
  exact (h.const_add ((1 : Matrix (Fin n) (Fin n) ℝ) i m)).congr
    (fun u hu => peanoBaker_integral_eq A h01 hM hAb hAi hu i m)
    (peanoBaker_integral_eq A h01 hM hAb hAi ht i m)

end PeanoBakerHelpers

section StmHelpers
open Set

/-- Helper (no book label, l08 state transition matrix): time reflection: the backward Peano–Baker
terms of `A` from `τ` are the forward terms of `v ↦ -A(2τ - v)` at `2τ - t`. -/
theorem peanoBakerTerm_reflect (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (k : ℕ) (t : ℝ) :
    peanoBakerTerm A τ k t = peanoBakerTerm (fun v => -A (2 * τ - v)) τ k (2 * τ - t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    ext i j
    rw [peanoBakerTerm_succ_apply, peanoBakerTerm_succ_apply]
    have h : ∀ v, ∑ l, (-A (2 * τ - v)) i l *
        peanoBakerTerm (fun v => -A (2 * τ - v)) τ k v l j =
        -((fun s => ∑ l, A s i l * peanoBakerTerm A τ k s l j) (2 * τ - v)) := by
      intro v
      simp only [ih (2 * τ - v), sub_sub_cancel, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    simp_rw [h]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left
      (fun s => ∑ l, A s i l * peanoBakerTerm A τ k s l j) (2 * τ),
      sub_sub_cancel, show 2 * τ - τ = τ by ring, intervalIntegral.integral_symm]

/-- Helper (no book label, l08 state transition matrix): time reflection for the Peano–Baker series.
-/
theorem peanoBaker_reflect (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ t : ℝ) :
    peanoBaker A t τ = peanoBaker (fun v => -A (2 * τ - v)) (2 * τ - t) τ := by
  simp only [peanoBaker, peanoBakerTerm_reflect A τ _ t]

/-- Helper (no book label, l08 state transition matrix): on a compact `[a, b] ∋ τ` where `A` is
bounded and integrable, the series converges, is continuous, and has derivative `A(t)Π(t, τ)` at
continuity points of `A` (both directions of `t`). -/
theorem peanoBaker_local (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {a b τ M : ℝ} (hτ : τ ∈ Icc a b)
    (hM : 0 ≤ M) (hAb : ∀ s ∈ Icc a b, ∀ i j, |A s i j| ≤ M)
    (hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Icc a b)) :
    (∀ t ∈ Icc a b, HasSum (fun k => peanoBakerTerm A τ k t) (peanoBaker A t τ)) ∧
    (∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a b)) ∧
    ∀ t ∈ Icc a b, ContinuousWithinAt A (Icc a b) t → ∀ i m,
      HasDerivWithinAt (fun u => peanoBaker A u τ i m)
        (∑ l, A t i l * peanoBaker A t τ l m) (Icc a b) t := by
  -- forward data on `[τ, b]`
  have hfs : Icc τ b ⊆ Icc a b := Icc_subset_Icc hτ.1 le_rfl
  have hAbF : ∀ s ∈ Icc τ b, ∀ i j, |A s i j| ≤ M := fun s hs => hAb s (hfs hs)
  have hAiF : ∀ i j, IntegrableOn (fun s => A s i j) (Icc τ b) := fun i j => (hAi i j).mono_set hfs
  -- backward data: `A'(v) = -A(2τ - v)` on `[τ, 2τ - a]`
  set A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun v => -A (2 * τ - v) with hA'
  have hbs : Icc a τ ⊆ Icc a b := Icc_subset_Icc le_rfl hτ.2
  have hmap : ∀ v ∈ Icc τ (2 * τ - a), 2 * τ - v ∈ Icc a τ := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hmap' : ∀ t ∈ Icc a τ, 2 * τ - t ∈ Icc τ (2 * τ - a) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hτa : τ ≤ 2 * τ - a := by linarith [hτ.1]
  have hAbB : ∀ v ∈ Icc τ (2 * τ - a), ∀ i j, |A' v i j| ≤ M := fun v hv i j => by
    simpa [hA'] using hAb _ (hbs (hmap v hv)) i j
  have hAiB : ∀ i j, IntegrableOn (fun v => A' v i j) (Icc τ (2 * τ - a)) := fun i j => by
    have h1 : IntervalIntegrable (fun s => A s i j) volume a τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).2 ((hAi i j).mono_set hbs)
    have h2 := (h1.comp_sub_left (2 * τ)).neg.symm
    rw [show 2 * τ - τ = τ by ring] at h2
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hτa).1 ?_
    convert h2 using 1
    funext v; simp [hA']
  have hrefl : ∀ t, peanoBaker A t τ = peanoBaker A' (2 * τ - t) τ := peanoBaker_reflect A τ
  have hreflk : ∀ t, (fun k => peanoBakerTerm A τ k t) =
      fun k => peanoBakerTerm A' τ k (2 * τ - t) := fun t => funext fun k =>
    peanoBakerTerm_reflect A τ k t
  obtain ⟨hsF, -⟩ := peanoBaker_tendstoUniformlyOn A hτ.2 hM hAbF hAiF
  obtain ⟨hsB, -⟩ := peanoBaker_tendstoUniformlyOn A' hτa hM hAbB hAiB
  have hcB : ∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a τ) := fun i j => by
    simp_rw [hrefl]
    exact (peanoBaker_continuousOn A' hτa hM hAbB hAiB i j).comp (by fun_prop) hmap'
  have hcont : ∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a b) := fun i j => by
    rw [← Icc_union_Icc_eq_Icc hτ.1 hτ.2]
    exact (hcB i j).union_of_isClosed (peanoBaker_continuousOn A hτ.2 hM hAbF hAiF i j)
      isClosed_Icc isClosed_Icc
  refine ⟨fun t ht => ?_, hcont, fun t ht hAt i m => ?_⟩
  · rcases le_total τ t with h | h
    · exact hsF t ⟨h, ht.2⟩
    · rw [hreflk, hrefl]; exact hsB _ (hmap' t ⟨ht.1, h⟩)
  · rw [← Icc_union_Icc_eq_Icc hτ.1 hτ.2]
    refine HasDerivWithinAt.union ?_ ?_
    · by_cases h : t ≤ τ
      · -- backward: chain rule through `u ↦ 2τ - u`
        have hv := hmap' t ⟨ht.1, h⟩
        have hAt' : ContinuousWithinAt A' (Icc τ (2 * τ - a)) (2 * τ - t) := by
          have h1 : ContinuousWithinAt A (Icc a τ) (2 * τ - (2 * τ - t)) := by
            rw [sub_sub_cancel]; exact hAt.mono hbs
          exact (h1.comp (f := fun v => 2 * τ - v) (by fun_prop) hmap).neg
        have hd := peanoBaker_hasDerivWithinAt A' hτa hM hAbB hAiB hv hAt' i m
        have hc := hd.scomp t ((hasDerivWithinAt_id t _).const_sub (2 * τ)) hmap'
        simp_rw [hrefl]
        convert hc using 1
        · rfl
        simp only [hA', sub_sub_cancel, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
          smul_eq_mul, neg_neg, one_mul]
      · exact HasFDerivWithinAt.of_notMem_closure (by
          rw [closure_Icc]; exact fun hx => h hx.2)
    · by_cases h : τ ≤ t
      · exact peanoBaker_hasDerivWithinAt A hτ.2 hM hAbF hAiF ⟨h, ht.2⟩ (hAt.mono hfs) i m
      · exact HasFDerivWithinAt.of_notMem_closure (by
          rw [closure_Icc]; exact fun hx => h hx.1)
/-- Helper (no book label, l08 state transition matrix): a set with finite trace on every compact
interval is countable. -/
theorem countable_of_locallyFinite {S : Set ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite) :
    S.Countable := by
  have : S = ⋃ k : ℕ, S ∩ Icc (-(k : ℝ)) k := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    exact ⟨k, hx, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  rw [this]
  exact countable_iUnion fun k => (hS _ _).countable

/-- Helper (no book label, l08 state transition matrix): on an interval, a continuous function with
zero derivative off a locally finite set is constant. -/
theorem eq_of_hasDerivWithinAt_zero {I : Set ℝ} (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) {S : Set ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hd : ∀ t ∈ I, t ∉ S → HasDerivWithinAt f 0 I t) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    f t = f s := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hsub : Icc s t ⊆ I := hI.out hs ht
  have h := integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => (0 : ℝ)) hst
    (countable_of_locallyFinite hS) (hf.mono hsub) (fun x hx => ?_) intervalIntegrable_const
  · simp at h; linarith
  · exact (hd x (hsub (Ioo_subset_Icc_self hx.1)) hx.2).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hx.1.1 hx.1.2) hsub)

/-- Helper (no book label, l08 state transition matrix): every point of an interval `I` has a
compact neighbourhood `[a, b] ⊆ I` within `I`. -/
theorem exists_Icc_mem_nhdsWithin {I : Set ℝ} {t : ℝ} (ht : t ∈ I) :
    ∃ a b, a ∈ I ∧ b ∈ I ∧ a ≤ t ∧ t ≤ b ∧ Icc a b ∈ 𝓝[I] t := by
  by_cases hl : ∃ a ∈ I, a < t
  · obtain ⟨a, ha, hat⟩ := hl
    by_cases hr : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := hr
      exact ⟨a, b, ha, hb, hat.le, htb.le, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
    · push Not at hr
      refine ⟨a, t, ha, ht, hat.le, le_rfl, ?_⟩
      exact nhdsWithin_mono _ (fun x hx => hr x hx) (Icc_mem_nhdsLE hat)
  · push Not at hl
    by_cases hr : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := hr
      refine ⟨t, b, ht, hb, le_rfl, htb.le, ?_⟩
      exact nhdsWithin_mono _ (fun x hx => hl x hx) (Icc_mem_nhdsGE htb)
    · push Not at hr
      refine ⟨t, t, ht, ht, le_rfl, le_rfl, mem_of_superset self_mem_nhdsWithin fun x hx => ?_⟩
      exact ⟨hl x hx, hr x hx⟩

/-- Helper (no book label, l08 state transition matrix): a piecewise continuous matrix function is
entrywise bounded and integrable on every compact `[a, b] ⊆ I`. -/
theorem IsPiecewiseContinuousOn.matrix_local {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {a b : ℝ} (hab : Icc a b ⊆ I) (hle : a ≤ b) :
    ∃ M, 0 ≤ M ∧ (∀ s ∈ Icc a b, ∀ i j, |A s i j| ≤ M) ∧
      ∀ i j, IntegrableOn (fun s => A s i j) (Icc a b) := by
  have hent : ∀ i j, IsPiecewiseContinuousOn I (fun s => A s i j) := fun i j =>
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (by fun_prop)
  choose C hC using fun p : Fin n × Fin n => (hent p.1 p.2).exists_bound hab
  refine ⟨∑ p, max 0 (C p), Finset.sum_nonneg fun p _ => le_max_left _ _, fun s hs i j =>
    (hC (i, j) s hs).trans ((le_max_right 0 (C (i, j))).trans
      (Finset.single_le_sum (f := fun p => max 0 (C p)) (fun p _ => le_max_left _ _)
        (Finset.mem_univ (i, j)))), fun i j => ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
    ((hent i j).intervalIntegrable (by rwa [uIcc_of_le hle]))

/-- Helper (no book label, l08 state transition matrix): a compact `[a, b] ⊆ I` containing `t` and
`τ`, a neighbourhood of `t` within `I`. -/
theorem exists_Icc_nhdsWithin_two {I : Set ℝ} (hI : I.OrdConnected) {t τ : ℝ} (ht : t ∈ I)
    (hτ : τ ∈ I) : ∃ a b, Icc a b ⊆ I ∧ a ≤ b ∧ t ∈ Icc a b ∧ τ ∈ Icc a b ∧ Icc a b ∈ 𝓝[I] t := by
  obtain ⟨a, b, ha, hb, hat, htb, hN⟩ := exists_Icc_mem_nhdsWithin ht
  refine ⟨min a τ, max b τ, hI.out (by rcases min_choice a τ with h | h <;> rw [h] <;> assumption)
    (by rcases max_choice b τ with h | h <;> rw [h] <;> assumption),
    (min_le_left _ _).trans (hat.trans (htb.trans (le_max_left _ _))),
    ⟨(min_le_left _ _).trans hat, htb.trans (le_max_left _ _)⟩,
    ⟨min_le_right _ _, le_max_right _ _⟩,
    mem_of_superset hN (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))⟩

/-- Helper (no book label, l08 state transition matrix): on an interval `I` with `A` piecewise
continuous: the Peano–Baker series converges at every `t ∈ I`, `Φ(·, τ)` is entrywise continuous on
`I`, with derivative `A(t)Φ(t, τ)` within `I` where `A` is continuous within `I`. -/
theorem stm_global {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) :
    (∀ t ∈ I, HasSum (fun k => peanoBakerTerm A τ k t) (stm A t τ)) ∧
    (∀ i j, ContinuousOn (fun t => stm A t τ i j) I) ∧
    ∀ t ∈ I, ContinuousWithinAt A I t → ∀ i m,
      HasDerivWithinAt (fun u => stm A u τ i m) (∑ l, A t i l * stm A t τ l m) I t := by
  have loc : ∀ t ∈ I, ∃ a b, Icc a b ⊆ I ∧ t ∈ Icc a b ∧ Icc a b ∈ 𝓝[I] t ∧
      (∀ t ∈ Icc a b, HasSum (fun k => peanoBakerTerm A τ k t) (peanoBaker A t τ)) ∧
      (∀ i j, ContinuousOn (fun t => peanoBaker A t τ i j) (Icc a b)) ∧
      ∀ t ∈ Icc a b, ContinuousWithinAt A (Icc a b) t → ∀ i m,
        HasDerivWithinAt (fun u => peanoBaker A u τ i m)
          (∑ l, A t i l * peanoBaker A t τ l m) (Icc a b) t := fun t ht => by
    obtain ⟨a, b, hab, hle, hta, hτa, hN⟩ := exists_Icc_nhdsWithin_two hI ht hτ
    obtain ⟨M, hM, hAb, hAi⟩ := hA.matrix_local hab hle
    exact ⟨a, b, hab, hta, hN, peanoBaker_local A hτa hM hAb hAi⟩
  refine ⟨fun t ht => ?_, fun i j t ht => ?_, fun t ht hAt i m => ?_⟩
  · obtain ⟨a, b, -, hta, -, hs, -⟩ := loc t ht
    exact hs t hta
  · obtain ⟨a, b, -, hta, hN, -, hc, -⟩ := loc t ht
    exact ((hc i j) t hta).mono_of_mem_nhdsWithin hN
  · obtain ⟨a, b, hab, hta, hN, -, -, hd⟩ := loc t ht
    exact (hd t hta (hAt.mono hab) i m).mono_of_mem_nhdsWithin hN

/-- Helper (no book label, l08 state transition matrix): the discontinuities of a piecewise
continuous function form a locally finite set. -/
theorem IsPiecewiseContinuousOn.discont_finite {I : Set ℝ} {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) :
    ∀ a b, ({t | t ∈ I ∧ ¬ContinuousWithinAt f I t} ∩ Icc a b).Finite := fun a b => by
  obtain ⟨S, hc, -⟩ := hf a b
  refine S.finite_toSet.subset fun t ⟨⟨htI, hnc⟩, hab⟩ => ?_
  by_contra hS
  exact hnc (hc t ⟨htI, hab⟩ hS)

/-- Helper (no book label, l08 state transition matrix): the columns of `Φ(·, τ)` solve `ẋ = A(t)x`
on `I`. -/
theorem stm_col_solution {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) (j : Fin n) :
    IsLTVSolutionOn I A (fun t i => stm A t τ i j) := by
  obtain ⟨-, hc, hd⟩ := stm_global hI hA hτ
  refine ⟨continuousOn_pi.2 fun i => hc i j, {t | t ∈ I ∧ ¬ContinuousWithinAt A I t},
    hA.discont_finite, fun t ht htS => hasDerivWithinAt_pi.2 fun i => ?_⟩
  have hAt : ContinuousWithinAt A I t := by by_contra h; exact htS ⟨ht, h⟩
  simpa [Matrix.mulVec, dotProduct] using hd t ht hAt i j

/-- Helper (no book label, l08 state transition matrix): for the adjoint `Ψ(t) = Φ_{-Aᵀ}(t, τ)ᵀ` and
any solution `x`, `Ψ(t)x(t) = x(τ)`. -/
theorem adjoint_mulVec_const {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {x : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn I A x) :
    ∀ t ∈ I, (stm (fun s => -(A s)ᵀ) t τ)ᵀ *ᵥ x t = x τ := by
  set As : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => -(A s)ᵀ with hAs
  have hAs' : IsPiecewiseContinuousOn I As :=
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ) (by fun_prop)
  obtain ⟨-, hcP, hdP⟩ := stm_global hI hAs' hτ
  obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
  have hS : ∀ a b, (({t | t ∈ I ∧ ¬ContinuousWithinAt A I t} ∪ Sx) ∩ Icc a b).Finite :=
    fun a b => by rw [union_inter_distrib_right]; exact (hA.discont_finite a b).union (hSx a b)
  intro t ht
  funext i
  have key := eq_of_hasDerivWithinAt_zero hI (f := fun u => ∑ k, stm As u τ k i * x u k)
    (continuousOn_finsetSum _ fun k _ => (hcP k i).mul
      ((continuous_apply k).comp_continuousOn hxc)) hS ?_ hτ ht
  · simpa [Matrix.mulVec, dotProduct, peanoBaker_self, stm, Matrix.one_apply] using key
  intro u hu huS
  have hAu : ContinuousWithinAt A I u := by by_contra h; exact huS (Or.inl ⟨hu, h⟩)
  have hAsu : ContinuousWithinAt As I u :=
    (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ).continuousAt
      |>.comp_continuousWithinAt hAu
  have hxu := hasDerivWithinAt_pi.1 (hxd u hu fun h => huS (Or.inr h))
  have h := HasDerivWithinAt.sum (u := Finset.univ) fun k _ => (hdP u hu hAsu k i).mul (hxu k)
  convert h using 1
  · funext v; simp
  · simp only [hAs, Matrix.neg_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    ring

/-- Helper (no book label, l08 state transition matrix): a matrix derivative (`linftyOp` norm) from
entrywise derivatives. -/
theorem hasDerivWithinAt_matrix_of_entries {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => f u i j) (f' i j) s t) :
    HasDerivWithinAt f f' s t := by
  have hf : f = fun u => ∑ i, ∑ j, (f u i j) • Matrix.single i j (1 : ℝ) := by
    funext u; conv_lhs => rw [Matrix.matrix_eq_sum_single (f u)]
    simp [Matrix.smul_single]
  have hf' : f' = ∑ i, ∑ j, (f' i j) • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single f']
    simp [Matrix.smul_single]
  rw [hf, hf']
  exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
    (h i j).smul_const _

/-- Helper (no book label, l08 state transition matrix): `X(t)c` solves `ẋ = A(t)x` when `X` solves
`Ẋ = A(t)X`. -/
theorem IsLTVMatSolutionOn.mulVec {I : Set ℝ} {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsLTVMatSolutionOn I A X) (c : Fin n → ℝ) :
    IsLTVSolutionOn I A (fun t => X t *ᵥ c) := by
  choose hc S hS hd using hX
  refine ⟨continuousOn_pi.2 fun i => ?_, ⋃ j, S j, fun a b => ?_, fun t ht htS => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun k _ =>
      ((continuous_apply i).comp_continuousOn (hc k)).mul continuousOn_const
  · rw [iUnion_inter]; exact finite_iUnion fun j => hS j a b
  · rw [mem_iUnion, not_exists] at htS
    refine hasDerivWithinAt_pi.2 fun i => ?_
    have h := HasDerivWithinAt.sum (u := Finset.univ) fun k _ =>
      (hasDerivWithinAt_pi.1 (hd k t ht (htS k)) i).mul_const (c k)
    convert h using 1
    · funext u; simp [Matrix.mulVec, dotProduct]
    · simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm

/-- Helper (no book label, l08 state transition matrix): `X(t)C` solves `Ẋ = A(t)X` when `X` does.
-/
theorem IsLTVMatSolutionOn.mul {I : Set ℝ} {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsLTVMatSolutionOn I A X) (C : Matrix (Fin n) (Fin n) ℝ) :
    IsLTVMatSolutionOn I A (fun t => X t * C) := fun j => by
  have h := hX.mulVec (fun k => C k j)
  have e : (fun t i => (X t * C) i j) = fun t => X t *ᵥ fun k => C k j := by
    funext t i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e]; exact h

/-- Helper (no book label, l08 state transition matrix): `Φ(·, τ)` solves `Ẋ = A(t)X` on `I`. -/
theorem stm_isLTVMatSolutionOn {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) :
    IsLTVMatSolutionOn I A (fun t => stm A t τ) := fun j => stm_col_solution hI hA hτ j

/-- Helper (no book label, l08 state transition matrix): `Φ(τ, τ) = I`. -/
theorem stm_self (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : stm A τ τ = 1 :=
  peanoBaker_self A τ

/-- Helper (no book label, l13:ex:ltvrescue, l14:ex:ltvrescue): for `A(t) = 0`, `Φ(t, τ) = I`. -/
theorem stm_const_zero (t τ : ℝ) :
    stm (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) t τ = 1 := by
  have h : ∀ k, peanoBakerTerm (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) τ (k + 1) t = 0 := by
    intro k
    ext i j
    simp [peanoBakerTerm, matIntegral]
  rw [stm, peanoBaker, tsum_eq_single 0 fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; exact h j]
  rfl

/-- Helper (no book label, l08 state transition matrix): `Ψ(t)Φ(t, τ) = I = Φ(t, τ)Ψ(t)` for the
adjoint `Ψ`. -/
theorem adjoint_mul_stm {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) {t : ℝ} (ht : t ∈ I) :
    (stm (fun s => -(A s)ᵀ) t τ)ᵀ * stm A t τ = 1 ∧
      stm A t τ * (stm (fun s => -(A s)ᵀ) t τ)ᵀ = 1 := by
  have h1 : (stm (fun s => -(A s)ᵀ) t τ)ᵀ * stm A t τ = 1 := by
    ext i j
    have := congrFun (adjoint_mulVec_const hI hA hτ (stm_col_solution hI hA hτ j) t ht) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, stm_self] using this
  exact ⟨h1, mul_eq_one_comm.1 h1⟩

/-- Helper (no book label, l08 state transition matrix): every solution satisfies `x(t) = Φ(t,
τ)x(τ)` (uniqueness). -/
theorem ltvSolution_eq_stm_mulVec {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {x : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn I A x) {t : ℝ} (ht : t ∈ I) :
    x t = stm A t τ *ᵥ x τ := by
  rw [← adjoint_mulVec_const hI hA hτ hx t ht, Matrix.mulVec_mulVec,
    (adjoint_mul_stm hI hA hτ ht).2, Matrix.one_mulVec]

/-- Helper (no book label, l08 state transition matrix): every matrix solution satisfies `Y(t) =
Φ(t, τ)Y(τ)`. -/
theorem ltvMatSolution_eq_stm_mul {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} (hY : IsLTVMatSolutionOn I A Y) {t : ℝ} (ht : t ∈ I) :
    Y t = stm A t τ * Y τ := by
  ext i j
  have := congrFun (ltvSolution_eq_stm_mulVec hI hA hτ (hY j) ht) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this

/-- Helper (no book label, l08 state transition matrix): `Φ(t, s)Φ(s, r) = Φ(t, r)`. -/
theorem stm_mul_stm {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t s r : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hr : r ∈ I) :
    stm A t s * stm A s r = stm A t r :=
  (ltvMatSolution_eq_stm_mul hI hA hs (stm_isLTVMatSolutionOn hI hA hr) ht).symm

/-- Helper (no book label, l08 state transition matrix): `Φ(t, s) = Φ_{-Aᵀ}(s, t)ᵀ`. -/
theorem stm_eq_adjoint {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    stm A t s = (stm (fun σ => -(A σ)ᵀ) s t)ᵀ := by
  have h1 : stm A t s * stm A s t = 1 := by rw [stm_mul_stm hI hA ht hs ht, stm_self]
  have h2 := (adjoint_mul_stm hI hA ht hs).2
  calc stm A t s = stm A t s * (stm A s t * (stm (fun σ => -(A σ)ᵀ) s t)ᵀ) := by
        rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- Helper (no book label, l08 state transition matrix): `u ↦ ∫_s^u g` is continuous on `I`, with
derivative `g(t)` within `I` where `g` is continuous within `I`, for piecewise continuous `g`. -/
theorem integral_pwc_local {I : Set ℝ} (hI : I.OrdConnected) {g : ℝ → ℝ}
    (hg : IsPiecewiseContinuousOn I g) {s : ℝ} (hs : s ∈ I) :
    ContinuousOn (fun u => ∫ σ in s..u, g σ) I ∧
      ∀ t ∈ I, ContinuousWithinAt g I t →
        HasDerivWithinAt (fun u => ∫ σ in s..u, g σ) (g t) I t := by
  have loc : ∀ t ∈ I, ∃ a b, Icc a b ⊆ I ∧ a ≤ b ∧ t ∈ Icc a b ∧ s ∈ Icc a b ∧
      Icc a b ∈ 𝓝[I] t ∧ IntegrableOn g (Icc a b) := fun t ht => by
    obtain ⟨a, b, hab, hle, hta, hsa, hN⟩ := exists_Icc_nhdsWithin_two hI ht hs
    exact ⟨a, b, hab, hle, hta, hsa, hN, (intervalIntegrable_iff_integrableOn_Icc_of_le hle).1
      (hg.intervalIntegrable (by rwa [uIcc_of_le hle]))⟩
  refine ⟨fun t ht => ?_, fun t ht hgt => ?_⟩
  · obtain ⟨a, b, hab, hle, hta, hsa, hN, hi⟩ := loc t ht
    have hc := continuousOn_primitive_interval' (a := s) (b₁ := a) (b₂ := b)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).2 hi) (by rwa [uIcc_of_le hle])
    rw [uIcc_of_le hle] at hc
    exact (hc t hta).mono_of_mem_nhdsWithin hN
  · obtain ⟨a, b, hab, hle, hta, hsa, hN, hi⟩ := loc t ht
    have : Fact (t ∈ Icc a b) := ⟨hta⟩
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hsa hta
    have h := intervalIntegral.integral_hasDerivWithinAt_right (a := s) (s := Icc a b)
      (t := Icc a b) ((hi.mono_set hsub).intervalIntegrable)
      ⟨Icc a b, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩ (hgt.mono hab)
    exact h.mono_of_mem_nhdsWithin hN

/-- Helper (no book label, l08 state transition matrix): `det Φ(t, s) = exp ∫_s^t tr A` (Liouville
for `Φ`). -/
theorem det_stm_eq_exp {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    (stm A t s).det = Real.exp (∫ σ in s..t, (A σ).trace) := by
  have htr : IsPiecewiseContinuousOn I fun σ => (A σ).trace :=
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X.trace) (by fun_prop)
  obtain ⟨hIc, hId⟩ := integral_pwc_local hI htr hs
  obtain ⟨-, hc, hd⟩ := stm_global hI hA hs
  have hdetc : ContinuousOn (fun u => (stm A u s).det) I := by
    simp only [Matrix.det_apply]
    exact continuousOn_finsetSum _ fun σ _ => (continuousOn_finsetProd _ fun i _ =>
      hc (σ i) i).const_smul _
  have key := eq_of_hasDerivWithinAt_zero hI
    (f := fun u => (stm A u s).det * Real.exp (-∫ σ in s..u, (A σ).trace))
    (hdetc.mul (hIc.neg.rexp)) (hA.discont_finite) ?_ hs ht
  · simp only [stm_self, Matrix.det_one, intervalIntegral.integral_same, neg_zero,
      Real.exp_zero, mul_one] at key
    have hE : Real.exp (-∫ σ in s..t, (A σ).trace) * Real.exp (∫ σ in s..t, (A σ).trace) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (stm A t s).det = (stm A t s).det * Real.exp (-∫ σ in s..t, (A σ).trace) *
          Real.exp (∫ σ in s..t, (A σ).trace) := by rw [mul_assoc, hE, mul_one]
      _ = _ := by rw [key, one_mul]
  intro u hu huS
  have hAu : ContinuousWithinAt A I u := by by_contra h; exact huS ⟨hu, h⟩
  have hX : HasDerivWithinAt (fun v => stm A v s) (A u * stm A u s) I u :=
    hasDerivWithinAt_matrix_of_entries fun i m => by
      simpa [Matrix.mul_apply] using hd u hu hAu i m
  have h1 := hasDerivWithinAt_det I u (A u) (fun v => stm A v s) hX
  have h2 := ((hId u hu ((by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
    X.trace).continuousAt.comp_continuousWithinAt hAu)).neg).exp
  convert h1.mul h2 using 1
  ring

/-- Helper (no book label, l08 state transition matrix): `s ↦ Φ(t, s)` is continuous on `I`, with
derivative `-Φ(t, s)A(s)` within `I` where `A` is continuous within `I`. -/
theorem stm_snd {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (fun s' => stm A t s') I ∧
      ∀ s ∈ I, ContinuousWithinAt A I s →
        HasDerivWithinAt (fun s' => stm A t s') (-(stm A t s * A s)) I s := by
  set As : ℝ → Matrix (Fin n) (Fin n) ℝ := fun σ => -(A σ)ᵀ with hAsd
  have hAs' : IsPiecewiseContinuousOn I As :=
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ) (by fun_prop)
  obtain ⟨-, hc, hd⟩ := stm_global hI hAs' ht
  have hEq : EqOn (fun s' => stm A t s') (fun s' => (stm As s' t)ᵀ) I := fun s' hs' =>
    stm_eq_adjoint hI hA ht hs'
  refine ⟨ContinuousOn.congr (continuousOn_pi.2 fun i => continuousOn_pi.2 fun k => hc k i) hEq,
    fun s hs hAs => ?_⟩
  have hAsc : ContinuousWithinAt As I s :=
    (by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => -Xᵀ).continuousAt
      |>.comp_continuousWithinAt hAs
  refine HasDerivWithinAt.congr_of_mem (hasDerivWithinAt_matrix_of_entries fun i k => ?_) hEq hs
  have := hd s hs hAsc k i
  rw [stm_eq_adjoint hI hA ht hs]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply]
  convert this using 1
  rw [hAsd, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul, mul_comm]

/-- Helper (no book label, l08 state transition matrix): for a fundamental matrix `X`: `X(τ)`
invertible and `Φ(t, τ) = X(t)X(τ)⁻¹`. -/
theorem stm_eq_fundamental {I : Set ℝ} (hI : I.OrdConnected) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPiecewiseContinuousOn I A) {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hX : IsFundamentalMatrix I A X) {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) :
    IsUnit (X τ).det ∧ stm A t τ = X t * (X τ)⁻¹ := by
  obtain ⟨hXs, t₀, ht₀, hu⟩ := hX
  have e : ∀ {u}, u ∈ I → X u = stm A u τ * X τ := fun hu' =>
    ltvMatSolution_eq_stm_mul hI hA hτ hXs hu'
  have hτu : IsUnit (X τ).det := by
    rw [e ht₀, Matrix.det_mul] at hu; exact isUnit_of_mul_isUnit_right hu
  refine ⟨hτu, ?_⟩
  rw [e ht, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hτu, Matrix.mul_one]

/-- Helper (no book label, l08 state transition matrix): entrywise derivatives from a matrix
derivative. -/
theorem hasDerivWithinAt_entries_of_matrix {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t)
    (i j : Fin n) : HasDerivWithinAt (fun u => f u i j) (f' i j) s t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

/-- Helper (no book label, l08 state transition matrix): a matrix function continuous on `I` with
derivative `A(t)X(t)` off a locally finite set solves `Ẋ = A(t)X`. -/
theorem isLTVMatSolutionOn_of_hasDerivWithinAt {I : Set ℝ} {A X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : ContinuousOn X I) {S : Set ℝ} (hS : ∀ a b, (S ∩ Icc a b).Finite)
    (hd : ∀ t ∈ I, t ∉ S → HasDerivWithinAt X (A t * X t) I t) : IsLTVMatSolutionOn I A X :=
  fun j => ⟨continuousOn_pi.2 fun i =>
      (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j).comp_continuousOn hc,
    S, hS, fun t ht htS => hasDerivWithinAt_pi.2 fun i => by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        hasDerivWithinAt_entries_of_matrix (hd t ht htS) i j⟩

end StmHelpers

section ForcedHelpers
open Set

/-- Helper (no book label, l08:thm:forced): piecewise continuity passes to subsets. -/
theorem IsPiecewiseContinuousOn.mono {E : Type*} [TopologicalSpace E] {I J : Set ℝ}
    {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) (hJ : J ⊆ I) :
    IsPiecewiseContinuousOn J f := fun a b => by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine ⟨S, fun t ht hS => (hc t ⟨hJ ht.1, ht.2⟩ hS).mono hJ, fun s hs hsJ => ?_⟩
  obtain ⟨⟨l, hl'⟩, ⟨r, hr'⟩⟩ := hl s hs ⟨hJ hsJ.1, hsJ.2⟩
  exact ⟨⟨l, hl'.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hJ))⟩,
    ⟨r, hr'.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hJ))⟩⟩

/-- Helper (no book label, l08:thm:forced): continuous functions are piecewise continuous. -/
theorem isPiecewiseContinuousOn_of_continuousOn {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {f : ℝ → E} (hf : ContinuousOn f I) : IsPiecewiseContinuousOn I f := fun a b =>
  ⟨∅, fun t ht _ => hf t ht.1, by simp⟩

/-- Helper (no book label, l08:thm:forced): one-sided limits exist at every point of a
piecewise-continuity window. -/
theorem pwc_onesided {E : Type*} [TopologicalSpace E] {I : Set ℝ} {f : ℝ → E} {S : Finset ℝ}
    {a b s : ℝ} (hc : ∀ t ∈ I ∩ Icc a b, t ∉ S → ContinuousWithinAt f I t)
    (hl : ∀ s ∈ S, s ∈ I ∩ Icc a b → (∃ l, Tendsto f (𝓝[I ∩ Iio s] s) (𝓝 l)) ∧
      ∃ r, Tendsto f (𝓝[I ∩ Ioi s] s) (𝓝 r)) (hsI : s ∈ I ∩ Icc a b) :
    (∃ l, Tendsto f (𝓝[I ∩ Iio s] s) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[I ∩ Ioi s] s) (𝓝 r) := by
  classical
  by_cases h : s ∈ S
  · exact hl s h hsI
  · have := hc s hsI h
    exact ⟨⟨f s, this.mono_left (nhdsWithin_mono _ inter_subset_left)⟩,
      ⟨f s, this.mono_left (nhdsWithin_mono _ inter_subset_left)⟩⟩

/-- Helper (no book label, l08:thm:forced): the pair of two piecewise continuous functions is
piecewise continuous. -/
theorem IsPiecewiseContinuousOn.prodMk {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {I : Set ℝ} {f : ℝ → E} {g : ℝ → F} (hf : IsPiecewiseContinuousOn I f)
    (hg : IsPiecewiseContinuousOn I g) : IsPiecewiseContinuousOn I (fun t => (f t, g t)) :=
  fun a b => by
  classical
  obtain ⟨Sf, hcf, hlf⟩ := hf a b
  obtain ⟨Sg, hcg, hlg⟩ := hg a b
  refine ⟨Sf ∪ Sg, fun t ht hS => ?_, fun s _ hsI => ?_⟩
  · rw [Finset.mem_union, not_or] at hS
    exact (hcf t ht hS.1).prodMk (hcg t ht hS.2)
  · obtain ⟨⟨l₁, h₁⟩, ⟨r₁, h₁'⟩⟩ := pwc_onesided hcf hlf hsI
    obtain ⟨⟨l₂, h₂⟩, ⟨r₂, h₂'⟩⟩ := pwc_onesided hcg hlg hsI
    exact ⟨⟨(l₁, l₂), h₁.prodMk_nhds h₂⟩, ⟨(r₁, r₂), h₁'.prodMk_nhds h₂'⟩⟩

/-- Helper (no book label, l08:thm:forced): components of a vector interval integral. -/
theorem intervalIntegral_eval {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hf : ∀ i, IntervalIntegrable (fun τ => f τ i) volume a b) (i : Fin n) :
    (∫ τ in a..b, f τ) i = ∫ τ in a..b, f τ i := by
  simp only [intervalIntegral, Pi.sub_apply]
  rw [eval_integral (fun j => (hf j).1), eval_integral (fun j => (hf j).2)]

/-- Helper (no book label, l08:thm:forced): `τ ↦ (M(τ)B(τ)u(τ))_i` is piecewise continuous
(continuous `M`). -/
theorem pwc_mulVec_mulVec {I : Set ℝ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ} (hM : ContinuousOn M I)
    (hB : IsPiecewiseContinuousOn I B) (hu : IsPiecewiseContinuousOn I u) (i : Fin n) :
    IsPiecewiseContinuousOn I (fun τ => (M τ *ᵥ (B τ *ᵥ u τ)) i) :=
  ((isPiecewiseContinuousOn_of_continuousOn hM).prodMk (hB.prodMk hu)).comp
    (g := fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ) =>
      (p.1 *ᵥ (p.2.1 *ᵥ p.2.2)) i) (by fun_prop)

/-- Helper (no book label, l08:thm:forced): continuity of `τ ↦ (M(τ)B(τ)u(τ))_i` within `I`. -/
theorem continuousWithinAt_mulVec_mulVec {I : Set ℝ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ} {t : ℝ} (hM : ContinuousWithinAt M I t)
    (hB : ContinuousWithinAt B I t) (hu : ContinuousWithinAt u I t) (i : Fin n) :
    ContinuousWithinAt (fun τ => (M τ *ᵥ (B τ *ᵥ u τ)) i) I t := by
  have hφ : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ×
      (Fin m → ℝ) => (p.1 *ᵥ (p.2.1 *ᵥ p.2.2)) i := by fun_prop
  have hp : ContinuousWithinAt (fun τ => (M τ, (B τ, u τ))) I t := hM.prodMk (hB.prodMk hu)
  exact hφ.continuousAt.comp_continuousWithinAt (f := fun τ => (M τ, (B τ, u τ))) hp

/-- Helper (no book label, l08:thm:forced): a vector function with interval integrable components is
interval integrable. -/
theorem intervalIntegrable_of_components {k : ℕ} {f : ℝ → Fin k → ℝ} {a b : ℝ}
    (h : ∀ i, IntervalIntegrable (fun τ => f τ i) volume a b) :
    IntervalIntegrable f volume a b :=
  ⟨Integrable.of_eval fun i => (h i).1, Integrable.of_eval fun i => (h i).2⟩

/-- Helper (no book label, l08:thm:forced): a constant matrix commutes with interval integration. -/
theorem rectMulVec_intervalIntegral {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : ℝ → Fin l → ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ τ in a..b, M *ᵥ f τ = M *ᵥ ∫ τ in a..b, f τ := by
  have := (LinearMap.toContinuousLinearMap (Matrix.toLin' M)).intervalIntegral_comp_comm hf
  simpa using this

/-- Helper (no book label, l08:thm:forced): a continuous function of `(M(τ), B(τ), u(τ))` is
piecewise continuous. -/
theorem pwc_comp_triple {E : Type*} [TopologicalSpace E] {I : Set ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {u : ℝ → Fin m → ℝ}
    (hM : ContinuousOn M I) (hB : IsPiecewiseContinuousOn I B) (hu : IsPiecewiseContinuousOn I u)
    {φ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ × (Fin m → ℝ) → E}
    (hφ : Continuous φ) : IsPiecewiseContinuousOn I (fun τ => φ (M τ, (B τ, u τ))) :=
  ((isPiecewiseContinuousOn_of_continuousOn hM).prodMk (hB.prodMk hu)).comp hφ

/-- Helper (no book label, l08:thm:commuting): `d/dt X(t)^{j+1} = (j+1) X'(t) X(t)^j` when `X'(t)`
commutes with `X(t)`. -/
theorem hasDerivWithinAt_pow_of_commute {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt X X' s t)
    (hc : Commute X' (X t)) :
    ∀ j : ℕ, HasDerivWithinAt (fun u => X u ^ (j + 1)) (((j : ℝ) + 1) • (X' * X t ^ j)) s t := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have e : (fun u => X u ^ (j + 1 + 1)) = fun u => X u ^ (j + 1) * X u :=
      funext fun u => pow_succ _ _
    rw [e]
    refine (ih.mul h).congr_deriv ?_
    have hcj : X t ^ (j + 1) * X' = X' * X t ^ (j + 1) := ((hc.pow_right (j + 1)).eq).symm
    have alg : ∀ (c : ℝ) (Y Z : Matrix (Fin n) (Fin n) ℝ), Y ^ (j + 1) * Z = Z * Y ^ (j + 1) →
        (c + 1) • (Z * Y ^ j) * Y + Y ^ (j + 1) * Z = ((c + 1) + 1) • (Z * Y ^ (j + 1)) := by
      intro c Y Z hYZ
      rw [smul_mul_assoc, Matrix.mul_assoc, ← pow_succ, hYZ, add_smul (c + 1) 1, one_smul]
    push_cast
    exact alg _ _ _ hcj

/-- Helper (no book label, l08:thm:commuting): solutions on `I` depend only on the values on `I`. -/
theorem IsLTVSolutionOn.congr {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x y : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn I A x) (h : EqOn y x I) :
    IsLTVSolutionOn I A y := by
  obtain ⟨hc, S, hS, hd⟩ := hx
  refine ⟨hc.congr h, S, hS, fun t ht htS => ?_⟩
  rw [h ht]
  exact (hd t ht htS).congr_of_mem h ht

/-- Helper (no book label, l08:thm:commuting): if `A(t)` commutes with `M(t) = ∫_{t₀}^t A`, then
`Π_k(t) = M(t)^k / k!`. -/
theorem peanoBakerTerm_eq_pow_of_commute {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hcomm : ∀ t ∈ I, Commute (A t) (matIntegral A t₀ t)) :
    ∀ k, ∀ t ∈ I, peanoBakerTerm A t₀ k t = ((k.factorial : ℝ)⁻¹) • matIntegral A t₀ t ^ k := by
  set M := fun t => matIntegral A t₀ t with hM
  have hent : ∀ i j, IsPiecewiseContinuousOn I (fun s => A s i j) := fun i j =>
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (by fun_prop)
  have hMe := fun i j => integral_pwc_local hI (hent i j) ht₀
  have hMc : ContinuousOn M I := continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
    simpa [hM, matIntegral] using (hMe i j).1
  have hMd : ∀ t ∈ I, ContinuousWithinAt A I t → HasDerivWithinAt M (A t) I t :=
    fun t ht hAt => hasDerivWithinAt_matrix_of_entries fun i j => by
      simpa [hM, matIntegral] using (hMe i j).2 t ht
        ((by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X i j).continuousAt
          |>.comp_continuousWithinAt hAt)
  intro k
  induction k with
  | zero => intro t _; simp [peanoBakerTerm]
  | succ k ih =>
    intro t ht
    set c : ℝ := (k.factorial : ℝ)⁻¹
    have hg : ∀ i j, IsPiecewiseContinuousOn I (fun s => (A s * (c • M s ^ k)) i j) := fun i j =>
      (hA.prodMk (isPiecewiseContinuousOn_of_continuousOn hMc)).comp
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          (q.1 * (c • q.2 ^ k)) i j) (by fun_prop)
    ext i j
    have hcongr : (∫ s in t₀..t, (A s * peanoBakerTerm A t₀ k s) i j) =
        ∫ s in t₀..t, (A s * (c • M s ^ k)) i j :=
      intervalIntegral.integral_congr fun s hs => by
        simp only [ih s (hI.uIcc_subset ht₀ ht hs), hM, c]
    have hstep : peanoBakerTerm A t₀ (k + 1) t i j =
        ∫ s in t₀..t, (A s * peanoBakerTerm A t₀ k s) i j := by
      simp [peanoBakerTerm, matIntegral]
    rw [hstep, hcongr]
    obtain ⟨hIc, hId⟩ := integral_pwc_local hI (hg i j) ht₀
    have key := eq_of_hasDerivWithinAt_zero hI
      (f := fun u => (((k + 1).factorial : ℝ)⁻¹ • M u ^ (k + 1)) i j -
        ∫ s in t₀..u, (A s * (c • M s ^ k)) i j)
      (((by fun_prop : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
        ((((k + 1).factorial : ℝ)⁻¹ • X ^ (k + 1)) i j)).comp_continuousOn hMc).sub hIc)
      hA.discont_finite ?_ ht₀ ht
    · have hM0 : M t₀ = 0 := by ext; simp [hM, matIntegral]
      simp only [hM0, zero_pow (Nat.succ_ne_zero _), smul_zero, Matrix.zero_apply,
        intervalIntegral.integral_same, sub_zero] at key
      linarith
    · intro u hu huS
      have hAu : ContinuousWithinAt A I u := by by_contra h; exact huS ⟨hu, h⟩
      have hp := hasDerivWithinAt_pow_of_commute (hMd u hu hAu) (hcomm u hu) k
      have h1 := hasDerivWithinAt_entries_of_matrix (hp.const_smul (((k + 1).factorial : ℝ)⁻¹)) i j
      have hgc : ContinuousWithinAt (fun s => (A s * (c • M s ^ k)) i j) I u :=
        (by fun_prop : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          (q.1 * (c • q.2 ^ k)) i j).continuousAt.comp_continuousWithinAt
          (f := fun s => (A s, M s)) (hAu.prodMk (hMc u hu))
      refine (h1.sub (hId u hu hgc)).congr_deriv ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, c, Finset.mul_sum]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp

/-- Helper (no book label, l08:thm:cobstm): `t ↦ P(t)⁻¹` is continuous on `I` when `P` is continuous
and invertible there. -/
theorem continuousOn_matrix_inv {I : Set ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPc : ContinuousOn P I) (hPinv : ∀ t ∈ I, IsUnit (P t).det) :
    ContinuousOn (fun t => (P t)⁻¹) I := by
  have e : (fun t => (P t)⁻¹) = fun t => ((P t).det)⁻¹ • (P t).adjugate := by
    funext t; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine ContinuousOn.smul (ContinuousOn.inv₀ ?_ fun t ht => (hPinv t ht).ne_zero) ?_
  · exact (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M.det).comp_continuousOn
      hPc
  · exact (by fun_prop : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
      M.adjugate).comp_continuousOn hPc

/-- Helper (no book label, l08:thm:cobstm): `∂_t Φ(t, τ) = A(t)Φ(t, τ)` as a matrix derivative, at
continuity points of `A`. -/
theorem stm_hasDerivWithinAt_matrix {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I)
    {t : ℝ} (ht : t ∈ I) (hAt : ContinuousWithinAt A I t) :
    HasDerivWithinAt (fun u => stm A u τ) (A t * stm A t τ) I t :=
  hasDerivWithinAt_matrix_of_entries fun i m => by
    simpa [Matrix.mul_apply] using (stm_global hI hA hτ).2.2 t ht hAt i m

/-- Helper (no book label, l08:thm:cobstm): `t ↦ Φ(t, τ)` is continuous on `I`. -/
theorem stm_continuousOn_fst {I : Set ℝ} (hI : I.OrdConnected)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : IsPiecewiseContinuousOn I A) {τ : ℝ} (hτ : τ ∈ I) :
    ContinuousOn (fun u => stm A u τ) I :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (stm_global hI hA hτ).2.1 i j

/-- Helper (no book label, l08:pro:cob): `d/dt P(t)⁻¹ = -P(t)⁻¹ P'(t) P(t)⁻¹` at a time where `P(t)`
is invertible. -/
theorem hasDerivWithinAt_matrix_inv {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ} (hP : HasDerivWithinAt P P' s t)
    (h : IsUnit (P t).det) :
    HasDerivWithinAt (fun u => (P u)⁻¹) (-((P t)⁻¹ * P' * (P t)⁻¹)) s t := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 h
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) U
  rw [hU] at h1
  have hd := h1.comp_hasDerivWithinAt t hP
  have e : (fun u => (P u)⁻¹) = Ring.inverse ∘ P :=
    funext fun u => Matrix.nonsing_inv_eq_ringInverse _
  rw [e]
  refine hd.congr_deriv ?_
  have hi : (↑U⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (P t)⁻¹ := by
    rw [← Ring.inverse_unit, hU, Matrix.nonsing_inv_eq_ringInverse]
  simp [hi]

/-- Helper (no book label, l08:pro:cob): product rule for `M(t) *ᵥ v(t)`. -/
theorem hasDerivWithinAt_mulVec {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M M' s t)
    (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun u => M u *ᵥ v u) (M' *ᵥ v t + M t *ᵥ v') s t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivWithinAt_entries_of_matrix hM i j).mul (hasDerivWithinAt_pi.1 hv j)
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  exact this

/-- Helper (no book label, l08:pro:cob): `t ↦ Q(t) *ᵥ z(t)` is continuous on `I` when `Q` and `z`
are. -/
theorem continuousOn_sq_mulVec {I : Set ℝ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {z : ℝ → Fin n → ℝ}
    (hQ : ContinuousOn Q I) (hz : ContinuousOn z I) : ContinuousOn (fun t => Q t *ᵥ z t) I :=
  continuousOn_pi.2 fun i => by
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun j _ =>
      ((continuousOn_pi.1 (continuousOn_pi.1 hQ i)) j).mul (continuousOn_pi.1 hz j)

/-- Helper (no book label, l08:thm:cobstm): the proof of `stm_change_of_variables`, placed
here so that `ltv_change_of_variables` (stated earlier) can use it. -/
theorem stm_change_of_variables_aux (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t)
    (hP'pc : IsPiecewiseContinuousOn I P') :
    ∀ t ∈ I, ∀ t₀ ∈ I,
      stm (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) t t₀ = P t * stm A t t₀ * (P t₀)⁻¹ := by
  intro t ht t₀ ht₀
  have hPi := continuousOn_matrix_inv hPc hPinv
  have hAh : IsPiecewiseContinuousOn I (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) :=
    (hP'pc.prodMk ((isPiecewiseContinuousOn_of_continuousOn hPi).prodMk
      ((isPiecewiseContinuousOn_of_continuousOn hPc).prodMk hA))).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ×
        Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
          q.1 * q.2.1 + q.2.2.1 * q.2.2.2 * q.2.1) (by fun_prop)
  have hS : ∀ a b, ((E ∪ {t | t ∈ I ∧ ¬ContinuousWithinAt A I t}) ∩ Set.Icc a b).Finite :=
    fun a b => by rw [Set.union_inter_distrib_right]; exact (hE a b).union (hA.discont_finite a b)
  have hX : IsLTVMatSolutionOn I (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹)
      (fun u => P u * stm A u t₀) := by
    refine isLTVMatSolutionOn_of_hasDerivWithinAt (hPc.mul (stm_continuousOn_fst hI hA ht₀)) hS
      fun s hs hsS => ?_
    rw [Set.mem_union, not_or] at hsS
    have hAs : ContinuousWithinAt A I s := by by_contra h; exact hsS.2 ⟨hs, h⟩
    refine ((hP' s hs hsS.1).mul (stm_hasDerivWithinAt_matrix hI hA ht₀ hs hAs)).congr_deriv ?_
    have alg : ∀ (Q Q' R F M : Matrix (Fin n) (Fin n) ℝ), R * Q = 1 →
        Q' * M + Q * (F * M) = (Q' * R + Q * F * R) * (Q * M) := by
      intro Q Q' R F M h
      rw [Matrix.add_mul, Matrix.mul_assoc Q', ← Matrix.mul_assoc R, h, Matrix.one_mul,
        Matrix.mul_assoc (Q * F), ← Matrix.mul_assoc R, h, Matrix.one_mul, Matrix.mul_assoc]
    exact alg _ _ _ _ _ (Matrix.nonsing_inv_mul _ (hPinv s hs))
  have key := ltvMatSolution_eq_stm_mul hI hAh ht₀ hX ht
  rw [stm_self, Matrix.mul_one] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hPinv t₀ ht₀), Matrix.mul_one]

/-- Helper (no book label, l08:lem:shift): `Φ(t + T, τ + T) = Φ(t, τ)` when `A` is `T`-periodic. -/
theorem stm_shift_of_periodic {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    (hA : IsPiecewiseContinuousOn Set.univ A) (hper : ∀ t, A (t + T) = A t) (t τ : ℝ) :
    stm A (t + T) (τ + T) = stm A t τ := by
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have hcont : ∀ s, ContinuousWithinAt A Set.univ s → ContinuousWithinAt A Set.univ (s + T) :=
    fun s hs => by
      have e : A = fun r => A (r - T) := funext fun r => by rw [← hper (r - T), sub_add_cancel]
      rw [continuousWithinAt_univ] at hs ⊢
      rw [e]
      have hs' : ContinuousAt A (s + T - T) := by rwa [add_sub_cancel_right]
      exact hs'.comp (f := fun r : ℝ => r - T) (continuous_sub_right T).continuousAt
  have hY : IsLTVMatSolutionOn Set.univ A (fun s => stm A (s + T) (τ + T)) := by
    refine isLTVMatSolutionOn_of_hasDerivWithinAt ?_ hA.discont_finite fun s _ hsS => ?_
    · exact ((stm_continuousOn_fst hI hA (Set.mem_univ (τ + T))).comp_continuous
        (f := fun s : ℝ => s + T) (by fun_prop) fun _ => Set.mem_univ _).continuousOn
    · have hAs : ContinuousWithinAt A Set.univ s := by
        by_contra h; exact hsS ⟨Set.mem_univ _, h⟩
      have hd := stm_hasDerivWithinAt_matrix hI hA (Set.mem_univ (τ + T)) (Set.mem_univ (s + T))
        (hcont s hAs)
      have := (hasDerivWithinAt_univ.1 hd).comp_add_const s T
      rw [hper] at this
      exact hasDerivWithinAt_univ.2 this
  have key := ltvMatSolution_eq_stm_mul hI hA (Set.mem_univ τ) hY (Set.mem_univ t)
  rw [key, stm_self, Matrix.mul_one]

/-- Helper (no book label, l08:thm:floquet): complexification commutes with `mulVec`. -/
theorem toℂ_mulVec_ofReal {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ) :
    toℂ M *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct, toℂ]

/-- Helper (no book label, l08:thm:floquet): `exp(-X) exp(X) = 1 = exp(X) exp(-X)` for complex
matrices. -/
theorem exp_neg_mul_exp_cmatrix (X : Matrix (Fin n) (Fin n) ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 ∧
      NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  have h1 := NormedSpace.exp_add_of_commute (Commute.refl X).neg_left
  have h2 := NormedSpace.exp_add_of_commute (Commute.refl X).neg_right
  rw [neg_add_cancel, NormedSpace.exp_zero] at h1
  rw [add_neg_cancel, NormedSpace.exp_zero] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- Helper (no book label, l08:thm:floquet): complexification preserves invertibility. -/
theorem isUnit_det_toℂ {M : Matrix (Fin n) (Fin n) ℝ} (h : IsUnit M.det) : IsUnit (toℂ M).det := by
  have h1 : ((M.det : ℝ) : ℂ) = (toℂ M).det := Complex.ofRealHom.map_det M
  rw [← h1]
  exact (Complex.ofReal_ne_zero.2 h.ne_zero).isUnit

/-- Helper (no book label, l08:cor:reducible): entry bound for a product of complex matrices. -/
theorem norm_mul_apply_le {X Y : Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hX : ∀ i j, ‖X i j‖ ≤ a) (hY : ∀ i j, ‖Y i j‖ ≤ b) (i j : Fin n) :
    ‖(X * Y) i j‖ ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ l, X i l * Y l j‖ ≤ ∑ l : Fin n, ‖X i l * Y l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, a * b := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (hX i l) (hY l j) (norm_nonneg _) ((norm_nonneg _).trans (hX i l))
    _ = n * (a * b) := by simp

/-- Helper (no book label, l08:cor:reducible): `d/dt exp(tR) = R exp(tR)` for a complex matrix `R`
and real `t`. -/
theorem hasDerivAt_exp_ofReal_smul (R : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • R))
      (R * NormedSpace.exp ((t : ℂ) • R)) t := by
  have e : ∀ s : ℝ, (s : ℂ) • R = s • R := fun s => by ext i j; simp [Complex.real_smul]
  simp only [e]
  exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) R t

/-- Helper (no book label, l08:cor:reducible): a continuous matrix function has bounded entries on
`[a, b]`. -/
theorem exists_entry_bound_of_continuousOn {f : ℝ → Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : ∃ c, ∀ t ∈ Icc a b, ∀ i j, ‖f t i j‖ ≤ c := by
  have h := fun i j => isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hf))
  choose C hC using h
  refine ⟨∑ i, ∑ j, max (C i j) 0, fun t ht i j => ?_⟩
  refine (hC i j t ht).trans ((le_max_left _ 0).trans ?_)
  refine (Finset.single_le_sum (f := fun j => max (C i j) 0) (fun _ _ => le_max_right _ _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, max (C i j) 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)

set_option linter.flexible false in
/-- Helper (no book label, l08:thm:response): for `A(t) = [0 1; 0 1/t]` and `1 ≤ τ, t`, `Φ(t, τ) =
[1, (t² - τ²)/(2τ); 0, t/τ]`. -/
theorem stm_example_tri {τ t : ℝ} (hτ : 1 ≤ τ) (ht : 1 ≤ t) :
    stm (fun t => !![0, 1; 0, 1 / t]) t τ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] := by
  set A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
  have hI : (Set.Ici (1 : ℝ)).OrdConnected := Set.ordConnected_Ici
  have hAc : ContinuousOn A (Set.Ici 1) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Ici 1) :=
      continuousOn_inv₀.mono fun s hs => by
        simp only [Set.mem_Ici] at hs
        exact (show (0 : ℝ) < s by linarith).ne'
    fin_cases i <;> fin_cases j <;> simp [A] <;> first | exact continuousOn_const | exact hinv
  have hA := isPiecewiseContinuousOn_of_continuousOn hAc
  set Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ]
  have hτ0 : τ ≠ 0 := by linarith
  have hX : IsLTVMatSolutionOn (Set.Ici 1) A Ψ := by
    intro j
    refine ⟨?_, ∅, fun a b => by simp, fun s hs _ => hasDerivWithinAt_pi.2 fun i => ?_⟩
    · refine continuousOn_pi.2 fun i => ?_
      fin_cases i <;> fin_cases j <;> simp [Ψ] <;> fun_prop
    · have hs0 : s ≠ 0 := by simp only [Set.mem_Ici] at hs; linarith
      fin_cases i <;> fin_cases j
      · simpa [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          hasDerivWithinAt_const s (Set.Ici 1) (1 : ℝ)
      · have h := (((hasDerivAt_pow 2 s).sub_const (τ ^ 2)).div_const (2 * τ)).hasDerivWithinAt
          (s := Set.Ici 1)
        convert h using 1
        · simp [Ψ]
        · simp [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp
      · simpa [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          hasDerivWithinAt_const s (Set.Ici 1) (0 : ℝ)
      · have h := ((hasDerivAt_id s).div_const τ).hasDerivWithinAt (s := Set.Ici 1)
        convert h using 1
        · funext r; simp [Ψ]
        · simp [Ψ, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp
  have key := ltvMatSolution_eq_stm_mul hI hA (Set.mem_Ici.2 hτ) hX (Set.mem_Ici.2 ht)
  have h1 : Ψ τ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, hτ0]
  rw [h1, Matrix.mul_one] at key
  exact key.symm

end ForcedHelpers

/-- `l08:thm:commuting` If `A(t)` commutes with `∫_{t₀}^t A(s) ds` for all `t ≥ t₀`, then the
unique solution of `ẋ = A(t)x`, `x(t₀) = x₀`, is `x(t) = e^{∫_{t₀}^t A(s) ds} x₀`, `t ≥ t₀`, and
`Φ(t, t₀) = e^{∫_{t₀}^t A(s) ds}`.
DECISION: `A` piecewise continuous on `[t₀, ∞)` (§8.2 standing assumption); solutions and
uniqueness on `[t₀, ∞)` (`IsLTVSolutionOn`); "the unique solution" is: the formula is a solution
with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`. -/
theorem stm_eq_exp_of_commute (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) (x₀ : Fin n → ℝ) :
    (IsLTVSolutionOn (Set.Ici t₀) A (fun t => NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) ∧
      NormedSpace.exp (matIntegral A t₀ t₀) *ᵥ x₀ = x₀) ∧
    (∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → x t₀ = x₀ →
      ∀ t, t₀ ≤ t → x t = NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) ∧
    ∀ t, t₀ ≤ t → stm A t t₀ = NormedSpace.exp (matIntegral A t₀ t) := by
  have hI : (Set.Ici t₀).OrdConnected := Set.ordConnected_Ici
  have ht₀ : t₀ ∈ Set.Ici t₀ := Set.mem_Ici.2 le_rfl
  have hstm : ∀ t, t₀ ≤ t → stm A t t₀ = NormedSpace.exp (matIntegral A t₀ t) := by
    intro t ht
    have hs := (stm_global hI hA ht₀).1 t ht
    have e : (fun k => peanoBakerTerm A t₀ k t) =
        fun k => ((k.factorial : ℝ)⁻¹) • matIntegral A t₀ t ^ k :=
      funext fun k => peanoBakerTerm_eq_pow_of_commute hI hA ht₀ (fun s hs => hcomm s hs) k t ht
    rw [e] at hs
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hs.tsum_eq.symm
  have hM0 : matIntegral A t₀ t₀ = 0 := by ext; simp [matIntegral]
  refine ⟨⟨((stm_isLTVMatSolutionOn hI hA ht₀).mulVec x₀).congr fun t ht => by
      simp only [hstm t ht], by rw [hM0, NormedSpace.exp_zero, Matrix.one_mulVec]⟩,
    fun x hx hx0 t ht => ?_, hstm⟩
  rw [ltvSolution_eq_stm_mulVec hI hA ht₀ hx ht, hx0, hstm t ht]

/-- `l08:pro:commutingcases` (part: (i)–(v)) Each of the following implies that `A(t)` commutes
with `∫_{t₀}^t A(s) ds` for all `t`: (i) `A(t) = a(t)I`; (ii) `A(t) = A` constant;
(iii) `A(t) = f(t)A`; (iv) `A(t) = f₁(t)A₁ + f₂(t)A₂` with `A₁A₂ = A₂A₁`, and more generally
`A(t) = ∑ᵢ fᵢ(t)Aᵢ` with pairwise commuting `Aᵢ`; (v) `A(t)A(s) = A(s)A(t)` for all `t, s`.
DECISION: on an interval `I ∋ t₀`, all scalar functions and `A` piecewise continuous on `I`
(§8.2 standing assumption, so the integrals are genuine); "for all `t`" is `t ∈ I`, and in (v)
"for all `t, s`" is `t, s ∈ I`. -/
theorem commute_matIntegral_cases (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ a : ℝ → ℝ, IsPiecewiseContinuousOn I a → ∀ t ∈ I,
      Commute (a t • (1 : Matrix (Fin n) (Fin n) ℝ))
        (matIntegral (fun s => a s • (1 : Matrix (Fin n) (Fin n) ℝ)) t₀ t)) ∧
    (∀ A₀ : Matrix (Fin n) (Fin n) ℝ, ∀ t ∈ I, Commute A₀ (matIntegral (fun _ => A₀) t₀ t)) ∧
    (∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      Commute (f t • A₀) (matIntegral (fun s => f s • A₀) t₀ t)) ∧
    (∀ (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ), A₁ * A₂ = A₂ * A₁ →
      IsPiecewiseContinuousOn I f₁ → IsPiecewiseContinuousOn I f₂ → ∀ t ∈ I,
      Commute (f₁ t • A₁ + f₂ t • A₂) (matIntegral (fun s => f₁ s • A₁ + f₂ s • A₂) t₀ t)) ∧
    (∀ (k : ℕ) (f : Fin k → ℝ → ℝ) (Ai : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, Ai i * Ai j = Ai j * Ai i) → (∀ i, IsPiecewiseContinuousOn I (f i)) → ∀ t ∈ I,
      Commute (∑ i, f i t • Ai i) (matIntegral (fun s => ∑ i, f i s • Ai i) t₀ t)) ∧
    ∀ A : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn I A →
      (∀ t ∈ I, ∀ s ∈ I, A t * A s = A s * A t) → ∀ t ∈ I, Commute (A t) (matIntegral A t₀ t) := by
  have hii : ∀ f : ℝ → ℝ, IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      IntervalIntegrable f volume t₀ t := fun f hf t ht =>
    hf.intervalIntegrable (hI.uIcc_subset ht₀ ht)
  have key : ∀ M : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ I, ∀ i j, IntervalIntegrable (fun s => M s i j) volume t₀ t) →
      (∀ t ∈ I, ∀ s ∈ I, Commute (M t) (M s)) → ∀ t ∈ I, Commute (M t) (matIntegral M t₀ t) :=
    fun M hM hc t ht => commute_matIntegral_of_commute (hM t ht)
      fun s hs => (hc t ht s (hI.uIcc_subset ht₀ ht hs)).eq
  have hsm : ∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f →
      ∀ t ∈ I, Commute (f t • A₀) (matIntegral (fun s => f s • A₀) t₀ t) := fun f A₀ hf =>
    key _ (fun t ht i j => by
        simpa only [Matrix.smul_apply, smul_eq_mul] using (hii f hf t ht).mul_const (A₀ i j))
      fun t _ s _ => ((Commute.refl A₀).smul_left _).smul_right _
  refine ⟨fun a ha => hsm a 1 ha, fun A₀ t ht => ?_, hsm, ?_, ?_, ?_⟩
  · exact commute_matIntegral_of_commute (fun _ _ => intervalIntegrable_const)
      fun _ _ => rfl
  · intro f₁ f₂ A₁ A₂ h h₁ h₂
    refine key _ (fun t ht i j => ?_) fun t _ s _ => ?_
    · simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        ((hii f₁ h₁ t ht).mul_const (A₁ i j)).add ((hii f₂ h₂ t ht).mul_const (A₂ i j))
    · have hc : Commute A₁ A₂ := h
      apply Commute.add_left <;> apply Commute.add_right <;> apply Commute.smul_left <;>
        apply Commute.smul_right
      exacts [Commute.refl _, hc, hc.symm, Commute.refl _]
  · intro k f Ai h hf
    refine key _ (fun t ht i j => ?_) fun t _ s _ => ?_
    · have := IntervalIntegrable.sum Finset.univ fun l _ =>
        (hii (f l) (hf l) t ht).mul_const (Ai l i j)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      convert this using 1
      funext s; simp
    · exact Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun m _ =>
        (Commute.smul_left (h l m) _).smul_right _
  · intro A hA hc
    exact key A (fun t ht i j => hii (fun s => A s i j)
      (hA.comp (g := fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (by fun_prop)) t ht) hc

/-- `l08:pro:commutingcases` (part: formulas) In case (iii), `Φ(t, t₀) = e^{F(t)A}` with
`F(t) = ∫_{t₀}^t f(s) ds`; in case (iv), `Φ(t, t₀) = e^{F₁(t)A₁}e^{F₂(t)A₂}`,
`Fᵢ(t) = ∫_{t₀}^t fᵢ(s) ds`.
DECISION: as part (i)–(v); the formulas are stated for every `t ∈ I` (the book does not restrict
to `t ≥ t₀` here). -/
theorem stm_eq_exp_of_smul (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      stm (fun s => f s • A₀) t t₀ = NormedSpace.exp ((∫ s in t₀..t, f s) • A₀)) ∧
    ∀ (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ), A₁ * A₂ = A₂ * A₁ →
      IsPiecewiseContinuousOn I f₁ → IsPiecewiseContinuousOn I f₂ → ∀ t ∈ I,
      stm (fun s => f₁ s • A₁ + f₂ s • A₂) t t₀ =
        NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁) *
          NormedSpace.exp ((∫ s in t₀..t, f₂ s) • A₂) := by
  have key : ∀ (A X : ℝ → Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I A →
      IsLTVMatSolutionOn I A X → X t₀ = 1 → ∀ t ∈ I, stm A t t₀ = X t := fun A X hA hX h1 t ht => by
    rw [ltvMatSolution_eq_stm_mul hI hA ht₀ hX ht, h1, Matrix.mul_one]
  refine ⟨fun f A₀ hf t ht => key (fun s => f s • A₀)
    (fun t => NormedSpace.exp ((∫ s in t₀..t, f s) • A₀))
    (hf.comp (g := fun r : ℝ => r • A₀) (by fun_prop)) ?_ (by simp) t ht,
    fun f₁ f₂ A₁ A₂ h hf₁ hf₂ t ht => key (fun s => f₁ s • A₁ + f₂ s • A₂)
    (fun t => NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁) *
      NormedSpace.exp ((∫ s in t₀..t, f₂ s) • A₂))
    ((hf₁.prodMk hf₂).comp (g := fun r : ℝ × ℝ => r.1 • A₁ + r.2 • A₂) (by fun_prop)) ?_
    (by simp) t ht⟩
  · obtain ⟨hgc, hgd⟩ := integral_pwc_local hI hf ht₀
    refine isLTVMatSolutionOn_of_hasDerivWithinAt
      ((by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • A₀)).comp_continuousOn hgc)
      hf.discont_finite fun t ht htS => ?_
    have hft : ContinuousWithinAt f I t := by by_contra hc; exact htS ⟨ht, hc⟩
    have := (hasDerivAt_exp_smul_const' A₀ (∫ s in t₀..t, f s)).scomp_hasDerivWithinAt t
      (hgd t ht hft)
    refine this.congr_deriv ?_
    rw [smul_mul_assoc]; rfl
  · obtain ⟨hgc₁, hgd₁⟩ := integral_pwc_local hI hf₁ ht₀
    obtain ⟨hgc₂, hgd₂⟩ := integral_pwc_local hI hf₂ ht₀
    have hS : ∀ a b, (({t | t ∈ I ∧ ¬ContinuousWithinAt f₁ I t} ∪
        {t | t ∈ I ∧ ¬ContinuousWithinAt f₂ I t}) ∩ Set.Icc a b).Finite := fun a b => by
      rw [Set.union_inter_distrib_right]
      exact (hf₁.discont_finite a b).union (hf₂.discont_finite a b)
    refine isLTVMatSolutionOn_of_hasDerivWithinAt
      ((((by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • A₁)).comp_continuousOn
        hgc₁)).mul
        ((by fun_prop : Continuous fun r : ℝ => NormedSpace.exp (r • A₂)).comp_continuousOn
        hgc₂)) hS fun t ht htS => ?_
    rw [Set.mem_union, not_or] at htS
    have h₁ : ContinuousWithinAt f₁ I t := by by_contra hc; exact htS.1 ⟨ht, hc⟩
    have h₂ : ContinuousWithinAt f₂ I t := by by_contra hc; exact htS.2 ⟨ht, hc⟩
    have d₁ := (hasDerivAt_exp_smul_const' A₁ (∫ s in t₀..t, f₁ s)).scomp_hasDerivWithinAt t
      (hgd₁ t ht h₁)
    have d₂ := (hasDerivAt_exp_smul_const' A₂ (∫ s in t₀..t, f₂ s)).scomp_hasDerivWithinAt t
      (hgd₂ t ht h₂)
    have := d₁.mul d₂
    refine this.congr_deriv ?_
    have hc : Commute (NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁)) A₂ :=
      ((Commute.smul_left h _).exp_left)
    simp only [Function.comp_apply, add_mul, smul_mul_assoc, mul_smul_comm]
    have alg : ∀ (X Y : Matrix (Fin n) (Fin n) ℝ), X * A₂ = A₂ * X →
        f₁ t • (A₁ * X * Y) + f₂ t • (X * (A₂ * Y)) =
          f₁ t • (A₁ * (X * Y)) + f₂ t • (A₂ * (X * Y)) := fun X Y hXY => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc X, hXY, Matrix.mul_assoc]
    exact alg _ _ hc.eq

/-- `l08:thm:peanobaker` Let `A : [t₀, t₁] → ℝ^{n×n}` be piecewise continuous. For every `X₀` the
problem `Ẋ = A(t)X`, `X(t₀) = X₀` has a solution on `[t₀, t₁]`, namely `X(t) = Π(t, t₀)X₀`, where
`Π(t, t₀) = I + ∫_{t₀}^t A(s₁)ds₁ + ∫_{t₀}^t A(s₁)∫_{t₀}^{s₁} A(s₂)ds₂ds₁ + ⋯` is the Peano–Baker
series, which converges uniformly on `[t₀, t₁]`.
DECISION: the terms are `peanoBakerTerm A t₀ k` (`Π₀ = I`, `Π_{k+1}(t) = ∫_{t₀}^t A(s)Π_k(s) ds`,
the first two stated) and `Π = peanoBaker`; "converges" is `HasSum` at every
`t ∈ [t₀, t₁]` (so the `tsum` is not a junk value) and uniform convergence of the partial sums;
"solution" is `IsLTVMatSolutionOn` (the book's meaning for piecewise continuous `A`). The
backward use stated in the proof is covered by `stm_well_defined`. -/
theorem peanoBaker_converges (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    (IsLTVMatSolutionOn (Set.Icc t₀ t₁) A (fun t => peanoBaker A t t₀ * X₀) ∧
      peanoBaker A t₀ t₀ * X₀ = X₀) ∧
    (∀ t, peanoBakerTerm A t₀ 0 t = 1 ∧ peanoBakerTerm A t₀ 1 t = matIntegral A t₀ t) ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasSum (fun k => peanoBakerTerm A t₀ k t) (peanoBaker A t t₀)) ∧
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, peanoBakerTerm A t₀ k t)
      (fun t => peanoBaker A t t₀) atTop (Set.Icc t₀ t₁) := by
  have hinit : peanoBaker A t₀ t₀ * X₀ = X₀ := by rw [peanoBaker_self, one_mul]
  have hterms : ∀ t, peanoBakerTerm A t₀ 0 t = 1 ∧ peanoBakerTerm A t₀ 1 t = matIntegral A t₀ t :=
    fun t => ⟨rfl, by simp [peanoBakerTerm]⟩
  rcases le_or_gt t₀ t₁ with h01 | h10
  swap
  · rw [Set.Icc_eq_empty (not_le.2 h10)]
    exact ⟨⟨fun j => ⟨continuousOn_empty _, ∅, by simp, by simp⟩, hinit⟩, hterms,
      fun t ht => ht.elim, tendstoUniformlyOn_empty⟩
  have hent : ∀ i j, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) (fun s => A s i j) := fun i j =>
    hA.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j) (by fun_prop)
  choose C hC using fun p : Fin n × Fin n => (hent p.1 p.2).exists_bound (a := t₀) (b := t₁)
    subset_rfl
  set M := ∑ p, max 0 (C p)
  have hM : 0 ≤ M := Finset.sum_nonneg fun p _ => le_max_left _ _
  have hAb : ∀ s ∈ Set.Icc t₀ t₁, ∀ i j, |A s i j| ≤ M := fun s hs i j =>
    (hC (i, j) s hs).trans ((le_max_right 0 (C (i, j))).trans
      (Finset.single_le_sum (f := fun p => max 0 (C p)) (fun p _ => le_max_left _ _)
        (Finset.mem_univ (i, j))))
  have hAi : ∀ i j, IntegrableOn (fun s => A s i j) (Set.Icc t₀ t₁) := fun i j =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le h01).1
      ((hent i j).intervalIntegrable (by rw [Set.uIcc_of_le h01]))
  obtain ⟨hsum, hunif⟩ := peanoBaker_tendstoUniformlyOn A h01 hM hAb hAi
  refine ⟨⟨fun j => ?_, hinit⟩, hterms, hsum, hunif⟩
  obtain ⟨S, hc, -⟩ := hA t₀ t₁
  refine ⟨continuousOn_pi.2 fun i => ?_, ↑S, fun a b => S.finite_toSet.inter_of_left _,
    fun t ht htS => hasDerivWithinAt_pi.2 fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun m _ =>
      (peanoBaker_continuousOn A h01 hM hAb hAi i m).mul continuousOn_const
  · simp only [Matrix.mul_apply]
    have hAt := hc t ⟨ht, ht⟩ htS
    have := HasDerivWithinAt.sum (u := Finset.univ) fun m _ =>
      (peanoBaker_hasDerivWithinAt A h01 hM hAb hAi ht hAt i m).mul_const (X₀ m j)
    convert this using 1
    · funext u; simp
    · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- `l08:def:fundamental` A fundamental matrix of `ẋ = A(t)x` is a matrix function `X(t)` with
`Ẋ = A(t)X` that is invertible at one time `t₀`; equivalently, its columns are solutions of
`ẋ = A(t)x` whose initial values `x₁(t₀), …, xₙ(t₀)` are linearly independent.
DECISION: on an interval `I`; `IsFundamentalMatrix I A X`; "at one time" is `∃ t₀ ∈ I`. -/
theorem isFundamentalMatrix_iff (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsFundamentalMatrix I A X ↔ IsLTVMatSolutionOn I A X ∧ ∃ t₀ ∈ I, (X t₀).det ≠ 0) ∧
    (IsFundamentalMatrix I A X ↔
      (∀ j, IsLTVSolutionOn I A (fun t i => X t i j)) ∧
        ∃ t₀ ∈ I, LinearIndependent ℝ (fun j i => X t₀ i j)) := by
  have hli : ∀ t₀, LinearIndependent ℝ (fun j i => X t₀ i j) ↔ (X t₀).det ≠ 0 := fun t₀ => by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_col_iff_isUnit
  refine ⟨?_, ?_⟩
  · simp only [IsFundamentalMatrix, isUnit_iff_ne_zero]
  · simp only [IsFundamentalMatrix, IsLTVMatSolutionOn, isUnit_iff_ne_zero, hli]

/-- `l08:thm:liouville` If `Ẋ = A(t)X` on an interval containing `t₀`, then
`det X(t) = det X(t₀) exp(∫_{t₀}^t tr A(s) ds)`. In particular, if `det X(t₀) ≠ 0` then
`det X(t) ≠ 0` for every `t` in the interval: a fundamental matrix is invertible at all times.
DECISION: `A` piecewise continuous on the interval `I` (standing assumption; the integral is
genuine); `IsLTVMatSolutionOn I A X`. -/
theorem det_ltvMatSolution_eq (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsLTVMatSolutionOn I A X) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ t ∈ I, (X t).det = (X t₀).det * Real.exp (∫ s in t₀..t, (A s).trace)) ∧
    ((X t₀).det ≠ 0 → ∀ t ∈ I, (X t).det ≠ 0) ∧
    (IsFundamentalMatrix I A X → ∀ t ∈ I, IsUnit (X t).det) := by
  have e : ∀ {s u}, s ∈ I → u ∈ I → (X u).det = (X s).det * Real.exp (∫ σ in s..u, (A σ).trace) :=
    fun hs hu => by
      rw [ltvMatSolution_eq_stm_mul hI hA hs hX hu, Matrix.det_mul, det_stm_eq_exp hI hA hu hs,
        mul_comm]
  refine ⟨fun t ht => e ht₀ ht, fun h0 t ht => ?_, fun hF t ht => ?_⟩
  · rw [e ht₀ ht]; exact mul_ne_zero h0 (Real.exp_pos _).ne'
  · obtain ⟨-, t₁, ht₁, hu⟩ := hF
    rw [e ht₁ ht]
    exact hu.mul (isUnit_iff_ne_zero.2 (Real.exp_pos _).ne')

/-- `l08:pro:fmalgebra` (part: (i)) Let `X` be a fundamental matrix. For every constant invertible
`C`, `X(t)C` is a fundamental matrix, and every fundamental matrix `X̃` is of this form:
`X̃(t) = X(t)C` with `C = X(t₀)⁻¹X̃(t₀)`.
DECISION: on an interval `I` with `A` piecewise continuous; the formula holds for every `t₀ ∈ I`
(the definition's "one time" is existential, and both are invertible everywhere by
`l08:thm:liouville`). -/
theorem isFundamentalMatrix_mul (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsFundamentalMatrix I A X) :
    (∀ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C.det → IsFundamentalMatrix I A (fun t => X t * C)) ∧
    ∀ Xt : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A Xt →
      ∀ t₀ ∈ I, ∀ t ∈ I, Xt t = X t * ((X t₀)⁻¹ * Xt t₀) := by
  refine ⟨fun C hC => ?_, fun Xt hXt t₀ ht₀ t ht => ?_⟩
  · obtain ⟨hXs, t₀, ht₀, hu⟩ := hX
    exact ⟨hXs.mul C, t₀, ht₀, by rw [Matrix.det_mul]; exact hu.mul hC⟩
  · rw [ltvMatSolution_eq_stm_mul hI hA ht₀ hXt.1 ht, (stm_eq_fundamental hI hA hX ht ht₀).2,
      Matrix.mul_assoc]

/-- `l08:pro:fmalgebra` (part: (ii)) Every solution of `ẋ = A(t)x` is `x(t) = X(t)c` for a constant
`c ∈ ℝⁿ`, and conversely.
DECISION: solutions on the interval `I` (`IsLTVSolutionOn`). -/
theorem ltvSolution_eq_fundamental_mulVec (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    (∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → ∃ c : Fin n → ℝ, ∀ t ∈ I, x t = X t *ᵥ c) ∧
    ∀ c : Fin n → ℝ, IsLTVSolutionOn I A (fun t => X t *ᵥ c) := by
  refine ⟨fun x hx => ?_, fun c => hX.1.mulVec c⟩
  obtain ⟨-, t₀, ht₀, -⟩ := id hX
  refine ⟨(X t₀)⁻¹ *ᵥ x t₀, fun t ht => ?_⟩
  rw [ltvSolution_eq_stm_mulVec hI hA ht₀ hx ht, (stm_eq_fundamental hI hA hX ht ht₀).2,
    Matrix.mulVec_mulVec]

/-- `l08:pro:fmalgebra` (part: (iii)) `X(t)⁻¹` is differentiable and `d/dt X(t)⁻¹ = -X(t)⁻¹A(t)`.
DECISION: "differentiable" in the book's convention for piecewise continuous `A`: `X⁻¹` is
continuous on `I`, with derivative `-X(t)⁻¹A(t)` (within `I`) at every `t` where `A` is continuous
within `I`. -/
theorem hasDerivWithinAt_fundamental_inv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsFundamentalMatrix I A X) :
    ContinuousOn (fun t => (X t)⁻¹) I ∧
    ∀ t ∈ I, ContinuousWithinAt A I t →
      HasDerivWithinAt (fun s => (X s)⁻¹) (-((X t)⁻¹ * A t)) I t := by
  obtain ⟨-, t₀, ht₀, -⟩ := id hX
  have hinv : Set.EqOn (fun s => (X s)⁻¹) (fun s => (X t₀)⁻¹ * stm A t₀ s) I := fun s hs => by
    obtain ⟨hsu, hst⟩ := stm_eq_fundamental hI hA hX ht₀ hs
    obtain ⟨ht₀u, -⟩ := stm_eq_fundamental hI hA hX hs ht₀
    have h1 : stm A t₀ s * X s = X t₀ := by
      rw [hst, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hsu, Matrix.mul_one]
    calc (X s)⁻¹ = (X t₀)⁻¹ * X t₀ * (X s)⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ ht₀u, Matrix.one_mul]
      _ = (X t₀)⁻¹ * stm A t₀ s := by
          rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hsu,
            Matrix.mul_one]
  obtain ⟨hc, hd⟩ := stm_snd hI hA ht₀
  refine ⟨(continuousOn_const.mul hc).congr hinv, fun t ht hAt => ?_⟩
  refine ((hd t ht hAt).const_mul (X t₀)⁻¹).congr_of_mem hinv ht |>.congr_deriv ?_
  have e : (X t)⁻¹ = (X t₀)⁻¹ * stm A t₀ t := hinv ht
  rw [e, Matrix.mul_neg, Matrix.mul_assoc]

/-- `l08:def:stm` For any fundamental matrix `X(t)` of `ẋ = A(t)x`, the state transition matrix is
`Φ(t, τ) = X(t)X(τ)⁻¹`, `t, τ` in the interval.
DECISION: `Φ` is `stm A t τ` (defined as the Peano–Baker series); the book's definition
is stated as a theorem: on an interval `I` with `A` piecewise continuous, a fundamental matrix
exists (`I` nonempty), every fundamental matrix is invertible at `τ` (so `⁻¹` is genuine) and
`stm A t τ = X(t)X(τ)⁻¹` for all `t, τ ∈ I`. -/
theorem stm_eq_mul_inv (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    (I.Nonempty → ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X) ∧
    ∀ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X → ∀ t ∈ I, ∀ τ ∈ I,
      IsUnit (X τ).det ∧ stm A t τ = X t * (X τ)⁻¹ := by
  refine ⟨fun ⟨τ, hτ⟩ => ⟨fun t => stm A t τ, stm_isLTVMatSolutionOn hI hA hτ, τ, hτ, by
    change IsUnit (stm A τ τ).det
    rw [stm_self, Matrix.det_one]; exact isUnit_one⟩, fun X hX t ht τ hτ =>
    stm_eq_fundamental hI hA hX ht hτ⟩

/-- `l08:pro:welldefined` `Φ(t, τ)` does not depend on the fundamental matrix used to compute it.
It is the unique matrix function with `∂Φ(t, τ)/∂t = A(t)Φ(t, τ)`, `Φ(τ, τ) = I`, and
`Φ(t, τ) = Π(t, τ)` (the Peano–Baker series).
DECISION: on an interval `I`; "∂/∂t" in the solution sense (`IsLTVMatSolutionOn`), uniqueness is
equality on `I`; `Φ = Π` is definitional for `stm`, so it is stated with the convergence of the
series for all `t, τ ∈ I` (both orders of `t`, `τ`, the backward use of the proof of
`l08:thm:peanobaker`). -/
theorem stm_unique (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    (∀ X X' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X →
      IsFundamentalMatrix I A X' → ∀ t ∈ I, ∀ τ ∈ I, X t * (X τ)⁻¹ = X' t * (X' τ)⁻¹) ∧
    (∀ τ ∈ I, (IsLTVMatSolutionOn I A (fun t => stm A t τ) ∧ stm A τ τ = 1) ∧
      ∀ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, IsLTVMatSolutionOn I A Y → Y τ = 1 →
        ∀ t ∈ I, Y t = stm A t τ) ∧
    ∀ t ∈ I, ∀ τ ∈ I,
      stm A t τ = peanoBaker A t τ ∧ HasSum (fun k => peanoBakerTerm A τ k t) (stm A t τ) := by
  refine ⟨fun X X' hX hX' t ht τ hτ => ?_, fun τ hτ => ⟨⟨stm_isLTVMatSolutionOn hI hA hτ,
    stm_self A τ⟩, fun Y hY hY1 t ht => ?_⟩, fun t ht τ hτ => ⟨rfl, (stm_global hI hA hτ).1 t ht⟩⟩
  · rw [← (stm_eq_fundamental hI hA hX ht hτ).2, ← (stm_eq_fundamental hI hA hX' ht hτ).2]
  · rw [ltvMatSolution_eq_stm_mul hI hA hτ hY ht, hY1, Matrix.mul_one]

/-- `l08:thm:zi` Let `A(·)` be piecewise continuous on an interval containing `t₀`. For every
`x₀`, `ẋ = A(t)x`, `x(t₀) = x₀`, has the unique solution `x(t) = Φ(t, t₀)x₀` on the whole interval.
DECISION: solutions are `IsLTVSolutionOn I A`; "unique" is: the formula is a solution with value
`x₀` at `t₀`, and every solution equals it on `I`. -/
theorem ltv_zero_input (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    (IsLTVSolutionOn I A (fun t => stm A t t₀ *ᵥ x₀) ∧ stm A t₀ t₀ *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → x t₀ = x₀ → ∀ t ∈ I, x t = stm A t t₀ *ᵥ x₀ := by
  refine ⟨⟨(stm_isLTVMatSolutionOn hI hA ht₀).mulVec x₀, by rw [stm_self, Matrix.one_mulVec]⟩,
    fun x hx hx0 t ht => ?_⟩
  rw [ltvSolution_eq_stm_mulVec hI hA ht₀ hx ht, hx0]

/-- `l08:thm:stmprops` For all `t, s, r` in the interval: (i) `Φ(t, t) = I`;
(ii) `Φ(t, s)Φ(s, r) = Φ(t, r)`; (iii) `Φ(t, s)` is invertible with `Φ(t, s)⁻¹ = Φ(s, t)`;
(iv) `∂Φ(t, s)/∂t = A(t)Φ(t, s)`; (v) `∂Φ(t, s)/∂s = -Φ(t, s)A(s)`;
(vi) `det Φ(t, s) = exp(∫_s^t tr A(σ) dσ)`.
DECISION: `A` piecewise continuous on the interval `I`; (iv) and (v) in the book's sense for such
`A`: `t ↦ Φ(t, s)` solves `Ẋ = A(t)X` on `I` and `s ↦ Φ(t, s)` is continuous on `I`, and the
derivatives hold (within `I`) at every point where `A` is continuous within `I` (the book's
one-sided-derivative convention of §8.6);
matrix derivatives in the `linftyOp` norm. -/
theorem ltv_stm_props (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ∀ s ∈ I, ∀ r ∈ I,
      stm A t t = 1 ∧ stm A t s * stm A s r = stm A t r ∧
      IsUnit (stm A t s).det ∧ (stm A t s)⁻¹ = stm A s t ∧
      (IsLTVMatSolutionOn I A (fun t' => stm A t' s) ∧
        (ContinuousWithinAt A I t →
          HasDerivWithinAt (fun t' => stm A t' s) (A t * stm A t s) I t)) ∧
      (ContinuousOn (fun s' => stm A t s') I ∧
        (ContinuousWithinAt A I s →
          HasDerivWithinAt (fun s' => stm A t s') (-(stm A t s * A s)) I s)) ∧
      (stm A t s).det = Real.exp (∫ σ in s..t, (A σ).trace) := by
  intro t ht s hs r hr
  have hts : stm A t s * stm A s t = 1 := by rw [stm_mul_stm hI hA ht hs ht, stm_self]
  obtain ⟨hc, hd⟩ := stm_snd hI hA ht
  refine ⟨stm_self A t, stm_mul_stm hI hA ht hs hr, IsUnit.of_mul_eq_one (stm A s t).det
    (by rw [← Matrix.det_mul, hts, Matrix.det_one]), Matrix.inv_eq_right_inv hts,
    ⟨stm_isLTVMatSolutionOn hI hA hs, fun hAt => hasDerivWithinAt_matrix_of_entries fun i m => by
      simpa [Matrix.mul_apply] using (stm_global hI hA hs).2.2 t ht hAt i m⟩,
    ⟨hc, fun hAs => hd s hs hAs⟩, det_stm_eq_exp hI hA ht hs⟩

/-- `l08:thm:forced` The unique solution of `ẋ = A(t)x + B(t)u`, `x(t₀) = x₀`, is
`x(t) = Φ(t, t₀)x₀ + ∫_{t₀}^t Φ(t, τ)B(τ)u(τ) dτ`, `t ≥ t₀`.
DECISION: `A`, `B`, `u` piecewise continuous on an interval `I ∋ t₀` (§8.5 standing assumption,
so the integrand is integrable); solutions are `IsLTVForcedSolutionOn` on `I ∩ [t₀, ∞)`; "unique"
is: the formula is a solution with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`
in `I`. -/
theorem ltv_variation_of_constants (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hu : IsPiecewiseContinuousOn I u) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      stm A t t₀ *ᵥ x₀ + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)
    (IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x → x t₀ = x₀ →
      ∀ t ∈ I, t₀ ≤ t → x t = xf t := by
  intro xf
  have hsub : ∀ {t}, t ∈ I → Set.uIcc t₀ t ⊆ I := fun ht => hI.uIcc_subset ht₀ ht
  -- integrands
  have hFc : ∀ {t}, t ∈ I → ContinuousOn (fun τ => stm A t τ) I := fun ht => (stm_snd hI hA ht).1
  have hFi : ∀ {t}, t ∈ I → ∀ i, IntervalIntegrable (fun τ => (stm A t τ *ᵥ (B τ *ᵥ u τ)) i)
      volume t₀ t := fun ht i => (pwc_mulVec_mulVec (hFc ht) hB hu i).intervalIntegrable (hsub ht)
  set h : ℝ → Fin n → ℝ := fun τ => stm A t₀ τ *ᵥ (B τ *ᵥ u τ) with hh
  have hhp : ∀ j, IsPiecewiseContinuousOn I (fun τ => h τ j) := fun j =>
    pwc_mulVec_mulVec (hFc ht₀) hB hu j
  -- representation on `I`
  have hrep : ∀ t ∈ I, ∀ i, xf t i = ∑ j, stm A t t₀ i j * (x₀ j + ∫ τ in t₀..t, h τ j) := by
    intro t ht i
    simp only [xf, Pi.add_apply]
    rw [intervalIntegral_eval (f := fun τ => stm A t τ *ᵥ (B τ *ᵥ u τ)) (hFi ht)]
    rw [intervalIntegral.integral_congr (g := fun τ => ∑ j, stm A t t₀ i j * h τ j)
        (fun τ hτ => ?_),
      intervalIntegral.integral_finsetSum fun j _ =>
        ((hhp j).intervalIntegrable (hsub ht)).const_mul _]
    · simp only [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, mul_add,
        Finset.sum_add_distrib]
    · simp only [hh]
      rw [← stm_mul_stm hI hA ht ht₀ (hsub ht hτ), ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
  -- exceptional set
  set S : Set ℝ := {t | t ∈ I ∧ ¬ContinuousWithinAt A I t} ∪
    {t | t ∈ I ∧ ¬ContinuousWithinAt B I t} ∪ {t | t ∈ I ∧ ¬ContinuousWithinAt u I t} with hS
  have hSf : ∀ a b, (S ∩ Set.Icc a b).Finite := fun a b => by
    simp only [hS, Set.union_inter_distrib_right]
    exact ((hA.discont_finite a b).union (hB.discont_finite a b)).union (hu.discont_finite a b)
  obtain ⟨-, hΦc, hΦd⟩ := stm_global hI hA ht₀
  have hW := fun j => integral_pwc_local hI (hhp j) ht₀
  -- `xf` solves on `I`
  have hcont : ContinuousOn xf I := by
    refine ContinuousOn.congr (f := fun t i => ∑ j, stm A t t₀ i j * (x₀ j + ∫ τ in t₀..t, h τ j))
      (continuousOn_pi.2 fun i => continuousOn_finsetSum _ fun j _ =>
        (hΦc i j).mul (continuousOn_const.add (hW j).1)) fun t ht => funext (hrep t ht)
  have hderiv : ∀ t ∈ I, t ∉ S →
      HasDerivWithinAt xf (A t *ᵥ xf t + B t *ᵥ u t) I t := by
    intro t ht htS
    simp only [hS, Set.mem_union, Set.mem_ofPred_eq, not_or] at htS
    have hAt : ContinuousWithinAt A I t := by by_contra hc; exact htS.1.1 ⟨ht, hc⟩
    have hBt : ContinuousWithinAt B I t := by by_contra hc; exact htS.1.2 ⟨ht, hc⟩
    have hut : ContinuousWithinAt u I t := by by_contra hc; exact htS.2 ⟨ht, hc⟩
    refine HasDerivWithinAt.congr_of_mem (f := fun t i => ∑ j, stm A t t₀ i j *
      (x₀ j + ∫ τ in t₀..t, h τ j)) (hasDerivWithinAt_pi.2 fun i => ?_)
      (fun s hs => funext (hrep s hs)) ht
    have := HasDerivWithinAt.sum (u := Finset.univ) fun j _ =>
      (hΦd t ht hAt i j).mul (((hW j).2 t ht (continuousWithinAt_mulVec_mulVec
        ((hFc ht₀) t ht) hBt hut j)).const_add (x₀ j))
    convert this using 1
    · funext s; simp
    · have hinv : stm A t t₀ * stm A t₀ t = 1 := by rw [stm_mul_stm hI hA ht ht₀ ht, stm_self]
      have e2 : ∑ j, stm A t t₀ i j * h t j = (B t *ᵥ u t) i := by
        simp only [hh]
        rw [show (∑ j, stm A t t₀ i j * (stm A t₀ t *ᵥ (B t *ᵥ u t)) j) =
          (stm A t t₀ *ᵥ (stm A t₀ t *ᵥ (B t *ᵥ u t))) i by simp [Matrix.mulVec, dotProduct],
          Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      simp only [Pi.add_apply, ← e2, mul_add, Finset.sum_add_distrib]
      simp only [Matrix.mulVec, dotProduct, hrep t ht, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm (f := fun j l => A t i l * (stm A t t₀ l j * x₀ j)),
        Finset.sum_comm (f := fun j l => A t i l * (stm A t t₀ l j * ∫ τ in t₀..t, h τ j))]
      have e3 : ∀ x : Fin n, ∑ k, A t i x * (stm A t t₀ x k * (x₀ k + ∫ τ in t₀..t, h τ k)) =
          ∑ k, A t i x * (stm A t t₀ x k * x₀ k) +
            ∑ k, A t i x * (stm A t t₀ x k * ∫ τ in t₀..t, h τ k) := fun x => by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [e3]
      rw [Finset.sum_add_distrib]
  set J := I ∩ Set.Ici t₀ with hJ
  have hJI : J ⊆ I := Set.inter_subset_left
  have hsol : IsLTVForcedSolutionOn J A B u xf :=
    ⟨hcont.mono hJI, S, hSf, fun t ht htS => (hderiv t ht.1 htS).mono hJI⟩
  have hx0 : xf t₀ = x₀ := by simp [xf, stm_self]
  refine ⟨⟨hsol, hx0⟩, fun x hx hxt₀ t ht htt => ?_⟩
  -- uniqueness: `x - xf` solves the homogeneous equation on `J`
  have hJc : J.OrdConnected := hI.inter Set.ordConnected_Ici
  have ht₀J : t₀ ∈ J := ⟨ht₀, Set.mem_Ici.2 le_rfl⟩
  obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
  obtain ⟨hfc, Sf, hSf', hfd⟩ := hsol
  have he : IsLTVSolutionOn J A (fun s => x s - xf s) := by
    refine ⟨hxc.sub hfc, Sx ∪ Sf, fun a b => by
      rw [Set.union_inter_distrib_right]; exact (hSx a b).union (hSf' a b), fun s hs hsS => ?_⟩
    rw [Set.mem_union, not_or] at hsS
    have := (hxd s hs hsS.1).sub (hfd s hs hsS.2)
    convert this using 1
    rw [Matrix.mulVec_sub]; abel
  have := ltvSolution_eq_stm_mulVec hJc (hA.mono hJI) ht₀J he ⟨ht, htt⟩
  rw [hxt₀, hx0, sub_self, Matrix.mulVec_zero] at this
  exact sub_eq_zero.1 this

/-- `l08:thm:response` (part: continuous time) For `t ≥ t₀` the output of
`ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is
`y(t) = C(t)Φ(t, t₀)x(t₀) + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ + D(t)u(t)`; the system is linear and
its response map decomposes into the zero-input response `x₀ ↦ C(t)Φ(t, t₀)x₀` and a zero-state
response linear in `u`.
DECISION: `A`, `B`, `C`, `D`, `u` piecewise continuous on `I ∋ t₀`; `x` any solution on
`I ∩ [t₀, ∞)`, `y` any signal with `y = Cx + Du` there; the response map `S x₀ u t` is the output
formula; "linear" is superposition over piecewise continuous inputs (written out: `Admissible`-type
classes and `IsLinearResponse ⊤` would put non-integrable inputs, with junk integrals, in scope). -/
theorem ltv_response (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (hB : IsPiecewiseContinuousOn I B) (hC : IsPiecewiseContinuousOn I C)
    (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    let S : (Fin n → ℝ) → (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
        D t *ᵥ u t
    (∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsPiecewiseContinuousOn I u → IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x →
      (∀ t ∈ I, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) → ∀ t ∈ I, t₀ ≤ t → y t = S (x t₀) u t) ∧
    (∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : ℝ → Fin m → ℝ),
      IsPiecewiseContinuousOn I u₁ → IsPiecewiseContinuousOn I u₂ → ∀ t ∈ I, t₀ ≤ t →
      S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t) ∧
    (∀ (x₀ : Fin n → ℝ) (t : ℝ), S x₀ 0 t = C t *ᵥ (stm A t t₀ *ᵥ x₀)) ∧
    ∀ (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuousOn I u → ∀ t ∈ I, t₀ ≤ t →
      S x₀ u t = S x₀ 0 t + S 0 u t := by
  -- `hC`, `hD`: approved hypotheses (piecewise continuous `C`, `D`); not needed here.
  have _ := hC
  have _ := hD
  intro S
  have hsub : ∀ {t}, t ∈ I → Set.uIcc t₀ t ⊆ I := fun ht => hI.uIcc_subset ht₀ ht
  have hint : ∀ {t}, t ∈ I → ∀ v : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn I v →
      IntervalIntegrable (fun τ => C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ v τ))) volume t₀ t := by
    intro t ht v hv
    exact intervalIntegrable_of_components fun i =>
      (pwc_comp_triple (stm_snd hI hA ht).1 hB hv
        (φ := fun q => (C t *ᵥ (q.1 *ᵥ (q.2.1 *ᵥ q.2.2))) i)
        (by fun_prop)).intervalIntegrable (hsub ht)
  have hint' : ∀ {t}, t ∈ I → ∀ v : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn I v →
      IntervalIntegrable (fun τ => stm A t τ *ᵥ (B τ *ᵥ v τ)) volume t₀ t := by
    intro t ht v hv
    exact intervalIntegrable_of_components fun i =>
      (pwc_comp_triple (stm_snd hI hA ht).1 hB hv (φ := fun q => (q.1 *ᵥ (q.2.1 *ᵥ q.2.2)) i)
        (by fun_prop)).intervalIntegrable (hsub ht)
  refine ⟨fun u x y hu hx hy t ht htt => ?_, fun α₁ α₂ x₁ x₂ u₁ u₂ hu₁ hu₂ t ht _ => ?_,
    fun x₀ t => by simp [S], fun x₀ u _ t _ _ => by simp [S]; abel⟩
  · have hv := ltv_variation_of_constants I hI A B u hA hB hu t₀ ht₀ (x t₀)
    dsimp only at hv
    rw [hy t ht htt, hv.2 x hx rfl t ht htt]
    simp only [S, Matrix.mulVec_add, rectMulVec_intervalIntegral (C t) (hint' ht u hu)]
  · have hlin : (∫ τ in t₀..t, (α₁ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₁ τ))) +
        α₂ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₂ τ))))) =
        α₁ • (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₁ τ))) +
          α₂ • ∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₂ τ)) := by
      rw [intervalIntegral.integral_add
        (f := fun τ => α₁ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₁ τ))))
        (g := fun τ => α₂ • (C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u₂ τ))))
        ((hint ht u₁ hu₁).smul α₁) ((hint ht u₂ hu₂).smul α₂),
        intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    simp only [S, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hlin]
    simp only [smul_add]
    abel

/-- `l08:thm:response` (part: in general neither is time-invariant) Neither the continuous-time
nor the discrete-time LTV system is time-invariant in general: `Φ(t + T, t₀ + T) ≠ Φ(t, t₀)`,
with instances `l08:ex:factorial` and `l08:ex:stmtriangular`.
DECISION: "time-invariant" is the approved `IsTimeInvariant` (`l06:def:ti`) of the zero-input
response map (`C = I`, `D = 0`, no input, `X₀ = univ`, `U = {0}`), refuted on the two instances;
the continuous-time `A(t) = [0 1; 0 1/t]` is used on `[1, ∞)` only (the refutation is at
`t₀ = 1`, `T = 1`). The discrete-time output formula and
linearity are `dt_response_ltv`. -/
theorem ltv_response_not_timeInvariant :
    (let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![(t : ℝ) + 1]
     let S : ℤ → (Fin 1 → ℝ) → (ℤ → Fin 0 → ℝ) → ℤ → Fin 1 → ℝ := fun t₀ x₀ _ t =>
       dtSTM A t t₀ *ᵥ x₀
     dtSTM A (2 + 1) (0 + 1) ≠ dtSTM A 2 0 ∧ ¬ IsTimeInvariant Set.univ {0} S) ∧
    (let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
     let S : ℝ → (Fin 2 → ℝ) → (ℝ → Fin 0 → ℝ) → ℝ → Fin 2 → ℝ := fun t₀ x₀ _ t =>
       stm A t t₀ *ᵥ x₀
     stm A (2 + 1) (1 + 1) ≠ stm A 2 1 ∧ ¬ IsTimeInvariant Set.univ {0} S) := by
  refine ⟨?_, ?_⟩
  · intro A S
    have h31 : dtSTM A 3 1 = !![6] := by
      ext i j; fin_cases i; fin_cases j
      simp [A, dtSTM, List.range_succ]; norm_num
    have h20 : dtSTM A 2 0 = !![2] := by
      ext i j; fin_cases i; fin_cases j
      simp [A, dtSTM, List.range_succ]; norm_num
    have hne : dtSTM A (2 + 1) (0 + 1) ≠ dtSTM A 2 0 := by
      norm_num only [h31, h20]
      intro h
      have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
      norm_num at this
    refine ⟨hne, fun h => hne ?_⟩
    have := h 0 1 ![1] (Set.mem_univ _) 0 rfl 2 (by norm_num)
    simp only [S] at this
    norm_num only [h31, h20] at this ⊢
    have := congrFun this 0
    simp [Matrix.mulVec, dotProduct] at this
  · intro A S
    have h32 : stm A 3 2 = !![1, 5 / 4; 0, 3 / 2] := by
      rw [stm_example_tri (by norm_num) (by norm_num)]; norm_num
    have h21 : stm A 2 1 = !![1, 3 / 2; 0, 2] := by
      rw [stm_example_tri (by norm_num) (by norm_num)]; norm_num
    have hne : stm A (2 + 1) (1 + 1) ≠ stm A 2 1 := by
      norm_num only [h32, h21]
      intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
      norm_num at this
    refine ⟨hne, fun h => ?_⟩
    have := h 1 1 ![0, 1] (Set.mem_univ _) 0 rfl 2 (by norm_num)
    simp only [S] at this
    norm_num only [h32, h21] at this
    have := congrFun this 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    norm_num at this

/-- `l08:pro:cob` Let `P(t)` be differentiable and invertible for every `t`, `z = P(t)x`. If `x`
satisfies `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u`, `x(t₀) = x₀`, then `ż = Â(t)z + B̂(t)u`,
`y = Ĉ(t)z + D̂(t)u`, `z(t₀) = P(t₀)x₀`, with `Â = ṖP⁻¹ + PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`.
Conversely, if `z` satisfies the transformed equations then `x = P⁻¹z` satisfies the original
ones, and `𝒮̂(t₀, P(t₀)x₀, u) = 𝒮(t₀, x₀, u)` for every `t₀`, `x₀`, `u`.
DECISION: on an interval `I` with `A`, `B`, `C`, `D`, `u` piecewise continuous; "differentiable"
in the §8.6 convention: `P` continuous on `I`, with derivative `Ṗ(t) = P'(t)` within `I` off a set
with finitely many points in every bounded interval. DECISION: the added hypothesis `P'`
is piecewise continuous on `I`, so that `Â` is piecewise
continuous and `Φ̂` exists (the book's standing assumption for every coefficient matrix). The
response maps are the output formulas of `l08:thm:response`, compared for `t ≥ t₀` in `I`. -/
theorem ltv_change_of_variables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u) :
    let Ah : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹
    let Bh : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t => P t * B t
    let Ch : ℝ → Matrix (Fin p) (Fin n) ℝ := fun t => C t * (P t)⁻¹
    let Dh : ℝ → Matrix (Fin p) (Fin m) ℝ := D
    (∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsLTVForcedSolutionOn I A B u x → (∀ t ∈ I, y t = C t *ᵥ x t + D t *ᵥ u t) → x t₀ = x₀ →
      IsLTVForcedSolutionOn I Ah Bh u (fun t => P t *ᵥ x t) ∧
      (∀ t ∈ I, y t = Ch t *ᵥ (P t *ᵥ x t) + Dh t *ᵥ u t) ∧ P t₀ *ᵥ x t₀ = P t₀ *ᵥ x₀) ∧
    (∀ (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsLTVForcedSolutionOn I Ah Bh u z → (∀ t ∈ I, y t = Ch t *ᵥ z t + Dh t *ᵥ u t) →
      z t₀ = P t₀ *ᵥ x₀ →
      IsLTVForcedSolutionOn I A B u (fun t => (P t)⁻¹ *ᵥ z t) ∧
      (∀ t ∈ I, y t = C t *ᵥ ((P t)⁻¹ *ᵥ z t) + D t *ᵥ u t) ∧ (P t₀)⁻¹ *ᵥ z t₀ = x₀) ∧
    ∀ (x₀ : Fin n → ℝ), ∀ t ∈ I, t₀ ≤ t →
      Ch t *ᵥ (stm Ah t t₀ *ᵥ (P t₀ *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch t *ᵥ (stm Ah t τ *ᵥ (Bh τ *ᵥ u τ))) + Dh t *ᵥ u t =
        C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
          D t *ᵥ u t := by
  intro Ah Bh Ch Dh
  -- `hB`, `hC`, `hD`, `hu`: approved hypotheses (piecewise continuous data); not needed here.
  have _ := hB
  have _ := hC
  have _ := hD
  have _ := hu
  have hPi := continuousOn_matrix_inv hPc hPinv
  have hPPi : ∀ t ∈ I, (P t)⁻¹ * P t = 1 := fun t ht => Matrix.nonsing_inv_mul _ (hPinv t ht)
  have hPiP : ∀ t ∈ I, P t * (P t)⁻¹ = 1 := fun t ht => Matrix.mul_nonsing_inv _ (hPinv t ht)
  refine ⟨fun x₀ x y hx hy hx0 => ?_, fun x₀ z y hz hy hz0 => ?_, fun x₀ t ht h0t => ?_⟩
  · obtain ⟨hxc, Sx, hSx, hxd⟩ := hx
    refine ⟨⟨continuousOn_sq_mulVec hPc hxc, Sx ∪ E, fun a b => by
        rw [Set.union_inter_distrib_right]; exact (hSx a b).union (hE a b),
      fun t ht htS => ?_⟩, fun t ht => ?_, by rw [hx0]⟩
    · rw [Set.mem_union, not_or] at htS
      refine (hasDerivWithinAt_mulVec (hP' t ht htS.2) (hxd t ht htS.1)).congr_deriv ?_
      have alg : ∀ (Q Q' R F : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
          (v : Fin n → ℝ) (w : Fin m → ℝ), R * Q = 1 →
          Q' *ᵥ v + Q *ᵥ (F *ᵥ v + G *ᵥ w) = (Q' * R + Q * F * R) *ᵥ (Q *ᵥ v) + (Q * G) *ᵥ w := by
        intro Q Q' R F G v w h
        simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
        simp only [Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_one, Matrix.add_mulVec,
          add_assoc]
      exact alg _ _ _ _ _ _ _ (hPPi t ht)
    · have alg : ∀ (Q R : Matrix (Fin n) (Fin n) ℝ) (Cm : Matrix (Fin p) (Fin n) ℝ)
          (v : Fin n → ℝ), R * Q = 1 → Cm *ᵥ v = (Cm * R) *ᵥ (Q *ᵥ v) := by
        intro Q R Cm v h
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one]
      rw [hy t ht]
      exact congrArg (· + D t *ᵥ u t) (alg _ _ _ _ (hPPi t ht))
  · obtain ⟨hzc, Sz, hSz, hzd⟩ := hz
    refine ⟨⟨continuousOn_sq_mulVec hPi hzc, Sz ∪ E, fun a b => by
        rw [Set.union_inter_distrib_right]; exact (hSz a b).union (hE a b),
      fun t ht htS => ?_⟩, fun t ht => ?_, ?_⟩
    · rw [Set.mem_union, not_or] at htS
      refine (hasDerivWithinAt_mulVec (hasDerivWithinAt_matrix_inv (hP' t ht htS.2) (hPinv t ht))
        (hzd t ht htS.1)).congr_deriv ?_
      have alg : ∀ (Q Q' R F : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin m) ℝ)
          (v : Fin n → ℝ) (w : Fin m → ℝ), R * Q = 1 → Q * R = 1 →
          -(R * Q' * R) *ᵥ v + R *ᵥ ((Q' * R + Q * F * R) *ᵥ v + (Q * G) *ᵥ w) =
            F *ᵥ (R *ᵥ v) + G *ᵥ w := by
        intro Q Q' R F G v w h h'
        simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc, h, Matrix.one_mul]
        abel
      exact alg _ _ _ _ _ _ _ (hPPi t ht) (hPiP t ht)
    · rw [hy t ht]
      simp only [Ch, Dh, Matrix.mulVec_mulVec]
    · rw [hz0, Matrix.mulVec_mulVec, hPPi t₀ ht₀, Matrix.one_mulVec]
  · have hcob := stm_change_of_variables_aux I hI A hA P P' hPc hPinv E hE hP' hP'pc
    have alg1 : ∀ (Q R Q₀ R₀ F : Matrix (Fin n) (Fin n) ℝ) (Cm : Matrix (Fin p) (Fin n) ℝ)
        (v : Fin n → ℝ), R * Q = 1 → R₀ * Q₀ = 1 →
        (Cm * R) *ᵥ ((Q * F * R₀) *ᵥ (Q₀ *ᵥ v)) = Cm *ᵥ (F *ᵥ v) := by
      intro Q R Q₀ R₀ F Cm v h h₀
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, h₀, Matrix.mul_one]
      rw [← Matrix.mul_assoc R, h, Matrix.one_mul]
    have alg2 : ∀ (Q R Q₀ R₀ F : Matrix (Fin n) (Fin n) ℝ) (Cm : Matrix (Fin p) (Fin n) ℝ)
        (G : Matrix (Fin n) (Fin m) ℝ) (w : Fin m → ℝ), R * Q = 1 → R₀ * Q₀ = 1 →
        (Cm * R) *ᵥ ((Q * F * R₀) *ᵥ ((Q₀ * G) *ᵥ w)) = Cm *ᵥ (F *ᵥ (G *ᵥ w)) := by
      intro Q R Q₀ R₀ F Cm G w h h₀
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R₀ Q₀ G, h₀, Matrix.one_mul, ← Matrix.mul_assoc R Q, h, Matrix.one_mul]
    have hint : (∫ τ in t₀..t, Ch t *ᵥ (stm Ah t τ *ᵥ (Bh τ *ᵥ u τ))) =
        ∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ)) :=
      intervalIntegral.integral_congr fun τ hτ => by
        have hτI := hI.uIcc_subset ht₀ ht hτ
        simp only [Ch, Bh, Ah, hcob t ht τ hτI]
        exact alg2 _ _ _ _ _ _ _ _ (hPPi t ht) (hPPi τ hτI)
    rw [hint]
    simp only [Ch, Ah, Dh, hcob t ht t₀ ht₀]
    rw [alg1 _ _ _ _ _ _ _ (hPPi t ht) (hPPi t₀ ht₀)]

/-- `l08:thm:cobstm` With `P` as in `l08:pro:cob`, the transition matrix of `ż = Â(t)z`,
`Â = ṖP⁻¹ + PAP⁻¹`, is `Φ̂(t, t₀) = P(t)Φ(t, t₀)P(t₀)⁻¹`.
DECISION: hypotheses as `change_of_variables_ltv` (including `P'` piecewise continuous); for all
`t, t₀ ∈ I`. -/
theorem stm_change_of_variables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t)
    (hP'pc : IsPiecewiseContinuousOn I P') :
    ∀ t ∈ I, ∀ t₀ ∈ I,
      stm (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) t t₀ = P t * stm A t t₀ * (P t₀)⁻¹ :=
  stm_change_of_variables_aux I hI A hA P P' hPc hPinv E hE hP' hP'pc

/-- `l08:def:lyapunov` A differentiable matrix function `P(t)` is a Lyapunov transformation on an
interval if `P(t)`, `P(t)⁻¹` and `Ṗ(t)` are all bounded on it.
DECISION: `IsLyapunovTransformation I P` (real or complex
entries; entrywise bounds;
"differentiable" in the §8.6 convention; invertibility on `I` is part of the notion, since
`P(t)⁻¹` must exist). -/
theorem isLyapunovTransformation_iff (I : Set ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovTransformation I P ↔
      ContinuousOn P I ∧ (∀ t ∈ I, IsUnit (P t).det) ∧
        ∃ (S : Set ℝ) (P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
          (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
          ∀ t ∈ I, (∀ i j, ‖P t i j‖ ≤ c ∧ ‖(P t)⁻¹ i j‖ ≤ c) ∧
            (t ∉ S → ∀ i j,
              HasDerivWithinAt (fun s => P s i j) (P' t i j) I t ∧ ‖P' t i j‖ ≤ c) :=
  Iff.rfl

/-- `l08:def:periodic` `ẋ = A(t)x` is `T`-periodic (`T > 0`) if `A` is piecewise continuous on `ℝ`
and `A(t + T) = A(t)` for all `t`. `M = Φ(T, 0)` is the monodromy matrix, its eigenvalues
`μ₁, …, μₙ ∈ ℂ` the Floquet multipliers, and any `ρ ∈ ℂ` with `e^{ρT} = μ` a Floquet exponent of
the multiplier `μ`.
DECISION: `IsPeriodicLTV A T` and `monodromy A T`; multipliers are
`spectrum ℂ (toℂ (monodromy A T))` (with repetition through `charpoly`), exponents are written
out (`conv-floquet`). -/
theorem isPeriodicLTV_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    (IsPeriodicLTV A T ↔
      0 < T ∧ IsPiecewiseContinuousOn Set.univ A ∧ ∀ t, A (t + T) = A t) ∧
    monodromy A T = stm A T 0 :=
  ⟨Iff.rfl, rfl⟩

/-- `l08:lem:shift` If `ẋ = A(t)x` is `T`-periodic, `Φ(t + T, τ + T) = Φ(t, τ)` for all `t, τ`,
and `Φ(t + kT, τ) = Φ(t, τ)Φ(τ + T, τ)ᵏ` (`k = 0, 1, 2, …`). In particular `x(kT) = Mᵏx(0)` for
every solution.
DECISION: solutions on `ℝ` (`IsLTVSolutionOn Set.univ`). -/
theorem stm_periodic_shift (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    (∀ t τ : ℝ, stm A (t + T) (τ + T) = stm A t τ) ∧
    (∀ (t τ : ℝ) (k : ℕ), stm A (t + k * T) τ = stm A t τ * stm A (τ + T) τ ^ k) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x →
      ∀ k : ℕ, x (k * T) = monodromy A T ^ k *ᵥ x 0 := by
  obtain ⟨-, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have hsh := stm_shift_of_periodic hApc hper
  have hpow : ∀ (k : ℕ) (t τ : ℝ), stm A (t + k * T) τ = stm A t τ * stm A (τ + T) τ ^ k := by
    intro k
    induction k with
    | zero => intro t τ; simp
    | succ k ih =>
      intro t τ
      have e : t + ((k + 1 : ℕ) : ℝ) * T = (t + T) + k * T := by push_cast; ring
      rw [e, ih, ← stm_mul_stm hI hApc (Set.mem_univ _) (Set.mem_univ (τ + T)) (Set.mem_univ τ),
        hsh, pow_succ', Matrix.mul_assoc]
  refine ⟨hsh, fun t τ k => hpow k t τ, fun x hx k => ?_⟩
  rw [ltvSolution_eq_stm_mulVec hI hApc (Set.mem_univ 0) hx (Set.mem_univ _)]
  have := hpow k 0 0
  simp only [zero_add] at this
  rw [this, stm_self, Matrix.one_mul, monodromy]

/-- `l08:pro:multipliers` For every `τ`, `Φ(τ + T, τ) = Φ(τ, 0)MΦ(τ, 0)⁻¹` is similar to `M`;
hence its eigenvalues are the Floquet multipliers, whatever `τ` is. Moreover
`μ₁μ₂⋯μₙ = det M = exp(∫₀ᵀ tr A(s) ds) ≠ 0`.
DECISION: "its eigenvalues are the multipliers" with multiplicity (equal characteristic
polynomials) and as sets; the multipliers listed with repetition, `χ_{toℂ M} = ∏ (X - μᵢ)`. -/
theorem floquet_multipliers (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    (∀ τ : ℝ, IsUnit (stm A τ 0).det ∧
      stm A (τ + T) τ = stm A τ 0 * monodromy A T * (stm A τ 0)⁻¹ ∧
      (toℂ (stm A (τ + T) τ)).charpoly = (toℂ (monodromy A T)).charpoly ∧
      spectrum ℂ (toℂ (stm A (τ + T) τ)) = spectrum ℂ (toℂ (monodromy A T))) ∧
    ∀ mu : Fin n → ℂ,
      (toℂ (monodromy A T)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) →
      ∏ i, mu i = ((monodromy A T).det : ℂ) ∧
      (monodromy A T).det = Real.exp (∫ s in (0)..T, (A s).trace) ∧ (monodromy A T).det ≠ 0 := by
  obtain ⟨-, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have u := Set.mem_univ (α := ℝ)
  refine ⟨fun τ => ?_, fun mu hmu => ?_⟩
  · have hdet : IsUnit (stm A τ 0).det := by
      rw [det_stm_eq_exp hI hApc (u _) (u _)]; exact (Real.exp_pos _).ne'.isUnit
    have hinv : (stm A τ 0)⁻¹ = stm A 0 τ :=
      Matrix.inv_eq_left_inv (by rw [stm_mul_stm hI hApc (u _) (u _) (u _), stm_self])
    have hsim : stm A (τ + T) τ = stm A τ 0 * monodromy A T * (stm A τ 0)⁻¹ := by
      rw [hinv, monodromy, ← stm_mul_stm hI hApc (u _) (u T) (u τ),
        ← stm_mul_stm hI hApc (u T) (u 0) (u τ), ← Matrix.mul_assoc]
      congr 2
      simpa using stm_shift_of_periodic hApc hper τ 0
    have hcp : (toℂ (stm A (τ + T) τ)).charpoly = (toℂ (monodromy A T)).charpoly := by
      rw [hsim, hinv, Matrix.mul_assoc, toℂ_mul, Matrix.charpoly_mul_comm, toℂ_mul,
        Matrix.mul_assoc, ← toℂ_mul, ← toℂ_mul, stm_mul_stm hI hApc (u _) (u _) (u _), stm_self,
        Matrix.mul_one]
    refine ⟨hdet, hsim, hcp, ?_⟩
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hcp]
  · have hdetM : (monodromy A T).det = Real.exp (∫ s in (0)..T, (A s).trace) :=
      det_stm_eq_exp hI hApc (u _) (u _)
    refine ⟨?_, hdetM, by rw [hdetM]; exact (Real.exp_pos _).ne'⟩
    have h1 : ((monodromy A T).det : ℂ) = (toℂ (monodromy A T)).det :=
      Complex.ofRealHom.map_det (monodromy A T)
    rw [h1, Matrix.det_eq_sign_charpoly_coeff, hmu, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
      Finset.prod_neg, Fintype.card_fin, Finset.card_univ]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `l08:thm:floquet` Let `ẋ = A(t)x` be `T`-periodic with monodromy `M`, and `R ∈ ℂ^{n×n}` with
`e^{RT} = M`. Then `Φ(t, 0) = Q(t)e^{Rt}`, `Q(t) = Φ(t, 0)e^{-Rt}`, where `Q` is `T`-periodic,
continuous, invertible for all `t`, with `Q(0) = I`. The eigenvalues of `R` are Floquet exponents
of the multipliers, and every solution is `x(t) = Q(t)e^{Rt}x(0)`.
DECISION: complex `R` and `Q` (the real `Φ`, `M`, `x` enter through `toℂ` and the coercion
`ℝ → ℂ`); `e^{Rt}` is `NormedSpace.exp ((t : ℂ) • R)`; solutions on `ℝ`. -/
theorem floquet (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : NormedSpace.exp ((T : ℂ) • R) = toℂ (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      toℂ (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    (∀ t : ℝ, toℂ (stm A t 0) = Q t * NormedSpace.exp ((t : ℂ) • R)) ∧
    (∀ t : ℝ, Q (t + T) = Q t) ∧ Continuous Q ∧ (∀ t : ℝ, IsUnit (Q t).det) ∧ Q 0 = 1 ∧
    (∀ ρ ∈ spectrum ℂ R, Complex.exp (ρ * T) ∈ spectrum ℂ (toℂ (monodromy A T))) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      (fun i => (x t i : ℂ)) = Q t *ᵥ (NormedSpace.exp ((t : ℂ) • R) *ᵥ fun i => (x 0 i : ℂ)) := by
  intro Q
  obtain ⟨hT, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have u := Set.mem_univ (α := ℝ)
  have hE := fun X => exp_neg_mul_exp_cmatrix (n := n) X
  have hrep : ∀ t : ℝ, toℂ (stm A t 0) = Q t * NormedSpace.exp ((t : ℂ) • R) := by
    intro t
    simp only [Q]
    rw [Matrix.mul_assoc, (hE _).1, Matrix.mul_one]
  have hdetΦ : ∀ t, IsUnit (stm A t 0).det := fun t => by
    rw [det_stm_eq_exp hI hApc (u _) (u _)]; exact (Real.exp_pos _).ne'.isUnit
  refine ⟨hrep, fun t => ?_, ?_, fun t => ?_, ?_, fun ρ hρ => ?_, fun x hx t => ?_⟩
  · simp only [Q]
    have h1 : stm A (t + T) 0 = stm A t 0 * monodromy A T := by
      rw [monodromy, ← stm_mul_stm hI hApc (u _) (u T) (u 0)]
      congr 1
      simpa using stm_shift_of_periodic hApc hper t 0
    have h2 : NormedSpace.exp (-(((t + T : ℝ) : ℂ) • R)) =
        NormedSpace.exp (-((T : ℂ) • R)) * NormedSpace.exp (-((t : ℂ) • R)) := by
      have key := NormedSpace.exp_add_of_commute
        (((Commute.refl R).smul_left (T : ℂ)).smul_right (t : ℂ)).neg_left.neg_right
      have e : -(((t + T : ℝ) : ℂ) • R) = -((T : ℂ) • R) + -((t : ℂ) • R) := by
        push_cast; rw [add_smul]; abel
      rw [e]; exact key
    rw [h1, toℂ_mul, ← hR, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _),
      (hE _).2, Matrix.one_mul]
  · simp only [Q]
    refine Continuous.mul ?_ (by fun_prop)
    exact (continuousOn_univ.1 (stm_continuousOn_fst hI hApc (u 0))).matrix_map
      Complex.continuous_ofReal
  · simp only [Q]
    rw [Matrix.det_mul]
    exact (isUnit_det_toℂ (hdetΦ t)).mul ((Matrix.isUnit_iff_isUnit_det _).1
      (IsUnit.of_mul_eq_one _ (hE _).2))
  · simp only [Q]
    rw [stm_self, toℂ_one]
    simp
  · have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
    have hz : (Units.mk0 (T : ℂ) hT0) • ρ ∈ spectrum ℂ ((Units.mk0 (T : ℂ) hT0) • R) :=
      spectrum.smul_mem_smul_iff.2 hρ
    simp only [Units.smul_def, Units.val_mk0] at hz
    have := spectrum.exp_mem_exp (𝕜 := ℂ) _ hz
    rw [← hR, Complex.exp_eq_exp_ℂ, mul_comm, ← smul_eq_mul]
    exact this
  · have h := hrep t
    simp only [Q] at h
    rw [Matrix.mulVec_mulVec, ← h, toℂ_mulVec_ofReal,
      ← ltvSolution_eq_stm_mulVec hI hApc (u 0) hx (u t)]

/-- `l08:cor:reducible` With `Q`, `R` as in `l08:thm:floquet`, `z = Q(t)⁻¹x` is a Lyapunov
transformation (complex in general), and in the new coordinates the system is time-invariant:
`ż = Rz`.
DECISION: the transformation is `P = Q⁻¹` (`IsLyapunovTransformation` over `ℂ`, on `ℝ`);
"`ż = Rz`" is: for every solution `x` on `ℝ`, `z = Q⁻¹x` (complexified) has derivative `Rz(t)` at
every `t` (the transformed `Â = R` is constant, so no exceptional points). -/
theorem floquet_reducible (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : NormedSpace.exp ((T : ℂ) • R) = toℂ (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      toℂ (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    IsLyapunovTransformation Set.univ (fun t => (Q t)⁻¹) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      HasDerivAt (fun s => (Q s)⁻¹ *ᵥ fun i => (x s i : ℂ))
        (R *ᵥ ((Q t)⁻¹ *ᵥ fun i => (x t i : ℂ))) t := by
  intro Q
  have hF := floquet A T hA R hR
  simp only at hF
  obtain ⟨-, hQper0, hQc0, hQdet0, -, -, hsol0⟩ := hF
  have hQper : ∀ t, Q (t + T) = Q t := hQper0
  have hQc : Continuous Q := hQc0
  have hQdet : ∀ t, IsUnit (Q t).det := hQdet0
  have hsol : ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      (fun i => (x t i : ℂ)) = Q t *ᵥ (NormedSpace.exp ((t : ℂ) • R) *ᵥ fun i => (x 0 i : ℂ)) :=
    hsol0
  obtain ⟨hT, hApc, hper⟩ := hA
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have u := Set.mem_univ (α := ℝ)
  set E : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => NormedSpace.exp ((s : ℂ) • R) with hEdef
  set Φc : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => toℂ (stm A 0 s) with hΦc
  have hPeq : ∀ s, (Q s)⁻¹ = E s * Φc s := fun s => by
    refine Matrix.inv_eq_left_inv ?_
    simp only [Q, E, Φc]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (toℂ _), ← toℂ_mul,
      stm_mul_stm hI hApc (u _) (u _) (u _), stm_self, toℂ_one, Matrix.one_mul]
    exact (exp_neg_mul_exp_cmatrix _).2
  have hEc : Continuous E := by simp only [E]; fun_prop
  have hΦcc : Continuous Φc :=
    (continuousOn_univ.1 (stm_snd hI hApc (u 0)).1).matrix_map Complex.continuous_ofReal
  have hPc : Continuous fun s => (Q s)⁻¹ := by
    simp only [hPeq]; exact hEc.mul hΦcc
  -- the derivative of `P = Q⁻¹`
  set P' : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => R * (Q t)⁻¹ - (Q t)⁻¹ * toℂ (A t)
  have hPd : ∀ t, ContinuousWithinAt A Set.univ t →
      HasDerivAt (fun s => (Q s)⁻¹) (P' t) t := by
    intro t hAt
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toContinuousLinearMap
      { toFun := toℂ, map_add' := fun X Y => by ext; simp [toℂ],
        map_smul' := fun c X => by ext; simp [toℂ] }
    have h1 := hasDerivWithinAt_univ.1 ((stm_snd hI hApc (u 0)).2 t (u t) hAt)
    have h2 : HasDerivAt Φc (toℂ (-(stm A 0 t * A t))) t := L.hasFDerivAt.comp_hasDerivAt t h1
    have h3 := (hasDerivAt_exp_ofReal_smul R t).mul h2
    have e : (fun s => (Q s)⁻¹) = fun s => E s * Φc s := funext hPeq
    rw [e]
    refine h3.congr_deriv ?_
    simp only [P', hPeq, E, Φc]
    have ht : toℂ (-(stm A 0 t * A t)) = -(toℂ (stm A 0 t) * toℂ (A t)) := by
      rw [← toℂ_mul]; ext; simp [toℂ]
    rw [ht]
    have alg : ∀ (Rm Em F G : Matrix (Fin n) (Fin n) ℂ),
        Rm * Em * F + Em * (-(F * G)) = Rm * (Em * F) - Em * F * G := fun Rm Em F G => by
      simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    exact alg _ _ _ _
  -- periodicity and bounds
  have hg : Function.Periodic (fun t => ((Q t)⁻¹, Q t, A t)) T := fun t => by
    simp only [hQper, hper]
  obtain ⟨c1, hc1⟩ := exists_entry_bound_of_continuousOn (a := 0) (b := T) hPc.continuousOn
  obtain ⟨c2, hc2⟩ := exists_entry_bound_of_continuousOn (a := 0) (b := T) hQc.continuousOn
  have hAb := fun i j => (hApc.comp (g := fun X : Matrix (Fin n) (Fin n) ℝ => X i j)
    (by fun_prop)).exists_bound (a := 0) (b := T) (Set.subset_univ _)
  choose c3 hc3 using hAb
  obtain ⟨cR, hcR⟩ : ∃ c, ∀ i j, ‖R i j‖ ≤ c :=
    ⟨∑ i, ∑ j, ‖R i j‖, fun i j => (Finset.single_le_sum (f := fun j => ‖R i j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i => ∑ j, ‖R i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))⟩
  set cA := ∑ i, ∑ j, max (c3 i j) 0
  have hcA : ∀ s ∈ Set.Icc 0 T, ∀ i j, ‖toℂ (A s) i j‖ ≤ cA := fun s hs i j => by
    simp only [toℂ, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    refine (hc3 i j s hs).trans ((le_max_left _ 0).trans ?_)
    refine (Finset.single_le_sum (f := fun j => max (c3 i j) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, max (c3 i j) 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)
  set c := max (max c1 c2) (n * (cR * c1) + n * (c1 * cA))
  have hred : ∀ t, ∃ y ∈ Set.Icc 0 T, (Q t)⁻¹ = (Q y)⁻¹ ∧ Q t = Q y ∧ A t = A y := fun t => by
    obtain ⟨y, hy, hgy⟩ := hg.exists_mem_Ico₀ hT t
    simp only [Prod.mk.injEq] at hgy
    exact ⟨y, Set.Ico_subset_Icc_self hy, hgy⟩
  refine ⟨⟨hPc.continuousOn, fun t _ => Matrix.isUnit_nonsing_inv_det _ (hQdet t),
    {t | t ∈ Set.univ ∧ ¬ContinuousWithinAt A Set.univ t}, P', c, hApc.discont_finite,
    fun t _ => ?_⟩, fun x hx t => ?_⟩
  · obtain ⟨y, hy, hPy, hQy, hAy⟩ := hred t
    refine ⟨fun i j => ⟨?_, ?_⟩, fun htS i j => ⟨?_, ?_⟩⟩
    · change ‖(Q t)⁻¹ i j‖ ≤ c
      rw [hPy]; exact (hc1 y hy i j).trans ((le_max_left _ _).trans (le_max_left _ _))
    · change ‖((Q t)⁻¹)⁻¹ i j‖ ≤ c
      rw [Matrix.nonsing_inv_nonsing_inv _ (hQdet t), hQy]
      exact (hc2 y hy i j).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hAt : ContinuousWithinAt A Set.univ t := by
        by_contra h; exact htS ⟨Set.mem_univ _, h⟩
      let Lij : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
        { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact hasDerivWithinAt_univ.2 (Lij.hasFDerivAt.comp_hasDerivAt t (hPd t hAt))
    · simp only [P', hPy, hAy, Matrix.sub_apply]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_apply_le hcR (hc1 y hy) i j)
        (norm_mul_apply_le (hc1 y hy) (hcA y hy) i j)).trans (le_max_right _ _))
  · have hz : ∀ s, (Q s)⁻¹ *ᵥ (fun i => (x s i : ℂ)) = E s *ᵥ (fun i => (x 0 i : ℂ)) := fun s => by
      have alg : ∀ (Qm Em : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ), Qm⁻¹ * Qm = 1 →
          Qm⁻¹ *ᵥ (Qm *ᵥ (Em *ᵥ v)) = Em *ᵥ v := fun Qm Em v h => by
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
      rw [hsol x hx s]
      exact alg _ _ _ (Matrix.nonsing_inv_mul _ (hQdet s))
    have e : (fun s => (Q s)⁻¹ *ᵥ fun i => (x s i : ℂ)) =
        fun s => E s *ᵥ (fun i => (x 0 i : ℂ)) := funext hz
    rw [e, hz t]
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
      { toFun := fun X => X *ᵥ (fun i => (x 0 i : ℂ)),
        map_add' := fun X Y => Matrix.add_mulVec _ _ _,
        map_smul' := fun r X => by
          ext; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
    have := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_ofReal_smul R t)
    refine this.congr_deriv ?_
    exact (Matrix.mulVec_mulVec (fun i => (x 0 i : ℂ)) R (E t)).symm

section ExampleHelpers

/-- Helper (no book label, l08:ex:scalarperiodic): `exp(c • I) = [exp c]` for `1 × 1` matrices. -/
theorem exp_smul_one_fin_one (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = !![Real.exp c] := by
  have hf : Continuous (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [Algebra.algebraMap_eq_smul_one']; fun_prop
  have h := NormedSpace.map_exp (algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ)) hf c
  simp only [Algebra.algebraMap_eq_smul_one] at h
  refine h.symm.trans ?_
  rw [← Real.exp_eq_exp_ℝ]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, l08:ex:scalarperiodic): the spectrum of a `1 × 1` matrix `[c]` is
`{c}`. -/
theorem spectrum_toℂ_fin_one (c : ℝ) : spectrum ℂ (toℂ !![c]) = {(c : ℂ)} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique, toℂ, sub_eq_zero]

/-- Helper (no book label, l08:ex:scalarperiodic): `Φ(t, τ) = [exp(a(t - τ) + b(sin t - sin τ))]`
for `A(t) = [a + b cos t]`. -/
theorem stm_scalar (a b t τ : ℝ) :
    stm (fun s => !![a + b * Real.cos s]) t τ =
      !![Real.exp (a * (t - τ) + b * (Real.sin t - Real.sin τ))] := by
  have eA : (fun s => !![a + b * Real.cos s]) =
      fun s => (a + b * Real.cos s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext s; ext i j; fin_cases i; fin_cases j; simp
  have hf : IsPiecewiseContinuousOn Set.univ (fun s => a + b * Real.cos s) :=
    isPiecewiseContinuousOn_of_continuousOn (by fun_prop)
  rw [eA, (stm_eq_exp_of_smul Set.univ Set.ordConnected_univ τ (Set.mem_univ _)).1 _ 1 hf t
    (Set.mem_univ _), exp_smul_one_fin_one]
  congr 3
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((Real.continuous_cos.const_mul b).intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_cos, smul_eq_mul]
  ring_nf

/-- Helper (no book label, l08:ex:average): for a scalar coefficient `f` piecewise continuous
on `I`, `Φ(t, τ) = [exp ∫_τ^t f]`. -/
theorem stm_fin_one (I : Set ℝ) (hI : I.OrdConnected) {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn I f) {t τ : ℝ} (ht : t ∈ I) (hτ : τ ∈ I) :
    stm (fun s => !![f s]) t τ = !![Real.exp (∫ s in τ..t, f s)] := by
  have eA : (fun s => !![f s]) = fun s => f s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    funext s; ext i j; fin_cases i; fin_cases j; simp
  rw [eA, (stm_eq_exp_of_smul I hI τ hτ).1 _ 1 hf t ht, exp_smul_one_fin_one]

/-- Helper (no book label, l08:ex:average): `exp(-∫_τ^t ds/(1+s)) = (1+τ)/(1+t)` for `τ, t ≥ 0`. -/
theorem exp_neg_integral_one_div_one_add {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    Real.exp (-(∫ s in τ..t, 1 / (1 + s))) = (1 + τ) / (1 + t) := by
  have h := intervalIntegral.integral_comp_add_left (fun s : ℝ => 1 / s) (a := τ) (b := t) 1
  rw [h, integral_one_div_of_pos (by linarith) (by linarith), Real.exp_neg,
    Real.exp_log (by positivity), inv_div]

/-- Helper (no book label, l08:ex:jordanvarying): `exp(a I) = eᵃ I`. -/
theorem exp_smul_one_matrix {n : ℕ} (a : ℝ) :
    NormedSpace.exp (a • (1 : Matrix (Fin n) (Fin n) ℝ)) = Real.exp a • 1 := by
  have hf : Continuous (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)) := by
    rw [Algebra.algebraMap_eq_smul_one']; fun_prop
  have h := NormedSpace.map_exp (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ)) hf a
  simp only [Algebra.algebraMap_eq_smul_one] at h
  refine h.symm.trans ?_
  rw [← Real.exp_eq_exp_ℝ]

/-- Helper (no book label, l08:ex:jordanvarying): `exp(bN) = I + bN` when `N² = 0`. -/
theorem exp_smul_of_mul_self_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N * N = 0)
    (b : ℝ) : NormedSpace.exp (b • N) = 1 + b • N := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro l hl
    simp only [Finset.mem_range, not_lt] at hl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [smul_pow, pow_add N, sq N, hN, zero_mul, smul_zero, smul_zero]

/-- Helper (no book label, l08:ex:expfails): `exp [0 a; 0 b] = [1 a(eᵇ - 1)/b; 0 eᵇ]` for
`b ≠ 0` (diagonalize by `P = [1 a; 0 b]`). -/
theorem exp_upper_two (a b : ℝ) (hb : b ≠ 0) :
    NormedSpace.exp (!![0, a; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1, a * (Real.exp b - 1) / b; 0, Real.exp b] := by
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; 0, b] with hPdef
  have hPd : IsUnit P.det := by simp [P, Matrix.det_fin_two_of, hb]
  have hP : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hPd
  have hD : NormedSpace.exp (Matrix.diagonal ![0, b]) = !![1, 0; 0, Real.exp b] := by
    rw [Matrix.exp_diagonal, Pi.exp_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hconj : (!![0, a; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) =
      P * Matrix.diagonal ![0, b] * P⁻¹ := by
    have h : (!![0, a; 0, b] : Matrix (Fin 2) (Fin 2) ℝ) * P = P * Matrix.diagonal ![0, b] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← h, Matrix.mul_nonsing_inv_cancel_right (A := P) _ hPd]
  have hX : (!![1, a * (Real.exp b - 1) / b; 0, Real.exp b] : Matrix (Fin 2) (Fin 2) ℝ) * P =
      P * !![1, 0; 0, Real.exp b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp; ring
    · ring
  rw [hconj, Matrix.exp_conj _ _ hP, hD, ← hX, Matrix.mul_nonsing_inv_cancel_right (A := P) _ hPd]

end ExampleHelpers

end LinearSystems

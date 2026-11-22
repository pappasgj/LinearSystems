/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Integrals

/-!
# Induced operator norms

Induced matrix norms, including the maximum-row-sum norm.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 2 statements (`LinearSystemsBook/Ch02.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix ENNReal

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `isNorm` (book l01:def:norm): the axioms (N1)–(N4) for a function
`N : X → ℝ`.
The match with Mathlib (a `Seminorm ℝ X` that vanishes only at `0`) is
`Ch01.isNorm_iff_seminorm`. It lives in the library because library results of Ch. 12
quantify over norms. -/
def IsNorm {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) : Prop :=
  (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧ (∀ (a : ℝ) x, N (a • x) = |a| * N x) ∧
  ∀ x y, N (x + y) ≤ N x + N y

/-- Dictionary entry `inducedOpNorm` (book l02:def:opnorm): the operator norm of
`f : X → Y` induced by norms `NX` on `X` and `NY` on `Y` (functions, as in `IsNorm`),
`sup_{x ≠ 0} NY (f x) / NX x`, valued in `[0, ∞]`.
DECISION: valued in `ℝ≥0∞`, so an unbounded map has norm `⊤` (no junk real supremum) and the
supremum over the empty set (`X = {0}`) is `0`. "Bounded" is `IsBounded` below. -/
noncomputable def inducedOpNorm {X Y : Type*} [Zero X] (NX : X → ℝ) (NY : Y → ℝ) (f : X → Y) :
    ℝ≥0∞ :=
  ⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (NY (f x) / NX x)

/-- Dictionary entry `IsBounded` (book l02:def:opnorm): `f` is bounded (for the norms `NX`,
`NY`) if its induced operator norm is finite. -/
def IsBounded {X Y : Type*} [Zero X] (NX : X → ℝ) (NY : Y → ℝ) (f : X → Y) : Prop :=
  inducedOpNorm NX NY f < ⊤

/-- `l02:pro:infnorm` With the `∞`-norm on `ℝⁿ` and `ℝᵐ`, the induced norm of `A ∈ ℝ^{m×n}` is the
maximum absolute row sum `max_i ∑_j |a_ij|`.
DECISION: the `∞`-norm is written out (`⨆ i, |x i|`, approved Ch. 1 convention), the maximum over
rows as `⨆ i` (`0` when `m = 0`). -/
theorem inducedOpNorm_infty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    inducedOpNorm (fun x : Fin n → ℝ => ⨆ j, |x j|) (fun y : Fin m → ℝ => ⨆ i, |y i|)
        (fun x => A *ᵥ x) =
      ENNReal.ofReal (⨆ i, ∑ j, |A i j|) := by
  set R := ⨆ i, ∑ j, |A i j|
  have hR0 : 0 ≤ R := Real.iSup_nonneg fun i => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hrow : ∀ i, ∑ j, |A i j| ≤ R := fun i =>
    le_ciSup (f := fun i => ∑ j, |A i j|) (Set.finite_range _).bddAbove i
  apply le_antisymm
  · refine iSup₂_le fun x _ => ENNReal.ofReal_le_ofReal ?_
    have hNX : 0 ≤ ⨆ j, |x j| := Real.iSup_nonneg fun j => abs_nonneg _
    have hxj : ∀ j, |x j| ≤ ⨆ j, |x j| := fun j =>
      le_ciSup (f := fun j => |x j|) (Set.finite_range _).bddAbove j
    refine div_le_of_le_mul₀ hNX hR0 (Real.iSup_le (fun i => ?_) (mul_nonneg hR0 hNX))
    calc |(A *ᵥ x) i| = |∑ j, A i j * x j| := rfl
      _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A i j| * ⨆ j, |x j| := by
        gcongr with j
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hxj j) (abs_nonneg _)
      _ = (∑ j, |A i j|) * ⨆ j, |x j| := (Finset.sum_mul _ _ _).symm
      _ ≤ R * ⨆ j, |x j| := mul_le_mul_of_nonneg_right (hrow i) hNX
  · rcases le_or_gt R 0 with hR | hR
    · simp [ENNReal.ofReal_of_nonpos hR]
    have hm : Nonempty (Fin m) := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [R] at hR
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := fun i => ∑ j, |A i j|)
    have hn : Nonempty (Fin n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [R, ← hi₀] at hR
    set x : Fin n → ℝ := fun j => if 0 ≤ A i₀ j then 1 else -1
    have hxabs : ∀ j, |x j| = 1 := fun j => by by_cases h : 0 ≤ A i₀ j <;> simp [x, h]
    have hNX : (⨆ j, |x j|) = 1 := by simp [hxabs]
    have hx0 : x ≠ 0 := by
      intro h
      have := hxabs (Classical.arbitrary _)
      simp [h] at this
    have hi₀' : ∑ j, |A i₀ j| = R := hi₀
    have hAx : (A *ᵥ x) i₀ = R := by
      rw [← hi₀']
      change ∑ j, A i₀ j * x j = ∑ j, |A i₀ j|
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ A i₀ j
      · simp [x, h, abs_of_nonneg h]
      · simp [x, h, abs_of_neg (not_le.mp h)]
    refine le_iSup₂_of_le (f := fun x _ => ENNReal.ofReal _) x hx0 (ENNReal.ofReal_le_ofReal ?_)
    change R ≤ (⨆ i, |(A *ᵥ x) i|) / ⨆ j, |x j|
    rw [hNX, div_one, ← hAx]
    exact (le_abs_self _).trans
      (le_ciSup (f := fun i => |(A *ᵥ x) i|) (Set.finite_range _).bddAbove i₀)

/-- Dictionary entry `matNormInf` (book l12 `‖H(t, τ)‖_∞`, `‖D(t)‖_∞` (l02:pro:infnorm: the
induced `∞`-norm is the largest absolute row sum); module `Foundations/OperatorNorm`): the matrix
`∞`-norm `max_i ∑_j |m_ij|`, written out (as the approved `conv-norms-Rn` writes vector norms), so
that no matrix-norm instance is needed for rectangular matrices. `0` for a matrix with no rows. -/
noncomputable def matNormInf (M : Matrix κ ι ℝ) : ℝ :=
  ⨆ i, ∑ j, |M i j|

/-- `l12:def:supnorm` A signal `u` on `[t₀, ∞)` is bounded if some `c` has `‖u(t)‖ ≤ c` for all
`t ≥ t₀`; the smallest such `c` is the supremum norm `‖u‖_∞ = sup_{t ≥ t₀} ‖u(t)‖`.
DECISION: `‖·‖` is any norm on a finite-dimensional real space `E` (the book: "any fixed norm on
`ℝ^m`"); "bounded" is the hypothesis `∃ c`, and the claim is that the supremum is the least
bound. -/
theorem matNormInf_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (t₀ : ℝ) (u : ℝ → E) (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u)
    (hb : ∃ c : ℝ, ∀ t, t₀ ≤ t → ‖u t‖ ≤ c) :
    IsLeast {c : ℝ | ∀ t, t₀ ≤ t → ‖u t‖ ≤ c} (⨆ t : Set.Ici t₀, ‖u t‖) := by
  have _ := hu
  obtain ⟨c, hc⟩ := hb
  have hbdd : BddAbove (Set.range fun t : Set.Ici t₀ => ‖u t‖) :=
    ⟨c, Set.forall_mem_range.2 fun t => hc t t.2⟩
  have : Nonempty (Set.Ici t₀) := ⟨⟨t₀, Set.self_mem_Ici⟩⟩
  exact ⟨fun t ht => le_ciSup (f := fun t : Set.Ici t₀ => ‖u t‖) hbdd ⟨t, ht⟩,
    fun d hd => ciSup_le fun t => hd t t.2⟩

end LinearSystems

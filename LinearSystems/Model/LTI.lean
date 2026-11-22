/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Structure.CanonicalForms
import LinearSystems.Foundations.LinearODE

/-!
# LTI

Solutions of time-invariant state equations ẋ = Ax + Bu, y = Cx + Du, and the variation-of-constants
formula.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 05 statements (`LinearSystemsBook/Ch05.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsCTSolution` (book l05:def:ctss; module `Model/LTI`): `x` solves the
continuous-time state equation `ẋ(t) = A(t)x(t) + B(t)u(t)` at every real `t` (two-sided
derivative). An LTI model has constant matrices, `fun _ => A`; the output equation
`y(t) = C(t)x(t) + D(t)u(t)` is written out where it is used. -/
def IsCTSolution {ι : Type*} [Fintype ι] (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) ι ℝ) (u : ℝ → ι → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t

/-- Dictionary entry `IsIOSolution` (book l05:def:io; module `Model/LTI`): the scalar output `y`
and input `u` satisfy the I/O model of order `n`, `y⁽ⁿ⁾ + α_{n-1} y⁽ⁿ⁻¹⁾ + ⋯ + α₀ y = β₀ u` at every
real `t`, with `y` `n` times differentiable (each `y⁽ᵏ⁾`, `k < n`, differentiable everywhere), so no
`iteratedDeriv` is a junk value. -/
def IsIOSolution (α : Fin n → ℝ) (β₀ : ℝ) (u y : ℝ → ℝ) : Prop :=
  (∀ k < n, Differentiable ℝ (iteratedDeriv k y)) ∧
    ∀ t, iteratedDeriv n y t + ∑ i : Fin n, α i * iteratedDeriv i y t = β₀ * u t

/-- `l05:def:ctss` A continuous-time linear state-space model: `x` solves
`ẋ(t) = A(t)x(t) + B(t)u(t)` and the output is `y(t) = C(t)x(t) + D(t)u(t)`; the model is LTI
when the four matrices do not depend on `t`, i.e. they are constant functions.
DECISION: signals are functions on all of `ℝ`; the state equation holds at every real `t` with a
two-sided derivative (`IsCTSolution`). DECISION: the order `n` and the dimensions `m`,
`p` are the index types `Fin n`, `Fin m`, `Fin p` (SISO is `m = p = 1`). -/
theorem ctss_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ) :
    ((IsCTSolution A B u x ∧ ∀ t, y t = C t *ᵥ x t + D t *ᵥ u t) ↔
      (∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t) ∧
        ∀ t, y t = C t *ᵥ x t + D t *ᵥ u t) ∧
    ((∀ s t, A s = A t ∧ B s = B t ∧ C s = C t ∧ D s = D t) ↔
      ∃ A₀ B₀ C₀ D₀, A = (fun _ => A₀) ∧ B = (fun _ => B₀) ∧ C = (fun _ => C₀) ∧
        D = (fun _ => D₀)) := by
  refine ⟨Iff.rfl, fun h => ⟨A 0, B 0, C 0, D 0, funext fun t => (h t 0).1,
    funext fun t => (h t 0).2.1, funext fun t => (h t 0).2.2.1, funext fun t => (h t 0).2.2.2⟩,
    ?_⟩
  rintro ⟨A₀, B₀, C₀, D₀, rfl, rfl, rfl, rfl⟩ s t
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `l05:def:io` An I/O model of order `n`:
`y⁽ⁿ⁾ + α_{n-1}y⁽ⁿ⁻¹⁾ + ⋯ + α₁ẏ + α₀y = β₀u` with constant real coefficients.
DECISION: `y` is `n` times differentiable on `ℝ` and the equation holds at every real `t`
(`IsIOSolution`); `α = (α₀, …, α_{n-1})` is `Fin n → ℝ`. -/
theorem io_spec (α : Fin n → ℝ) (β₀ : ℝ) (u y : ℝ → ℝ) :
    IsIOSolution α β₀ u y ↔
      (∀ k < n, Differentiable ℝ (iteratedDeriv k y)) ∧
        ∀ t, iteratedDeriv n y t + ∑ i : Fin n, α i * iteratedDeriv i y t = β₀ * u t :=
  Iff.rfl

/-- Helper (no book label, l05:thm:companion): the last row of the companion matrix. -/
theorem ccfA_mulVec_apply_last (α : Fin n → ℝ) (v : Fin n → ℝ) (k : Fin n)
    (hk : (k : ℕ) + 1 = n) : (ccfA α *ᵥ v) k = -∑ j, α j * v j := by
  simp [ccfA, mulVec, dotProduct, hk]

/-- Helper (no book label, l05:thm:companion): a non-last row of the companion matrix shifts. -/
theorem ccfA_mulVec_apply_of_succ_lt (α : Fin n → ℝ) (v : Fin n → ℝ) (k : Fin n)
    (hk : (k : ℕ) + 1 < n) : (ccfA α *ᵥ v) k = v ⟨k + 1, hk⟩ := by
  simp only [ccfA, mulVec, dotProduct, of_apply, ite_eq_right hk.ne]
  rw [Finset.sum_eq_single ⟨k + 1, hk⟩]
  · simp
  · intro b _ hb
    rw [ite_eq_right, zero_mul]
    intro h
    exact hb (Fin.ext h)
  · simp

/-- Helper (no book label, l05:thm:companion): the input column `B_c = (0, …, 0, β₀)ᵀ`. -/
theorem ccfB_mulVec_apply (β₀ c : ℝ) (k : Fin n) :
    (ccfB β₀ *ᵥ fun _ : Fin 1 => c) k = if (k : ℕ) + 1 = n then β₀ * c else 0 := by
  by_cases hk : (k : ℕ) + 1 = n <;> simp [ccfB, mulVec, dotProduct, hk]

/-- `l05:thm:companion` If `y` satisfies the I/O model, then `xₖ = y⁽ᵏ⁻¹⁾` (`k = 1, …, n`)
satisfies `ẋ = A_c x + B_c u`, `y = C_c x` (`D_c = 0`) with the companion matrix `A_c`,
`B_c = (0, …, 0, β₀)ᵀ`, `C_c = (1, 0, …, 0)`. Conversely, if `x` satisfies this state-space model
then `y = x₁` satisfies the I/O model.
DECISION: `n ≥ 1` (so that `x₁` exists; implicit in `x₁ = y, …, xₙ = y⁽ⁿ⁻¹⁾`). DECISION: `A_c`,
`B_c` are the approved `ccfA α`,
`ccfB β₀`; `C_c = (1, 0, …, 0)` is the approved `ocfC` (same matrix). Indices are 0-based:
`x k = y⁽ᵏ⁾` for `k : Fin n`. -/
theorem companion (hn : 0 < n) (α : Fin n → ℝ) (β₀ : ℝ) (u : ℝ → ℝ) :
    (∀ y : ℝ → ℝ, IsIOSolution α β₀ u y →
      IsCTSolution (fun _ => ccfA α) (fun _ => ccfB β₀) (fun t _ => u t)
        (fun t (k : Fin n) => iteratedDeriv k y t) ∧
      ∀ t, (fun _ : Fin 1 => y t) =
        ocfC *ᵥ (fun k : Fin n => iteratedDeriv k y t) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ => u t)) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolution (fun _ => ccfA α) (fun _ => ccfB β₀) (fun t _ => u t) x →
      IsIOSolution α β₀ u (fun t => x t ⟨0, hn⟩) := by
  refine ⟨fun y hy => ⟨fun t => ?_, fun t => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨hd, he⟩ := hy
    rw [hasDerivAt_pi]
    intro k
    have hk : HasDerivAt (iteratedDeriv k y) (iteratedDeriv (k + 1) y t) t := by
      rw [iteratedDeriv_succ]
      exact (hd k k.isLt t).hasDerivAt
    refine hk.congr_deriv ?_
    simp only [Pi.add_apply, ccfB_mulVec_apply]
    by_cases hkn : (k : ℕ) + 1 = n
    · rw [ccfA_mulVec_apply_last _ _ _ hkn, ite_eq_left hkn, hkn]
      have := he t
      linarith
    · rw [ccfA_mulVec_apply_of_succ_lt _ _ _ (by omega), ite_eq_right hkn, add_zero]
  · ext i
    simp only [Pi.add_apply, zero_mulVec, ocfC, mulVec, dotProduct, of_apply,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro h
      exact hb (Fin.ext h)
    · simp
  · have hc : ∀ (k : Fin n) t, HasDerivAt (fun s => x s k)
        ((ccfA α *ᵥ x t + ccfB β₀ *ᵥ fun _ : Fin 1 => u t : Fin n → ℝ) k) t :=
      fun k t => hasDerivAt_pi.1 (hx t) k
    have key : ∀ k (hk : k < n),
        iteratedDeriv k (fun t => x t ⟨0, hn⟩) = fun t => x t ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [iteratedDeriv_succ, ih (by omega)]
        funext t
        rw [(hc ⟨k, by omega⟩ t).deriv, Pi.add_apply, ccfA_mulVec_apply_of_succ_lt _ _ _ hk,
          ccfB_mulVec_apply, ite_eq_right (by simp; omega), add_zero]
    refine ⟨fun k hk => ?_, fun t => ?_⟩
    · rw [key k hk]
      exact fun t => (hc _ t).differentiableAt
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [iteratedDeriv_succ, key n' (by omega), (hc ⟨n', by omega⟩ t).deriv, Pi.add_apply,
        ccfA_mulVec_apply_last _ _ _ rfl, ccfB_mulVec_apply, ite_eq_left rfl]
      have hs : ∑ i : Fin (n' + 1), α i * iteratedDeriv i (fun t => x t ⟨0, hn⟩) t =
          ∑ j, α j * x t j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [key i i.isLt]
      rw [hs]
      ring

/-- Helper (no book label, l05:thm:thermalio): a constant matrix passes through a derivative. -/
theorem hasDerivAt_const_mulVec {κ ι : Type*} [Finite κ] [Fintype ι] (M : Matrix κ ι ℝ)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ} (h : HasDerivAt x x' t) :
    HasDerivAt (fun s => M *ᵥ x s) (M *ᵥ x') t := by
  cases nonempty_fintype κ
  rw [hasDerivAt_pi]
  intro i
  simp only [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pi.1 h j).const_mul _

/-- `l05:ex:thermalio` (part: change of state) Any invertible change of variables `x ↦ Sx`
gives another state of the same LTI model, with matrices `(SAS⁻¹, SB, CS⁻¹, D)`: `Sx` solves
`ż = SAS⁻¹z + SBu` and the output is `y = CS⁻¹(Sx) + Du`.
DECISION: stated for the LTI model `(A, B, C, D)` of `l05:def:ctss`, `S` with `det S ≠ 0`. -/
theorem change_of_state (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S.det) (u : ℝ → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsCTSolution (fun _ => A) (fun _ => B) u x) :
    IsCTSolution (fun _ => S * A * S⁻¹) (fun _ => S * B) u (fun t => S *ᵥ x t) ∧
    ∀ t, C *ᵥ x t + D *ᵥ u t = (C * S⁻¹) *ᵥ (S *ᵥ x t) + D *ᵥ u t := by
  have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  refine ⟨fun t => ?_, fun t => ?_⟩
  · convert hasDerivAt_const_mulVec S (hx t) using 1
    rw [mulVec_mulVec, Matrix.mul_assoc (S * A), hSinv, Matrix.mul_one, mulVec_add,
      mulVec_mulVec, mulVec_mulVec]
  · rw [mulVec_mulVec, Matrix.mul_assoc, hSinv, Matrix.mul_one]

/-- Dictionary entry `IsCTSolutionOn` (book l07:thm:forced and §7.1; module `Model/LTI`): `x`
solves `ẋ = Ax + Bu` on `[t₀, ∞)` for a piecewise-continuous input: `x` is continuous on `[t₀, ∞)`,
and at every `t ≥ t₀` at which `u` is continuous (within `[t₀, ∞)`) it has derivative
`Ax(t) + Bu(t)` (one-sided at `t₀`, two-sided for `t > t₀`). At a jump of `u` only continuity of
`x` is required (the book's one-sided derivatives there follow). Values of `x` before `t₀` play no
role. -/
def IsCTSolutionOn {ι : Type*} [Fintype ι] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) ι ℝ) (t₀ : ℝ) (u : ℝ → ι → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici t₀) ∧
    ∀ t, t₀ ≤ t → ContinuousWithinAt u (Set.Ici t₀) t →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici t₀) t

/-- Helper (no book label, l07:thm:forced): a piecewise-continuous input is bounded on every
`[t₀, T]`. -/
theorem exists_norm_le_Icc_of_isPiecewiseContinuous {ι : Type*} [Fintype ι] {t₀ : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) (T : ℝ) : ∃ K, ∀ t ∈ Set.Icc t₀ T, ‖u t‖ ≤ K := by
  obtain ⟨S, hc, hj⟩ := hu T
  refine isCompact_Icc.induction_on (p := fun s => ∃ K, ∀ t ∈ s, ‖u t‖ ≤ K)
    ⟨0, by simp⟩ (fun s s' hss ⟨K, hK⟩ => ⟨K, fun t ht => hK t (hss ht)⟩)
    (fun s s' ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ => ⟨max K₁ K₂, fun t ht => ht.elim
      (fun h => (h₁ t h).trans (le_max_left _ _)) (fun h => (h₂ t h).trans (le_max_right _ _))⟩)
    ?_
  intro x hx
  suffices h : ∃ K, ∀ᶠ y in 𝓝[Set.Icc t₀ T] x, ‖u y‖ ≤ K by
    obtain ⟨K, hK⟩ := h
    exact ⟨{y | ‖u y‖ ≤ K}, hK, K, fun y hy => hy⟩
  by_cases hxS : x ∈ S
  · obtain ⟨hl, r, hr⟩ := hj x hxS hx
    have hR : ∀ᶠ y in 𝓝 x, x < y → ‖u y‖ ≤ ‖r‖ + 1 := by
      have := hr.norm.eventually (eventually_le_nhds (lt_add_one ‖r‖))
      exact eventually_nhdsWithin_iff.1 this
    have hL : ∃ L, ∀ᶠ y in 𝓝 x, y ∈ Set.Icc t₀ T → y < x → ‖u y‖ ≤ L := by
      by_cases hx0 : t₀ < x
      · obtain ⟨l, hl⟩ := hl hx0
        have := eventually_nhdsWithin_iff.1 (hl.norm.eventually (eventually_le_nhds
          (lt_add_one ‖l‖)))
        exact ⟨‖l‖ + 1, this.mono fun y hy _ hyx => hy hyx⟩
      · refine ⟨0, Eventually.of_forall fun y hy hyx => ?_⟩
        exact absurd (lt_of_le_of_lt hy.1 hyx) hx0
    obtain ⟨L, hL⟩ := hL
    refine ⟨max L (max (‖r‖ + 1) ‖u x‖), eventually_nhdsWithin_iff.2 ?_⟩
    filter_upwards [hL, hR] with y hy1 hy2 hy
    rcases lt_trichotomy y x with h | h | h
    · exact (hy1 hy h).trans (le_max_left _ _)
    · subst h; exact (le_max_right _ _).trans' (le_max_right _ _)
    · exact (hy2 h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have h := (hc x hx hxS).norm.eventually (eventually_le_nhds (lt_add_one ‖u x‖))
    exact ⟨‖u x‖ + 1, nhdsWithin_mono _ Set.Icc_subset_Ici_self h⟩

/-- Helper (no book label, l07:thm:forced): a piecewise-continuous input is a.e. strongly
measurable on every `(t₀, T]`. -/
theorem aestronglyMeasurable_Ioc_of_isPiecewiseContinuous {t₀ : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) (T : ℝ) :
    AEStronglyMeasurable u (volume.restrict (Set.Ioc t₀ T)) := by
  obtain ⟨S, hc, -⟩ := hu T
  have hF : ((↑S : Set ℝ) ∪ {T}).Finite := S.finite_toSet.union (Set.finite_singleton T)
  refine AEStronglyMeasurable.mono_set (t := (Set.Ioo t₀ T \ ↑S) ∪ ((↑S : Set ℝ) ∪ {T}))
    ?_ (aestronglyMeasurable_union_iff.2 ⟨?_, ?_⟩)
  · intro t ht
    by_cases htS : t ∈ (↑S : Set ℝ)
    · exact Or.inr (Or.inl htS)
    · rcases ht.2.lt_or_eq with h | h
      · exact Or.inl ⟨⟨ht.1, h⟩, htS⟩
      · exact Or.inr (Or.inr h)
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_)
      (measurableSet_Ioo.diff S.finite_toSet.measurableSet)
    exact (hc t (Set.Ioo_subset_Icc_self ht.1) ht.2).mono
      (fun s hs => (hs.1.1.le : t₀ ≤ s))
  · rw [Measure.restrict_eq_zero.2 (hF.measure_zero volume)]
    exact aestronglyMeasurable_zero_measure _

/-- Helper (no book label, l07:thm:forced): `‖Mv‖ ≤ (∑ᵢⱼ |Mᵢⱼ|) ‖v‖` (sup norms). -/
theorem norm_mulVec_le_sum_abs_mul {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := by
  have hS : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hS (norm_nonneg v))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  calc |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, ← Real.norm_eq_abs (v j)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖v‖ := Finset.sum_mul _ _ _ |>.symm
    _ ≤ (∑ i, ∑ j, |M i j|) * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg v)

/-- Helper (no book label, l07:thm:forced): `τ ↦ M(τ)u(τ)`, `M` continuous and `u` piecewise
continuous, is a.e. strongly measurable on every `(t₀, T]`. -/
theorem aestronglyMeasurable_mulVec_Ioc_of_isPiecewiseContinuous {k : ℕ} {t₀ : ℝ} {u : ℝ → Fin m →
    ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {M : ℝ → Matrix (Fin k) (Fin m) ℝ} (hM : Continuous M)
    (T : ℝ) : AEStronglyMeasurable (fun τ => M τ *ᵥ u τ) (volume.restrict (Set.Ioc t₀ T)) :=
  Continuous.comp_aestronglyMeasurable₂ (g := fun τ v => M τ *ᵥ v)
    (continuous_mulVec_fst_snd.comp ((hM.comp continuous_fst).prodMk continuous_snd))
    aestronglyMeasurable_id
    (aestronglyMeasurable_Ioc_of_isPiecewiseContinuous hu T)

/-- Helper (no book label, l07:thm:forced): `τ ↦ M(τ)u(τ)`, `M` continuous and `u` piecewise
continuous, is interval integrable on every interval in `[t₀, ∞)`. -/
theorem intervalIntegrable_mulVec_of_isPiecewiseContinuous {k : ℕ} {t₀ : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {M : ℝ → Matrix (Fin k) (Fin m) ℝ} (hM : Continuous M)
    {a b : ℝ} (ha : t₀ ≤ a) (hb : t₀ ≤ b) :
    IntervalIntegrable (fun τ => M τ *ᵥ u τ) volume a b := by
  set T := max a b
  obtain ⟨Ku, hKu⟩ := exists_norm_le_Icc_of_isPiecewiseContinuous hu T
  have hf : Continuous fun τ => ∑ i, ∑ j, |M τ i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (hM.matrix_elem i j).abs
  obtain ⟨KM, hKM⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  have hI : IntegrableOn (fun τ => M τ *ᵥ u τ) (Set.Ioc t₀ T) volume := by
    refine Integrable.of_bound (aestronglyMeasurable_mulVec_Ioc_of_isPiecewiseContinuous hu hM T)
        (KM * Ku) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => ?_
    have hτ' : τ ∈ Set.Icc t₀ T := Set.Ioc_subset_Icc_self hτ
    have h1 := hKM τ hτ'
    rw [Real.norm_eq_abs] at h1
    calc ‖M τ *ᵥ u τ‖ ≤ (∑ i, ∑ j, |M τ i j|) * ‖u τ‖ := norm_mulVec_le_sum_abs_mul _ _
      _ ≤ KM * Ku := mul_le_mul ((le_abs_self _).trans h1) (hKu τ hτ') (norm_nonneg _)
          ((abs_nonneg _).trans h1)
  rw [intervalIntegrable_iff]
  exact hI.mono_set (Set.Ioc_subset_Ioc (le_min ha hb) le_rfl)

/-- Helper (no book label, l07:thm:forced): fundamental theorem of calculus for
`s ↦ ∫_{t₀}^s M(τ)u(τ) dτ` at a point `t ≥ t₀` where `u` is continuous (within `[t₀, ∞)`). -/
theorem hasDerivWithinAt_integral_mulVec_of_isPiecewiseContinuous {k : ℕ} {t₀ : ℝ} {u : ℝ → Fin m →
    ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {M : ℝ → Matrix (Fin k) (Fin m) ℝ} (hM : Continuous M)
    {t : ℝ} (ht : t₀ ≤ t) (hct : ContinuousWithinAt u (Set.Ici t₀) t) :
    HasDerivWithinAt (fun s => ∫ τ in t₀..s, M τ *ᵥ u τ) (M t *ᵥ u t) (Set.Ici t₀) t := by
  have hg : ContinuousWithinAt (fun τ => M τ *ᵥ u τ) (Set.Ici t₀) t :=
    (continuous_mulVec_fst_snd.comp
      ((hM.comp continuous_fst).prodMk continuous_snd)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk hct)
  have hmeas : AEStronglyMeasurable (fun τ => M τ *ᵥ u τ)
      (volume.restrict (Set.Ioo t₀ (t + 1))) :=
    (aestronglyMeasurable_mulVec_Ioc_of_isPiecewiseContinuous hu hM (t + 1)).mono_set
        Set.Ioo_subset_Ioc_self
  rcases ht.eq_or_lt with rfl | hlt
  · exact integral_hasDerivWithinAt_right (s := Set.Ici t₀) (t := Set.Ioi t₀)
      IntervalIntegrable.refl ⟨_, Ioo_mem_nhdsGT (lt_add_one t₀), hmeas⟩
      (hg.mono Set.Ioi_subset_Ici_self)
  · exact (integral_hasDerivAt_right (intervalIntegrable_mulVec_of_isPiecewiseContinuous hu hM
      le_rfl ht)
      ⟨_, Ioo_mem_nhds hlt (lt_add_one t), hmeas⟩
      (hg.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

/-- Helper (no book label, l07:thm:forced): the product rule for `t ↦ M(t)v(t)`. -/
theorem hasDerivWithinAt_matrix_mulVec {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' s t) (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r => M r *ᵥ v r) (M' *ᵥ v t + M t *ᵥ v') s t := by
  rw [hasDerivWithinAt_pi]
  intro i
  simp only [mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivWithinAt.fun_sum fun j _ => ?_
  have h1 : HasDerivWithinAt (fun r => M r i j) (M' i j) s t :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivWithinAt t hM
  exact h1.mul (hasDerivWithinAt_pi.1 hv j)

/-- Helper (no book label, l07:thm:forced): `det e^{As} ≠ 0`. -/
theorem isUnit_det_expm (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    IsUnit (expm A s).det :=
  Matrix.isUnit_det_of_right_inverse (expm_mul_expm_neg A s)

/-- Helper (no book label, l07:thm:forced): the variation-of-constants formula from `t₀` solves
`ẋ = Ax + Bu` on `[t₀, ∞)`. -/
theorem isCTSolutionOn_expm_add_integral (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    IsCTSolutionOn A B t₀ u
      (fun t => expm A (t - t₀) *ᵥ x₀ + ∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) := by
  set M : ℝ → Matrix (Fin n) (Fin m) ℝ := fun τ => expm A (t₀ - τ) * B
  have hM : Continuous M := continuous_expm_shift_mul A B t₀
  set G : ℝ → Fin n → ℝ := fun s => ∫ τ in t₀..s, M τ *ᵥ u τ
  have hx : (fun t => expm A (t - t₀) *ᵥ x₀ + ∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) =
      fun t => expm A (t - t₀) *ᵥ (x₀ + G t) := by
    funext t
    rw [mulVec_add, mulVec_intervalIntegral _ (isUnit_det_expm A _)]
    congr 2
    funext τ
    simp only [M, mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add]
    ring_nf
  have hG : ContinuousOn G (Set.Ici t₀) := by
    intro t ht
    have h1 := continuousOn_primitive_interval'
      (intervalIntegrable_mulVec_of_isPiecewiseContinuous hu hM le_rfl (le_trans ht
          (le_add_of_nonneg_right zero_le_one)))
      Set.left_mem_uIcc
    rw [Set.uIcc_of_le (le_trans ht (le_add_of_nonneg_right zero_le_one))] at h1
    refine (h1 t ⟨ht, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin ?_
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one t))
  rw [hx]
  have hmv : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1 *ᵥ q.2 :=
    continuous_mulVec_fst_snd
  have hEc : Continuous fun s => expm A (s - t₀) :=
    (continuous_expm A).comp (continuous_id.sub continuous_const)
  have hcont : ContinuousOn (fun t => expm A (t - t₀) *ᵥ (x₀ + G t)) (Set.Ici t₀) :=
    hmv.comp_continuousOn (f := fun t => (expm A (t - t₀), x₀ + G t))
      (hEc.continuousOn.prodMk (continuousOn_const.add hG))
  refine ⟨hcont, fun t ht hct => ?_⟩
  have hE : HasDerivWithinAt (fun s => expm A (s - t₀)) (expm A (t - t₀) * A) (Set.Ici t₀) t :=
    ((hasDerivAt_expm A (t - t₀)).comp_sub_const t t₀).hasDerivWithinAt
  have hV : HasDerivWithinAt (fun s => x₀ + G s) (M t *ᵥ u t) (Set.Ici t₀) t :=
    (hasDerivWithinAt_integral_mulVec_of_isPiecewiseContinuous hu hM ht hct).const_add x₀
  convert hasDerivWithinAt_matrix_mulVec hE hV using 1
  simp only [M]
  rw [← expm_commute, ← mulVec_mulVec]
  congr 1
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, show t - t₀ + (t₀ - t) = 0 by ring,
    expm_zero, Matrix.one_mul]

/-- Helper (no book label, l07:thm:forced): two solutions of `ẋ = Ax + Bu` on `[t₀, ∞)` with
the same value at `t₀` agree on `[t₀, ∞)`. -/
theorem eq_of_isCTSolutionOn_of_eq_at {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {t₀ : ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) {x y : ℝ → Fin n → ℝ} (hx : IsCTSolutionOn A B t₀ u x)
    (hy : IsCTSolutionOn A B t₀ u y) (h0 : x t₀ = y t₀) : ∀ t, t₀ ≤ t → x t = y t := by
  intro T hT
  obtain ⟨S, hc, -⟩ := hu T
  set φ : ℝ → Fin n → ℝ := fun s => expm A (t₀ - s) *ᵥ (x s - y s)
  have hmv : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) => q.1 *ᵥ q.2 :=
    continuous_mulVec_fst_snd
  have hEc : Continuous fun s => expm A (t₀ - s) :=
    (continuous_expm A).comp (continuous_const.sub continuous_id)
  have hφc : ContinuousOn φ (Set.Icc t₀ T) :=
    hmv.comp_continuousOn (f := fun s => (expm A (t₀ - s), x s - y s)) (hEc.continuousOn.prodMk
      ((hx.1.sub hy.1).mono Set.Icc_subset_Ici_self))
  have hd : ∀ s ∈ Set.Ioo t₀ T \ ↑S, HasDerivAt φ 0 s := by
    intro s hs
    have hsI : t₀ < s := hs.1.1
    have hcs := hc s (Set.Ioo_subset_Icc_self hs.1) hs.2
    have hxd := (hx.2 s hsI.le hcs).hasDerivAt (Ici_mem_nhds hsI)
    have hyd := (hy.2 s hsI.le hcs).hasDerivAt (Ici_mem_nhds hsI)
    have hE : HasDerivAt (fun r => expm A (t₀ - r)) (-(expm A (t₀ - s) * A)) s :=
      (hasDerivAt_expm A (t₀ - s)).comp_const_sub t₀ s
    have h := hasDerivWithinAt_matrix_mulVec (s := Set.univ) hE.hasDerivWithinAt
      (hxd.sub hyd).hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at h
    refine (h : HasDerivAt φ _ s).congr_deriv ?_
    rw [add_sub_add_right_eq_sub, ← mulVec_sub, mulVec_mulVec, Pi.sub_apply, neg_mulVec,
      neg_add_cancel]
  have h := integral_eq_of_hasDerivAt_off_countable_of_le φ (fun _ => 0) hT S.countable_toSet
    hφc hd intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, φ, sub_self, h0, mulVec_zero, sub_zero] at h
  have h2 : expm A (t₀ - T) *ᵥ (x T - y T) = expm A (t₀ - T) *ᵥ 0 := by
    rw [mulVec_zero]; exact h.symm
  exact sub_eq_zero.1 (expm_mulVec_injective A _ h2)

/-- `l07:thm:forced` Let `u : [0, ∞) → ℝᵐ` be piecewise continuous. `ẋ = Ax + Bu`, `x(0) = x₀`
has exactly one continuous solution on `[0, ∞)`, differentiable wherever `u` is continuous,
namely `x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ`.
DECISION: solutions are `IsCTSolutionOn A B 0 u x` (continuous on `[0, ∞)`, derivative
`Ax + Bu` wherever `u` is continuous, one-sided at `0`); "exactly one" is: the formula
(`finalState A B t x₀ u`) is a solution with `x(0) = x₀`, and every solution equals it on
`[0, ∞)`. -/
theorem variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u) :
    (IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) ∧ finalState A B 0 x₀ u = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 u x → x 0 = x₀ →
      ∀ t, 0 ≤ t → x t = finalState A B t x₀ u := by
  have hf : (fun t => finalState A B t x₀ u) =
      fun t => expm A (t - 0) *ᵥ x₀ + ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ u τ) := by
    funext t
    simp only [finalState, sub_zero]
  have hsol : IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) := by
    rw [hf]
    exact isCTSolutionOn_expm_add_integral A B 0 x₀ u hu
  have h0 : finalState A B 0 x₀ u = x₀ := by
    simp [finalState, expm_zero]
  exact ⟨⟨hsol, h0⟩, fun x hx hx0 t ht =>
    eq_of_isCTSolutionOn_of_eq_at hu hx hsol (hx0.trans h0.symm) t ht⟩

/-- `l07:cor:forcedt0` For every `t₀` and `x₀`, the unique solution of `ẋ = Ax + Bu`,
`x(t₀) = x₀`, on `[t₀, ∞)` is `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ`, `t ≥ t₀`.
DECISION: `u` piecewise continuous on `[t₀, ∞)` (standing assumption); solutions and
uniqueness as in `l07:thm:forced`, on `[t₀, ∞)`. -/
theorem forced_t0 (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      expm A (t - t₀) *ᵥ x₀ + ∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)
    (IsCTSolutionOn A B t₀ u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B t₀ u x → x t₀ = x₀ →
      ∀ t, t₀ ≤ t → x t = xf t := by
  intro xf
  have hsol : IsCTSolutionOn A B t₀ u xf := isCTSolutionOn_expm_add_integral A B t₀ x₀ u hu
  have h0 : xf t₀ = x₀ := by
    simp [xf, expm_zero]
  exact ⟨⟨hsol, h0⟩, fun x hx hx0 t ht =>
    eq_of_isCTSolutionOn_of_eq_at hu hx hsol (hx0.trans h0.symm) t ht⟩

/-- Helper (no book label, l07:thm:response): a matrix passes through the integral of
`τ ↦ e^{A(t-τ)}Bu(τ)` over `[t₀, t]`. -/
theorem mulVec_intervalIntegral_expm_mulVec {k : ℕ} (C : Matrix (Fin k) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t₀ t : ℝ}
    {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuous t₀ u) (ht : t₀ ≤ t) :
    C *ᵥ (∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) =
      ∫ τ in t₀..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)) := by
  have hint : IntervalIntegrable (fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ)) volume t₀ t := by
    simpa only [mulVec_mulVec] using
      intervalIntegrable_mulVec_of_isPiecewiseContinuous hu (continuous_expm_shift_mul A B t) le_rfl
          ht
  have h := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin C)).intervalIntegral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  exact h.symm

/-- `l07:thm:response` For `ẋ = Ax + Bu`, `y = Cx + Du`, `x(t₀) = x₀`, `u` piecewise continuous
on `[t₀, ∞)`: for all `t ≥ t₀`, `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ` and
`y(t) = 𝒮(t₀, x₀, u)(t) = Ce^{A(t-t₀)}x₀ + ∫_{t₀}^t Ce^{A(t-τ)}Bu(τ) dτ + Du(t)`.
DECISION: `x` is any solution (`IsCTSolutionOn`) with `x(t₀) = x₀`, `y` any signal with
`y = Cx + Du` on `[t₀, ∞)` (existence: `forced_t0`); `𝒮` is notation for the right side. -/
theorem response (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u) (x : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hx : IsCTSolutionOn A B t₀ u x) (hx₀ : x t₀ = x₀)
    (hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    ∀ t, t₀ ≤ t →
      x t = expm A (t - t₀) *ᵥ x₀ + (∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) ∧
      y t = C *ᵥ (expm A (t - t₀) *ᵥ x₀) +
        (∫ τ in t₀..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t := by
  intro t ht
  have hx' : x t = expm A (t - t₀) *ᵥ x₀ + (∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) :=
    eq_of_isCTSolutionOn_of_eq_at hu hx (isCTSolutionOn_expm_add_integral A B t₀ x₀ u hu)
      (by simp [hx₀, expm_zero]) t ht
  refine ⟨hx', ?_⟩
  rw [hy t ht, hx', mulVec_add, mulVec_intervalIntegral_expm_mulVec C A B hu ht]

/-- `l07:ex:step` (part: general) At a constant input the state tends to the equilibrium of
`ẋ = Ax + Bū`, `-A⁻¹Bū`, provided the modes decay.
DECISION: "the modes decay" is `IsHurwitz A` (which makes `A` invertible, stated); any `x₀`. -/
theorem step_example_general (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x₀ : Fin n → ℝ) (ubar : Fin m → ℝ) :
    IsUnit A.det ∧ A *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ ubar))) + B *ᵥ ubar = 0 ∧
    Tendsto (fun t => finalState A B t x₀ (fun _ => ubar)) atTop
      (𝓝 (-(A⁻¹ *ᵥ (B *ᵥ ubar)))) := by
  have hdet : IsUnit A.det := by
    have h0 : (0 : ℂ) ∉ spectrum ℂ (toℂ A) := fun h => (lt_irrefl _) (hA 0 h)
    rw [spectrum.zero_mem_iff, not_not, Matrix.isUnit_iff_isUnit_det] at h0
    have hd : (toℂ A).det = ((A.det : ℝ) : ℂ) := by
      change (Complex.ofRealHom.mapMatrix A).det = Complex.ofRealHom A.det
      exact (RingHom.map_det _ _).symm
    rw [hd, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at h0
    exact isUnit_iff_ne_zero.2 h0
  set w := B *ᵥ ubar
  refine ⟨hdet, ?_, ?_⟩
  · rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec, neg_add_cancel]
  obtain ⟨K, β, hβ, hK⟩ := expm_decay A hA
  have hent : ∀ i j, Tendsto (fun t => expm A t i j) atTop (𝓝 0) := fun i j =>
    tendsto_zero_of_bound hβ fun t ht => hK t ht i j
  have hE : ∀ v : Fin n → ℝ, Tendsto (fun t => expm A t *ᵥ v) atTop (𝓝 0) := by
    intro v
    rw [tendsto_pi_nhds]
    intro i
    have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
      (hent i j).mul_const (v j)
    simpa [mulVec, dotProduct] using this
  have hint : ∀ t : ℝ, (∫ τ in (0)..t, expm A (t - τ) *ᵥ w) =
      A⁻¹ *ᵥ (expm A t *ᵥ w) + -(A⁻¹ *ᵥ w) := by
    intro t
    have hd : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun τ => -(A⁻¹ *ᵥ (expm A (t - τ) *ᵥ w)))
        (expm A (t - τ) *ᵥ w) τ := by
      intro τ _
      have h1 := (((expm_deriv A).2.2.2.2 w).1 (t - τ)).comp_const_sub t τ
      have h2 := (hasDerivAt_const_mulVec A⁻¹ h1).neg
      refine h2.congr_deriv ?_
      rw [mulVec_neg, neg_neg, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
    have hc : Continuous fun τ => expm A (t - τ) *ᵥ w :=
      ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
        continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 t)]
    simp only [sub_self, sub_zero, expm_zero, one_mulVec]
    abel
  have hfs : (fun t => finalState A B t x₀ (fun _ => ubar)) =
      fun t => expm A t *ᵥ x₀ + (A⁻¹ *ᵥ (expm A t *ᵥ w) + -(A⁻¹ *ᵥ w)) := by
    funext t
    simp only [finalState]
    rw [hint t]
  rw [hfs]
  have hc : Continuous fun v : Fin n → ℝ => A⁻¹ *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have := (hE x₀).add (((hc.tendsto 0).comp (hE w)).add
    (tendsto_const_nhds (x := -(A⁻¹ *ᵥ w))))
  simpa [Function.comp_def] using this

/-- Helper (no book label, l07:thm:similarity): the complexified characteristic polynomial is
invariant under real similarity. -/
theorem charpoly_toℂ_conj_eq (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    (P * A * P⁻¹).charpoly = A.charpoly ∧
      (toℂ (P * A * P⁻¹)).charpoly = (toℂ A).charpoly := by
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
  have h1 : (P * A * P⁻¹).charpoly = A.charpoly := by
    rw [← hU]
    exact Matrix.charpoly_units_conj U A
  have hm : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      (toℂ M).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := fun M =>
    Matrix.charpoly_map M (algebraMap ℝ ℂ)
  exact ⟨h1, by rw [hm, hm, h1]⟩

/-- `l07:thm:similarity` Let `Â = PAP⁻¹`, `P` invertible. Then `χ_Â(λ) = χ_A(λ)` for all `λ`;
consequently `A` and `Â` have the same eigenvalues with the same algebraic multiplicities, the
same trace and the same determinant.
DECISION: real `A`, `P`; `χ` equal as polynomials and at every complex `λ`; eigenvalues and
algebraic multiplicities over `ℂ` (`toℂ`). -/
theorem similarity_invariance (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    let Ah := P * A * P⁻¹
    Ah.charpoly = A.charpoly ∧
    (∀ lam : ℂ, (toℂ Ah).charpoly.eval lam = (toℂ A).charpoly.eval lam) ∧
    spectrum ℂ (toℂ Ah) = spectrum ℂ (toℂ A) ∧
    (∀ μ : ℂ, algMult (toℂ Ah) μ = algMult (toℂ A) μ) ∧
    Ah.trace = A.trace ∧ Ah.det = A.det := by
  intro Ah
  obtain ⟨h1, h2⟩ := charpoly_toℂ_conj_eq A P hP
  refine ⟨h1, fun lam => by rw [h2], ?_, fun μ => by simp only [algMult, Ah, h2], ?_, ?_⟩
  · ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, h2]
  · simp only [Ah]
    rw [Matrix.trace_mul_comm, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · exact Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).2 hP) A

/-- Helper (no book label, l07:pro:cob): `e^{(PAP⁻¹)t} = Pe^{At}P⁻¹`. -/
theorem expm_conj (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t : ℝ) :
    expm (P * A * P⁻¹) t = P * expm A t * P⁻¹ := by
  have hPinv : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
  have h := expm_similarity A P⁻¹ hPinv t
  rwa [Matrix.nonsing_inv_nonsing_inv P hP] at h

/-- Helper (no book label, l07:pro:invariants): similarity to a fixed `J` transfers along
`Y = QXQ⁻¹`. -/
theorem exists_conj_eq_of_conj_of_mul_eq_one {X Y J Q Qi : Matrix (Fin n) (Fin n) ℂ} (hQ : Q * Qi =
    1)
    (hY : Y = Q * X * Qi) :
    (∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ X = M * J * M⁻¹) →
      ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ Y = M * J * M⁻¹ := by
  rintro ⟨M, hM, rfl⟩
  have hQd : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
  refine ⟨Q * M, by rw [Matrix.det_mul]; exact hQd.mul hM, ?_⟩
  rw [hY, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hQ]
  simp only [Matrix.mul_assoc]

/-- Helper (no book label, l07:pro:invariants): every entry of `e^{At}` is a complex combination
of `tʲe^{μᵢt}` (from `l07:pro:modes`(iii) applied to the columns of `e^{At}`). -/
theorem ofReal_expm_apply_eq_sum_pow_mul_cexp (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (a b : Fin n) :
    ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (expm A t a b : ℂ) =
      ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) := by
  obtain ⟨c, hc⟩ := (modes_general A mu hmu
    (fun t => expm A t *ᵥ Pi.single b 1) (fun t => ((expm_deriv A).2.2.2.2 _).1 t) a).1
  refine ⟨c, fun t => ?_⟩
  rw [← hc t]
  simp [mulVec, dotProduct, Pi.single_apply]

/-- `l07:pro:invariants` For `Â = PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`:
(i) `e^{Ât} = Pe^{At}P⁻¹`, so the Jordan form, the modes and the geometric multiplicities of `Â`
are those of `A`; (ii) `Ĉe^{Ât}B̂ = Ce^{At}B`; (iii) `ĈÂᵏB̂ = CAᵏB` for every `k ≥ 0`; the
eigenvectors of `Â` are `Pv` for the eigenvectors `v` of `A`.
DECISION: `P` invertible (the context of l07:pro:cob); "the
same Jordan form" is: a Jordan matrix `J` is similar to `toℂ A` iff it is similar to `toℂ Â`; "the
same modes" (as in `l07:pro:modes`(iii)): for a list `μ` of the eigenvalues of `A` with repetition,
`μ` is also such a list for `Â`, and every entry of `e^{At}` and of `e^{Ât}` is a complex linear
combination of the same functions `tʲe^{μᵢt}`, `j < n`;
eigenvectors over `ℂ`. -/
theorem invariants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    let Ah := P * A * P⁻¹
    let Bh := P * B
    let Ch := C * P⁻¹
    (∀ t : ℝ, expm Ah t = P * expm A t * P⁻¹) ∧
    (∀ J : Matrix (Fin n) (Fin n) ℂ, IsJordanForm J →
      ((∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ toℂ A = M * J * M⁻¹) ↔
        ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ toℂ Ah = M * J * M⁻¹)) ∧
    (∀ mu : Fin n → ℂ, (toℂ A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) →
      (toℂ Ah).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) ∧
      ∀ a b : Fin n, (∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (expm A t a b : ℂ) =
          ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
        ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (expm Ah t a b : ℂ) =
          ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
    (∀ μ : ℂ, geoMult (toℂ Ah) μ = geoMult (toℂ A) μ) ∧
    (∀ t : ℝ, Ch * expm Ah t * Bh = C * expm A t * B) ∧
    (∀ k : ℕ, Ch * Ah ^ k * Bh = C * A ^ k * B) ∧
    ∀ (μ : ℂ) (v : Fin n → ℂ),
      toℂ A *ᵥ v = μ • v ↔ toℂ Ah *ᵥ (toℂ P *ᵥ v) = μ • (toℂ P *ᵥ v) := by
  intro Ah Bh Ch
  have hexp : ∀ t : ℝ, expm Ah t = P * expm A t * P⁻¹ := expm_conj A P hP
  set Q := toℂ P
  set Qi := toℂ P⁻¹
  have hQ : Q * Qi = 1 := by rw [← toℂ_mul, Matrix.mul_nonsing_inv _ hP, toℂ_one']
  have hQi : Qi * Q = 1 := by rw [← toℂ_mul, Matrix.nonsing_inv_mul _ hP, toℂ_one']
  have hAh : toℂ Ah = Q * toℂ A * Qi := by simp only [Ah, toℂ_mul, Q, Qi]
  have hA' : toℂ A = Qi * toℂ Ah * Q := by
    rw [hAh]
    simp only [Matrix.mul_assoc, hQi, Matrix.mul_one, ← Matrix.mul_assoc Qi Q, Matrix.one_mul]
  have hc := (charpoly_toℂ_conj_eq A P hP).2
  refine ⟨hexp, fun J _ => ⟨exists_conj_eq_of_conj_of_mul_eq_one hQ hAh,
      exists_conj_eq_of_conj_of_mul_eq_one hQi hA'⟩,
    fun mu hmu => ⟨hc.trans hmu, fun a b => ⟨ofReal_expm_apply_eq_sum_pow_mul_cexp A mu hmu a b,
      ofReal_expm_apply_eq_sum_pow_mul_cexp Ah mu (hc.trans hmu) a b⟩⟩, fun μ => ?_, fun t => ?_,
    fun k => ?_, fun μ v => ?_⟩
  · have h1 := geoMult_add_rank_sub_smul_one (toℂ Ah) μ
    have h2 := geoMult_add_rank_sub_smul_one (toℂ A) μ
    have hQd : IsUnit Q.det := Matrix.isUnit_det_of_right_inverse hQ
    have hQid : IsUnit Qi.det := Matrix.isUnit_det_of_right_inverse hQi
    have hr : (toℂ Ah - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank =
        (toℂ A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank := by
      rw [hAh, show Q * toℂ A * Qi - μ • (1 : Matrix (Fin n) (Fin n) ℂ) =
          Q * (toℂ A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) * Qi by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ],
        Matrix.rank_mul_eq_left_of_isUnit_det _ _ hQid,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hQd]
    omega
  · rw [hexp]
    simp only [Ch, Bh, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hP
    have hpow : Ah ^ k = P * A ^ k * P⁻¹ := by
      simp only [Ah]
      rw [← hU, ← Matrix.coe_units_inv]
      exact Units.conj_pow U A k
    rw [hpow]
    simp only [Ch, Bh, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · have key : toℂ Ah *ᵥ (Q *ᵥ v) = Q *ᵥ (toℂ A *ᵥ v) := by
      rw [hAh, mulVec_mulVec, mulVec_mulVec]
      congr 1
      simp only [Matrix.mul_assoc, hQi, Matrix.mul_one]
    constructor
    · intro h
      rw [key, h, mulVec_smul]
    · intro h
      rw [key, ← mulVec_smul] at h
      have h' := congrArg (Qi *ᵥ ·) h
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hQi, Matrix.one_mul, one_mulVec] using h'

/-- Helper (no book label, l07:pro:cob): `(CP⁻¹)e^{(PAP⁻¹)t}(Pv) = Ce^{At}v`. -/
theorem mulVec_expm_conj_mulVec {k : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
    (C : Matrix (Fin k) (Fin n) ℝ) (t : ℝ) (v : Fin n → ℝ) :
    (C * P⁻¹) *ᵥ (expm (P * A * P⁻¹) t *ᵥ (P *ᵥ v)) = C *ᵥ (expm A t *ᵥ v) := by
  rw [expm_conj A P hP t]
  simp only [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hP,
    Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]

/-- Helper (no book label, l07:pro:cob): a constant matrix maps a solution on `[t₀, ∞)` of
`ẋ = Ax + Bu` to a function with derivative `M(Ax + Bu)` wherever `u` is continuous. -/
theorem isCTSolutionOn_mulVec_of_mulVec_add {A A' : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n)
    (Fin m) ℝ}
    {t₀ : ℝ} {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hx : IsCTSolutionOn A B t₀ u x)
    (hM : ∀ v w, M *ᵥ (A *ᵥ v + B *ᵥ w) = A' *ᵥ (M *ᵥ v) + B' *ᵥ w) :
    IsCTSolutionOn A' B' t₀ u (fun t => M *ᵥ x t) := by
  refine ⟨(continuous_const.matrix_mulVec continuous_id).comp_continuousOn hx.1,
    fun t ht hc => ?_⟩
  have h := hasDerivWithinAt_matrix_mulVec (hasDerivWithinAt_const t _ M) (hx.2 t ht hc)
  refine h.congr_deriv ?_
  rw [zero_mulVec, zero_add, hM]

-- DECISION: `LinearSystems.change_of_basis` is already the Ch. 2 result (`l02:thm:cob`,
-- Foundations/LinearMaps), so the Ch. 7 result `l07:pro:cob` is
-- `LinearSystems.LTI.change_of_basis`; the book name `LinearSystemsBook.Ch07.change_of_basis`
-- is unchanged.
namespace LTI

/-- `l07:pro:cob` Let `P` be invertible, `z = Px`. If `x` satisfies `ẋ = Ax + Bu`, `y = Cx + Du`,
`x(t₀) = x₀`, then `ż = Âz + B̂u`, `y = Ĉz + D̂u`, `z(t₀) = Px₀` with `Â = PAP⁻¹`, `B̂ = PB`,
`Ĉ = CP⁻¹`, `D̂ = D`; conversely, if `z` satisfies the transformed equations, `x = P⁻¹z`
satisfies the original ones; and `𝒮̂(t₀, Px₀, u) = 𝒮(t₀, x₀, u)` for every `t₀`, `x₀`, `u`.
DECISION: solutions on `[t₀, ∞)` (`IsCTSolutionOn`), `u` piecewise continuous; the response
maps are the output formulas of `l07:thm:response`, compared at every `t ≥ t₀`. -/
theorem change_of_basis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    let Ah := P * A * P⁻¹
    let Bh := P * B
    let Ch := C * P⁻¹
    let Dh := D
    (∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ), IsCTSolutionOn A B t₀ u x →
      (∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) → x t₀ = x₀ →
      IsCTSolutionOn Ah Bh t₀ u (fun t => P *ᵥ x t) ∧
      (∀ t, t₀ ≤ t → y t = Ch *ᵥ (P *ᵥ x t) + Dh *ᵥ u t) ∧ P *ᵥ x t₀ = P *ᵥ x₀) ∧
    (∀ (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ), IsCTSolutionOn Ah Bh t₀ u z →
      (∀ t, t₀ ≤ t → y t = Ch *ᵥ z t + Dh *ᵥ u t) → z t₀ = P *ᵥ x₀ →
      IsCTSolutionOn A B t₀ u (fun t => P⁻¹ *ᵥ z t) ∧
      (∀ t, t₀ ≤ t → y t = C *ᵥ (P⁻¹ *ᵥ z t) + D *ᵥ u t) ∧ P⁻¹ *ᵥ z t₀ = x₀) ∧
    ∀ (x₀ : Fin n → ℝ) (t : ℝ), t₀ ≤ t →
      Ch *ᵥ (expm Ah (t - t₀) *ᵥ (P *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch *ᵥ (expm Ah (t - τ) *ᵥ (Bh *ᵥ u τ))) + Dh *ᵥ u t =
        C *ᵥ (expm A (t - t₀) *ᵥ x₀) +
          (∫ τ in t₀..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t := by
  -- `hu` (the standing assumption) is not needed: every claim is algebraic.
  have _ := hu
  intro Ah Bh Ch Dh
  refine ⟨fun x₀ x y hx hy hx0 => ⟨isCTSolutionOn_mulVec_of_mulVec_add P hx fun v w => ?_,
    fun t ht => ?_, by rw [hx0]⟩, fun x₀ z y hz hy hz0 => ⟨isCTSolutionOn_mulVec_of_mulVec_add P⁻¹
        hz
    fun v w => ?_, fun t ht => ?_, ?_⟩, fun x₀ t _ => ?_⟩
  · simp only [Ah, Bh, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hP, Matrix.mul_one]
  · rw [hy t ht]
    simp only [Ch, Dh, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP,
      Matrix.mul_one]
  · simp only [Ah, Bh, mulVec_add, mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ hP]
  · rw [hy t ht]
    simp only [Ch, Dh, mulVec_mulVec]
  · rw [hz0, mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, one_mulVec]
  · have hint : ∀ τ, Ch *ᵥ (expm Ah (t - τ) *ᵥ (Bh *ᵥ u τ)) =
        C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)) := fun τ => by
      rw [show Bh *ᵥ u τ = P *ᵥ (B *ᵥ u τ) from (mulVec_mulVec _ _ _).symm]
      exact mulVec_expm_conj_mulVec A P hP C (t - τ) _
    simp only [hint]
    rw [mulVec_expm_conj_mulVec A P hP C]

end LTI

end LinearSystems

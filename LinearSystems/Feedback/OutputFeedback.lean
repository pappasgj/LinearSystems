/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.LTI
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability
import LinearSystems.Structure.Stabilizability
import LinearSystems.Estimation.Observers

/-!
# OutputFeedback

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 18 statements (`LinearSystemsBook/Ch18.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsStabilizingObserverController` (book l18:def:goal; module
`Feedback/OutputFeedback`): the observer-based controller `x̂' = Ax̂ + Bu + L(y - Cx̂)`, `u = Kx̂`
(l18:def:compensator) stabilizes `ẋ = Ax + Bu`, `y = Cx`: for every closed-loop solution
`(x, x̂)` on `[0, ∞)`, i.e. every `x(0)` and every `x̂(0)`, both `‖x(t)‖₂ → 0` (state
stabilization) and `‖x̂(t) - x(t)‖₂ → 0` (state estimation).
DECISION: the closed loop is the plant driven by `u = Kx̂` and the controller in its eliminated form
`x̂' = (A + BK - LC)x̂ + Ly` driven by `y = Cx`, each an approved `IsCTSolutionOn` from `0` (inputs
continuous, so derivatives exist everywhere); "every `x(0)`, `x̂(0)`" is every solution pair. -/
def IsStabilizingObserverController (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
    IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
      Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0) ∧
        Tendsto (fun t => Real.sqrt ((xh t - x t) ⬝ᵥ (xh t - x t))) atTop (𝓝 0)

/-- `l18:def:compensator` Given `K ∈ ℝ^{m×n}` and `L ∈ ℝ^{n×p}`, the observer-based controller
(state
estimate feedback) is `x̂' = Ax̂ + Bu + L(y - Cx̂)`, `u = Kx̂`; eliminating `u`, it is the linear
system `x̂' = (A + BK - LC)x̂ + Ly`, `u = Kx̂`, with input `y`, output `u` and state `x̂ ∈ ℝⁿ`: a
dynamic
output feedback of order `n`.
DECISION: the definition (a naming) is given content by the elimination it displays: for every `y`
and `x̂`, `x̂` solves `x̂' = Ax̂ + [B L](Kx̂, y - Cx̂)` iff it solves `x̂' = (A + BK - LC)x̂ + Ly`
(approved `IsCTSolution`, two-sided derivative at every `t`, as Ch. 17's l17:def:feedback); "of
order `n`" is the state dimension. -/
theorem isCTSolution_observer_controller_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin p → ℝ) (xh : ℝ → Fin n → ℝ) :
    IsCTSolution (fun _ => A) (fun _ => Matrix.fromCols B L)
        (fun t => Sum.elim (K *ᵥ xh t) (y t - C *ᵥ xh t)) xh ↔
      IsCTSolution (fun _ => A + B * K - L * C) (fun _ => L) y xh := by
  have key : ∀ t, A *ᵥ xh t + Matrix.fromCols B L *ᵥ Sum.elim (K *ᵥ xh t) (y t - C *ᵥ xh t) =
      (A + B * K - L * C) *ᵥ xh t + L *ᵥ y t := fun t => by
    simp only [fromCols_mulVec_sumElim, mulVec_sub, sub_mulVec, add_mulVec, ← mulVec_mulVec]; abel
  simp only [IsCTSolution, key]

/-- `l18:def:goal` The observer-based controller stabilizes the plant if, for every `x(0)` and every
`x̂(0)`, `‖x(t)‖₂ → 0` (state stabilization) and `‖x̂(t) - x(t)‖₂ → 0` (state estimation).
DECISION: the approved `IsStabilizingObserverController`, stated as its unfolding (closed loop: the
plant with `u = Kx̂` and the eliminated controller with `y = Cx`, each an approved
`IsCTSolutionOn` from `0`; every solution pair stands for every `x(0)`, `x̂(0)`). -/
theorem isStabilizingObserverController_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    IsStabilizingObserverController A B C K L ↔
      ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
        IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0) ∧
          Tendsto (fun t => Real.sqrt ((xh t - x t) ⬝ᵥ (xh t - x t))) atTop (𝓝 0) := by
  exact Iff.rfl

/-- Helper (l18:thm:separation): a continuous `z` on `[0, ∞)` with `ż = Nz` there is
`z(t) = e^{Nt}z(0)`. -/
theorem sep_eq_expm_mulVec {k : ℕ} {N : Matrix (Fin k) (Fin k) ℝ} {z : ℝ → Fin k → ℝ}
    (hc : ContinuousOn z (Set.Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt z (N *ᵥ z t) (Set.Ici 0) t) :
    ∀ t, 0 ≤ t → z t = expm N t *ᵥ z 0 := by
  have hz : IsCTSolutionOn N (0 : Matrix (Fin k) (Fin k) ℝ) 0 (fun _ => 0) z :=
    ⟨hc, fun t ht _ => by simpa using hd t ht⟩
  have hE : IsCTSolutionOn N (0 : Matrix (Fin k) (Fin k) ℝ) 0 (fun _ => 0)
      (fun t => expm N t *ᵥ z 0) :=
    ⟨((continuous_expm N).matrix_mulVec continuous_const).continuousOn, fun t _ _ => by
      simpa using (((expm_deriv N).2.2.2.2 (z 0)).1 t).hasDerivWithinAt⟩
  exact eq_of_isCTSolutionOn_of_eq_at (isPiecewiseContinuous_zero 0) hz hE (by simp [expm_zero])

/-- Helper (l18:thm:separation): derivative of a `Sum.elim`-valued signal. -/
theorem sep_hasDerivWithinAt_sumElim {f g : ℝ → Fin n → ℝ} {f' g' : Fin n → ℝ} {s : Set ℝ}
    {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun r => Sum.elim (f r) (g r)) (Sum.elim f' g') s t := by
  refine hasDerivWithinAt_pi.2 ?_
  rintro (i | i)
  · simpa using hasDerivWithinAt_pi.1 hf i
  · simpa using hasDerivWithinAt_pi.1 hg i

/-- Helper (l18:thm:separation): `A_cl(v, w) = ((A + BK)v + BKw, (A - LC)w)`. -/
theorem sep_fromBlocks_mulVec (M₁ M₂ M₃ : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    Matrix.fromBlocks M₁ M₂ 0 M₃ *ᵥ Sum.elim v w = Sum.elim (M₁ *ᵥ v + M₂ *ᵥ w) (M₃ *ᵥ w) := by
  rw [fromBlocks_mulVec]
  simp [Function.comp_def]

/-- Helper (l18:thm:separation): the re-indexed matrix acts by re-indexing. -/
theorem sep_reindex_mulVec (N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (v : Fin n ⊕ Fin n → ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv N *ᵥ (v ∘ finSumFinEquiv.symm) =
      (N *ᵥ v) ∘ finSumFinEquiv.symm := by
  rw [Matrix.reindex_apply, submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- Helper (l18:thm:separation): the complex spectrum is the root set of the mapped
characteristic polynomial. -/
theorem sep_mem_spectrum_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (toℂ M) ↔ (M.charpoly.map Complex.ofRealHom).IsRoot μ := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmap : (toℂ M).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  rw [hmap]

/-- Helper (l18:thm:separation): along a closed-loop solution, `ẋ = (A + BK)x + BKe` and
`ė = (A - LC)e` at every `t ≥ 0`. -/
theorem sep_closed_loop_deriv (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (x xh : ℝ → Fin n → ℝ)
    (hx : IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x)
    (hxh : IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt x ((A + B * K) *ᵥ x t + (B * K) *ᵥ (xh t - x t)) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s => xh s - x s) ((A - L * C) *ᵥ (xh t - x t)) (Set.Ici 0) t := by
  have hKc : ContinuousWithinAt (fun s => K *ᵥ xh s) (Set.Ici 0) t :=
    (continuous_const.matrix_mulVec continuous_id).continuousAt.comp_continuousWithinAt
      (hxh.1 t ht)
  have hCc : ContinuousWithinAt (fun s => C *ᵥ x s) (Set.Ici 0) t :=
    (continuous_const.matrix_mulVec continuous_id).continuousAt.comp_continuousWithinAt
      (hx.1 t ht)
  have h1 := hx.2 t ht hKc
  have h2 := hxh.2 t ht hCc
  refine ⟨h1.congr_deriv ?_, (h2.sub h1).congr_deriv ?_⟩
  · simp only [mulVec_sub, add_mulVec, ← mulVec_mulVec]
    abel
  · simp only [mulVec_sub, add_mulVec, sub_mulVec, ← mulVec_mulVec]
    abel

/-- `l18:thm:separation` The closed loop of the plant with the observer-based controller is, in the
coordinates `(x, e)`, `(ẋ, ė) = A_cl(x, e)` with `A_cl = [A + BK, BK; 0, A - LC]`. Its
characteristic polynomial is `det(λI - A - BK)det(λI - A + LC)`, so
`σ(A_cl) = σ(A + BK) ∪ σ(A - LC)` with multiplicity. Consequently the controller stabilizes the
plant iff `A + BK` and `A - LC` are both Hurwitz, and in that case
`x(t) = e^{(A + BK)t}x(0) + ∫_0^t e^{(A + BK)(t - τ)}BKe^{(A - LC)τ}e(0) dτ` and
`e(t) = e^{(A - LC)t}e(0)`.
DECISION: `A_cl` is `Matrix.fromBlocks` on `Fin n ⊕ Fin n`, re-indexed to `Fin (n + n)` for the
spectrum; `(x, e)` is `Sum.elim x e`, and the closed-loop equation holds at every `t ≥ 0` (one-sided
at `0`); "with multiplicity" is the factorization of the characteristic polynomial; "stabilizes" is
the approved `IsStabilizingObserverController`; the response formulas are stated, as printed, when
both matrices are Hurwitz. -/
theorem separation_principle (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let Acl := Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)
    (∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
      IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xh s - x s))
        (Acl *ᵥ Sum.elim (x t) (xh t - x t)) (Set.Ici 0) t) ∧
    Acl.charpoly = (A + B * K).charpoly * (A - L * C).charpoly ∧
    spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv Acl)) =
      spectrum ℂ (toℂ (A + B * K)) ∪ spectrum ℂ (toℂ (A - L * C)) ∧
    (IsStabilizingObserverController A B C K L ↔ IsHurwitz (A + B * K) ∧ IsHurwitz (A - L * C)) ∧
    (IsHurwitz (A + B * K) → IsHurwitz (A - L * C) →
      ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
        IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh → ∀ t, 0 ≤ t →
          x t = expm (A + B * K) t *ᵥ x 0 + ∫ τ in (0)..t,
            expm (A + B * K) (t - τ) *ᵥ ((B * K) *ᵥ (expm (A - L * C) τ *ᵥ (xh 0 - x 0))) ∧
          xh t - x t = expm (A - L * C) t *ᵥ (xh 0 - x 0)) := by
  intro Acl
  set N := Matrix.reindex finSumFinEquiv finSumFinEquiv Acl with hN
  -- closed-loop derivative
  have hcl : ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
      IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xh s - x s))
        (Acl *ᵥ Sum.elim (x t) (xh t - x t)) (Set.Ici 0) t := by
    intro x xh hx hxh t ht
    obtain ⟨h1, h2⟩ := sep_closed_loop_deriv A B C K L x xh hx hxh t ht
    rw [sep_fromBlocks_mulVec]
    exact sep_hasDerivWithinAt_sumElim h1 h2
  have hchar : Acl.charpoly = (A + B * K).charpoly * (A - L * C).charpoly :=
    Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  have hspec : spectrum ℂ (toℂ N) =
      spectrum ℂ (toℂ (A + B * K)) ∪ spectrum ℂ (toℂ (A - L * C)) := by
    ext μ
    rw [Set.mem_union, sep_mem_spectrum_iff, sep_mem_spectrum_iff, sep_mem_spectrum_iff, hN,
      Matrix.charpoly_reindex, hchar, Polynomial.map_mul, Polynomial.root_mul]
  have hHN : IsHurwitz N ↔ IsHurwitz (A + B * K) ∧ IsHurwitz (A - L * C) := by
    simp only [IsHurwitz, hspec, Set.mem_union]
    exact ⟨fun h => ⟨fun μ hμ => h μ (Or.inl hμ), fun μ hμ => h μ (Or.inr hμ)⟩,
      fun h μ hμ => hμ.elim (h.1 μ) (h.2 μ)⟩
  -- the error formula, for every closed-loop solution
  have herr : ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
      IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh → ∀ t, 0 ≤ t →
      xh t - x t = expm (A - L * C) t *ᵥ (xh 0 - x 0) := fun x xh hx hxh =>
    sep_eq_expm_mulVec (hxh.1.sub hx.1)
      (fun t ht => (sep_closed_loop_deriv A B C K L x xh hx hxh t ht).2)
  refine ⟨hcl, hchar, hspec, ⟨fun hst => ?_, fun hH => ?_⟩, fun _ _ x xh hx hxh t ht => ?_⟩
  · -- stabilizing ⇒ both Hurwitz
    refine hHN.1 ((isHurwitz_iff_tendsto_expm_mulVec N).2 fun w => ?_)
    set Z : ℝ → Fin n ⊕ Fin n → ℝ := fun t => (expm N t *ᵥ w) ∘ finSumFinEquiv
    have hZd : ∀ t, HasDerivAt Z (Acl *ᵥ Z t) t := by
      intro t
      have h := ((expm_deriv N).2.2.2.2 w).1 t
      have hZ : HasDerivAt Z ((N *ᵥ (expm N t *ᵥ w)) ∘ finSumFinEquiv) t :=
        hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 h (finSumFinEquiv j)
      convert hZ using 1
      have := sep_reindex_mulVec Acl (Z t)
      rw [← hN] at this
      have he : Z t ∘ finSumFinEquiv.symm = expm N t *ᵥ w := by
        funext j; simp [Z]
      rw [he] at this
      rw [this]
      funext j; simp
    set x : ℝ → Fin n → ℝ := fun t => Z t ∘ Sum.inl
    set e : ℝ → Fin n → ℝ := fun t => Z t ∘ Sum.inr
    have hZe : ∀ t, Z t = Sum.elim (x t) (e t) := fun t => by
      funext j; cases j <;> rfl
    have hxd : ∀ t, HasDerivAt x ((A + B * K) *ᵥ x t + (B * K) *ᵥ e t) t := fun t => by
      have h := hasDerivAt_pi.1 (hZd t)
      refine hasDerivAt_pi.2 fun i => ?_
      have := h (Sum.inl i)
      rw [hZe t, sep_fromBlocks_mulVec, Sum.elim_inl] at this
      exact this
    have hed : ∀ t, HasDerivAt e ((A - L * C) *ᵥ e t) t := fun t => by
      have h := hasDerivAt_pi.1 (hZd t)
      refine hasDerivAt_pi.2 fun i => ?_
      have := h (Sum.inr i)
      rw [hZe t, sep_fromBlocks_mulVec, Sum.elim_inr] at this
      exact this
    have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
    have hec : Continuous e := continuous_iff_continuousAt.2 fun t => (hed t).continuousAt
    have hsx : IsCTSolutionOn A B 0 (fun t => K *ᵥ (x t + e t)) x := by
      refine ⟨hxc.continuousOn, fun t _ _ => (hxd t).hasDerivWithinAt.congr_deriv ?_⟩
      simp only [add_mulVec, mulVec_add, ← mulVec_mulVec]
      abel
    have hsxh : IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t)
        (fun t => x t + e t) := by
      refine ⟨(hxc.add hec).continuousOn, fun t _ _ =>
        ((hxd t).add (hed t)).hasDerivWithinAt.congr_deriv ?_⟩
      simp only [add_mulVec, sub_mulVec, mulVec_add, ← mulVec_mulVec]
      abel
    obtain ⟨h1, h2⟩ := hst x (fun t => x t + e t) hsx hsxh
    simp only [add_sub_cancel_left] at h2
    have hx0 := tendsto_zero_of_sqrt_dotProduct h1
    have he0 := tendsto_zero_of_sqrt_dotProduct h2
    have hZ0 : Tendsto Z atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 ?_
      rintro (i | i)
      · exact (continuous_apply i).tendsto 0 |>.comp hx0
      · exact (continuous_apply i).tendsto 0 |>.comp he0
    have := tendsto_pi_nhds.1 hZ0
    refine tendsto_pi_nhds.2 fun j => ?_
    have h := this (finSumFinEquiv.symm j)
    simpa [Z] using h
  · -- both Hurwitz ⇒ stabilizing
    intro x xh hx hxh
    set z : ℝ → Fin (n + n) → ℝ :=
      fun t => Sum.elim (x t) (xh t - x t) ∘ finSumFinEquiv.symm
    have hzd : ∀ t, 0 ≤ t → HasDerivWithinAt z (N *ᵥ z t) (Set.Ici 0) t := by
      intro t ht
      have h := hcl x xh hx hxh t ht
      rw [hN, sep_reindex_mulVec]
      exact hasDerivWithinAt_pi.2 fun j => hasDerivWithinAt_pi.1 h (finSumFinEquiv.symm j)
    have hzc : ContinuousOn z (Set.Ici 0) := by
      refine continuousOn_pi.2 fun j => ?_
      rcases h : finSumFinEquiv.symm j with i | i
      · simpa [z, h] using continuousOn_pi.1 hx.1 i
      · simpa [z, h] using continuousOn_pi.1 (hxh.1.sub hx.1) i
    have hz := sep_eq_expm_mulVec hzc hzd
    have hlim : Tendsto z atTop (𝓝 0) := by
      refine ((isHurwitz_iff_tendsto_expm_mulVec N).1 (hHN.2 hH) (z 0)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (hz t ht).symm
    have hcomp := tendsto_pi_nhds.1 hlim
    have hx0 : Tendsto x atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      have := hcomp (finSumFinEquiv (Sum.inl i))
      simp only [z, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl] at this
      exact this
    have he0 : Tendsto (fun t => xh t - x t) atTop (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      have := hcomp (finSumFinEquiv (Sum.inr i))
      simp only [z, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr] at this
      exact this
    exact ⟨sqrt_dotProduct_tendsto_zero hx0, sqrt_dotProduct_tendsto_zero he0⟩
  · -- response formulas
    have he := herr x xh hx hxh
    refine ⟨?_, he t ht⟩
    set u : ℝ → Fin n → ℝ := fun τ => expm (A - L * C) τ *ᵥ (xh 0 - x 0)
    have huc : Continuous u := (continuous_expm _).matrix_mulVec continuous_const
    have hu : IsPiecewiseContinuous 0 u :=
      fun _ => ⟨∅, fun _ _ _ => huc.continuousWithinAt, by simp⟩
    have hsol : IsCTSolutionOn (A + B * K) (B * K) 0 u x := by
      refine ⟨hx.1, fun s hs _ => ?_⟩
      have h := (sep_closed_loop_deriv A B C K L x xh hx hxh s hs).1
      rwa [he s hs] at h
    have h := eq_of_isCTSolutionOn_of_eq_at hu hsol
      (isCTSolutionOn_expm_add_integral (A + B * K) (B * K) 0 (x 0) u hu)
      (by simp [expm_zero]) t ht
    simpa [u] using h

/-- Helper (l18:cor:existence): `A - (-Kᵀ)C = (Aᵀ + CᵀK)ᵀ`. -/
theorem obse_dual (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin p) (Fin n) ℝ) : A - (-Kᵀ) * C = (Aᵀ + Cᵀ * K)ᵀ := by
  rw [transpose_add, transpose_transpose, transpose_mul, transpose_transpose, Matrix.neg_mul,
    sub_neg_eq_add]

/-- Helper (l18:cor:existence): a matrix is Hurwitz iff its transpose is. -/
theorem obse_isHurwitz_transpose (M : Matrix (Fin n) (Fin n) ℝ) : IsHurwitz Mᵀ ↔ IsHurwitz M := by
  simp only [IsHurwitz, spectrum_toℂ_transpose]

open Polynomial (X) in
/-- `l18:cor:existence` If `(A, B)` is stabilizable and `(A, C)` is detectable, some observer-based
controller stabilizes the plant. If `(A, B)` is controllable and `(A, C)` observable, the `2n`
closed-loop eigenvalues can be placed arbitrarily, `n` of them by `K` and `n` by `L`.
DECISION: "placed arbitrarily, `n` by `K` and `n` by `L`" is: for every two conjugate-closed lists
`μ`, `ν` of length `n` there are `K`, `L` with the eigenvalues of `A + BK` (resp. `A - LC`), counted
with multiplicity, `μ` (resp. `ν`), hence those of `A_cl` the concatenation. -/
theorem exists_stabilizing_observer_controller (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsStabilizable A B → IsDetectable A C →
      ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
        IsStabilizingObserverController A B C K L) ∧
    ((∀ T, 0 < T → ControllableOn A B T) → (∀ T, 0 < T → ObservableOn A C T) →
      ∀ μ ν : Fin n → ℂ, IsConjClosed μ → IsConjClosed ν →
        ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
          (toℂ (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i)) ∧
          (toℂ (A - L * C)).charpoly = ∏ i, (X - Polynomial.C (ν i)) ∧
          (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)))).charpoly =
              (∏ i, (X - Polynomial.C (μ i))) * ∏ i, (X - Polynomial.C (ν i))) := by
  refine ⟨fun hs hd => ?_, fun hc ho μ ν hμ hν => ?_⟩
  · obtain ⟨K, hK⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).1.1 hs
    obtain ⟨K', hK'⟩ := (isStabilizable_iff_exists_hurwitz_feedback Aᵀ Cᵀ).1.1
      ((detectable_iff_stabilizable_transpose A C).1 hd)
    refine ⟨K, -K'ᵀ, (separation_principle A B C K (-K'ᵀ)).2.2.2.1.2 ⟨hK, ?_⟩⟩
    rw [obse_dual, obse_isHurwitz_transpose]
    exact hK'
  · obtain ⟨K, hK⟩ := (eigenvalue_placement A B).1.1 hc μ hμ
    obtain ⟨K', hK'⟩ := (eigenvalue_placement Aᵀ Cᵀ).1.1
      (fun T hT => (observableOn_iff_controllableOn A C hT).1 (ho T hT)) ν hν
    have hL : (toℂ (A - (-K'ᵀ) * C)).charpoly = ∏ i, (X - Polynomial.C (ν i)) := by
      rw [obse_dual, toℂ_transpose, charpoly_transpose, hK']
    refine ⟨K, -K'ᵀ, hK, hL, ?_⟩
    rw [charpoly_toℂ_eq_map, charpoly_reindex, (separation_principle A B C K (-K'ᵀ)).2.1,
      Polynomial.map_mul, ← charpoly_toℂ_eq_map, ← charpoly_toℂ_eq_map, hK, hL]

/-- Helper (l18:pro:hidden): the complex spectrum of a re-indexed real matrix is that of its
complexification before re-indexing. -/
theorem obsh_spectrum_reindex {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin k)
    (M : Matrix ι ι ℝ) :
    spectrum ℂ (toℂ (Matrix.reindex e e M)) = spectrum ℂ (M.map fun x => (x : ℂ)) := by
  have h : toℂ (Matrix.reindex e e M) =
      Matrix.reindexAlgEquiv ℂ ℂ e (M.map fun x => (x : ℂ)) := by
    ext i j
    rfl
  rw [h, AlgEquiv.spectrum_eq]

/-- Helper (l18:pro:hidden): a left eigenvector gives an eigenvalue (any index type). -/
theorem obsh_mem_spectrum_left {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    {w : ι → ℂ} {μ : ℂ} (hw : w ≠ 0) (h : w ᵥ* M = μ • w) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hw
  have h0 : w ᵥ* (u : Matrix ι ι ℂ) = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, h, sub_self]
  have := congrArg (fun v => v ᵥ* Units.val u⁻¹) h0
  simpa [vecMul_vecMul] using this

/-- Helper (l18:pro:hidden): a right eigenvector gives an eigenvalue (any index type). -/
theorem obsh_mem_spectrum_right {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    {w : ι → ℂ} {μ : ℂ} (hw : w ≠ 0) (h : M *ᵥ w = μ • w) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hw
  have h0 : (u : Matrix ι ι ℂ) *ᵥ w = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]
  have := congrArg (fun v => Units.val u⁻¹ *ᵥ v) h0
  simpa [mulVec_mulVec] using this

/-- Helper (l18:pro:hidden): `toℂ` of the closed-loop blocks. -/
theorem obsh_map_fromBlocks {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) :
    (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F).map (fun x => (x : ℂ)) =
      Matrix.fromBlocks (toℂ A + toℂ B * toℂ J * toℂ C) (toℂ B * toℂ H) (toℂ G * toℂ C)
        (toℂ F) := by
  rw [Matrix.fromBlocks_map]
  simp only [← toℂ_mul]
  congr 1
  ext i j
  simp [toℂ]

/-- Helper (l18:pro:hidden): a left eigenvector `ηᵀA = sηᵀ` with `ηᵀB = 0` gives an eigenvalue
`s` of the closed loop. -/
theorem obsh_left {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) {η : Fin n → ℂ} {s : ℂ}
    (hη : η ≠ 0) (hA : η ᵥ* toℂ A = s • η) (hB : η ᵥ* toℂ B = 0) :
    s ∈ spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) := by
  rw [obsh_spectrum_reindex, obsh_map_fromBlocks]
  refine obsh_mem_spectrum_left (w := Sum.elim η 0) (fun h => hη ?_) ?_
  · funext i
    simpa using congrFun h (Sum.inl i)
  · have h1 : η ᵥ* (toℂ A + toℂ B * toℂ J * toℂ C) = s • η := by
      rw [vecMul_add, ← vecMul_vecMul, ← vecMul_vecMul, hB, zero_vecMul, zero_vecMul, add_zero,
        hA]
    rw [vecMul_fromBlocks]
    funext x
    rcases x with i | i
    · simp [h1]
    · simp [← vecMul_vecMul, hB]

/-- Helper (l18:pro:hidden): an eigenvector `Aη = sη` with `Cη = 0` gives an eigenvalue `s` of the
closed loop. -/
theorem obsh_right {q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
    (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ) {η : Fin n → ℂ} {s : ℂ}
    (hη : η ≠ 0) (hA : toℂ A *ᵥ η = s • η) (hC : toℂ C *ᵥ η = 0) :
    s ∈ spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) := by
  rw [obsh_spectrum_reindex, obsh_map_fromBlocks]
  refine obsh_mem_spectrum_right (w := Sum.elim η 0) (fun h => hη ?_) ?_
  · funext i
    simpa using congrFun h (Sum.inl i)
  · have h1 : (toℂ A + toℂ B * toℂ J * toℂ C) *ᵥ η = s • η := by
      rw [add_mulVec, ← mulVec_mulVec, hC, mulVec_zero, add_zero, hA]
    rw [fromBlocks_mulVec]
    funext x
    rcases x with i | i
    · simp [h1]
    · simp [← mulVec_mulVec, hC]

/-- `l18:pro:hidden` Connect the plant to an arbitrary linear time-invariant controller
`ż = Fz + Gy`, `u = Hz + Jy`, `z ∈ ℝ^q`, `q ≥ 0`. Every uncontrollable mode of `(A, B)` and every
unobservable mode of `(A, C)` is an eigenvalue of the closed-loop matrix. In particular the plant
can
be stabilized by some LTI output feedback (closed-loop matrix Hurwitz) iff `(A, B)` is stabilizable
and `(A, C)` is detectable.
DECISION: the closed loop `ẋ = (A + BJC)x + BHz`, `ż = GCx + Fz` has matrix
`[A + BJC, BH; GC, F]` (`Matrix.fromBlocks`, re-indexed to `Fin (n + q)`); an uncontrollable
(unobservable) mode is an `s ∈ ℂ` at which the PBH rank test fails, `rank [sI - A, B] < n`
(`rank [sI - A; C] < n`) (approved `pbh-matrix`, `pbh-matrix-obs`; l15:cor:ctrbmodes,
l15:cor:obsvmodes). -/
theorem hidden_modes_closed_loop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
      (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
      let Acl := Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F)
      (∀ s : ℂ, (Matrix.fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank < n →
        s ∈ spectrum ℂ (toℂ Acl)) ∧
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n →
        s ∈ spectrum ℂ (toℂ Acl)) ∧
    ((∃ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
        (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
        IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) ↔
      IsStabilizable A B ∧ IsDetectable A C) := by
  refine ⟨fun q F G H J => ⟨fun s hs => ?_, fun s hs => ?_⟩, ⟨?_, ?_⟩⟩
  · have h := mt (rank_pbh_iff A B s).2 hs.ne
    push Not at h
    obtain ⟨η, hA, hB, hη⟩ := h
    exact obsh_left A B C F G H J hη hA hB
  · rw [rank_fromRows_eq] at hs
    have h := mt (rank_pbh_iff Aᵀ Cᵀ s).2 hs.ne
    push Not at h
    obtain ⟨η, hA, hC, hη⟩ := h
    rw [toℂ_transpose, vecMul_transpose] at hA hC
    exact obsh_right A B C F G H J hη hA hC
  · rintro ⟨q, F, G, H, J, hH⟩
    refine ⟨(pbh_stabilizable A B).2.2 ?_, (pbh_detectable A C).2.2 ?_⟩
    · rintro ⟨η, μ, hη, hA, hre, hB⟩
      exact absurd (hH μ (obsh_left A B C F G H J hη hA hB)) (not_lt.2 hre)
    · rintro ⟨η, μ, hη, hA, hre, hC⟩
      exact absurd (hH μ (obsh_right A B C F G H J hη hA hC)) (not_lt.2 hre)
  · rintro ⟨hs, hd⟩
    obtain ⟨K, hK⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).1.1 hs
    obtain ⟨K', hK'⟩ := (isStabilizable_iff_exists_hurwitz_feedback Aᵀ Cᵀ).1.1
      ((detectable_iff_stabilizable_transpose A C).1 hd)
    set L : Matrix (Fin n) (Fin p) ℝ := -K'ᵀ with hLd
    have hL : IsHurwitz (A - L * C) := by
      have h : A - L * C = (Aᵀ + Cᵀ * K')ᵀ := by
        rw [hLd, transpose_add, transpose_transpose, transpose_mul, transpose_transpose,
          Matrix.neg_mul, sub_neg_eq_add]
      intro μ hμ
      rw [h, spectrum_toℂ_transpose] at hμ
      exact hK' μ hμ
    refine ⟨n, A + B * K - L * C, L, K, 0, ?_⟩
    set M := Matrix.fromBlocks (A + B * (0 : Matrix (Fin m) (Fin p) ℝ) * C) (B * K) (L * C)
      (A + B * K - L * C) with hMd
    set N := Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C) with hNd
    set T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 1 1 with hTd
    set Ti : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 (-1) 1 with hTid
    have hTT : T * Ti = 1 := by
      rw [hTd, hTid, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      congr 1 <;> simp
    have hconj : Ti * M * T = N := by
      rw [hTd, hTid, hMd, hNd, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1 <;> simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.neg_mul, add_zero, zero_add] <;> abel
    have hcp : M.charpoly = N.charpoly := by
      rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hTT,
        Matrix.one_mul]
    have hspec : spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv M)) =
        spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv N)) := by
      ext μ
      simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_toℂ_eq_map, charpoly_reindex,
        hcp]
    intro μ hμ
    rw [hspec, (separation_principle A B C K L).2.2.1] at hμ
    rcases hμ with hμ | hμ
    · exact hK μ hμ
    · exact hL μ hμ

end LinearSystems

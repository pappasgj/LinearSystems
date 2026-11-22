/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Integrals
import LinearSystems.Model.LTI
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Structure.Observability
import LinearSystems.Structure.CanonicalForms
import LinearSystems.Structure.Kalman
import LinearSystems.Structure.Stabilizability
import LinearSystems.Model.LTV
import LinearSystems.Stability.LTI
import LinearSystems.Stability.BIBO
import LinearSystems.Feedback.StateFeedback

/-!
# Observers

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 18 statements (`LinearSystemsBook/Ch18.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsStateObserver` (book l18:def:observer; module `Estimation/Observers`):
the linear time-invariant system `x̂' = Fx̂ + G(u, y)` (input `(u, y) ∈ ℝ^{m+p}`, state `x̂ ∈ ℝⁿ`)
is a state observer for `ẋ = Ax + Bu`, `y = Cx`: for every piecewise-continuous input `u`, every
plant solution `x` on `[0, ∞)` and every observer solution `x̂` on `[0, ∞)` driven by `u` and
`y = Cx`, `‖x̂(t) - x(t)‖₂ → 0` as `t → ∞`.
DECISION: the book's "dynamical system with inputs `u`, `y` and state `x̂ ∈ ℝⁿ`" is restricted to
the linear time-invariant ones, the only ones the chapter uses; "every `x(0)`, every `x̂(0)`" is
every solution (l07:thm:forced: one for each initial state); inputs are piecewise continuous
(approved `IsPiecewiseContinuous`, Ch. 7) and solutions the approved `IsCTSolutionOn`; Euclidean
norm as a dot product (`conv-norms-Rn`). -/
def IsStateObserver (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m ⊕ Fin p) ℝ) : Prop :=
  ∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ), IsPiecewiseContinuous 0 u →
    IsCTSolutionOn A B 0 u x → IsCTSolutionOn F G 0 (fun t => Sum.elim (u t) (C *ᵥ x t)) xh →
      Tendsto (fun t => Real.sqrt ((xh t - x t) ⬝ᵥ (xh t - x t))) atTop (𝓝 0)

/-- Helper: `‖f‖₂ → 0` (as a dot product) gives `f → 0`. -/
lemma tendsto_zero_of_sqrt_dotProduct {α : Type*} {l : Filter α} {f : α → Fin n → ℝ}
    (h : Tendsto (fun a => Real.sqrt (f a ⬝ᵥ f a)) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  exact squeeze_zero_norm
    (fun a => by rw [Real.norm_eq_abs]; exact abs_le_sqrt_dotProduct_self _ i) h

/-- Helper: `f → 0` gives `‖f‖₂ → 0` (as a dot product). -/
lemma sqrt_dotProduct_tendsto_zero {α : Type*} {l : Filter α} {f : α → Fin n → ℝ}
    (h : Tendsto f l (𝓝 0)) : Tendsto (fun a => Real.sqrt (f a ⬝ᵥ f a)) l (𝓝 0) := by
  have hc : Continuous fun v : Fin n → ℝ => Real.sqrt (v ⬝ᵥ v) := by fun_prop
  simpa [Function.comp_def] using (hc.tendsto 0).comp h

/-- Helper: a matrix-valued function tends to `0` in `‖·‖₂` when every entry does. -/
lemma tendsto_matNorm2_of_entries {α : Type*} {l : Filter α} {E : α → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, Tendsto (fun a => E a i j) l (𝓝 0)) :
    Tendsto (fun a => matNorm2 (E a)) l (𝓝 0) := by
  have hf : Tendsto (fun a => Real.sqrt (∑ i, ∑ j, E a i j ^ 2)) l (𝓝 0) := by
    have hE : Tendsto E l (𝓝 0) :=
      tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j
    have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => Real.sqrt (∑ i, ∑ j, M i j ^ 2) := by
      fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hE
  exact squeeze_zero (fun a => matNorm2_nonneg _) (fun a => matNorm2_le_frob _) hf

/-- Helper (l18:pro:error): `F` is Hurwitz iff `e^{Ft}v → 0` for every `v`. -/
lemma isHurwitz_iff_tendsto_expm_mulVec (F : Matrix (Fin n) (Fin n) ℝ) :
    IsHurwitz F ↔ ∀ v : Fin n → ℝ, Tendsto (fun t => expm F t *ᵥ v) atTop (𝓝 0) := by
  constructor
  · intro hF v
    obtain ⟨M, μ, -, hμ, hb⟩ := (isGloballyExponentiallyStable_linear_of_asymptotic F
      (isAsymptoticallyStable_linear_of_isHurwitz F hF)).2
    refine tendsto_zero_of_sqrt_dotProduct ?_
    have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (v ⬝ᵥ v)) atTop (𝓝 0) := by
      have he : Tendsto (fun t => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith)).2 tendsto_id)
      simpa using (he.const_mul M).mul_const (Real.sqrt (v ⬝ᵥ v))
    refine squeeze_zero' (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact sqrt_mulVec_expm_le F _ hb v t ht
  · intro h
    refine isHurwitz_of_isAsymptoticallyStable F
      ((isAsymptoticallyStable_linear_iff_expm_tendsto F).1.2 ?_)
    refine tendsto_matNorm2_of_entries fun i j => ?_
    have := (continuous_apply i).tendsto 0 |>.comp (h (Pi.single j 1))
    have he : ∀ X : Matrix (Fin n) (Fin n) ℝ, (X *ᵥ Pi.single j 1) i = X i j := fun X => by
      simp [mulVec, dotProduct, Pi.single_apply]
    simpa [Function.comp_def, he] using this

/-- Helper (l18:pro:dterror): `M` is Schur iff `Mᵏv → 0` for every `v`. -/
lemma isSchur_iff_tendsto_pow_mulVec (M : Matrix (Fin n) (Fin n) ℝ) :
    IsSchur M ↔ ∀ v : Fin n → ℝ, Tendsto (fun k : ℕ => (M ^ k) *ᵥ v) atTop (𝓝 0) := by
  have h23 := (tfae_isAsymptoticallyStableDT_linear M).1.out 2 3
  constructor
  · intro hM v
    have hn := h23.2 hM
    refine tendsto_zero_of_sqrt_dotProduct ?_
    have hlim : Tendsto (fun k : ℕ => matNorm2 (M ^ k) * Real.sqrt (v ⬝ᵥ v)) atTop (𝓝 0) := by
      simpa using hn.mul_const (Real.sqrt (v ⬝ᵥ v))
    exact squeeze_zero (fun k => Real.sqrt_nonneg _) (fun k => sqrt_mulVec_le_matNorm2 _ _) hlim
  · intro h
    refine h23.1 (tendsto_matNorm2_of_entries fun i j => ?_)
    have := (continuous_apply i).tendsto 0 |>.comp (h (Pi.single j 1))
    have he : ∀ X : Matrix (Fin n) (Fin n) ℝ, (X *ᵥ Pi.single j 1) i = X i j := fun X => by
      simp [mulVec, dotProduct, Pi.single_apply]
    simpa [Function.comp_def, he] using this

/-- Helper: a sequence obeying `e(k + 1) = Me(k)` is `e(k) = Mᵏe(0)`. -/
lemma eq_pow_mulVec_of_rec {M : Matrix (Fin n) (Fin n) ℝ} {e : ℕ → Fin n → ℝ}
    (he : ∀ k, e (k + 1) = M *ᵥ e k) : ∀ k, e k = (M ^ k) *ᵥ e 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [he, ih, mulVec_mulVec, pow_succ']

/-- Helper (l18:pro:dterror): every solution of `e(k + 1) = Me(k)` tends to `0` iff `M` is Schur. -/
lemma tendsto_of_rec_iff_isSchur (M : Matrix (Fin n) (Fin n) ℝ) :
    (∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = M *ᵥ e k) → Tendsto e atTop (𝓝 0)) ↔ IsSchur M := by
  rw [isSchur_iff_tendsto_pow_mulVec]
  constructor
  · intro h v
    exact h (fun k => (M ^ k) *ᵥ v) fun k => by rw [mulVec_mulVec, pow_succ']
  · intro h e he
    have : e = fun k => (M ^ k) *ᵥ e 0 := funext (eq_pow_mulVec_of_rec he)
    rw [this]; exact h _

/-- Helper: a `Sum.elim`-valued signal is continuous within a set at a point iff both parts are. -/
lemma continuousWithinAt_sumElim_iff {k l : ℕ} {s : Set ℝ} {t : ℝ} {f : ℝ → Fin k → ℝ}
    {g : ℝ → Fin l → ℝ} :
    ContinuousWithinAt (fun τ => Sum.elim (f τ) (g τ)) s t ↔
      ContinuousWithinAt f s t ∧ ContinuousWithinAt g s t := by
  simp only [continuousWithinAt_pi, Sum.forall, Sum.elim_inl, Sum.elim_inr]

/-- Helper: the zero input is piecewise continuous. -/
lemma isPiecewiseContinuous_zero {ι : Type*} (t₀ : ℝ) :
    IsPiecewiseContinuous t₀ (fun _ : ℝ => (0 : ι → ℝ)) :=
  fun _ => ⟨∅, fun _ _ _ => continuousWithinAt_const, by simp⟩

/-- Helper (l18:pro:error): the estimation error of a Luenberger observer is
`e(t) = e^{(A - LC)t}e(0)` for `t ≥ 0`. -/
lemma luenberger_error_eq_expm {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {L : Matrix (Fin n) (Fin p) ℝ} {u : ℝ → Fin m → ℝ}
    {x xh : ℝ → Fin n → ℝ} (hu : IsPiecewiseContinuous 0 u) (hx : IsCTSolutionOn A B 0 u x)
    (hxh : IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
      (fun t => Sum.elim (u t) (C *ᵥ x t)) xh) :
    ∀ t, 0 ≤ t → xh t - x t = expm (A - L * C) t *ᵥ (xh 0 - x 0) := by
  set F := A - L * C
  set w : ℝ → Fin n → ℝ := fun t => (xh t - x t) - expm F t *ᵥ (xh 0 - x 0)
  have hlin : Continuous fun v : Fin n → ℝ => C *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have hE := isODESolutionOn_expm_mulVec F (xh 0 - x 0)
  have hEc : Continuous fun t => expm F t *ᵥ (xh 0 - x 0) :=
    (continuous_expm F).matrix_mulVec continuous_const
  have hw : IsCTSolutionOn F (0 : Matrix (Fin n) (Fin m) ℝ) 0 u w := by
    refine ⟨(hxh.1.sub hx.1).sub hEc.continuousOn, fun t ht hut => ?_⟩
    have hxt := hx.2 t ht hut
    have hCx : ContinuousWithinAt (fun τ => C *ᵥ x τ) (Set.Ici 0) t :=
      hlin.continuousAt.comp_continuousWithinAt (hx.1 t ht)
    have hxht := hxh.2 t ht (continuousWithinAt_sumElim_iff.2 ⟨hut, hCx⟩)
    have h := (hxht.sub hxt).sub (hE t ht).2
    refine h.congr_deriv ?_
    simp only [w, F, fromCols_mulVec_sumElim, zero_mulVec, add_zero, mulVec_sub, sub_mulVec,
      ← mulVec_mulVec]
    abel
  have h0 : IsCTSolutionOn F (0 : Matrix (Fin n) (Fin m) ℝ) 0 u (fun _ => 0) :=
    ⟨continuousOn_const, fun t _ _ => (hasDerivWithinAt_const t _ _).congr_deriv (by simp)⟩
  intro t ht
  have := eq_of_isCTSolutionOn_of_eq_at hu hw h0 (by simp [w, expm_zero]) t ht
  simpa [w, sub_eq_zero] using this

/-- `l18:def:observer` A state observer for `ẋ = Ax + Bu`, `y = Cx` is a dynamical system with
inputs `u(t)`, `y(t)` and state `x̂(t) ∈ ℝⁿ` such that, for every plant initial state `x(0)`, every
observer initial state `x̂(0)` and every input `u(·)`, `‖x̂(t) - x(t)‖₂ → 0` as `t → ∞`; the signal
`e(t) = x̂(t) - x(t)` is the estimation error.
DECISION: the observer is a linear time-invariant system `x̂' = Fx̂ + G(u, y)` (approved
`IsStateObserver`: the only observers the chapter uses); the definition is stated as the unfolding
of the approved predicate; "the estimation error" is a name (no claim). -/
theorem isStateObserver_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m ⊕ Fin p) ℝ) :
    IsStateObserver A B C F G ↔
      ∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ), IsPiecewiseContinuous 0 u →
        IsCTSolutionOn A B 0 u x →
        IsCTSolutionOn F G 0 (fun t => Sum.elim (u t) (C *ᵥ x t)) xh →
        Tendsto (fun t => Real.sqrt ((xh t - x t) ⬝ᵥ (xh t - x t))) atTop (𝓝 0) := by
  exact Iff.rfl

/-- `l18:def:luenberger` The Luenberger observer with gain `L ∈ ℝ^{n×p}` is
`x̂' = Ax̂ + Bu + L(y - ŷ)`, `ŷ = Cx̂`, started from an arbitrary `x̂(0)`.
DECISION: the definition (a naming) is given content by writing the observer as the linear system
`x̂' = (A - LC)x̂ + [B L](u, y)` that `IsStateObserver` takes: for every input `u`, every output
signal `y` and every `x̂`, `x̂` solves the book's equation (input `(u, y - Cx̂)` through `[B L]`)
iff
it solves `x̂' = (A - LC)x̂ + [B L](u, y)` (approved `IsCTSolutionOn`, from `0`, any `x̂(0)`). -/
theorem isCTSolutionOn_luenberger_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (u : ℝ → Fin m → ℝ)
    (y : ℝ → Fin p → ℝ) (xh : ℝ → Fin n → ℝ) :
    IsCTSolutionOn A (Matrix.fromCols B L) 0 (fun t => Sum.elim (u t) (y t - C *ᵥ xh t)) xh ↔
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0 (fun t => Sum.elim (u t) (y t)) xh := by
  have hlin : Continuous fun v : Fin n → ℝ => C *ᵥ v := continuous_const.matrix_mulVec continuous_id
  have hval : A *ᵥ xh 0 = A *ᵥ xh 0 := rfl
  constructor <;> rintro ⟨hc, hd⟩ <;> refine ⟨hc, fun t ht hu => ?_⟩
  · have hCx : ContinuousWithinAt (fun τ => C *ᵥ xh τ) (Set.Ici 0) t :=
      hlin.continuousAt.comp_continuousWithinAt (hc t ht)
    rw [continuousWithinAt_sumElim_iff] at hu
    have h := hd t ht (continuousWithinAt_sumElim_iff.2 ⟨hu.1, hu.2.sub hCx⟩)
    refine h.congr_deriv ?_
    simp only [fromCols_mulVec_sumElim, mulVec_sub, sub_mulVec, ← mulVec_mulVec]; abel
  · have hCx : ContinuousWithinAt (fun τ => C *ᵥ xh τ) (Set.Ici 0) t :=
      hlin.continuousAt.comp_continuousWithinAt (hc t ht)
    rw [continuousWithinAt_sumElim_iff] at hu
    have hy : ContinuousWithinAt y (Set.Ici 0) t := by
      convert hu.2.add hCx using 1
      funext τ; simp
    have h := hd t ht (continuousWithinAt_sumElim_iff.2 ⟨hu.1, hy⟩)
    refine h.congr_deriv ?_
    simp only [fromCols_mulVec_sumElim, mulVec_sub, sub_mulVec, ← mulVec_mulVec]; abel

/-- `l18:pro:error` For the Luenberger observer the estimation error `e = x̂ - x` satisfies
`ė = (A - LC)e`, independently of `u` and `x`; hence `e(t) = e^{(A - LC)t}e(0)`, and the observer
is a state observer iff `A - LC` is Hurwitz.
DECISION: `ė = (A - LC)e` holds at every `t ≥ 0` (one-sided at `0`), also where `u` jumps;
"independently of `u` and `x`" is the form of the claim (any input, any plant solution). -/
theorem luenberger_error_dynamics (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x →
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
        (fun t => Sum.elim (u t) (C *ᵥ x t)) xh →
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => xh s - x s) ((A - L * C) *ᵥ (xh t - x t))
        (Set.Ici 0) t) ∧
      ∀ t, 0 ≤ t → xh t - x t = expm (A - L * C) t *ᵥ (xh 0 - x 0)) ∧
    (IsStateObserver A B C (A - L * C) (Matrix.fromCols B L) ↔ IsHurwitz (A - L * C)) := by
  refine ⟨fun u x xh hu hx hxh => ?_, ?_⟩
  · have he := luenberger_error_eq_expm hu hx hxh
    refine ⟨fun t ht => ?_, he⟩
    have hd := (isODESolutionOn_expm_mulVec (A - L * C) (xh 0 - x 0) t ht).2
    rw [he t ht]
    exact hd.congr_of_mem (fun s hs => he s hs) ht
  · rw [isHurwitz_iff_tendsto_expm_mulVec]
    constructor
    · intro hobs v
      have hx : IsCTSolutionOn A B 0 (fun _ => 0) (fun _ => (0 : Fin n → ℝ)) :=
        ⟨continuousOn_const, fun t _ _ => (hasDerivWithinAt_const t _ _).congr_deriv (by simp)⟩
      have hxh : IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
          (fun t => Sum.elim ((fun _ => (0 : Fin m → ℝ)) t) (C *ᵥ (fun _ => (0 : Fin n → ℝ)) t))
          (fun t => expm (A - L * C) t *ᵥ v) :=
        ⟨((continuous_expm _).matrix_mulVec continuous_const).continuousOn, fun t ht _ =>
          ((isODESolutionOn_expm_mulVec (A - L * C) v t ht).2).congr_deriv (by simp)⟩
      have := hobs _ _ _ (isPiecewiseContinuous_zero 0) hx hxh
      exact tendsto_zero_of_sqrt_dotProduct (by simpa using this)
    · intro h u x xh hu hx hxh
      have he := luenberger_error_eq_expm hu hx hxh
      refine sqrt_dotProduct_tendsto_zero ((h (xh 0 - x 0)).congr' ?_)
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact (he t ht).symm

/-- Helper (l18:thm:placement): `A - LC = (Aᵀ + Cᵀ(-Lᵀ))ᵀ`. -/
theorem obsp_dual (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) : A - L * C = (Aᵀ + Cᵀ * (-Lᵀ))ᵀ := by
  rw [transpose_add, transpose_transpose, transpose_mul, transpose_neg, transpose_transpose,
    transpose_transpose, Matrix.neg_mul, ← sub_eq_add_neg]

/-- Helper (l18:thm:placement): observable `(A, C)` is controllable `(Aᵀ, Cᵀ)` (l14:thm:duality). -/
theorem obsp_obs_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T, 0 < T → ObservableOn A C T) ↔ ∀ T, 0 < T → ControllableOn Aᵀ Cᵀ T :=
  forall_congr' fun _ => forall_congr' fun hT => observableOn_iff_controllableOn A C hT

/-- Helper (l18:thm:placement): a matrix whose characteristic polynomial is `(X + c)ⁿ`, `n ≥ 1`,
has complex spectrum `{-c}`. -/
theorem obsp_spectrum (F : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hn : n ≠ 0)
    (hF : F.charpoly = (X + Polynomial.C c) ^ n) : spectrum ℂ (toℂ F) = {-(c : ℂ)} := by
  ext s
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_toℂ_eq_map, hF, Set.mem_singleton_iff]
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, pow_eq_zero_iff hn]
  constructor
  · intro h
    linear_combination h
  · intro h
    rw [h]
    simp

/-- Helper (l18:thm:placement): `χ(A - LC) = χd` for some `L` iff `χ(Aᵀ + CᵀK) = χd` for some `K`;
over `ℂ` likewise. -/
theorem obsp_exists_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ → Prop) (hP : ∀ M, P Mᵀ ↔ P M) :
    (∃ L : Matrix (Fin n) (Fin p) ℝ, P (A - L * C)) ↔
      ∃ K : Matrix (Fin p) (Fin n) ℝ, P (Aᵀ + Cᵀ * K) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨-Lᵀ, (hP _).1 (by rwa [← obsp_dual])⟩
  · rintro ⟨K, hK⟩
    refine ⟨-Kᵀ, ?_⟩
    rw [obsp_dual, transpose_neg, transpose_transpose, neg_neg, hP]
    exact hK

open Polynomial (X) in
/-- `l18:thm:placement` For `A ∈ ℝ^{n×n}`, `C ∈ ℝ^{p×n}` the following are equivalent: (i) `(A, C)`
is observable; (ii) for every monic real `χ_d` of degree `n` there is `L ∈ ℝ^{n×p}` with
`det(λI - A + LC) = χ_d(λ)`; (iii) for every conjugate-closed set of `n` complex numbers there is
`L` with exactly that spectrum of `A - LC`, counted with multiplicity. In particular, if `(A, C)` is
observable, then for every `μ > 0` there is an observer whose error satisfies
`‖e(t)‖₂ ≤ Me^{-μt}‖e(0)‖₂` for some constant `M`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii) (Ch. 17's form); "an observer" is a Luenberger
observer, whose error is `e(t) = e^{(A - LC)t}e(0)` (l18:pro:error); "for some constant `M`" is one
`M` for all `e(0)` and `t ≥ 0`. -/
theorem observer_eigenvalue_placement (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    ((∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ L : Matrix (Fin n) (Fin p) ℝ, (A - L * C).charpoly = χd) ∧
    ((∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ L : Matrix (Fin n) (Fin p) ℝ,
        (toℂ (A - L * C)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ObservableOn A C T) → ∀ μ : ℝ, 0 < μ →
      ∃ (L : Matrix (Fin n) (Fin p) ℝ) (M : ℝ), ∀ (e₀ : Fin n → ℝ) (t : ℝ), 0 ≤ t →
        Real.sqrt ((expm (A - L * C) t *ᵥ e₀) ⬝ᵥ (expm (A - L * C) t *ᵥ e₀)) ≤
          M * Real.exp (-μ * t) * Real.sqrt (e₀ ⬝ᵥ e₀)) := by
  have hct : ∀ M : Matrix (Fin n) (Fin n) ℝ, (toℂ Mᵀ).charpoly = (toℂ M).charpoly := fun M => by
    rw [toℂ_transpose, charpoly_transpose]
  have h1 : (∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ L : Matrix (Fin n) (Fin p) ℝ, (A - L * C).charpoly = χd := by
    rw [obsp_obs_iff, (eigenvalue_placement Aᵀ Cᵀ).2]
    refine forall_congr' fun χd => forall_congr' fun _ => forall_congr' fun _ => ?_
    exact (obsp_exists_iff A C (fun M => M.charpoly = χd) fun M => by
      rw [charpoly_transpose]).symm
  refine ⟨h1, ?_, ?_⟩
  · rw [obsp_obs_iff, (eigenvalue_placement Aᵀ Cᵀ).1]
    refine forall_congr' fun μ => forall_congr' fun _ => ?_
    exact (obsp_exists_iff A C (fun M => (toℂ M).charpoly = ∏ i, (X - Polynomial.C (μ i)))
      fun M => by simp only [hct]).symm
  · intro ho μ hμ
    have hm : ((X + Polynomial.C (μ + 1)) ^ n : ℝ[X]).Monic := (monic_X_add_C _).pow n
    have hd : ((X + Polynomial.C (μ + 1)) ^ n : ℝ[X]).natDegree = n := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    obtain ⟨L, hL⟩ := h1.1 ho _ hm hd
    refine ⟨L, ?_⟩
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨0, fun e₀ t _ => ?_⟩
      simp [dotProduct]
    have hspec := obsp_spectrum (A - L * C) (μ + 1) hn.ne' hL
    have hg : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (toℂ (A - L * C))) (-(μ + 1)) := by
      rw [hspec, Set.image_singleton]
      refine ⟨by simp, fun x hx => ?_⟩
      rw [Set.mem_singleton_iff.1 hx]
      simp
    obtain ⟨M, hM⟩ := (matNorm2_expm_le_poly_mul_exp (A - L * C) _ hg).2 (-μ) (by linarith)
    exact ⟨M, fun e₀ t ht =>
      sqrt_mulVec_expm_le (A - L * C) (fun t => M * Real.exp (-μ * t)) hM e₀ t ht⟩

/-- Helper (l18:cor:ackermann): `A - Lc = (Aᵀ + cᵀ(-Lᵀ))ᵀ`. -/
theorem obsk_dual (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) : A - L * c = (Aᵀ + cᵀ * (-Lᵀ))ᵀ := by
  rw [transpose_add, transpose_transpose, transpose_mul, transpose_neg, transpose_transpose,
    transpose_transpose, Matrix.neg_mul, ← sub_eq_add_neg]

open Polynomial (X) in
/-- `l18:cor:ackermann` Let `p = 1`, `(A, cᵀ)` observable with observability matrix `𝒪`, and `χ_d`
monic real of degree `n`. The unique gain `L ∈ ℝⁿ` with `det(λI - A + Lcᵀ) = χ_d(λ)` is
`L = χ_d(A)𝒪⁻¹e_n`.
DECISION: "the unique gain … is" is: this gain achieves `χ_d`, and every gain achieving `χ_d`
equals it (Ch. 17's form). -/
theorem observer_ackermann (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin 1) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A c T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒪 := (obsMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    let L : Matrix (Fin n) (Fin 1) ℝ := Polynomial.aeval A χd * 𝒪⁻¹ * ccfB 1
    (A - L * c).charpoly = χd ∧
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * c).charpoly = χd → L' = L := by
  intro 𝒪 L
  have hc : ∀ T, 0 < T → ControllableOn Aᵀ cᵀ T := fun T hT =>
    (observableOn_iff_controllableOn A c hT).1 (ho T hT)
  obtain ⟨-, hk, huniq⟩ := ackermann Aᵀ cᵀ hc χd hm hd
  set 𝒞 := (ctrbMatrix Aᵀ cᵀ).submatrix id (fun j : Fin n => (j, (0 : Fin 1))) with h𝒞
  have h𝒪 : 𝒞 = 𝒪ᵀ := by
    rw [h𝒞, ← obsMatrix_transpose]
    rfl
  have hL : -(-((ccfB 1 : Matrix (Fin n) (Fin 1) ℝ)ᵀ * 𝒞⁻¹ * Polynomial.aeval Aᵀ χd :
      Matrix (Fin 1) (Fin n) ℝ))ᵀ = L := by
    rw [transpose_neg, neg_neg, h𝒪, (poly_algebra A χd χd).2.2.2.2.2.1, transpose_mul,
      transpose_mul, transpose_transpose, transpose_nonsing_inv, transpose_transpose]
    exact (Matrix.mul_assoc _ _ _).symm
  have hdual : ∀ L' : Matrix (Fin n) (Fin 1) ℝ,
      (A - L' * c).charpoly = (Aᵀ + cᵀ * (-L'ᵀ)).charpoly := fun L' => by
    rw [obsk_dual, charpoly_transpose]
  refine ⟨?_, fun L' hL' => ?_⟩
  · rw [← hL, hdual, transpose_neg, transpose_transpose, neg_neg]
    exact hk
  · have := huniq (-L'ᵀ) (by rw [← hdual]; exact hL')
    have h2 : L' = -(-L'ᵀ)ᵀ := by rw [transpose_neg, transpose_transpose, neg_neg]
    rw [h2, this]
    exact hL

/-- Helper (l18:thm:detectable): a right eigenvector gives an eigenvalue. -/
theorem obsd_mem_spectrum {M : Matrix (Fin n) (Fin n) ℂ} {η : Fin n → ℂ} {μ : ℂ}
    (hη : η ≠ 0) (h : M *ᵥ η = μ • η) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hη
  have h0 : (u : Matrix (Fin n) (Fin n) ℂ) *ᵥ η = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]
  have := congrArg (fun v => Units.val u⁻¹ *ᵥ v) h0
  simpa [mulVec_mulVec] using this

/-- Helper (l18:thm:detectable): in the coordinates of an observability decomposition,
`σ(A - LC) = σ(A₁₁ - L₁C₁) ∪ σ(A₂₂)` for every `L`. -/
theorem obsd_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) (L : Matrix (Fin n) (Fin p) ℝ) :
    spectrum ℂ (toℂ (A - L * C)) =
      spectrum ℂ (toℂ (blk (idxSet 0 (obsMatrix A C).rank) (idxSet 0 (obsMatrix A C).rank)
          (P⁻¹ * A * P) - rowsOf (idxSet 0 (obsMatrix A C).rank) (P⁻¹ * L) *
            colsOf (idxSet 0 (obsMatrix A C).rank) (C * P))) ∪
        spectrum ℂ (toℂ (blk (idxSet (obsMatrix A C).rank n) (idxSet (obsMatrix A C).rank n)
          (P⁻¹ * A * P))) := by
  set r := (obsMatrix A C).rank
  have hrn : r ≤ n := (Matrix.rank_le_card_width (obsMatrix A C)).trans_eq (Fintype.card_fin n)
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, hQC⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨-, -, -, hA21, hB2, -, -⟩ := ctrb_decomposition_of_le Aᵀ Cᵀ r hfin hrn _ hQ
  rw [hQA] at hA21
  rw [hQC] at hB2
  have hPu := hP.1
  have hF : P⁻¹ * (A - L * C) * P = P⁻¹ * A * P - P⁻¹ * L * (C * P) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hLC : ∀ i j : Fin n, r ≤ (j : ℕ) → (P⁻¹ * L * (C * P)) i j = 0 := fun i j hj => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [show (C * P) l j = 0 from hB2 j l hj, mul_zero]
  have hU : ∀ i j : Fin n, r ≤ (i : ℕ) → (j : ℕ) < r →
      (P⁻¹ * A * P - P⁻¹ * L * (C * P))ᵀ i j = 0 := fun i j hi hj => by
    rw [transpose_apply, Matrix.sub_apply, show (P⁻¹ * A * P) j i = 0 from hA21 i j hi hj,
      hLC j i hi, sub_zero]
  have h11 : blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P - P⁻¹ * L * (C * P)) =
      blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P) -
        rowsOf (idxSet 0 r) (P⁻¹ * L) * colsOf (idxSet 0 r) (C * P) := by
    ext a b
    simp only [blk, rowsOf, colsOf, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      id]
  have h22 : blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P - P⁻¹ * L * (C * P)) =
      blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P) := by
    ext a b
    simp only [blk, Matrix.submatrix_apply, Matrix.sub_apply]
    rw [hLC _ _ (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ b)).1, sub_zero]
  have hT : ∀ (lo hi : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      blk (idxSet lo hi) (idxSet lo hi) Mᵀ = (blk (idxSet lo hi) (idxSet lo hi) M)ᵀ :=
    fun _ _ _ => rfl
  have hcp := charpoly_eq_mul_blk_of_blockTriangular r _ hU
  rw [hT, hT, charpoly_transpose, charpoly_transpose, charpoly_transpose, h11, h22] at hcp
  rw [← spectrum_toℂ_conj _ P hPu, hF]
  ext μ
  simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_toℂ_eq_map]
  rw [hcp, Polynomial.map_mul, Polynomial.root_mul]

open Polynomial (X) in
/-- `l18:thm:detectable` Let `(A, C)` have the observability decomposition
`Â = P⁻¹AP = [A₁₁, 0; A₂₁, A₂₂]`, `Ĉ = CP = [C₁, 0]` of l15:thm:obsv (`(A₁₁, C₁)` observable,
`σ(A₂₂)` the unobservable modes). Then (i) for every `L`,
`σ(A - LC) = σ(A₁₁ - L₁C₁) ∪ σ(A₂₂)`, where `[L₁; L₂] = P⁻¹L`; (ii) the first set can be placed
arbitrarily by the choice of `L₁`, while the second is the same for every `L`; (iii) some `L` makes
`A - LC` Hurwitz iff `(A, C)` is detectable.
DECISION: `P` is any basis matrix of the decomposition (approved `IsObsvBasis`; it includes the
book's edge cases `P = I`, observable (`A = A₁₁`) and `C = 0` (`A = A₂₂`)), as Ch. 17's
l17:thm:stab; `L₁` is the first `rank 𝒪` rows of `P⁻¹L`; "placed arbitrarily" is any
conjugate-closed list of length `rank 𝒪`, with multiplicity; "the same for every `L`" is
`σ(A₂₂) ⊆ σ(A - LC)` for every `L`; detectable is the approved `IsDetectable`. -/
theorem observer_detectable_decomposition (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      let r := (obsMatrix A C).rank
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let C₁ := colsOf (idxSet 0 r) (C * P)
      (∀ L : Matrix (Fin n) (Fin p) ℝ,
        spectrum ℂ (toℂ (A - L * C)) =
          spectrum ℂ (toℂ (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)) ∪
            spectrum ℂ (toℂ A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ L : Matrix (Fin n) (Fin p) ℝ,
          (toℂ (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ L : Matrix (Fin n) (Fin p) ℝ, spectrum ℂ (toℂ A₂₂) ⊆ spectrum ℂ (toℂ (A - L * C))) ∧
    ((∃ L : Matrix (Fin n) (Fin p) ℝ, IsHurwitz (A - L * C)) ↔ IsDetectable A C) := by
  have hblock : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      let r := (obsMatrix A C).rank
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let C₁ := colsOf (idxSet 0 r) (C * P)
      (∀ L : Matrix (Fin n) (Fin p) ℝ,
        spectrum ℂ (toℂ (A - L * C)) =
          spectrum ℂ (toℂ (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)) ∪
            spectrum ℂ (toℂ A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ L : Matrix (Fin n) (Fin p) ℝ,
          (toℂ (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ L : Matrix (Fin n) (Fin p) ℝ, spectrum ℂ (toℂ A₂₂) ⊆ spectrum ℂ (toℂ (A - L * C)) := by
    intro P hP r A₁₁ A₂₂ C₁
    have hrn : r ≤ n := (Matrix.rank_le_card_width (obsMatrix A C)).trans_eq (Fintype.card_fin n)
    obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
    obtain ⟨hQA, hQC⟩ := similarity_transpose_inv A C P hP.1
    obtain ⟨-, -, -, -, -, -, hctrl⟩ := ctrb_decomposition_of_le Aᵀ Cᵀ r hfin hrn _ hQ
    rw [hQA, hQC] at hctrl
    refine ⟨fun L => obsd_spectrum A C P hP L, fun μ hμ => ?_, fun L => ?_⟩
    · obtain ⟨K, hK⟩ := (eigenvalue_placement A₁₁ᵀ C₁ᵀ).1.1 hctrl μ hμ
      set E : Matrix (Fin (idxSet (n := n) 0 r).card) (Fin n) ℝ :=
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix ((idxSet (n := n) 0 r).orderEmbOfFin rfl) id
      refine ⟨P * (Eᵀ * -Kᵀ), ?_⟩
      have hE : rowsOf (idxSet 0 r) (P⁻¹ * (P * (Eᵀ * -Kᵀ))) = -Kᵀ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hP.1, Matrix.one_mul]
        ext i b
        simp [rowsOf, E, Matrix.mul_apply, Matrix.one_apply]
      have hT : A₁₁ - -Kᵀ * C₁ = (A₁₁ᵀ + C₁ᵀ * K)ᵀ := by
        rw [transpose_add, transpose_transpose, transpose_mul, transpose_transpose,
          Matrix.neg_mul, sub_neg_eq_add]
      rw [hE, hT, toℂ_transpose, charpoly_transpose, hK]
    · rw [obsd_spectrum A C P hP L]
      exact Set.subset_union_right
  refine ⟨hblock, fun ⟨L, hL⟩ => ?_, fun hdet => ?_⟩
  · rw [(pbh_detectable A C).2]
    rintro ⟨η, μ, hη, hηA, hre, hηC⟩
    have hsplit : toℂ (A - L * C) = toℂ A - toℂ L * toℂ C := by
      ext i j
      simp [toℂ, Matrix.mul_apply]
    have hmem : μ ∈ spectrum ℂ (toℂ (A - L * C)) := by
      refine obsd_mem_spectrum hη ?_
      rw [hsplit, sub_mulVec, ← mulVec_mulVec, hηA, hηC, mulVec_zero, sub_zero]
    exact absurd (hL μ hmem) (not_lt.2 hre)
  · obtain ⟨P, hP⟩ := exists_isObsvBasis A C
    obtain ⟨-, hplace, -⟩ := hblock P hP
    obtain ⟨L, hcp⟩ := hplace (fun _ => (-1 : ℂ)) (by simp [IsConjClosed])
    refine ⟨L, fun μ hμ => ?_⟩
    rw [obsd_spectrum A C P hP L] at hμ
    rcases hμ with hμ | hμ
    · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Finset.prod_const, IsRoot, eval_pow,
        eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hμ
      rw [hμ.1]
      norm_num
    · exact hdet P hP μ hμ

/-- Helper (l18:thm:gramian): the real part of `(toℂ M) η` is `M (Re η)`. -/
theorem obsg_re_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (η : Fin l → ℂ) (i : Fin k) :
    ((toℂ M *ᵥ η) i).re = (M *ᵥ fun j => (η j).re) i := by
  simp [toℂ, mulVec, dotProduct, Complex.re_sum]

/-- Helper (l18:thm:gramian): the imaginary part of `(toℂ M) η` is `M (Im η)`. -/
theorem obsg_im_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (η : Fin l → ℂ) (i : Fin k) :
    ((toℂ M *ᵥ η) i).im = (M *ᵥ fun j => (η j).im) i := by
  simp [toℂ, mulVec, dotProduct, Complex.im_sum]

/-- Helper (l18:thm:gramian): `vᵀ(FᵀW + WF)v = 2vᵀWFv` for symmetric `W`. -/
theorem obsg_quad_lyap (F W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Fᵀ * W + W * F) *ᵥ v) = 2 * (v ⬝ᵥ (W *ᵥ (F *ᵥ v))) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Fᵀ,
    vecMul_transpose, dotProduct_mulVec v W, ← mulVec_transpose, hW, dotProduct_comm (F *ᵥ v)]
  ring

/-- Helper (l18:thm:gramian): `vᵀWw = wᵀWv` for symmetric `W`. -/
theorem obsg_dot_symm (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (v w : Fin n → ℝ) :
    v ⬝ᵥ (W *ᵥ w) = w ⬝ᵥ (W *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]

/-- Helper (l18:thm:gramian): `vᵀXᵀXv = ‖Xv‖₂²`. -/
theorem obsg_quad_gram {k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Helper (l18:thm:gramian): if `(A - LC)ᵀW + W(A - LC) = -Q` with `W ≥ 0`, `Q ≥ CᵀC` and
`(A, C)` observable, then `A - LC` is Hurwitz. -/
theorem obsg_isHurwitz_of_lyap (A W Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hWs : Wᵀ = W) (hWn : ∀ v, 0 ≤ v ⬝ᵥ (W *ᵥ v))
    (hQ : ∀ v, (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v))
    (hL : (A - L * C)ᵀ * W + W * (A - L * C) = -Q) (T : ℝ) (hT : 0 < T)
    (ho : ObservableOn A C T) : IsHurwitz (A - L * C) := by
  intro μ hμ
  by_contra hre
  push Not at hre
  set F := A - L * C with hF
  obtain ⟨η, hη0, hη⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ F) μ).2 ((mem_spectrum_iff_det (toℂ F) μ).1 hμ)
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hFa : F *ᵥ a = μ.re • a - μ.im • b := by
    ext i
    have h := congrArg (fun v => (v i).re) hη
    simp only [obsg_re_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
    exact h
  have hFb : F *ᵥ b = μ.im • a + μ.re • b := by
    ext i
    have h := congrArg (fun v => (v i).im) hη
    simp only [obsg_im_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_im] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    rw [h]
    ring
  have hq : ∀ v, v ⬝ᵥ (Q *ᵥ v) = -2 * (v ⬝ᵥ (W *ᵥ (F *ᵥ v))) := fun v => by
    rw [← neg_neg Q, neg_mulVec, dotProduct_neg, ← hL, obsg_quad_lyap F W hWs]
    ring
  have hqa := hq a
  have hqb := hq b
  rw [hFa, mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hqa
  rw [hFb, mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul] at hqb
  have hsym := obsg_dot_symm W hWs a b
  have hca := hQ a
  have hcb := hQ b
  have hna := dotProduct_self_nonneg' (C *ᵥ a)
  have hnb := dotProduct_self_nonneg' (C *ᵥ b)
  have hpos : 0 ≤ μ.re * (a ⬝ᵥ (W *ᵥ a)) + μ.re * (b ⬝ᵥ (W *ᵥ b)) := by
    rw [← mul_add]
    exact mul_nonneg hre (add_nonneg (hWn a) (hWn b))
  rw [hsym] at hqa
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hA : A = F + L * C := by rw [hF, sub_add_cancel]
  have hAa : A *ᵥ a = F *ᵥ a := by rw [hA, add_mulVec, ← mulVec_mulVec, hCa, mulVec_zero, add_zero]
  have hAb : A *ᵥ b = F *ᵥ b := by rw [hA, add_mulVec, ← mulVec_mulVec, hCb, mulVec_zero, add_zero]
  have hAη : toℂ A *ᵥ η = μ • η := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec, hAa, ← obsg_re_mulVec, hη]
    · rw [obsg_im_mulVec, hAb, ← obsg_im_mulVec, hη]
  have hCη : toℂ C *ᵥ η = 0 := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec]
      exact congrFun hCa i
    · rw [obsg_im_mulVec]
      exact congrFun hCb i
  exact ((pbh_eigenvector_obs A C T hT).2 ⟨μ, η, hη0, hAη, hCη⟩) ho

/-- Helper (l18:thm:gramian): `e^{-As} = e^{A(-s)}`. -/
theorem obsg_expm_neg (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : expm (-A) s = expm A (-s) := by
  simp only [expm, smul_neg, neg_smul]

/-- `l18:thm:gramian` Let `(A, C)` be observable, `T > 0`, and
`W̄_{o,T} = ∫_0^T e^{-Aᵀτ}CᵀCe^{-Aτ} dτ = e^{-AᵀT}W_o(0, T)e^{-AT}`. Then `W̄_{o,T}` is symmetric
positive definite, `AᵀW̄_{o,T} + W̄_{o,T}A = CᵀC - e^{-AᵀT}CᵀCe^{-AT}`, and `L = W̄_{o,T}⁻¹Cᵀ`
makes `A - LC` Hurwitz. Moreover `V(e) = eᵀW̄_{o,T}e` is a Lyapunov function for the error
dynamics, with `V̇ = -eᵀ(CᵀC + e^{-AᵀT}CᵀCe^{-AT})e ≤ 0` along `ė = (A - LC)e`.
DECISION: `W̄_{o,T}` is the approved `obsGramian (-A) C T` and `W_o(0, T)` the approved
`obsGramian A C T`; `e^{-AᵀT}` is `(expm (-A) T)ᵀ`; error trajectories are solutions on `ℝ`
(approved `conv-zi-solution`); "Lyapunov function" is `W̄_{o,T}` positive definite together with
the derivative formula and its sign. -/
theorem observer_gramian_gain (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ) (hT : 0 < T) :
    let W := obsGramian (-A) C T
    let E := (expm (-A) T)ᵀ * Cᵀ * C * expm (-A) T
    let L := W⁻¹ * Cᵀ
    W = (expm (-A) T)ᵀ * obsGramian A C T * expm (-A) T ∧
    W.PosDef ∧
    Aᵀ * W + W * A = Cᵀ * C - E ∧
    IsHurwitz (A - L * C) ∧
    ∀ e : ℝ → Fin n → ℝ, (∀ t, HasDerivAt e ((A - L * C) *ᵥ e t) t) → ∀ t,
      HasDerivAt (fun s => e s ⬝ᵥ (W *ᵥ e s)) (-(e t ⬝ᵥ ((Cᵀ * C + E) *ᵥ e t))) t ∧
      -(e t ⬝ᵥ ((Cᵀ * C + E) *ᵥ e t)) ≤ 0 := by
  intro W E L
  have hT' : ObservableOn A C T := ho T hT
  set M := expm (-A) T with hM
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (expm (-A) s)ᵀ * Cᵀ * C * expm (-A) s
  have hfc : Continuous f :=
    (((continuous_expm (-A)).matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul (continuous_expm (-A))
  -- part 1
  have h1 : W = Mᵀ * obsGramian A C T * M := by
    have hg : Continuous fun t => (expm A t)ᵀ * Cᵀ * C * expm A t :=
      (((continuous_expm A).matrix_transpose.matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_mul (continuous_expm A)
    rw [show obsGramian A C T =
        Matrix.of (fun i j => ∫ t in (0)..T, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j) from rfl,
      ← intervalIntegral_conj Mᵀ M _ hg 0 T]
    ext i j
    simp only [W, obsGramian, of_apply]
    have h := intervalIntegral.integral_comp_sub_left (fun s => f s i j) (a := 0) (b := T) T
    simp only [sub_self, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have he : expm (-A) (T - t) = expm A t * M := by
      rw [hM, obsg_expm_neg, obsg_expm_neg, ← expm_add]
      ring_nf
    simp only [f, he, transpose_mul, Matrix.mul_assoc]
  -- part 2
  have hWo : (obsGramian A C T).PosDef := (observableOn_iff_obsGramian A C T hT).2.1.1 hT'
  have hinj : Function.Injective M.mulVec := fun x y h => expm_mulVec_injective (-A) T h
  have hPD : W.PosDef := by
    rw [h1]
    simpa [conjTranspose_eq_transpose_of_trivial] using hWo.conjTranspose_mul_mul_same hinj
  -- part 3
  have hEf : E = f T := rfl
  have h3 : Aᵀ * W + W * A = Cᵀ * C - E := by
    ext i j
    have hd1 := (obsGramian_hasDerivAt (-A) C).1 T i j
    have hd2 : HasDerivAt (fun S => obsGramian (-A) C S i j) (f T i j) T := by
      simp only [obsGramian, of_apply]
      exact ((hfc.matrix_elem i j).integral_hasStrictDerivAt 0 T).hasDerivAt
    have h := hd1.unique hd2
    rw [← hEf] at h
    simp only [transpose_neg, neg_mul, mul_neg, Matrix.add_apply, Matrix.neg_apply] at h
    simp only [Matrix.add_apply, Matrix.sub_apply]
    linarith
  have hWs : Wᵀ = W := obsGramian_transpose (-A) C T
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hPD.det_pos.ne'
  have hWL : W * L = Cᵀ := by
    simp only [L]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hWu, Matrix.one_mul]
  have hLW : Lᵀ * W = C := by
    simp only [L]
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hWs, Matrix.mul_assoc,
      nonsing_inv_mul _ hWu, Matrix.mul_one]
  have hFL : (A - L * C)ᵀ * W + W * (A - L * C) = -(Cᵀ * C + E) := by
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Cᵀ, hLW,
      ← Matrix.mul_assoc W, hWL]
    calc Aᵀ * W - Cᵀ * C + (W * A - Cᵀ * C) = (Aᵀ * W + W * A) - Cᵀ * C - Cᵀ * C := by abel
      _ = -(Cᵀ * C + E) := by rw [h3]; abel
  have hEq : E = (C * M)ᵀ * (C * M) := by
    simp only [E, hM, transpose_mul, Matrix.mul_assoc]
  have hQ : ∀ v, (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ v ⬝ᵥ ((Cᵀ * C + E) *ᵥ v) := fun v => by
    rw [add_mulVec, dotProduct_add, obsg_quad_gram, hEq, obsg_quad_gram]
    linarith [dotProduct_self_nonneg' ((C * M) *ᵥ v)]
  have hWn : ∀ v, 0 ≤ v ⬝ᵥ (W *ᵥ v) := fun v => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hPD.posSemidef).2 v
  refine ⟨h1, hPD, h3, obsg_isHurwitz_of_lyap A W _ L C hWs hWn hQ hFL T hT hT',
    fun e he t => ⟨?_, ?_⟩⟩
  · convert hasDerivAt_dotProduct_mulVec_self W hWs (he t) using 1
    rw [← obsg_quad_lyap _ W hWs, hFL, neg_mulVec, dotProduct_neg]
  · have := hQ (e t)
    linarith [dotProduct_self_nonneg' (C *ᵥ e t)]

/-- Helper (l18:thm:ltv): `t ↦ Φ(t, τ)` is continuous for continuous `A`. -/
theorem obsl_continuous_stm {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (τ : ℝ) :
    Continuous fun u => stm A u τ :=
  continuousOn_univ.1 (stm_continuousOn_fst Set.ordConnected_univ
    (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn) (Set.mem_univ τ))

/-- Helper (l18:thm:ltv): `Φ(τ, s) = Φ(τ, r)Φ(r, s)` for continuous `A`. -/
theorem obsl_stm_split {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (τ r s : ℝ) :
    stm A τ s = stm A τ r * stm A r s :=
  (stm_mul_stm Set.ordConnected_univ (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn)
    (Set.mem_univ τ) (Set.mem_univ r) (Set.mem_univ s)).symm

/-- Helper (l18:thm:ltv): `W̄_o(t) = Φ(t - T, t)ᵀW_o(t - T, t)Φ(t - T, t)`. -/
theorem obsl_W_eq {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) (T t : ℝ) :
    obsSlidingGramian A C T t =
      (stm A (t - T) t)ᵀ * ltvObsGramian A C (t - T) t * stm A (t - T) t := by
  have hS := obsl_continuous_stm hA (t - T)
  have hM : Continuous fun τ => (stm A τ (t - T))ᵀ * (C τ)ᵀ * C τ * stm A τ (t - T) :=
    ((hS.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hS
  rw [ltvObsGramian, ← intervalIntegral_conj _ _ _ hM]
  ext i j
  simp only [obsSlidingGramian, of_apply]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [obsl_stm_split hA τ (t - T) t, transpose_mul, Matrix.mul_assoc]

/-- Helper (l18:thm:ltv): `W̄_o(t)` is symmetric. -/
theorem obsl_W_symm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (T t : ℝ) : (obsSlidingGramian A C T t)ᵀ = obsSlidingGramian A C T t := by
  ext i j
  simp only [obsSlidingGramian, transpose_apply, of_apply]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have h : ((stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t)ᵀ =
      (stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  simpa only [transpose_apply] using congrFun (congrFun h i) j

/-- Helper (l18:thm:ltv): `W̄_o(t) ≥ 0` for `T ≥ 0`. -/
theorem obsl_W_psd {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) :
    (obsSlidingGramian A C T t).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial, obsl_W_symm],
    fun x => ?_⟩
  rw [star_trivial, obsl_W_eq hA hC, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x,
    vecMul_transpose, dotProduct_ltvObsGramian_mulVec A C (by linarith)
      (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn)
      (isPiecewiseContinuousOn_of_continuousOn hC.continuousOn)]
  exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => dotProduct_self_nonneg' _

/-- Helper (l18:thm:ltv): `(d/dt)W̄_o = CᵀC - E - AᵀW̄_o - W̄_oA`. -/
theorem obsl_hasDerivAt {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) (T t : ℝ) :
    HasDerivAt (obsSlidingGramian A C T)
      ((C t)ᵀ * C t - (stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t -
        (A t)ᵀ * obsSlidingGramian A C T t - obsSlidingGramian A C T t * A t) t := by
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  set X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stm A τ 0 with hXd
  set Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => stm A 0 s with hYd
  have hXc : Continuous X := obsl_continuous_stm hA 0
  have hsplit : ∀ τ s, stm A τ s = X τ * Y s := fun τ s => obsl_stm_split hA τ 0 s
  set h : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => (X τ)ᵀ * (C τ)ᵀ * C τ * X τ with hhd
  have hhc : Continuous h :=
    ((hXc.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hXc
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => Matrix.of fun i j => ∫ τ in (s - T)..s, h τ i j with hGd
  have hWeq : obsSlidingGramian A C T = fun s => (Y s)ᵀ * G s * Y s := by
    funext s
    rw [hGd, ← intervalIntegral_conj _ _ _ hhc]
    ext i j
    simp only [obsSlidingGramian, of_apply]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [hhd, hsplit τ s, transpose_mul, Matrix.mul_assoc]
  have hG : HasDerivAt G (h t - h (t - T)) t := by
    have hent : ∀ i j, HasDerivAt (fun s => G s i j) ((h t - h (t - T)) i j) t := by
      intro i j
      have hg : Continuous fun τ => h τ i j := hhc.matrix_elem i j
      have hF : ∀ s, HasDerivAt (fun u => ∫ τ in (0)..u, h τ i j) (h s i j) s := fun s =>
        (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
      have heq : (fun s => G s i j) =
          fun s => (∫ τ in (0)..s, h τ i j) - ∫ τ in (0)..(s - T), h τ i j := by
        funext s
        simp only [hGd, of_apply]
        rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)]
      rw [heq, Matrix.sub_apply]
      exact (hF t).sub (HasDerivAt.comp_sub_const t T (hF (t - T)))
    exact hasDerivWithinAt_univ.1
      (hasDerivWithinAt_matrix_of_entries fun i j => (hent i j).hasDerivWithinAt)
  have hY : HasDerivAt Y (-(Y t * A t)) t :=
    hasDerivWithinAt_univ.1 ((stm_snd Set.ordConnected_univ hpc (Set.mem_univ 0)).2 t
      (Set.mem_univ t) hA.continuousWithinAt)
  have hYT : HasDerivAt (fun s => (Y s)ᵀ) ((-(Y t * A t))ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t hY
  have hprod := (hYT.mul hG).mul hY
  have h1 : X t * Y t = 1 := by rw [← hsplit, stm_self]
  have hh1 : (Y t)ᵀ * h t * Y t = (C t)ᵀ * C t := by
    calc (Y t)ᵀ * h t * Y t = (X t * Y t)ᵀ * (C t)ᵀ * C t * (X t * Y t) := by
          simp only [hhd, transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hh2 : (Y t)ᵀ * h (t - T) * Y t =
      (stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t := by
    rw [hsplit (t - T) t]
    simp only [hhd, transpose_mul, Matrix.mul_assoc]
  rw [hWeq]
  refine HasDerivAt.congr_deriv hprod ?_
  simp only [Pi.mul_apply]
  rw [transpose_neg, transpose_mul, ← hh1, ← hh2]
  noncomm_ring

/-- Helper (l18:thm:ltv): with `L = W⁻¹Cᵀ`, the Lyapunov identity
`AᵀW + WA + W' = CᵀC - E` becomes `(A - LC)ᵀW + W(A - LC) + W' = -(CᵀC + E)`. -/
theorem obsl_lyap_gain (A W W' Q : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hWs : Wᵀ = W) (hu : IsUnit W.det) (h : Aᵀ * W + W * A + W' = Cᵀ * C - Q) :
    (A - W⁻¹ * Cᵀ * C)ᵀ * W + W * (A - W⁻¹ * Cᵀ * C) + W' = -(Cᵀ * C + Q) := by
  have hWL : W * (W⁻¹ * Cᵀ) = Cᵀ := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hLW : (W⁻¹ * Cᵀ)ᵀ * W = C := by
    rw [transpose_mul, transpose_transpose, transpose_nonsing_inv, hWs, Matrix.mul_assoc,
      nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Cᵀ, hLW,
    ← Matrix.mul_assoc W, hWL]
  calc Aᵀ * W - Cᵀ * C + (W * A - Cᵀ * C) + W' = (Aᵀ * W + W * A + W') - Cᵀ * C - Cᵀ * C := by
        abel
    _ = -(Cᵀ * C + Q) := by rw [h]; abel

/-- Helper (l18:thm:ltv): derivative of `x(t)ᵀP(t)x(t)` along `ẋ = Fx` (within a set). -/
theorem obsl_quad_hasDerivWithinAt {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' F : Matrix (Fin n) (Fin n) ℝ} {x : ℝ → Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hP : HasDerivWithinAt P P' s t) (hx : HasDerivWithinAt x (F *ᵥ x t) s t) :
    HasDerivWithinAt (fun u => x u ⬝ᵥ (P u *ᵥ x u))
      (x t ⬝ᵥ ((Fᵀ * P t + P t * F + P') *ᵥ x t)) s t := by
  have hPx := hasDerivWithinAt_mulVec hP hx
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivWithinAt_pi.1 hx i).mul (hasDerivWithinAt_pi.1 hPx i)
  convert h using 1
  · funext u
    simp [dotProduct]
  · rw [Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, dotProduct_add, Matrix.dotProduct_mulVec (x t) Fᵀ, Matrix.vecMul_transpose]
    simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

/-- Helper (l18:thm:ltv): `W - ηI ≥ 0` gives `η‖x‖₂² ≤ xᵀWx`. -/
theorem obsl_quad_lower {W : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (h : (W - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (x : Fin n → ℝ) :
    η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x) := by
  have := (posSemidef_iff_dotProduct_mulVec.1 h).2 x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

/-- Helper (l18:thm:ltv): `ρI - W ≥ 0` gives `xᵀWx ≤ ρ‖x‖₂²`. -/
theorem obsl_quad_upper {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}
    (h : (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - W).PosSemidef) (x : Fin n → ℝ) :
    x ⬝ᵥ (W *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := by
  have := (posSemidef_iff_dotProduct_mulVec.1 h).2 x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

/-- Helper (l18:thm:ltv): `vᵀXᵀXv = ‖Xv‖₂²`. -/
theorem obsl_quad_gram {k : ℕ} (X : Matrix (Fin k) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Xᵀ * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `l18:thm:ltv` Let the plant run from `t₀`, `Φ` the state transition matrix of `ẋ = A(t)x`,
`T > 0`, and for `t ≥ t₀ + T` let `W̄_o(t) = ∫_{t-T}^t Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, which equals
`Φ(t - T, t)ᵀW_o(t - T, t)Φ(t - T, t)`. Then `W̄_o(t)` is symmetric, positive definite iff the
system is observable on `[t - T, t]`, and `AᵀW̄_o + W̄_oA + (d/dt)W̄_o = CᵀC - E`, with
`E(t) = Φ(t - T, t)ᵀC(t - T)ᵀC(t - T)Φ(t - T, t) ≥ 0`. If moreover `ηI ≤ W̄_o(t) ≤ ρI` for all
`t ≥ t₀ + T`, the gain `L(t) = W̄_o(t)⁻¹C(t)ᵀ` (`t ≥ t₀ + T`) makes `ė = (A(t) - L(t)C(t))e`
uniformly stable, `‖e(t)‖₂ ≤ √(ρ/η)‖e(t₁)‖₂` for all `t ≥ t₁ ≥ t₀ + T`, and
`V(t, e) = eᵀW̄_o(t)e` is nonincreasing along every error trajectory.
DECISION: `A`, `C` are continuous on `ℝ` (§18.5.1, "with `A(·)`, `B(·)`, `C(·)` continuous"; Ch.
17's
§17.6.1 also assumed boundedness, this section does not, and its example has an unbounded `C`);
`W̄_o` is the approved `obsSlidingGramian`, `W_o(t - T, t)` the approved `ltvObsGramian`, observable
on `[t - T, t]` the approved `LTVObservableOn`; the derivative is a matrix derivative in the local
`linftyOp` norm (approved `conv-ltv-coefficients`); `η > 0` (positive definite) and the sandwich is
`PosSemidef` of the differences (as `IsUniformlyControllable`); error trajectories are solutions on
`[t₁, ∞)`, `t₁ ≥ t₀ + T` (approved `IsLTVSolutionOn`; "any gain on `[t₀, t₀ + T)`" plays no role);
"uniformly stable" is the displayed bound (as in Ch. 17). -/
theorem obsSlidingGramian_observer_gain (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (hA : Continuous A) (hC : Continuous C)
    (t₀ T : ℝ) (hT : 0 < T) :
    let W := obsSlidingGramian A C T
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun t => (stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t
    (∀ t, t₀ + T ≤ t →
      W t = (stm A (t - T) t)ᵀ * ltvObsGramian A C (t - T) t * stm A (t - T) t ∧
      (W t)ᵀ = W t ∧ ((W t).PosDef ↔ LTVObservableOn A C (t - T) t) ∧
      (∃ W' : Matrix (Fin n) (Fin n) ℝ, HasDerivAt W W' t ∧
        (A t)ᵀ * W t + W t * A t + W' = (C t)ᵀ * C t - E t) ∧
      (E t).PosSemidef) ∧
    ∀ η ρ : ℝ, 0 < η → (∀ t, t₀ + T ≤ t →
        (W t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
          (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - W t).PosSemidef) →
      let L : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t => (W t)⁻¹ * (C t)ᵀ
      ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
        IsLTVSolutionOn (Set.Ici t₁) (fun t => A t - L t * C t) e →
        (∀ t, t₁ ≤ t →
          Real.sqrt (e t ⬝ᵥ e t) ≤ Real.sqrt (ρ / η) * Real.sqrt (e t₁ ⬝ᵥ e t₁)) ∧
        AntitoneOn (fun t => e t ⬝ᵥ (W t *ᵥ e t)) (Set.Ici t₁) := by
  intro W E
  set W' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => (C t)ᵀ * C t - E t - (A t)ᵀ * W t - W t * A t with hW'd
  have hW' : ∀ t, HasDerivAt W (W' t) t := fun t => obsl_hasDerivAt hA hC T t
  have hLy : ∀ t, (A t)ᵀ * W t + W t * A t + W' t = (C t)ᵀ * C t - E t := fun t => by
    simp only [hW'd]
    abel
  have hsym : ∀ t, (W t)ᵀ = W t := fun t => obsl_W_symm A C T t
  have hEq : ∀ t, E t = (C (t - T) * stm A (t - T) t)ᵀ * (C (t - T) * stm A (t - T) t) :=
    fun t => by simp only [E, transpose_mul, Matrix.mul_assoc]
  refine ⟨fun t ht => ⟨obsl_W_eq hA hC T t, hsym t, ?_, ⟨W' t, hW' t, hLy t⟩, ?_⟩, ?_⟩
  · -- positive definite iff observable
    have hP0 : (stm A (t - T) t).det ≠ 0 := by
      have h1 : stm A (t - T) t * stm A t (t - T) = 1 := by
        rw [← obsl_stm_split hA, stm_self]
      have h2 := congrArg Matrix.det h1
      rw [det_mul, det_one] at h2
      exact left_ne_zero_of_mul_eq_one h2
    rw [(obsl_W_psd hA hC hT.le t).posDef_iff_det_ne_zero,
      ltvObservableOn_iff_ltvObsGramian A C (by linarith)
        (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn)
        (isPiecewiseContinuousOn_of_continuousOn hC.continuousOn),
      isUnit_iff_ne_zero, obsl_W_eq hA hC, det_mul, det_mul, det_transpose]
    constructor
    · intro h
      exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
    · intro h
      exact mul_ne_zero (mul_ne_zero hP0 h) hP0
  · rw [hEq t]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (C (t - T) * stm A (t - T) t)
  · intro η ρ hη hsand L t₁ ht₁ e he
    have hge : ∀ t, t₁ ≤ t → t₀ + T ≤ t := fun t ht => ht₁.trans ht
    have hlow : ∀ t, t₁ ≤ t → ∀ x, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W t *ᵥ x) := fun t ht =>
      obsl_quad_lower (hsand t (hge t ht)).1
    have hup : ∀ t, t₁ ≤ t → ∀ x, x ⬝ᵥ (W t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := fun t ht =>
      obsl_quad_upper (hsand t (hge t ht)).2
    have hunit : ∀ t, t₁ ≤ t → IsUnit (W t).det := by
      intro t ht
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro x y hxy
      have h0 : W t *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
      have h1 := hlow t ht (x - y)
      rw [h0, dotProduct_zero] at h1
      have h2 := dotProduct_self_nonneg' (x - y)
      have h3 : (x - y) ⬝ᵥ (x - y) = 0 := by nlinarith
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
    have hneg : ∀ t, 0 ≤ e t ⬝ᵥ (((C t)ᵀ * C t + E t) *ᵥ e t) := fun t => by
      rw [add_mulVec, dotProduct_add, obsl_quad_gram, hEq t, obsl_quad_gram]
      exact add_nonneg (dotProduct_self_nonneg' _) (dotProduct_self_nonneg' _)
    have hdV : ∀ t, t₁ ≤ t →
        HasDerivWithinAt e ((fun t => A t - L t * C t) t *ᵥ e t) (Set.Ici t₁) t →
        HasDerivWithinAt (fun s => e s ⬝ᵥ (W s *ᵥ e s))
          (-(e t ⬝ᵥ (((C t)ᵀ * C t + E t) *ᵥ e t))) (Set.Ici t₁) t := by
      intro t ht hx
      convert obsl_quad_hasDerivWithinAt (hW' t).hasDerivWithinAt hx using 1
      rw [obsl_lyap_gain (A t) (W t) (W' t) (E t) (C t) (hsym t) (hunit t ht) (hLy t),
        neg_mulVec, dotProduct_neg]
    have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW' t).continuousAt
    have hVc : ContinuousOn (fun s => e s ⬝ᵥ (W s *ᵥ e s)) (Set.Ici t₁) := by
      have h1 := continuousOn_sq_mulVec hWc.continuousOn he.1
      simp only [dotProduct]
      exact continuousOn_finsetSum _ fun i _ => (continuousOn_pi.1 he.1 i).mul
        (continuousOn_pi.1 h1 i)
    obtain ⟨-, S, hS, hd⟩ := he
    have hanti : AntitoneOn (fun t => e t ⬝ᵥ (W t *ᵥ e t)) (Set.Ici t₁) := by
      intro a ha b _ hab
      refine le_of_hasDerivAt_nonpos_off_finset
        (g' := fun x => -(e x ⬝ᵥ (((C x)ᵀ * C x + E x) *ᵥ e x))) (hS a b).toFinset hab
        (hVc.mono fun x hx => le_trans ha hx.1) fun x hx hxS => ?_
      have hxS' : x ∉ S := fun h => hxS ((hS a b).mem_toFinset.2 ⟨h, hx.1.le, hx.2.le⟩)
      have hx1 : t₁ ≤ x := le_trans ha hx.1.le
      have hN : Set.Ici t₁ ∈ 𝓝 x := Ici_mem_nhds (lt_of_le_of_lt ha hx.1)
      exact ⟨(hdV x hx1 (hd x hx1 hxS')).hasDerivAt hN, neg_nonpos.2 (hneg x)⟩
    refine ⟨fun t ht => ?_, hanti⟩
    have hV := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    have h1 := hlow t ht (e t)
    have h2 := hup t₁ le_rfl (e t₁)
    have h3 : e t ⬝ᵥ e t ≤ ρ / η * (e t₁ ⬝ᵥ e t₁) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      simp only at hV
      linarith
    rw [← Real.sqrt_mul' _ (dotProduct_self_nonneg' _)]
    exact Real.sqrt_le_sqrt h3

/-- Helper (l18:cor:rate):
`(d/dt)W̄_{o,γ} = CᵀC - e^{-2γT}E - AᵀW̄_{o,γ} - W̄_{o,γ}A - 2γW̄_{o,γ}`. -/
theorem obsw_hasDerivAt {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) (T γ t : ℝ) :
    HasDerivAt (weightedObsSlidingGramian A C T γ)
      ((C t)ᵀ * C t - Real.exp (-2 * γ * T) •
          ((stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t) -
        (A t)ᵀ * weightedObsSlidingGramian A C T γ t -
        weightedObsSlidingGramian A C T γ t * A t -
        (2 * γ) • weightedObsSlidingGramian A C T γ t) t := by
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  set X : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stm A τ 0 with hXd
  set Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => stm A 0 s with hYd
  have hXc : Continuous X := obsl_continuous_stm hA 0
  have hsplit : ∀ τ s, stm A τ s = X τ * Y s := fun τ s => obsl_stm_split hA τ 0 s
  set h : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun τ => Real.exp (2 * γ * τ) • ((X τ)ᵀ * (C τ)ᵀ * C τ * X τ) with hhd
  have hhc : Continuous h := (by fun_prop : Continuous fun τ => Real.exp (2 * γ * τ)).smul
    (((hXc.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hXc)
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => Matrix.of fun i j => ∫ τ in (s - T)..s, h τ i j with hGd
  have hWeq : weightedObsSlidingGramian A C T γ =
      fun s => Real.exp (-2 * γ * s) • ((Y s)ᵀ * G s * Y s) := by
    funext s
    rw [hGd, ← intervalIntegral_conj _ _ _ hhc]
    ext i j
    simp only [weightedObsSlidingGramian, Matrix.smul_apply, of_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have he : Real.exp (2 * γ * (τ - s)) = Real.exp (-2 * γ * s) * Real.exp (2 * γ * τ) := by
      rw [← Real.exp_add]; ring_nf
    simp only [hhd, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hsplit τ s,
      transpose_mul, Matrix.mul_assoc, he]
    ring
  have hG : HasDerivAt G (h t - h (t - T)) t := by
    have hent : ∀ i j, HasDerivAt (fun s => G s i j) ((h t - h (t - T)) i j) t := by
      intro i j
      have hg : Continuous fun τ => h τ i j := hhc.matrix_elem i j
      have hF : ∀ s, HasDerivAt (fun u => ∫ τ in (0)..u, h τ i j) (h s i j) s := fun s =>
        (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
      have heq : (fun s => G s i j) =
          fun s => (∫ τ in (0)..s, h τ i j) - ∫ τ in (0)..(s - T), h τ i j := by
        funext s
        simp only [hGd, of_apply]
        rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)]
      rw [heq, Matrix.sub_apply]
      exact (hF t).sub (HasDerivAt.comp_sub_const t T (hF (t - T)))
    exact hasDerivWithinAt_univ.1
      (hasDerivWithinAt_matrix_of_entries fun i j => (hent i j).hasDerivWithinAt)
  have hY : HasDerivAt Y (-(Y t * A t)) t :=
    hasDerivWithinAt_univ.1 ((stm_snd Set.ordConnected_univ hpc (Set.mem_univ 0)).2 t
      (Set.mem_univ t) hA.continuousWithinAt)
  have hYT : HasDerivAt (fun s => (Y s)ᵀ) ((-(Y t * A t))ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t hY
  have hprod := (hYT.mul hG).mul hY
  have hexp : HasDerivAt (fun s => Real.exp (-2 * γ * s)) (Real.exp (-2 * γ * t) * (-2 * γ)) t :=
    by simpa using ((hasDerivAt_id t).const_mul (-2 * γ)).exp
  have htot := hexp.smul hprod
  have h1 : X t * Y t = 1 := by rw [← hsplit, stm_self]
  have hh1 : Real.exp (-2 * γ * t) • ((Y t)ᵀ * h t * Y t) = (C t)ᵀ * C t := by
    calc Real.exp (-2 * γ * t) • ((Y t)ᵀ * h t * Y t) =
        (Real.exp (-2 * γ * t) * Real.exp (2 * γ * t)) •
          ((X t * Y t)ᵀ * (C t)ᵀ * C t * (X t * Y t)) := by
          simp only [hhd, Matrix.mul_smul, Matrix.smul_mul, smul_smul, transpose_mul,
            Matrix.mul_assoc]
      _ = _ := by
          rw [h1, transpose_one, Matrix.one_mul, Matrix.mul_one, ← Real.exp_add]
          simp
  have hh2 : Real.exp (-2 * γ * t) • ((Y t)ᵀ * h (t - T) * Y t) = Real.exp (-2 * γ * T) •
      ((stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t) := by
    rw [hsplit (t - T) t]
    simp only [hhd, Matrix.mul_smul, Matrix.smul_mul, smul_smul, transpose_mul,
      Matrix.mul_assoc]
    congr 1
    rw [← Real.exp_add]
    ring_nf
  rw [hWeq]
  refine HasDerivAt.congr_deriv htot ?_
  simp only [Pi.mul_apply]
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, smul_add, smul_add, smul_sub, hh1, hh2,
    transpose_neg, transpose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, neg_mul, mul_neg]
  module

/-- Helper (l18:cor:rate): `W̄_{o,γ}(t)` is symmetric. -/
theorem obsw_W_symm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (T γ t : ℝ) :
    (weightedObsSlidingGramian A C T γ t)ᵀ = weightedObsSlidingGramian A C T γ t := by
  ext i j
  simp only [weightedObsSlidingGramian, transpose_apply, of_apply]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have h : ((stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t)ᵀ =
      (stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [show ((stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t) j i =
    ((stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t)ᵀ i j from rfl, h]

/-- Helper (l18:cor:rate): the quadratic form of an entrywise interval integral. -/
theorem obsw_quad {f : ℝ → Matrix (Fin n) (Fin n) ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.of (fun i j => ∫ τ in a..b, f τ i j) *ᵥ x) = ∫ τ in a..b, x ⬝ᵥ (f τ *ᵥ x) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact dotProduct_mulVec_integral
    (fun i j => (hf.matrix_elem i j).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) x

/-- Helper (l18:cor:rate): `e^{-2γT}xᵀW̄_ox ≤ xᵀW̄_{o,γ}x ≤ xᵀW̄_ox` for `T, γ ≥ 0`. -/
theorem obsw_quad_bounds {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ → Matrix (Fin p) (Fin n) ℝ}
    (hA : Continuous A) (hC : Continuous C) {T γ : ℝ} (hT : 0 ≤ T) (hγ : 0 ≤ γ) (t : ℝ)
    (x : Fin n → ℝ) :
    Real.exp (-2 * γ * T) * (x ⬝ᵥ (obsSlidingGramian A C T t *ᵥ x)) ≤
        x ⬝ᵥ (weightedObsSlidingGramian A C T γ t *ᵥ x) ∧
      x ⬝ᵥ (weightedObsSlidingGramian A C T γ t *ᵥ x) ≤
        x ⬝ᵥ (obsSlidingGramian A C T t *ᵥ x) := by
  set M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun τ => (stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t with hMd
  have hS := obsl_continuous_stm hA t
  have hMc : Continuous M :=
    ((hS.matrix_transpose.matrix_mul hC.matrix_transpose).matrix_mul hC).matrix_mul hS
  have hwc : Continuous fun τ => Real.exp (2 * γ * (τ - t)) • M τ :=
    (by fun_prop : Continuous fun τ => Real.exp (2 * γ * (τ - t))).smul hMc
  have hab : t - T ≤ t := by linarith
  have hq : ∀ τ, 0 ≤ x ⬝ᵥ (M τ *ᵥ x) := fun τ => by
    have : M τ = (C τ * stm A τ t)ᵀ * (C τ * stm A τ t) := by
      simp only [hMd, transpose_mul, Matrix.mul_assoc]
    rw [this, obsl_quad_gram]
    exact dotProduct_self_nonneg' _
  have h1 : x ⬝ᵥ (obsSlidingGramian A C T t *ᵥ x) = ∫ τ in (t - T)..t, x ⬝ᵥ (M τ *ᵥ x) :=
    obsw_quad hMc hab x
  have h2 : x ⬝ᵥ (weightedObsSlidingGramian A C T γ t *ᵥ x) =
      ∫ τ in (t - T)..t, Real.exp (2 * γ * (τ - t)) * (x ⬝ᵥ (M τ *ᵥ x)) := by
    have hWd : weightedObsSlidingGramian A C T γ t =
        Matrix.of fun i j => ∫ τ in (t - T)..t, (Real.exp (2 * γ * (τ - t)) • M τ) i j := by
      ext i j
      simp only [weightedObsSlidingGramian, of_apply, Matrix.smul_apply, smul_eq_mul, hMd]
    rw [hWd, obsw_quad hwc hab x]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hqc : Continuous fun τ => x ⬝ᵥ (M τ *ᵥ x) := by fun_prop
  rw [h1, h2]
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab ((continuous_const.mul hqc).intervalIntegrable _ _)
      (((by fun_prop : Continuous fun τ => Real.exp (2 * γ * (τ - t))).mul hqc).intervalIntegrable
        _ _) fun τ hτ => mul_le_mul_of_nonneg_right ?_ (hq τ)
    exact Real.exp_le_exp.2 (by nlinarith [hτ.1])
  · refine intervalIntegral.integral_mono_on hab
      (((by fun_prop : Continuous fun τ => Real.exp (2 * γ * (τ - t))).mul hqc).intervalIntegrable
        _ _) (hqc.intervalIntegrable _ _) fun τ hτ => ?_
    have : Real.exp (2 * γ * (τ - t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.2])
    nlinarith [hq τ]

/-- `l18:cor:rate` Under the hypotheses of l18:thm:ltv, let `γ > 0`,
`W̄_{o,γ}(t) = ∫_{t-T}^t e^{2γ(τ - t)}Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ` and
`L_γ(t) = W̄_{o,γ}(t)⁻¹C(t)ᵀ` (`t ≥ t₀ + T`). Then the error of the observer with gain `L_γ`
satisfies `‖e(t)‖₂ ≤ e^{γT}√(ρ/η)e^{-γ(t - t₁)}‖e(t₁)‖₂` for all `t ≥ t₁ ≥ t₀ + T`, so the error
dynamics are uniformly exponentially stable with rate `γ`.
DECISION: as l18:thm:ltv (the sandwich on the unweighted `W̄_o`); `W̄_{o,γ}` is the approved
`weightedObsSlidingGramian`; "uniformly exponentially stable with rate `γ`" is the displayed bound
(as in Ch. 17). -/
theorem weightedObsSlidingGramian_observer_gain (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (hA : Continuous A) (hC : Continuous C)
    (t₀ T : ℝ) (hT : 0 < T) (η ρ : ℝ) (hη : 0 < η)
    (hW : ∀ t, t₀ + T ≤ t →
      (obsSlidingGramian A C T t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - obsSlidingGramian A C T t).PosSemidef)
    (γ : ℝ) (hγ : 0 < γ) :
    let L : ℝ → Matrix (Fin n) (Fin p) ℝ :=
      fun t => (weightedObsSlidingGramian A C T γ t)⁻¹ * (C t)ᵀ
    ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₁) (fun t => A t - L t * C t) e →
      ∀ t, t₁ ≤ t → Real.sqrt (e t ⬝ᵥ e t) ≤
        Real.exp (γ * T) * Real.sqrt (ρ / η) * Real.exp (-γ * (t - t₁)) *
          Real.sqrt (e t₁ ⬝ᵥ e t₁) := by
  intro L t₁ ht₁ e he
  set W := weightedObsSlidingGramian A C T γ with hWd
  set c := Real.exp (-2 * γ * T) with hcd
  have hc : 0 < c := Real.exp_pos _
  set E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => (stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t with hEd
  set W' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => (C t)ᵀ * C t - c • E t - (A t)ᵀ * W t - W t * A t - (2 * γ) • W t with hW'd
  have hW' : ∀ t, HasDerivAt W (W' t) t := fun t => obsw_hasDerivAt hA hC T γ t
  have hLy : ∀ t, (A t)ᵀ * W t + W t * A t + W' t =
      (C t)ᵀ * C t - ((2 * γ) • W t + c • E t) := fun t => by
    simp only [hW'd]
    abel
  have hge : ∀ t, t₁ ≤ t → t₀ + T ≤ t := fun t ht => ht₁.trans ht
  have hlow : ∀ t, t₁ ≤ t → ∀ x, c * η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W t *ᵥ x) := fun t ht x => by
    have h1 := obsl_quad_lower (hW t (hge t ht)).1 x
    have h2 := (obsw_quad_bounds hA hC hT.le hγ.le t x).1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans h2
  have hup : ∀ t, t₁ ≤ t → ∀ x, x ⬝ᵥ (W t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) := fun t ht x =>
    (obsw_quad_bounds hA hC hT.le hγ.le t x).2.trans (obsl_quad_upper (hW t (hge t ht)).2 x)
  have hunit : ∀ t, t₁ ≤ t → IsUnit (W t).det := by
    intro t ht
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : W t *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have h1 := hlow t ht (x - y)
    rw [h0, dotProduct_zero] at h1
    have h2 := dotProduct_self_nonneg' (x - y)
    have h3 : (x - y) ⬝ᵥ (x - y) = 0 := by nlinarith [mul_pos hc hη]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)
  have hEq : ∀ t, E t = (C (t - T) * stm A (t - T) t)ᵀ * (C (t - T) * stm A (t - T) t) :=
    fun t => by simp only [hEd, transpose_mul, Matrix.mul_assoc]
  have hneg : ∀ t, 2 * γ * (e t ⬝ᵥ (W t *ᵥ e t)) ≤
      e t ⬝ᵥ (((C t)ᵀ * C t + ((2 * γ) • W t + c • E t)) *ᵥ e t) := fun t => by
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, smul_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, obsl_quad_gram, hEq t,
      obsl_quad_gram]
    nlinarith [dotProduct_self_nonneg' (C t *ᵥ e t),
      dotProduct_self_nonneg' ((C (t - T) * stm A (t - T) t) *ᵥ e t)]
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW' t).continuousAt
  have hVc : ContinuousOn (fun s => e s ⬝ᵥ (W s *ᵥ e s)) (Set.Ici t₁) := by
    have h1 := continuousOn_sq_mulVec hWc.continuousOn he.1
    simp only [dotProduct]
    exact continuousOn_finsetSum _ fun i _ => (continuousOn_pi.1 he.1 i).mul
      (continuousOn_pi.1 h1 i)
  obtain ⟨-, S, hS, hd⟩ := he
  have hdec := le_exp_mul_of_deriv_le_off (k := 2 * γ)
    (w' := fun t => -(e t ⬝ᵥ (((C t)ᵀ * C t + ((2 * γ) • W t + c • E t)) *ᵥ e t))) hS hVc
    (fun t ht hts => by
      convert obsl_quad_hasDerivWithinAt (hW' t).hasDerivWithinAt (hd t ht hts) using 1
      rw [obsl_lyap_gain (A t) (W t) (W' t) _ (C t) (obsw_W_symm A C T γ t) (hunit t ht)
        (hLy t), neg_mulVec, dotProduct_neg])
    (fun t _ _ => by linarith [hneg t])
  intro t ht
  have hV := hdec t ht
  have h1 := hlow t ht (e t)
  have h2 := hup t₁ le_rfl (e t₁)
  have he1 := dotProduct_self_nonneg' (e t₁)
  have hd' := Real.exp_pos (-(2 * γ) * (t - t₁))
  have hkey : e t ⬝ᵥ e t ≤
      Real.exp (2 * γ * T) * (ρ / η) * Real.exp (-(2 * γ) * (t - t₁)) * (e t₁ ⬝ᵥ e t₁) := by
    have hcc : Real.exp (2 * γ * T) * c = 1 := by
      rw [hcd, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h3 : c * η * (e t ⬝ᵥ e t) ≤ Real.exp (-(2 * γ) * (t - t₁)) * (ρ * (e t₁ ⬝ᵥ e t₁)) :=
      h1.trans (hV.trans (mul_le_mul_of_nonneg_left h2 hd'.le))
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (2 * γ * T)).le
    rw [show Real.exp (2 * γ * T) * (ρ / η) * Real.exp (-(2 * γ) * (t - t₁)) *
        (e t₁ ⬝ᵥ e t₁) = Real.exp (2 * γ * T) * (Real.exp (-(2 * γ) * (t - t₁)) *
          (ρ * (e t₁ ⬝ᵥ e t₁))) / η by ring, le_div_iff₀ hη]
    calc e t ⬝ᵥ e t * η = Real.exp (2 * γ * T) * (c * η * (e t ⬝ᵥ e t)) := by
          rw [← mul_assoc, ← mul_assoc, hcc]; ring
      _ ≤ _ := h4
  have hsq : ∀ a : ℝ, Real.sqrt (Real.exp (2 * a)) = Real.exp a := fun a => by
    rw [show 2 * a = a + a by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos a).le]
  calc Real.sqrt (e t ⬝ᵥ e t) ≤ Real.sqrt
        (Real.exp (2 * γ * T) * (ρ / η) * Real.exp (-(2 * γ) * (t - t₁)) * (e t₁ ⬝ᵥ e t₁)) :=
        Real.sqrt_le_sqrt hkey
    _ = _ := by
        rw [Real.sqrt_mul' _ he1, Real.sqrt_mul' _ hd'.le,
          Real.sqrt_mul (Real.exp_pos _).le, show 2 * γ * T = 2 * (γ * T) by ring,
          show -(2 * γ) * (t - t₁) = 2 * (-γ * (t - t₁)) by ring, hsq, hsq]

/-- `l18:def:dt` For `x(k + 1) = Ax(k) + Bu(k)`, `y(k) = Cx(k)` and `L ∈ ℝ^{n×p}`: (i) the
prediction observer `x̂(k + 1) = Ax̂(k) + Bu(k) + L(y(k) - Cx̂(k))`; (ii) the current observer
`x̄(k + 1) = Ax̂(k) + Bu(k)`, `x̂(k + 1) = x̄(k + 1) + L(y(k + 1) - Cx̄(k + 1))`, `x̄(k + 1)` the
one-step prediction and `x̂(k + 1)` its correction by the newest measurement.
DECISION: the definition (a naming) is given content by writing each observer's update as a linear
map of `(x̂(k), u(k), y)`: `(A - LC)x̂ + Bu + Ly(k)` and `(A - LCA)x̂ + (B - LCB)u + Ly(k + 1)`. -/
theorem dt_observer_updates (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (xh : Fin n → ℝ) (u : Fin m → ℝ) (y : Fin p → ℝ),
      A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh) = (A - L * C) *ᵥ xh + B *ᵥ u + L *ᵥ y) ∧
    ∀ (xh : Fin n → ℝ) (u : Fin m → ℝ) (y' : Fin p → ℝ),
      (A *ᵥ xh + B *ᵥ u) + L *ᵥ (y' - C *ᵥ (A *ᵥ xh + B *ᵥ u)) =
        (A - L * C * A) *ᵥ xh + (B - L * C * B) *ᵥ u + L *ᵥ y' := by
  refine ⟨fun xh u y => ?_, fun xh u y' => ?_⟩
  · simp only [mulVec_sub, sub_mulVec, ← mulVec_mulVec]; abel
  · simp only [mulVec_sub, sub_mulVec, mulVec_add, ← mulVec_mulVec]; abel

/-- `l18:pro:dterror` With `e(k) = x̂(k) - x(k)`, the prediction observer has
`e(k + 1) = (A - LC)e(k)` and the current observer `e(k + 1) = (I - LC)Ae(k) = (A - LCA)e(k)`. In
both cases the error is independent of `u` and `x`, and `e(k) → 0` for all `e(0)` iff the error
matrix has all its eigenvalues in the open unit disk.
DECISION: plant and observer sequences are indexed by `ℕ`; "for all `e(0)`" is every sequence
obeying the error recursion; "eigenvalues in the open unit disk" is the approved `IsSchur`. -/
theorem dt_observer_error_dynamics (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) →
      (∀ k, xh (k + 1) = A *ᵥ xh k + B *ᵥ u k + L *ᵥ (C *ᵥ x k - C *ᵥ xh k)) →
      ∀ k, xh (k + 1) - x (k + 1) = (A - L * C) *ᵥ (xh k - x k)) ∧
    (∀ (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) →
      (∀ k, xh (k + 1) = (A *ᵥ xh k + B *ᵥ u k) +
        L *ᵥ (C *ᵥ x (k + 1) - C *ᵥ (A *ᵥ xh k + B *ᵥ u k))) →
      ∀ k, xh (k + 1) - x (k + 1) = ((1 - L * C) * A) *ᵥ (xh k - x k) ∧
        xh (k + 1) - x (k + 1) = (A - L * C * A) *ᵥ (xh k - x k)) ∧
    (1 - L * C) * A = A - L * C * A ∧
    ((∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C) *ᵥ e k) → Tendsto e atTop (𝓝 0)) ↔
      IsSchur (A - L * C)) ∧
    ((∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C * A) *ᵥ e k) →
        Tendsto e atTop (𝓝 0)) ↔ IsSchur (A - L * C * A)) := by
  refine ⟨fun u x xh hx hxh k => ?_, fun u x xh hx hxh k => ?_, ?_,
    tendsto_of_rec_iff_isSchur _, tendsto_of_rec_iff_isSchur _⟩
  · rw [hxh, hx]
    simp only [mulVec_sub, sub_mulVec, ← mulVec_mulVec]; abel
  · have h1 : (1 - L * C) * A = A - L * C * A := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    rw [h1]
    refine ⟨?_, ?_⟩ <;>
    · rw [hxh, hx]
      simp only [mulVec_sub, sub_mulVec, mulVec_add, ← mulVec_mulVec]; abel
  · rw [Matrix.sub_mul, Matrix.one_mul]

/-- Helper (l18:pro:deadbeat): `A - (-Kᵀ)C = (Aᵀ + CᵀK)ᵀ`. -/
theorem obsd_dual (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (K : Matrix (Fin p) (Fin n) ℝ) : A - (-Kᵀ) * C = (Aᵀ + Cᵀ * K)ᵀ := by
  rw [transpose_add, transpose_transpose, transpose_mul, transpose_transpose, Matrix.neg_mul,
    sub_neg_eq_add]

/-- `l18:pro:deadbeat` If the prediction observer's gain makes `A - LC` nilpotent, then `e(k) = 0`
for every `k ≥ n` and every `e(0)`: the estimate is exact after `n` steps. Such a gain exists iff
every unobservable mode of `(A, C)` is zero, in particular whenever `(A, C)` is observable.
DECISION: an unobservable mode is an `s ∈ ℂ` where `rank [sI - A; C] < n` (approved
`pbh-matrix-obs`); discrete-time observable is `rank 𝒪(A, C) = n`; errors are sequences obeying
`e(k + 1) = (A - LC)e(k)`. -/
theorem deadbeat_observer (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C) →
      ∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C) *ᵥ e k) → ∀ k, n ≤ k → e k = 0) ∧
    ((∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C)) ↔
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n →
        s = 0) ∧
    ((obsMatrix A C).rank = n → ∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C)) := by
  have hnil : ∀ F : Matrix (Fin n) (Fin n) ℝ,
      IsNilpotent F ↔ ∀ μ ∈ spectrum ℂ (toℂ F), μ = 0 := fun F => by
    simpa using isNilpotent_iff_spectrum_zero F (0 : Matrix (Fin n) (Fin 0) ℝ) 0
  have hrk : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank ≤ n :=
    fun s => (rank_le_card_width _).trans_eq (Fintype.card_fin n)
  have hU := unobservable_modes_iff_pbh_rank A C (fun μ => μ = 0)
    fun k hk hk0 hkn P hP s => (obsv_modes A C k hk hk0 hkn P hP).2.1 s
  have hiff : (∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n → s = 0) ↔
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
        ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (obsMatrix A C).rank n)
          (idxSet (obsMatrix A C).rank n) (P⁻¹ * A * P))), μ = 0 := by
    rw [hU]
    constructor
    · intro H s hs
      by_contra hne
      exact hs (H s (lt_of_le_of_ne (hrk s) hne))
    · intro H s hs
      by_contra hne
      have := H s hne
      omega
  obtain ⟨hdec, -⟩ := observer_detectable_decomposition A C
  refine ⟨fun L hL e he k hk => ?_, ?_, fun hr => ?_⟩
  · have hn : (A - L * C) ^ n = 0 := by
      have := Matrix.aeval_self_charpoly (A - L * C)
      rwa [(isNilpotent_iff_charpoly_eq_X_pow _).1 hL, map_pow, aeval_X] at this
    have hpow : ∀ j, e j = (A - L * C) ^ j *ᵥ e 0 := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_mulVec]
      | succ j ih => rw [he, ih, pow_succ', ← mulVec_mulVec]
    rw [hpow, ← Nat.add_sub_cancel' hk, pow_add, hn, Matrix.zero_mul, zero_mulVec]
  · rw [hiff]
    constructor
    · rintro ⟨L, hL⟩ P hP μ hμ
      exact (hnil _).1 hL μ ((hdec P hP).2.2 L hμ)
    · intro H
      obtain ⟨P, hP⟩ := exists_isObsvBasis A C
      obtain ⟨hsp, hplace, -⟩ := hdec P hP
      obtain ⟨L, hcp⟩ := hplace (fun _ => (0 : ℂ)) (by simp [IsConjClosed])
      refine ⟨L, (hnil _).2 fun μ hμ => ?_⟩
      rw [hsp L] at hμ
      rcases hμ with hμ | hμ
      · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp] at hμ
        simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff'] at hμ
        exact hμ.1
      · exact H P hP μ hμ
  · obtain ⟨K, hK⟩ := (deadbeat Aᵀ Cᵀ).2 (by rw [← obsMatrix_transpose, rank_transpose]; exact hr)
    refine ⟨-Kᵀ, ?_⟩
    rw [obsd_dual, Matrix.isNilpotent_transpose_iff]
    exact hK

/-- `l18:pro:deadbeat` (part: single output) For an observable pair with `p = 1` the deadbeat gain
is
unique, `L = Aⁿ𝒪⁻¹e_n`.
DECISION: observable is `rank 𝒪(A, c) = n` (discrete time); "unique, `L = …`" is: `A - Lc` is
nilpotent iff `L` equals the formula. -/
theorem deadbeat_observer_single_output (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Matrix (Fin 1) (Fin n) ℝ)
    (hr : (obsMatrix A c).rank = n) :
    let 𝒪 := (obsMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    ∀ L : Matrix (Fin n) (Fin 1) ℝ, IsNilpotent (A - L * c) ↔ L = A ^ n * 𝒪⁻¹ * ccfB 1 := by
  intro 𝒪 L
  have hr' : (ctrbMatrix Aᵀ cᵀ).rank = n := by
    rw [← obsMatrix_transpose, rank_transpose]
    exact hr
  have h := deadbeat_single Aᵀ cᵀ hr' (-Lᵀ)
  have h𝒞 : (ctrbMatrix Aᵀ cᵀ).submatrix id (fun j : Fin n => (j, (0 : Fin 1))) = 𝒪ᵀ := by
    rw [← obsMatrix_transpose]
    rfl
  have hX : ((ccfB 1 : Matrix (Fin n) (Fin 1) ℝ)ᵀ * (𝒪ᵀ)⁻¹ * Aᵀ ^ n :
      Matrix (Fin 1) (Fin n) ℝ)ᵀ = A ^ n * 𝒪⁻¹ * ccfB 1 := by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      transpose_transpose, ← transpose_pow, transpose_transpose]
    exact (Matrix.mul_assoc _ _ _).symm
  have hL : A - L * c = (Aᵀ + cᵀ * -Lᵀ)ᵀ := by
    rw [← obsd_dual, transpose_neg, transpose_transpose, neg_neg]
  rw [hL, Matrix.isNilpotent_transpose_iff]
  refine h.trans ?_
  rw [h𝒞, neg_inj]
  constructor
  · intro h1
    calc L = Lᵀᵀ := (transpose_transpose L).symm
      _ = _ := by rw [h1]; exact hX
  · intro h1
    rw [h1, ← hX]
    exact transpose_transpose _

end LinearSystems

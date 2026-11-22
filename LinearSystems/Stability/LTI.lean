/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.SVD
import LinearSystems.Model.Linearization
import LinearSystems.Model.PhasePortrait
import LinearSystems.Stability.Lyapunov
import LinearSystems.Foundations.Spectrum

/-!
# LTI

Stability of ẋ = Ax: the eigenvalue tests and the Lyapunov equation.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 10 statements (`LinearSystemsBook/Ch10.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Helpers: solutions and stability of `ẋ = Ax` -/

/-- Helper: `t ↦ e^{At}x₀` solves `ẋ = Ax` on `[0, ∞)`. -/
lemma isODESolutionOn_expm_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) (fun t => expm A t *ᵥ x₀) :=
  fun t _ => ⟨Set.mem_univ _, (((expm_deriv A).2.2.2.2 x₀).1 t).hasDerivWithinAt⟩

/-- Helper: every solution of `ẋ = Ax` on `[0, ∞)` is `x(t) = e^{At}x(0)` for `t ≥ 0`. -/
lemma eq_expm_mulVec_of_isODESolutionOn {A : Matrix (Fin n) (Fin n) ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t = expm A t *ᵥ x 0 := by
  intro t ht
  set L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := (Matrix.mulVecLin A).toContinuousLinearMap
  have hL : ∀ s ∈ Set.Ico (0 : ℝ) t,
      LipschitzOnWith ‖L‖₊ ((fun _ (y : Fin n → ℝ) => A *ᵥ y) s) Set.univ :=
    fun _ _ => L.lipschitzWith.lipschitzOnWith
  have hxc : ContinuousOn x (Set.Icc 0 t) := fun s hs =>
    ((hx s hs.1).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hE := (expm_deriv A).2.2.2.2 (x 0)
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ y => A *ᵥ y)
    (s := fun _ => Set.univ) (g := fun s => expm A s *ᵥ x 0) hL hxc
    (fun s hs => (hx s hs.1).2.mono (Set.Ici_subset_Ici.2 hs.1)) (fun _ _ => trivial)
    (fun s _ => (hE.1 s).continuousAt.continuousWithinAt)
    (fun s _ => (hE.1 s).hasDerivWithinAt) (fun _ _ => trivial) hE.2.symm
  exact h ⟨ht, le_rfl⟩

/-- Helper: `‖c • v‖₂ = |c| ‖v‖₂` for Euclidean norms written as dot products. -/
lemma sqrt_dotProduct_smul (c : ℝ) (v : Fin n → ℝ) :
    Real.sqrt ((c • v) ⬝ᵥ (c • v)) = |c| * Real.sqrt (v ⬝ᵥ v) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Helper: the Euclidean norm `√(v ⬝ᵥ v)` is nonnegative and vanishes only at `0`. -/
lemma sqrt_dotProduct_self_pos {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < Real.sqrt (v ⬝ᵥ v) :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (dotProduct_self_nonneg_real v)
    (Ne.symm (mt dotProduct_self_eq_zero.1 hv)))

/-- Helper: if `‖e^{At}x₀‖₂ ≤ M‖x₀‖₂` for all `x₀` and `t ≥ 0`, the origin of `ẋ = Ax` is
stable. -/
lemma isLyapunovStable_linear_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) ≤
      M * Real.sqrt (x₀ ⬝ᵥ x₀)) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ := by
  intro ε hε
  have hK : 0 < |M| + 1 := by positivity
  refine ⟨ε / (|M| + 1), div_pos hε hK, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_expm_mulVec A x₀,
    by simp [expm_zero]⟩, fun x hx h0 t ht => ?_⟩⟩
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0]
  have hn := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
  calc _ ≤ M * Real.sqrt (x₀ ⬝ᵥ x₀) := hM x₀ t ht
    _ ≤ (|M| + 1) * Real.sqrt (x₀ ⬝ᵥ x₀) :=
        mul_le_mul_of_nonneg_right ((le_abs_self M).trans (by linarith)) hn
    _ < (|M| + 1) * (ε / (|M| + 1)) := mul_lt_mul_of_pos_left hx₀ hK
    _ = ε := by field_simp

/-- Helper: if `‖e^{At}x₀‖₂ ≤ Me^{-μt}‖x₀‖₂` (`μ > 0`) for all `x₀` and `t ≥ 0`, the origin of
`ẋ = Ax` is asymptotically stable. -/
lemma isAsymptoticallyStable_linear_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M μ : ℝ)
    (hμ : 0 < μ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) ≤
      M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  refine ⟨isLyapunovStable_linear_of_bound A |M| fun x₀ t ht => ?_, 1, one_pos, fun x₀ _ =>
    ⟨⟨_, isODESolutionOn_expm_mulVec A x₀, by simp [expm_zero]⟩, fun x hx h0 => ?_⟩⟩
  · have he : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hn := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
    calc _ ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := hM x₀ t ht
      _ ≤ |M| * Real.sqrt (x₀ ⬝ᵥ x₀) := by
        refine mul_le_mul_of_nonneg_right ?_ hn
        calc M * Real.exp (-μ * t) ≤ |M| * Real.exp (-μ * t) :=
              mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
          _ ≤ |M| * 1 := mul_le_mul_of_nonneg_left he (abs_nonneg M)
          _ = |M| := mul_one _
  · have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h1.const_mul M).mul_const (Real.sqrt (x₀ ⬝ᵥ x₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0]
    exact hM x₀ t ht

/-- Helper: if `‖e^{At}x₀‖₂ ≤ Me^{-μt}‖x₀‖₂` with `M ≥ 1`, `μ > 0` for all `x₀` and `t ≥ 0`, the
origin of `ẋ = Ax` is globally exponentially stable. -/
lemma isGloballyExponentiallyStable_linear_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M μ : ℝ)
    (hM1 : 1 ≤ M) (hμ : 0 < μ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) ≤
      M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ := by
  refine ⟨M, μ, hM1, hμ, fun x₀ => ⟨⟨_, isODESolutionOn_expm_mulVec A x₀, by simp [expm_zero]⟩,
    fun x hx h0 t ht => ?_⟩⟩
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0]
  exact hM x₀ t ht

/-- Helper: if `‖e^{At}v‖₂` is unbounded on `t ≥ 0` for some `v`, the origin of `ẋ = Ax` is
unstable. -/
lemma not_isLyapunovStable_linear_of_unbounded (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : ∀ C : ℝ, ∃ t, 0 ≤ t ∧ C < Real.sqrt ((expm A t *ᵥ v) ⬝ᵥ (expm A t *ᵥ v))) :
    ¬ IsLyapunovStable (fun y => A *ᵥ y) Set.univ := by
  intro hs
  obtain ⟨δ, hδ, h⟩ := hs 1 one_pos
  set r := Real.sqrt (v ⬝ᵥ v)
  have hr := Real.sqrt_nonneg (v ⬝ᵥ v)
  set c := δ / (2 * (r + 1))
  have hc : 0 < c := by positivity
  have hx₀ : Real.sqrt ((c • v) ⬝ᵥ (c • v)) < δ := by
    rw [sqrt_dotProduct_smul, abs_of_pos hc]
    calc c * r < c * (2 * (r + 1)) := mul_lt_mul_of_pos_left (by linarith) hc
      _ = δ := by
        have : r + 1 ≠ 0 := by positivity
        simp only [c]; field_simp
  obtain ⟨t, ht, hC⟩ := hv (1 / c)
  have hb := (h _ hx₀).2 _ (isODESolutionOn_expm_mulVec A (c • v)) (by simp [expm_zero]) t ht
  simp only [mulVec_smul] at hb
  rw [sqrt_dotProduct_smul, abs_of_pos hc] at hb
  have : 1 < c * Real.sqrt ((expm A t *ᵥ v) ⬝ᵥ (expm A t *ᵥ v)) := by
    rw [div_lt_iff₀ hc] at hC; linarith
  linarith

/-- Helper: if `‖e^{At}v‖₂ ↛ 0` for some `v`, the origin of `ẋ = Ax` is not asymptotically
stable. -/
lemma not_isAsymptoticallyStable_linear_of (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (hv : ¬ Tendsto (fun t => Real.sqrt ((expm A t *ᵥ v) ⬝ᵥ (expm A t *ᵥ v))) atTop (𝓝 0)) :
    ¬ IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  rintro ⟨_, δ, hδ, h⟩
  set r := Real.sqrt (v ⬝ᵥ v)
  have hr := Real.sqrt_nonneg (v ⬝ᵥ v)
  set c := δ / (2 * (r + 1))
  have hc : 0 < c := by positivity
  have hx₀ : Real.sqrt ((c • v) ⬝ᵥ (c • v)) < δ := by
    rw [sqrt_dotProduct_smul, abs_of_pos hc]
    calc c * r < c * (2 * (r + 1)) := mul_lt_mul_of_pos_left (by linarith) hc
      _ = δ := by
        have : r + 1 ≠ 0 := by positivity
        simp only [c]; field_simp
  have hb := (h _ hx₀).2 _ (isODESolutionOn_expm_mulVec A (c • v)) (by simp [expm_zero])
  simp only [mulVec_smul, sqrt_dotProduct_smul, abs_of_pos hc] at hb
  apply hv
  have := hb.const_mul c⁻¹
  simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
  exact this

/-- Helper (no book label, l10:ex:identityfails): `e^{At}` for the companion matrix
`A = [0 1; -2 -3]`. -/
lemma companion_expm (t : ℝ) :
    expm !![0, 1; -2, -3] t =
      !![2 * Real.exp (-t) - Real.exp (-2 * t), Real.exp (-t) - Real.exp (-2 * t);
        -2 * Real.exp (-t) + 2 * Real.exp (-2 * t), -Real.exp (-t) + 2 * Real.exp (-2 * t)] := by
  refine expm_eq_of_hasDerivAt_entries _ (fun s =>
    !![2 * Real.exp (-s) - Real.exp (-2 * s), Real.exp (-s) - Real.exp (-2 * s);
      -2 * Real.exp (-s) + 2 * Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)])
    ?_ ?_ t
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j s
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa using hasDerivAt_exp_const_mul (-1) s
    have h2 := hasDerivAt_exp_const_mul (-2) s
    fin_cases i <;> fin_cases j
    · exact (((h1.const_mul 2).sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp)).congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    · exact ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp)).congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    · exact (((h1.const_mul (-2)).add (h2.const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)).congr_deriv
        (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    · exact ((h1.neg.add (h2.const_mul 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)).congr_deriv
        (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Helper: an entrywise bound `|Fᵢⱼ| ≤ c` gives `‖Fx‖₂ ≤ √n(nc)‖x‖₂`. -/
lemma sqrt_mulVec_le_of_abs_le {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hF : ∀ i j, |F i j| ≤ c) (x : Fin n → ℝ) :
    Real.sqrt ((F *ᵥ x) ⬝ᵥ (F *ᵥ x)) ≤ Real.sqrt n * (n * c) * Real.sqrt (x ⬝ᵥ x) := by
  have hx := norm_le_sqrt_dotProduct_self x
  have hc : ∀ i : Fin n, 0 ≤ c := fun i => (abs_nonneg _).trans (hF i i)
  have hsup : ‖F *ᵥ x‖ ≤ n * c * Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have := hc ⟨0, h⟩; positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs, mulVec, dotProduct]
    calc |∑ j, F i j * x j| ≤ ∑ j, |F i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, c * Real.sqrt (x ⬝ᵥ x) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hF i j) (((Real.norm_eq_abs _).symm ▸ norm_le_pi_norm x j).trans hx)
            (abs_nonneg _) (hc i)
      _ = n * c * Real.sqrt (x ⬝ᵥ x) := by simp; ring
  calc _ ≤ Real.sqrt n * ‖F *ᵥ x‖ := sqrt_dotProduct_self_le_sqrt_card_mul_norm _
    _ ≤ Real.sqrt n * (n * c * Real.sqrt (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
    _ = _ := by ring
/-- Helper: under a bound `‖e^{At}x₀‖₂ ≤ Me^{-μt}‖x₀‖₂` (`μ > 0`), every solution of `ẋ = Ax` on
`[0, ∞)` tends to the origin. -/
lemma tendsto_zero_of_isODESolutionOn_of_bound (A : Matrix (Fin n) (Fin n) ℝ) (M μ : ℝ)
    (hμ : 0 < μ)
    (hM : ∀ x₀ : Fin n → ℝ, ∀ t, 0 ≤ t → Real.sqrt ((expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) ≤
      M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀))
    {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x) :
    Tendsto x atTop (𝓝 0) := by
  have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using (h1.const_mul M).mul_const (Real.sqrt (x 0 ⬝ᵥ x 0))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (norm_le_sqrt_dotProduct_self _).trans ?_
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
  exact hM (x 0) t ht

set_option linter.flexible false in
/-- Helper (no book label, l10:ex:identityfails): `‖e^{At}x₀‖₂ ≤ 8√2 e^{-t}‖x₀‖₂` for the
companion matrix `A = [0 1; -2 -3]`. -/
lemma companion_expm_bound (x₀ : Fin 2 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt ((expm !![0, 1; -2, -3] t *ᵥ x₀) ⬝ᵥ (expm !![0, 1; -2, -3] t *ᵥ x₀)) ≤
      8 * Real.sqrt 2 * Real.exp (-1 * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
  have ha : 0 < Real.exp (-t) := Real.exp_pos _
  have ha1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hb : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have hb0 : 0 ≤ Real.exp (-(2 * t)) := (Real.exp_pos _).le
  have hba : Real.exp (-(2 * t)) ≤ Real.exp (-t) := by
    rw [hb]; exact mul_le_of_le_one_left ha.le ha1
  have h := sqrt_mulVec_le_of_abs_le (expm !![0, 1; -2, -3] t) (4 * Real.exp (-t)) (fun i j => by
    rw [companion_expm]
    fin_cases i <;> fin_cases j <;> simp <;> rw [abs_le] <;> constructor <;> linarith) x₀
  refine h.trans (le_of_eq ?_)
  simp only [Nat.cast_ofNat, neg_mul, one_mul]
  ring

/-- Helper: `e^{diag(d)t} = diag(e^{dᵢt})`. -/
lemma expm_diagonal (d : Fin n → ℝ) (t : ℝ) :
    expm (diagonal d) t = diagonal fun i => Real.exp (d i * t) := by
  rw [expm, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Real.exp_eq_exp_ℝ, mul_comm]

/-- Helper: `‖e^{[α -β; β α]t}x‖₂ = e^{αt}‖x‖₂`. -/
lemma sqrt_expm_rotation_mulVec (α β t : ℝ) (x : Fin 2 → ℝ) :
    Real.sqrt ((expm !![α, -β; β, α] t *ᵥ x) ⬝ᵥ (expm !![α, -β; β, α] t *ᵥ x)) =
      Real.exp (α * t) * Real.sqrt (x ⬝ᵥ x) := by
  rw [expm_rotation, smul_mulVec, sqrt_dotProduct_smul, abs_of_pos (Real.exp_pos _)]
  congr 2
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq (β * t)

/-- Helper: the induced norm bounds the gain, `‖Mv‖₂ ≤ ‖M‖₂‖v‖₂`. -/
lemma sqrt_mulVec_le_matNorm2 (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ matNorm2 M * Real.sqrt (v ⬝ᵥ v) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hs := sqrt_dotProduct_self_pos hv
  set c := ∑ i, ∑ j, |M i j|
  have hc : ∀ i j, |M i j| ≤ c := fun i j =>
    (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hb : BddAbove (Set.range fun x : {x : Fin n → ℝ // x ≠ 0} =>
      Real.sqrt ((M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) := by
    refine ⟨Real.sqrt n * (n * c), ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [div_le_iff₀ (sqrt_dotProduct_self_pos x.2)]
    exact sqrt_mulVec_le_of_abs_le M c hc x.1
  have h := le_ciSup hb ⟨v, hv⟩
  rw [div_le_iff₀ hs] at h
  exact h

/-- Helper: `‖M‖₂ = c` when `‖Mv‖₂ ≤ c‖v‖₂` for all `v`, with equality at some `v₀ ≠ 0`. -/
lemma matNorm2_eq_of_bound (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hle : ∀ v : Fin n → ℝ, Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ c * Real.sqrt (v ⬝ᵥ v))
    (v₀ : Fin n → ℝ) (hv₀ : v₀ ≠ 0)
    (heq : Real.sqrt ((M *ᵥ v₀) ⬝ᵥ (M *ᵥ v₀)) = c * Real.sqrt (v₀ ⬝ᵥ v₀)) :
    matNorm2 M = c := by
  have hr : ∀ x : {x : Fin n → ℝ // x ≠ 0},
      Real.sqrt ((M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1) ≤ c := fun x => by
    rw [div_le_iff₀ (sqrt_dotProduct_self_pos x.2)]; exact hle x.1
  have : Nonempty {x : Fin n → ℝ // x ≠ 0} := ⟨⟨v₀, hv₀⟩⟩
  refine le_antisymm (ciSup_le hr) ?_
  refine le_ciSup_of_le ⟨c, ?_⟩ ⟨v₀, hv₀⟩ ?_
  · rintro _ ⟨x, rfl⟩; exact hr x
  · rw [heq, mul_div_cancel_right₀ _ (sqrt_dotProduct_self_pos hv₀).ne']

/-- Helper (no book label, l10:pro:exponential): `‖M‖₂ ≥ 0`. -/
lemma matNorm2_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matNorm2 M :=
  Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Helper (no book label, l10:pro:exponential): `‖M‖₂ ≤ c` when `‖Mv‖₂ ≤ c‖v‖₂` for all `v`
and `c ≥ 0`. -/
lemma matNorm2_le_of_bound (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : Fin n → ℝ, Real.sqrt ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) ≤ c * Real.sqrt (v ⬝ᵥ v)) :
    matNorm2 M ≤ c :=
  Real.iSup_le (fun x => by
    rw [div_le_iff₀ (sqrt_dotProduct_self_pos x.2)]; exact h x.1) hc

/-- Helper (no book label, l10:pro:exponential): `‖M‖₂ ≤ (∑ᵢⱼ mᵢⱼ²)^{1/2}`. -/
lemma matNorm2_le_frob (M : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 M ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) :=
  matNorm2_le_of_bound M _ (Real.sqrt_nonneg _) fun v => by
    rw [← Real.sqrt_mul' _ (dotProduct_self_nonneg_real v)]
    exact Real.sqrt_le_sqrt (mulVec_dotProduct_self_le M v)

/-- Helper (no book label, l10:pro:exponential): `‖MN‖₂ ≤ ‖M‖₂‖N‖₂`. -/
lemma matNorm2_mul_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    matNorm2 (M * N) ≤ matNorm2 M * matNorm2 N :=
  matNorm2_le_of_bound _ _ (mul_nonneg (matNorm2_nonneg M) (matNorm2_nonneg N)) fun v => by
    rw [← mulVec_mulVec, mul_assoc]
    exact (sqrt_mulVec_le_matNorm2 M _).trans
      (mul_le_mul_of_nonneg_left (sqrt_mulVec_le_matNorm2 N v) (matNorm2_nonneg M))

/-- Helper (no book label, l10:pro:exponential): `‖I‖₂ ≤ 1`. -/
lemma matNorm2_one_le : matNorm2 (1 : Matrix (Fin n) (Fin n) ℝ) ≤ 1 :=
  matNorm2_le_of_bound _ _ zero_le_one fun v => by simp

/-- Helper (no book label, l10:pro:exponential): `‖M^k‖₂ ≤ ‖M‖₂^k`. -/
lemma matNorm2_pow_le (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    matNorm2 (M ^ k) ≤ matNorm2 M ^ k := by
  induction k with
  | zero => simpa using matNorm2_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (matNorm2_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (matNorm2_nonneg M))

/-- Helper (no book label, l10:pro:exponential): `|mᵢⱼ| ≤ ‖M‖₂`. -/
lemma abs_apply_le_matNorm2 (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ matNorm2 M := by
  have h := sqrt_mulVec_le_matNorm2 M (Pi.single j 1)
  have h1 : Real.sqrt ((Pi.single j (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single j 1) = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have : (M *ᵥ Pi.single j 1) i = M i j := by simp
  rw [← this, sq, dotProduct]
  exact Finset.single_le_sum (f := fun k => (M *ᵥ Pi.single j 1) k * (M *ᵥ Pi.single j 1) k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Helper (no book label, l10:pro:exponential): `e^{A(kT)} = (e^{AT})^k`. -/
lemma expm_nat_mul (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (k : ℕ) :
    expm A (k * T) = expm A T ^ k := by
  induction k with
  | zero => simp [expm_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, expm_add, ih, pow_succ]

/-- Helper (no book label, l10:pro:exponential): `‖e^{As}‖₂` is bounded on `[0, T]`. -/
lemma matNorm2_expm_bddOn (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ s ∈ Set.Icc 0 T, matNorm2 (expm A s) ≤ B := by
  have hc : Continuous fun s => Real.sqrt (∑ i, ∑ j, expm A s i j ^ 2) := by
    have := continuous_expm A
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).bddAbove_image hc.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun s hs => (matNorm2_le_frob _).trans
    ((hB ⟨s, hs, rfl⟩).trans (le_max_left _ _))⟩

/-- Helper (no book label, l10:pro:exponential): if `‖e^{At}‖₂ → 0` then
`‖e^{At}‖₂ ≤ Me^{-μt}` for some `M ≥ 1`, `μ > 0`. -/
lemma matNorm2_expm_exp_bound_of_tendsto (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0)) :
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t) := by
  obtain ⟨T, hT⟩ := (eventually_ge_atTop 1).and (h.eventually (eventually_le_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))) |>.exists
  have hT0 : 0 < T := by linarith [hT.1]
  obtain ⟨B, hB1, hB⟩ := matNorm2_expm_bddOn A T
  refine ⟨2 * B, Real.log 2 / T, by linarith, div_pos (Real.log_pos one_lt_two) hT0,
    fun t ht => ?_⟩
  set k := ⌊t / T⌋₊
  have hk1 : (k : ℝ) * T ≤ t := by
    have := Nat.floor_le (div_nonneg ht hT0.le)
    rwa [le_div_iff₀ hT0] at this
  have hk2 : t < (k + 1) * T := by
    have := Nat.lt_floor_add_one (t / T)
    rwa [div_lt_iff₀ hT0] at this
  have hsplit : expm A t = expm A (t - k * T) * expm A T ^ k := by
    rw [← expm_nat_mul, ← expm_add]; ring_nf
  have h1 : matNorm2 (expm A t) ≤ B * (1 / 2) ^ k := by
    rw [hsplit]
    refine (matNorm2_mul_le _ _).trans (mul_le_mul (hB _ ⟨by linarith, by linarith⟩)
      ((matNorm2_pow_le _ k).trans (pow_le_pow_left₀ (matNorm2_nonneg _) hT.2 k))
      (matNorm2_nonneg _) (by linarith))
  refine h1.trans ?_
  have h2 : ((1 : ℝ) / 2) ^ k = 2 * Real.exp (-(Real.log 2) * (k + 1)) := by
    rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos]
    rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_natCast]
    field_simp
    rw [← mul_pow]; norm_num
  rw [h2]
  have h3 : Real.exp (-(Real.log 2) * (k + 1)) ≤ Real.exp (-(Real.log 2 / T) * t) := by
    refine Real.exp_le_exp.2 ?_
    have hl := Real.log_pos one_lt_two
    rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hT0]
    nlinarith
  nlinarith [Real.exp_pos (-(Real.log 2) * (k + 1))]

/-- Helper (no book label, l10:pro:exponential): `|yᵢ| ≤ ‖y‖₂`. -/
lemma abs_le_sqrt_dotProduct_self (y : Fin n → ℝ) (i : Fin n) : |y i| ≤ Real.sqrt (y ⬝ᵥ y) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, dotProduct]
  exact Finset.single_le_sum (f := fun k => y k * y k) (fun _ _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- Helper (no book label, l10:pro:exponential): a bound `‖e^{At}‖₂ ≤ g(t)` gives
`‖e^{At}x₀‖₂ ≤ g(t)‖x₀‖₂`. -/
lemma sqrt_mulVec_expm_le (A : Matrix (Fin n) (Fin n) ℝ) (g : ℝ → ℝ)
    (hg : ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ g t) (x₀ : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt ((expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) ≤ g t * Real.sqrt (x₀ ⬝ᵥ x₀) :=
  (sqrt_mulVec_le_matNorm2 _ _).trans (mul_le_mul_of_nonneg_right (hg t ht) (Real.sqrt_nonneg _))

/-- Helper (no book label, l10:pro:exponential): asymptotic stability of
`ẋ = Ax` gives `‖e^{At}‖₂ → 0`. -/
lemma tendsto_matNorm2_expm_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) :
    Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, h⟩ := h
  set c := δ / 2
  have hc : 0 < c := by positivity
  have hcol : ∀ j : Fin n, Tendsto (fun t => Real.sqrt ((expm A t *ᵥ Pi.single j 1) ⬝ᵥ
      (expm A t *ᵥ Pi.single j 1))) atTop (𝓝 0) := fun j => by
    have hx₀ : Real.sqrt ((c • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ (c • Pi.single j 1)) < δ := by
      rw [sqrt_dotProduct_smul, abs_of_pos hc]; simp [c]; linarith
    have hb := (h _ hx₀).2 _ (isODESolutionOn_expm_mulVec A (c • Pi.single j 1))
      (by simp [expm_zero])
    simp only [mulVec_smul, sqrt_dotProduct_smul, abs_of_pos hc] at hb
    have := hb.const_mul c⁻¹
    simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at this
    exact this
  have hent : ∀ i j : Fin n, Tendsto (fun t => expm A t i j) atTop (𝓝 0) := fun i j => by
    refine squeeze_zero_norm (fun t => ?_) (hcol j)
    have : (expm A t *ᵥ Pi.single j 1) i = expm A t i j := by simp
    rw [Real.norm_eq_abs, ← this]
    exact abs_le_sqrt_dotProduct_self _ i
  have hfrob : Tendsto (fun t => Real.sqrt (∑ i, ∑ j, expm A t i j ^ 2)) atTop (𝓝 0) := by
    have : Tendsto (fun t => Real.sqrt (∑ i, ∑ j, expm A t i j ^ 2)) atTop
        (𝓝 (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (0 : ℝ) ^ 2))) :=
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        (hent i j).pow 2).sqrt
    simpa using this
  exact squeeze_zero (fun t => matNorm2_nonneg _) (fun t => matNorm2_le_frob _) hfrob

/-- `l10:pro:exponential` (part: (i)) The origin of `ẋ = Ax` is stable iff `‖e^{At}‖₂ ≤ M` for
some constant `M` and all `t ≥ 0`; in that case `‖x(t)‖₂ ≤ M‖x₀‖₂` for every `x₀`.
DECISION: "`x(t)`" is any solution on `[0, ∞)`; "in that case" is: for every such `M`. -/
theorem isLyapunovStable_linear_iff_expm_bounded (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsLyapunovStable f Set.univ ↔ ∃ M : ℝ, ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M) ∧
    ∀ M : ℝ, (∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M) →
      ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  intro f
  refine ⟨⟨fun hs => ?_, fun ⟨M, hM⟩ => isLyapunovStable_linear_of_bound A M fun x₀ t ht =>
    sqrt_mulVec_expm_le A (fun _ => M) hM x₀ t ht⟩, fun M hM x hx t ht => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hs 1 one_pos
    refine ⟨2 / δ, fun t ht => matNorm2_le_of_bound _ _ (by positivity) fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    have hr := sqrt_dotProduct_self_pos hv
    set r := Real.sqrt (v ⬝ᵥ v)
    set c := δ / (2 * r)
    have hc : 0 < c := by positivity
    have hcr : c * (2 * r) = δ := by simp only [c]; field_simp
    have hx₀ : Real.sqrt ((c • v) ⬝ᵥ (c • v)) < δ := by
      rw [sqrt_dotProduct_smul, abs_of_pos hc]; nlinarith
    have hb := (h _ hx₀).2 _ (isODESolutionOn_expm_mulVec A (c • v)) (by simp [expm_zero]) t ht
    simp only [mulVec_smul] at hb
    rw [sqrt_dotProduct_smul, abs_of_pos hc] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [Real.sqrt_nonneg ((expm A t *ᵥ v) ⬝ᵥ (expm A t *ᵥ v))]
  · rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
    exact sqrt_mulVec_expm_le A (fun _ => M) hM _ t ht

/-- `l10:pro:exponential` (part: (ii)) The origin is asymptotically stable iff
`‖e^{At}‖₂ → 0`; in that case every trajectory converges to the origin, so asymptotic stability
is global.
DECISION: "global" is `IsGloballyAsymptoticallyStable` on `D = ℝⁿ`. -/
theorem isAsymptoticallyStable_linear_iff_expm_tendsto (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔
      Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0)) ∧
    (IsAsymptoticallyStable f Set.univ →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
        Tendsto x atTop (𝓝 0)) ∧
      IsGloballyAsymptoticallyStable f Set.univ) := by
  intro f
  have hback : Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0) →
      IsAsymptoticallyStable f Set.univ ∧ (∀ x : ℝ → Fin n → ℝ,
        IsODESolutionOn f Set.univ (Set.Ici 0) x → Tendsto x atTop (𝓝 0)) ∧
      IsGloballyAsymptoticallyStable f Set.univ := by
    intro h
    obtain ⟨M, μ, -, hμ, hb⟩ := matNorm2_expm_exp_bound_of_tendsto A h
    have hb := sqrt_mulVec_expm_le A _ hb
    have has := isAsymptoticallyStable_linear_of_bound A M μ hμ fun x₀ t ht => hb x₀ t ht
    have htend : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
        Tendsto x atTop (𝓝 0) := fun x hx =>
      tendsto_zero_of_isODESolutionOn_of_bound A M μ hμ (fun x₀ t ht => hb x₀ t ht) hx
    exact ⟨has, htend, has, Set.eq_univ_of_forall fun x₀ =>
      ⟨⟨_, isODESolutionOn_expm_mulVec A x₀, by simp [expm_zero]⟩, fun x hx _ => htend x hx⟩⟩
  exact ⟨⟨tendsto_matNorm2_expm_of_isAsymptoticallyStable A, fun h => (hback h).1⟩,
    fun h => (hback (tendsto_matNorm2_expm_of_isAsymptoticallyStable A h)).2⟩

/-- `l10:pro:exponential` (part: (iii)) If the origin is asymptotically stable it is globally
exponentially stable: there are `M ≥ 1`, `μ > 0` with `‖e^{At}‖₂ ≤ Me^{-μt}` for all `t ≥ 0`. -/
theorem isGloballyExponentiallyStable_linear_of_asymptotic (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ ∧
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t) := by
  obtain ⟨M, μ, hM, hμ, hb⟩ :=
    matNorm2_expm_exp_bound_of_tendsto A (tendsto_matNorm2_expm_of_isAsymptoticallyStable A h)
  exact ⟨isGloballyExponentiallyStable_linear_of_bound A M μ hM hμ
    fun x₀ t ht => sqrt_mulVec_expm_le A _ hb x₀ t ht, M, μ, hM, hμ, hb⟩

/-- `l10:thm:eigen` The origin of `ẋ = Ax` is asymptotically stable iff every eigenvalue `λ` of `A`
has `Re λ < 0`. In that case, for every `μ` with `0 < μ < -maxᵢ Re λᵢ` there is `M` with
`‖x(t)‖₂ ≤ Me^{-μt}‖x₀‖₂` for all `t ≥ 0` and all `x₀`.
DECISION: `maxᵢ Re λᵢ` as in `l10:lem:growth`; `x(t)` any solution on `[0, ∞)`. -/
theorem isAsymptoticallyStable_linear_iff_re_neg (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔ ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    ((∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) →
      ∀ α : ℝ, IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (toℂ A)) α →
        ∀ μ : ℝ, 0 < μ → μ < -α → ∃ M : ℝ, ∀ x : ℝ → Fin n → ℝ,
          IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
            Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) := by
  intro f
  refine ⟨⟨isHurwitz_of_isAsymptoticallyStable A, isAsymptoticallyStable_linear_of_isHurwitz A⟩,
    fun _ α hα μ _ hμα => ?_⟩
  obtain ⟨M, hM⟩ := (matNorm2_expm_le_poly_mul_exp A α hα).2 (-μ) (by linarith)
  refine ⟨M, fun x hx t ht => ?_⟩
  rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
  exact sqrt_mulVec_expm_le A (fun t => M * Real.exp (-μ * t)) hM (x 0) t ht

/-- Helper (no book label, l10:thm:marginal): `|(e^{At})ᵢⱼ| = |(e^{t A}eⱼ)ᵢ|` over `ℂ`. -/
lemma abs_expm_apply_eq_norm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    |expm A t i j| = ‖(NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ Pi.single j 1) i‖ := by
  rw [← toℂ_expm]
  simp [toℂ, mulVec, dotProduct, Pi.single_apply]

/-- Helper (no book label, l10:thm:marginal): a bound `‖e^{At}‖₂ ≤ B` bounds every component of
`e^{tA}w` over `ℂ` by `B ∑ⱼ |wⱼ|`. -/
lemma norm_exp_mulVec_apply_le (A : Matrix (Fin n) (Fin n) ℝ) (B : ℝ)
    (hB : ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ B) (w : Fin n → ℂ) (i : Fin n) (t : ℝ)
    (ht : 0 ≤ t) :
    ‖(NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
  rw [← toℂ_expm]
  simp only [mulVec, dotProduct, toℂ, map_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((abs_apply_le_matNorm2 _ i j).trans (hB t ht))
    (norm_nonneg _)

/-- `l10:thm:marginal` For `A ∈ ℝⁿˣⁿ` the origin of `ẋ = Ax` is (i) asymptotically stable iff
`Re λ < 0` for every eigenvalue; (ii) stable iff `Re λ ≤ 0` for every eigenvalue and every
eigenvalue with `Re λ = 0` is semisimple; (iii) unstable iff some eigenvalue has `Re λ > 0` or
some eigenvalue with `Re λ = 0` is not semisimple. -/
theorem linear_stability_classification (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔ ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    (IsLyapunovStable f Set.univ ↔ (∀ lam ∈ spectrum ℂ (toℂ A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (toℂ A), lam.re = 0 → IsSemisimpleEigenvalue (toℂ A) lam) ∧
    (¬ IsLyapunovStable f Set.univ ↔ (∃ lam ∈ spectrum ℂ (toℂ A), 0 < lam.re) ∨
      ∃ lam ∈ spectrum ℂ (toℂ A), lam.re = 0 ∧ ¬ IsSemisimpleEigenvalue (toℂ A) lam) := by
  intro f
  have hii : IsLyapunovStable f Set.univ ↔ (∀ lam ∈ spectrum ℂ (toℂ A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (toℂ A), lam.re = 0 → IsSemisimpleEigenvalue (toℂ A) lam := by
    rw [(isLyapunovStable_linear_iff_expm_bounded A).1]
    constructor
    · rintro ⟨B, hB⟩
      have hbd := norm_exp_mulVec_apply_le A B hB
      refine ⟨fun lam hlam => ?_, fun lam hlam hre => ?_⟩
      · by_contra hpos
        replace hpos := not_le.1 hpos
        obtain ⟨w, hw0, hw⟩ :=
          (exists_mulVec_eq_smul_iff_det (toℂ A) lam).2 ((mem_spectrum_iff_det (toℂ A) lam).1 hlam)
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
        have htend : Tendsto (fun t : ℝ => Real.exp (t * lam.re) * ‖w i‖) atTop atTop :=
          (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)).atTop_mul_const
            (norm_pos_iff.2 hi)
        obtain ⟨t, ht⟩ := ((htend.eventually_gt_atTop (B * ∑ j, ‖w j‖)).and
          (eventually_ge_atTop 0)).exists
        have := hbd w i t ht.2
        rw [exp_smul_mulVec_of_eigen _ lam w hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_exp] at this
        have hre : ((t : ℂ) * lam).re = t * lam.re := by simp
        rw [hre] at this
        linarith [ht.1]
      · by_contra hss
        obtain ⟨w, hw2, hw1⟩ := exists_defective_vec (toℂ A) lam hss
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hw1
        set u := (toℂ A - lam • 1) *ᵥ w
        have hexp : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ w =
            Complex.exp (t * lam) • (w + (t : ℂ) • u) := by
          intro t
          rw [exp_smul_mulVec_of_pow_mulVec_eq_zero _ lam 2 w hw2 t]
          simp [Finset.sum_range_succ, u]
        have hlow : ∀ t : ℝ, 0 ≤ t → t * ‖u i‖ - ‖w i‖ ≤ B * ∑ j, ‖w j‖ := by
          intro t ht
          have := hbd w i t ht
          rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp] at this
          have hre' : ((t : ℂ) * lam).re = 0 := by simp [hre]
          rw [hre', Real.exp_zero, one_mul] at this
          have h2 : ‖(t : ℂ) • u i‖ ≤ ‖(w + (t : ℂ) • u) i‖ + ‖w i‖ := by
            calc ‖(t : ℂ) • u i‖ = ‖(w + (t : ℂ) • u) i - w i‖ := by simp
              _ ≤ _ := norm_sub_le _ _
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht] at h2
          linarith
        have hu : 0 < ‖u i‖ := norm_pos_iff.2 hi
        set c := |B * ∑ j, ‖w j‖| + ‖w i‖ + 1
        have hc : 0 ≤ c / ‖u i‖ := by positivity
        have := hlow _ hc
        rw [div_mul_cancel₀ _ hu.ne'] at this
        linarith [le_abs_self (B * ∑ j, ‖w j‖)]
    · rintro ⟨hle, hss⟩
      have hbv : ∀ v : Fin n → ℂ, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ v‖ ≤ C := by
        intro v
        have htop := Module.End.iSup_maxGenEigenspace_eq_top (toℂ A).mulVecLin
        have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace (toℂ A).mulVecLin μ := by
          rw [htop]; trivial
        refine Submodule.iSup_induction _ (motive := fun v => ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ v‖ ≤ C) hv ?_ ⟨0, fun t _ => by simp⟩ ?_
        · intro μ w hw
          by_cases hw0 : w = 0
          · exact ⟨0, fun t _ => by simp [hw0]⟩
          have hw' := hw
          rw [Module.End.mem_maxGenEigenspace] at hw'
          obtain ⟨k, hk⟩ := hw'
          rw [pow_sub_smul_apply] at hk
          have hspec : μ ∈ spectrum ℂ (toℂ A) := by
            by_contra hμ
            rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
            have hu : IsUnit ((toℂ A - μ • 1) ^ k) := by
              have : toℂ A - μ • 1 = -(μ • 1 - toℂ A) := by abel
              rw [this]; exact hμ.neg.pow k
            obtain ⟨u, hu⟩ := hu
            apply hw0
            calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by
                  rw [Units.inv_mul, one_mulVec]
              _ = 0 := by rw [← mulVec_mulVec, hu, hk, mulVec_zero]
          rcases (hle μ hspec).lt_or_eq with hneg | hzero
          · obtain ⟨C, β, hβ, hC⟩ := expDecay_genEigen _ μ hneg k w hk
            refine ⟨|C|, fun t ht => (hC t ht).trans ?_⟩
            calc C * Real.exp (-β * t) ≤ |C| * Real.exp (-β * t) :=
                  mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
              _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left
                  (Real.exp_le_one_iff.2 (by nlinarith)) (abs_nonneg C)
              _ = |C| := mul_one _
          · have he : w ∈ Module.End.eigenspace (toℂ A).mulVecLin μ := by
              rw [← (isSemisimpleEigenvalue_iff_maxGenEigenspace _ μ).1 (hss μ hspec hzero)]
              exact hw
            rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at he
            refine ⟨‖w‖, fun t _ => ?_⟩
            rw [exp_smul_mulVec_of_eigen _ μ w he t, norm_smul, Complex.norm_exp]
            have : ((t : ℂ) * μ).re = 0 := by simp [hzero]
            rw [this, Real.exp_zero, one_mul]
        · rintro x y ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
          exact ⟨C₁ + C₂, fun t ht => by
            rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t ht) (h₂ t ht))⟩
      choose C hC using fun j : Fin n => hbv (Pi.single j 1)
      refine ⟨n * ∑ j, |C j|, fun t ht => matNorm2_le_of_abs_apply_le _ _
        (Finset.sum_nonneg fun j _ => abs_nonneg _) fun i j => ?_⟩
      rw [abs_expm_apply_eq_norm]
      exact (norm_le_pi_norm _ i).trans ((hC j t ht).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j))))
  refine ⟨(isAsymptoticallyStable_linear_iff_re_neg A).1, hii, ?_⟩
  rw [hii]
  simp only [not_and_or, not_forall, not_le, exists_prop]

/-- `l10:thm:main` For `A ∈ ℝⁿˣⁿ` the following are equivalent: (i) the origin of `ẋ = Ax` is
asymptotically stable; (ii) it is globally exponentially stable; (iii) `‖e^{At}‖₂ → 0`; (iv) every
eigenvalue has `Re λ < 0`; (v) for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with
`AᵀP + PA = -Q`, and `P > 0`; (vi) there exist `P = Pᵀ > 0`, `Q = Qᵀ > 0` with `AᵀP + PA = -Q`.
DECISION: `List.TFAE`; (v) as in `l10:thm:lyapunov`. -/
theorem tfae_isAsymptoticallyStable_linear (A : Matrix (Fin n) (Fin n) ℝ) :
    List.TFAE
      [IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ,
        IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ,
        Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0),
        ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0,
        ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
          ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P + P * A = -Q) ∧ P.PosDef ∧
            ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -Q → P' = P,
        ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ Q.PosDef ∧ Aᵀ * P + P * A = -Q] := by
  tfae_have 1 → 2 := fun h => (isGloballyExponentiallyStable_linear_of_asymptotic A h).1
  tfae_have 2 → 3 := by
    rintro ⟨M, μ, hM, hμ, h⟩
    have hb : ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t) := fun t ht =>
      matNorm2_le_of_bound _ _ (by positivity) fun v => by
        have := (h v).2 _ (isODESolutionOn_expm_mulVec A v) (by simp [expm_zero]) t ht
        simpa [expm_zero] using this
    have h1 : Tendsto (fun t : ℝ => M * Real.exp (-μ * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -μ < 0))).const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun t => matNorm2_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hb t ht
  tfae_have 3 → 1 := fun h => ((isAsymptoticallyStable_linear_iff_expm_tendsto A).1).2 h
  tfae_have 1 ↔ 4 := (isAsymptoticallyStable_linear_iff_re_neg A).1
  tfae_have 1 ↔ 5 := isAsymptoticallyStable_linear_iff_lyapunov_eq A
  tfae_have 5 → 6 := fun h => by
    obtain ⟨P, ⟨-, hPQ⟩, hP, -⟩ := h 1 Matrix.PosDef.one
    exact ⟨P, 1, hP, Matrix.PosDef.one, hPQ⟩
  tfae_have 6 → 2 := by
    rintro ⟨P, Q, hP, hQ, hPQ⟩
    obtain ⟨eP, heP⟩ := exists_charpoly_eq_prod_of_symm P
      (transpose_eq_of_posSemidef hP.posSemidef)
    obtain ⟨eQ, heQ⟩ := exists_charpoly_eq_prod_of_symm Q
      (transpose_eq_of_posSemidef hQ.posSemidef)
    exact (isGloballyExponentiallyStable_linear_of_lyapunov_eq A P Q hP hPQ eP eQ heP heQ hQ).1
  tfae_finish

/-! ### Helpers: discrete-time `x(t+1) = Ax(t)` -/

/-- Helper (no book label, l10:thm:dtmain): the iterates of `x ↦ Ax` are `fᵗ(x) = Aᵗx`. -/
lemma iterate_mulVec_eq_pow_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (x : Fin n → ℝ) :
    (fun y => A *ᵥ y)^[t] x = (A ^ t) *ᵥ x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ', mulVec_mulVec]

/-- Helper (no book label, l10:thm:dtmain): the origin of `x(t+1) = Ax(t)` is stable iff the
entries of the powers `Aᵗ` are bounded. -/
lemma isLyapunovStableDT_linear_iff_pow_bounded (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableDT (fun y => A *ᵥ y) Set.univ ↔
      ∃ B : ℝ, ∀ t : ℕ, ∀ i j, |(A ^ t) i j| ≤ B := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hb⟩ := h 1 one_pos
    refine ⟨2 / δ, fun t i j => ?_⟩
    set c := δ / 2
    have hc : 0 < c := by positivity
    have hx₀ : Real.sqrt ((c • Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (c • Pi.single j 1)) < δ := by
      have : (c • Pi.single j 1 : Fin n → ℝ) ⬝ᵥ (c • Pi.single j 1) = c * c := by simp
      rw [this, Real.sqrt_mul_self hc.le]; simp only [c]; linarith
    have h1 := (hb _ hx₀ t).2
    rw [iterate_mulVec_eq_pow_mulVec] at h1
    have h2 := abs_le_sqrt_dotProduct_self ((A ^ t) *ᵥ (c • Pi.single j 1)) i
    have he : ((A ^ t) *ᵥ (c • Pi.single j 1)) i = c * (A ^ t) i j := by simp [mulVec_smul]
    rw [he, abs_mul, abs_of_pos hc] at h2
    rw [le_div_iff₀ hδ]
    simp only [c] at h2
    nlinarith [abs_nonneg ((A ^ t) i j)]
  · rintro ⟨B, hB⟩ ε hε
    set K := (n : ℝ) * |B| + 1
    have hK : 0 < K := by positivity
    refine ⟨ε / K, by positivity, fun x₀ hx₀ t => ⟨Set.mem_univ _, ?_⟩⟩
    rw [iterate_mulVec_eq_pow_mulVec]
    have hm := matNorm2_le_of_abs_apply_le (A ^ t) |B| (abs_nonneg B) fun i j =>
      (hB t i j).trans (le_abs_self B)
    have hs := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
    calc Real.sqrt ((A ^ t *ᵥ x₀) ⬝ᵥ (A ^ t *ᵥ x₀))
        ≤ matNorm2 (A ^ t) * Real.sqrt (x₀ ⬝ᵥ x₀) := sqrt_mulVec_le_matNorm2 _ _
      _ ≤ K * Real.sqrt (x₀ ⬝ᵥ x₀) := mul_le_mul_of_nonneg_right (by linarith) hs
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx₀ hK
      _ = ε := by field_simp

/-- Helper (no book label, l10:thm:dtmain): an entrywise bound `|(Aᵗ)ᵢⱼ| ≤ B` bounds every
component of `Aᵗw` over `ℂ` by `B ∑ⱼ |wⱼ|`. -/
lemma norm_toℂ_pow_mulVec_apply_le (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (B : ℝ)
    (hB : ∀ i j, |(A ^ t) i j| ≤ B) (w : Fin n → ℂ) (i : Fin n) :
    ‖((toℂ A) ^ t *ᵥ w) i‖ ≤ B * ∑ j, ‖w j‖ := by
  rw [← toℂ_pow]
  simp only [mulVec, dotProduct, toℂ, map_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _)

/-- Helper (no book label, l10:thm:dtmain): along an eigenvector, `Mᵗw = μᵗw`. -/
lemma pow_mulVec_of_mulVec_eq_smul (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : M *ᵥ w = μ • w) (t : ℕ) : M ^ t *ᵥ w = μ ^ t • w := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hw, smul_smul, pow_succ]

/-- Helper (no book label, l10:thm:dtmain): along `w` with `(M - μI)²w = 0`,
`M^{t+1}w = μ^{t+1}w + (t+1)μᵗ(M - μI)w`. -/
lemma pow_succ_mulVec_of_sq_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (w : Fin n → ℂ) (hw2 : (M - μ • 1) ^ 2 *ᵥ w = 0) (t : ℕ) :
    M ^ (t + 1) *ᵥ w = μ ^ (t + 1) • w + (((t + 1 : ℕ) : ℂ) * μ ^ t) • ((M - μ • 1) *ᵥ w) := by
  set u := (M - μ • 1) *ᵥ w with hu
  have hMw : M *ᵥ w = μ • w + u := by
    rw [hu, sub_mulVec, smul_mulVec, one_mulVec]; abel
  have hMu : M *ᵥ u = μ • u := by
    have h0 : (M - μ • 1) *ᵥ u = 0 := by rw [hu, mulVec_mulVec, ← pow_two, hw2]
    rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0
  induction t with
  | zero => simp [hMw]
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, mulVec_smul, hMw, hMu]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- Helper (no book label, l10:thm:dtmain): a nonzero generalized eigenvector,
`(M - μI)ᵏw = 0`, `w ≠ 0`, has `μ ∈ σ(M)`. -/
lemma mem_spectrum_of_pow_sub_smul_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ)
    (w : Fin n → ℂ) (hw0 : w ≠ 0) (hk : (M - μ • 1) ^ k *ᵥ w = 0) : μ ∈ spectrum ℂ M := by
  by_contra hμ
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hu : IsUnit ((M - μ • 1) ^ k) := by
    have : M - μ • 1 = -(μ • 1 - M) := by abel
    rw [this]; exact hμ.neg.pow k
  obtain ⟨u, hu⟩ := hu
  apply hw0
  calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by
        rw [Units.inv_mul, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hu, hk, mulVec_zero]

/-- Helper (no book label, l10:thm:dtmain): a property of vectors that holds at `0`, is closed
under addition and holds on every generalized eigenvector `(M - μI)ᵏw = 0`, `μ ∈ σ(M)`, holds
for every vector. -/
lemma forall_of_genEigenvector (M : Matrix (Fin n) (Fin n) ℂ) (p : (Fin n → ℂ) → Prop)
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hgen : ∀ μ ∈ spectrum ℂ M, ∀ (k : ℕ) (w : Fin n → ℂ), (M - μ • 1) ^ k *ᵥ w = 0 → p w)
    (v : Fin n → ℂ) : p v := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by
    rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := p) hv ?_ h0 hadd
  intro μ w hw
  by_cases hw0 : w = 0
  · rw [hw0]; exact h0
  rw [Module.End.mem_maxGenEigenspace] at hw
  obtain ⟨k, hk⟩ := hw
  rw [pow_sub_smul_apply] at hk
  exact hgen μ (mem_spectrum_of_pow_sub_smul_mulVec_eq_zero M μ k w hw0 hk) k w hk

/-- Helper (no book label, l10:thm:dtmain): along a generalized eigenvector with `|μ| < 1`, the
orbit `Mᵗw` is bounded. -/
lemma exists_bound_pow_mulVec_of_genEigen (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hμ : ‖μ‖ < 1)
    (k : ℕ) (w : Fin n → ℂ) (hk : (M - μ • 1) ^ k *ᵥ w = 0) :
    ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ w‖ ≤ C := by
  induction k generalizing w with
  | zero => exact ⟨0, fun t => by simp_all⟩
  | succ k ih =>
    set u := (M - μ • 1) *ᵥ w with hu
    obtain ⟨B, hB⟩ := ih u (by rw [hu, mulVec_mulVec, ← pow_succ]; exact hk)
    have hMw : M *ᵥ w = μ • w + u := by
      rw [hu, sub_mulVec, smul_mulVec, one_mulVec]; abel
    have h1 : 0 < 1 - ‖μ‖ := by linarith
    refine ⟨max ‖w‖ (B / (1 - ‖μ‖)), fun t => ?_⟩
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep : M ^ (t + 1) *ᵥ w = μ • (M ^ t *ᵥ w) + M ^ t *ᵥ u := by
        rw [pow_succ, ← mulVec_mulVec, hMw, mulVec_add, mulVec_smul]
      rw [hstep]
      have hC0 : 0 ≤ max ‖w‖ (B / (1 - ‖μ‖)) := (norm_nonneg w).trans (le_max_left _ _)
      have hCB : B ≤ (1 - ‖μ‖) * max ‖w‖ (B / (1 - ‖μ‖)) := by
        have := le_max_right ‖w‖ (B / (1 - ‖μ‖))
        rw [div_le_iff₀ h1] at this; linarith
      calc ‖μ • (M ^ t *ᵥ w) + M ^ t *ᵥ u‖ ≤ ‖μ‖ * ‖M ^ t *ᵥ w‖ + B :=
            (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) (hB t))
        _ ≤ ‖μ‖ * max ‖w‖ (B / (1 - ‖μ‖)) + B :=
            by gcongr
        _ ≤ max ‖w‖ (B / (1 - ‖μ‖)) := by linarith

/-- Helper (no book label, l10:thm:dtmain): if every eigenvalue has `|μ| < 1`, or `|μ| ≤ 1` and is
semisimple, every orbit `Mᵗv` is bounded. -/
lemma exists_bound_pow_mulVec (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1 ∨ (‖μ‖ ≤ 1 ∧ IsSemisimpleEigenvalue M μ))
    (v : Fin n → ℂ) : ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ v‖ ≤ C := by
  refine forall_of_genEigenvector M (fun v => ∃ C : ℝ, ∀ t : ℕ, ‖M ^ t *ᵥ v‖ ≤ C)
    ⟨0, fun t => by simp⟩ ?_ ?_ v
  · rintro x y ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
    exact ⟨C₁ + C₂, fun t => by
      rw [mulVec_add]; exact (norm_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))⟩
  · intro μ hμ k w hk
    rcases h μ hμ with hlt | ⟨hle, hss⟩
    · exact exists_bound_pow_mulVec_of_genEigen M μ hlt k w hk
    · have hw : w ∈ Module.End.maxGenEigenspace M.mulVecLin μ := by
        rw [Module.End.mem_maxGenEigenspace]; exact ⟨k, by rw [pow_sub_smul_apply]; exact hk⟩
      have he : w ∈ Module.End.eigenspace M.mulVecLin μ := by
        rw [← (isSemisimpleEigenvalue_iff_maxGenEigenspace _ μ).1 hss]; exact hw
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at he
      refine ⟨‖w‖, fun t => ?_⟩
      rw [pow_mulVec_of_mulVec_eq_smul M μ w he t, norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)


/-- Helper (no book label, l10:thm:dtmain): `|(Aᵗ)ᵢⱼ| = |((toℂ A)ᵗeⱼ)ᵢ|`. -/
lemma abs_pow_apply_eq_norm_toℂ (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (i j : Fin n) :
    |(A ^ t) i j| = ‖((toℂ A) ^ t *ᵥ Pi.single j 1) i‖ := by
  rw [← toℂ_pow]
  simp [toℂ, mulVec, dotProduct, Pi.single_apply]

/-- Helper (no book label, l10:thm:dtmain): if every eigenvalue has `|λ| < 1`, then
`‖Aᵗ‖₂ ≤ Mρᵗ` for some `M ≥ 1`, `ρ ∈ (0, 1)`. -/
lemma matNorm2_pow_le_of_spectrum_lt_one (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ < 1) :
    ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t := by
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ ≤ r := by
    by_cases hne : (spectrum ℂ (toℂ A)).Nonempty
    · obtain ⟨x, hx, hmax⟩ :=
        Set.exists_max_image _ (fun z : ℂ => ‖z‖) (Matrix.finite_spectrum (toℂ A)) hne
      exact ⟨‖x‖, norm_nonneg _, h x hx, hmax⟩
    · exact ⟨0, le_rfl, one_pos, fun lam hlam => (hne ⟨lam, hlam⟩).elim⟩
  set ρ : ℝ := (1 + r) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  set s : ℂ := ((ρ⁻¹ : ℝ) : ℂ) with hs
  have hs0 : s ≠ 0 := by rw [hs]; exact_mod_cast (inv_pos.2 hρ0).ne'
  have hsn : ‖s‖ = ρ⁻¹ := by rw [hs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hspec : ∀ μ ∈ spectrum ℂ (s • toℂ A), ‖μ‖ < 1 ∨
      (‖μ‖ ≤ 1 ∧ IsSemisimpleEigenvalue (s • toℂ A) μ) := by
    intro μ hμ
    left
    have := spectrum.unit_smul_eq_smul (toℂ A) (Units.mk0 s hs0)
    rw [Units.smul_mk0] at this
    rw [this] at hμ
    obtain ⟨ν, hν, rfl⟩ := hμ
    change ‖s * ν‖ < 1
    rw [norm_mul, hsn]
    have := hr ν hν
    rw [inv_mul_lt_iff₀ hρ0, mul_one]
    rw [hρ]; linarith
  choose C hC using fun j : Fin n => exists_bound_pow_mulVec _ hspec (Pi.single j 1)
  set K := ∑ j, |C j|
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨max 1 (n * K), ρ, le_max_left _ _, hρ0, hρ1, fun t => ?_⟩
  have hent : ∀ i j, |(A ^ t) i j| ≤ K * ρ ^ t := by
    intro i j
    have h1 := (norm_le_pi_norm _ i).trans ((hC j t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))))
    rw [smul_pow, smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, hsn,
      ← abs_pow_apply_eq_norm_toℂ, inv_pow] at h1
    rwa [inv_mul_le_iff₀ (pow_pos hρ0 t), mul_comm] at h1
  refine (matNorm2_le_of_abs_apply_le _ _ (by positivity) hent).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le t)

/-- Helper (no book label, l10:thm:dtmain): `‖Aᵗ‖₂ → 0` forces every eigenvalue to have
`|λ| < 1`. -/
lemma spectrum_lt_one_of_tendsto_matNorm2_pow (A : Matrix (Fin n) (Fin n) ℝ)
    (h : Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0)) :
    ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ < 1 := by
  intro lam hlam
  by_contra hge
  replace hge := not_lt.1 hge
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ A) lam).2 ((mem_spectrum_iff_det (toℂ A) lam).1 hlam)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have hpos : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hS : 0 < ∑ j, ‖w j‖ + 1 := by positivity
  obtain ⟨t, ht⟩ := (h.eventually (gt_mem_nhds (div_pos hpos hS))).exists
  have := norm_toℂ_pow_mulVec_apply_le A t _ (fun i j => abs_apply_le_matNorm2 _ i j) w i
  rw [pow_mulVec_of_mulVec_eq_smul _ lam w hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
    norm_pow] at this
  have h1 : 1 ≤ ‖lam‖ ^ t := one_le_pow₀ hge
  rw [lt_div_iff₀ hS] at ht
  have h2 := matNorm2_nonneg (A ^ t)
  have h3 : 0 ≤ ∑ j, ‖w j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  nlinarith

/-- Helper (no book label, l10:thm:dtmain): the origin of `x(t+1) = Ax(t)` is asymptotically
stable iff `‖Aᵗ‖₂ → 0`. -/
lemma isAsymptoticallyStableDT_linear_iff_tendsto (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStableDT (fun y => A *ᵥ y) Set.univ ↔
      Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨_, δ, hδ, h⟩
    set c := δ / 2
    have hc : 0 < c := by positivity
    have hent : ∀ i j : Fin n, Tendsto (fun t : ℕ => (A ^ t) i j) atTop (𝓝 0) := fun i j => by
      have hx₀ : Real.sqrt ((c • (Pi.single j 1 : Fin n → ℝ)) ⬝ᵥ (c • Pi.single j 1)) < δ := by
        rw [sqrt_dotProduct_smul, abs_of_pos hc]; simp [c]; linarith
      have hb := (h _ hx₀).2
      simp only [iterate_mulVec_eq_pow_mulVec, mulVec_smul, sqrt_dotProduct_smul,
        abs_of_pos hc] at hb
      have hb' := hb.const_mul c⁻¹
      simp only [mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hb'
      refine squeeze_zero_norm (fun t => ?_) hb'
      have : (A ^ t *ᵥ Pi.single j 1) i = (A ^ t) i j := by simp
      rw [Real.norm_eq_abs, ← this]
      exact abs_le_sqrt_dotProduct_self _ i
    have hfrob : Tendsto (fun t : ℕ => Real.sqrt (∑ i, ∑ j, (A ^ t) i j ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℕ => Real.sqrt (∑ i, ∑ j, (A ^ t) i j ^ 2)) atTop
          (𝓝 (Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (0 : ℝ) ^ 2))) :=
        (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
          (hent i j).pow 2).sqrt
      simpa using this
    exact squeeze_zero (fun t => matNorm2_nonneg _) (fun t => matNorm2_le_frob _) hfrob
  · intro h
    obtain ⟨B, hB⟩ := h.bddAbove_range
    refine ⟨(isLyapunovStableDT_linear_iff_pow_bounded A).2 ⟨B, fun t i j =>
      (abs_apply_le_matNorm2 _ i j).trans (hB ⟨t, rfl⟩)⟩, 1, one_pos, fun x₀ _ =>
        ⟨fun _ => Set.mem_univ _, ?_⟩⟩
    simp only [iterate_mulVec_eq_pow_mulVec]
    have h1 : Tendsto (fun t : ℕ => matNorm2 (A ^ t) * Real.sqrt (x₀ ⬝ᵥ x₀)) atTop (𝓝 0) := by
      simpa using h.mul_const (Real.sqrt (x₀ ⬝ᵥ x₀))
    exact squeeze_zero (fun t => Real.sqrt_nonneg _) (fun t => sqrt_mulVec_le_matNorm2 _ _) h1


/-- Helper (no book label, l10:thm:dtmain): entrywise bounds `|xᵢⱼ| ≤ a`, `|yᵢⱼ| ≤ b` give
`|(XY)ᵢⱼ| ≤ n(ab)`. -/
lemma abs_mul_apply_le_of_abs_le (X Y : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (i j : Fin n) :
    |(X * Y) i j| ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l ∈ (Finset.univ : Finset (Fin n)), |X i l * Y l j| ≤ a * b := fun l _ => by
    rw [abs_mul]
    exact mul_le_mul (hX i l) (hY l j) (abs_nonneg _) ((abs_nonneg _).trans (hX i l))
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-- Helper (no book label, l10:thm:dtmain): with `|(Aᵏ)ᵢⱼ| ≤ e` and `|yᵢⱼ| ≤ q`,
`|((Aᵀ)ᵏYAᵏ)ᵢⱼ| ≤ n(n(eq)e)`. -/
lemma abs_transpose_pow_mul_mul_pow_apply_le (A Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (e q : ℝ)
    (hA : ∀ i j, |(A ^ k) i j| ≤ e) (hY : ∀ i j, |Y i j| ≤ q) (i j : Fin n) :
    |(Aᵀ ^ k * Y * A ^ k) i j| ≤ n * (n * (e * q) * e) := by
  refine abs_mul_apply_le_of_abs_le _ _ _ _ (abs_mul_apply_le_of_abs_le _ _ _ _ (fun a b => ?_) hY)
    hA i j
  rw [← transpose_pow, transpose_apply]; exact hA b a

/-- Helper (no book label, l10:thm:dtmain): if `‖Aᵗ‖₂ ≤ Mρᵗ` with `ρ ∈ (0, 1)`, then for every
`Q > 0` the Stein equation `AᵀPA - P = -Q` has the unique solution `P = ∑ (Aᵀ)ᵏQAᵏ`, and
`P = Pᵀ > 0`. -/
lemma stein_solution_of_pow_bound (A : Matrix (Fin n) (Fin n) ℝ) (M ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hM : ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P * A - P = -Q) ∧ P.PosDef ∧
      HasSum (fun k : ℕ => Aᵀ ^ k * Q * A ^ k) P ∧
      ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' * A - P' = -Q → P' = P := by
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  set f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => Aᵀ ^ k * Q * A ^ k with hf
  have hent : ∀ k i j, |(A ^ k) i j| ≤ M * ρ ^ k := fun k i j =>
    (abs_apply_le_matNorm2 _ i j).trans (hM k)
  -- entries of `(Aᵀ)ᵏYAᵏ` decay like `(ρ²)ᵏ`
  have hdecay : ∀ (Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i j : Fin n),
      |(Aᵀ ^ k * Y * A ^ k) i j| ≤ n * (n * (M ^ 2 * matNorm2 Y)) * (ρ ^ 2) ^ k := by
    intro Y k i j
    refine (abs_transpose_pow_mul_mul_pow_apply_le A Y k _ _ (hent k)
      (fun a b => abs_apply_le_matNorm2 Y a b) i j).trans (le_of_eq ?_)
    ring
  have hgeom : Summable fun k : ℕ => (n * (n * (M ^ 2 * matNorm2 Q))) * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hsum : Summable f := by
    refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
    exact Summable.of_norm_bounded hgeom fun k => by
      rw [Real.norm_eq_abs]; exact hdecay Q k i j
  set P := ∑' k, f k
  have hP : HasSum f P := hsum.hasSum
  have hPs : Pᵀ = P := by
    refine (hP.matrix_transpose.unique ?_).symm ▸ rfl
    convert hP using 1
    funext k
    simp only [hf, transpose_mul, transpose_pow, transpose_transpose, hQs, mul_assoc]
  have hshift : HasSum (fun k => f (k + 1)) (P - Q) := by
    have := (hasSum_nat_add_iff' 1).2 hP
    simpa [hf] using this
  have hAPA : Aᵀ * P * A = P - Q := by
    refine ((hP.mul_left Aᵀ).mul_right A).unique ?_
    convert hshift using 1
    funext k
    simp only [hf]
    rw [pow_succ' Aᵀ, pow_succ A]
    simp only [mul_assoc]
  refine ⟨P, ⟨hPs, by rw [hAPA]; abel⟩, ?_, hP, fun P' _ hP' => ?_⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa [IsHermitian] using hPs, fun x hx => ?_⟩
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => x ⬝ᵥ (Y *ᵥ x)
        map_add' := fun Y Z => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Y => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have hL := hP.map L L.continuous_of_finiteDimensional
    have hterm : ∀ k, (L ∘ f) k = (A ^ k *ᵥ x) ⬝ᵥ (Q *ᵥ (A ^ k *ᵥ x)) := fun k => by
      simp only [Function.comp, L, LinearMap.coe_mk, AddHom.coe_mk, hf]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, ← transpose_pow,
        vecMul_transpose]
    have hQx := (posDef_iff_dotProduct_mulVec.1 hQ).2
    have h0 := le_hasSum hL 0 fun k _ => by
      rw [hterm]
      exact (posSemidef_iff_dotProduct_mulVec.1 hQ.posSemidef).2 _
    rw [hterm, pow_zero, one_mulVec] at h0
    have h1 : 0 < x ⬝ᵥ (Q *ᵥ x) := by simpa using hQx hx
    exact lt_of_lt_of_le h1 h0
  · set D := P' - P
    have hD : Aᵀ * D * A = D := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, hAPA]
      rw [sub_eq_iff_eq_add] at hP'
      rw [hP']; abel
    have hDk : ∀ k, Aᵀ ^ k * D * A ^ k = D := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ, show Aᵀ * Aᵀ ^ k * D * (A ^ k * A) =
          Aᵀ * (Aᵀ ^ k * D * A ^ k) * A by simp only [mul_assoc], ih, hD]
    have hD0 : ∀ i j, D i j = 0 := by
      intro i j
      have hlim : Tendsto (fun k : ℕ => n * (n * (M ^ 2 * matNorm2 D)) * (ρ ^ 2) ^ k) atTop
          (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by nlinarith : ρ ^ 2 < 1)).const_mul (n * (n * (M ^ 2 * matNorm2 D)))
      have : |D i j| ≤ 0 := ge_of_tendsto' hlim fun k => by
        calc |D i j| = |(Aᵀ ^ k * D * A ^ k) i j| := by rw [hDk k]
          _ ≤ _ := hdecay D k i j
      exact abs_nonpos_iff.1 this
    have : D = 0 := by ext i j; exact hD0 i j
    exact sub_eq_zero.1 this

/-- Helper (no book label, l10:thm:dtmain): if `P > 0`, `Q > 0` solve `AᵀPA - P = -Q`, then
`‖Aᵗ‖₂ → 0`. -/
lemma tendsto_matNorm2_pow_of_stein (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hQ : Q.PosDef) (hPQ : Aᵀ * P * A - P = -Q) :
    Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine tendsto_const_nhds.congr fun t => le_antisymm ?_ (matNorm2_nonneg _) |>.symm
    exact matNorm2_le_of_bound _ 0 le_rfl fun v => by simp
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨eP, heP⟩ := exists_charpoly_eq_prod_of_symm P hPs
  obtain ⟨eQ, heQ⟩ := exists_charpoly_eq_prod_of_symm Q hQs
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs eP heP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs eQ heQ
  have hmin := ciInf_pos_of_forall_pos hn eP ((definite_eigenvalue_test P hPs eP heP).1.1 hP)
  have hmax : 0 < ⨆ i, eP i := hmin.trans_le (ciInf_le_ciSup_fin hn eP)
  have hqmin := ciInf_pos_of_forall_pos hn eQ ((definite_eigenvalue_test Q hQs eQ heQ).1.1 hQ)
  set pmin := ⨅ i, eP i
  set pmax := ⨆ i, eP i
  set qmin := ⨅ i, eQ i
  set r := max 0 (1 - qmin / pmax) with hr
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt one_pos (by have := div_pos hqmin hmax; linarith)
  have hxx : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hAPA : Aᵀ * P * A = P - Q := by rw [sub_eq_iff_eq_add] at hPQ; rw [hPQ]; abel
  have hstep : ∀ x : Fin n → ℝ, (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) ≤ r * (x ⬝ᵥ (P *ᵥ x)) := by
    intro x
    have he : (A *ᵥ x) ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ (P *ᵥ x) - x ⬝ᵥ (Q *ᵥ x) := by
      rw [← dotProduct_sub, ← sub_mulVec, ← hAPA, ← mulVec_mulVec,
        ← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]
    rw [he]
    have h1 := (hbQ x).1
    have h2 := (hb x).2
    have h3 : qmin / pmax * (x ⬝ᵥ (P *ᵥ x)) ≤ qmin * (x ⬝ᵥ x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hmax]; nlinarith
    have h4 : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by nlinarith [(hb x).1, hxx x]
    have h5 : (1 - qmin / pmax) * (x ⬝ᵥ (P *ᵥ x)) ≤ r * (x ⬝ᵥ (P *ᵥ x)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) h4
    nlinarith
  have hpow : ∀ (t : ℕ) (x : Fin n → ℝ),
      (A ^ t *ᵥ x) ⬝ᵥ (P *ᵥ (A ^ t *ᵥ x)) ≤ r ^ t * (x ⬝ᵥ (P *ᵥ x)) := by
    intro t
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [pow_succ', ← mulVec_mulVec, pow_succ']
      refine (hstep _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih x) hr0
  have hbd : ∀ t : ℕ, matNorm2 (A ^ t) ≤ Real.sqrt (r ^ t * (pmax / pmin)) := by
    intro t
    refine matNorm2_le_of_bound _ _ (Real.sqrt_nonneg _) fun x => ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := (hb (A ^ t *ᵥ x)).1
    have h2 := (hb x).2
    have h3 := hpow t x
    have hx := hxx x
    have h4 : pmin * ((A ^ t *ᵥ x) ⬝ᵥ (A ^ t *ᵥ x)) ≤ r ^ t * pmax * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr0 t)
      nlinarith
    rw [show r ^ t * (pmax / pmin) * (x ⬝ᵥ x) = r ^ t * pmax * (x ⬝ᵥ x) / pmin by ring,
      le_div_iff₀ hmin]
    linarith
  have hlim : Tendsto (fun t : ℕ => Real.sqrt (r ^ t * (pmax / pmin))) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (pmax / pmin)).sqrt
    simpa using this
  exact squeeze_zero (fun t => matNorm2_nonneg _) hbd hlim

/-- `l10:thm:dtmain` (part: equivalences) For `A ∈ ℝⁿˣⁿ` the following are equivalent: (i) the
origin of `x(t+1) = Ax(t)` is asymptotically stable; (ii) `‖A^t‖₂ → 0`; (iii) every eigenvalue
has `|λ| < 1`; (iv) for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with `AᵀPA - P = -Q`, and
`P > 0`; it is `P = ∑_{k ≥ 0} (Aᵀ)^kQA^k`; (v) there exist `P = Pᵀ > 0`, `Q = Qᵀ > 0` with
`AᵀPA - P = -Q`. And when (ii) holds, `‖A^t‖₂ ≤ Mρ^t` for some `M ≥ 1`, `ρ ∈ (0, 1)`.
DECISION: `List.TFAE`; the series as a `HasSum` in (iv); "and then" of (ii) as a separate
conjunct. -/
theorem tfae_isAsymptoticallyStableDT_linear (A : Matrix (Fin n) (Fin n) ℝ) :
    List.TFAE
      [IsAsymptoticallyStableDT (fun y => A *ᵥ y) Set.univ,
        Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0),
        ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ < 1,
        ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
          ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P * A - P = -Q) ∧ P.PosDef ∧
            HasSum (fun k : ℕ => Aᵀ ^ k * Q * A ^ k) P ∧
            ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' * A - P' = -Q → P' = P,
        ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ Q.PosDef ∧ Aᵀ * P * A - P = -Q] ∧
    (Tendsto (fun t : ℕ => matNorm2 (A ^ t)) atTop (𝓝 0) →
      ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t) := by
  refine ⟨?_, fun h => matNorm2_pow_le_of_spectrum_lt_one A
    (spectrum_lt_one_of_tendsto_matNorm2_pow A h)⟩
  tfae_have 1 ↔ 2 := isAsymptoticallyStableDT_linear_iff_tendsto A
  tfae_have 2 → 3 := spectrum_lt_one_of_tendsto_matNorm2_pow A
  tfae_have 3 → 4 := fun h Q hQ => by
    obtain ⟨M, ρ, -, hρ0, hρ1, hM⟩ := matNorm2_pow_le_of_spectrum_lt_one A h
    exact stein_solution_of_pow_bound A M ρ hρ0 hρ1 hM Q hQ
  tfae_have 4 → 5 := fun h => by
    obtain ⟨P, ⟨-, hPQ⟩, hP, -⟩ := h 1 Matrix.PosDef.one
    exact ⟨P, 1, hP, Matrix.PosDef.one, hPQ⟩
  tfae_have 5 → 2 := by
    rintro ⟨P, Q, hP, hQ, hPQ⟩
    exact tendsto_matNorm2_pow_of_stein A P Q hP hQ hPQ
  tfae_finish

/-- `l10:thm:dtmain` (part: stability) The origin of `x(t+1) = Ax(t)` is stable iff `|λ| ≤ 1` for
every eigenvalue and every eigenvalue with `|λ| = 1` is semisimple. -/
theorem isLyapunovStableDT_linear_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableDT (fun y => A *ᵥ y) Set.univ ↔
      (∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ ≤ 1) ∧
      ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ = 1 → IsSemisimpleEigenvalue (toℂ A) lam := by
  rw [isLyapunovStableDT_linear_iff_pow_bounded]
  constructor
  · rintro ⟨B, hB⟩
    have hbd := fun t => norm_toℂ_pow_mulVec_apply_le A t B (hB t)
    refine ⟨fun lam hlam => ?_, fun lam hlam hre => ?_⟩
    · by_contra hgt
      replace hgt := not_le.1 hgt
      obtain ⟨w, hw0, hw⟩ :=
        (exists_mulVec_eq_smul_iff_det (toℂ A) lam).2 ((mem_spectrum_iff_det (toℂ A) lam).1 hlam)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
      have htend : Tendsto (fun t : ℕ => ‖lam‖ ^ t * ‖w i‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (norm_pos_iff.2 hi)
      obtain ⟨t, ht⟩ := (htend.eventually_gt_atTop (B * ∑ j, ‖w j‖)).exists
      have := hbd t w i
      rw [pow_mulVec_of_mulVec_eq_smul _ lam w hw t, Pi.smul_apply, smul_eq_mul, norm_mul,
        norm_pow] at this
      linarith
    · by_contra hss
      obtain ⟨w, hw2, hw1⟩ := exists_defective_vec (toℂ A) lam hss
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hw1
      set u := (toℂ A - lam • 1) *ᵥ w
      have hlow : ∀ t : ℕ, ((t : ℝ) + 1) * ‖u i‖ - ‖w i‖ ≤ B * ∑ j, ‖w j‖ := by
        intro t
        have := hbd (t + 1) w i
        rw [pow_succ_mulVec_of_sq_mulVec_eq_zero _ lam w hw2 t] at this
        set v := lam ^ (t + 1) • w + (((t + 1 : ℕ) : ℂ) * lam ^ t) • u with hv
        have h2 : ‖(((t + 1 : ℕ) : ℂ) * lam ^ t) • u i‖ ≤ ‖v i‖ + ‖lam ^ (t + 1) • w i‖ := by
          calc ‖(((t + 1 : ℕ) : ℂ) * lam ^ t) • u i‖ = ‖v i - lam ^ (t + 1) • w i‖ := by
                simp [hv]
            _ ≤ _ := norm_sub_le _ _
        rw [norm_smul, norm_mul, norm_pow, hre, one_pow, mul_one, norm_smul, norm_pow, hre,
          one_pow, one_mul, Complex.norm_natCast] at h2
        push_cast at h2 this
        exact (sub_le_iff_le_add.2 h2).trans (by simpa [u] using this)
      have hu : 0 < ‖u i‖ := norm_pos_iff.2 hi
      obtain ⟨t, ht⟩ := exists_nat_gt ((|B * ∑ j, ‖w j‖| + ‖w i‖ + 1) / ‖u i‖)
      have := hlow t
      rw [div_lt_iff₀ hu] at ht
      nlinarith [le_abs_self (B * ∑ j, ‖w j‖)]
  · rintro ⟨hle, hss⟩
    have hb := exists_bound_pow_mulVec (toℂ A) fun μ hμ => by
      rcases (hle μ hμ).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.le, hss μ hμ h⟩
    choose C hC using fun j : Fin n => hb (Pi.single j 1)
    refine ⟨∑ j, |C j|, fun t i j => ?_⟩
    rw [abs_pow_apply_eq_norm_toℂ]
    exact (norm_le_pi_norm _ i).trans ((hC j t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))))

/-- Helper (no book label, l10:ex:familiar): `‖diag(a, b)v‖₂ ≤ a‖v‖₂` when `|b| ≤ a`. -/
lemma sqrt_diag_two_mulVec_le (a b : ℝ) (ha : 0 ≤ a) (hb : |b| ≤ a) (v : Fin 2 → ℝ) :
    Real.sqrt ((diagonal ![a, b] *ᵥ v) ⬝ᵥ (diagonal ![a, b] *ᵥ v)) ≤ a * Real.sqrt (v ⬝ᵥ v) := by
  rw [show a * Real.sqrt (v ⬝ᵥ v) = Real.sqrt (a ^ 2 * (v ⬝ᵥ v)) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]]
  refine Real.sqrt_le_sqrt ?_
  have hb2 : b ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  simp
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 0)]

/-- Helper (no book label, l10:ex:integral): with integrability,
`∫_0^∞ ((2q₀ - q₁) + (2q₁ - 2q₂)t + 2q₂t²)e^{-2t} dt = q₀` when the polynomial is nonnegative on
`t > 0`. -/
lemma integral_poly_mul_exp_neg_two (q0 q1 q2 : ℝ)
    (hpos : ∀ t : ℝ, 0 < t → 0 ≤ (2 * q0 - q1) + (2 * q1 - 2 * q2) * t + 2 * q2 * t ^ 2) :
    IntegrableOn (fun t : ℝ => ((2 * q0 - q1) + (2 * q1 - 2 * q2) * t + 2 * q2 * t ^ 2) *
      Real.exp (-2 * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), ((2 * q0 - q1) + (2 * q1 - 2 * q2) * t + 2 * q2 * t ^ 2) *
      Real.exp (-2 * t)) = q0 := by
  set G : ℝ → ℝ := fun t => -((q0 + q1 * t + q2 * t ^ 2) * Real.exp (-2 * t))
  have hG : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G
      (((2 * q0 - q1) + (2 * q1 - 2 * q2) * t + 2 * q2 * t ^ 2) * Real.exp (-2 * t)) t :=
    fun t _ => by
      have h1 : HasDerivAt (fun t : ℝ => q0 + q1 * t + q2 * t ^ 2) (q1 + q2 * (2 * t)) t := by
        have := ((hasDerivAt_id t).const_mul q1).const_add q0 |>.add
          ((hasDerivAt_pow 2 t).const_mul q2)
        convert this using 1
        · funext s; simp
        · simp
      have h2 := (h1.mul (hasDerivAt_exp_const_mul (-2) t)).neg
      convert h2 using 1; ring
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h : ∀ k : ℕ, Tendsto (fun t : ℝ => t ^ k * Real.exp (-2 * t)) atTop (𝓝 0) := fun k => by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k 2 two_pos
    have := (((h 0).const_mul q0).add ((h 1).const_mul q1)).add ((h 2).const_mul q2)
    have := this.neg
    simp only [mul_zero, add_zero, neg_zero] at this
    refine this.congr fun t => ?_
    simp only [G]; ring
  have hp : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ ((2 * q0 - q1) + (2 * q1 - 2 * q2) * t + 2 * q2 * t ^ 2) * Real.exp (-2 * t) :=
    fun t ht => mul_nonneg (hpos t ht) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hG hp hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG hp hlim]
  simp [G]

/-- Helper (no book label, l10:ex:integral): `[a b; b d] > 0` when `a > 0` and `ad - b² > 0`. -/
lemma posDef_fin_two_of (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b * b) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    refine (mul_pos_iff_of_pos_left ha).1 ?_
    have e : a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1)) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b * b) * x 1 ^ 2 := by ring
    rw [e]
    rcases hx' with h | h
    · by_cases h1 : x 1 = 0
      · rw [h1]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' h)]
      · have := sq_pos_of_ne_zero h1; positivity
    · have := sq_pos_of_ne_zero h; positivity

/-- Helper (no book label, l10:ex:cost): `∫_0^∞ e^{-at} dt = 1/a` for `a > 0`, with
integrability. -/
lemma integral_exp_neg_mul_Ioi (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t)) = 1 / a := by
  refine ⟨integrableOn_exp_mul_Ioi (by linarith) 0, ?_⟩
  rw [integral_exp_mul_Ioi (by linarith)]
  field_simp
  simp

/-- Helper (no book label, l10:ex:identity): `χ_M = (X - a)(X - b)` for a `2 × 2` matrix with
`tr M = a + b`, `det M = ab`. -/
lemma charpoly_fin_two_eq_mul {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (h1 : M.trace = a + b) (h2 : M.det = a * b) :
    M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [charpoly_fin_two, h1, h2, Polynomial.C_add, Polynomial.C_mul]; ring

/-- Helper (no book label, l10:ex:identity): `e^{At}` for `A = [-2 1; 0 -3]`. -/
lemma upperTri_expm (t : ℝ) :
    expm !![-2, 1; 0, -3] t =
      !![Real.exp (-2 * t), Real.exp (-2 * t) - Real.exp (-3 * t); 0, Real.exp (-3 * t)] := by
  refine expm_eq_of_hasDerivAt_entries _ (fun s =>
    !![Real.exp (-2 * s), Real.exp (-2 * s) - Real.exp (-3 * s); 0, Real.exp (-3 * s)]) ?_ ?_ t
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j s
    have h2 := hasDerivAt_exp_const_mul (-2) s
    have h3 := hasDerivAt_exp_const_mul (-3) s
    fin_cases i <;> fin_cases j
    · exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv
        (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    · exact ((h2.sub h3).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp)).congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp)).congr_deriv
        (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    · exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv
        (by simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Helper (no book label, l10:ex:identity): no bound `e^{-at} ≤ Me^{-μt}` for all `t ≥ 0`
when `μ > a`. -/
lemma false_of_exp_le_mul_exp (a μ M : ℝ) (h : a < μ)
    (hb : ∀ t, 0 ≤ t → Real.exp (-a * t) ≤ M * Real.exp (-μ * t)) : False := by
  set t := (|M| + 1) / (μ - a)
  have ht : 0 ≤ t := by positivity
  have h1 := hb t ht
  have he : Real.exp (-a * t) = Real.exp ((μ - a) * t) * Real.exp (-μ * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [he] at h1
  have h2 := le_of_mul_le_mul_right h1 (Real.exp_pos _)
  have h3 := Real.add_one_le_exp ((μ - a) * t)
  have h4 : (μ - a) * t = |M| + 1 := by simp only [t]; field_simp
  rw [h4] at h3 h2
  linarith [le_abs_self M]

/-- Helper (no book label, l10:ex:identity): `min(a, b) = a` for `a ≤ b`. -/
lemma ciInf_fin_two (a b : ℝ) (h : a ≤ b) : (⨅ i, ![a, b] i) = a :=
  le_antisymm (ciInf_le (Set.finite_range _).bddBelow 0)
    (le_ciInf fun i => by fin_cases i <;> simp [h])

/-- Helper (no book label, l10:ex:identity): `max(a, b) = b` for `a ≤ b`. -/
lemma ciSup_fin_two (a b : ℝ) (h : a ≤ b) : (⨆ i, ![a, b] i) = b :=
  le_antisymm (ciSup_le fun i => by fin_cases i <;> simp [h])
    (by simpa using le_ciSup (f := ![a, b]) (Set.finite_range _).bddAbove 1)

open Set in
/-- Helper (no book label, l10:ex:epidemic): a scalar solution of `ẏ = g(t)y` (`g` continuous)
that vanishes at `a` vanishes on `[a, b]`. -/
lemma eq_zero_on_Icc_of_hasDerivWithinAt_mul_self (y g : ℝ → ℝ) (a b : ℝ)
    (hg : ContinuousOn g (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt y (g t * y t) (Ici t) t) (h0 : y a = 0) :
    ∀ t ∈ Icc a b, y t = 0 := by
  rcases le_or_gt a b with hab | hab
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) (not_le.2 hab)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg
  have hlip : ∀ t ∈ Ico a b, LipschitzOnWith (Real.toNNReal K) (fun z : ℝ => g t * z) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have := hK t (Ico_subset_Icc_self ht)
    rw [Real.norm_eq_abs] at this
    exact this.trans (Real.le_coe_toNNReal K)
  have := ODE_solution_unique_of_mem_Icc_right (v := fun t z => g t * z) (s := fun _ => univ)
    (f := y) (g := fun _ => (0 : ℝ)) hlip hy hd (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ))
    (fun _ _ => mem_univ _) h0
  exact fun t ht => this ht

open Set in
/-- Helper (no book label, l10:ex:epidemic): a scalar solution of `ẏ = g(t)y` on `[0, ∞)`
(`g` continuous) with `y(0) ≥ 0` stays nonnegative. -/
lemma nonneg_of_hasDerivWithinAt_mul_self (y g : ℝ → ℝ) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt y (g t * y t) (Ici 0) t) (h0 : 0 ≤ y 0) :
    ∀ t, 0 ≤ t → 0 ≤ y t := by
  have hy : ContinuousOn y (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  intro t ht
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨c, hc, hyc⟩ : ∃ c ∈ Icc 0 t, y c = 0 :=
    intermediate_value_Icc' ht (hy.mono Icc_subset_Ici_self) ⟨hneg.le, h0⟩
  have hsub : Icc c t ⊆ Ici 0 := fun s hs => hc.1.trans hs.1
  have := eq_zero_on_Icc_of_hasDerivWithinAt_mul_self y g c t (hg.mono hsub) (hy.mono hsub)
    (fun s hs => (hd s (hc.1.trans hs.1)).mono (Ici_subset_Ici.2 (hc.1.trans hs.1)))
    hyc t ⟨hc.2, le_rfl⟩
  linarith

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 11 (Stability of Time-Varying Linear Systems)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The stability notions it uses are new
(`IsLyapunovStableLTV`, `IsUniformlyStableLTV`, `IsAsymptoticallyStableLTV`,
`IsUniformlyAsymptoticallyStableLTV`, `IsExponentiallyStableLTV`,
`IsUniformlyExponentiallyStableLTV`, `IsUniformlyBoundedPosDef`, `IsUniformlyStableDTLTV`,
`IsUniformlyExponentiallyStableDTLTV`) and in the library (module `Stability/LTV`).

No standing assumption is recorded for the chapter. Conventions (`conv-ltv-stability`):
- `ẋ = A(t)x` lives on `t ≥ 0`; the §8.2 standing assumption (approved `conv-ltv-coefficients`) is
  the hypothesis `IsPiecewiseContinuousOn (Set.Ici 0) A` (or `ContinuousOn A (Set.Ici 0)` where the
  book asks for continuity, or `IsPeriodicLTV A T`); a solution from `t₀` is
  `IsLTVSolutionOn (Set.Ici t₀) A x` (Ch. 8); `Φ(t, τ)` is `stm A t τ`, `‖Φ(t, τ)‖₂` the approved
  `matNorm2 (stm A t τ)`; Euclidean norms `√(x ⬝ᵥ x)` (approved `conv-norms-Rn`);
- the matrix inequalities `M ≤ N` between symmetric matrix functions (`ηI ≤ P(t)`,
  `AᵀP + PA + Ṗ ≤ -νI`) are quadratic forms, `∀ x, x ⬝ᵥ (M *ᵥ x) ≤ x ⬝ᵥ (N *ᵥ x)`;
  "`P` differentiable" is a derivative function `P'` with `HasDerivWithinAt P (P' t) (Set.Ici 0) t`
  for `t ≥ 0` (matrix derivative in the local `linftyOp` norm, as Ch. 8);
- discrete time is `ℤ`, `Φ(t, τ)` the approved `dtSTM`, solutions written out
  (approved `conv-dtltv-solution`);
- LTI facts use the approved `expm`, `IsHurwitz`, `IsSchur`, `IsSemisimpleEigenvalue`, `algMult`,
  `monodromy`, Floquet multipliers `spectrum ℂ (toℂ (monodromy A T))` (`conv-floquet`), and
  `λ_min`, `λ_max` through eigenvalue lists (`conv-lyapunov-equation`); approximations `≈` to half a
  unit in the last printed digit (`conv-approx`).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Real
open Polynomial (X C)

namespace LinearSystemsBook.Ch11

open LinearSystems

variable {n : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 11.1 Why eigenvalues are not enough -/

namespace FamilylyapEx

/-- Helper (l11:ex:family): the family `A_a(t)`. -/
noncomputable def famA (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
    -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]

/-- Helper (l11:ex:family): the rotation `e^{-tS}`. -/
noncomputable def famR (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]

/-- Helper (l11:ex:family): the fundamental matrix `Φ(t, 0)`. -/
noncomputable def famPhi (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp ((a - 1) * t) * Real.cos t, Real.exp (-t) * Real.sin t;
    -(Real.exp ((a - 1) * t) * Real.sin t), Real.exp (-t) * Real.cos t]

set_option linter.flexible false in
/-- Helper (l11:ex:family): `A_a` is continuous. -/
theorem famA_continuous (a : ℝ) : Continuous (famA a) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [famA] <;> fun_prop

/-- Helper (l11:ex:family): `A_a` is piecewise continuous. -/
theorem famA_pwc (a : ℝ) (I : Set ℝ) : IsPiecewiseContinuousOn I (famA a) :=
  isPiecewiseContinuousOn_of_continuousOn (famA_continuous a).continuousOn

/-- Helper (l11:ex:family): a function with a derivative everywhere solves on any `I`. -/
theorem fam_isLTVSolutionOn_of_hasDerivAt {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} (h : ∀ t, HasDerivAt x (A t *ᵥ x t) t) :
    IsLTVSolutionOn I A x :=
  ⟨(continuous_iff_continuousAt.2 fun t => (h t).continuousAt).continuousOn, ∅,
    fun _ _ => by simp, fun t _ _ => (h t).hasDerivWithinAt⟩

/-- Helper (l11:ex:family): the growing solution `e^{(a-1)t}(cos t, -sin t)`. -/
theorem fam_hasDerivAt_xg (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t])
      (famA a t *ᵥ (Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t])) t := by
  have hE : HasDerivAt (fun t => Real.exp ((a - 1) * t)) (Real.exp ((a - 1) * t) * (a - 1)) t := by
    simpa using ((hasDerivAt_id t).const_mul (a - 1)).exp
  have h := hE.smul (hasDerivAt_vecCons_fin_two (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg)
  refine h.congr_deriv ?_
  ext i
  fin_cases i
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-a) * Real.exp ((a - 1) * t) * Real.cos t * Real.sin_sq_add_cos_sq t
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination a * Real.exp ((a - 1) * t) * Real.sin t * Real.sin_sq_add_cos_sq t

/-- Helper (l11:ex:family): the decaying solution `e^{-t}(sin t, cos t)`. -/
theorem fam_hasDerivAt_xd (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t) • ![Real.sin t, Real.cos t])
      (famA a t *ᵥ (Real.exp (-t) • ![Real.sin t, Real.cos t])) t := by
  have hE : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * (-1)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h := hE.smul (hasDerivAt_vecCons_fin_two (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t))
  refine h.congr_deriv ?_
  ext i
  fin_cases i
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Helper (l11:ex:family): `Φ(·, 0)` solves `Ẋ = A_a(t)X`. -/
theorem famPhi_matSol (a : ℝ) (I : Set ℝ) : IsLTVMatSolutionOn I (famA a) (famPhi a) := by
  intro j
  fin_cases j
  · have e : (fun t i => famPhi a t i 0) =
        fun t : ℝ => Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t] := by
      funext t i; fin_cases i <;> simp [famPhi]
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact fam_isLTVSolutionOn_of_hasDerivAt (fam_hasDerivAt_xg a)
  · have e : (fun t i => famPhi a t i 1) =
        fun t : ℝ => Real.exp (-t) • ![Real.sin t, Real.cos t] := by
      funext t i; fin_cases i <;> simp [famPhi]
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact fam_isLTVSolutionOn_of_hasDerivAt (fam_hasDerivAt_xd a)

set_option linter.flexible false in
/-- Helper (l11:ex:family): `Φ(t, t₀) = e^{-tS} diag(e^{(a-1)(t-t₀)}, e^{-(t-t₀)}) e^{t₀S}`. -/
theorem stm_famA (a t t₀ : ℝ) :
    stm (famA a) t t₀ = famR t *
      !![Real.exp ((a - 1) * (t - t₀)), 0; 0, Real.exp (-(t - t₀))] * (famR t₀)ᵀ := by
  set K : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.exp (-((a - 1) * t₀)) * Real.cos t₀, -(Real.exp (-((a - 1) * t₀)) * Real.sin t₀);
      Real.exp t₀ * Real.sin t₀, Real.exp t₀ * Real.cos t₀] with hK
  have hZ : ∀ s, famPhi a s * K = famR s *
      !![Real.exp ((a - 1) * (s - t₀)), 0; 0, Real.exp (-(s - t₀))] * (famR t₀)ᵀ := by
    intro s
    have e1 : Real.exp ((a - 1) * (s - t₀)) =
        Real.exp ((a - 1) * s) * Real.exp (-((a - 1) * t₀)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(s - t₀)) = Real.exp (-s) * Real.exp t₀ := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [famPhi, famR, hK, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hY : IsLTVMatSolutionOn Set.univ (famA a) (fun s => famPhi a s * K) :=
    (famPhi_matSol a Set.univ).mul K
  have h := ltvMatSolution_eq_stm_mul Set.ordConnected_univ (famA_pwc a Set.univ)
    (Set.mem_univ t₀) hY (Set.mem_univ t)
  have h1 : famPhi a t₀ * K = 1 := by
    rw [hZ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [famR, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination Real.sin_sq_add_cos_sq t₀
  rw [h1, Matrix.mul_one, hZ] at h
  exact h.symm

/-- Helper (l11:ex:family): `‖e^{-tS}De^{t₀S}v‖₂² = p²u₀² + q²u₁²`, `u = e^{t₀S}v`. -/
theorem fam_rotDiag_sq (p q t t₀ : ℝ) (v : Fin 2 → ℝ) :
    ((famR t * !![p, 0; 0, q] * (famR t₀)ᵀ) *ᵥ v) ⬝ᵥ
      ((famR t * !![p, 0; 0, q] * (famR t₀)ᵀ) *ᵥ v) =
      p ^ 2 * (Real.cos t₀ * v 0 - Real.sin t₀ * v 1) ^ 2 +
        q ^ 2 * (Real.sin t₀ * v 0 + Real.cos t₀ * v 1) ^ 2 := by
  simp [famR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  linear_combination (p ^ 2 * (Real.cos t₀ * v 0 - Real.sin t₀ * v 1) ^ 2 +
    q ^ 2 * (Real.sin t₀ * v 0 + Real.cos t₀ * v 1) ^ 2) * Real.sin_sq_add_cos_sq t

/-- Helper (l11:ex:family): `‖v‖₂² = u₀² + u₁²` for the rotated `u`. -/
theorem fam_rot_norm_sq (t₀ : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ v = (Real.cos t₀ * v 0 - Real.sin t₀ * v 1) ^ 2 +
      (Real.sin t₀ * v 0 + Real.cos t₀ * v 1) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two]
  linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * Real.sin_sq_add_cos_sq t₀

set_option linter.flexible false in
/-- Helper (l11:ex:family): `‖e^{-tS}diag(p, q)e^{t₀S}‖₂ = max(p, q)` for `p, q ≥ 0`. -/
theorem fam_matNorm2_rotDiag (p q t t₀ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    matNorm2 (famR t * !![p, 0; 0, q] * (famR t₀)ᵀ) = max p q := by
  have hm : 0 ≤ max p q := le_max_of_le_left hp
  have hp2 : p ^ 2 ≤ max p q ^ 2 := pow_le_pow_left₀ hp (le_max_left _ _) 2
  have hq2 : q ^ 2 ≤ max p q ^ 2 := pow_le_pow_left₀ hq (le_max_right _ _) 2
  have hsc := Real.sin_sq_add_cos_sq t₀
  rcases le_total q p with hpq | hpq
  · refine matNorm2_eq_of_bound _ _ (fun v => ?_) ![Real.cos t₀, -Real.sin t₀] ?_ ?_
    · rw [fam_rotDiag_sq, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _), fam_rot_norm_sq t₀ v]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg (Real.cos t₀ * v 0 - Real.sin t₀ * v 1)),
        mul_le_mul_of_nonneg_right hq2 (sq_nonneg (Real.sin t₀ * v 0 + Real.cos t₀ * v 1))]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      rw [h0, h1] at hsc
      norm_num at hsc
    · rw [fam_rotDiag_sq, fam_rot_norm_sq t₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : Real.cos t₀ * Real.cos t₀ - Real.sin t₀ * -Real.sin t₀ = 1 := by
        linear_combination hsc
      have e2 : Real.sin t₀ * Real.cos t₀ + Real.cos t₀ * -Real.sin t₀ = 0 := by ring
      rw [e1, e2, max_eq_left hpq]
      simp [Real.sqrt_sq hp]
  · refine matNorm2_eq_of_bound _ _ (fun v => ?_) ![Real.sin t₀, Real.cos t₀] ?_ ?_
    · rw [fam_rotDiag_sq, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _), fam_rot_norm_sq t₀ v]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg (Real.cos t₀ * v 0 - Real.sin t₀ * v 1)),
        mul_le_mul_of_nonneg_right hq2 (sq_nonneg (Real.sin t₀ * v 0 + Real.cos t₀ * v 1))]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      rw [h0, h1] at hsc
      norm_num at hsc
    · rw [fam_rotDiag_sq, fam_rot_norm_sq t₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : Real.sin t₀ * Real.sin t₀ + Real.cos t₀ * Real.cos t₀ = 1 := by
        linear_combination hsc
      have e2 : Real.cos t₀ * Real.sin t₀ - Real.sin t₀ * Real.cos t₀ = 0 := by ring
      rw [e1, e2, max_eq_right hpq]
      simp [Real.sqrt_sq hq]

/-- Helper (l11:ex:familylyap): the quadratic form of `A_aᵀ + A_a`. -/
theorem fam_quad (a t : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (((famA a t)ᵀ * 1 + 1 * famA a t + 0) *ᵥ x) =
      -2 * (x ⬝ᵥ x) + 2 * a * (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 := by
  rw [Matrix.mul_one, Matrix.one_mul, add_zero]
  simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

set_option linter.flexible false in
/-- Helper (l11:ex:family): a real `2 × 2` matrix with negative trace and positive determinant
is Hurwitz. -/
theorem fam_isHurwitz_of_trace_det (B : Matrix (Fin 2) (Fin 2) ℝ) (htr : B.trace < 0)
    (hdet : 0 < B.det) : IsHurwitz B := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  have hmap : (toℂ B).charpoly = B.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map B Complex.ofRealHom
  rw [hmap, Matrix.charpoly_fin_two] at hμ
  simp [Polynomial.IsRoot] at hμ
  have h1 := congrArg Complex.re hμ
  have h2 := congrArg Complex.im hμ
  simp [sq, Complex.mul_re, Complex.mul_im] at h1 h2
  by_contra hx
  push Not at hx
  have hy : μ.im = 0 := by
    have : μ.im * (2 * μ.re - B.trace) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [hy] at h1
  nlinarith

end FamilylyapEx

namespace FamilyEx

open FamilylyapEx

set_option linter.flexible false in
/-- Helper (l11:ex:family): `e^{θS} = [cos θ, -sin θ; sin θ, cos θ]` for `S = [0, -1; 1, 0]`. -/
theorem fam2_expm_S (θ : ℝ) :
    expm !![0, -1; 1, 0] θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  refine expm_eq_of_hasDerivAt_entries _
    (fun θ => !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) ?_ (fun i j t => ?_) θ
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact Real.hasDerivAt_cos t
  · exact (Real.hasDerivAt_sin t).neg
  · exact Real.hasDerivAt_sin t
  · exact Real.hasDerivAt_cos t

set_option linter.flexible false in
/-- Helper (l11:ex:family): `e^{Âs} = diag(e^{(a-1)s}, e^{-s})` for `Â = diag(a - 1, -1)`. -/
theorem fam2_expm_Ah (a s : ℝ) :
    expm !![a - 1, 0; 0, -1] s = !![Real.exp ((a - 1) * s), 0; 0, Real.exp (-s)] := by
  refine expm_eq_of_hasDerivAt_entries _
    (fun s => !![Real.exp ((a - 1) * s), 0; 0, Real.exp (-s)]) ?_ (fun i j t => ?_) s
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first
    | exact hasDerivAt_const _ _
    | simpa [mul_comm] using ((hasDerivAt_id t).const_mul (a - 1)).exp
    | simpa using (hasDerivAt_id t).neg.exp


/-- Helper (l11:ex:family): `tr A_a(t) = a - 2`. -/
theorem fam2_trace (a t : ℝ) : (famA a t).trace = a - 2 := by
  simp only [famA, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination a * Real.cos_sq_add_sin_sq t

/-- Helper (l11:ex:family): `det A_a(t) = 2 - a`. -/
theorem fam2_det (a t : ℝ) : (famA a t).det = 2 - a := by
  simp only [famA, Matrix.det_fin_two_of]
  linear_combination (-a) * Real.cos_sq_add_sin_sq t

/-- Helper (l11:ex:family): `μ` is an eigenvalue of `A_a(t)` iff `μ² - (a - 2)μ + (2 - a) = 0`. -/
theorem fam2_mem_spectrum (a t : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (toℂ (famA a t)) ↔
      μ ^ 2 - ((a - 2 : ℝ) : ℂ) * μ + ((2 - a : ℝ) : ℂ) = 0 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmap : (toℂ (famA a t)).charpoly = (famA a t).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map _ Complex.ofRealHom
  rw [hmap, Matrix.charpoly_fin_two, fam2_trace, fam2_det]
  simp [Polynomial.IsRoot]

/-- Helper (l11:ex:family): the spectrum of `A_a(t)` for a square root `s` of `a² - 4`. -/
theorem fam2_spectrum (a t : ℝ) (s : ℂ) (hs : s ^ 2 = ((a ^ 2 - 4 : ℝ) : ℂ)) :
    spectrum ℂ (toℂ (famA a t)) =
      {(((a - 2 : ℝ) : ℂ) + s) / 2, (((a - 2 : ℝ) : ℂ) - s) / 2} := by
  ext μ
  rw [fam2_mem_spectrum, Set.mem_insert_iff, Set.mem_singleton_iff]
  push_cast at hs ⊢
  have hf : μ ^ 2 - (a - 2) * μ + (2 - a) =
      (μ - ((a - 2) + s) / 2) * (μ - ((a - 2) - s) / 2) := by
    linear_combination (1 / 4 : ℂ) * hs
  rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Helper (l11:ex:family): for `a² < 4` every eigenvalue of `A_a(t)` has real part
`(a - 2)/2`. -/
theorem fam2_re_of_sq_lt (a t : ℝ) (ha : a ^ 2 < 4) :
    ∀ μ ∈ spectrum ℂ (toℂ (famA a t)), μ.re = (a - 2) / 2 := by
  set r := Real.sqrt (4 - a ^ 2)
  have hr : r ^ 2 = 4 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hs : (Complex.I * r) ^ 2 = ((a ^ 2 - 4 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hr]
    push_cast
    ring
  rw [fam2_spectrum a t _ hs]
  rintro μ (rfl | rfl) <;> simp

/-- Helper (l11:ex:family): `|Mᵢⱼ| ≤ ‖M‖₂`. -/
theorem fam2_abs_entry_le (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ matNorm2 M := by
  have h1 := abs_le_sqrt_dotProduct_self (M *ᵥ Pi.single j 1) i
  have h2 := sqrt_mulVec_le_matNorm2 M (Pi.single j 1)
  rw [show M i j = (M *ᵥ Pi.single j 1) i by simp]
  exact h1.trans (h2.trans (by simp))

/-- Helper (l11:ex:family): `‖Φ(t, t₀)‖₂ = max(e^{(a-1)(t-t₀)}, e^{-(t-t₀)})`. -/
theorem fam2_matNorm2_stm (a t t₀ : ℝ) :
    matNorm2 (stm (famA a) t t₀) =
      max (Real.exp ((a - 1) * (t - t₀))) (Real.exp (-(t - t₀))) := by
  rw [stm_famA, fam_matNorm2_rotDiag _ _ _ _ (Real.exp_pos _).le (Real.exp_pos _).le]

/-- Helper (l11:ex:family): `‖e^{(a-1)t}(cos t, -sin t)‖₂ = e^{(a-1)t}`. -/
theorem fam2_norm_xg (a t : ℝ) :
    Real.sqrt ((Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t]) ⬝ᵥ
      (Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t])) = Real.exp ((a - 1) * t) := by
  have hw : ![Real.cos t, -Real.sin t] ⬝ᵥ ![Real.cos t, -Real.sin t] = 1 := by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination Real.cos_sq_add_sin_sq t
  rw [smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul, mul_one,
    Real.sqrt_mul_self (Real.exp_pos _).le]

/-- Helper (l11:ex:family): `t ↦ e^{c(t - t₀)}` tends to `0` for `c < 0`. -/
theorem fam2_tendsto_exp_neg (c t₀ : ℝ) (hc : c < 0) :
    Tendsto (fun t => Real.exp (c * (t - t₀))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => t - t₀) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
  exact Real.tendsto_exp_atBot.comp (hlin.const_mul_atTop_of_neg hc)

set_option linter.flexible false in
/-- Helper (l11:ex:family): the columns of `Φ(t, 0)` are orthogonal with norms `e^{(a-1)t}`,
`e^{-t}`. -/
theorem fam2_phi_gram (a t : ℝ) : (famPhi a t)ᵀ * famPhi a t =
    Matrix.diagonal ![Real.exp (2 * (a - 1) * t), Real.exp (-2 * t)] := by
  have e1 : Real.exp (2 * (a - 1) * t) = Real.exp ((a - 1) * t) * Real.exp ((a - 1) * t) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [famPhi, Matrix.mul_apply, Fin.sum_univ_two] <;>
  first
    | ring1
    | linear_combination Real.exp (a * t - t) ^ 2 * Real.sin_sq_add_cos_sq t
    | linear_combination Real.exp (-t) ^ 2 * Real.sin_sq_add_cos_sq t
    | linear_combination Real.exp (-t) * Real.exp (-t) * Real.sin_sq_add_cos_sq t
    | linear_combination Real.exp (a * t - t) * Real.exp (a * t - t) * Real.sin_sq_add_cos_sq t
    | linear_combination Real.exp ((a - 1) * t) ^ 2 * Real.sin_sq_add_cos_sq t

end FamilyEx

open FamilylyapEx FamilyEx in
/-- `l11:ex:family` For `A_a(t) = [-1 + a cos²t, 1 - a sin t cos t; -1 - a sin t cos t,
-1 + a sin²t]`: `tr A_a(t) = a - 2`, `det A_a(t) = 2 - a`, the characteristic polynomial
`λ² - (a - 2)λ + (2 - a)` does not depend on `t`, and the eigenvalues are
`((a - 2) ± √(a² - 4))/2`. For `0 < a < 2` the root is imaginary and both eigenvalues have real
part `(a - 2)/2 < 0`; the same for `-2 < a ≤ 0`; for `a ≤ -2` both are real and negative (sum
`a - 2 < 0`, product `2 - a > 0`). Every frozen system is asymptotically stable for `a < 2`. The
transition matrix is `Φ(t, 0) = [e^{(a-1)t}cos t, e^{-t}sin t; -e^{(a-1)t}sin t, e^{-t}cos t]`
(`Φ̇ = A_aΦ`, `Φ(0, 0) = I`); its first column is a solution of norm `e^{(a-1)t}`. For `1 < a < 2`
every eigenvalue of every `A_a(t)` is in the open left half-plane and the origin is unstable.
The columns are orthogonal with norms `e^{(a-1)t}`, `e^{-t}`; `Φ(t, 0) = e^{-tS}diag(e^{(a-1)t},
e^{-t})`, `Φ(t, t₀) = e^{-tS}e^{Â(t - t₀)}e^{t₀S}`, `Â = diag(a - 1, -1)`, and
`‖Φ(t, t₀)‖₂ = ‖e^{Â(t - t₀)}‖₂ = max(e^{(a-1)(t - t₀)}, e^{-(t - t₀)})`. The origin is
asymptotically stable iff `a < 1`; for `a = 1` every solution is bounded and does not decay; for
`a > 1` solutions grow; for `1 ≤ a < 2` the frozen eigenvalues promise decay and there is none.
DECISION: the eigenvalue formula for every complex square root `s` of `a² - 4`; "the frozen system
is asymptotically stable" is the Ch. 9 notion for `f = (A_a(t) *ᵥ ·)` on `ℝ²` (as Ch. 10); "every
solution is bounded but does not decay" quantifies solutions from every `t₀ ≥ 0`; DECISION: "does
not decay" is claimed for the solutions with a component along the
first column of `Φ` (`x(t₀) ⬝ᵥ x_g(1, t₀) ≠ 0`), since
`e^{-t}(sin t, cos t)` is a nonzero solution that decays; "solutions grow" is: from every
`t₀ ≥ 0` some solution has `‖x(t)‖₂ → ∞`; the norm identity for all `t, t₀`. -/
theorem family_example :
    let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a t =>
      !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
        -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let Ah : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a => !![a - 1, 0; 0, -1]
    let Φ₀ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a t =>
      !![Real.exp ((a - 1) * t) * Real.cos t, Real.exp (-t) * Real.sin t;
        -(Real.exp ((a - 1) * t) * Real.sin t), Real.exp (-t) * Real.cos t]
    let xg : ℝ → ℝ → Fin 2 → ℝ := fun a t => Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t]
    (∀ a t : ℝ, (A a t).trace = a - 2 ∧ (A a t).det = 2 - a ∧
      (A a t).charpoly = X ^ 2 - C (a - 2) * X + C (2 - a) ∧
      ∀ s : ℂ, s ^ 2 = ((a ^ 2 - 4 : ℝ) : ℂ) →
        spectrum ℂ (toℂ (A a t)) = {(((a - 2 : ℝ) : ℂ) + s) / 2, (((a - 2 : ℝ) : ℂ) - s) / 2}) ∧
    (∀ a t : ℝ, 0 < a → a < 2 → a ^ 2 - 4 < 0 ∧
      ∀ μ ∈ spectrum ℂ (toℂ (A a t)), μ.re = (a - 2) / 2 ∧ (a - 2) / 2 < 0) ∧
    (∀ a t : ℝ, -2 < a → a ≤ 0 →
      ∀ μ ∈ spectrum ℂ (toℂ (A a t)), μ.re = (a - 2) / 2 ∧ (a - 2) / 2 < 0) ∧
    (∀ a t : ℝ, a ≤ -2 → a - 2 < 0 ∧ 0 < 2 - a ∧
      ∀ μ ∈ spectrum ℂ (toℂ (A a t)), μ.im = 0 ∧ μ.re < 0) ∧
    (∀ a t : ℝ, a < 2 → IsAsymptoticallyStable (fun y => A a t *ᵥ y) Set.univ) ∧
    (∀ a t : ℝ, HasDerivAt (Φ₀ a) (A a t * Φ₀ a t) t) ∧ (∀ a : ℝ, Φ₀ a 0 = 1) ∧
    (∀ a t : ℝ, stm (A a) t 0 = Φ₀ a t) ∧
    (∀ a : ℝ, IsLTVSolutionOn Set.univ (A a) (xg a) ∧ (∀ t, (fun i => Φ₀ a t i 0) = xg a t) ∧
      ∀ t, Real.sqrt (xg a t ⬝ᵥ xg a t) = Real.exp ((a - 1) * t)) ∧
    (∀ a : ℝ, 1 < a → Tendsto (fun t => Real.sqrt (xg a t ⬝ᵥ xg a t)) atTop atTop) ∧
    (∀ a : ℝ, 1 < a → a < 2 → (∀ t, IsHurwitz (A a t)) ∧ ¬ IsLyapunovStableLTV (A a)) ∧
    (∀ a t : ℝ, (Φ₀ a t)ᵀ * Φ₀ a t =
      Matrix.diagonal ![Real.exp (2 * (a - 1) * t), Real.exp (-2 * t)]) ∧
    (∀ a t : ℝ, Φ₀ a t = expm S (-t) * Matrix.diagonal ![Real.exp ((a - 1) * t), Real.exp (-t)]) ∧
    (∀ a t t₀ : ℝ, stm (A a) t t₀ = expm S (-t) * expm (Ah a) (t - t₀) * expm S t₀) ∧
    (∀ a t t₀ : ℝ, matNorm2 (stm (A a) t t₀) = matNorm2 (expm (Ah a) (t - t₀)) ∧
      matNorm2 (expm (Ah a) (t - t₀)) =
        max (Real.exp ((a - 1) * (t - t₀))) (Real.exp (-(t - t₀)))) ∧
    (∀ a : ℝ, IsAsymptoticallyStableLTV (A a) ↔ a < 1) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (Set.Ici t₀) (A 1) x →
      (∃ c : ℝ, ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ c) ∧
      (x t₀ ⬝ᵥ xg 1 t₀ ≠ 0 → ¬ Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0))) ∧
    (∀ a : ℝ, 1 < a → ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ x : ℝ → Fin 2 → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) (A a) x ∧
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop) ∧
    ∀ a : ℝ, 1 ≤ a → a < 2 → (∀ t, IsHurwitz (A a t)) ∧ ¬ IsAsymptoticallyStableLTV (A a) := by
  intro A S Ah Φ₀ xg
  have hA : A = famA := rfl
  have hΦ : Φ₀ = famPhi := rfl
  have hR : ∀ t, expm S (-t) = famR t := fun t => by
    simp only [S]
    rw [fam2_expm_S]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [famR]
  have hRT : ∀ t, expm S t = (famR t)ᵀ := fun t => by
    simp only [S]
    rw [fam2_expm_S]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [famR]
  have hAh : ∀ a s, expm (Ah a) s = !![Real.exp ((a - 1) * s), 0; 0, Real.exp (-s)] :=
    fun a s => fam2_expm_Ah a s
  have hst0 : ∀ a t, stm (A a) t 0 = Φ₀ a t := fun a t => by
    rw [hA, stm_famA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [famR, Φ₀, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have hxgsol : ∀ a (I : Set ℝ), IsLTVSolutionOn I (A a) (xg a) := fun a _ =>
    fam_isLTVSolutionOn_of_hasDerivAt (fam_hasDerivAt_xg a)
  have hxgn : ∀ a t, Real.sqrt (xg a t ⬝ᵥ xg a t) = Real.exp ((a - 1) * t) :=
    fun a t => fam2_norm_xg a t
  have hgrow : ∀ a : ℝ, 1 < a → Tendsto (fun t => Real.sqrt (xg a t ⬝ᵥ xg a t)) atTop atTop :=
    fun a ha => by
      simp only [hxgn]
      exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  have hHur : ∀ a t : ℝ, a < 2 → IsHurwitz (A a t) := fun a t ha =>
    fam_isHurwitz_of_trace_det _ (by rw [hA, fam2_trace]; linarith)
      (by rw [hA, fam2_det]; linarith)
  have hAS : ∀ a : ℝ, IsAsymptoticallyStableLTV (A a) ↔ a < 1 := by
    intro a
    constructor
    · intro h
      by_contra ha
      push Not at ha
      have hl := h.2 0 le_rfl _ (hxgsol a _)
      simp only [hxgn] at hl
      have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto hl (by
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact Real.one_le_exp (mul_nonneg (by linarith) ht))
      linarith
    · intro ha
      rw [hA, isAsymptoticallyStableLTV_iff_stm_tendsto _ (famA_pwc a _),
        isLyapunovStableLTV_iff_stm_bounded _ (famA_pwc a _)]
      refine ⟨fun t₀ _ => ⟨1, fun t ht => ?_⟩, fun t₀ _ => ?_⟩
      · rw [fam2_matNorm2_stm]
        exact max_le (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith))) (Real.exp_le_one_iff.2 (by linarith))
      · have hm : Tendsto (fun t => matNorm2 (stm (famA a) t t₀)) atTop (𝓝 0) := by
          simp only [fam2_matNorm2_stm]
          have h2 := fam2_tendsto_exp_neg (-1) t₀ (by norm_num)
          simp only [neg_one_mul] at h2
          simpa using (fam2_tendsto_exp_neg (a - 1) t₀ (by linarith)).max h2
        refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
        exact squeeze_zero_norm (fun t => (Real.norm_eq_abs _).trans_le
          (fam2_abs_entry_le _ i j)) hm
  refine ⟨fun a t => ⟨?_, ?_, ?_, fun s hs => ?_⟩, fun a t ha ha2 => ⟨by nlinarith, fun μ hμ =>
    ⟨fam2_re_of_sq_lt a t (by nlinarith) μ hμ, by linarith⟩⟩, fun a t ha ha2 μ hμ =>
    ⟨fam2_re_of_sq_lt a t (by nlinarith) μ hμ, by linarith⟩, fun a t ha => ⟨by linarith,
    by linarith, ?_⟩, fun a t ha => isAsymptoticallyStable_linear_of_isHurwitz _ (hHur a t ha),
    fun a t => ?_, fun a => ?_, hst0, fun a => ⟨hxgsol a _, fun t => ?_, hxgn a⟩, hgrow,
    fun a ha ha2 => ⟨fun t => hHur a t ha2, ?_⟩, fun a t => ?_, fun a t => ?_,
    fun a t t₀ => ?_, fun a t t₀ => ?_, hAS, ?_, fun a ha t₀ _ => ⟨xg a, hxgsol a _, hgrow a ha⟩,
    fun a ha ha2 => ⟨fun t => hHur a t ha2, fun h => by linarith [(hAS a).1 h]⟩⟩
  · rw [hA, fam2_trace]
  · rw [hA, fam2_det]
  · rw [hA, Matrix.charpoly_fin_two, fam2_trace, fam2_det]
  · rw [hA]
    exact fam2_spectrum a t s hs
  · -- a ≤ -2
    set r := Real.sqrt (a ^ 2 - 4)
    have hr : r ^ 2 = a ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hr2 : r < 2 - a := (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hs : ((r : ℝ) : ℂ) ^ 2 = ((a ^ 2 - 4 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, hr]
    rw [hA, fam2_spectrum a t _ hs]
    rintro μ (rfl | rfl)
    · refine ⟨by simp, ?_⟩
      simp only [Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re]
      linarith
    · refine ⟨by simp, ?_⟩
      simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.ofReal_re]
      linarith
  · -- derivative of Φ₀
    have h := stm_hasDerivWithinAt_matrix Set.ordConnected_univ (famA_pwc a _)
      (Set.mem_univ 0) (Set.mem_univ t) (famA_continuous a).continuousWithinAt
    have h2 := h.hasDerivAt Filter.univ_mem
    have he : (fun u => stm (famA a) u 0) = Φ₀ a := funext fun u => hst0 a u
    rw [he, show stm (famA a) t 0 = Φ₀ a t from hst0 a t] at h2
    exact h2
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ₀]
  · ext i
    fin_cases i <;> simp [Φ₀, xg]
  · -- not stable
    intro hs
    rw [hA, isLyapunovStableLTV_iff_stm_bounded _ (famA_pwc a _)] at hs
    obtain ⟨γ, hγ⟩ := hs 0 le_rfl
    have ht := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
      (by linarith : (0 : ℝ) < a - 1))).eventually_gt_atTop γ
    obtain ⟨t, ht1, ht2⟩ := (ht.and (eventually_ge_atTop 0)).exists
    have h := hγ t ht2
    rw [fam2_matNorm2_stm, sub_zero] at h
    exact absurd ((le_max_left _ _).trans h) (not_le.2 ht1)
  · exact fam2_phi_gram a t
  · rw [hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Φ₀, famR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [hA, stm_famA, hR, hRT, hAh]
  · rw [hA, fam2_matNorm2_stm, hAh]
    have h1 : (!![Real.exp ((a - 1) * (t - t₀)), 0; 0, Real.exp (-(t - t₀))] :
        Matrix (Fin 2) (Fin 2) ℝ) = famR 0 *
          !![Real.exp ((a - 1) * (t - t₀)), 0; 0, Real.exp (-(t - t₀))] * (famR 0)ᵀ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [famR, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, fam_matNorm2_rotDiag _ _ _ _ (Real.exp_pos _).le (Real.exp_pos _).le]
    exact ⟨rfl, rfl⟩
  · -- a = 1
    intro t₀ ht₀ x hx
    have hpw := famA_pwc 1 (Set.Ici 0)
    refine ⟨⟨Real.sqrt (x t₀ ⬝ᵥ x t₀), fun t ht => ?_⟩, fun hα hlim => ?_⟩
    · refine (sqrt_ltvSolution_le hpw ht₀ hx ht).trans ?_
      rw [fam2_matNorm2_stm]
      refine mul_le_of_le_one_left (Real.sqrt_nonneg _) (max_le ?_ ?_)
      · simp
      · exact Real.exp_le_one_iff.2 (by linarith)
    · set α := Real.cos t₀ * x t₀ 0 - Real.sin t₀ * x t₀ 1
      have hαe : x t₀ ⬝ᵥ xg 1 t₀ = α := by
        simp [xg, α, dotProduct, Fin.sum_univ_two]
        ring
      have hlow : ∀ t, t₀ ≤ t → |α| ≤ Real.sqrt (x t ⬝ᵥ x t) := by
        intro t ht
        rw [ltvSolution_eq_stm_mulVec_Ici hpw ht₀ hx ht, stm_famA, fam_rotDiag_sq,
          ← Real.sqrt_sq_eq_abs]
        refine Real.sqrt_le_sqrt ?_
        simp only [sub_self, zero_mul, Real.exp_zero, one_pow, one_mul, α]
        nlinarith [sq_nonneg (Real.exp (-(t - t₀))),
          sq_nonneg (Real.sin t₀ * x t₀ 0 + Real.cos t₀ * x t₀ 1),
          mul_nonneg (sq_nonneg (Real.exp (-(t - t₀))))
            (sq_nonneg (Real.sin t₀ * x t₀ 0 + Real.cos t₀ * x t₀ 1))]
      have h0 : |α| ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨t₀, hlow⟩)
      rw [hαe] at hα
      exact hα (abs_nonpos_iff.1 h0)

/-! ### 11.2 Stability and uniform stability -/

/-- `l11:def:stable` The origin of `ẋ = A(t)x` is stable if for every `t₀ ≥ 0` and `ε > 0` there
is `δ(ε, t₀) > 0` with `‖x(t₀)‖₂ ≤ δ ⟹ ‖x(t)‖₂ ≤ ε` for all `t ≥ t₀`; uniformly stable if `δ`
can be chosen independently of `t₀`.
DECISION: "`x(t)`" is every solution on `[t₀, ∞)` (`IsLTVSolutionOn`), with no existence clause
(existence is l08:thm:zi under the §8.2 standing assumption). -/
theorem stable_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsLyapunovStableLTV A ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
          Real.sqrt (x t₀ ⬝ᵥ x t₀) ≤ δ → ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ ε) ∧
    (IsUniformlyStableLTV A ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
        ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
          Real.sqrt (x t₀ ⬝ᵥ x t₀) ≤ δ → ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ ε) :=
  LinearSystems.isLyapunovStableLTV_spec A

/-- `l11:thm:uniform` (part: (i)) The origin of `ẋ = A(t)x` is stable iff for every `t₀ ≥ 0` there
is `γ(t₀)` with `‖Φ(t, t₀)‖₂ ≤ γ(t₀)` for all `t ≥ t₀`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2 standing assumption). -/
theorem uniform_stable_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsLyapunovStableLTV A ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ γ : ℝ, ∀ t, t₀ ≤ t → matNorm2 (stm A t t₀) ≤ γ :=
  LinearSystems.isLyapunovStableLTV_iff_stm_bounded A hA

/-- `l11:thm:uniform` (part: (ii)) The origin is uniformly stable iff there is one `γ` with
`‖Φ(t, t₀)‖₂ ≤ γ` for all `t ≥ t₀ ≥ 0`; in that case `‖x(t)‖₂ ≤ γ‖x(t₀)‖₂` for every solution and
every pair `t ≥ t₀ ≥ 0`.
DECISION: as part (i); "in that case" is: for every such `γ`. -/
theorem uniform_uniformly_stable_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    (IsUniformlyStableLTV A ↔
      ∃ γ : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ γ) ∧
    ∀ γ : ℝ, (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ γ) →
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ γ * Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.isUniformlyStableLTV_iff_stm_bounded A hA

/-- `l11:ex:nonuniform` For `ẋ = (4t sin t - 2t)x`, `t ≥ 0`, `φ(t) = 4 sin t - 4t cos t - t²` is an
antiderivative of the coefficient, so `x(t) = Φ(t, t₀)x(t₀)` with `Φ(t, t₀) = e^{φ(t) - φ(t₀)}`. For
`t ≥ 0`, `φ(t) ≤ 4 + 4t - t² ≤ 8` (maximum `8` at `t = 2`), so `|Φ(t, t₀)| ≤ e^{8 - φ(t₀)}` for
`t ≥ t₀ ≥ 0` and the origin is stable; `φ(t) → -∞`, so every solution tends to zero. Along
`t₀ = 2kπ`, `φ(t₀ + π) - φ(t₀) = (8 - 2π)t₀ + 4π - π²` with `8 - 2π > 0`, so `Φ(t₀ + π, t₀) → ∞`;
the coefficient `2t(2 sin t - 1)` is positive while `sin t > 1/2` (and `t > 0`). No single `γ`
bounds `Φ`: the origin is stable but not uniformly stable.
DECISION: the scalar system on `Fin 1`; "every solution tends to zero" for solutions from every
`t₀ ≥ 0`; "the coefficient is positive while `sin t > 1/2`" for `t > 0`. -/
theorem nonuniform_example :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![4 * t * Real.sin t - 2 * t]
    let φ : ℝ → ℝ := fun t => 4 * Real.sin t - 4 * t * Real.cos t - t ^ 2
    (∀ t : ℝ, HasDerivAt φ (4 * t * Real.sin t - 2 * t) t) ∧
    (∀ t t₀ : ℝ, stm A t t₀ = !![Real.exp (φ t - φ t₀)]) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      ∀ t, t₀ ≤ t → x t = stm A t t₀ *ᵥ x t₀) ∧
    (∀ t : ℝ, 0 ≤ t → φ t ≤ 4 + 4 * t - t ^ 2 ∧ 4 + 4 * t - t ^ 2 ≤ 8) ∧
    (4 + 4 * 2 - 2 ^ 2 : ℝ) = 8 ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → |stm A t t₀ 0 0| ≤ Real.exp (8 - φ t₀)) ∧
    IsLyapunovStableLTV A ∧ Tendsto φ atTop atBot ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      Tendsto x atTop (𝓝 0)) ∧
    (∀ k : ℕ, φ (2 * k * π + π) - φ (2 * k * π) = (8 - 2 * π) * (2 * k * π) + 4 * π - π ^ 2) ∧
    0 < 8 - 2 * π ∧
    (∀ k : ℕ, stm A (2 * k * π + π) (2 * k * π) =
      !![Real.exp ((8 - 2 * π) * (2 * k * π) + 4 * π - π ^ 2)]) ∧
    Tendsto (fun k : ℕ => stm A (2 * k * π + π) (2 * k * π) 0 0) atTop atTop ∧
    (∀ t : ℝ, 4 * t * Real.sin t - 2 * t = 2 * t * (2 * Real.sin t - 1)) ∧
    (∀ t : ℝ, 0 < t → 1 / 2 < Real.sin t → 0 < 2 * t * (2 * Real.sin t - 1)) ∧
    (¬ ∃ γ : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → |stm A t t₀ 0 0| ≤ γ) ∧
    ¬ IsUniformlyStableLTV A := by
  intro A φ
  have hac : Continuous fun t : ℝ => 4 * t * Real.sin t - 2 * t := by fun_prop
  have hA : IsPiecewiseContinuousOn (Set.Ici 0) A :=
    isPiecewiseContinuousOn_of_continuousOn (by
      refine Continuous.continuousOn ?_
      exact continuous_matrix fun i j => by fin_cases i; fin_cases j; exact hac)
  have hφ : ∀ t : ℝ, HasDerivAt φ (4 * t * Real.sin t - 2 * t) t := by
    intro t
    have h := (((Real.hasDerivAt_sin t).const_mul 4).sub
      (((hasDerivAt_id t).const_mul 4).mul (Real.hasDerivAt_cos t))).sub (hasDerivAt_pow 2 t)
    convert h using 1
    · funext s; simp only [φ, Pi.sub_apply, Pi.mul_apply, id]
    · simp only [id]; push_cast; ring
  have hstm : ∀ t t₀ : ℝ, stm A t t₀ = !![Real.exp (φ t - φ t₀)] :=
    stm_fin_one_of_hasDerivAt hac hφ
  have hbd : ∀ t : ℝ, 0 ≤ t → φ t ≤ 4 + 4 * t - t ^ 2 ∧ 4 + 4 * t - t ^ 2 ≤ 8 := by
    intro t ht
    have h1 := Real.sin_le_one t
    have h2 := Real.neg_one_le_cos t
    refine ⟨?_, by nlinarith [sq_nonneg (t - 2)]⟩
    change 4 * Real.sin t - 4 * t * Real.cos t - t ^ 2 ≤ _
    nlinarith
  have hφ8 : ∀ t : ℝ, 0 ≤ t → φ t ≤ 8 := fun t ht => (hbd t ht).1.trans (hbd t ht).2
  have hentry : ∀ t t₀ : ℝ, |stm A t t₀ 0 0| = matNorm2 (stm A t t₀) := by
    intro t t₀
    rw [hstm, matNorm2_fin_one]
    simp
  have hexp : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → |stm A t t₀ 0 0| ≤ Real.exp (8 - φ t₀) := by
    intro t₀ t ht₀ ht
    rw [hstm]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith [hφ8 t (ht₀.trans ht)])
  have hstab : IsLyapunovStableLTV A :=
    (isLyapunovStableLTV_iff_stm_bounded A hA).2 fun t₀ ht₀ =>
      ⟨Real.exp (8 - φ t₀), fun t ht => (hentry t t₀).symm ▸ hexp t₀ t ht₀ ht⟩
  have hbot : Tendsto φ atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max 4 (8 - b))] with t ht
    have h4 : 4 ≤ t := (le_max_left _ _).trans ht
    have hb : 8 - b ≤ t := (le_max_right _ _).trans ht
    have := (hbd t (by linarith)).1
    nlinarith
  have hsol : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      ∀ t, t₀ ≤ t → x t = stm A t t₀ *ᵥ x t₀ :=
    fun t₀ ht₀ x hx t ht => ltvSolution_eq_stm_mulVec_Ici hA ht₀ hx ht
  have htend : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      Tendsto x atTop (𝓝 0) := by
    intro t₀ ht₀ x hx
    have he : Tendsto (fun t => Real.exp (φ t - φ t₀)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ hbot)
    have h := he.smul_const (x t₀)
    rw [zero_smul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [hsol t₀ ht₀ x hx t ht, hstm, mulVec_fin_one_mat]
  have hdiff : ∀ k : ℕ, φ (2 * k * π + π) - φ (2 * k * π) =
      (8 - 2 * π) * (2 * k * π) + 4 * π - π ^ 2 := by
    intro k
    have hs : Real.sin (2 * k * π) = 0 := by
      rw [show 2 * (k : ℝ) * π = ((2 * k : ℕ) : ℝ) * π by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    have hc : Real.cos (2 * k * π) = 1 := by
      rw [show 2 * (k : ℝ) * π = (k : ℝ) * (2 * π) by ring]
      exact Real.cos_nat_mul_two_pi _
    change 4 * Real.sin (2 * k * π + π) - 4 * (2 * k * π + π) * Real.cos (2 * k * π + π) -
      (2 * k * π + π) ^ 2 - (4 * Real.sin (2 * k * π) - 4 * (2 * k * π) * Real.cos (2 * k * π) -
      (2 * k * π) ^ 2) = _
    rw [Real.sin_add_pi, Real.cos_add_pi, hs, hc]
    ring
  have hpos : 0 < 8 - 2 * π := by linarith [Real.pi_lt_four]
  have hstmk : ∀ k : ℕ, stm A (2 * k * π + π) (2 * k * π) =
      !![Real.exp ((8 - 2 * π) * (2 * k * π) + 4 * π - π ^ 2)] := fun k => by
    rw [hstm, hdiff]
  have htop : Tendsto (fun k : ℕ => stm A (2 * k * π + π) (2 * k * π) 0 0) atTop atTop := by
    simp only [hstmk, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one]
    refine Real.tendsto_exp_atTop.comp ?_
    refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
    have h : Tendsto (fun k : ℕ => ((8 - 2 * π) * (2 * π)) * (k : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    refine h.congr fun k => ?_
    ring
  have hnog : ¬ ∃ γ : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → |stm A t t₀ 0 0| ≤ γ := by
    rintro ⟨γ, hγ⟩
    obtain ⟨k, hk⟩ := (htop.eventually (eventually_gt_atTop γ)).exists
    have h := hγ (2 * k * π) (2 * k * π + π) (by positivity) (by linarith [Real.pi_pos])
    linarith [le_abs_self (stm A (2 * k * π + π) (2 * k * π) 0 0)]
  refine ⟨hφ, hstm, hsol, hbd, by norm_num, hexp, hstab, hbot, htend, hdiff, hpos, hstmk, htop,
    fun t => by ring, fun t ht hs => mul_pos (by linarith) (by linarith), hnog, ?_⟩
  intro h
  obtain ⟨γ, hγ⟩ := (isUniformlyStableLTV_iff_stm_bounded A hA).1.1 h
  exact hnog ⟨γ, fun t₀ t ht₀ ht => (hentry t t₀).symm ▸ hγ t₀ t ht₀ ht⟩

/-! ### 11.3 Uniform asymptotic and exponential stability -/

/-- `l11:def:uas` The origin is asymptotically stable if it is stable and, for every `t₀ ≥ 0`,
every solution has `‖x(t)‖₂ → 0`; uniformly asymptotically stable if it is uniformly stable and
there is `δ₀ > 0` such that for every `ε > 0` there is `T(ε) ≥ 0`, independent of `t₀`, with
`‖x(t₀)‖₂ ≤ δ₀ ⟹ ‖x(t)‖₂ ≤ ε` for all `t ≥ t₀ + T`.
DECISION: solutions as in `l11:def:stable`. -/
theorem uas_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsAsymptoticallyStableLTV A ↔ IsLyapunovStableLTV A ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0)) ∧
    (IsUniformlyAsymptoticallyStableLTV A ↔ IsUniformlyStableLTV A ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
        ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
          Real.sqrt (x t₀ ⬝ᵥ x t₀) ≤ δ₀ → ∀ t, t₀ + T ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ ε) :=
  LinearSystems.isAsymptoticallyStableLTV_spec A

/-- `l11:def:ues` The origin is uniformly exponentially stable if there are `M ≥ 1`, `μ > 0` with
`‖x(t)‖₂ ≤ Me^{-μ(t - t₀)}‖x(t₀)‖₂` for every solution and all `t ≥ t₀ ≥ 0`; exponentially stable if
for every `t₀` there are `M(t₀)`, `μ(t₀) > 0` for which the bound holds for `t ≥ t₀`.
No `M(t₀) ≥ 1` in the non-uniform notion, as the book. -/
theorem ues_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    (IsExponentiallyStableLTV A ↔ ∀ t₀ : ℝ, 0 ≤ t₀ → ∃ M μ : ℝ, 0 < μ ∧
      ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) :=
  LinearSystems.isExponentiallyStableLTV_spec A

/-- `l11:thm:ues` (part: uniform exponential) The origin is uniformly exponentially stable iff
there are `M ≥ 1`, `μ > 0` with `‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}` for all `t ≥ t₀ ≥ 0`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2 standing assumption). -/
theorem ues_iff_stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧
      ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ M * Real.exp (-μ * (t - t₀)) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_iff_stm A hA

/-- `l11:thm:ues` (part: general) Bridge to the form of Ch. 12 (l12:pro:uesbibo): uniform
exponential stability is equivalent to a transition-matrix bound `‖Φ(t, τ)‖ ≤ Me^{-μ(t - τ)}`,
`t ≥ τ ≥ 0`, with some `M` and `μ > 0` (no `M ≥ 1` required), in the `2`-norm and, equally, in the
induced `∞`-norm (the local `linftyOp` norm `‖·‖`, which Ch. 12 uses); the two differ by the factor
`√n` in `M` and have the same rate `μ`.
DECISION: a library-style restatement of the `Φ` half of l11:thm:ues
 so that Ch. 12 statements can cite either form. -/
theorem ues_iff_stm_bound (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) ∧
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → ‖stm A t τ‖ ≤ M * Real.exp (-μ * (t - τ))) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_iff_stm_bound A hA

/-- `l11:thm:ues` (part: asymptotic) The origin is asymptotically stable iff it is stable and
`Φ(t, t₀) → 0` as `t → ∞` for every `t₀ ≥ 0`.
DECISION: as part (uniform exponential); matrix convergence entrywise (the product topology). -/
theorem as_iff_stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsAsymptoticallyStableLTV A ↔ IsLyapunovStableLTV A ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t => stm A t t₀) atTop (𝓝 0) :=
  LinearSystems.isAsymptoticallyStableLTV_iff_stm_tendsto A hA

/-- `l11:thm:ues` (part: uniform asymptotic) The origin is uniformly asymptotically stable iff it
is uniformly stable and `sup_{t₀ ≥ 0} ‖Φ(t₀ + s, t₀)‖₂ → 0` as `s → ∞`.
DECISION: as part (uniform exponential); the supremum is a real `⨆` over `t₀ ∈ [0, ∞)`, a genuine
supremum because uniform stability bounds the set (l11:thm:uniform (ii)). -/
theorem uas_iff_stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyAsymptoticallyStableLTV A ↔ IsUniformlyStableLTV A ∧
      Tendsto (fun s => ⨆ t₀ : Set.Ici (0 : ℝ), matNorm2 (stm A (t₀.1 + s) t₀.1)) atTop
        (𝓝 0) :=
  LinearSystems.isUniformlyAsymptoticallyStableLTV_iff_stm A hA

/-- `l11:ex:asnotes` For `ẋ = -(2t/(t² + 1))x`, `t ≥ 0`: `x(t) = Φ(t, t₀)x(t₀)`,
`Φ(t, t₀) = (t₀² + 1)/(t² + 1)` (`Φ̇ = -2t(t₀² + 1)/(t² + 1)² = -(2t/(t² + 1))Φ`). For `t ≥ t₀ ≥ 0`
the ratio lies in `(0, 1]`: uniformly stable with `γ = 1`; `Φ(t, t₀) → 0`: asymptotically stable.
Not exponentially stable, not even for `t₀ = 0`: `1/(t² + 1) ≤ Me^{-μt}` would need
`1 ≤ (t² + 1)Me^{-μt}` for all `t ≥ 0`, and the right side tends to zero. Not uniformly
asymptotically stable: `Φ(t₀ + s, t₀) → 1` as `t₀ → ∞`, so no `T(ε)` works for all `t₀` when
`ε < 1`.
DECISION: "not even for `t₀ = 0`" is: no `M` and `μ > 0` give the bound for solutions from `t₀ = 0`;
"no `T(ε)` works for `ε < 1`" is stated relative to the radius: for every `δ₀ > 0` and
`0 < ε < 1`, no `T` gives `‖x(t₀)‖₂ ≤ δ₀ ⟹ ‖x(t)‖₂ ≤ εδ₀` for `t ≥ t₀ + T` and all `t₀ ≥ 0`. -/
theorem asnotes_example :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![-(2 * t / (t ^ 2 + 1))]
    (∀ t t₀ : ℝ, stm A t t₀ = !![(t₀ ^ 2 + 1) / (t ^ 2 + 1)]) ∧
    (∀ t t₀ : ℝ, HasDerivAt (fun s => (t₀ ^ 2 + 1) / (s ^ 2 + 1))
      (-(2 * t * (t₀ ^ 2 + 1)) / (t ^ 2 + 1) ^ 2) t ∧
      -(2 * t * (t₀ ^ 2 + 1)) / (t ^ 2 + 1) ^ 2 =
        -(2 * t / (t ^ 2 + 1)) * ((t₀ ^ 2 + 1) / (t ^ 2 + 1))) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      ∀ t, t₀ ≤ t → x t = stm A t t₀ *ᵥ x t₀) ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      0 < (t₀ ^ 2 + 1) / (t ^ 2 + 1) ∧ (t₀ ^ 2 + 1) / (t ^ 2 + 1) ≤ 1) ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ 1) ∧ IsUniformlyStableLTV A ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t => stm A t t₀) atTop (𝓝 0)) ∧
    IsAsymptoticallyStableLTV A ∧
    (¬ ∃ M μ : ℝ, 0 < μ ∧ ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici 0) A x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    (∀ M μ : ℝ, 0 < μ → Tendsto (fun t => (t ^ 2 + 1) * M * Real.exp (-μ * t)) atTop (𝓝 0)) ∧
    ¬ IsExponentiallyStableLTV A ∧
    (∀ s : ℝ, Tendsto (fun t₀ => (t₀ ^ 2 + 1) / ((t₀ + s) ^ 2 + 1)) atTop (𝓝 1)) ∧
    (∀ δ₀ ε : ℝ, 0 < δ₀ → 0 < ε → ε < 1 → ¬ ∃ T : ℝ, 0 ≤ T ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
        Real.sqrt (x t₀ ⬝ᵥ x t₀) ≤ δ₀ → ∀ t, t₀ + T ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ ε * δ₀) ∧
    ¬ IsUniformlyAsymptoticallyStableLTV A := by
  intro A
  have hAc : Continuous fun t : ℝ => -(2 * t / (t ^ 2 + 1)) := by
    exact ((continuous_const.mul continuous_id).div ((continuous_pow 2).add continuous_const)
      fun t => (show (0 : ℝ) < t ^ 2 + 1 by positivity).ne').neg
  have hA : IsPiecewiseContinuousOn (Set.Ici 0) A :=
    isPiecewiseContinuousOn_of_continuousOn (by
      refine Continuous.continuousOn ?_
      exact continuous_matrix fun i j => by fin_cases i; fin_cases j; exact hAc)
  have hstm : ∀ t t₀ : ℝ, stm A t t₀ = !![(t₀ ^ 2 + 1) / (t ^ 2 + 1)] := by
    intro t t₀
    have hF : ∀ s : ℝ, HasDerivAt (fun s => -Real.log (s ^ 2 + 1)) (-(2 * s / (s ^ 2 + 1))) s :=
      fun s => by
        have h := ((hasDerivAt_pow 2 s).add_const 1).log (by positivity)
        convert h.neg using 1
        simp
    rw [show A = fun s => !![-(2 * s / (s ^ 2 + 1))] from rfl,
      stm_fin_one_of_hasDerivAt hAc hF t t₀]
    congr 2
    rw [show -Real.log (t ^ 2 + 1) - -Real.log (t₀ ^ 2 + 1) =
      Real.log (t₀ ^ 2 + 1) - Real.log (t ^ 2 + 1) by ring, Real.exp_sub,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have hsol : ∀ t₀ t c : ℝ, Real.sqrt ((stm A t t₀ *ᵥ ![c]) ⬝ᵥ (stm A t t₀ *ᵥ ![c])) =
      (t₀ ^ 2 + 1) / (t ^ 2 + 1) * |c| := by
    intro t₀ t c
    rw [hstm, mulVec_fin_one_mat, sqrt_dotProduct_fin_one]
    simp [abs_mul, abs_of_pos (show 0 < (t₀ ^ 2 + 1) / (t ^ 2 + 1) by positivity)]
  have hratio : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      0 < (t₀ ^ 2 + 1) / (t ^ 2 + 1) ∧ (t₀ ^ 2 + 1) / (t ^ 2 + 1) ≤ 1 := fun t₀ t h0 ht =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith)⟩
  have hnorm : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ 1 := fun t₀ t h0 ht => by
    rw [hstm, matNorm2_fin_one, abs_of_pos (hratio t₀ t h0 ht).1]
    exact (hratio t₀ t h0 ht).2
  have hus : IsUniformlyStableLTV A := (isUniformlyStableLTV_iff_stm_bounded A hA).1.2 ⟨1, hnorm⟩
  have hstab : IsLyapunovStableLTV A :=
    (isLyapunovStableLTV_iff_stm_bounded A hA).2 fun t₀ h0 => ⟨1, fun t ht => hnorm t₀ t h0 ht⟩
  have htend : ∀ t₀ : ℝ, 0 ≤ t₀ → Tendsto (fun t => stm A t t₀) atTop (𝓝 0) := by
    intro t₀ _
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    fin_cases i; fin_cases j
    simp only [hstm]
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (α := ℝ) two_ne_zero))
  have hlim : ∀ M μ : ℝ, 0 < μ →
      Tendsto (fun t => (t ^ 2 + 1) * M * Real.exp (-μ * t)) atTop (𝓝 0) := by
    intro M μ hμ
    have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 μ hμ
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 μ hμ
    have := (h2.add h0).const_mul M
    simp only [add_zero, mul_zero] at this
    refine this.congr' (eventually_ge_atTop 0 |>.mono fun t ht => ?_)
    simp only [Real.rpow_zero, one_mul]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hnotexp0 : ¬ ∃ M μ : ℝ, 0 < μ ∧ ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici 0) A x →
      ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
    rintro ⟨M, μ, hμ, h⟩
    obtain ⟨t, ht, ht0⟩ := (((hlim M μ hμ).eventually (gt_mem_nhds one_pos)).and
      (eventually_ge_atTop 0)).exists
    have h1 := h _ (isLTVSolutionOn_stm_mulVec hA le_rfl ![1]) t ht0
    rw [hsol, hsol] at h1
    norm_num at h1
    have hp : (0 : ℝ) < t ^ 2 + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_inv_cancel₀ hp.ne'] at h2
    rw [neg_mul] at ht
    linarith
  have hconv : ∀ s : ℝ, Tendsto (fun t₀ => (t₀ ^ 2 + 1) / ((t₀ + s) ^ 2 + 1)) atTop (𝓝 1) := by
    intro s
    have h1 : Tendsto (fun t₀ : ℝ => t₀⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (h1.pow 2) |>.div
      (((tendsto_const_nhds (x := (1 : ℝ))).add (h1.const_mul s)).pow 2 |>.add (h1.pow 2))
      (by norm_num)
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      one_pow, div_one] at this
    refine this.congr' (eventually_gt_atTop 0 |>.mono fun t₀ ht₀ => ?_)
    change (1 + t₀⁻¹ ^ 2) / ((1 + s * t₀⁻¹) ^ 2 + t₀⁻¹ ^ 2) = _
    field_simp
  have hnoT : ∀ δ₀ ε : ℝ, 0 < δ₀ → 0 < ε → ε < 1 → ¬ ∃ T : ℝ, 0 ≤ T ∧ ∀ t₀ : ℝ, 0 ≤ t₀ →
      ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
        Real.sqrt (x t₀ ⬝ᵥ x t₀) ≤ δ₀ → ∀ t, t₀ + T ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ ε * δ₀ := by
    rintro δ₀ ε hδ₀ hε hε1 ⟨T, hT, h⟩
    obtain ⟨t₀, hgt, ht₀⟩ := (((hconv T).eventually (lt_mem_nhds hε1)).and
      (eventually_ge_atTop 0)).exists
    have h1 := h t₀ ht₀ _ (isLTVSolutionOn_stm_mulVec hA ht₀ ![δ₀])
      (by rw [hsol, div_self (by positivity), one_mul, abs_of_pos hδ₀]) (t₀ + T) le_rfl
    rw [hsol, abs_of_pos hδ₀] at h1
    nlinarith
  refine ⟨hstm, fun t t₀ => ⟨?_, ?_⟩,
    fun t₀ ht₀ x hx t ht => ltvSolution_eq_stm_mulVec_Ici hA ht₀ hx ht,
    hratio, hnorm, hus, htend, (isAsymptoticallyStableLTV_iff_stm_tendsto A hA).2 ⟨hstab, htend⟩,
    hnotexp0, hlim, ?_, hconv, hnoT, ?_⟩
  · have h := (hasDerivAt_const t (t₀ ^ 2 + 1)).div ((hasDerivAt_pow 2 t).add_const 1)
      (by positivity)
    convert h using 1
    simp
    ring
  · field_simp
  · intro h
    obtain ⟨M, μ, hμ, hb⟩ := h 0 le_rfl
    exact hnotexp0 ⟨M, μ, hμ, fun x hx t ht => by simpa using hb x hx t ht⟩
  · rintro ⟨-, δ₀, hδ₀, h⟩
    obtain ⟨T, hT, hT'⟩ := h (δ₀ / 2) (by positivity)
    exact hnoT δ₀ (1 / 2) hδ₀ (by norm_num) (by norm_num)
      ⟨T, hT, fun t₀ ht₀ x hx hx0 t ht => (hT' t₀ ht₀ x hx hx0 t ht).trans_eq (by ring)⟩

/-- `l11:thm:uasues` The origin of `ẋ = A(t)x` is uniformly asymptotically stable iff it is
uniformly exponentially stable.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2 standing assumption). -/
theorem uas_iff_ues (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) :
    IsUniformlyAsymptoticallyStableLTV A ↔ IsUniformlyExponentiallyStableLTV A :=
  LinearSystems.isUniformlyAsymptoticallyStableLTV_iff_exponential A hA

/-- `l11:thm:integral` Suppose `‖A(t)‖₂ ≤ α` for all `t ≥ 0`. The origin is uniformly
exponentially stable iff there is `β` with `∫_{t₀}^t ‖Φ(t, τ)‖₂ dτ ≤ β` for all `t ≥ t₀ ≥ 0`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2 standing assumption); the integrand is
continuous in `τ`, and its interval integrability is stated as a claim (junk-value guard). -/
theorem integral_criterion (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (α : ℝ)
    (hα : ∀ t, 0 ≤ t → matNorm2 (A t) ≤ α) :
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      IntervalIntegrable (fun τ => matNorm2 (stm A t τ)) volume t₀ t) ∧
    (IsUniformlyExponentiallyStableLTV A ↔ ∃ β : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, matNorm2 (stm A t τ)) ≤ β) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_iff_integral_bound A hA α hα

/-- `l11:cor:lti` The origin of `ẋ = Ax` is (uniformly) exponentially stable iff
`∫_0^∞ ‖e^{At}‖₂ dt < ∞`.
DECISION: `ẋ = Ax` is the time-varying system with `A(t) = A`; "(uniformly)" is both notions;
"`∫ < ∞`" for the nonnegative continuous integrand is integrability on `(0, ∞)`. -/
theorem lti_integral_criterion (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsUniformlyExponentiallyStableLTV (fun _ => A) ↔
      IntegrableOn (fun t => matNorm2 (expm A t)) (Set.Ioi 0)) ∧
    (IsExponentiallyStableLTV (fun _ => A) ↔
      IntegrableOn (fun t => matNorm2 (expm A t)) (Set.Ioi 0)) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_const_iff_integrableOn A

namespace RobotEx

/-- Helper (l11:ex:robot): `e^{A_cσ} = e^{-σ}N₁ + e^{-2σ}N₂`. -/
theorem robot_expm (σ : ℝ) :
    expm !![0, 1; -2, -3] σ = Real.exp (-σ) • (!![2, 1; -2, -1] : Matrix (Fin 2) (Fin 2) ℝ) +
      Real.exp (-2 * σ) • (!![-1, -1; 2, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [companion_expm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Helper (l11:ex:robot): `‖cN₁‖₂ ≤ √10 c` for `c ≥ 0`. -/
theorem robot_norm_N₁ (c : ℝ) (hc : 0 ≤ c) :
    matNorm2 (c • (!![2, 1; -2, -1] : Matrix (Fin 2) (Fin 2) ℝ)) ≤ Real.sqrt 10 * c := by
  have hm : 0 ≤ Real.sqrt 10 * c := mul_nonneg (Real.sqrt_nonneg _) hc
  refine matNorm2_le_of_bound _ _ hm fun v => ?_
  rw [← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (v 0 - 2 * v 1))]

/-- Helper (l11:ex:robot): `‖cN₂‖₂ ≤ √10 c` for `c ≥ 0`. -/
theorem robot_norm_N₂ (c : ℝ) (hc : 0 ≤ c) :
    matNorm2 (c • (!![-1, -1; 2, 2] : Matrix (Fin 2) (Fin 2) ℝ)) ≤ Real.sqrt 10 * c := by
  have hm : 0 ≤ Real.sqrt 10 * c := mul_nonneg (Real.sqrt_nonneg _) hc
  refine matNorm2_le_of_bound _ _ hm fun v => ?_
  rw [← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [mul_nonneg (sq_nonneg c) (sq_nonneg (v 0 - v 1))]

/-- Helper (l11:ex:robot): `‖e^{A_cσ}‖₂ ≤ √10(e^{-σ} + e^{-2σ})`. -/
theorem robot_norm_expm (σ : ℝ) :
    matNorm2 (expm !![0, 1; -2, -3] σ) ≤
      Real.sqrt 10 * (Real.exp (-σ) + Real.exp (-2 * σ)) := by
  rw [robot_expm]
  refine (matNorm2_add_le _ _).trans ?_
  rw [mul_add]
  exact add_le_add (robot_norm_N₁ _ (Real.exp_pos _).le) (robot_norm_N₂ _ (Real.exp_pos _).le)

/-- Helper (l11:ex:robot): `e^{A_cσ}` is invertible. -/
theorem robot_expm_ne_zero (σ : ℝ) : expm !![0, 1; -2, -3] σ ≠ 0 := by
  intro h
  have h1 := expm_add !![0, 1; -2, -3] σ (-σ)
  rw [add_neg_cancel, expm_zero, h, Matrix.zero_mul] at h1
  exact one_ne_zero h1

/-- Helper (l11:ex:robot): the entry `(e^{A_c ln r})₁₁ = 2/r - 1/r²`. -/
theorem robot_entry (r : ℝ) (hr : 0 < r) :
    (expm !![0, 1; -2, -3] (Real.log r) *ᵥ ![1, 0]) 0 = 2 / r - 1 / r ^ 2 := by
  have e1 : Real.exp (-Real.log r) = 1 / r := by rw [Real.exp_neg, Real.exp_log hr, one_div]
  have e2 : Real.exp (-2 * Real.log r) = 1 / r ^ 2 := by
    rw [show -2 * Real.log r = -Real.log r + -Real.log r by ring, Real.exp_add, e1]
    ring
  rw [robot_expm, e1, e2]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

end RobotEx

open RobotEx in
/-- `l11:ex:robot` The closed loop `ẋ = v̄(t)A_cx`, `A_c = [0 1; -2 -3]`, with
`s(t) = ∫_0^t v̄`: `Φ(t, t₀) = e^{A_c(s(t) - s(t₀))}` (l08:pro:commutingcases), and
`e^{A_cs} = e^{-s}N₁ + e^{-2s}N₂`, `N₁ = [2 1; -2 -1]`, `N₂ = [-1 -1; 2 2]`, each `N = uwᵀ` with
`‖u‖₂‖w‖₂ = √2·√5`, so `‖e^{A_cs}‖₂ ≤ √10(e^{-s} + e^{-2s}) ≤ 2√10e^{-s}` for `s ≥ 0`. Since
`s(t) - s(t₀) ≥ 0`, the origin is uniformly stable for every speed profile, with `γ = 2√10`. If
`v̄ ≥ v_min > 0`, then `s(t) - s(t₀) ≥ v_min(t - t₀)` and the origin is uniformly exponentially
stable with `‖Φ(t, t₀)‖₂ ≤ 2√10e^{-v_min(t - t₀)}`. If `s(t) → ∞` it is asymptotically stable; if
the total distance is finite it is not. For `v̄(t) = 1/(1 + t)`: `s(t) = ln(1 + t) → ∞`, the origin
is asymptotically stable, `Φ(t, t₀) = e^{A_c ln r}`, `r = (1 + t)/(1 + t₀)`; from `x(t₀) = (1, 0)`,
`p̂₂(t) = 2/r - 1/r²`; `t₀ = 0`, `t = 9`: `r = 10`, `p̂₂ = 0.19`; `t₀ = 9`, `t = 18`: `r = 1.9`,
`p̂₂ = 280/361 ≈ 0.78`. As `t₀ → ∞`, `r` over a fixed elapsed time tends to `1`: not uniformly
asymptotically stable, hence (l11:thm:uasues) not uniformly exponentially stable.
DECISION: a speed profile is piecewise continuous on `[0, ∞)` with `v̄(t) > 0` for `t ≥ 0`;
`Φ(t, t₀)` for `t, t₀ ≥ 0`; "the total distance is finite" is `s(t) → L` for some `L`; the
rank-one factors are `vecMulVec u w`. -/
theorem robot_example :
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let N₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; -2, -1]
    let N₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 2, 2]
    (∀ σ : ℝ, expm Ac σ = Real.exp (-σ) • N₁ + Real.exp (-2 * σ) • N₂) ∧
    N₁ = vecMulVec ![1, -1] ![2, 1] ∧ N₂ = vecMulVec ![-1, 2] ![1, 1] ∧
    Real.sqrt (![1, -1] ⬝ᵥ ![1, -1]) * Real.sqrt (![2, 1] ⬝ᵥ ![2, 1]) =
      Real.sqrt 2 * Real.sqrt 5 ∧
    Real.sqrt (![-1, 2] ⬝ᵥ ![-1, 2]) * Real.sqrt (![1, 1] ⬝ᵥ ![1, 1]) =
      Real.sqrt 2 * Real.sqrt 5 ∧
    (∀ σ : ℝ, 0 ≤ σ →
      matNorm2 (expm Ac σ) ≤ Real.sqrt 10 * (Real.exp (-σ) + Real.exp (-2 * σ)) ∧
      Real.sqrt 10 * (Real.exp (-σ) + Real.exp (-2 * σ)) ≤ 2 * Real.sqrt 10 * Real.exp (-σ)) ∧
    (∀ v : ℝ → ℝ, IsPiecewiseContinuousOn (Set.Ici 0) v → (∀ t, 0 ≤ t → 0 < v t) →
      let s : ℝ → ℝ := fun t => ∫ τ in (0)..t, v τ
      let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => v t • Ac
      (∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → stm A t t₀ = expm Ac (s t - s t₀)) ∧
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        0 ≤ s t - s t₀ ∧ matNorm2 (stm A t t₀) ≤ 2 * Real.sqrt 10) ∧
      IsUniformlyStableLTV A ∧
      (∀ vmin : ℝ, 0 < vmin → (∀ t, 0 ≤ t → vmin ≤ v t) →
        (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → vmin * (t - t₀) ≤ s t - s t₀ ∧
          matNorm2 (stm A t t₀) ≤ 2 * Real.sqrt 10 * Real.exp (-vmin * (t - t₀))) ∧
        IsUniformlyExponentiallyStableLTV A) ∧
      (Tendsto s atTop atTop → IsAsymptoticallyStableLTV A) ∧
      ((∃ L : ℝ, Tendsto s atTop (𝓝 L)) → ¬ IsAsymptoticallyStableLTV A)) ∧
    let v : ℝ → ℝ := fun t => 1 / (1 + t)
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => v t • Ac
    let r : ℝ → ℝ → ℝ := fun t₀ t => (1 + t) / (1 + t₀)
    (∀ t : ℝ, 0 ≤ t → (∫ τ in (0)..t, v τ) = Real.log (1 + t)) ∧
    Tendsto (fun t => Real.log (1 + t)) atTop atTop ∧ IsAsymptoticallyStableLTV A ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → stm A t t₀ = expm Ac (Real.log (r t₀ t))) ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → (stm A t t₀ *ᵥ ![1, 0]) 0 = 2 / r t₀ t - 1 / r t₀ t ^ 2) ∧
    r 0 9 = 10 ∧ (stm A 9 0 *ᵥ ![1, 0]) 0 = 0.19 ∧
    r 9 18 = 1.9 ∧ (stm A 18 9 *ᵥ ![1, 0]) 0 = 280 / 361 ∧ |(280 / 361 : ℝ) - 0.78| < 0.005 ∧
    (∀ τ : ℝ, Tendsto (fun t₀ => r t₀ (t₀ + τ)) atTop (𝓝 1)) ∧
    ¬ IsUniformlyAsymptoticallyStableLTV A ∧ ¬ IsUniformlyExponentiallyStableLTV A := by
  intro Ac N₁ N₂
  have hexp : ∀ σ : ℝ, expm Ac σ = Real.exp (-σ) • N₁ + Real.exp (-2 * σ) • N₂ := robot_expm
  have hnorm : ∀ σ : ℝ, 0 ≤ σ →
      matNorm2 (expm Ac σ) ≤ Real.sqrt 10 * (Real.exp (-σ) + Real.exp (-2 * σ)) ∧
      Real.sqrt 10 * (Real.exp (-σ) + Real.exp (-2 * σ)) ≤ 2 * Real.sqrt 10 * Real.exp (-σ) := by
    intro σ hσ
    refine ⟨robot_norm_expm σ, ?_⟩
    have : Real.exp (-2 * σ) ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.sqrt_nonneg 10]
  have hnorm' : ∀ σ : ℝ, 0 ≤ σ → matNorm2 (expm Ac σ) ≤ 2 * Real.sqrt 10 * Real.exp (-σ) :=
    fun σ hσ => (hnorm σ hσ).1.trans (hnorm σ hσ).2
  -- the general speed profile
  have hgen : ∀ v : ℝ → ℝ, IsPiecewiseContinuousOn (Set.Ici 0) v → (∀ t, 0 ≤ t → 0 < v t) →
      let s : ℝ → ℝ := fun t => ∫ τ in (0)..t, v τ
      let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => v t • Ac
      (∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → stm A t t₀ = expm Ac (s t - s t₀)) ∧
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        0 ≤ s t - s t₀ ∧ matNorm2 (stm A t t₀) ≤ 2 * Real.sqrt 10) ∧
      IsUniformlyStableLTV A ∧
      (∀ vmin : ℝ, 0 < vmin → (∀ t, 0 ≤ t → vmin ≤ v t) →
        (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → vmin * (t - t₀) ≤ s t - s t₀ ∧
          matNorm2 (stm A t t₀) ≤ 2 * Real.sqrt 10 * Real.exp (-vmin * (t - t₀))) ∧
        IsUniformlyExponentiallyStableLTV A) ∧
      (Tendsto s atTop atTop → IsAsymptoticallyStableLTV A) ∧
      ((∃ L : ℝ, Tendsto s atTop (𝓝 L)) → ¬ IsAsymptoticallyStableLTV A) := by
    intro v hv hvpos s A
    have hA : IsPiecewiseContinuousOn (Set.Ici 0) A :=
      hv.comp (g := fun c : ℝ => c • Ac) (continuous_id.smul continuous_const)
    have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable v volume a b := fun a b ha hb =>
      hv.intervalIntegrable (fun x hx => by
        have := hx.1
        simp only [Set.mem_Ici]
        exact le_trans (le_inf ha hb) this)
    have hds : ∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → s t - s t₀ = ∫ τ in t₀..t, v τ := fun t₀ t h0 ht =>
      intervalIntegral.integral_interval_sub_left (hint 0 t le_rfl ht) (hint 0 t₀ le_rfl h0)
    have hstm : ∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → stm A t t₀ = expm Ac (s t - s t₀) := by
      intro t₀ t h0 ht
      rw [hds t₀ t h0 ht]
      exact (stm_eq_exp_of_smul (Set.Ici 0) Set.ordConnected_Ici t₀ h0).1 v Ac hv t ht
    have hpos : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → 0 ≤ s t - s t₀ := by
      intro t₀ t h0 ht
      rw [hds t₀ t h0 (h0.trans ht)]
      exact intervalIntegral.integral_nonneg ht fun x hx => (hvpos x (h0.trans hx.1)).le
    have hb : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ 2 * Real.sqrt 10 := by
      intro t₀ t h0 ht
      rw [hstm t₀ t h0 (h0.trans ht)]
      refine (hnorm' _ (hpos t₀ t h0 ht)).trans ?_
      have : Real.exp (-(s t - s t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hpos t₀ t h0 ht])
      nlinarith [Real.sqrt_nonneg 10]
    have hus : IsUniformlyStableLTV A :=
      (isUniformlyStableLTV_iff_stm_bounded A hA).1.2 ⟨_, hb⟩
    have hls : IsLyapunovStableLTV A :=
      (isLyapunovStableLTV_iff_stm_bounded A hA).2 fun t₀ h0 => ⟨_, fun t ht => hb t₀ t h0 ht⟩
    refine ⟨hstm, fun t₀ t h0 ht => ⟨hpos t₀ t h0 ht, hb t₀ t h0 ht⟩, hus,
      fun vmin hvmin hvle => ?_, fun hs => ?_, ?_⟩
    · have hlow : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → vmin * (t - t₀) ≤ s t - s t₀ := by
        intro t₀ t h0 ht
        rw [hds t₀ t h0 (h0.trans ht)]
        have := intervalIntegral.integral_mono_on ht intervalIntegrable_const
          (hint t₀ t h0 (h0.trans ht)) fun x hx => hvle x (h0.trans hx.1)
        simpa [mul_comm] using this
      have hexpb : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
          matNorm2 (stm A t t₀) ≤ 2 * Real.sqrt 10 * Real.exp (-vmin * (t - t₀)) := by
        intro t₀ t h0 ht
        rw [hstm t₀ t h0 (h0.trans ht)]
        refine (hnorm' _ (hpos t₀ t h0 ht)).trans ?_
        have : Real.exp (-(s t - s t₀)) ≤ Real.exp (-vmin * (t - t₀)) :=
          Real.exp_le_exp.2 (by linarith [hlow t₀ t h0 ht])
        nlinarith [Real.sqrt_nonneg 10]
      refine ⟨fun t₀ t h0 ht => ⟨hlow t₀ t h0 ht, hexpb t₀ t h0 ht⟩, ?_⟩
      refine (isUniformlyExponentiallyStableLTV_iff_stm A hA).2
        ⟨2 * Real.sqrt 10, vmin, ?_, hvmin, hexpb⟩
      have : (1 : ℝ) ≤ Real.sqrt 10 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    · refine (isAsymptoticallyStableLTV_iff_stm_tendsto A hA).2 ⟨hls, fun t₀ h0 => ?_⟩
      have hσ : Tendsto (fun t => s t - s t₀) atTop atTop :=
        tendsto_atTop_add_const_right _ (-s t₀) hs
      have h1 : Tendsto (fun t => Real.exp (-(s t - s t₀))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hσ
      have h2 := (h1.smul_const N₁).add ((h1.pow 2).smul_const N₂)
      simp only [zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hstm t₀ t h0 ht, hexp]
      congr 2
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    · rintro ⟨L, hL⟩ has
      have ht := ((isAsymptoticallyStableLTV_iff_stm_tendsto A hA).1 has).2 0 le_rfl
      have hc : Continuous (expm Ac) := (expm_deriv Ac).1.continuous
      have h2 : Tendsto (fun t => stm A t 0) atTop (𝓝 (expm Ac L)) := by
        have h3 := (hc.tendsto L).comp hL
        refine h3.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        rw [hstm 0 t le_rfl ht]
        simp [s]
      exact robot_expm_ne_zero L (tendsto_nhds_unique h2 ht)
  refine ⟨hexp, ?_, ?_, ?_, ?_, hnorm, hgen, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N₁, vecMulVec]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N₂, vecMulVec]
  · norm_num [dotProduct, Fin.sum_univ_two, mul_comm]
  · norm_num [dotProduct, Fin.sum_univ_two, mul_comm]
  intro v A r
  have hvc : ContinuousOn v (Set.Ici 0) := by
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    have : (0 : ℝ) ≤ t := ht
    exact (by linarith : (0 : ℝ) < 1 + t).ne'
  have hv : IsPiecewiseContinuousOn (Set.Ici 0) v := isPiecewiseContinuousOn_of_continuousOn hvc
  have hvpos : ∀ t, 0 ≤ t → 0 < v t := fun t ht => by simp only [v]; positivity
  obtain ⟨hstm, -, -, -, hAS, -⟩ := hgen v hv hvpos
  have hlog : ∀ t : ℝ, 0 ≤ t → (∫ τ in (0)..t, v τ) = Real.log (1 + t) := by
    intro t ht
    have hd : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun x => Real.log (1 + x)) (v x) x := by
      intro x hx
      rw [Set.uIcc_of_le ht] at hx
      have h1 : (1 + x) ≠ 0 := by linarith [hx.1]
      have := ((hasDerivAt_id x).const_add 1).log h1
      simpa [v, one_div] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hvc.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable]
    simp
  have hlogt : Tendsto (fun t => Real.log (1 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have hstm' : ∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t → stm A t t₀ = expm Ac (Real.log (r t₀ t)) := by
    intro t₀ t h0 ht
    rw [hstm t₀ t h0 ht]
    simp only
    rw [hlog t ht, hlog t₀ h0, Real.log_div (by linarith) (by linarith)]
  have hentry : ∀ t₀ t : ℝ, 0 ≤ t₀ → 0 ≤ t →
      (stm A t t₀ *ᵥ ![1, 0]) 0 = 2 / r t₀ t - 1 / r t₀ t ^ 2 := by
    intro t₀ t h0 ht
    rw [hstm' t₀ t h0 ht]
    exact robot_entry _ (by simp only [r]; positivity)
  have hAS' : IsAsymptoticallyStableLTV A := hAS (hlogt.congr' (by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hlog t ht).symm))
  have hApwc : IsPiecewiseContinuousOn (Set.Ici 0) A :=
    hv.comp (g := fun c : ℝ => c • Ac) (continuous_id.smul continuous_const)
  have hnotUAS : ¬ IsUniformlyAsymptoticallyStableLTV A := by
    rintro ⟨-, δ₀, hδ₀, h⟩
    obtain ⟨T, hT, hT'⟩ := h (δ₀ / 2) (by positivity)
    have hx := hT' T hT _ (isLTVSolutionOn_stm_mulVec hApwc hT ![δ₀, 0])
      (by
        rw [stm_self, Matrix.one_mulVec]
        simp [dotProduct, Fin.sum_univ_two, Real.sqrt_mul_self hδ₀.le]) (T + T) le_rfl
    have hsm : (![δ₀, 0] : Fin 2 → ℝ) = δ₀ • ![1, 0] := by
      ext i; fin_cases i <;> simp
    rw [hsm, Matrix.mulVec_smul] at hx
    set y := stm A (T + T) T *ᵥ ![1, 0]
    have hy0 : y 0 = 2 / r T (T + T) - 1 / r T (T + T) ^ 2 := hentry T (T + T) hT (by linarith)
    have hr1 : 1 ≤ r T (T + T) := by
      simp only [r]; rw [le_div_iff₀ (by linarith)]; linarith
    have hr2 : r T (T + T) < 2 := by
      simp only [r]; rw [div_lt_iff₀ (by linarith)]; linarith
    have hy : 3 / 4 < y 0 := by
      rw [hy0]
      set q := r T (T + T)
      have hq : 0 < q := by linarith
      have hq2 : q < 2 := hr2
      rw [div_sub_div _ _ hq.ne' (by positivity), lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos (mul_pos hq (by linarith : (0 : ℝ) < 2 - q))
        (by linarith : (0 : ℝ) < q - 2 / 3)]
    have hle : |δ₀ * y 0| ≤ Real.sqrt ((δ₀ • y) ⬝ᵥ (δ₀ • y)) := by
      refine Real.abs_le_sqrt ?_
      simp [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (δ₀ * y 1)]
    rw [abs_of_pos (by nlinarith)] at hle
    nlinarith
  refine ⟨hlog, hlogt, hAS', hstm', hentry, ?_, ?_, ?_, ?_, ?_, ?_, hnotUAS, ?_⟩
  · norm_num [r]
  · rw [hentry 0 9 le_rfl (by norm_num)]; norm_num [r]
  · norm_num [r]
  · rw [hentry 9 18 (by norm_num) (by norm_num)]; norm_num [r]
  · rw [abs_lt]; constructor <;> norm_num
  · intro τ
    have h1 : Tendsto (fun t₀ : ℝ => τ / (1 + t₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h2 := h1.const_add 1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t₀ ht₀
    simp only [r]
    field_simp
    ring
  · intro h
    exact hnotUAS ((isUniformlyAsymptoticallyStableLTV_iff_exponential A hApwc).2 h)

/-! ### 11.4 Lyapunov functions for time-varying systems -/

/-- `l11:def:ubpd` A symmetric matrix function `P(t)`, `t ≥ 0`, is uniformly bounded and positive
definite if there are `η, ρ > 0` with `ηI ≤ P(t) ≤ ρI` for all `t ≥ 0`, that is,
`η‖x‖₂² ≤ xᵀP(t)x ≤ ρ‖x‖₂²` for all `x` and `t`.
DECISION: the Loewner order `ηI ≤ P(t)` is `(P(t) - ηI)` positive semidefinite; both readings are
stated. -/
theorem ubpd_spec (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsUniformlyBoundedPosDef P ↔ (∀ t, 0 ≤ t → (P t)ᵀ = P t) ∧
      ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t →
        (P t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - P t).PosSemidef) ∧
    (IsUniformlyBoundedPosDef P ↔ (∀ t, 0 ≤ t → (P t)ᵀ = P t) ∧
      ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
        η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x)) :=
  LinearSystems.isUniformlyBoundedPosDef_spec P

/-- `l11:pro:derivative` Let `P(t)` be symmetric and differentiable and let `x(t)` solve
`ẋ = A(t)x`. Then `d/dt (x(t)ᵀP(t)x(t)) = x(t)ᵀ(A(t)ᵀP(t) + P(t)A(t) + Ṗ(t))x(t)`.
DECISION: on an interval `I` (`I.OrdConnected`) with `A` piecewise continuous on `I` (§8.2); `P`
symmetric with derivative `P'` within `I` at every point of `I`; the identity holds (within `I`) at
every point where `x` has its derivative `A(t)x(t)`, which by `IsLTVSolutionOn` is every point of
`I` off a set with finitely many points in each bounded interval. -/
theorem derivative_along (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hPs : ∀ t ∈ I, (P t)ᵀ = P t) (hP : ∀ t ∈ I, HasDerivWithinAt P (P' t) I t)
    (x : ℝ → Fin n → ℝ) (hx : IsLTVSolutionOn I A x) :
    (∀ t ∈ I, HasDerivWithinAt x (A t *ᵥ x t) I t →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t) ∧
    ∃ S : Set ℝ, (∀ a b, (S ∩ Set.Icc a b).Finite) ∧ ∀ t ∈ I, t ∉ S →
      HasDerivWithinAt (fun s => x s ⬝ᵥ (P s *ᵥ x s))
        (x t ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x t)) I t :=
  LinearSystems.hasDerivWithinAt_quadForm_ltv I hI A hA P P' hPs hP x hx

/-- `l11:lem:diffineq` Let `w : [t₀, ∞) → ℝ` be differentiable and `r` piecewise continuous. If
`ẇ(t) ≤ r(t)w(t)` for all `t ≥ t₀`, then `w(t) ≤ exp(∫_{t₀}^t r)w(t₀)` for all `t ≥ t₀`; if
`ẇ ≥ rw`, the inequality is reversed.
DECISION: "differentiable on `[t₀, ∞)`" is a derivative `w'` within `[t₀, ∞)` (one-sided at
`t₀`); `r` piecewise continuous on `[t₀, ∞)`, so the integral is genuine. -/
theorem diff_inequality (t₀ : ℝ) (w w' r : ℝ → ℝ)
    (hw : ∀ t, t₀ ≤ t → HasDerivWithinAt w (w' t) (Set.Ici t₀) t)
    (hr : IsPiecewiseContinuousOn (Set.Ici t₀) r) :
    ((∀ t, t₀ ≤ t → w' t ≤ r t * w t) →
      ∀ t, t₀ ≤ t → w t ≤ Real.exp (∫ τ in t₀..t, r τ) * w t₀) ∧
    ((∀ t, t₀ ≤ t → r t * w t ≤ w' t) →
      ∀ t, t₀ ≤ t → Real.exp (∫ τ in t₀..t, r τ) * w t₀ ≤ w t) :=
  LinearSystems.le_exp_integral_of_deriv_le t₀ w w' r hw hr

/-- `l11:thm:lyapunov` (part: (i)) Let `P(t)` be a differentiable symmetric matrix function with
`ηI ≤ P(t) ≤ ρI`, `η, ρ > 0`. If `A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) ≤ 0` for all `t ≥ 0`, the origin is
uniformly stable, with `‖x(t)‖₂ ≤ √(ρ/η)‖x(t₀)‖₂`.
DECISION: `A` piecewise continuous on `[0, ∞)` (§8.2); `P` differentiable within `[0, ∞)`; matrix
inequalities as quadratic forms; the bound for every solution and all `t ≥ t₀ ≥ 0`. -/
theorem lyapunov_ltv_stable (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x))
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ 0) :
    IsUniformlyStableLTV A ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (ρ / η) * Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.isUniformlyStableLTV_of_lyapunov A hA P P' hP hPs η ρ hη hρ hPb hdec

/-- `l11:thm:lyapunov` (part: (ii)) With `P` as in part (i), if there is `ν > 0` with
`A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) ≤ -νI` for all `t ≥ 0`, the origin is uniformly exponentially stable,
with `‖x(t)‖₂ ≤ √(ρ/η)e^{-(ν/(2ρ))(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀ ≥ 0`.
DECISION: as part (i). -/
theorem lyapunov_ltv_exponential (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t)
    (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 < ρ)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x))
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * (x ⬝ᵥ x)) :
    IsUniformlyExponentiallyStableLTV A ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₀) A x → ∀ t, t₀ ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.sqrt (ρ / η) * Real.exp (-(ν / (2 * ρ)) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_of_lyapunov A hA P P' hP hPs η ρ hη hρ hPb ν hν
    hdec

namespace RobotlyapEx

/-- Helper (l11:ex:robotlyap): `(cA_c)ᵀP_c + P_c(cA_c) + 0 = -cI`. -/
theorem robotlyap_lyap_smul (c : ℝ) :
    (c • (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * !![5 / 4, 1 / 4; 1 / 4, 1 / 4] +
      !![5 / 4, 1 / 4; 1 / 4, 1 / 4] * (c • (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ)) + 0 =
      -(c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Helper (l11:ex:robotlyap): `xᵀ(-cI)x = -c‖x‖₂²`. -/
theorem robotlyap_quad_neg_smul (c : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (-(c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ x) = -c * (x ⬝ᵥ x) := by
  rw [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_neg, dotProduct_smul,
    smul_eq_mul, neg_mul]

/-- Helper (l11:ex:robotlyap): `ηI ≤ P_c ≤ ρI`, `η = (3 - √5)/4`, `ρ = (3 + √5)/4`. -/
theorem robotlyap_bounds (x : Fin 2 → ℝ) :
    (3 - Real.sqrt 5) / 4 * (x ⬝ᵥ x) ≤
        x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ∧
      x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤
        (3 + Real.sqrt 5) / 4 * (x ⬝ᵥ x) := by
  set s := Real.sqrt 5 with hs
  have h5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have k1 : x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) -
      (3 - s) / 4 * (x ⬝ᵥ x) = (2 + s) / 4 * (x 0 + (s - 2) * x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(x 0 * x 1 / 2 + (s - 2) * x 1 ^ 2 / 4)) * h5
  have k2 : (3 + s) / 4 * (x ⬝ᵥ x) -
      x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
      (2 + s) / 4 * (x 1 - (s - 2) * x 0) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (x 0 * x 1 / 2 - (s - 2) * x 0 ^ 2 / 4) * h5
  have p1 : 0 ≤ (2 + s) / 4 * (x 0 + (s - 2) * x 1) ^ 2 := by positivity
  have p2 : 0 ≤ (2 + s) / 4 * (x 1 - (s - 2) * x 0) ^ 2 := by positivity
  constructor <;> linarith

/-- Helper (l11:ex:robotlyap): `2.2360 < √5 < 2.2361`. -/
theorem robotlyap_sqrt5_bounds : 2.2360 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Helper (l11:ex:robotlyap): `3.1622 < √10 < 3.1623`. -/
theorem robotlyap_sqrt10_bounds : 3.1622 < Real.sqrt 10 ∧ Real.sqrt 10 < 3.1623 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end RobotlyapEx

set_option linter.flexible false in
open RobotlyapEx in
/-- `l11:ex:robotlyap` For `ẋ = v̄(t)A_cx` take the constant `P_c` solving `A_cᵀP + PA_c = -I`:
with `P = [p₁ p₂; p₂ p₃]` the equation reads `[-4p₂, p₁ - 3p₂ - 2p₃; p₁ - 3p₂ - 2p₃, 2p₂ - 6p₃]
= -I`, so `P_c = [5/4 1/4; 1/4 1/4]`, with eigenvalues `(3 ± √5)/4` (`tr P_c = 3/2`,
`det P_c = 1/4`). Since `Ṗ = 0`, `A(t)ᵀP_c + P_cA(t) + Ṗ_c = -v̄(t)I`. If `v̄ ≥ v_min > 0`,
l11:thm:lyapunov (ii) applies with `η = (3 - √5)/4`, `ρ = (3 + √5)/4`, `ν = v_min`:
`‖x(t)‖₂ ≤ ((3 + √5)/2)exp(-(2v_min/(3 + √5))(t - t₀))‖x(t₀)‖₂`, since `√(ρ/η) = (3 + √5)/2 ≈ 2.62`
and `ν/(2ρ) = 2v_min/(3 + √5) ≈ 0.38v_min`; l11:ex:robot had the better rate `v_min` and the worse
overshoot `2√10 ≈ 6.32`. For the slowing robot `v̄(t) = 1/(1 + t)` the derivative `-v̄(t)‖x‖₂²` is
negative at each instant, no `ν` works for all `t`, and part (i) gives uniform stability.
DECISION: speed profiles as in l11:ex:robot; "the equation reads" for every symmetric `P`;
`P_c` is its unique symmetric solution; "≈ 0.38 v_min" is the coefficient `2/(3 + √5) ≈ 0.38`;
"better/worse" are the strict inequalities. -/
theorem robotlyap_example :
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let Pc : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    (∀ p₁ p₂ p₃ : ℝ, Acᵀ * !![p₁, p₂; p₂, p₃] + !![p₁, p₂; p₂, p₃] * Ac =
      !![-4 * p₂, p₁ - 3 * p₂ - 2 * p₃; p₁ - 3 * p₂ - 2 * p₃, 2 * p₂ - 6 * p₃]) ∧
    Acᵀ * Pc + Pc * Ac = -1 ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℝ, Pᵀ = P → Acᵀ * P + P * Ac = -1 → P = Pc) ∧
    Pc.PosDef ∧ Pc.trace = 3 / 2 ∧ Pc.det = 1 / 4 ∧
    Pc.charpoly = (X - C ((3 + Real.sqrt 5) / 4)) * (X - C ((3 - Real.sqrt 5) / 4)) ∧
    (∀ v : ℝ → ℝ, ∀ t : ℝ,
      (v t • Ac)ᵀ * Pc + Pc * (v t • Ac) + 0 = -(v t • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (∀ v : ℝ → ℝ, IsPiecewiseContinuousOn (Set.Ici 0) v → (∀ t, 0 ≤ t → 0 < v t) →
      ∀ vmin : ℝ, 0 < vmin → (∀ t, 0 ≤ t → vmin ≤ v t) →
        IsUniformlyExponentiallyStableLTV (fun t => v t • Ac) ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ,
          IsLTVSolutionOn (Set.Ici t₀) (fun t => v t • Ac) x → ∀ t, t₀ ≤ t →
            Real.sqrt (x t ⬝ᵥ x t) ≤ (3 + Real.sqrt 5) / 2 *
              Real.exp (-(2 * vmin / (3 + Real.sqrt 5)) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    Real.sqrt (((3 + Real.sqrt 5) / 4) / ((3 - Real.sqrt 5) / 4)) = (3 + Real.sqrt 5) / 2 ∧
    (∀ vmin : ℝ, vmin / (2 * ((3 + Real.sqrt 5) / 4)) = 2 * vmin / (3 + Real.sqrt 5)) ∧
    |(3 + Real.sqrt 5) / 2 - 2.62| < 0.005 ∧ |2 / (3 + Real.sqrt 5) - 0.38| < 0.005 ∧
    |2 * Real.sqrt 10 - 6.32| < 0.005 ∧
    (∀ vmin : ℝ, 0 < vmin → 2 * vmin / (3 + Real.sqrt 5) < vmin) ∧
    (3 + Real.sqrt 5) / 2 < 2 * Real.sqrt 10 ∧
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 / (1 + t)) • Ac
    (∀ t : ℝ, 0 ≤ t → ∀ x : Fin 2 → ℝ, x ≠ 0 →
      x ⬝ᵥ (((A t)ᵀ * Pc + Pc * A t + 0) *ᵥ x) < 0) ∧
    (¬ ∃ ν : ℝ, 0 < ν ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (((A t)ᵀ * Pc + Pc * A t + 0) *ᵥ x) ≤ -ν * (x ⬝ᵥ x)) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : Fin 2 → ℝ, x ⬝ᵥ (((A t)ᵀ * Pc + Pc * A t + 0) *ᵥ x) ≤ 0) ∧
    IsUniformlyStableLTV A := by
  intro Ac Pc
  set s := Real.sqrt 5 with hs
  have h5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ⟨s1, s2⟩ := robotlyap_sqrt5_bounds
  have ⟨r1, r2⟩ := robotlyap_sqrt10_bounds
  have hlyap : ∀ c : ℝ,
      (c • Ac)ᵀ * Pc + Pc * (c • Ac) + 0 = -(c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    robotlyap_lyap_smul
  have hquad : ∀ c : ℝ, ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (((c • Ac)ᵀ * Pc + Pc * (c • Ac) + 0) *ᵥ x) = -c * (x ⬝ᵥ x) := fun c x => by
    rw [hlyap, robotlyap_quad_neg_smul]
  have hxx : ∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsqrt : Real.sqrt (((3 + s) / 4) / ((3 - s) / 4)) = (3 + s) / 2 := by
    have hne : (3 - s) / 4 ≠ 0 := by
      have : s < 3 := by linarith
      intro h; linarith
    rw [show ((3 + s) / 4) / ((3 - s) / 4) = ((3 + s) / 2) ^ 2 by
      rw [div_eq_iff hne]
      linear_combination ((3 + s) / 16) * h5]
    exact Real.sqrt_sq (by positivity)
  have hrate : ∀ vmin : ℝ, vmin / (2 * ((3 + s) / 4)) = 2 * vmin / (3 + s) := fun vmin => by
    field_simp
    ring
  have hP1 : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun _ : ℝ => Pc)
      ((fun _ : ℝ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) t) (Set.Ici 0) t :=
    fun t _ => hasDerivWithinAt_const _ _ _
  have hPs : ∀ t : ℝ, 0 ≤ t → ((fun _ : ℝ => Pc) t)ᵀ = (fun _ : ℝ => Pc) t := fun _ _ => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pc]
  have hPb : ∀ t : ℝ, 0 ≤ t → ∀ x : Fin 2 → ℝ,
      (3 - s) / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((fun _ : ℝ => Pc) t *ᵥ x) ∧
        x ⬝ᵥ ((fun _ : ℝ => Pc) t *ᵥ x) ≤ (3 + s) / 4 * (x ⬝ᵥ x) := fun _ _ x =>
    robotlyap_bounds x
  have hη : 0 < (3 - s) / 4 := by linarith
  have hρ : 0 < (3 + s) / 4 := by linarith
  refine ⟨fun p₁ p₂ p₃ => ?_, ?_, fun P hPt hP => ?_, ?_, ?_, ?_, ?_, fun v t => hlyap (v t),
    fun v hv hvpos vmin hvmin hvle => ?_, hsqrt, hrate, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Ac, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Ac, Pc, Matrix.mul_apply, Fin.sum_univ_two]
  · have e := fun i j => congrFun (congrFun hP i) j
    have es := fun i j => congrFun (congrFun hPt i) j
    have e00 := e 0 0
    have e01 := e 0 1
    have e11 := e 1 1
    have s01 := es 0 1
    simp [Ac, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11 s01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pc] <;> linarith
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Pc]
    · have hb := (robotlyap_bounds x).1
      have hp : 0 < x ⬝ᵥ x := Real.sqrt_pos.1 (sqrt_dotProduct_self_pos hx)
      simp only [star_trivial]
      have : 0 < (3 - s) / 4 * (x ⬝ᵥ x) := mul_pos hη hp
      linarith
  · norm_num [Pc, Matrix.trace_fin_two]
  · norm_num [Pc, Matrix.det_fin_two]
  · refine charpoly_fin_two_eq_X_sub_C_mul_of_trace_det Pc _ _ ?_ ?_
    · norm_num [Pc, Matrix.trace_fin_two]; ring
    · norm_num [Pc, Matrix.det_fin_two]; linear_combination (-1 / 16 : ℝ) * h5
  · have hA : IsPiecewiseContinuousOn (Set.Ici 0) (fun t => v t • Ac) :=
      hv.comp (g := fun c : ℝ => c • Ac) (continuous_id.smul continuous_const)
    have h := isUniformlyExponentiallyStableLTV_of_lyapunov (fun t => v t • Ac) hA
      (fun _ => Pc) (fun _ => 0) hP1 hPs ((3 - s) / 4) ((3 + s) / 4) hη hρ hPb vmin hvmin
      (fun t ht x => by
        show x ⬝ᵥ (((v t • Ac)ᵀ * Pc + Pc * (v t • Ac) + 0) *ᵥ x) ≤ -vmin * (x ⬝ᵥ x)
        rw [hquad]
        have := hvle t ht
        nlinarith [hxx x])
    refine ⟨h.1, fun t₀ ht₀ x hx t ht => (h.2 t₀ ht₀ x hx t ht).trans_eq ?_⟩
    rw [hsqrt, hrate]
  · rw [abs_lt]; constructor <;> linarith
  · have h3 : 0 < 3 + s := by linarith
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ h3]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]; nlinarith
  · rw [abs_lt]; constructor <;> linarith
  · intro vmin hvmin
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · linarith
  · intro A
    have hqA : ∀ t : ℝ, ∀ x : Fin 2 → ℝ,
        x ⬝ᵥ (((A t)ᵀ * Pc + Pc * A t + 0) *ᵥ x) = -(1 / (1 + t)) * (x ⬝ᵥ x) := fun t x =>
      hquad _ x
    refine ⟨fun t ht x hx => ?_, ?_, fun t ht x => ?_, ?_⟩
    · rw [hqA]
      have hp : 0 < x ⬝ᵥ x := Real.sqrt_pos.1 (sqrt_dotProduct_self_pos hx)
      have : 0 < 1 / (1 + t) := by positivity
      nlinarith
    · rintro ⟨ν, hν, h⟩
      have h1 := h (1 / ν) (by positivity) ![1, 0]
      rw [hqA] at h1
      simp [dotProduct, Fin.sum_univ_two] at h1
      have e : (1 + ν⁻¹)⁻¹ = ν / (ν + 1) := by field_simp
      rw [e, le_div_iff₀ (by linarith)] at h1
      nlinarith
    · rw [hqA]
      have : 0 < 1 / (1 + t) := by positivity
      nlinarith [hxx x]
    · have hA : IsPiecewiseContinuousOn (Set.Ici 0) A := by
        refine isPiecewiseContinuousOn_of_continuousOn ?_
        change ContinuousOn (fun t : ℝ => (1 / (1 + t)) • Ac) _
        refine ContinuousOn.smul (f := fun t : ℝ => 1 / (1 + t)) ?_ continuousOn_const
        refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
        intro t ht
        have : (0 : ℝ) ≤ t := ht
        exact (by linarith : (0 : ℝ) < 1 + t).ne'
      exact (isUniformlyStableLTV_of_lyapunov A hA (fun _ => Pc) (fun _ => 0) hP1 hPs
        ((3 - s) / 4) ((3 + s) / 4) hη hρ hPb (fun t ht x => by
          show x ⬝ᵥ (((A t)ᵀ * Pc + Pc * A t + 0) *ᵥ x) ≤ 0
          rw [hqA]
          have : 0 < 1 / (1 + t) := by positivity
          nlinarith [hxx x])).1

namespace ScalarPEx

/-- Helper (l11:ex:scalarP): `[c] = c • I` for `1 × 1` matrices. -/
lemma fin_one_eq_smul_one (c : ℝ) : !![c] = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l11:ex:scalarP): `xᵀ[c]x = c xᵀx`. -/
lemma dotProduct_fin_one_mulVec (c : ℝ) (x : Fin 1 → ℝ) : x ⬝ᵥ (!![c] *ᵥ x) = c * (x ⬝ᵥ x) := by
  rw [mulVec_fin_one_mat, dotProduct_smul, smul_eq_mul]

/-- Helper (l11:ex:scalarP): `0 ≤ xᵀx` on `Fin 1`. -/
lemma dotProduct_self_nonneg_fin_one (x : Fin 1 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_one]; exact mul_self_nonneg _

end ScalarPEx

open ScalarPEx in
/-- `l11:ex:scalarP` For `ẋ = α(t)x`, `α(t) = -1 + 3 cos 2t`: a constant `P = p > 0` gives
`2α(t)p`, positive whenever `cos 2t > 1/3`, so no constant `P` satisfies even the condition of
l11:thm:lyapunov (i). With `P(t) = e^{-3 sin 2t}`: `Ṗ = -6 cos 2t P`,
`2α(t)P(t) + Ṗ(t) = -2P(t) ≤ -2e^{-3}`, and `e^{-3} ≤ P(t) ≤ e^3`; the theorem applies with
`η = e^{-3}`, `ρ = e^3`, `ν = 2e^{-3}` and gives uniform exponential stability with
`√(ρ/η) = e^3` and rate `ν/(2ρ) = e^{-6} ≈ 0.0025`. The explicit solution
`x(t) = exp(-(t - t₀) + (3/2)(sin 2t - sin 2t₀))x(t₀)` decays at rate `1` with overshoot at most
`e^3`.
DECISION: the scalar system on `Fin 1` (`P(t)` a `1 × 1` matrix); "no constant `P`" is: for every
`p > 0` the condition `2α(t)p ≤ 0` fails at some `t ≥ 0`; the explicit solution as `Φ(t, t₀)`. -/
theorem scalarP_example :
    let α : ℝ → ℝ := fun t => -1 + 3 * Real.cos (2 * t)
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![α t]
    let p : ℝ → ℝ := fun t => Real.exp (-3 * Real.sin (2 * t))
    (∀ q : ℝ, 0 < q → ∀ t : ℝ, 1 / 3 < Real.cos (2 * t) → 0 < 2 * α t * q) ∧
    (∀ q : ℝ, 0 < q → ¬ ∀ t : ℝ, 0 ≤ t → 2 * α t * q ≤ 0) ∧
    (∀ t : ℝ, HasDerivAt p (-6 * Real.cos (2 * t) * p t) t) ∧
    (∀ t : ℝ, 2 * α t * p t + -6 * Real.cos (2 * t) * p t = -2 * p t ∧
      -2 * p t ≤ -2 * Real.exp (-3)) ∧
    (∀ t : ℝ, Real.exp (-3) ≤ p t ∧ p t ≤ Real.exp 3) ∧
    IsUniformlyExponentiallyStableLTV A ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.exp 3 * Real.exp (-Real.exp (-6) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    Real.sqrt (Real.exp 3 / Real.exp (-3)) = Real.exp 3 ∧
    2 * Real.exp (-3) / (2 * Real.exp 3) = Real.exp (-6) ∧ |Real.exp (-6) - 0.0025| < 0.00005 ∧
    (∀ t t₀ : ℝ, stm A t t₀ =
      !![Real.exp (-(t - t₀) + 3 / 2 * (Real.sin (2 * t) - Real.sin (2 * t₀)))]) ∧
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 1 → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x →
      ∀ t, t₀ ≤ t →
        x t 0 = Real.exp (-(t - t₀) + 3 / 2 * (Real.sin (2 * t) - Real.sin (2 * t₀))) * x t₀ 0) ∧
    ∀ t₀ t : ℝ, t₀ ≤ t → |stm A t t₀ 0 0| ≤ Real.exp 3 * Real.exp (-(t - t₀)) := by
  intro α A p
  have hαc : Continuous α := by fun_prop
  have hA : IsPiecewiseContinuousOn (Set.Ici 0) A :=
    isPiecewiseContinuousOn_of_continuousOn (by
      refine Continuous.continuousOn ?_
      exact continuous_matrix fun i j => by fin_cases i; fin_cases j; exact hαc)
  have hp : ∀ t : ℝ, HasDerivAt p (-6 * Real.cos (2 * t) * p t) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul 2).sin.const_mul (-3)).exp
    convert h using 1
    · rfl
    · change -6 * Real.cos (2 * t) * Real.exp (-3 * Real.sin (2 * t)) = _
      simp only [id]
      ring
  have hpb : ∀ t : ℝ, Real.exp (-3) ≤ p t ∧ p t ≤ Real.exp 3 := by
    intro t
    have h1 := Real.sin_le_one (2 * t)
    have h2 := Real.neg_one_le_sin (2 * t)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hid : ∀ t : ℝ, 2 * α t * p t + -6 * Real.cos (2 * t) * p t = -2 * p t := by
    intro t; simp only [α]; ring
  have hsq : Real.sqrt (Real.exp 3 / Real.exp (-3)) = Real.exp 3 := by
    rw [← Real.exp_sub, show (3 : ℝ) - -3 = 3 + 3 by norm_num, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hrate : 2 * Real.exp (-3) / (2 * Real.exp 3) = Real.exp (-6) := by
    rw [mul_div_mul_left _ _ two_ne_zero, ← Real.exp_sub]; norm_num
  have hlyap := isUniformlyExponentiallyStableLTV_of_lyapunov A hA (fun t => !![p t])
    (fun t => !![-6 * Real.cos (2 * t) * p t])
    (fun t _ => by
      have h := ((hp t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasDerivWithinAt
        (s := Set.Ici 0)
      simp only [← fin_one_eq_smul_one] at h
      exact h)
    (fun t _ => by ext i j; fin_cases i; fin_cases j; rfl)
    (Real.exp (-3)) (Real.exp 3) (Real.exp_pos _) (Real.exp_pos _)
    (fun t _ x => by
      rw [dotProduct_fin_one_mulVec]
      have := dotProduct_self_nonneg_fin_one x
      exact ⟨mul_le_mul_of_nonneg_right (hpb t).1 this,
        mul_le_mul_of_nonneg_right (hpb t).2 this⟩)
    (2 * Real.exp (-3)) (by positivity)
    (fun t _ x => by
      have hM : (A t)ᵀ * !![p t] + !![p t] * A t + !![-6 * Real.cos (2 * t) * p t] =
          !![-2 * p t] := by
        rw [← hid t]
        ext i j; fin_cases i; fin_cases j
        simp [A, Matrix.mul_apply]
        ring
      rw [hM, dotProduct_fin_one_mulVec]
      have := dotProduct_self_nonneg_fin_one x
      nlinarith [(hpb t).1])
  rw [hsq, hrate] at hlyap
  have hF : ∀ s : ℝ, HasDerivAt (fun s => -s + 3 / 2 * Real.sin (2 * s)) (α s) s := by
    intro s
    have h := (hasDerivAt_id s).neg.add (((hasDerivAt_id s).const_mul 2).sin.const_mul (3 / 2))
    convert h using 1
    · funext y; simp only [Pi.add_apply, Pi.neg_apply, id]
    · change -1 + 3 * Real.cos (2 * s) = _
      simp only [id]
      ring
  have hstm : ∀ t t₀ : ℝ, stm A t t₀ =
      !![Real.exp (-(t - t₀) + 3 / 2 * (Real.sin (2 * t) - Real.sin (2 * t₀)))] := by
    intro t t₀
    rw [stm_fin_one_of_hasDerivAt hαc hF]
    congr 2
    ring_nf
  have hexp6 : |Real.exp (-6) - 0.0025| < 0.00005 := by
    rw [Real.exp_neg, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    have h1 : (2.71 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    have h2 : Real.exp 1 ^ 6 < (2.72 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos _).le (by norm_num)
    set E := Real.exp 1 ^ 6
    have hE : 0 < E := by positivity
    have hinv := mul_inv_cancel₀ hE.ne'
    have hi := inv_pos.2 hE
    norm_num at h1 h2
    rw [abs_sub_lt_iff]
    constructor <;> nlinarith [mul_pos hi (sub_pos.2 h1), mul_pos hi (sub_pos.2 h2)]
  refine ⟨fun q hq t ht => by simp only [α]; nlinarith, fun q hq h => ?_, hp,
    fun t => ⟨hid t, by linarith [(hpb t).1]⟩, hpb, hlyap.1, hlyap.2, hsq, hrate, hexp6, hstm,
    fun t₀ ht₀ x hx t ht => ?_, fun t₀ t _ => ?_⟩
  · have := h 0 le_rfl
    simp only [α, mul_zero, Real.cos_zero] at this
    linarith
  · rw [ltvSolution_eq_stm_mulVec_Ici hA ht₀ hx ht, hstm, mulVec_fin_one_mat]
    rfl
  · rw [hstm]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    have h1 := Real.sin_le_one (2 * t)
    have h2 := Real.neg_one_le_sin (2 * t₀)
    exact Real.exp_le_exp.2 (by linarith)


open FamilylyapEx in
/-- `l11:ex:familylyap` For `A_a(t)` of l11:ex:family take `P = I`. With `w(t) = (cos t, -sin t)`, a
unit vector, `A_a(t)ᵀ + A_a(t) = [-2 + 2a cos²t, -2a sin t cos t; -2a sin t cos t, -2 + 2a sin²t]
= -2I + 2a wwᵀ`, with eigenvalues `-2` (eigenvector `⊥ w`) and `-2 + 2a` (eigenvector `w`). Hence
`A_aᵀ + A_a ≤ -2(1 - a)I` for `a ≥ 0`, and for `0 ≤ a < 1` l11:thm:lyapunov (ii) (`η = ρ = 1`,
`ν = 2(1 - a)`) gives uniform exponential stability with `M = 1` and rate `1 - a`, exactly
`‖Φ(t, t₀)‖₂ = e^{(a-1)(t - t₀)}`. For `a < 0`, `ν = 2` and the rate is `1`. For `a = 1`, part (i)
gives uniform stability. For `a > 1` the inequality fails, and so must every `P(t)`. Finally
`A_a(t) = A₀ + a w(t)w(t)ᵀ` with the Hurwitz `A₀ = [-1 1; -1 -1]`, perturbed by a matrix of norm
`|a|`.
DECISION: "`P = I` fails for `a > 1`" is: `A_aᵀ + A_a` is positive in direction `w(t)`; "so must
every `P(t)`" is: no differentiable symmetric `P` with `ηI ≤ P ≤ ρI` satisfies the hypothesis of
l11:thm:lyapunov (i); exactness of the rate for `0 ≤ a ≤ 1`, `t ≥ t₀`. -/
theorem familylyap_example :
    let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a t =>
      !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
        -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]
    let w : ℝ → Fin 2 → ℝ := fun t => ![Real.cos t, -Real.sin t]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; -1, -1]
    (∀ t : ℝ, w t ⬝ᵥ w t = 1) ∧
    (∀ a t : ℝ, (A a t)ᵀ + A a t =
      !![-2 + 2 * a * Real.cos t ^ 2, -2 * a * Real.sin t * Real.cos t;
        -2 * a * Real.sin t * Real.cos t, -2 + 2 * a * Real.sin t ^ 2] ∧
      (A a t)ᵀ + A a t = -(2 : ℝ) • 1 + (2 * a) • vecMulVec (w t) (w t)) ∧
    (∀ a t : ℝ, ((A a t)ᵀ + A a t) *ᵥ w t = (-2 + 2 * a) • w t ∧
      ((A a t)ᵀ + A a t) *ᵥ ![Real.sin t, Real.cos t] = (-2 : ℝ) • ![Real.sin t, Real.cos t] ∧
      ![Real.sin t, Real.cos t] ⬝ᵥ w t = 0) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ t : ℝ, ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (((A a t)ᵀ * 1 + 1 * A a t + 0) *ᵥ x) ≤ -(2 * (1 - a)) * (x ⬝ᵥ x)) ∧
    (∀ a : ℝ, 0 ≤ a → a < 1 → IsUniformlyExponentiallyStableLTV (A a) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (Set.Ici t₀) (A a) x →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
          1 * Real.exp (-(1 - a) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      matNorm2 (stm (A a) t t₀) = Real.exp ((a - 1) * (t - t₀))) ∧
    (∀ a : ℝ, a < 0 → (∀ t : ℝ, ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (((A a t)ᵀ * 1 + 1 * A a t + 0) *ᵥ x) ≤ -2 * (x ⬝ᵥ x)) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (Set.Ici t₀) (A a) x →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
          1 * Real.exp (-1 * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    ((∀ t : ℝ, ∀ x : Fin 2 → ℝ, x ⬝ᵥ (((A 1 t)ᵀ * 1 + 1 * A 1 t + 0) *ᵥ x) ≤ 0) ∧
      IsUniformlyStableLTV (A 1)) ∧
    (∀ a : ℝ, 1 < a → (∀ t : ℝ, 0 < w t ⬝ᵥ (((A a t)ᵀ * 1 + 1 * A a t) *ᵥ w t)) ∧
      ¬ ∃ (P P' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (η ρ : ℝ), 0 < η ∧ 0 < ρ ∧
        ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧ (P t)ᵀ = P t ∧
          ∀ x : Fin 2 → ℝ, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) ∧
            x ⬝ᵥ (((A a t)ᵀ * P t + P t * A a t + P' t) *ᵥ x) ≤ 0) ∧
    IsHurwitz A₀ ∧
    ∀ a t : ℝ, A a t = A₀ + a • vecMulVec (w t) (w t) ∧
      matNorm2 (a • vecMulVec (w t) (w t)) = |a| := by
  intro A w A₀
  have hA : A = famA := rfl
  have hsc := Real.sin_sq_add_cos_sq
  have hww : ∀ t : ℝ, w t ⬝ᵥ w t = 1 := fun t => by
    simp [w, dotProduct, Fin.sum_univ_two]; linear_combination Real.cos_sq_add_sin_sq t
  have hquad := fam_quad
  have hnorm := fam_rot_norm_sq
  have hP1 : ∀ t, 0 ≤ t → ∀ x : Fin 2 → ℝ, 1 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((fun _ : ℝ =>
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) t *ᵥ x) ∧
      x ⬝ᵥ ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t *ᵥ x) ≤ 1 * (x ⬝ᵥ x) := by
    intro t _ x; simp
  have hPd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((fun _ : ℝ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) t) (Set.Ici 0) t :=
    fun t _ => hasDerivWithinAt_const _ _ _
  have hPs : ∀ t, 0 ≤ t → ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t)ᵀ =
      (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t := fun _ _ => Matrix.transpose_one
  -- quadratic-form bound
  have hdec : ∀ a : ℝ, 0 ≤ a → ∀ t : ℝ, ∀ x : Fin 2 → ℝ,
      x ⬝ᵥ (((A a t)ᵀ * 1 + 1 * A a t + 0) *ᵥ x) ≤ -(2 * (1 - a)) * (x ⬝ᵥ x) := by
    intro a ha t x
    rw [hA, hquad, hnorm t x]
    nlinarith [mul_nonneg ha (sq_nonneg (Real.sin t * x 0 + Real.cos t * x 1))]
  refine ⟨hww, fun a t => ⟨?_, ?_⟩, fun a t => ⟨?_, ?_, ?_⟩, hdec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, w, vecMulVec] <;> ring
  · ext i
    fin_cases i
    · simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (2 * a * Real.cos t) * hsc t
    · simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-2 * a * Real.sin t) * hsc t
  · ext i
    fin_cases i
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · simp [w, dotProduct, Fin.sum_univ_two]
    ring
  · -- 0 ≤ a < 1
    intro a ha ha1
    have h := isUniformlyExponentiallyStableLTV_of_lyapunov (A a) (famA_pwc a _)
      (fun _ => 1) (fun _ => 0) hPd hPs 1 1 one_pos one_pos hP1 (2 * (1 - a)) (by linarith)
      (fun t _ x => hdec a ha t x)
    refine ⟨h.1, fun t₀ ht₀ x hx t ht => (h.2 t₀ ht₀ x hx t ht).trans_eq ?_⟩
    congr 3
    · simp
    · ring
  · -- exact norm
    intro a ha ha1 t₀ t ht₀ ht
    rw [hA, stm_famA, fam_matNorm2_rotDiag _ _ _ _ (Real.exp_pos _).le (Real.exp_pos _).le]
    exact max_eq_left (Real.exp_le_exp.2 (by nlinarith))
  · -- a < 0
    intro a ha
    have hd2 : ∀ t : ℝ, ∀ x : Fin 2 → ℝ,
        x ⬝ᵥ (((A a t)ᵀ * 1 + 1 * A a t + 0) *ᵥ x) ≤ -2 * (x ⬝ᵥ x) := by
      intro t x
      rw [hA, hquad]
      nlinarith [mul_nonneg (neg_nonneg.2 ha.le) (sq_nonneg (Real.cos t * x 0 - Real.sin t * x 1))]
    have h := isUniformlyExponentiallyStableLTV_of_lyapunov (A a) (famA_pwc a _)
      (fun _ => 1) (fun _ => 0) hPd hPs 1 1 one_pos one_pos hP1 2 two_pos
      (fun t _ x => hd2 t x)
    refine ⟨hd2, fun t₀ ht₀ x hx t ht => (h.2 t₀ ht₀ x hx t ht).trans_eq ?_⟩
    congr 3
    · simp
    · norm_num
  · -- a = 1
    have hd : ∀ t : ℝ, ∀ x : Fin 2 → ℝ, x ⬝ᵥ (((A 1 t)ᵀ * 1 + 1 * A 1 t + 0) *ᵥ x) ≤ 0 := by
      intro t x
      have := hdec 1 zero_le_one t x
      simpa using this
    exact ⟨hd, (isUniformlyStableLTV_of_lyapunov (A 1) (famA_pwc 1 _) (fun _ => 1) (fun _ => 0)
      hPd hPs 1 1 one_pos one_pos hP1 (fun t _ x => hd t x)).1⟩
  · -- a > 1
    intro a ha
    refine ⟨fun t => ?_, ?_⟩
    · have h := hquad a t (w t)
      rw [add_zero] at h
      rw [hA, h, hww]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1 := by
        linear_combination Real.cos_sq_add_sin_sq t
      rw [this]
      linarith
    · rintro ⟨P, P', η, ρ, hη, hρ, hP⟩
      have hus := isUniformlyStableLTV_of_lyapunov (A a) (famA_pwc a _) P P'
        (fun t ht => (hP t ht).1) (fun t ht => (hP t ht).2.1) η ρ hη hρ
        (fun t ht x => ⟨((hP t ht).2.2 x).1, ((hP t ht).2.2 x).2.1⟩)
        (fun t ht x => ((hP t ht).2.2 x).2.2)
      have hsol : IsLTVSolutionOn (Set.Ici 0) (A a)
          (fun t : ℝ => Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t]) :=
        fam_isLTVSolutionOn_of_hasDerivAt (fam_hasDerivAt_xg a)
      have hn : ∀ t : ℝ, Real.sqrt ((Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t]) ⬝ᵥ
          (Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t])) = Real.exp ((a - 1) * t) := by
        intro t
        have := hww t
        simp only [w] at this
        rw [smul_dotProduct, dotProduct_smul, this, smul_eq_mul, smul_eq_mul, mul_one,
          Real.sqrt_mul_self (Real.exp_pos _).le]
      set K := Real.sqrt (ρ / η)
      have hK : 0 ≤ K := Real.sqrt_nonneg _
      have hT : 0 ≤ K / (a - 1) := div_nonneg hK (by linarith)
      have h := hus.2 0 le_rfl _ hsol (K / (a - 1)) hT
      rw [hn, hn] at h
      simp only [mul_zero, Real.exp_zero, mul_one] at h
      rw [mul_div_cancel₀ _ (by linarith : (a - 1) ≠ 0)] at h
      have h2 := Real.add_one_le_exp K
      linarith
  · -- Hurwitz
    refine fam_isHurwitz_of_trace_det A₀ ?_ ?_
    · norm_num [A₀, Matrix.trace_fin_two]
    · norm_num [A₀, Matrix.det_fin_two]
  · intro a t
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, A₀, w, vecMulVec] <;> ring_nf <;> simp
    · have hMv : ∀ v : Fin 2 → ℝ, Real.sqrt (((a • vecMulVec (w t) (w t)) *ᵥ v) ⬝ᵥ
          ((a • vecMulVec (w t) (w t)) *ᵥ v)) =
          |a| * |Real.cos t * v 0 - Real.sin t * v 1| := by
        intro v
        have e : ((a • vecMulVec (w t) (w t)) *ᵥ v) ⬝ᵥ ((a • vecMulVec (w t) (w t)) *ᵥ v) =
            (a * (Real.cos t * v 0 - Real.sin t * v 1)) ^ 2 := by
          simp [w, vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          linear_combination (a * (Real.cos t * v 0 - Real.sin t * v 1)) ^ 2 * hsc t
        rw [e, Real.sqrt_sq_eq_abs, abs_mul]
      refine matNorm2_eq_of_bound _ _ (fun v => ?_) (w t) ?_ ?_
      · rw [hMv]
        refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (abs_nonneg _)
        rw [hnorm t v]
        nlinarith [sq_nonneg (Real.sin t * v 0 + Real.cos t * v 1)]
      · intro h
        have := hww t
        rw [h] at this
        simp at this
      · rw [hMv, hww, Real.sqrt_one, mul_one]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
        have : Real.cos t * Real.cos t - Real.sin t * -Real.sin t = 1 := by
          linear_combination Real.cos_sq_add_sin_sq t
        rw [this, abs_one, mul_one]

/-! ### 11.5 Converse Lyapunov theorem -/

/-- `l11:thm:converse` Suppose `A(t)` is continuous with `‖A(t)‖₂ ≤ α` for `t ≥ 0`, and the origin
is uniformly exponentially stable, `‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}` for `t ≥ t₀ ≥ 0`. Let `Q(t)` be
continuous and symmetric with `q₁I ≤ Q(t) ≤ q₂I`, `q₁, q₂ > 0`. Then
`P(t) = ∫_t^∞ Φ(τ, t)ᵀQ(τ)Φ(τ, t) dτ` converges for every `t ≥ 0`, is continuously
differentiable, and satisfies `(q₁/(2α))I ≤ P(t) ≤ (q₂M²/(2μ))I` and
`A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) = -Q(t)` for all `t ≥ 0`; in particular `P` satisfies the hypotheses
of l11:thm:lyapunov (ii) with `ν = q₁`.
DECISION: continuity on `[0, ∞)`; uniform exponential stability enters through its `Φ`-bound with
`M ≥ 1`, `μ > 0` (equivalent, l11:thm:ues); `P(t)` is the entrywise integral over `(t, ∞)` with
convergence (integrability) stated; "continuously differentiable" is a derivative `P'` within
`[0, ∞)`, continuous on `[0, ∞)`; "in particular" is: `P` is symmetric and some `η, ρ > 0` bound it
(the stated constants need `α > 0`, forced by uniform exponential stability when `n ≥ 1`). -/
theorem converse_lyapunov (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (α : ℝ) (hα : ∀ t, 0 ≤ t → matNorm2 (A t) ≤ α) (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ M * Real.exp (-μ * (t - t₀)))
    (Q : ℝ → Matrix (Fin n) (Fin n) ℝ) (hQ : ContinuousOn Q (Set.Ici 0))
    (hQs : ∀ t, 0 ≤ t → (Q t)ᵀ = Q t) (q₁ q₂ : ℝ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hQb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      q₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q t *ᵥ x) ∧ x ⬝ᵥ (Q t *ᵥ x) ≤ q₂ * (x ⬝ᵥ x)) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t, ((stm A τ t)ᵀ * Q τ * stm A τ t) i j
    (∀ t, 0 ≤ t → ∀ i j,
      IntegrableOn (fun τ => ((stm A τ t)ᵀ * Q τ * stm A τ t) i j) (Set.Ioi t)) ∧
    (∃ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, ContinuousOn P' (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧
        (A t)ᵀ * P t + P t * A t + P' t = -Q t ∧
        ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -q₁ * (x ⬝ᵥ x)) ∧
    (∀ t, 0 ≤ t → (P t)ᵀ = P t ∧ ∀ x : Fin n → ℝ,
      q₁ / (2 * α) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧
        x ⬝ᵥ (P t *ᵥ x) ≤ q₂ * M ^ 2 / (2 * μ) * (x ⬝ᵥ x)) ∧
    ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) :=
  LinearSystems.lyapunovLTV_converse A hA α hα M μ hM hμ hΦ Q hQ hQs q₁ q₂ hq₁ hq₂ hQb

/-- `l11:thm:iff` Let `A(t)` be continuous and bounded. The origin is uniformly exponentially
stable iff there are a differentiable symmetric `P(t)` and `η, ρ, ν > 0` with `ηI ≤ P(t) ≤ ρI` and
`A(t)ᵀP(t) + P(t)A(t) + Ṗ(t) ≤ -νI` for all `t ≥ 0`.
DECISION: continuity on `[0, ∞)`, "bounded" is `‖A(t)‖₂ ≤ α` for some `α` and all `t ≥ 0`;
`P` differentiable within `[0, ∞)` with derivative `P'`; inequalities as quadratic forms. -/
theorem lyapunov_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : ContinuousOn A (Set.Ici 0))
    (hAb : ∃ α : ℝ, ∀ t, 0 ≤ t → matNorm2 (A t) ≤ α) :
    IsUniformlyExponentiallyStableLTV A ↔
      ∃ (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (η ρ ν : ℝ), 0 < η ∧ 0 < ρ ∧ 0 < ν ∧
        ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧ (P t)ᵀ = P t ∧
          ∀ x : Fin n → ℝ, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) ∧
            x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * (x ⬝ᵥ x) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_iff_lyapunov A hA hAb

section CostSec

local notation "Acm" => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "M1" => (!![8, 4; 4, 2] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "M2" => (!![-12, -9; -9, -6] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "M3" => (!![5, 5; 5, 5] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "P1" => (!![11 / 3, 7 / 6; 7 / 6, 2 / 3] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "Aslow" => (fun t : ℝ => (1 / (1 + t)) • Acm)

namespace CostEx


/-- Helper (l11:ex:cost):
`e^{A_cᵀσ}e^{A_cσ} = e^{-2σ}N₁ᵀN₁ + e^{-3σ}(N₁ᵀN₂ + N₂ᵀN₁) + e^{-4σ}N₂ᵀN₂`,
entrywise. -/
lemma expm_gram_entry (σ : ℝ) (i j : Fin 2) :
    (expm Acmᵀ σ * expm Acm σ) i j =
      M1 i j * Real.exp (-σ) ^ 2 + M2 i j * Real.exp (-σ) ^ 3 + M3 i j * Real.exp (-σ) ^ 4 := by
  have h2 : Real.exp (-2 * σ) = Real.exp (-σ) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [← expm_transpose, companion_expm, h2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Helper (l11:ex:cost): an improper integral over `(t, ∞)` from a vanishing antiderivative. -/
lemma lint {f F : ℝ → ℝ} {t : ℝ} (hF : ∀ x ∈ Set.Ici t, HasDerivAt F (f x) x)
    (hf : ∀ x ∈ Set.Ioi t, 0 ≤ f x) (hlim : Tendsto F atTop (𝓝 0)) :
    IntegrableOn f (Set.Ioi t) ∧ ∫ x in Set.Ioi t, f x = -F t :=
  ⟨integrableOn_Ioi_deriv_of_nonneg' hF hf hlim, by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hF hf hlim, zero_sub]⟩

/-- Helper (l11:ex:cost): `∫_t^∞ (e^{-v(τ - t)})^k dτ = 1/(kv)`. -/
lemma lint_exp (v t : ℝ) (hv : 0 < v) (k : ℕ) (hk : 0 < k) :
    IntegrableOn (fun x => Real.exp (-(v * (x - t))) ^ k) (Set.Ioi t) ∧
      ∫ x in Set.Ioi t, Real.exp (-(v * (x - t))) ^ k = 1 / (k * v) := by
  have hc : 0 < (k : ℝ) * v := mul_pos (by exact_mod_cast hk) hv
  have e : (fun x => Real.exp (-(v * (x - t))) ^ k) =
      fun x => Real.exp (-((k * v) * (x - t))) := funext fun x => by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e]
  have hlim : Tendsto (fun x : ℝ => Real.exp (-((k * v) * (x - t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x - t) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-t) tendsto_id).congr fun x => by
        simp [sub_eq_add_neg]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hc))
  have h := lint (f := fun x => Real.exp (-((k * v) * (x - t)))) (t := t)
    (F := fun x => -(Real.exp (-((k * v) * (x - t))) / (k * v)))
    (fun x _ => ((((hasDerivAt_id x).sub_const t).const_mul ((k : ℝ) * v)).neg.exp.div_const
      ((k : ℝ) * v)).neg.congr_deriv (by simp only [id, Pi.neg_apply]; field_simp))
    (fun x _ => (Real.exp_pos _).le) (by simpa using (hlim.div_const ((k : ℝ) * v)).neg)
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp

/-- Helper (l11:ex:cost): `∫_t^∞ ((1 + t)/(1 + τ))^k dτ = (1 + t)/(k - 1)` for `k ≥ 2`. -/
lemma lint_pow (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun x => ((1 + t) / (1 + x)) ^ k) (Set.Ioi t) ∧
      ∫ x in Set.Ioi t, ((1 + t) / (1 + x)) ^ k = (1 + t) / ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hD : Tendsto (fun x : ℝ => ((m : ℝ) + 1) * (1 + x) ^ (m + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      ((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id))
  have h := lint (f := fun x => ((1 + t) / (1 + x)) ^ (m + 2)) (t := t)
    (F := fun x => -((1 + t) ^ (m + 2) / (((m : ℝ) + 1) * (1 + x) ^ (m + 1))))
    (fun x hx => by
      have hx' : 0 < 1 + x := by have := Set.mem_Ici.1 hx; linarith
      have h1 := (((hasDerivAt_id x).const_add 1).pow (m + 1)).const_mul ((m : ℝ) + 1)
      refine ((hasDerivAt_const x ((1 + t) ^ (m + 2))).div h1
        (mul_pos (by positivity) (pow_pos hx' _)).ne').neg.congr_deriv ?_
      simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
      rw [div_pow]
      push_cast
      field_simp
      ring)
    (fun x hx => by
      have hx' : 0 < 1 + x := by have := Set.mem_Ioi.1 hx; linarith
      positivity)
    (by simpa using (tendsto_const_nhds.div_atTop hD).neg)
  refine ⟨h.1, ?_⟩
  rw [h.2, neg_neg, show m + 2 = (m + 1) + 1 from rfl, pow_succ (1 + t) (m + 1)]
  push_cast
  have : (0 : ℝ) < 1 + t := by linarith
  field_simp
  ring

/-- Helper (l11:ex:cost): integrals of `a g² + b g³ + c g⁴`-type entries. -/
lemma comb {S : Set ℝ} (hS : MeasurableSet S) (g : ℝ → ℝ) (w : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (p q r : ℕ) {I2 I3 I4 : ℝ}
    (h2 : IntegrableOn (fun x => g x ^ p) S ∧ ∫ x in S, g x ^ p = I2)
    (h3 : IntegrableOn (fun x => g x ^ q) S ∧ ∫ x in S, g x ^ q = I3)
    (h4 : IntegrableOn (fun x => g x ^ r) S ∧ ∫ x in S, g x ^ r = I4)
    (hh : ∀ x ∈ S, ∀ i j, w x i j = M1 i j * g x ^ p + M2 i j * g x ^ q + M3 i j * g x ^ r)
    (i j : Fin 2) :
    IntegrableOn (fun x => w x i j) S ∧
      ∫ x in S, w x i j = M1 i j * I2 + M2 i j * I3 + M3 i j * I4 := by
  have hi2 := h2.1.const_mul (M1 i j)
  have hi3 := h3.1.const_mul (M2 i j)
  have hi4 := h4.1.const_mul (M3 i j)
  have hE : Set.EqOn (fun x => M1 i j * g x ^ p + M2 i j * g x ^ q + M3 i j * g x ^ r)
      (fun x => w x i j) S := fun x hx => (hh x hx i j).symm
  have hi23 : IntegrableOn (fun x => M1 i j * g x ^ p + M2 i j * g x ^ q) S := hi2.add hi3
  have hi : IntegrableOn (fun x => M1 i j * g x ^ p + M2 i j * g x ^ q + M3 i j * g x ^ r) S :=
    hi23.add hi4
  refine ⟨IntegrableOn.congr_fun hi hE hS, ?_⟩
  have e1 : ∫ x in S, (M1 i j * g x ^ p + M2 i j * g x ^ q + M3 i j * g x ^ r) =
      (∫ x in S, (M1 i j * g x ^ p + M2 i j * g x ^ q)) + ∫ x in S, M3 i j * g x ^ r :=
    integral_add hi23 hi4
  have e2 : ∫ x in S, (M1 i j * g x ^ p + M2 i j * g x ^ q) =
      (∫ x in S, M1 i j * g x ^ p) + ∫ x in S, M2 i j * g x ^ q :=
    integral_add hi2 hi3
  rw [← MeasureTheory.setIntegral_congr_fun hS hE, e1, e2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h2.2, h3.2, h4.2]

/-- Helper (l11:ex:cost): the entries of `∫_0^∞ e^{A_cᵀσ}e^{A_cσ} dσ`. -/
lemma gram_Ioi0 (i j : Fin 2) :
    IntegrableOn (fun σ => (expm Acmᵀ σ * expm Acm σ) i j) (Set.Ioi 0) ∧
      ∫ σ in Set.Ioi 0, (expm Acmᵀ σ * expm Acm σ) i j =
        M1 i j * (1 / ((2 : ℕ) * 1)) + M2 i j * (1 / ((3 : ℕ) * 1)) +
          M3 i j * (1 / ((4 : ℕ) * 1)) :=
  comb measurableSet_Ioi (fun x => Real.exp (-(1 * (x - 0))))
    (fun σ => expm Acmᵀ σ * expm Acm σ) 2 3 4 (lint_exp 1 0 one_pos 2 (by norm_num))
    (lint_exp 1 0 one_pos 3 (by norm_num)) (lint_exp 1 0 one_pos 4 (by norm_num))
    (fun x _ i j => by simpa using expm_gram_entry x i j) i j

/-- Helper (l11:ex:cost): the entries of `∫_0^∞ e^σe^{A_cᵀσ}e^{A_cσ} dσ`. -/
lemma gram_exp_Ioi0 (i j : Fin 2) :
    IntegrableOn (fun σ => (Real.exp σ • (expm Acmᵀ σ * expm Acm σ)) i j) (Set.Ioi 0) ∧
      ∫ σ in Set.Ioi 0, (Real.exp σ • (expm Acmᵀ σ * expm Acm σ)) i j =
        M1 i j * (1 / ((1 : ℕ) * 1)) + M2 i j * (1 / ((2 : ℕ) * 1)) +
          M3 i j * (1 / ((3 : ℕ) * 1)) :=
  comb measurableSet_Ioi (fun x => Real.exp (-(1 * (x - 0))))
    (fun σ => Real.exp σ • (expm Acmᵀ σ * expm Acm σ)) 1 2 3 (lint_exp 1 0 one_pos 1 one_pos)
    (lint_exp 1 0 one_pos 2 (by norm_num)) (lint_exp 1 0 one_pos 3 (by norm_num))
    (fun x _ i j => by
      have hu : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      simp only [one_mul, sub_zero, Matrix.smul_apply, smul_eq_mul, expm_gram_entry]
      linear_combination (M1 i j * Real.exp (-x) + M2 i j * Real.exp (-x) ^ 2 +
        M3 i j * Real.exp (-x) ^ 3) * hu) i j

/-- Helper (l11:ex:cost): `1/(1 + t)` is piecewise continuous on `[0, ∞)`. -/
lemma pwc_inv_one_add : IsPiecewiseContinuousOn (Set.Ici 0) (fun s : ℝ => 1 / (1 + s)) :=
  isPiecewiseContinuousOn_of_continuousOn (continuousOn_const.div
    (continuousOn_const.add continuousOn_id) fun x hx => by
      have := Set.mem_Ici.1 hx; exact (show (0 : ℝ) < 1 + x by linarith).ne')

/-- Helper (l11:ex:cost): `Φ(τ, t) = e^{A_c σ}` with `e^{-σ} = (1 + t)/(1 + τ)` for the slowing
robot. -/
lemma stm_slow (t x : ℝ) (ht : 0 ≤ t) (hx : t ≤ x) :
    stm Aslow x t = expm Acm (∫ s in t..x, 1 / (1 + s)) ∧
      Real.exp (-(∫ s in t..x, 1 / (1 + s))) = (1 + t) / (1 + x) :=
  ⟨(stm_eq_exp_of_smul (Set.Ici 0) Set.ordConnected_Ici t ht).1 (fun s => 1 / (1 + s)) Acm
    pwc_inv_one_add x (ht.trans hx), exp_neg_integral_one_div_one_add ht (ht.trans hx)⟩

/-- Helper (l11:ex:cost): `P(t) = (1 + t)P₁` for the slowing robot. -/
lemma pint_slow (t : ℝ) (ht : 0 ≤ t) :
    (Matrix.of fun i j => ∫ τ in Set.Ioi t, ((stm Aslow τ t)ᵀ * stm Aslow τ t) i j) =
      (1 + t) • P1 := by
  have h := comb measurableSet_Ioi (fun x => (1 + t) / (1 + x))
    (fun τ => (stm Aslow τ t)ᵀ * stm Aslow τ t) 2 3 4 (lint_pow t ht 2 le_rfl)
    (lint_pow t ht 3 (by norm_num)) (lint_pow t ht 4 (by norm_num))
    (fun x hx i j => by
      obtain ⟨h1, h2⟩ := stm_slow t x ht (Set.mem_Ioi.1 hx).le
      rw [h1, expm_transpose, expm_gram_entry, h2])
  ext i j
  rw [Matrix.of_apply, (h i j).2]
  fin_cases i <;> fin_cases j <;> norm_num <;> ring

end CostEx

open CostEx in
/-- `l11:ex:cost` For `ẋ = v̄(t)A_cx` and `Q = I`, l11:ex:robot gives
`P(t) = ∫_t^∞ e^{A_cᵀ(s(τ) - s(t))}e^{A_c(s(τ) - s(t))} dτ`. Constant speed `v₀`: `P(t) = P_c/v₀`,
`P_c = ∫_0^∞ e^{A_cᵀσ}e^{A_cσ} dσ` the matrix of l11:ex:robotlyap. Slowing robot
`v̄(t) = 1/(1 + t)`: `P(t) = (1 + t)P₁`, `P₁ = ∫_0^∞ e^σe^{A_cᵀσ}e^{A_cσ} dσ
= N₁ᵀN₁ + ½(N₁ᵀN₂ + N₂ᵀN₁) + ⅓N₂ᵀN₂ = [11/3 7/6; 7/6 2/3]`, `P₁ > 0` (`det P₁ = 13/12`), and
`P(t) = (1 + t)P₁` satisfies `AᵀP + PA + Ṗ = -I` with `A = A_c/(1 + t)`, which reduces to
`A_cᵀP₁ + P₁A_c + P₁ = -I`. The lower bound is uniform, `P(t) ≥ P₁ ≥ λ_min(P₁)I`, but there is no
upper bound. Since `‖A(t)‖₂ ≤ ‖A_c‖₂` and the origin is not uniformly exponentially stable, no
`P(t)` satisfying the hypotheses of l11:thm:iff exists.
DECISION: `P(t)` is the converse-theorem integral (entrywise over `(t, ∞)`, `Q = I`), for `t ≥ 0`;
the integrals over `(0, ∞)` with integrability stated; constant speed `v₀ > 0`; `λ_min(P₁)` through
an eigenvalue list; "no upper bound" is: no `ρ` bounds `xᵀP(t)x ≤ ρ‖x‖₂²` for all `t ≥ 0`. -/
theorem cost_example :
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let Pc : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    let N₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; -2, -1]
    let N₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 2, 2]
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 3, 7 / 6; 7 / 6, 2 / 3]
    let Pint : (ℝ → Matrix (Fin 2) (Fin 2) ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun A t =>
      Matrix.of fun i j => ∫ τ in Set.Ioi t, ((stm A τ t)ᵀ * stm A τ t) i j
    (∀ v : ℝ → ℝ, IsPiecewiseContinuousOn (Set.Ici 0) v → (∀ t, 0 ≤ t → 0 < v t) →
      let s : ℝ → ℝ := fun t => ∫ τ in (0)..t, v τ
      ∀ t, 0 ≤ t → Pint (fun τ => v τ • Ac) t = Matrix.of fun i j =>
        ∫ τ in Set.Ioi t, (expm Acᵀ (s τ - s t) * expm Ac (s τ - s t)) i j) ∧
    (∀ i j, IntegrableOn (fun σ => (expm Acᵀ σ * expm Ac σ) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ σ in Set.Ioi 0, (expm Acᵀ σ * expm Ac σ) i j) = Pc ∧
    (∀ v₀ : ℝ, 0 < v₀ → ∀ t, 0 ≤ t → Pint (fun _ => v₀ • Ac) t = v₀⁻¹ • Pc) ∧
    (∀ i j, IntegrableOn (fun σ => (Real.exp σ • (expm Acᵀ σ * expm Ac σ)) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ σ in Set.Ioi 0, (Real.exp σ • (expm Acᵀ σ * expm Ac σ)) i j) = P₁ ∧
    P₁ = N₁ᵀ * N₁ + (1 / 2 : ℝ) • (N₁ᵀ * N₂ + N₂ᵀ * N₁) + (1 / 3 : ℝ) • (N₂ᵀ * N₂) ∧
    P₁.PosDef ∧ P₁.det = 13 / 12 ∧ Acᵀ * P₁ + P₁ * Ac + P₁ = -1 ∧
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 / (1 + t)) • Ac
    (∀ t, 0 ≤ t → Pint A t = (1 + t) • P₁) ∧
    (∀ t, 0 ≤ t → HasDerivAt (fun τ => (1 + τ) • P₁) P₁ t ∧
      (A t)ᵀ * ((1 + t) • P₁) + ((1 + t) • P₁) * A t + P₁ = -1) ∧
    (∀ t, 0 ≤ t → ∀ x : Fin 2 → ℝ, x ⬝ᵥ (P₁ *ᵥ x) ≤ x ⬝ᵥ (Pint A t *ᵥ x)) ∧
    (∀ lam : Fin 2 → ℝ, P₁.charpoly = ∏ i, (X - C (lam i)) →
      ∀ x : Fin 2 → ℝ, (⨅ i, lam i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P₁ *ᵥ x)) ∧
    (¬ ∃ ρ : ℝ, ∀ t, 0 ≤ t → ∀ x : Fin 2 → ℝ, x ⬝ᵥ (Pint A t *ᵥ x) ≤ ρ * (x ⬝ᵥ x)) ∧
    (∀ t, 0 ≤ t → matNorm2 (A t) ≤ matNorm2 Ac) ∧ ¬ IsUniformlyExponentiallyStableLTV A ∧
    ¬ ∃ (P P' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (η ρ ν : ℝ), 0 < η ∧ 0 < ρ ∧ 0 < ν ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt P (P' t) (Set.Ici 0) t ∧ (P t)ᵀ = P t ∧
        ∀ x : Fin 2 → ℝ, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x) ∧
          x ⬝ᵥ (((A t)ᵀ * P t + P t * A t + P' t) *ᵥ x) ≤ -ν * (x ⬝ᵥ x) := by
  intro Ac Pc N₁ N₂ P₁ Pint
  -- general speed: `Φ(τ, t) = e^{A_c(s(τ) - s(t))}`
  have c1 : ∀ v : ℝ → ℝ, IsPiecewiseContinuousOn (Set.Ici 0) v → (∀ t, 0 ≤ t → 0 < v t) →
      ∀ t, 0 ≤ t → (Matrix.of fun i j => ∫ τ in Set.Ioi t,
        ((stm (fun τ => v τ • Acm) τ t)ᵀ * stm (fun τ => v τ • Acm) τ t) i j) =
        Matrix.of fun i j => ∫ τ in Set.Ioi t,
          (expm Acmᵀ ((∫ x in (0)..τ, v x) - ∫ x in (0)..t, v x) *
            expm Acm ((∫ x in (0)..τ, v x) - ∫ x in (0)..t, v x)) i j := by
    intro v hv _ t ht
    refine congrArg Matrix.of (funext fun i => funext fun j =>
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_)
    have hτ' : t ≤ τ := (Set.mem_Ioi.1 hτ).le
    have hint : ∀ b, 0 ≤ b → IntervalIntegrable v volume 0 b := fun b hb =>
      hv.intervalIntegrable fun y hy => by
        rw [Set.uIcc_of_le hb] at hy; exact hy.1
    have hst : stm (fun τ => v τ • Acm) τ t =
        expm Acm ((∫ x in (0)..τ, v x) - ∫ x in (0)..t, v x) := by
      rw [(stm_eq_exp_of_smul (Set.Ici 0) Set.ordConnected_Ici t ht).1 v Acm hv τ
        (ht.trans hτ'), intervalIntegral.integral_interval_sub_left (hint τ (ht.trans hτ'))
        (hint t ht)]
      rfl
    rw [hst, expm_transpose]
  -- constant speed
  have c4 : ∀ v₀ : ℝ, 0 < v₀ → ∀ t, 0 ≤ t → (Matrix.of fun i j => ∫ τ in Set.Ioi t,
      ((stm (fun _ => v₀ • Acm) τ t)ᵀ * stm (fun _ => v₀ • Acm) τ t) i j) =
        v₀⁻¹ • (!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro v₀ hv₀ t _
    have h := comb measurableSet_Ioi (fun x => Real.exp (-(v₀ * (x - t))))
      (fun τ => (stm (fun _ => v₀ • Acm) τ t)ᵀ * stm (fun _ => v₀ • Acm) τ t) 2 3 4
      (lint_exp v₀ t hv₀ 2 (by norm_num)) (lint_exp v₀ t hv₀ 3 (by norm_num))
      (lint_exp v₀ t hv₀ 4 (by norm_num))
      (fun x _ i j => by
        have e : stm (fun _ => v₀ • Acm) x t = expm Acm (v₀ * (x - t)) := by
          rw [stm_const_eq_expm, expm, expm, smul_smul, mul_comm]
        rw [e, expm_transpose, expm_gram_entry])
    ext i j
    rw [Matrix.of_apply, (h i j).2]
    fin_cases i <;> fin_cases j <;> norm_num <;> field_simp <;> ring
  refine ⟨c1, fun i j => (gram_Ioi0 i j).1, ?_, c4, fun i j => (gram_exp_Ioi0 i j).1, ?_, ?_,
    posDef_fin_two_of _ _ _ (by norm_num) (by norm_num), by rw [det_fin_two_of]; norm_num, ?_, ?_⟩
  · ext i j
    rw [Matrix.of_apply, (gram_Ioi0 i j).2]
    fin_cases i <;> fin_cases j <;> norm_num [Pc]
  · ext i j
    rw [Matrix.of_apply, (gram_exp_Ioi0 i j).2]
    fin_cases i <;> fin_cases j <;> norm_num [P₁]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, P₁, N₁, N₂] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, P₁, Ac] <;>
      norm_num
  intro A
  have hP1 : ∀ x : Fin 2 → ℝ, 0 ≤ x ⬝ᵥ (P1 *ᵥ x) := fun x => by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (2 * x 0 + x 1)]
  have hAc : ContinuousOn Aslow (Set.Ici 0) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx => by
      have := Set.mem_Ici.1 hx
      exact (show (0 : ℝ) < 1 + x by linarith).ne').smul continuousOn_const
  have hnorm : ∀ t, 0 ≤ t → matNorm2 (Aslow t) ≤ matNorm2 Acm := by
    intro t ht
    refine matNorm2_le_of_bound _ _ (matNorm2_nonneg _) fun v => ?_
    have hc : |1 / (1 + t)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by linarith)).2 (by linarith)
    simp only
    rw [Matrix.smul_mulVec, sqrt_dotProduct_smul]
    calc |1 / (1 + t)| * Real.sqrt ((Acm *ᵥ v) ⬝ᵥ (Acm *ᵥ v))
        ≤ 1 * Real.sqrt ((Acm *ᵥ v) ⬝ᵥ (Acm *ᵥ v)) :=
          mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
      _ ≤ matNorm2 Acm * Real.sqrt (v ⬝ᵥ v) := by
          rw [one_mul]; exact sqrt_mulVec_le_matNorm2 _ _
  -- not uniformly exponentially stable
  have hnues : ¬ IsUniformlyExponentiallyStableLTV Aslow := by
    rintro ⟨M, μ, _, hμ, hb⟩
    have hpc : IsPiecewiseContinuousOn (Set.Ici 0) Aslow :=
      isPiecewiseContinuousOn_of_continuousOn hAc
    have hlow : ∀ τ, 0 ≤ τ → 1 / (1 + τ) ≤ M * Real.exp (-μ * (τ - 0)) := by
      intro τ hτ
      have h := hb 0 le_rfl _ (isLTVSolutionOn_stm_mulVec hpc le_rfl ![1, 0]) τ hτ
      obtain ⟨h1, h2⟩ := stm_slow 0 τ le_rfl hτ
      have h2' : Real.exp (-2 * ∫ s in (0)..τ, 1 / (1 + s)) =
          Real.exp (-(∫ s in (0)..τ, 1 / (1 + s))) ^ 2 := by
        rw [← Real.exp_nat_mul]; ring_nf
      set g := 1 / (1 + τ) with hg
      have hg' : (1 + 0) / (1 + τ) = g := by rw [hg]; ring
      have hg0 : 0 < g := by positivity
      have hg1 : g ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      rw [stm_self, Matrix.one_mulVec, h1, companion_expm, h2', h2, hg'] at h
      have hdot : g ^ 2 ≤ (!![2 * g - g ^ 2, g - g ^ 2; -2 * g + 2 * g ^ 2, -g + 2 * g ^ 2] *ᵥ
          ![1, 0]) ⬝ᵥ (!![2 * g - g ^ 2, g - g ^ 2; -2 * g + 2 * g ^ 2, -g + 2 * g ^ 2] *ᵥ
          ![1, 0]) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        nlinarith [sq_nonneg (-(2 * g) + 2 * g ^ 2), mul_nonneg hg0.le (sub_nonneg.2 hg1)]
      have h1' : Real.sqrt (![(1 : ℝ), 0] ⬝ᵥ ![1, 0]) = 1 := by simp [dotProduct]
      rw [h1', mul_one] at h
      calc g = Real.sqrt (g ^ 2) := (Real.sqrt_sq hg0.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt hdot
        _ ≤ _ := h
    have hlim : Tendsto (fun τ => (τ + 1) * M * Real.exp (-μ * τ)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 μ hμ
      have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 μ hμ
      have := (h1.add h0).const_mul M
      simp only [add_zero, mul_zero] at this
      refine this.congr' (eventually_ge_atTop 0 |>.mono fun τ hτ => ?_)
      simp only [Real.rpow_zero, Real.rpow_one]
      ring
    obtain ⟨τ, hτ1, hτ0⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
      (eventually_ge_atTop 0)).exists
    have h := hlow τ hτ0
    rw [sub_zero, div_le_iff₀ (by linarith)] at h
    linarith
  refine ⟨pint_slow, fun t _ => ⟨?_, ?_⟩, fun t ht x => ?_, fun lam hlam x =>
    (quadForm_bounds_of_charpoly_eq_prod P1 (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      lam hlam x).1, ?_, hnorm, hnues,
    fun ⟨P, P', η, ρ, ν, hη, hρ, hν, h⟩ => hnues
      (isUniformlyExponentiallyStableLTV_of_lyapunov Aslow
        (isPiecewiseContinuousOn_of_continuousOn hAc) P P' (fun t ht => (h t ht).1)
        (fun t ht => (h t ht).2.1) η ρ hη hρ
        (fun t ht x => ⟨((h t ht).2.2 x).1, ((h t ht).2.2 x).2.1⟩)
        ν hν (fun t ht x => ((h t ht).2.2 x).2.2)).1⟩
  · exact (((hasDerivAt_id t).const_add 1).smul_const P1).congr_deriv (one_smul ℝ P1)
  · have hc : (1 / (1 + t)) * (1 + t) = 1 := by field_simp
    have hc' : (1 + t) * (1 / (1 + t)) = 1 := by field_simp
    change ((1 / (1 + t)) • Acm)ᵀ * ((1 + t) • P1) + ((1 + t) • P1) * ((1 / (1 + t)) • Acm) +
      P1 = -1
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, one_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · change x ⬝ᵥ (P1 *ᵥ x) ≤ x ⬝ᵥ ((Matrix.of fun i j => ∫ τ in Set.Ioi t,
      ((stm Aslow τ t)ᵀ * stm Aslow τ t) i j) *ᵥ x)
    rw [pint_slow t ht, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [hP1 x]
  · rintro ⟨ρ, hρ⟩
    have h := hρ (max 0 ρ) (le_max_left _ _) ![1, 0]
    change ![1, 0] ⬝ᵥ ((Matrix.of fun i j => ∫ τ in Set.Ioi (max 0 ρ),
      ((stm Aslow τ (max 0 ρ))ᵀ * stm Aslow τ (max 0 ρ)) i j) *ᵥ ![1, 0]) ≤ _ at h
    rw [pint_slow _ (le_max_left _ _)] at h
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h
    nlinarith [le_max_left 0 ρ, le_max_right 0 ρ]

end CostSec

/-! ### 11.6 Robustness -/

/-- `l11:thm:robust` Let `A` be Hurwitz, `Q = Qᵀ > 0`, and `P > 0` solve `AᵀP + PA = -Q`. If
`β < β* = λ_min(Q)/(2λ_max(P))`, then for every piecewise continuous `F` with `‖F(t)‖₂ ≤ β` the
origin of `ẋ = (A + F(t))x` is uniformly exponentially stable, with
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-(ν/(2λ_max(P)))(t - t₀)}‖x(t₀)‖₂`,
`ν = λ_min(Q) - 2βλ_max(P) > 0`.
DECISION: `F` piecewise continuous on `[0, ∞)`, `‖F(t)‖₂ ≤ β` for `t ≥ 0`; `λ_min`, `λ_max` through
eigenvalue lists; `n ≥ 1` (for `n = 0` there are no eigenvalues and `ν > 0` fails); the bound for
every solution and all `t ≥ t₀ ≥ 0`. -/
theorem robust_lti (hn : 0 < n) (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Q.PosDef) (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i)))
    (β : ℝ) (hβ : β < (⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) :
    0 < (⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i) ∧
    ∀ F : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn (Set.Ici 0) F →
      (∀ t, 0 ≤ t → matNorm2 (F t) ≤ β) →
      IsUniformlyExponentiallyStableLTV (fun t => A + F t) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin n → ℝ,
        IsLTVSolutionOn (Set.Ici t₀) (fun t => A + F t) x → ∀ t, t₀ ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(((⨅ i, lamQ i) - 2 * β * (⨆ i, lamP i)) / (2 * ⨆ i, lamP i)) * (t - t₀)) *
              Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_const_add_of_lyapunov hn A P Q hA hQ hP hPQ lamP
    lamQ hlamP hlamQ β hβ

namespace RobustEx

/-- Helper (l11:ex:family): the family `A_a(t)`. -/
noncomputable def famA (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
    -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]

/-- Helper (l11:ex:family): the rotation `e^{-tS}`. -/
noncomputable def famR (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]

/-- Helper (l11:ex:family): the fundamental matrix `Φ(t, 0)`. -/
noncomputable def famPhi (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp ((a - 1) * t) * Real.cos t, Real.exp (-t) * Real.sin t;
    -(Real.exp ((a - 1) * t) * Real.sin t), Real.exp (-t) * Real.cos t]

set_option linter.flexible false in
/-- Helper (l11:ex:family): `A_a` is continuous. -/
theorem famA_continuous (a : ℝ) : Continuous (famA a) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [famA] <;> fun_prop

/-- Helper (l11:ex:family): `A_a` is piecewise continuous. -/
theorem famA_pwc (a : ℝ) (I : Set ℝ) : IsPiecewiseContinuousOn I (famA a) :=
  isPiecewiseContinuousOn_of_continuousOn (famA_continuous a).continuousOn

/-- Helper (l11:ex:family): a function with a derivative everywhere solves on any `I`. -/
theorem fam_isLTVSolutionOn_of_hasDerivAt {n : ℕ} {I : Set ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} (h : ∀ t, HasDerivAt x (A t *ᵥ x t) t) :
    IsLTVSolutionOn I A x :=
  ⟨(continuous_iff_continuousAt.2 fun t => (h t).continuousAt).continuousOn, ∅,
    fun _ _ => by simp, fun t _ _ => (h t).hasDerivWithinAt⟩

/-- Helper (l11:ex:family): the growing solution `e^{(a-1)t}(cos t, -sin t)`. -/
theorem fam_hasDerivAt_xg (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t])
      (famA a t *ᵥ (Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t])) t := by
  have hE : HasDerivAt (fun t => Real.exp ((a - 1) * t)) (Real.exp ((a - 1) * t) * (a - 1)) t := by
    simpa using ((hasDerivAt_id t).const_mul (a - 1)).exp
  have h := hE.smul (hasDerivAt_vecCons_fin_two (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg)
  refine h.congr_deriv ?_
  ext i
  fin_cases i
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-a) * Real.exp ((a - 1) * t) * Real.cos t * Real.sin_sq_add_cos_sq t
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination a * Real.exp ((a - 1) * t) * Real.sin t * Real.sin_sq_add_cos_sq t

/-- Helper (l11:ex:family): the decaying solution `e^{-t}(sin t, cos t)`. -/
theorem fam_hasDerivAt_xd (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t) • ![Real.sin t, Real.cos t])
      (famA a t *ᵥ (Real.exp (-t) • ![Real.sin t, Real.cos t])) t := by
  have hE : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * (-1)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h := hE.smul (hasDerivAt_vecCons_fin_two (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t))
  refine h.congr_deriv ?_
  ext i
  fin_cases i
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Helper (l11:ex:family): `Φ(·, 0)` solves `Ẋ = A_a(t)X`. -/
theorem famPhi_matSol (a : ℝ) (I : Set ℝ) : IsLTVMatSolutionOn I (famA a) (famPhi a) := by
  intro j
  fin_cases j
  · have e : (fun t i => famPhi a t i 0) =
        fun t : ℝ => Real.exp ((a - 1) * t) • ![Real.cos t, -Real.sin t] := by
      funext t i; fin_cases i <;> simp [famPhi]
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact fam_isLTVSolutionOn_of_hasDerivAt (fam_hasDerivAt_xg a)
  · have e : (fun t i => famPhi a t i 1) =
        fun t : ℝ => Real.exp (-t) • ![Real.sin t, Real.cos t] := by
      funext t i; fin_cases i <;> simp [famPhi]
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact fam_isLTVSolutionOn_of_hasDerivAt (fam_hasDerivAt_xd a)

set_option linter.flexible false in
/-- Helper (l11:ex:family): `Φ(t, t₀) = e^{-tS} diag(e^{(a-1)(t-t₀)}, e^{-(t-t₀)}) e^{t₀S}`. -/
theorem stm_famA (a t t₀ : ℝ) :
    stm (famA a) t t₀ = famR t *
      !![Real.exp ((a - 1) * (t - t₀)), 0; 0, Real.exp (-(t - t₀))] * (famR t₀)ᵀ := by
  set K : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.exp (-((a - 1) * t₀)) * Real.cos t₀, -(Real.exp (-((a - 1) * t₀)) * Real.sin t₀);
      Real.exp t₀ * Real.sin t₀, Real.exp t₀ * Real.cos t₀] with hK
  have hZ : ∀ s, famPhi a s * K = famR s *
      !![Real.exp ((a - 1) * (s - t₀)), 0; 0, Real.exp (-(s - t₀))] * (famR t₀)ᵀ := by
    intro s
    have e1 : Real.exp ((a - 1) * (s - t₀)) =
        Real.exp ((a - 1) * s) * Real.exp (-((a - 1) * t₀)) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(s - t₀)) = Real.exp (-s) * Real.exp t₀ := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [famPhi, famR, hK, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hY : IsLTVMatSolutionOn Set.univ (famA a) (fun s => famPhi a s * K) :=
    (famPhi_matSol a Set.univ).mul K
  have h := ltvMatSolution_eq_stm_mul Set.ordConnected_univ (famA_pwc a Set.univ)
    (Set.mem_univ t₀) hY (Set.mem_univ t)
  have h1 : famPhi a t₀ * K = 1 := by
    rw [hZ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [famR, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination Real.sin_sq_add_cos_sq t₀
  rw [h1, Matrix.mul_one, hZ] at h
  exact h.symm

/-- Helper (l11:ex:family): `‖e^{-tS}De^{t₀S}v‖₂² = p²u₀² + q²u₁²`, `u = e^{t₀S}v`. -/
theorem fam_rotDiag_sq (p q t t₀ : ℝ) (v : Fin 2 → ℝ) :
    ((famR t * !![p, 0; 0, q] * (famR t₀)ᵀ) *ᵥ v) ⬝ᵥ
      ((famR t * !![p, 0; 0, q] * (famR t₀)ᵀ) *ᵥ v) =
      p ^ 2 * (Real.cos t₀ * v 0 - Real.sin t₀ * v 1) ^ 2 +
        q ^ 2 * (Real.sin t₀ * v 0 + Real.cos t₀ * v 1) ^ 2 := by
  simp [famR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  linear_combination (p ^ 2 * (Real.cos t₀ * v 0 - Real.sin t₀ * v 1) ^ 2 +
    q ^ 2 * (Real.sin t₀ * v 0 + Real.cos t₀ * v 1) ^ 2) * Real.sin_sq_add_cos_sq t

/-- Helper (l11:ex:family): `‖v‖₂² = u₀² + u₁²` for the rotated `u`. -/
theorem fam_rot_norm_sq (t₀ : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ v = (Real.cos t₀ * v 0 - Real.sin t₀ * v 1) ^ 2 +
      (Real.sin t₀ * v 0 + Real.cos t₀ * v 1) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two]
  linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * Real.sin_sq_add_cos_sq t₀

set_option linter.flexible false in
/-- Helper (l11:ex:family): `‖e^{-tS}diag(p, q)e^{t₀S}‖₂ = max(p, q)` for `p, q ≥ 0`. -/
theorem fam_matNorm2_rotDiag (p q t t₀ : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    matNorm2 (famR t * !![p, 0; 0, q] * (famR t₀)ᵀ) = max p q := by
  have hm : 0 ≤ max p q := le_max_of_le_left hp
  have hp2 : p ^ 2 ≤ max p q ^ 2 := pow_le_pow_left₀ hp (le_max_left _ _) 2
  have hq2 : q ^ 2 ≤ max p q ^ 2 := pow_le_pow_left₀ hq (le_max_right _ _) 2
  have hsc := Real.sin_sq_add_cos_sq t₀
  rcases le_total q p with hpq | hpq
  · refine matNorm2_eq_of_bound _ _ (fun v => ?_) ![Real.cos t₀, -Real.sin t₀] ?_ ?_
    · rw [fam_rotDiag_sq, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _), fam_rot_norm_sq t₀ v]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg (Real.cos t₀ * v 0 - Real.sin t₀ * v 1)),
        mul_le_mul_of_nonneg_right hq2 (sq_nonneg (Real.sin t₀ * v 0 + Real.cos t₀ * v 1))]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      rw [h0, h1] at hsc
      norm_num at hsc
    · rw [fam_rotDiag_sq, fam_rot_norm_sq t₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : Real.cos t₀ * Real.cos t₀ - Real.sin t₀ * -Real.sin t₀ = 1 := by
        linear_combination hsc
      have e2 : Real.sin t₀ * Real.cos t₀ + Real.cos t₀ * -Real.sin t₀ = 0 := by ring
      rw [e1, e2, max_eq_left hpq]
      simp [Real.sqrt_sq hp]
  · refine matNorm2_eq_of_bound _ _ (fun v => ?_) ![Real.sin t₀, Real.cos t₀] ?_ ?_
    · rw [fam_rotDiag_sq, ← Real.sqrt_sq hm, ← Real.sqrt_mul (sq_nonneg _), fam_rot_norm_sq t₀ v]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg (Real.cos t₀ * v 0 - Real.sin t₀ * v 1)),
        mul_le_mul_of_nonneg_right hq2 (sq_nonneg (Real.sin t₀ * v 0 + Real.cos t₀ * v 1))]
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      rw [h0, h1] at hsc
      norm_num at hsc
    · rw [fam_rotDiag_sq, fam_rot_norm_sq t₀]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have e1 : Real.sin t₀ * Real.sin t₀ + Real.cos t₀ * Real.cos t₀ = 1 := by
        linear_combination hsc
      have e2 : Real.cos t₀ * Real.sin t₀ - Real.sin t₀ * Real.cos t₀ = 0 := by ring
      rw [e1, e2, max_eq_right hpq]
      simp [Real.sqrt_sq hq]

set_option linter.flexible false in
/-- Helper (l11:ex:family): a real `2 × 2` matrix with negative trace and positive determinant
is Hurwitz. -/
theorem fam_isHurwitz_of_trace_det (B : Matrix (Fin 2) (Fin 2) ℝ) (htr : B.trace < 0)
    (hdet : 0 < B.det) : IsHurwitz B := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  have hmap : (toℂ B).charpoly = B.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map B Complex.ofRealHom
  rw [hmap, Matrix.charpoly_fin_two] at hμ
  simp [Polynomial.IsRoot] at hμ
  have h1 := congrArg Complex.re hμ
  have h2 := congrArg Complex.im hμ
  simp [sq, Complex.mul_re, Complex.mul_im] at h1 h2
  by_contra hx
  push Not at hx
  have hy : μ.im = 0 := by
    have : μ.im * (2 * μ.re - B.trace) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [hy] at h1
  nlinarith

/-- Helper (l11:ex:robotlyap): `ηI ≤ P_c ≤ ρI`, `η = (3 - √5)/4`, `ρ = (3 + √5)/4`. -/
theorem robotlyap_bounds (x : Fin 2 → ℝ) :
    (3 - Real.sqrt 5) / 4 * (x ⬝ᵥ x) ≤
        x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ∧
      x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤
        (3 + Real.sqrt 5) / 4 * (x ⬝ᵥ x) := by
  set s := Real.sqrt 5 with hs
  have h5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have k1 : x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) -
      (3 - s) / 4 * (x ⬝ᵥ x) = (2 + s) / 4 * (x 0 + (s - 2) * x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(x 0 * x 1 / 2 + (s - 2) * x 1 ^ 2 / 4)) * h5
  have k2 : (3 + s) / 4 * (x ⬝ᵥ x) -
      x ⬝ᵥ ((!![5 / 4, 1 / 4; 1 / 4, 1 / 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
      (2 + s) / 4 * (x 1 - (s - 2) * x 0) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (x 0 * x 1 / 2 - (s - 2) * x 0 ^ 2 / 4) * h5
  have p1 : 0 ≤ (2 + s) / 4 * (x 0 + (s - 2) * x 1) ^ 2 := by positivity
  have p2 : 0 ≤ (2 + s) / 4 * (x 1 - (s - 2) * x 0) ^ 2 := by positivity
  constructor <;> linarith

/-- Helper (l11:ex:robust): `2.23606 < √5 < 2.23607`. -/
theorem robust_sqrt5_bounds : 2.23606 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Helper (l11:ex:robust): `⨆ᵢ (p, q)ᵢ = p` and `⨅ᵢ (p, q)ᵢ = q` for `q ≤ p`. -/
theorem robust_iSup_iInf_fin_two (p q : ℝ) (h : q ≤ p) :
    (⨆ i, (![p, q] : Fin 2 → ℝ) i) = p ∧ (⨅ i, (![p, q] : Fin 2 → ℝ) i) = q := by
  constructor
  · refine le_antisymm (ciSup_le fun i => ?_) (le_ciSup_of_le (Set.finite_range _).bddAbove 0
      (by simp))
    fin_cases i <;> simp [h]
  · refine le_antisymm (ciInf_le_of_le (Set.finite_range _).bddBelow 1 (by simp))
      (le_ciInf fun i => ?_)
    fin_cases i <;> simp [h]

/-- Helper (l11:ex:robust): `uvᵀx = (v ⬝ x)u`. -/
theorem robust_vecMulVec_mulVec (u v x : Fin 2 → ℝ) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  fin_cases i <;> simp [vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Helper (l11:ex:robust): `‖c uvᵀ‖₂ = |c|` for unit `u`, `v`. -/
theorem robust_matNorm2_rank_one (c : ℝ) (u v : Fin 2 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    matNorm2 (c • vecMulVec u v) = |c| := by
  have e : ∀ x : Fin 2 → ℝ, Real.sqrt (((c • vecMulVec u v) *ᵥ x) ⬝ᵥ ((c • vecMulVec u v) *ᵥ x)) =
      |c| * |v ⬝ᵥ x| := by
    intro x
    rw [Matrix.smul_mulVec, robust_vecMulVec_mulVec, smul_smul, smul_dotProduct, dotProduct_smul,
      hu, smul_eq_mul, smul_eq_mul, mul_one, Real.sqrt_mul_self_eq_abs, abs_mul]
  refine matNorm2_eq_of_bound _ _ (fun x => ?_) v ?_ ?_
  · rw [e]
    refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (abs_nonneg _)
    have h1 : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
    have h2 : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
    have h3 : v ⬝ᵥ x = v 0 * x 0 + v 1 * x 1 := by simp [dotProduct, Fin.sum_univ_two]
    rw [h3, h2]
    rw [hv] at h1
    nlinarith [sq_nonneg (v 0 * x 1 - v 1 * x 0)]
  · intro h; rw [h] at hv; simp at hv
  · rw [e, hv, abs_one, Real.sqrt_one]

end RobustEx

set_option linter.flexible false in
open RobustEx in
/-- `l11:ex:robust` The family: `A_a(t) = A₀ + a wwᵀ`, `A₀ = [-1 1; -1 -1]`, `‖F(t)‖₂ = |a|`;
`A₀ᵀ + A₀ = -2I`, so `Q = I` gives `P = ½I`, `λ_max(P) = ½`, `β* = 1`; l11:thm:robust certifies
uniform exponential stability for `|a| < 1` with `ν = 1 - |a|` and rate `1 - |a|`; for
`0 ≤ a < 1` threshold and rate are exact (`‖Φ(t, t₀)‖₂ = e^{(a-1)(t - t₀)}` for `0 ≤ a ≤ 1`). The
robot: `λ_max(P_c) = (3 + √5)/4`, `β* = 2/(3 + √5) = (3 - √5)/2 ≈ 0.382`; any perturbation of
norm below `β*` leaves `ẋ = (A_c + F(t))x` uniformly exponentially stable with rate at least
`β* - β`. A perturbation that makes `A_c + F` have the eigenvalue `0` needs
`‖F‖₂ ≥ σ_min(A_c) ≈ 0.540`, and the constant `F = -σ_min(A_c)uvᵀ` (`A_cv = σ_min(A_c)u`, unit
singular vectors) achieves it, making `A_c + F` singular and the origin not asymptotically stable.
DECISION: `σ_min(A_c) = √(λ_min(A_cᵀA_c)) = √(7 - 3√5)`; "rate at least `β* - β`" is a bound with
that rate and some `M ≥ 1`; "the true threshold lies between `0.382` and `0.540`" is not stated
separately (it is the conjunction of the two facts). -/
theorem robust_example :
    let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a t =>
      !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
        -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]
    let w : ℝ → Fin 2 → ℝ := fun t => ![Real.cos t, -Real.sin t]
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; -1, -1]
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let Pc : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    let σ : ℝ := Real.sqrt (7 - 3 * Real.sqrt 5)
    (∀ a t : ℝ, A a t = A₀ + a • vecMulVec (w t) (w t) ∧
      matNorm2 (a • vecMulVec (w t) (w t)) = |a|) ∧
    A₀ᵀ + A₀ = -(2 : ℝ) • 1 ∧
    A₀ᵀ * ((1 / 2 : ℝ) • 1) + ((1 / 2 : ℝ) • 1) * A₀ = -1 ∧
    ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = (X - C (1 / 2)) * (X - C (1 / 2)) ∧
    (1 : ℝ) / (2 * (1 / 2)) = 1 ∧
    (∀ a : ℝ, |a| < 1 → IsUniformlyExponentiallyStableLTV (A a) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (Set.Ici t₀) (A a) x →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.exp (-(1 - |a|) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    (∀ a : ℝ, (1 - 2 * |a| * (1 / 2)) / (2 * (1 / 2)) = 1 - |a|) ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      matNorm2 (stm (A a) t t₀) = Real.exp ((a - 1) * (t - t₀))) ∧
    Pc.charpoly = (X - C ((3 + Real.sqrt 5) / 4)) * (X - C ((3 - Real.sqrt 5) / 4)) ∧
    (3 - Real.sqrt 5) / 4 ≤ (3 + Real.sqrt 5) / 4 ∧
    1 / (2 * ((3 + Real.sqrt 5) / 4)) = 2 / (3 + Real.sqrt 5) ∧
    2 / (3 + Real.sqrt 5) = (3 - Real.sqrt 5) / 2 ∧ |(3 - Real.sqrt 5) / 2 - 0.382| < 0.0005 ∧
    (∀ β : ℝ, β < (3 - Real.sqrt 5) / 2 → ∀ F : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsPiecewiseContinuousOn (Set.Ici 0) F → (∀ t, 0 ≤ t → matNorm2 (F t) ≤ β) →
      IsUniformlyExponentiallyStableLTV (fun t => Ac + F t) ∧
      ∃ M : ℝ, 1 ≤ M ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (Set.Ici t₀) (fun t => Ac + F t) x → ∀ t, t₀ ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤
            M * Real.exp (-((3 - Real.sqrt 5) / 2 - β) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) ∧
    (Acᵀ * Ac).charpoly =
      (X - C (7 + 3 * Real.sqrt 5)) * (X - C (7 - 3 * Real.sqrt 5)) ∧
    |σ - 0.540| < 0.0005 ∧
    (∀ F : Matrix (Fin 2) (Fin 2) ℝ, (0 : ℂ) ∈ spectrum ℂ (toℂ (Ac + F)) → σ ≤ matNorm2 F) ∧
    ∃ u v : Fin 2 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ Ac *ᵥ v = σ • u ∧
      matNorm2 (-σ • vecMulVec u v) = σ ∧ (Ac + -σ • vecMulVec u v).det = 0 ∧
      ¬ IsAsymptoticallyStableLTV (fun _ => Ac + -σ • vecMulVec u v) := by
  intro A w A₀ Ac Pc σ
  have hA : A = famA := rfl
  set s := Real.sqrt 5 with hs
  have h5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨s1, s2⟩ := robust_sqrt5_bounds
  have hsc := Real.sin_sq_add_cos_sq
  have hww : ∀ t : ℝ, w t ⬝ᵥ w t = 1 := fun t => by
    simp [w, dotProduct, Fin.sum_univ_two]; linear_combination Real.cos_sq_add_sin_sq t
  have hnorm := fam_rot_norm_sq
  have hlam : 0 < 7 - 3 * s := by linarith
  have hσ2 : σ ^ 2 = 7 - 3 * s := Real.sq_sqrt hlam.le
  have hσ : 0 < σ := Real.sqrt_pos.2 hlam
  -- conjunct 1
  have h1 : ∀ a t : ℝ, A a t = A₀ + a • vecMulVec (w t) (w t) ∧
      matNorm2 (a • vecMulVec (w t) (w t)) = |a| := by
    intro a t
    refine ⟨?_, robust_matNorm2_rank_one a _ _ (hww t) (hww t)⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, A₀, w, vecMulVec] <;> ring_nf <;> simp
  have h2 : A₀ᵀ + A₀ = -(2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₀]
  have h3 : A₀ᵀ * ((1 / 2 : ℝ) • 1) + ((1 / 2 : ℝ) • 1) * A₀ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₀, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly =
      (X - C (1 / 2)) * (X - C (1 / 2)) :=
    charpoly_fin_two_eq_X_sub_C_mul_of_trace_det _ _ _ (by norm_num [Matrix.trace_fin_two])
      (by norm_num [Matrix.det_fin_two])
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = ∏ i, (X - C ((![1, 1] : Fin 2 → ℝ) i)) := by
    rw [Fin.prod_univ_two]
    exact charpoly_fin_two_eq_X_sub_C_mul_of_trace_det _ _ _ (by norm_num [Matrix.trace_fin_two])
      (by norm_num [Matrix.det_fin_two])
  obtain ⟨hQs, hQi⟩ := robust_iSup_iInf_fin_two 1 1 le_rfl
  have hpdQ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hpdx : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx =>
    Real.sqrt_pos.1 (sqrt_dotProduct_self_pos hx)
  -- conjunct |a| < 1
  have h6 : ∀ a : ℝ, |a| < 1 → IsUniformlyExponentiallyStableLTV (A a) ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (Set.Ici t₀) (A a) x →
        ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.exp (-(1 - |a|) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
    intro a ha
    have hHur : IsHurwitz A₀ :=
      fam_isHurwitz_of_trace_det A₀ (by norm_num [A₀, Matrix.trace_fin_two])
        (by norm_num [A₀, Matrix.det_fin_two])
    have hpdP : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx => ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
          smul_eq_mul]
        have := hpdx x hx
        positivity
    have hcp : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly =
        ∏ i, (X - C ((![1 / 2, 1 / 2] : Fin 2 → ℝ) i)) := by
      rw [Fin.prod_univ_two]; exact h4
    obtain ⟨hPs, hPi⟩ := robust_iSup_iInf_fin_two (1 / 2 : ℝ) (1 / 2) le_rfl
    have hβ : |a| < (⨅ i, (![1, 1] : Fin 2 → ℝ) i) /
        (2 * ⨆ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i) := by
      rw [hQi, hPs]; norm_num; exact ha
    obtain ⟨-, hR⟩ := isUniformlyExponentiallyStableLTV_const_add_of_lyapunov (by norm_num) A₀
      ((1 / 2 : ℝ) • 1) 1 hHur hpdQ hpdP h3 _ _ hcp hone |a| hβ
    have hFc : IsPiecewiseContinuousOn (Set.Ici 0)
        (fun t => a • vecMulVec (w t) (w t)) := by
      refine isPiecewiseContinuousOn_of_continuousOn (Continuous.continuousOn ?_)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp [w, vecMulVec] <;> fun_prop
    have hR' := hR _ hFc (fun t _ => (h1 a t).2.le)
    have hfun : A a = fun t => A₀ + a • vecMulVec (w t) (w t) := funext fun t => (h1 a t).1
    rw [hfun]
    refine ⟨hR'.1, fun t₀ ht₀ x hx t ht => (hR'.2 t₀ ht₀ x hx t ht).trans_eq ?_⟩
    rw [hPs, hPi, hQi, show (1 / 2 : ℝ) / (1 / 2) = 1 by norm_num, Real.sqrt_one, one_mul]
    congr 2
    ring
  -- exact norm for 0 ≤ a ≤ 1
  have h8 : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      matNorm2 (stm (A a) t t₀) = Real.exp ((a - 1) * (t - t₀)) := by
    intro a ha ha1 t₀ t ht₀ ht
    rw [hA, stm_famA, fam_matNorm2_rotDiag _ _ _ _ (Real.exp_pos _).le (Real.exp_pos _).le]
    exact max_eq_left (Real.exp_le_exp.2 (by nlinarith))
  -- robot facts
  have h9 : Pc.charpoly = (X - C ((3 + s) / 4)) * (X - C ((3 - s) / 4)) := by
    refine charpoly_fin_two_eq_X_sub_C_mul_of_trace_det Pc _ _ ?_ ?_
    · norm_num [Pc, Matrix.trace_fin_two]; ring
    · norm_num [Pc, Matrix.det_fin_two]; linear_combination (-1 / 16 : ℝ) * h5
  have h10 : (3 - s) / 4 ≤ (3 + s) / 4 := by linarith
  have h11 : 1 / (2 * ((3 + s) / 4)) = 2 / (3 + s) := by field_simp; ring
  have h12 : 2 / (3 + s) = (3 - s) / 2 := by
    rw [div_eq_div_iff (by linarith) (by norm_num)]
    linear_combination (1 : ℝ) * h5
  have h13 : |(3 - s) / 2 - 0.382| < 0.0005 := by rw [abs_lt]; constructor <;> linarith
  have hPQc : Acᵀ * Pc + Pc * Ac = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ac, Pc, Matrix.mul_apply, Fin.sum_univ_two]
  have hPc : Pc.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Pc]
    · have hb := (robotlyap_bounds x).1
      simp only [star_trivial]
      have : 0 < (3 - s) / 4 * (x ⬝ᵥ x) := mul_pos (by linarith) (hpdx x hx)
      linarith
  have h14 : ∀ β : ℝ, β < (3 - s) / 2 → ∀ F : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      IsPiecewiseContinuousOn (Set.Ici 0) F → (∀ t, 0 ≤ t → matNorm2 (F t) ≤ β) →
      IsUniformlyExponentiallyStableLTV (fun t => Ac + F t) ∧
      ∃ M : ℝ, 1 ≤ M ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (Set.Ici t₀) (fun t => Ac + F t) x → ∀ t, t₀ ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤
            M * Real.exp (-((3 - s) / 2 - β) * (t - t₀)) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
    intro β hβ F hF hFb
    have hHc : IsHurwitz Ac :=
      fam_isHurwitz_of_trace_det Ac (by norm_num [Ac, Matrix.trace_fin_two])
        (by norm_num [Ac, Matrix.det_fin_two])
    have hcp : Pc.charpoly = ∏ i, (X - C ((![(3 + s) / 4, (3 - s) / 4] : Fin 2 → ℝ) i)) := by
      rw [Fin.prod_univ_two]; exact h9
    obtain ⟨hPs, hPi⟩ := robust_iSup_iInf_fin_two ((3 + s) / 4) ((3 - s) / 4) h10
    have hβ' : β < (⨅ i, (![1, 1] : Fin 2 → ℝ) i) /
        (2 * ⨆ i, (![(3 + s) / 4, (3 - s) / 4] : Fin 2 → ℝ) i) := by
      rw [hQi, hPs, h11, h12]; exact hβ
    obtain ⟨-, hR⟩ := isUniformlyExponentiallyStableLTV_const_add_of_lyapunov (by norm_num) Ac Pc 1
      hHc hpdQ hPc hPQc _ _ hcp hone β hβ'
    have hR' := hR F hF hFb
    refine ⟨hR'.1, Real.sqrt (((3 + s) / 4) / ((3 - s) / 4)), ?_,
      fun t₀ ht₀ x hx t ht => (hR'.2 t₀ ht₀ x hx t ht).trans_eq ?_⟩
    · rw [Real.one_le_sqrt, one_le_div (by linarith)]; exact h10
    · rw [hPs, hPi, hQi]
      have e : (1 - 2 * β * ((3 + s) / 4)) / (2 * ((3 + s) / 4)) = (3 - s) / 2 - β := by
        rw [← h12, ← h11]; field_simp
      rw [e]
  have h15 : (Acᵀ * Ac).charpoly = (X - C (7 + 3 * s)) * (X - C (7 - 3 * s)) := by
    refine charpoly_fin_two_eq_X_sub_C_mul_of_trace_det _ _ _ ?_ ?_
    · norm_num [Ac, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    · norm_num [Ac, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (-9 : ℝ) * h5
  have h16 : |σ - 0.540| < 0.0005 := by
    rw [abs_lt]
    constructor
    · have : (0.5395 : ℝ) < σ := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      linarith
    · have : σ < (0.5405 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith
      linarith
  -- ‖A_c v‖² ≥ σ²‖v‖²
  have hAcv : ∀ v : Fin 2 → ℝ, (7 - 3 * s) * (v ⬝ᵥ v) ≤ (Ac *ᵥ v) ⬝ᵥ (Ac *ᵥ v) := by
    intro v
    have e : (Ac *ᵥ v) ⬝ᵥ (Ac *ᵥ v) - (7 - 3 * s) * (v ⬝ᵥ v) =
        3 * (s - 1) * (v 0 + (s + 1) / 2 * v 1) ^ 2 := by
      simp [Ac, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (-(3 / 4 : ℝ) * (s - 1) * v 1 ^ 2 - 3 * v 0 * v 1 - 3 / 2 * v 1 ^ 2) * h5
    have : 0 ≤ 3 * (s - 1) * (v 0 + (s + 1) / 2 * v 1) ^ 2 := by
      have : 0 ≤ s - 1 := by linarith
      positivity
    linarith
  have h17 : ∀ F : Matrix (Fin 2) (Fin 2) ℝ, (0 : ℂ) ∈ spectrum ℂ (toℂ (Ac + F)) →
      σ ≤ matNorm2 F := by
    intro F h0
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at h0
    have hmap : (toℂ (Ac + F)).charpoly = (Ac + F).charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map _ Complex.ofRealHom
    rw [hmap, Matrix.charpoly_fin_two] at h0
    simp [Polynomial.IsRoot] at h0
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [Matrix.add_mulVec] at hMv
    have hFv : F *ᵥ v = -(Ac *ᵥ v) := eq_neg_of_add_eq_zero_right hMv
    have hvp := sqrt_dotProduct_self_pos hv
    have hle := sqrt_mulVec_le_matNorm2 F v
    rw [hFv, neg_dotProduct_neg] at hle
    have hge : σ * Real.sqrt (v ⬝ᵥ v) ≤ Real.sqrt ((Ac *ᵥ v) ⬝ᵥ (Ac *ᵥ v)) := by
      rw [← Real.sqrt_mul hlam.le]
      exact Real.sqrt_le_sqrt (hAcv v)
    exact le_of_mul_le_mul_right (hge.trans hle) hvp
  -- the singular perturbation
  have hr : 0 < 10 - 2 * s := by linarith
  set r := Real.sqrt (10 - 2 * s) with hr_def
  have hr2 : r ^ 2 = 10 - 2 * s := Real.sq_sqrt hr.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  set v : Fin 2 → ℝ := r⁻¹ • ![2, 1 - s] with hv_def
  set u : Fin 2 → ℝ := σ⁻¹ • (Ac *ᵥ v) with hu_def
  have hvv : v ⬝ᵥ v = 1 := by
    rw [hv_def, smul_dotProduct, dotProduct_smul]
    simp [dotProduct, Fin.sum_univ_two, smul_eq_mul]
    field_simp
    linear_combination h5 - hr2
  have hAvv : (Ac *ᵥ v) ⬝ᵥ (Ac *ᵥ v) = 7 - 3 * s := by
    rw [hv_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp [Ac, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]
    field_simp
    rw [hr2]
    linear_combination (4 : ℝ) * h5
  have huu : u ⬝ᵥ u = 1 := by
    rw [hu_def, smul_dotProduct, dotProduct_smul, hAvv, ← hσ2, smul_eq_mul, smul_eq_mul]
    field_simp
  have hAv : Ac *ᵥ v = σ • u := by
    rw [hu_def, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  have hker : (Ac + -σ • vecMulVec u v) *ᵥ v = 0 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, robust_vecMulVec_mulVec, hvv, one_smul, hAv]
    simp
  have hv0 : v ≠ 0 := by intro h; rw [h] at hvv; simp at hvv
  refine ⟨h1, h2, h3, h4, by norm_num, h6, fun a => by ring, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, u, v, huu, hvv, hAv, ?_, Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hker⟩, ?_⟩
  · rw [robust_matNorm2_rank_one _ _ _ huu hvv, abs_neg, abs_of_pos hσ]
  · intro has
    have hsol : IsLTVSolutionOn (Set.Ici 0) (fun _ => Ac + -σ • vecMulVec u v) (fun _ => v) :=
      fam_isLTVSolutionOn_of_hasDerivAt fun t => by
        rw [hker]; exact hasDerivAt_const t v
    have ht := has.2 0 le_rfl _ hsol
    rw [hvv, Real.sqrt_one] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-- `l11:thm:robustltv` Suppose the origin of `ẋ = A(t)x` is uniformly exponentially stable,
`‖Φ(t, t₀)‖₂ ≤ Me^{-μ(t - t₀)}`, and `‖F(t)‖₂ ≤ β` for all `t`. Then the transition matrix
`Φ_F` of `ẋ = (A(t) + F(t))x` satisfies `‖Φ_F(t, t₀)‖₂ ≤ Me^{-(μ - Mβ)(t - t₀)}` for all
`t ≥ t₀ ≥ 0`, so the perturbed origin is uniformly exponentially stable whenever `β < μ/M`.
DECISION: `A`, `F` piecewise continuous on `[0, ∞)`; uniform exponential stability enters through
its `Φ`-bound with `M ≥ 1`, `μ > 0` (equivalent, l11:thm:ues); "for all `t`" is `t ≥ 0`. -/
theorem robust_ltv (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ : ℝ) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hΦ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (stm A t t₀) ≤ M * Real.exp (-μ * (t - t₀)))
    (β : ℝ) (hβ : ∀ t, 0 ≤ t → matNorm2 (F t) ≤ β) :
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      matNorm2 (stm (fun s => A s + F s) t t₀) ≤ M * Real.exp (-(μ - M * β) * (t - t₀))) ∧
    (β < μ / M → IsUniformlyExponentiallyStableLTV (fun s => A s + F s)) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_add_of_stm_bound A F hA hF M μ hM hμ hΦ β hβ

/-! ### 11.7 Periodic systems -/

/-- `l11:pro:periodicuniform` Let `ẋ = A(t)x` be `T`-periodic. If the origin is stable, it is
uniformly stable; if it is asymptotically stable, it is uniformly asymptotically stable, hence
uniformly exponentially stable.
DECISION: `T`-periodic is the approved `IsPeriodicLTV A T` (Ch. 8). -/
theorem periodic_uniform (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    (IsLyapunovStableLTV A → IsUniformlyStableLTV A) ∧
    (IsAsymptoticallyStableLTV A →
      IsUniformlyAsymptoticallyStableLTV A ∧ IsUniformlyExponentiallyStableLTV A) :=
  LinearSystems.isUniformlyStableLTV_of_isPeriodicLTV A T hA

/-- `l11:thm:periodic` Let `ẋ = A(t)x` be `T`-periodic with monodromy `M = Φ(T, 0)` and Floquet
multipliers `μ₁, …, μₙ`. (i) The origin is uniformly exponentially stable iff `|μᵢ| < 1` for every
`i`. (ii) It is uniformly stable iff `|μᵢ| ≤ 1` for every `i` and every multiplier with
`|μᵢ| = 1` is a semisimple eigenvalue of `M`. (iii) Otherwise the origin is unstable.
DECISION: the multipliers are `spectrum ℂ (toℂ M)` (`conv-floquet`); (i) is the approved
`IsSchur M`; "otherwise" is the negation of the condition in (ii), and "unstable" is
`¬ IsLyapunovStableLTV`.
The proof applies the eigenvalue criteria of `l10:thm:dtmain` to the powers `Mᵏ`. -/
theorem periodic_stability (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    (IsUniformlyExponentiallyStableLTV A ↔ IsSchur (monodromy A T)) ∧
    (IsUniformlyStableLTV A ↔
      (∀ μ ∈ spectrum ℂ (toℂ (monodromy A T)), ‖μ‖ ≤ 1) ∧
      ∀ μ ∈ spectrum ℂ (toℂ (monodromy A T)), ‖μ‖ = 1 →
        IsSemisimpleEigenvalue (toℂ (monodromy A T)) μ) ∧
    (¬ ((∀ μ ∈ spectrum ℂ (toℂ (monodromy A T)), ‖μ‖ ≤ 1) ∧
      ∀ μ ∈ spectrum ℂ (toℂ (monodromy A T)), ‖μ‖ = 1 →
        IsSemisimpleEigenvalue (toℂ (monodromy A T)) μ) → ¬ IsLyapunovStableLTV A) :=
  LinearSystems.isPeriodicLTV_stability_iff_monodromy A T hA

namespace FamilyfloquetEx

/-- Helper (l11:ex:familyfloquet): the coefficient `A_a(t)` of l11:ex:family. -/
noncomputable def famA (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
    -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]

/-- Helper (l11:ex:familyfloquet): the transition matrix `Φ(t, 0)` of l11:ex:family. -/
noncomputable def famPhi (a t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp ((a - 1) * t) * Real.cos t, Real.exp (-t) * Real.sin t;
    -(Real.exp ((a - 1) * t) * Real.sin t), Real.exp (-t) * Real.cos t]

/-- Helper (l11:ex:familyfloquet): a function with derivative `A(t)x(t)` everywhere solves
`ẋ = A(t)x` on every set. -/
lemma isLTVSolutionOn_of_hasDerivAt {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} (h : ∀ t, HasDerivAt x (A t *ᵥ x t) t) (I : Set ℝ) :
    IsLTVSolutionOn I A x :=
  ⟨(continuous_iff_continuousAt.2 fun t => (h t).continuousAt).continuousOn, ∅, by simp,
    fun t _ _ => (h t).hasDerivWithinAt⟩

set_option linter.flexible false in
/-- Helper (l11:ex:familyfloquet): `A_a` is continuous. -/
lemma continuous_famA (a : ℝ) : Continuous (famA a) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [famA] <;> fun_prop

/-- Helper (l11:ex:familyfloquet): the first column of `Φ(t, 0)` solves `ẋ = A_a(t)x`. -/
lemma famCol0_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s => ![Real.exp ((a - 1) * s) * Real.cos s, -(Real.exp ((a - 1) * s) *
      Real.sin s)]) (famA a t *ᵥ ![Real.exp ((a - 1) * t) * Real.cos t,
        -(Real.exp ((a - 1) * t) * Real.sin t)]) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s => Real.exp ((a - 1) * s) * Real.cos s) _ t
    refine ((((hasDerivAt_id t).const_mul (a - 1)).exp).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
    simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-(a * Real.exp ((a - 1) * t) * Real.cos t)) * Real.sin_sq_add_cos_sq t
  · change HasDerivAt (fun s => -(Real.exp ((a - 1) * s) * Real.sin s)) _ t
    refine ((((hasDerivAt_id t).const_mul (a - 1)).exp).mul
      (Real.hasDerivAt_sin t)).neg.congr_deriv ?_
    simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (a * Real.exp ((a - 1) * t) * Real.sin t) * Real.sin_sq_add_cos_sq t

/-- Helper (l11:ex:familyfloquet): the second column of `Φ(t, 0)` solves `ẋ = A_a(t)x`. -/
lemma famCol1_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s => ![Real.exp (-s) * Real.sin s, Real.exp (-s) * Real.cos s])
      (famA a t *ᵥ ![Real.exp (-t) * Real.sin t, Real.exp (-t) * Real.cos t]) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · change HasDerivAt (fun s => Real.exp (-s) * Real.sin s) _ t
    refine (((hasDerivAt_neg t).exp).mul (Real.hasDerivAt_sin t)).congr_deriv ?_
    simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · change HasDerivAt (fun s => Real.exp (-s) * Real.cos s) _ t
    refine (((hasDerivAt_neg t).exp).mul (Real.hasDerivAt_cos t)).congr_deriv ?_
    simp [famA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Helper (l11:ex:familyfloquet): `Φ(t, 0) = famPhi a t`. -/
lemma stm_famA (a t : ℝ) : stm (famA a) t 0 = famPhi a t := by
  have hpc : IsPiecewiseContinuousOn Set.univ (famA a) :=
    isPiecewiseContinuousOn_of_continuousOn (continuous_famA a).continuousOn
  have hY : IsLTVMatSolutionOn Set.univ (famA a) (famPhi a) := by
    intro j
    fin_cases j
    · have e : (fun t i => famPhi a t i (0 : Fin 2)) = fun s => ![Real.exp ((a - 1) * s) *
          Real.cos s, -(Real.exp ((a - 1) * s) * Real.sin s)] := by
        funext s i; fin_cases i <;> rfl
      exact e ▸ isLTVSolutionOn_of_hasDerivAt (famCol0_hasDerivAt a) _
    · have e : (fun t i => famPhi a t i (1 : Fin 2)) = fun s =>
          ![Real.exp (-s) * Real.sin s, Real.exp (-s) * Real.cos s] := by
        funext s i; fin_cases i <;> rfl
      exact e ▸ isLTVSolutionOn_of_hasDerivAt (famCol1_hasDerivAt a) _
  have hY1 : famPhi a 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [famPhi]
  exact ((stm_unique Set.univ Set.ordConnected_univ (famA a) hpc).2.1 0 (Set.mem_univ _)).2
    _ hY hY1 t (Set.mem_univ _) |>.symm

/-- Helper (l11:ex:familyfloquet): `xᵀ(A_aᵀ + A_a)x = -2xᵀx + 2a(x₀ cos t - x₁ sin t)²`. -/
lemma famA_quad (a t : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (((famA a t)ᵀ * 1 + 1 * famA a t + 0) *ᵥ x) =
      -2 * (x ⬝ᵥ x) + 2 * a * (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 := by
  rw [Matrix.mul_one, Matrix.one_mul, add_zero, Matrix.add_mulVec, Matrix.mulVec_transpose]
  simp [famA, dotProduct, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  ring

/-- Helper (l11:ex:familyfloquet): `(x₀ cos t - x₁ sin t)² ≤ xᵀx`. -/
lemma famA_w_le (t : ℝ) (x : Fin 2 → ℝ) :
    0 ≤ (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 ∧
      (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 ≤ x ⬝ᵥ x := by
  have hid : (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 + (Real.sin t * x 0 + Real.cos t * x 1) ^ 2
      = x ⬝ᵥ x := by
    simp only [dotProduct, Fin.sum_univ_two]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t
  exact ⟨sq_nonneg _, by nlinarith [sq_nonneg (Real.sin t * x 0 + Real.cos t * x 1)]⟩

/-- Helper (l11:ex:familyfloquet, as l11:ex:scalarP): `ẋ = (-1 + 3 cos 2t)x` is uniformly
exponentially stable, by l11:thm:lyapunov (ii) with `P(t) = e^{-3 sin 2t}`. -/
lemma ues_scalar :
    IsUniformlyExponentiallyStableLTV
      (fun t : ℝ => !![-1 + 3 * Real.cos (2 * t)]) := by
  have hαc : Continuous fun t : ℝ => -1 + 3 * Real.cos (2 * t) := by fun_prop
  have hA : IsPiecewiseContinuousOn (Set.Ici 0) (fun t : ℝ => !![-1 + 3 * Real.cos (2 * t)]) :=
    isPiecewiseContinuousOn_of_continuousOn (by
      refine Continuous.continuousOn ?_
      exact continuous_matrix fun i j => by fin_cases i; fin_cases j; exact hαc)
  have hp : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (-3 * Real.sin (2 * t)))
      (-6 * Real.cos (2 * t) * Real.exp (-3 * Real.sin (2 * t))) t := by
    intro t
    refine (((hasDerivAt_id t).const_mul 2).sin.const_mul (-3)).exp.congr_deriv ?_
    simp only [id]
    ring
  have hpb : ∀ t : ℝ, Real.exp (-3) ≤ Real.exp (-3 * Real.sin (2 * t)) ∧
      Real.exp (-3 * Real.sin (2 * t)) ≤ Real.exp 3 := by
    intro t
    have h1 := Real.sin_le_one (2 * t)
    have h2 := Real.neg_one_le_sin (2 * t)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have hsm : ∀ c : ℝ, !![c] = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun c => by
    ext i j; fin_cases i; fin_cases j; simp
  have hdot : ∀ (c : ℝ) (x : Fin 1 → ℝ), x ⬝ᵥ (!![c] *ᵥ x) = c * (x ⬝ᵥ x) := fun c x => by
    rw [mulVec_fin_one_mat, dotProduct_smul, smul_eq_mul]
  have hnn : ∀ x : Fin 1 → ℝ, 0 ≤ x ⬝ᵥ x := fun x => by
    rw [dotProduct, Fin.sum_univ_one]; exact mul_self_nonneg _
  exact (isUniformlyExponentiallyStableLTV_of_lyapunov _ hA
    (fun t => !![Real.exp (-3 * Real.sin (2 * t))])
    (fun t => !![-6 * Real.cos (2 * t) * Real.exp (-3 * Real.sin (2 * t))])
    (fun t _ => by
      have h := ((hp t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasDerivWithinAt
        (s := Set.Ici 0)
      simp only [← hsm] at h
      exact h)
    (fun t _ => by ext i j; fin_cases i; fin_cases j; rfl)
    (Real.exp (-3)) (Real.exp 3) (Real.exp_pos _) (Real.exp_pos _)
    (fun t _ x => by
      rw [hdot]
      exact ⟨mul_le_mul_of_nonneg_right (hpb t).1 (hnn x),
        mul_le_mul_of_nonneg_right (hpb t).2 (hnn x)⟩)
    (2 * Real.exp (-3)) (by positivity)
    (fun t _ x => by
      have hM : (!![-1 + 3 * Real.cos (2 * t)])ᵀ * !![Real.exp (-3 * Real.sin (2 * t))] +
          !![Real.exp (-3 * Real.sin (2 * t))] * !![-1 + 3 * Real.cos (2 * t)] +
          !![-6 * Real.cos (2 * t) * Real.exp (-3 * Real.sin (2 * t))] =
          !![-2 * Real.exp (-3 * Real.sin (2 * t))] := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply]
        ring
      rw [hM, hdot]
      nlinarith [(hpb t).1, hnn x])).1

end FamilyfloquetEx

open FamilyfloquetEx in
/-- `l11:ex:familyfloquet` `A_a(t)` is `π`-periodic;
`M = Φ(π, 0) = [e^{(a-1)π}cos π, e^{-π}sin π; -e^{(a-1)π}sin π, e^{-π}cos π]
= diag(-e^{(a-1)π}, -e^{-π})`, multipliers `-e^{(a-1)π}`, `-e^{-π}`, with product
`e^{(a-2)π} = exp ∫_0^π tr A_a`. l11:thm:periodic gives uniform exponential stability for `a < 1`,
uniform stability for `a = 1` (the multiplier `-1` is simple), instability for `a > 1`. The scalar
system `ẋ = (-1 + 3 cos 2t)x` is `π`-periodic with the single multiplier
`exp ∫_0^π (-1 + 3 cos 2τ) dτ = e^{-π} < 1`: uniformly exponentially stable.
DECISION: "simple" is algebraic multiplicity `1` (`algMult`), hence semisimple. -/
theorem familyfloquet_example :
    let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun a t =>
      !![-1 + a * Real.cos t ^ 2, 1 - a * Real.sin t * Real.cos t;
        -1 - a * Real.sin t * Real.cos t, -1 + a * Real.sin t ^ 2]
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![-1 + 3 * Real.cos (2 * t)]
    (∀ a : ℝ, IsPeriodicLTV (A a) π ∧
      monodromy (A a) π =
        !![Real.exp ((a - 1) * π) * Real.cos π, Real.exp (-π) * Real.sin π;
          -(Real.exp ((a - 1) * π) * Real.sin π), Real.exp (-π) * Real.cos π] ∧
      monodromy (A a) π = !![-Real.exp ((a - 1) * π), 0; 0, -Real.exp (-π)] ∧
      spectrum ℂ (toℂ (monodromy (A a) π)) =
        {((-Real.exp ((a - 1) * π) : ℝ) : ℂ), ((-Real.exp (-π) : ℝ) : ℂ)} ∧
      (-Real.exp ((a - 1) * π)) * (-Real.exp (-π)) = Real.exp ((a - 2) * π) ∧
      Real.exp ((a - 2) * π) = Real.exp (∫ s in (0)..π, (A a s).trace)) ∧
    (∀ a : ℝ, a < 1 → IsSchur (monodromy (A a) π) ∧ IsUniformlyExponentiallyStableLTV (A a)) ∧
    (algMult (toℂ (monodromy (A 1) π)) (-1) = 1 ∧
      IsSemisimpleEigenvalue (toℂ (monodromy (A 1) π)) (-1) ∧ IsUniformlyStableLTV (A 1)) ∧
    (∀ a : ℝ, 1 < a → ¬ IsLyapunovStableLTV (A a)) ∧
    IsPeriodicLTV B π ∧
    monodromy B π = !![Real.exp (∫ τ in (0)..π, (-1 + 3 * Real.cos (2 * τ)))] ∧
    Real.exp (∫ τ in (0)..π, (-1 + 3 * Real.cos (2 * τ))) = Real.exp (-π) ∧
    Real.exp (-π) < 1 ∧ IsUniformlyExponentiallyStableLTV B := by
  intro A B
  have hA' : A = famA := rfl
  rw [hA']
  have hpcI : ∀ a : ℝ, IsPiecewiseContinuousOn (Set.Ici 0) (famA a) := fun a =>
    isPiecewiseContinuousOn_of_continuousOn (continuous_famA a).continuousOn
  have hmono1 : ∀ a : ℝ, monodromy (famA a) π = famPhi a π := fun a => stm_famA a π
  have hmono : ∀ a : ℝ, monodromy (famA a) π = !![-Real.exp ((a - 1) * π), 0; 0, -Real.exp (-π)] :=
    fun a => by
      rw [hmono1]
      ext i j; fin_cases i <;> fin_cases j <;> simp [famPhi]
  have hspec : ∀ a : ℝ, spectrum ℂ (toℂ (monodromy (famA a) π)) =
      {((-Real.exp ((a - 1) * π) : ℝ) : ℂ), ((-Real.exp (-π) : ℝ) : ℂ)} := fun a => by
    rw [hmono]
    exact spectrum_toℂ_fin_two _ _ _ fun μ => by simp
  have hep : Real.exp (-π) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos Real.pi_pos)
  have hdiag : toℂ (monodromy (famA 1) π) =
      diagonal ![(-1 : ℂ), -((Real.exp (-π) : ℝ) : ℂ)] := by
    rw [hmono]
    ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]
  have hne : (-1 : ℂ) ≠ -((Real.exp (-π) : ℝ) : ℂ) := by
    intro h
    rw [neg_inj] at h
    have h' : (1 : ℝ) = Real.exp (-π) := by exact_mod_cast h
    linarith
  have halg : algMult (toℂ (monodromy (famA 1) π)) (-1) = 1 := by
    unfold algMult
    rw [hdiag, charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
    simpa using hne
  -- the Lyapunov bounds with `P = I`
  have hPd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((fun _ : ℝ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) t) (Set.Ici 0) t :=
    fun t _ => hasDerivWithinAt_const t _ 1
  have hPb : ∀ t : ℝ, 0 ≤ t → ∀ x : Fin 2 → ℝ,
      1 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t *ᵥ x) ∧
        x ⬝ᵥ ((fun _ : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) t *ᵥ x) ≤ 1 * (x ⬝ᵥ x) :=
    fun t _ x => by simp
  refine ⟨fun a => ⟨⟨Real.pi_pos, isPiecewiseContinuousOn_of_continuousOn
      (continuous_famA a).continuousOn, fun t => ?_⟩, hmono1 a, hmono a, hspec a, ?_, ?_⟩,
    fun a ha => ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun a ha => ?_, ⟨Real.pi_pos,
      isPiecewiseContinuousOn_of_continuousOn (by
        refine Continuous.continuousOn (continuous_matrix fun i j => ?_)
        fin_cases i; fin_cases j; exact (by fun_prop : Continuous fun t : ℝ =>
          -1 + 3 * Real.cos (2 * t))), fun t => ?_⟩, ?_, ?_, hep, ues_scalar⟩
  · -- periodicity of `A_a`
    ext i j; fin_cases i <;> fin_cases j <;> simp [famA, Real.cos_add_pi, Real.sin_add_pi]
  · -- product of the multipliers
    rw [neg_mul_neg, ← Real.exp_add]; congr 1; ring
  · -- `exp ∫ tr A_a`
    have htr : ∀ s : ℝ, (famA a s).trace = a - 2 := by
      intro s
      rw [Matrix.trace_fin_two]
      simp [famA]
      linear_combination a * Real.sin_sq_add_cos_sq s
    simp only [htr, intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  · -- Schur
    intro μ hμ
    rw [hspec, Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl <;>
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    · exact Real.exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (by linarith) Real.pi_pos)
    · exact hep
  · -- uniform exponential stability for `a < 1`, `P = I`
    refine (isUniformlyExponentiallyStableLTV_of_lyapunov (famA a) (hpcI a) (fun _ => 1)
      (fun _ => 0) hPd (fun t _ => transpose_one) 1 1 one_pos one_pos hPb
      (2 * (1 - max a 0)) (by have := max_lt ha one_pos; linarith) fun t _ x => ?_).1
    show x ⬝ᵥ (((famA a t)ᵀ * 1 + 1 * famA a t + 0) *ᵥ x) ≤ _
    rw [famA_quad]
    obtain ⟨h0, h1⟩ := famA_w_le t x
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  · -- the multiplier `-1` of `A_1` is simple
    exact halg
  · -- and semisimple
    unfold IsSemisimpleEigenvalue
    rw [halg]
    have hw1 : (1 : ℂ) - ((Real.exp (-π) : ℝ) : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have h' : (1 : ℝ) = Real.exp (-π) := by exact_mod_cast h
      linarith
    have hsub : diagonal ![(-1 : ℂ), -((Real.exp (-π) : ℝ) : ℂ)] -
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        diagonal ![0, 1 - ((Real.exp (-π) : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have hrank := Matrix.rank_diagonal (![0, 1 - ((Real.exp (-π) : ℝ) : ℂ)] : Fin 2 → ℂ)
    have hcard : Fintype.card {i : Fin 2 // (![0, 1 - ((Real.exp (-π) : ℝ) : ℂ)] : Fin 2 → ℂ) i
        ≠ 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨1, by simpa using hw1⟩, fun ⟨i, hi⟩ => ?_⟩
      fin_cases i
      · simp at hi
      · rfl
    unfold Matrix.rank at hrank
    have hsum := LinearMap.finrank_range_add_finrank_ker
      (diagonal (![0, 1 - ((Real.exp (-π) : ℝ) : ℂ)] : Fin 2 → ℂ)).mulVecLin
    rw [Module.finrank_fin_fun, hrank, hcard] at hsum
    unfold geoMult
    rw [hdiag, hsub]
    exact Nat.add_left_cancel (n := 1) (hsum.trans rfl)
  · -- uniform stability for `a = 1`
    refine (isUniformlyStableLTV_of_lyapunov (famA 1) (hpcI 1) (fun _ => 1)
      (fun _ => 0) hPd (fun t _ => transpose_one) 1 1 one_pos one_pos hPb fun t _ x => ?_).1
    show x ⬝ᵥ (((famA 1 t)ᵀ * 1 + 1 * famA 1 t + 0) *ᵥ x) ≤ 0
    rw [famA_quad]
    obtain ⟨h0, h1⟩ := famA_w_le t x
    nlinarith
  · -- instability for `a > 1`
    intro hst
    obtain ⟨δ, hδ, hx⟩ := hst 0 le_rfl 1 one_pos
    set x : ℝ → Fin 2 → ℝ := fun s => δ • ![Real.exp ((a - 1) * s) * Real.cos s,
      -(Real.exp ((a - 1) * s) * Real.sin s)] with hxdef
    have hsol : IsLTVSolutionOn (Set.Ici 0) (famA a) x :=
      isLTVSolutionOn_of_hasDerivAt (fun t => by
        have h := (famCol0_hasDerivAt a t).const_smul δ
        rwa [← Matrix.mulVec_smul] at h) _
    have hn : ∀ t, Real.sqrt (x t ⬝ᵥ x t) = δ * Real.exp ((a - 1) * t) := by
      intro t
      rw [show x t ⬝ᵥ x t = (δ * Real.exp ((a - 1) * t)) ^ 2 by
        simp only [hxdef, dotProduct, Fin.sum_univ_two]
        simp
        linear_combination (δ * Real.exp ((a - 1) * t)) ^ 2 * Real.sin_sq_add_cos_sq t]
      exact Real.sqrt_sq (by positivity)
    have h0 : Real.sqrt (x 0 ⬝ᵥ x 0) ≤ δ := by rw [hn]; simp
    have ht : 0 ≤ 1 / ((a - 1) * δ) := by
      have : 0 < (a - 1) * δ := mul_pos (by linarith) hδ
      positivity
    have h1 := hx x hsol h0 (1 / ((a - 1) * δ)) ht
    rw [hn] at h1
    have h2 := Real.add_one_le_exp ((a - 1) * (1 / ((a - 1) * δ)))
    have h3 : (a - 1) * (1 / ((a - 1) * δ)) = 1 / δ := by
      field_simp
    rw [h3] at h1 h2
    have h4 : δ * (1 / δ + 1) = 1 + δ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 hδ.le]
  · -- periodicity of the scalar system
    change !![-1 + 3 * Real.cos (2 * (t + π))] = !![-1 + 3 * Real.cos (2 * t)]
    rw [mul_add, Real.cos_add_two_pi]
  · -- its monodromy
    exact stm_fin_one (f := fun s => -1 + 3 * Real.cos (2 * s)) Set.univ Set.ordConnected_univ
      (isPiecewiseContinuousOn_of_continuousOn (by fun_prop)) (Set.mem_univ _) (Set.mem_univ _)
  · -- `∫_0^π (-1 + 3 cos 2τ) dτ = -π`
    have hF : ∀ s : ℝ, HasDerivAt (fun s => -s + 3 / 2 * Real.sin (2 * s))
        (-1 + 3 * Real.cos (2 * s)) s := by
      intro s
      refine ((hasDerivAt_id s).neg.add
        (((hasDerivAt_id s).const_mul 2).sin.const_mul (3 / 2))).congr_deriv ?_
      simp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      ((by fun_prop : Continuous fun s : ℝ => -1 + 3 * Real.cos (2 * s)).intervalIntegrable _ _)]
    simp [Real.sin_two_pi]

/-! ### 11.8 Discrete time -/

/-- `l11:def:dt` The origin of `x(t + 1) = A(t)x(t)` is uniformly stable if there is `γ` with
`‖Φ(t, t₀)‖₂ ≤ γ` for all integers `t ≥ t₀ ≥ 0`, and uniformly exponentially stable if there are
`M ≥ 1` and `θ ∈ (0, 1)` with `‖Φ(t, t₀)‖₂ ≤ Mθ^{t - t₀}` for all `t ≥ t₀ ≥ 0`.
DECISION: integer times (`ℤ`, approved `dtSTM`); `θ^{t - t₀}` an integer power. -/
theorem dt_spec (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    (IsUniformlyStableDTLTV A ↔
      ∃ γ : ℝ, ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (dtSTM A t t₀) ≤ γ) ∧
    (IsUniformlyExponentiallyStableDTLTV A ↔ ∃ M θ : ℝ, 1 ≤ M ∧ 0 < θ ∧ θ < 1 ∧
      ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (dtSTM A t t₀) ≤ M * θ ^ (t - t₀)) :=
  LinearSystems.isUniformlyStableDTLTV_spec A

/-- `l11:thm:dtlyapunov` (part: (i)) Let `P(t)`, `t ≥ 0`, be symmetric with `ηI ≤ P(t) ≤ ρI`. If
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ 0` for all `t`, the origin of `x(t + 1) = A(t)x(t)` is uniformly stable
with `γ = √(ρ/η)`.
DECISION: `η, ρ > 0` (as in l11:def:ubpd; the theorem does not say so, and `√(ρ/η)` needs it);
"for all `t`" is every integer `t ≥ 0`; matrix inequalities as quadratic forms. -/
theorem dt_lyapunov_stable (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ) (hη : 0 < η)
    (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x))
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ, x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ 0) :
    IsUniformlyStableDTLTV A ∧
    ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t → matNorm2 (dtSTM A t t₀) ≤ Real.sqrt (ρ / η) :=
  LinearSystems.isUniformlyStableDTLTV_of_lyapunov A P η ρ hη hρ hPs hPb hdec

/-- `l11:thm:dtlyapunov` (part: (ii)) With `P` as in part (i), if there is `ν > 0` with
`A(t)ᵀP(t + 1)A(t) - P(t) ≤ -νI` for all `t`, then `ν ≤ ρ` and the origin is uniformly
exponentially stable, with `‖x(t)‖₂ ≤ √(ρ/η)(1 - ν/ρ)^{(t - t₀)/2}‖x(t₀)‖₂`.
DECISION: as part (i); `n ≥ 1` (for `n = 0` the hypothesis holds for every `ν` and `ν ≤ ρ` fails);
the bound for every solution from `t₀ ≥ 0` and all `t ≥ t₀`, with a real power. -/
theorem dt_lyapunov_exponential (hn : 0 < n) (A P : ℤ → Matrix (Fin n) (Fin n) ℝ) (η ρ : ℝ)
    (hη : 0 < η) (hρ : 0 < ρ) (hPs : ∀ t, 0 ≤ t → (P t)ᵀ = P t)
    (hPb : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P t *ᵥ x) ∧ x ⬝ᵥ (P t *ᵥ x) ≤ ρ * (x ⬝ᵥ x))
    (ν : ℝ) (hν : 0 < ν)
    (hdec : ∀ t, 0 ≤ t → ∀ x : Fin n → ℝ,
      x ⬝ᵥ (((A t)ᵀ * P (t + 1) * A t - P t) *ᵥ x) ≤ -ν * (x ⬝ᵥ x)) :
    ν ≤ ρ ∧ IsUniformlyExponentiallyStableDTLTV A ∧
    ∀ (t₀ : ℤ) (x : ℤ → Fin n → ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) →
      ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt (ρ / η) * (1 - ν / ρ) ^ (((t - t₀ : ℤ) : ℝ) / 2) * Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.isUniformlyExponentiallyStableDTLTV_of_lyapunov hn A P η ρ hη hρ hPs hPb ν hν hdec

namespace DtalternatingEx

/-- Helper (l11:ex:dtalternating): a `1 × 1` matrix is `[M₀₀]`. -/
lemma fin_one_eq_entry (M : Matrix (Fin 1) (Fin 1) ℝ) : M = !![M 0 0] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (l11:ex:dtalternating): the entry of `Φ(t + 1, t₀) = a(t)Φ(t, t₀)` for a scalar
system. -/
lemma dtSTM_fin_one_succ (a : ℤ → ℝ) {t₀ t : ℤ} (ht : t₀ ≤ t) :
    dtSTM (fun s => !![a s]) (t + 1) t₀ 0 0 = a t * dtSTM (fun s => !![a s]) t t₀ 0 0 := by
  rw [dtSTM_succ _ ht, Matrix.mul_apply, Fin.sum_univ_one]
  rfl

/-- Helper (l11:ex:dtalternating): `xᵀ[c]x = c xᵀx`. -/
lemma dotProduct_fin_one_mulVec (c : ℝ) (x : Fin 1 → ℝ) : x ⬝ᵥ (!![c] *ᵥ x) = c * (x ⬝ᵥ x) := by
  rw [mulVec_fin_one_mat, dotProduct_smul, smul_eq_mul]

/-- Helper (l11:ex:dtalternating): `0 ≤ xᵀx` on `Fin 1`. -/
lemma dotProduct_self_nonneg_fin_one (x : Fin 1 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  rw [dotProduct, Fin.sum_univ_one]; exact mul_self_nonneg _

/-- Helper (l11:ex:dtalternating): `√(xᵀx) = |x₀|` on `Fin 1`. -/
lemma sqrt_dotProduct_fin_one' (x : Fin 1 → ℝ) : Real.sqrt (x ⬝ᵥ x) = |x 0| := by
  rw [dotProduct, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]

/-- Helper (l11:ex:dtalternating): the quadratic form of `[a]ᵀ[p₁][a] - [p]`. -/
lemma dtLyap_fin_one (a p₁ p : ℝ) (x : Fin 1 → ℝ) :
    x ⬝ᵥ ((!![a]ᵀ * !![p₁] * !![a] - !![p]) *ᵥ x) = (a ^ 2 * p₁ - p) * (x ⬝ᵥ x) := by
  have hM : !![a]ᵀ * !![p₁] * !![a] - !![p] = !![a ^ 2 * p₁ - p] := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    ring
  rw [hM, dotProduct_fin_one_mulVec]

end DtalternatingEx

open DtalternatingEx in
/-- `l11:ex:dtalternating` `x(t + 1) = a(t)x(t)`, `a(t) = 2` for even `t`, `1/4` for odd `t`: at
even instants the frozen eigenvalue is `2 > 1`, but over two consecutive steps the state is
multiplied by `2·(1/4) = 1/2`, so `|Φ(t, t₀)| ≤ 2√2(1/√2)^{t - t₀}`: uniformly exponentially
stable. With `P(t) = 8` (even), `1` (odd), `η = 1`, `ρ = 8`: `a(t)²P(t + 1) - P(t) = -4` (even),
`-1/2` (odd), and l11:thm:dtlyapunov (ii) with `ν = 1/2` gives
`|x(t)| ≤ 2√2(15/16)^{(t - t₀)/2}|x(t₀)|`. Replacing `1/4` by `1/2` gives the two-step product `1`:
uniformly stable, by (i) with `P = 4, 1`, and not asymptotically stable.
DECISION: scalar systems on `Fin 1`; "not asymptotically stable" (no discrete-time definition in the
chapter) is: `Φ(t, t₀) ↛ 0` as `t → ∞` for every `t₀ ≥ 0` (the criterion of l11:thm:ues); solutions
from `t₀ ≥ 0`. -/
theorem dtalternating_example :
    let a : ℤ → ℝ := fun t => if Even t then 2 else 1 / 4
    let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![a t]
    let p : ℤ → ℝ := fun t => if Even t then 8 else 1
    let b : ℤ → ℝ := fun t => if Even t then 2 else 1 / 2
    let B : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![b t]
    let q : ℤ → ℝ := fun t => if Even t then 4 else 1
    (∀ t : ℤ, Even t → a t = 2 ∧ (1 : ℝ) < 2) ∧
    (∀ t : ℤ, a (t + 1) * a t = 1 / 2) ∧
    (∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t →
      |dtSTM A t t₀ 0 0| ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt 2) ^ (t - t₀)) ∧
    IsUniformlyExponentiallyStableDTLTV A ∧
    (∀ t : ℤ, 1 ≤ p t ∧ p t ≤ 8) ∧
    (∀ t : ℤ, Even t → a t ^ 2 * p (t + 1) - p t = -4) ∧
    (∀ t : ℤ, ¬ Even t → a t ^ 2 * p (t + 1) - p t = -1 / 2) ∧
    (∀ (t₀ : ℤ) (x : ℤ → Fin 1 → ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) →
      ∀ t, t₀ ≤ t →
        |x t 0| ≤ 2 * Real.sqrt 2 * (15 / 16 : ℝ) ^ (((t - t₀ : ℤ) : ℝ) / 2) * |x t₀ 0|) ∧
    Real.sqrt (8 / 1) = 2 * Real.sqrt 2 ∧ (1 : ℝ) - (1 / 2) / 8 = 15 / 16 ∧
    (∀ t : ℤ, b (t + 1) * b t = 1) ∧
    (∀ t : ℤ, 1 ≤ q t ∧ q t ≤ 4) ∧ (∀ t : ℤ, b t ^ 2 * q (t + 1) - q t ≤ 0) ∧
    IsUniformlyStableDTLTV B ∧
    ∀ t₀ : ℤ, 0 ≤ t₀ → ¬ Tendsto (fun t => dtSTM B t t₀) atTop (𝓝 0) := by
  intro a A p b B q
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hss : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  -- the entry bound for `A`, through the invariant `|Φ(t, t₀)| ≤ c(t) r^{t - t₀}`
  have hentA : ∀ t₀ t : ℤ, t₀ ≤ t →
      |dtSTM A t t₀ 0 0| ≤
        (if Even t then 1 else 2 * Real.sqrt 2) * (1 / Real.sqrt 2) ^ (t - t₀) := by
    intro t₀
    refine int_induction_from ?_ fun t ht ih => ?_
    · rw [dtSTM_self, sub_self, zpow_zero]
      split_ifs <;> simp
      nlinarith
    · rw [dtSTM_fin_one_succ a ht, abs_mul, show t + 1 - t₀ = (t - t₀) + 1 by ring,
        zpow_add_one₀ hr0.ne']
      have hpow : 0 < (1 / Real.sqrt 2) ^ (t - t₀) := zpow_pos hr0 _
      have h1 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp
      by_cases he : Even t
      · have ho : ¬ Even (t + 1) := by simpa [Int.even_add_one] using he
        simp only [a, he, ho, ite_true, ite_false] at ih ⊢
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      · have ho : Even (t + 1) := by simpa [Int.even_add_one] using he
        simp only [a, he, ho, ite_true, ite_false] at ih ⊢
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        nlinarith
  have hboundA : ∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ ≤ t →
      |dtSTM A t t₀ 0 0| ≤ 2 * Real.sqrt 2 * (1 / Real.sqrt 2) ^ (t - t₀) := by
    intro t₀ t _ ht
    refine (hentA t₀ t ht).trans (mul_le_mul_of_nonneg_right ?_ (zpow_pos hr0 _).le)
    split_ifs <;> nlinarith
  have hnormA : ∀ t t₀ : ℤ, matNorm2 (dtSTM A t t₀) = |dtSTM A t t₀ 0 0| := by
    intro t t₀
    rw [fin_one_eq_entry (dtSTM A t t₀), matNorm2_fin_one]
    rfl
  have hues : IsUniformlyExponentiallyStableDTLTV A := by
    refine ⟨2 * Real.sqrt 2, 1 / Real.sqrt 2, by nlinarith, hr0, ?_, fun t₀ t ht₀ ht => ?_⟩
    · rw [div_lt_one hs2]
      nlinarith
    · rw [hnormA]; exact hboundA t₀ t ht₀ ht
  have hpb : ∀ t : ℤ, 1 ≤ p t ∧ p t ≤ 8 := by
    intro t; simp only [p]; split_ifs <;> norm_num
  have hpe : ∀ t : ℤ, Even t → a t ^ 2 * p (t + 1) - p t = -4 := by
    intro t he
    have ho : ¬ Even (t + 1) := by simpa [Int.even_add_one] using he
    simp only [a, p, he, ho, ite_true, ite_false]; norm_num
  have hpo : ∀ t : ℤ, ¬ Even t → a t ^ 2 * p (t + 1) - p t = -1 / 2 := by
    intro t he
    have ho : Even (t + 1) := by simpa [Int.even_add_one] using he
    simp only [a, p, he, ho, ite_true, ite_false]; norm_num
  have h8 : Real.sqrt (8 / 1) = 2 * Real.sqrt 2 := by
    rw [div_one, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hlyapA := isUniformlyExponentiallyStableDTLTV_of_lyapunov one_pos A
    (fun t => !![p t]) 1 8 one_pos (by norm_num)
    (fun t _ => by ext i j; fin_cases i; fin_cases j; rfl)
    (fun t _ x => by
      rw [dotProduct_fin_one_mulVec]
      have := dotProduct_self_nonneg_fin_one x
      exact ⟨mul_le_mul_of_nonneg_right (hpb t).1 this,
        mul_le_mul_of_nonneg_right (hpb t).2 this⟩)
    (1 / 2) (by norm_num)
    (fun t _ x => by
      rw [dtLyap_fin_one]
      have := dotProduct_self_nonneg_fin_one x
      by_cases he : Even t
      · rw [hpe t he]; nlinarith
      · rw [hpo t he]; nlinarith)
  have hsolA : ∀ (t₀ : ℤ) (x : ℤ → Fin 1 → ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t) →
      ∀ t, t₀ ≤ t →
        |x t 0| ≤ 2 * Real.sqrt 2 * (15 / 16 : ℝ) ^ (((t - t₀ : ℤ) : ℝ) / 2) * |x t₀ 0| := by
    intro t₀ x ht₀ hx t ht
    have h := hlyapA.2.2 t₀ x ht₀ hx t ht
    rw [sqrt_dotProduct_fin_one', sqrt_dotProduct_fin_one', h8,
      show (1 : ℝ) - 1 / 2 / 8 = 15 / 16 by norm_num] at h
    exact h
  -- the system `B`
  have hbb : ∀ t : ℤ, b (t + 1) * b t = 1 := by
    intro t
    by_cases he : Even t
    · have ho : ¬ Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [b, he, ho, ite_true, ite_false]; norm_num
    · have ho : Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [b, he, ho, ite_true, ite_false]; norm_num
  have hqb : ∀ t : ℤ, 1 ≤ q t ∧ q t ≤ 4 := by
    intro t; simp only [q]; split_ifs <;> norm_num
  have hqd : ∀ t : ℤ, b t ^ 2 * q (t + 1) - q t ≤ 0 := by
    intro t
    by_cases he : Even t
    · have ho : ¬ Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [b, q, he, ho, ite_true, ite_false]; norm_num
    · have ho : Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [b, q, he, ho, ite_true, ite_false]; norm_num
  have hus : IsUniformlyStableDTLTV B := (isUniformlyStableDTLTV_of_lyapunov B (fun t => !![q t])
    1 4 one_pos (by norm_num) (fun t _ => by ext i j; fin_cases i; fin_cases j; rfl)
    (fun t _ x => by
      rw [dotProduct_fin_one_mulVec]
      have := dotProduct_self_nonneg_fin_one x
      exact ⟨mul_le_mul_of_nonneg_right (hqb t).1 this,
        mul_le_mul_of_nonneg_right (hqb t).2 this⟩)
    (fun t _ x => by
      rw [dtLyap_fin_one]
      exact mul_nonpos_of_nonpos_of_nonneg (hqd t) (dotProduct_self_nonneg_fin_one x))).1
  -- the entry of `Φ_B(t, t₀)` stays `≥ 1/2`: `Φ_B(t, t₀) c(t) = c(t₀)`, `c = 1` (even), `1/2` (odd)
  have hentB : ∀ t₀ t : ℤ, t₀ ≤ t → dtSTM B t t₀ 0 0 * (if Even t then 1 else 1 / 2) =
      (if Even t₀ then 1 else 1 / 2 : ℝ) := by
    intro t₀
    refine int_induction_from (by rw [dtSTM_self]; simp) fun t ht ih => ?_
    rw [dtSTM_fin_one_succ b ht]
    by_cases he : Even t
    · have ho : ¬ Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [b, he, ho, ite_true, ite_false] at ih ⊢
      linarith
    · have ho : Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [b, he, ho, ite_true, ite_false] at ih ⊢
      linarith
  have hgeB : ∀ t₀ t : ℤ, t₀ ≤ t → 1 / 2 ≤ dtSTM B t t₀ 0 0 := by
    intro t₀ t ht
    have h := hentB t₀ t ht
    split_ifs at h <;> linarith
  refine ⟨fun t he => ⟨by simp only [a, he, ite_true], by norm_num⟩, fun t => ?_, hboundA, hues,
    hpb, hpe, hpo, hsolA, h8, by norm_num, hbb, hqb, hqd, hus, fun t₀ _ h => ?_⟩
  · by_cases he : Even t
    · have ho : ¬ Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [a, he, ho, ite_true, ite_false]; norm_num
    · have ho : Even (t + 1) := by simpa [Int.even_add_one] using he
      simp only [a, he, ho, ite_true, ite_false]; norm_num
  · have h00 : Tendsto (fun t => dtSTM B t t₀ 0 0) atTop (𝓝 0) :=
      by simpa using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h 0) 0
    obtain ⟨t, ht1, ht2⟩ := ((h00.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (eventually_ge_atTop t₀)).exists
    linarith [hgeB t₀ t ht2]

end LinearSystemsBook.Ch11

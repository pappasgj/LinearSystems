/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# The matrix exponential

The matrix exponential e^{At} and its basic properties.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`, `Ch14.lean`, `Ch15.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `e^{At}`. -/
noncomputable def expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A)

/-- Helper (no book label): the continuous linear map `M ↦ xᵀ M C`. -/
noncomputable def vecMulCLM {l : ℕ} (x : Fin n → ℝ) (C : Matrix (Fin n) (Fin l) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin l → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => x ᵥ* (M * C)
      map_add' := fun M N => by simp [Matrix.add_mul, Matrix.vecMul_add]
      map_smul' := fun c M => by simp [Matrix.smul_mul, Matrix.vecMul_smul] }

/-- Helper: The continuous linear map `X ↦ Xᵀ`. -/
noncomputable def transposeCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap

/-- Helper: The continuous linear map `X ↦ X i j`. -/
noncomputable def entryCLM (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Helper (no book label): `t ↦ e^{At}` is continuous. -/
lemma continuous_expm (A : Matrix (Fin n) (Fin n) ℝ) : Continuous (expm A) := by
  unfold expm
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

/-- Helper: `e^{A·0} = I`. -/
lemma expm_zero (A : Matrix (Fin n) (Fin n) ℝ) : expm A 0 = 1 := by
  simp [expm]

/-- Helper: `d/dt e^{At} = e^{At} A`. -/
lemma hasDerivAt_expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (expm A) (expm A t * A) t := by
  unfold expm
  exact hasDerivAt_exp_smul_const A t

/-- Helper. -/
lemma vecMulCLM_apply {l : ℕ} (x : Fin n → ℝ) (C : Matrix (Fin n) (Fin l) ℝ) (M) :
    vecMulCLM x C M = x ᵥ* (M * C) := rfl

/-- Helper (continuous_conj). -/
lemma continuous_conj (A Y : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun t => expm A t * Y * (expm A t)ᵀ :=
  ((continuous_expm A).matrix_mul continuous_const).matrix_mul (continuous_expm A).matrix_transpose

/-- Helper (hasDerivAt_conj). -/
lemma hasDerivAt_conj (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s => expm A s * Y * (expm A s)ᵀ)
      (expm A t * (A * Y + Y * Aᵀ) * (expm A t)ᵀ) t := by
  have hE := hasDerivAt_expm A t
  have hET : HasDerivAt (fun s => (expm A s)ᵀ) ((expm A t * A)ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t hE
  have := (hE.mul_const Y).mul hET
  convert this using 1
  all_goals first
    | rfl
    | (rw [transpose_mul, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc])

/-- Helper (expm_commute). -/
lemma expm_commute (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : A * expm A t = expm A t * A := by
  unfold expm
  exact ((Commute.refl A).smul_right t).exp_right

/-- Helper: `τ ↦ e^{A(T-τ)}B` is continuous. -/
lemma continuous_expm_shift_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) : Continuous fun τ => expm A (T - τ) * B :=
  ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mul continuous_const

/-- Helper: `e^{A(s+t)} = e^{As}e^{At}`. -/
lemma expm_add (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    expm A (s + t) = expm A s * expm A t := by
  unfold expm
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left s |>.smul_right t)

/-- Helper: `e^{At}e^{-At} = I`. -/
lemma expm_mul_expm_neg (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expm A t * expm A (-t) = 1 := by
  rw [← expm_add, add_neg_cancel, expm_zero]

/-- Helper: `e^{(P⁻¹AP)t} = P⁻¹e^{At}P`. -/
lemma expm_similarity (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t : ℝ) :
    expm (P⁻¹ * A * P) t = P⁻¹ * expm A t * P := by
  unfold expm
  rw [show t • (P⁻¹ * A * P) = P⁻¹ * (t • A) * P by simp]
  exact Matrix.exp_conj' P (t • A) ((Matrix.isUnit_iff_isUnit_det P).mpr hP)

/-- Helper (no book label): `(e^{At})ᵀ = e^{Aᵀt}`. -/
lemma expm_transpose (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : (expm A t)ᵀ = expm Aᵀ t := by
  rw [expm, expm, ← Matrix.exp_transpose, transpose_smul]

/-- Helper (no book label): `Ce^{At}x`, read as a row vector, is `xᵀe^{Aᵀt}Cᵀ`. -/
lemma vecMul_expm_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (t : ℝ) (x : Fin n → ℝ) : x ᵥ* (expm Aᵀ t * Cᵀ) = C *ᵥ (expm A t *ᵥ x) := by
  rw [← expm_transpose, ← transpose_mul, vecMul_transpose, mulVec_mulVec]

/-- Helper (no book label): `e^{As}` is injective. -/
lemma expm_mulVec_injective (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) {x x' : Fin n → ℝ}
    (h : expm A s *ᵥ x = expm A s *ᵥ x') : x = x' := by
  have h1 := congrArg (expm A (-s) *ᵥ ·) h
  have h2 := expm_mul_expm_neg A (-s)
  rw [neg_neg] at h2
  simpa [mulVec_mulVec, h2] using h1

/-- Helper (no book label, l15:thm:io): if `CAʲB = C'A'ʲB'` for every `j`, then
`Ce^{At}B = C'e^{A't}B'` for every `t` (term by term in the exponential series). -/
lemma mul_expm_mul_eq_of_mul_pow_mul_eq {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k) ℝ) (h : ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B') (t : ℝ) :
    C * expm A t * B = C' * expm A' t * B' := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin p) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => C * M * B
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  let L' : Matrix (Fin k) (Fin k) ℝ →L[ℝ] Matrix (Fin p) (Fin m) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => C' * M * B'
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL L
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A')).mapL L'
  have heq : (fun j : ℕ => L ((j.factorial⁻¹ : ℝ) • (t • A) ^ j)) =
      fun j : ℕ => L' ((j.factorial⁻¹ : ℝ) • (t • A') ^ j) := by
    funext j
    change C * ((j.factorial⁻¹ : ℝ) • (t • A) ^ j) * B =
      C' * ((j.factorial⁻¹ : ℝ) • (t • A') ^ j) * B'
    simp only [smul_pow, Matrix.mul_smul, Matrix.smul_mul, h j]
  rw [heq] at h1
  exact h1.unique h2

/-- Dictionary entry `matSin` (book l06:def:expm; module `Foundations/MatrixExp`): the matrix
sine `sin A = ∑_{k=0}^∞ (-1)^k A^{2k+1}/(2k+1)!`. -/
noncomputable def matSin {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 :=
  ∑' k : ℕ, ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1)

/-- Dictionary entry `matCos` (book l06:def:expm; module `Foundations/MatrixExp`): the matrix
cosine `cos A = ∑_{k=0}^∞ (-1)^k A^{2k}/(2k)!`. -/
noncomputable def matCos {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    Matrix (Fin n) (Fin n) 𝕂 :=
  ∑' k : ℕ, ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k)

/-- `l06:def:expm` (part: e^{At}) For real `A`, `e^{At} = ∑ Aᵏtᵏ/k!` is the approved `expm A t`. -/
theorem expm_series (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expm A t = NormedSpace.exp (t • A) ∧
    HasSum (fun k => (t ^ k / k.factorial) • A ^ k) (expm A t) := by
  refine ⟨rfl, ?_⟩
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have e : (fun k : ℕ => (t ^ k / k.factorial) • A ^ k) =
      fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • A) ^ k := by
    funext k
    rw [smul_pow, smul_smul, div_eq_inv_mul]
  rw [e]
  exact h

/-- `l06:pro:expderivative` `t ↦ e^{At}` is differentiable on `ℝ`,
`d/dt e^{At} = Ae^{At} = e^{At}A`, `e^{A·0} = I`; so `x(t) = e^{At}x₀` satisfies `ẋ = Ax`,
`x(0) = x₀`. -/
theorem expm_deriv (A : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (expm A) ∧ (∀ t, HasDerivAt (expm A) (A * expm A t) t) ∧
    (∀ t, A * expm A t = expm A t * A) ∧ expm A 0 = 1 ∧
    ∀ x₀ : Fin n → ℝ, (∀ t, HasDerivAt (fun s => expm A s *ᵥ x₀) (A *ᵥ (expm A t *ᵥ x₀)) t) ∧
      expm A 0 *ᵥ x₀ = x₀ := by
  refine ⟨fun t => (hasDerivAt_expm A t).differentiableAt,
    fun t => expm_commute A t ▸ hasDerivAt_expm A t, expm_commute A, expm_zero A,
    fun x₀ => ⟨fun t => ?_, by rw [expm_zero, one_mulVec]⟩⟩
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ x₀
        map_add' := fun M N => add_mulVec M N x₀
        map_smul' := fun c M => smul_mulVec c M x₀ }
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm A t)
  rw [mulVec_mulVec, expm_commute]
  exact h

/-- `l06:thm:diag` (part: e^{At}) In particular `e^{At} = M diag(e^{λᵢt}) M⁻¹` for every `t`. -/
theorem exp_diag {𝕂 : Type*} [RCLike 𝕂] (A M : Matrix (Fin n) (Fin n) 𝕂) (d : Fin n → 𝕂)
    (hM : IsUnit M.det) (hA : A = M * diagonal d * M⁻¹) (t : ℝ) :
    NormedSpace.exp ((t : 𝕂) • A) =
      M * diagonal (fun i => NormedSpace.exp ((t : 𝕂) * d i)) * M⁻¹ := by
  rw [hA, show (t : 𝕂) • (M * diagonal d * M⁻¹) = M * diagonal (fun i => (t : 𝕂) * d i) * M⁻¹ by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]; rfl,
    Matrix.exp_conj M _ ((Matrix.isUnit_iff_isUnit_det M).mpr hM), Matrix.exp_diagonal,
    Pi.exp_def]

end LinearSystems

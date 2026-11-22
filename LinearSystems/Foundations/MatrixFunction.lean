/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.JordanForm
import LinearSystems.Foundations.SVD

/-!
# MatrixFunction

Functions of a matrix defined by power series, such as e^{A}, sin A and log A, and when they
converge.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 06 statements (`LinearSystemsBook/Ch06.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `matPartialSum` (book l06:def:function; module
`Foundations/MatrixFunction`): the partial sum `p_N(A) = ∑_{k=0}^{N} c_k A^k` of the power series
with coefficients `c`. -/
def matPartialSum {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (A : Matrix ι ι 𝕂) (N : ℕ) : Matrix ι ι 𝕂 :=
  ∑ k ∈ Finset.range (N + 1), c k • A ^ k

/-- Dictionary entry `IsMatFunDefined` (book l06:def:function; module
`Foundations/MatrixFunction`): "`f(A)` is defined": the partial sums `p_N(A)` converge entrywise
(the product topology on matrices) as `N → ∞`. -/
def IsMatFunDefined {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (A : Matrix ι ι 𝕂) : Prop :=
  ∃ F, Tendsto (matPartialSum c A) atTop (𝓝 F)

/-- Dictionary entry `matFun` (book l06:def:function; module `Foundations/MatrixFunction`):
`f(A) = lim_{N → ∞} p_N(A) = ∑_{k=0}^∞ c_k A^k`. A junk value unless `IsMatFunDefined c A`. -/
noncomputable def matFun {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (A : Matrix ι ι 𝕂) : Matrix ι ι 𝕂 :=
  limUnder atTop (matPartialSum c A)

/-- Dictionary entry `powRadius` (book l06:def:function; module `Foundations/MatrixFunction`):
the radius of convergence `r ∈ [0, ∞]` of the scalar power series `∑ c_k x^k` (Mathlib's radius of
the formal series with coefficients `c`). -/
noncomputable def powRadius {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) : ENNReal :=
  (FormalMultilinearSeries.ofScalars 𝕂 c).radius

/-- Dictionary entry `powSeriesFun` (book l06:def:function; module
`Foundations/MatrixFunction`): the scalar function `f(x) = ∑_{k=0}^∞ c_k x^k`. A junk value (`0`)
where the series is not summable, so use it only for `‖x‖ < powRadius c`. -/
noncomputable def powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (x : 𝕂) : 𝕂 :=
  ∑' k, c k * x ^ k

/-- `l06:def:polymatrix` `p(A) = c₀I + c₁A + ⋯ + c_dA^d ∈ ℂ^{n×n}` for a real `A` and complex
coefficients; it is real when the coefficients are real.
DECISION: `p(A)` is `Polynomial.aeval`; "real" is: the complex evaluation is `toℂ` of the real
one. -/
theorem polymatrix_spec (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ q : Polynomial ℂ, Polynomial.aeval (toℂ A) q =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • toℂ A ^ i) ∧
    ∀ q : Polynomial ℝ,
      Polynomial.aeval A q = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • A ^ i ∧
      Polynomial.aeval (toℂ A) (q.map (algebraMap ℝ ℂ)) = toℂ (Polynomial.aeval A q) := by
  refine ⟨fun q => Polynomial.aeval_eq_sum_range _, fun q => ⟨Polynomial.aeval_eq_sum_range _, ?_⟩⟩
  rw [Polynomial.aeval_map_algebraMap]
  exact Polynomial.aeval_algHom_apply (Algebra.ofId ℝ ℂ).mapMatrix A q

/-- Helper (no book label, l06:pro:fprops): for upper triangular `A`, `Aᵏ` is upper triangular. -/
theorem upper_triangular_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι R} (hA : ∀ i j : ι, j < i → A i j = 0) (k : ℕ) :
    (∀ i j : ι, j < i → (A ^ k) i j = 0) ∧ ∀ i, (A ^ k) i i = A i i ^ k := by
  have hT : A.BlockTriangular id := fun i j h => hA i j h
  refine ⟨fun i j h => hT.pow k h, fun i => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hT.pow k h, zero_mul]
      · rw [hA l i h, mul_zero]
    · simp

/-- Helper (no book label, l06:pro:polyalgebra, l06:pro:fprops): a linear combination of powers
of an upper triangular `A` is upper triangular with diagonal `∑ aₖ aᵢᵢᵏ`. -/
theorem upper_triangular_sum_smul_pow {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι]
    {A : Matrix ι ι R} (hA : ∀ i j : ι, j < i → A i j = 0) (s : Finset ℕ) (a : ℕ → R) :
    (∀ i j : ι, j < i → (∑ k ∈ s, a k • A ^ k) i j = 0) ∧
    ∀ i, (∑ k ∈ s, a k • A ^ k) i i = ∑ k ∈ s, a k * A i i ^ k := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · simp [Matrix.sum_apply, (upper_triangular_pow hA _).1 i j h]
  · simp [Matrix.sum_apply, (upper_triangular_pow hA _).2 i]

/-- `l06:pro:polyalgebra` `(p + q)(A) = p(A) + q(A)`, `(pq)(A) = p(A)q(A) = q(A)p(A)`; `p(A)`
commutes with `A` and `q(A)`; `p(Aᵀ) = p(A)ᵀ`; for upper triangular `A`, `p(A)` is upper
triangular with diagonal `p(aᵢᵢ)`.
DECISION: real coefficients (the book's `A` is real). -/
theorem poly_algebra (A : Matrix (Fin n) (Fin n) ℝ) (q r : Polynomial ℝ) :
    Polynomial.aeval A (q + r) = Polynomial.aeval A q + Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A q * Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval A q * A = A * Polynomial.aeval A q ∧
    Polynomial.aeval A q * Polynomial.aeval A r = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval Aᵀ q = (Polynomial.aeval A q)ᵀ ∧
    ((∀ i j : Fin n, j < i → A i j = 0) →
      (∀ i j : Fin n, j < i → (Polynomial.aeval A q) i j = 0) ∧
      ∀ i, (Polynomial.aeval A q) i i = q.eval (A i i)) := by
  have hqr := ((Commute.all q r).map (Polynomial.aeval A)).eq
  refine ⟨map_add _ _ _, map_mul _ _ _, by rw [map_mul, hqr], ?_, hqr, ?_, fun hU => ?_⟩
  · simpa using ((Commute.all q Polynomial.X).map (Polynomial.aeval A)).eq
  · simp [Polynomial.aeval_eq_sum_range, transpose_sum, transpose_pow]
  · rw [Polynomial.aeval_eq_sum_range]
    refine ⟨(upper_triangular_sum_smul_pow hU _ _).1, fun i => ?_⟩
    rw [(upper_triangular_sum_smul_pow hU _ _).2 i, Polynomial.eval_eq_sum_range]

/-- Helper (no book label, l06:def:function): matrix convergence is entrywise convergence. -/
theorem matrix_tendsto_iff_tendsto_apply {𝕂 ι : Type*} [RCLike 𝕂] {F : ℕ → Matrix ι ι 𝕂}
    {L : Matrix ι ι 𝕂} :
    Tendsto F atTop (𝓝 L) ↔ ∀ i j, Tendsto (fun N => F N i j) atTop (𝓝 (L i j)) := by
  exact tendsto_pi_nhds.trans (forall_congr' fun i => tendsto_pi_nhds)

/-- Helper (no book label, l06:def:function): if `f(A)` is defined, the partial sums converge to
`matFun c A`. -/
theorem tendsto_matPartialSum_matFun {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] {c : ℕ →
    𝕂}
    {A : Matrix ι ι 𝕂} (hA : IsMatFunDefined c A) :
    Tendsto (matPartialSum c A) atTop (𝓝 (matFun c A)) :=
  tendsto_nhds_limUnder hA

/-- `l06:def:function` For `f(x) = ∑ cₖxᵏ` with radius `r > 0` and `A` real or complex, `f(A)` is
defined if the partial sums `p_N(A) = ∑_{k≤N} cₖAᵏ` converge entrywise, and then
`f(A) = lim p_N(A)`; the coefficients are `cₖ = f^{(k)}(0)/k!`.
DECISION: scalars `𝕂 = ℝ` or `ℂ` (`RCLike`); `f` is its coefficient sequence. -/
theorem function_spec {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (hr : 0 < powRadius c)
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    (∀ N, matPartialSum c A N = ∑ k ∈ Finset.range (N + 1), c k • A ^ k) ∧
    (IsMatFunDefined c A ↔ ∃ F : Matrix (Fin n) (Fin n) 𝕂,
      ∀ i j, Tendsto (fun N => matPartialSum c A N i j) atTop (𝓝 (F i j))) ∧
    (IsMatFunDefined c A → Tendsto (matPartialSum c A) atTop (𝓝 (matFun c A))) ∧
    ∀ k, c k = iteratedDeriv k (powSeriesFun c) 0 / (k.factorial : 𝕂) := by
  refine ⟨fun _ => rfl, exists_congr fun _ => matrix_tendsto_iff_tendsto_apply,
      tendsto_matPartialSum_matFun, ?_⟩
  have hp := (FormalMultilinearSeries.ofScalars 𝕂 c).hasFPowerSeriesOnBall hr
  have hsum : (FormalMultilinearSeries.ofScalars 𝕂 c).sum = powSeriesFun c := by
    funext x
    simp [FormalMultilinearSeries.sum, powSeriesFun, mul_comm]
  rw [hsum] at hp
  have h2 := hp.analyticAt.hasFPowerSeriesAt
  have h3 := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries h2
  have h4 := FormalMultilinearSeries.ofScalars_series_injective 𝕂 𝕂 h3
  exact fun k => congrFun h4 k

/-- Helper (no book label, l06:def:function): a limit of the partial sums is `f(A)`. -/
theorem matFun_eq_of_tendsto {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] {c : ℕ → 𝕂}
    {A F : Matrix ι ι 𝕂} (h : Tendsto (matPartialSum c A) atTop (𝓝 F)) :
    IsMatFunDefined c A ∧ matFun c A = F :=
  ⟨⟨F, h⟩, h.limUnder_eq⟩

/-- Helper (no book label, l06:thm:similar): a continuous map carrying partial sums to partial
sums carries `f(A)` to `f(B)`. -/
theorem matFun_map_of_continuous {𝕂 𝕂' ι ι' : Type*} [RCLike 𝕂] [RCLike 𝕂'] [Fintype ι] [DecidableEq
    ι]
    [Fintype ι'] [DecidableEq ι'] {c : ℕ → 𝕂} {c' : ℕ → 𝕂'} {A : Matrix ι ι 𝕂}
    {B : Matrix ι' ι' 𝕂'} (f : Matrix ι ι 𝕂 → Matrix ι' ι' 𝕂') (hf : Continuous f)
    (h : ∀ N, f (matPartialSum c A N) = matPartialSum c' B N) (hA : IsMatFunDefined c A) :
    IsMatFunDefined c' B ∧ matFun c' B = f (matFun c A) := by
  apply matFun_eq_of_tendsto
  have := (hf.tendsto _).comp (tendsto_matPartialSum_matFun hA)
  exact this.congr fun N => h N

/-- Helper (no book label, l06:def:function): `toℂ` commutes with the partial sums. -/
theorem toℂ_matPartialSum (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    toℂ (matPartialSum c A N) = matPartialSum (fun k => (c k : ℂ)) (toℂ A) N := by
  have hpow : ∀ k, (A.map fun x : ℝ => (x : ℂ)) ^ k = (A ^ k).map fun x : ℝ => (x : ℂ) :=
    fun k => (map_pow (Complex.ofRealHom.mapMatrix (m := Fin n)) A k).symm
  ext i j
  simp [matPartialSum, hpow, Matrix.sum_apply, toℂ]

/-- `l06:def:function` (part: real and complex) For a real `A` and real coefficients `cₖ`, `f(A)` is
defined iff the same series is defined for `A` viewed as a complex matrix, and then the two agree:
`toℂ (f(A)) = f(toℂ A)`. So the statements for complex `A` cover real `A`. -/
theorem matFun_real_complex (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsMatFunDefined c A ↔ IsMatFunDefined (fun k => (c k : ℂ)) (toℂ A)) ∧
    (IsMatFunDefined c A → toℂ (matFun c A) = matFun (fun k => (c k : ℂ)) (toℂ A)) := by
  have hc : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => toℂ X :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have hc' : Continuous fun X : Matrix (Fin n) (Fin n) ℂ => X.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  have hre : ∀ N, (matPartialSum (fun k => (c k : ℂ)) (toℂ A) N).map Complex.re =
      matPartialSum c A N := fun N => by
    rw [← toℂ_matPartialSum]
    ext i j
    simp [toℂ]
  exact ⟨⟨fun h => (matFun_map_of_continuous _ hc (toℂ_matPartialSum c A) h).1,
    fun h => (matFun_map_of_continuous (fun X => X.map Complex.re) hc' hre h).1⟩,
    fun h => (matFun_map_of_continuous _ hc (toℂ_matPartialSum c A) h).2.symm⟩

/-- Helper (no book label, l06:pro:convergence): an entry is bounded by the Euclidean operator
norm. -/
theorem norm_apply_le_opNorm_toEuclideanCLM {𝕂 : Type*} [RCLike 𝕂] (B : Matrix (Fin n) (Fin n) 𝕂) (i
    j : Fin n) :
    ‖B i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) B‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := 𝕂) B).le_opNorm (EuclideanSpace.single j 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ i).trans h)
  rw [Matrix.ofLp_toEuclideanCLM]
  simp

/-- Helper (no book label, l06:pro:convergence): if `‖A‖₂ < r` (Euclidean operator norm), every
entry of `∑ cₖAᵏ` converges absolutely and `f(A)` is defined. -/
theorem isMatFunDefined_of_opNorm_lt_powRadius {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin
    n) (Fin n) 𝕂)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := 𝕂) A‖₊ : ENNReal) < powRadius c) :
    (∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖) ∧ IsMatFunDefined c A := by
  have hs := FormalMultilinearSeries.summable_norm_mul_pow
    (FormalMultilinearSeries.ofScalars 𝕂 c) hA
  simp only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] at hs
  have hb : ∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖ := by
    intro i j
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hs
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    gcongr
    rcases k with _ | k
    · rw [pow_zero, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    · calc ‖(A ^ (k + 1)) i j‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) (A ^ (k + 1))‖ :=
            norm_apply_le_opNorm_toEuclideanCLM _ i j
        _ = ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) A ^ (k + 1)‖ := by rw [map_pow]
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := 𝕂) A‖ ^ (k + 1) := norm_pow_le' _ k.succ_pos
  refine ⟨hb, of fun i j => ∑' k, (c k • A ^ k) i j, matrix_tendsto_iff_tendsto_apply.2 fun i j =>
      ?_⟩
  refine ((hb i j).of_norm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
    fun N => ?_
  simp [matPartialSum, Matrix.sum_apply]

/-- Helper (no book label, l06:pro:convergence): the Euclidean operator norm of a real matrix is
at most `matNorm2`. -/
theorem opNorm_toEuclideanCLM_le_matNorm2 (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ matNorm2 A := by
  have hnorm : ∀ y : Fin n → ℝ, ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ =
      Real.sqrt (y ⬝ᵥ y) := fun y => by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, sq]
  have hratio : ∀ y : Fin n → ℝ, Real.sqrt ((A *ᵥ y) ⬝ᵥ (A *ᵥ y)) / Real.sqrt (y ⬝ᵥ y) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := fun y => by
    rw [← hnorm, ← hnorm]
    have := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).ratio_le_opNorm (WithLp.toLp 2 y)
    simpa [Matrix.toEuclideanCLM_toLp] using this
  have hbdd : BddAbove (Set.range fun x : {x : Fin n → ℝ // x ≠ 0} =>
      Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) :=
    ⟨_, Set.forall_mem_range.2 fun x => hratio x.1⟩
  have hnn : 0 ≤ matNorm2 A :=
    Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  have hx' : WithLp.ofLp x ≠ 0 := fun h => hx (by simpa using congrArg (WithLp.toLp 2) h)
  have hle := le_ciSup hbdd ⟨WithLp.ofLp x, hx'⟩
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e1 : ‖x‖ = Real.sqrt (WithLp.ofLp x ⬝ᵥ WithLp.ofLp x) := by
    rw [← hnorm]
  have e2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ =
      Real.sqrt ((A *ᵥ WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x)) := by
    rw [← hnorm]; rfl
  rw [← e1, ← e2] at hle
  rw [div_le_iff₀ hpos] at hle
  exact hle

/-- `l06:pro:convergence` (part: real) If `‖A‖₂ < r`, every entry of `∑ cₖAᵏ` converges
absolutely, so `f(A)` is defined.
DECISION: real `A` and coefficients, `‖A‖₂` the approved `matNorm2`. -/
theorem convergence (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ENNReal.ofReal (matNorm2 A) < powRadius c) :
    (∀ i j, Summable fun k => |(c k • A ^ k) i j|) ∧ IsMatFunDefined c A := by
  have h : (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊ : ENNReal) < powRadius c := by
    refine lt_of_le_of_lt ?_ hA
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal (opNorm_toEuclideanCLM_le_matNorm2 A)
  simpa only [Real.norm_eq_abs] using isMatFunDefined_of_opNorm_lt_powRadius c A h

/-- `l06:pro:convergence` (part: complex) The same for a complex `A`, with `‖A‖₂` the operator norm
on `ℂⁿ` with the Euclidean norm (a real `A` with complex coefficients is `toℂ A`).
DECISION: `‖A‖₂` is `‖Matrix.toEuclideanCLM A‖`. -/
theorem convergence_complex (c : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖₊ : ENNReal) < powRadius c) :
    (∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖) ∧ IsMatFunDefined c A :=
  isMatFunDefined_of_opNorm_lt_powRadius c A hA

/-- Helper (no book label, l06:pro:convergence): coefficients bounded by `1/k!` give an infinite
radius. -/
theorem powRadius_eq_top_of_le_inv_factorial {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂)
    (h : ∀ k, ‖c k‖ ≤ ((k.factorial : ℝ))⁻¹) : powRadius c = ⊤ := by
  refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (Real.summable_pow_div_factorial r)
  rw [FormalMultilinearSeries.ofScalars_norm, div_eq_mul_inv, mul_comm]
  gcongr
  exact h k

/-- `l06:pro:convergence` (part: r = ∞) If `r = ∞`, as for `eˣ`, `sin x`, `cos x`, `f(A)` is defined
for every square `A`. -/
theorem convergence_entire {𝕂 : Type*} [RCLike 𝕂] :
    (∀ c : ℕ → 𝕂, powRadius c = ⊤ → ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) 𝕂),
      IsMatFunDefined c A) ∧
    powRadius (fun k : ℕ => ((k.factorial : 𝕂))⁻¹) = ⊤ ∧
    powRadius (fun k : ℕ => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) = ⊤ ∧
    powRadius (fun k : ℕ => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) = ⊤ := by
  refine ⟨fun c hc k A => (isMatFunDefined_of_opNorm_lt_powRadius c A (by rw [hc]; exact
      ENNReal.coe_lt_top)).2,
    ?_, powRadius_eq_top_of_le_inv_factorial _ fun k => ?_, powRadius_eq_top_of_le_inv_factorial _
        fun k => ?_⟩
  · unfold powRadius
    rw [← NormedSpace.expSeries_eq_ofScalars]
    exact NormedSpace.expSeries_radius_eq_top 𝕂 𝕂
  · split_ifs <;> simp [norm_div]
  · split_ifs <;> simp [norm_div]

/-- Helper (no book label, l06:def:expm): a sum of the series `∑ cₖAᵏ` is `f(A)`. -/
theorem matFun_eq_of_hasSum {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] {c : ℕ → 𝕂}
    {A F : Matrix ι ι 𝕂} (h : HasSum (fun k => c k • A ^ k) F) :
    IsMatFunDefined c A ∧ matFun c A = F :=
  matFun_eq_of_tendsto (h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- `l06:def:expm` `e^A = ∑ Aᵏ/k!`, `sin A = ∑ (-1)ᵏA^{2k+1}/(2k+1)!`, `cos A = ∑ (-1)ᵏA^{2k}/(2k)!`
for real or complex `A`; all three series converge, and they are `f(A)` for `f = exp, sin, cos`.
DECISION: `e^A` is Mathlib's `NormedSpace.exp A` (the approved `expm A t` is `exp (t • A)`). -/
theorem expm_spec {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    HasSum (fun k => ((k.factorial : 𝕂))⁻¹ • A ^ k) (NormedSpace.exp A) ∧
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1))
      (matSin A) ∧
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k)) (matCos A) ∧
    IsMatFunDefined (fun k => ((k.factorial : 𝕂))⁻¹) A ∧
    matFun (fun k => ((k.factorial : 𝕂))⁻¹) A = NormedSpace.exp A ∧
    IsMatFunDefined (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A ∧
    matFun (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A = matSin A ∧
    IsMatFunDefined (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A ∧
    matFun (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A = matCos A := by
  have hexp : HasSum (fun k => ((k.factorial : 𝕂))⁻¹ • A ^ k) (NormedSpace.exp A) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) A
  have hE := NormedSpace.norm_expSeries_summable' (𝕂 := 𝕂) A
  have hsin : HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1))
      (matSin A) := by
    refine (Summable.of_norm_bounded (hE.comp_injective
      (fun a b h => by simp only at h; omega : Function.Injective fun k : ℕ => 2 * k + 1))
      fun k => ?_).hasSum
    simp [norm_smul, norm_div]
  have hcos : HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k))
      (matCos A) := by
    refine (Summable.of_norm_bounded (hE.comp_injective
      (fun a b h => by simp only at h; omega : Function.Injective fun k : ℕ => 2 * k))
      fun k => ?_).hasSum
    simp [norm_smul, norm_div]
  have hsin' : HasSum (fun k => (if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) • A ^ k)
      (matSin A) := by
    have h := HasSum.even_add_odd
      (f := fun k => (if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) • A ^ k)
      (m := 0) (m' := matSin A) ?_ ?_
    · simpa using h
    · simp
    · convert hsin using 2 with k
      have hk : (2 * k + 1) / 2 = k := by omega
      simp [hk]
  have hcos' : HasSum (fun k => (if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) • A ^ k)
      (matCos A) := by
    have h := HasSum.even_add_odd
      (f := fun k => (if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) • A ^ k)
      (m := matCos A) (m' := 0) ?_ ?_
    · simpa using h
    · convert hcos using 2 with k
      have hk : 2 * k / 2 = k := by omega
      simp [hk]
    · simp
  obtain ⟨e1, e2⟩ := matFun_eq_of_hasSum hexp
  obtain ⟨s1, s2⟩ := matFun_eq_of_hasSum hsin'
  obtain ⟨c1, c2⟩ := matFun_eq_of_hasSum hcos'
  exact ⟨hexp, hsin, hcos, e1, e2, s1, s2, c1, c2⟩

/-- Helper (no book label, l06:pro:fprops): inside the disc of convergence the scalar series
converges to `powSeriesFun c x`. -/
theorem hasSum_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {x : 𝕂}
    (hx : (‖x‖₊ : ENNReal) < powRadius c) :
    HasSum (fun k => c k * x ^ k) (powSeriesFun c x) := by
  have h := FormalMultilinearSeries.summable_norm_mul_pow
    (FormalMultilinearSeries.ofScalars 𝕂 c) hx
  simp only [FormalMultilinearSeries.ofScalars_norm, coe_nnNorm] at h
  have h2 : Summable fun k => ‖c k * x ^ k‖ := by
    simpa only [norm_mul, norm_pow] using h
  exact h2.of_norm.hasSum

/-- Helper (no book label, l06:pro:fprops): the scalar partial sums `∑_{k ≤ N} cₖxᵏ` converge to
`powSeriesFun c x` inside the disc of convergence. -/
theorem tendsto_partialSum_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {x : 𝕂}
    (hx : (‖x‖₊ : ENNReal) < powRadius c) :
    Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), c k * x ^ k) atTop
      (𝓝 (powSeriesFun c x)) :=
  (hasSum_powSeriesFun c hx).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- `l06:pro:fprops` If `f(A)` is defined: (i) `f(A)` commutes with `A` and with every defined
`g(A)`; (ii) `f(Aᵀ) = f(A)ᵀ`; (iii) `Ax = λx`, `x ≠ 0`, `|λ| < r` give `f(A)x = f(λ)x`;
(iv) for upper triangular `A` with each `|aᵢᵢ| < r`, `f(A)` is upper triangular with diagonal
`f(aᵢᵢ)`.
DECISION: `𝕂 = ℝ` or `ℂ` (complex eigenvalues of a real `A` via `toℂ A`); (ii) includes that
`f(Aᵀ)` is defined. -/
theorem fprops {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin n) (Fin n) 𝕂)
    (hA : IsMatFunDefined c A) :
    matFun c A * A = A * matFun c A ∧
    (∀ d : ℕ → 𝕂, IsMatFunDefined d A → matFun c A * matFun d A = matFun d A * matFun c A) ∧
    IsMatFunDefined c Aᵀ ∧ matFun c Aᵀ = (matFun c A)ᵀ ∧
    (∀ (x : Fin n → 𝕂) (μ : 𝕂), x ≠ 0 → A *ᵥ x = μ • x → (‖μ‖₊ : ENNReal) < powRadius c →
      matFun c A *ᵥ x = powSeriesFun c μ • x) ∧
    ((∀ i j : Fin n, j < i → A i j = 0) → (∀ i, (‖A i i‖₊ : ENNReal) < powRadius c) →
      (∀ i j : Fin n, j < i → matFun c A i j = 0) ∧
      ∀ i, matFun c A i i = powSeriesFun c (A i i)) := by
  have hT := tendsto_matPartialSum_matFun hA
  have hcomm : ∀ (d : ℕ → 𝕂) N M, Commute (matPartialSum c A N) (matPartialSum d A M) :=
    fun d N M => Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
      ((Commute.pow_pow_self A k l).smul_left _).smul_right _
  have hcommA : ∀ N, Commute (matPartialSum c A N) A := fun N =>
    Commute.sum_left _ _ _ fun k _ => (Commute.pow_left (Commute.refl A) k).smul_left _
  have htr : ∀ N, (matPartialSum c A N)ᵀ = matPartialSum c Aᵀ N := fun N => by
    simp [matPartialSum, transpose_sum, transpose_pow]
  have htr' := matFun_map_of_continuous transpose continuous_id.matrix_transpose htr hA
  refine ⟨?_, ?_, htr'.1, htr'.2, ?_, ?_⟩
  · exact tendsto_nhds_unique (hT.mul_const A)
      ((hT.const_mul A).congr fun N => (hcommA N).eq.symm)
  · intro d hd
    have hTd := tendsto_matPartialSum_matFun hd
    have h1 : ∀ M, matFun c A * matPartialSum d A M = matPartialSum d A M * matFun c A :=
      fun M => tendsto_nhds_unique (hT.mul_const _)
        ((hT.const_mul _).congr fun N => (hcomm d N M).eq.symm)
    exact tendsto_nhds_unique (hTd.const_mul _) ((hTd.mul_const _).congr fun M => (h1 M).symm)
  · intro x μ _ hx hμ
    have hpow : ∀ k, A ^ k *ᵥ x = μ ^ k • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mulVec_mulVec, hx, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
    have hN : ∀ N, matPartialSum c A N *ᵥ x = (∑ k ∈ Finset.range (N + 1), c k * μ ^ k) • x := by
      intro N
      simp [matPartialSum, sum_mulVec, smul_mulVec, hpow, Finset.sum_smul, smul_smul]
    have h1 : Tendsto (fun N => matPartialSum c A N *ᵥ x) atTop (𝓝 (matFun c A *ᵥ x)) :=
      ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp hT
    exact tendsto_nhds_unique h1
      (((tendsto_partialSum_powSeriesFun c hμ).smul_const x).congr fun N => (hN N).symm)
  · intro hU hd
    have hE := matrix_tendsto_iff_tendsto_apply.1 hT
    exact ⟨fun i j hij => tendsto_nhds_unique (hE i j) (tendsto_const_nhds.congr fun N =>
        ((upper_triangular_sum_smul_pow hU _ c).1 i j hij).symm),
      fun i => tendsto_nhds_unique (hE i i) ((tendsto_partialSum_powSeriesFun c (hd i)).congr fun
          N =>
        ((upper_triangular_sum_smul_pow hU _ c).2 i).symm)⟩

/-- Helper (no book label, l06:thm:similar): conjugation commutes with powers. -/
theorem conj_pow_of_mul_eq_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (P Q X : Matrix ι ι R) (hQP : Q * P = 1) (k : ℕ) :
    (P * X * Q) ^ k = P * X ^ k * Q := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.mp hQP
  induction k with
  | zero => simpa using hPQ.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * X ^ k * Q * (P * X * Q) = P * X ^ k * (Q * P) * X * Q := by noncomm_ring
      _ = P * (X ^ k * X) * Q := by rw [hQP]; noncomm_ring

/-- Helper (no book label, l06:thm:similar): conjugation commutes with the partial sums. -/
theorem matPartialSum_conj {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι] (c : ℕ → 𝕂)
    (P Q X : Matrix ι ι 𝕂) (hQP : Q * P = 1) (N : ℕ) :
    matPartialSum c (P * X * Q) N = P * matPartialSum c X N * Q := by
  simp only [matPartialSum, conj_pow_of_mul_eq_one P Q X hQP, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- `l06:thm:similar` If `A₂ = MA₁M⁻¹` with `M` invertible, `f(A₂)` is defined iff `f(A₁)` is, and
then `f(A₂) = Mf(A₁)M⁻¹`. -/
theorem fun_similar {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A₁ A₂ M : Matrix (Fin n) (Fin n) 𝕂)
    (hM : IsUnit M.det) (hA : A₂ = M * A₁ * M⁻¹) :
    (IsMatFunDefined c A₂ ↔ IsMatFunDefined c A₁) ∧
    (IsMatFunDefined c A₁ → matFun c A₂ = M * matFun c A₁ * M⁻¹) := by
  have hc : Continuous fun X : Matrix (Fin n) (Fin n) 𝕂 => M * X * M⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hc' : Continuous fun X : Matrix (Fin n) (Fin n) 𝕂 => M⁻¹ * X * M :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h12 : ∀ N, M * matPartialSum c A₁ N * M⁻¹ = matPartialSum c A₂ N := fun N => by
    rw [hA, matPartialSum_conj c M M⁻¹ A₁ (nonsing_inv_mul M hM)]
  have hA' : A₁ = M⁻¹ * A₂ * M := by
    rw [hA, ← mul_assoc, ← mul_assoc, nonsing_inv_mul M hM, one_mul, mul_assoc,
      nonsing_inv_mul M hM, mul_one]
  have h21 : ∀ N, M⁻¹ * matPartialSum c A₂ N * M = matPartialSum c A₁ N := fun N => by
    rw [hA', matPartialSum_conj c M⁻¹ M A₂ (mul_nonsing_inv M hM)]
  exact ⟨⟨fun h => (matFun_map_of_continuous _ hc' h21 h).1, fun h => (matFun_map_of_continuous _ hc
      h12 h).1⟩,
    fun h => (matFun_map_of_continuous _ hc h12 h).2⟩

/-- `l06:lem:blockdiag` For `A = diag(A₁, …, A_q)` with square blocks, `f(A)` is defined iff each
`f(Aᵢ)` is, and then `f(A) = diag(f(A₁), …, f(A_q))`.
DECISION: the block-diagonal matrix is `Matrix.blockDiagonal'`, indexed by `Σ b, Fin (k b)`. -/
theorem fun_blockdiag {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ} {k : Fin q → ℕ}
    (A : (b : Fin q) → Matrix (Fin (k b)) (Fin (k b)) 𝕂) :
    (IsMatFunDefined c (blockDiagonal' A) ↔ ∀ b, IsMatFunDefined c (A b)) ∧
    ((∀ b, IsMatFunDefined c (A b)) →
      matFun c (blockDiagonal' A) = blockDiagonal' fun b => matFun c (A b)) := by
  have hpS : ∀ N, blockDiagonal' (fun b => matPartialSum c (A b) N) =
      matPartialSum c (blockDiagonal' A) N := fun N => by
    simp only [matPartialSum, ← blockDiagonal'_pow, ← blockDiagonal'_smul]
    rw [show (fun b => ∑ k ∈ Finset.range (N + 1), c k • A b ^ k) =
        ∑ k ∈ Finset.range (N + 1), c k • A ^ k from by ext b : 1; simp [Finset.sum_apply]]
    exact map_sum (blockDiagonal'AddMonoidHom _ _ _) _ _
  have hback : (∀ b, IsMatFunDefined c (A b)) → IsMatFunDefined c (blockDiagonal' A) ∧
      matFun c (blockDiagonal' A) = blockDiagonal' fun b => matFun c (A b) := fun h => by
    apply matFun_eq_of_tendsto
    have hT : Tendsto (fun N b => matPartialSum c (A b) N) atTop
        (𝓝 fun b => matFun c (A b)) := tendsto_pi_nhds.2 fun b => tendsto_matPartialSum_matFun (h b)
    exact ((continuous_id.matrix_blockDiagonal').tendsto _).comp hT |>.congr hpS
  refine ⟨⟨fun h b => ?_, fun h => (hback h).1⟩, fun h => (hback h).2⟩
  refine (matFun_map_of_continuous (fun X => X.submatrix (Sigma.mk b) (Sigma.mk b))
    (continuous_id.matrix_submatrix _ _) (fun N => ?_) h).1
  rw [← hpS]
  ext i j
  simp [blockDiagonal'_apply_eq]

/-- `l06:thm:diag` If `A = MΛM⁻¹`, `Λ = diag(λᵢ)`, and `|λᵢ| < r` for all `i`, then `f(A)` is
defined and `f(A) = Mf(Λ)M⁻¹ = M diag(f(λᵢ)) M⁻¹`.
DECISION: `M` invertible (the book writes `M⁻¹`). -/
theorem fun_diag {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A M : Matrix (Fin n) (Fin n) 𝕂)
    (d : Fin n → 𝕂) (hM : IsUnit M.det) (hA : A = M * diagonal d * M⁻¹)
    (hr : ∀ i, (‖d i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧ matFun c A = M * matFun c (diagonal d) * M⁻¹ ∧
    matFun c A = M * diagonal (fun i => powSeriesFun c (d i)) * M⁻¹ := by
  have hdiag : ∀ N, matPartialSum c (diagonal d) N =
      diagonal fun i => ∑ k ∈ Finset.range (N + 1), c k * d i ^ k := by
    intro N
    ext i j
    rcases eq_or_ne i j with rfl | hij <;>
      simp [matPartialSum, Matrix.sum_apply, diagonal_pow, diagonal_apply_ne, *]
  have hT : Tendsto (matPartialSum c (diagonal d)) atTop
      (𝓝 (diagonal fun i => powSeriesFun c (d i))) :=
    (((continuous_id.matrix_diagonal).tendsto _).comp
      (tendsto_pi_nhds.2 fun i => tendsto_partialSum_powSeriesFun c (hr i))).congr fun N => (hdiag
          N).symm
  obtain ⟨hdef, heq⟩ := matFun_eq_of_tendsto hT
  obtain ⟨h1, h2⟩ := fun_similar c (diagonal d) A M hM hA
  exact ⟨h1.2 hdef, h2 hdef, by rw [h2 hdef, heq]⟩

/-- `l06:thm:cayley` For `A` real or complex with `χ_A(λ) = det(λI - A)
= λⁿ + a_{n-1}λ^{n-1} + ⋯ + a₀`: `χ_A(A) = 0`, i.e. `Aⁿ + a_{n-1}A^{n-1} + ⋯ + a₀I = 0`. -/
theorem cayley_hamilton {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    (∀ z : 𝕂, A.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) 𝕂) - A).det) ∧
    A.charpoly = Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (A.charpoly.coeff i) * Polynomial.X ^ i ∧
    Polynomial.aeval A A.charpoly = 0 ∧
    A ^ n + ∑ i ∈ Finset.range n, A.charpoly.coeff i • A ^ i = 0 := by
  have hmon := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = n := by simp
  have hsum : A.charpoly = Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (A.charpoly.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [hmon.as_sum]
    rw [hdeg]
  refine ⟨fun z => ?_, hsum, aeval_self_charpoly A, ?_⟩
  · rw [eval_charpoly, smul_one_eq_diagonal, scalar_apply]
  · have := aeval_self_charpoly A
    rw [hsum] at this
    simpa [Polynomial.aeval_def, Polynomial.eval₂_finsetSum, Algebra.smul_def] using this

/-- Helper (no book label, l06:cor:powers): a polynomial of degree `< n` evaluated at `A` is
`∑_{i<n} qᵢAⁱ`. -/
theorem aeval_matrix_eq_sum_of_degree_lt {K : Type*} [CommRing K] [Nontrivial K]
    (A : Matrix (Fin n) (Fin n) K) (q : Polynomial K) (hq : q.degree < n) :
    Polynomial.aeval A q = ∑ i ∈ Finset.range n, q.coeff i • A ^ i := by
  by_cases h0 : q = 0
  · subst h0; simp
  have : q.natDegree < n := by
    rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_lt] at hq
  rw [Polynomial.aeval_eq_sum_range' this]

/-- Helper (no book label, l06:cor:powers): `∑_{i<n} aᵢAⁱ ∈ span{I, …, A^{n-1}}`. -/
theorem sum_smul_pow_mem_span_pow {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (a : ℕ → K) :
    ∑ i ∈ Finset.range n, a i • A ^ i ∈
      Submodule.span K (Set.range fun i : Fin n => A ^ (i : ℕ)) := by
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩

/-- Helper (no book label, l06:cor:powers): a polynomial of degree `< n` evaluated at `A` lies in
`span{I, …, A^{n-1}}`. -/
theorem aeval_mem_span_pow_of_degree_lt {K : Type*} [CommRing K] [Nontrivial K]
    (A : Matrix (Fin n) (Fin n) K) (q : Polynomial K) (hq : q.degree < n) :
    Polynomial.aeval A q ∈ Submodule.span K (Set.range fun i : Fin n => A ^ (i : ℕ)) := by
  rw [aeval_matrix_eq_sum_of_degree_lt A q hq]
  exact sum_smul_pow_mem_span_pow A _

/-- `l06:cor:powers` `Aᵖ ∈ span{I, A, …, A^{n-1}}` for every `p ≥ 0`; if `A` is invertible,
`A⁻¹ ∈ span{I, …, A^{n-1}}`, `a₀ = (-1)ⁿ det A` and
`A⁻¹ = -(1/a₀)(A^{n-1} + a_{n-1}A^{n-2} + ⋯ + a₁I)`.
DECISION: `aᵢ = χ_A.coeff i`, `a_n = 1`, so the bracket is `∑_{i<n} a_{i+1}Aⁱ`. -/
theorem cayley_powers (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ k : ℕ, A ^ k ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ))) ∧
    (IsUnit A.det →
      A⁻¹ ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ)) ∧
      A.charpoly.coeff 0 = (-1) ^ n * A.det ∧
      A⁻¹ = -(A.charpoly.coeff 0)⁻¹ •
        ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ i) := by
  have hmon := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = n := by simp
  have hc0 : A.charpoly.coeff 0 = (-1) ^ n * A.det := by
    rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow]
    norm_num
  refine ⟨fun k => ?_, fun hA => ?_⟩
  · rw [pow_eq_aeval_mod_charpoly]
    refine aeval_mem_span_pow_of_degree_lt A _ ?_
    have := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hmon
    rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
  have ha0 : A.charpoly.coeff 0 ≠ 0 := by
    rw [hc0]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hA.ne_zero
  have hinv : A⁻¹ = -(A.charpoly.coeff 0)⁻¹ •
      ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ i := by
    refine inv_eq_right_inv ?_
    have hCH := aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ'] at hCH
    rw [mul_smul_comm, Finset.mul_sum]
    have : ∑ i ∈ Finset.range n, A * (A.charpoly.coeff (i + 1) • A ^ i) =
        ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, pow_succ']
    rw [this, eq_neg_of_add_eq_zero_left hCH, pow_zero, smul_neg, neg_smul, neg_neg,
      smul_smul, inv_mul_cancel₀ ha0, one_smul]
  exact ⟨hinv ▸ Submodule.smul_mem _ _ (sum_smul_pow_mem_span_pow A _), hc0, hinv⟩

/-- Helper (no book label, l06:lem:hermite): a polynomial of degree `< ∑ mᵢ` whose derivatives of
order `< mᵢ` vanish at distinct points `λᵢ` is zero. -/
theorem eq_zero_of_degree_lt_of_iterate_derivative_eval_eq_zero {K : Type*} [Field K] [CharZero K]
    {s : ℕ} (lam : Fin s → K)
    (hlam : Function.Injective lam) (mult : Fin s → ℕ) (q : Polynomial K)
    (hq : q.degree < ∑ i, mult i)
    (h0 : ∀ i, ∀ l < mult i, (Polynomial.derivative^[l] q).eval (lam i) = 0) : q = 0 := by
  by_contra hq0
  have hdvd : ∀ i ∈ Finset.univ, (Polynomial.X - Polynomial.C (lam i)) ^ mult i ∣ q := by
    intro i _
    rw [← Polynomial.le_rootMultiplicity_iff hq0]
    rcases Nat.eq_zero_or_pos (mult i) with h | h
    · rw [h]; exact Nat.zero_le _
    · have := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (t := lam i)
        (n := mult i - 1) hq0).mpr fun l hl => h0 i l (by omega)
      omega
  have hcop : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).Pairwise
      (Function.onFun IsCoprime fun i => (Polynomial.X - Polynomial.C (lam i)) ^ mult i) := by
    intro i _ j _ hij
    exact ((Polynomial.pairwise_coprime_X_sub_C hlam) hij).pow
  have hP := Finset.prod_dvd_of_coprime hcop hdvd
  have hdeg := Polynomial.natDegree_le_of_dvd hP hq0
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow _]
    at hdeg
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt] at hq
  omega

/-- `l06:lem:hermite` For distinct `λ₁, …, λ_s`, positive `m₁, …, m_s` with `∑ mᵢ = n`, and any
values `v_{i,l}`, there is a unique polynomial `p` of degree at most `n - 1` with
`p^{(l)}(λᵢ) = v_{i,l}` for `l < mᵢ`.
DECISION: scalars `𝕂 = ℝ` or `ℂ`; "degree at most `n - 1`" is `p.degree < n`. -/
theorem hermite {𝕂 : Type*} [RCLike 𝕂] {s : ℕ} (lam : Fin s → 𝕂)
    (hlam : Function.Injective lam) (mult : Fin s → ℕ) (hm : ∀ i, 0 < mult i)
    (hn : ∑ i, mult i = n) (v : (i : Fin s) → Fin (mult i) → 𝕂) :
    ∃! q : Polynomial 𝕂, q.degree < n ∧
      ∀ i (l : Fin (mult i)), (Polynomial.derivative^[l] q).eval (lam i) = v i l := by
  -- `hm` (positive multiplicities) is not needed: a zero multiplicity imposes no condition
  have _ := hm
  -- the evaluation map on polynomials of degree `< n`
  let Φ : Polynomial.degreeLT 𝕂 n →ₗ[𝕂] ((Σ i, Fin (mult i)) → 𝕂) :=
    LinearMap.pi fun x => Polynomial.leval (lam x.1) ∘ₗ
      (Polynomial.derivative ^ (x.2 : ℕ)) ∘ₗ (Polynomial.degreeLT 𝕂 n).subtype
  have hΦ : ∀ (q : Polynomial.degreeLT 𝕂 n) (x : Σ i, Fin (mult i)),
      Φ q x = (Polynomial.derivative^[x.2] (q : Polynomial 𝕂)).eval (lam x.1) := by
    intro q x
    simp [Φ, pow_apply_eq_iterate]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    have hq' := (Polynomial.mem_degreeLT).mp q.2
    refine Subtype.ext (eq_zero_of_degree_lt_of_iterate_derivative_eval_eq_zero lam hlam mult _ (hn
        ▸ hq') fun i l hl => ?_)
    rw [← hΦ q ⟨i, ⟨l, hl⟩⟩, hq]
    rfl
  have hdim : Module.finrank 𝕂 (Polynomial.degreeLT 𝕂 n) =
      Module.finrank 𝕂 ((Σ i, Fin (mult i)) → 𝕂) := by
    rw [(Polynomial.degreeLTEquiv 𝕂 n).finrank_eq, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simp [hn]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨q, hq⟩ := hsurj fun x => v x.1 x.2
  refine ⟨q, ⟨Polynomial.mem_degreeLT.mp q.2, fun i l => ?_⟩, ?_⟩
  · rw [← hΦ q ⟨i, l⟩, hq]
  · rintro r ⟨hr, hrv⟩
    have hrm : r ∈ Polynomial.degreeLT 𝕂 n := Polynomial.mem_degreeLT.mpr hr
    have : Φ ⟨r, hrm⟩ = Φ q := by
      rw [hq]
      funext x
      rw [hΦ]
      exact hrv x.1 x.2
    exact congrArg Subtype.val (hinj this)

/-- Helper (no book label, l06:pro:finitesum): `Aᵏ ∈ span{I, …, A^{n-1}}` over any field
(Cayley–Hamilton). -/
theorem pow_mem_span_pow_fin {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    A ^ k ∈ Submodule.span K (Set.range fun i : Fin n => A ^ (i : ℕ)) := by
  have hmon := A.charpoly_monic
  have hdeg : A.charpoly.natDegree = n := by simp
  rw [pow_eq_aeval_mod_charpoly]
  refine aeval_mem_span_pow_of_degree_lt A _ ?_
  have := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) hmon
  rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this

/-- `l06:pro:finitesum` If `f(A)` is defined, `f(A) ∈ span{I, A, …, A^{n-1}}`: there are scalars
`α₀, …, α_{n-1}` (depending on `f` and `A`) with `f(A) = ∑ αᵢAⁱ`.
DECISION: `𝕂 = ℝ` or `ℂ` (the book's `A` is real; complex coefficients use `toℂ A`). -/
theorem fun_finite_sum {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin n) (Fin n) 𝕂)
    (hA : IsMatFunDefined c A) :
    matFun c A ∈ Submodule.span 𝕂 (Set.range fun i : Fin n => A ^ (i : ℕ)) ∧
    ∃ α : Fin n → 𝕂, matFun c A = ∑ i, α i • A ^ (i : ℕ) := by
  set S := Submodule.span 𝕂 (Set.range fun i : Fin n => A ^ (i : ℕ))
  obtain ⟨F, hF⟩ := hA
  have hm : matFun c A = F := hF.limUnder_eq
  have hmem : matFun c A ∈ S := by
    rw [hm]
    refine S.isClosed_of_finiteDimensional.mem_of_tendsto hF (Eventually.of_forall fun N => ?_)
    exact S.sum_mem fun k _ => S.smul_mem _ (pow_mem_span_pow_fin A k)
  refine ⟨hmem, ?_⟩
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕂).mp hmem
  exact ⟨α, hα.symm⟩

/-- Helper (no book label, l06:thm:jordanblock): `f = ∑ cₖxᵏ` has the power series `c` on the
ball of radius `r`. -/
theorem hasFPowerSeriesOnBall_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (hr : 0 < powRadius
    c) :
    HasFPowerSeriesOnBall (powSeriesFun c) (FormalMultilinearSeries.ofScalars 𝕂 c) 0
      (powRadius c) := by
  have h := (FormalMultilinearSeries.ofScalars 𝕂 c).hasFPowerSeriesOnBall hr
  have he : powSeriesFun c = (FormalMultilinearSeries.ofScalars 𝕂 c).sum := by
    funext x
    simp [FormalMultilinearSeries.sum, powSeriesFun, mul_comm]
  rw [he]
  exact h

/-- Helper (no book label, l06:thm:jordanblock): the Taylor coefficients of `f` at `|λ| < r`:
`f^{(l)}(λ)/l! = ∑_m C(l+m, m) c_{l+m} λᵐ`. -/
theorem hasSum_iteratedDeriv_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) (l : ℕ) :
    HasSum (fun m => (((l + m).choose m : ℕ) : 𝕂) * c (l + m) * μ ^ m)
      (iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂)) := by
  set P := FormalMultilinearSeries.ofScalars 𝕂 c
  have hr : 0 < powRadius c := pos_of_gt hμ
  have hP := hasFPowerSeriesOnBall_powSeriesFun c hr
  have hQ := hP.changeOrigin hμ
  rw [zero_add] at hQ
  have huniq := hQ.hasFPowerSeriesAt.eq_formalMultilinearSeries
    hQ.analyticAt.hasFPowerSeriesAt
  have hrad : (‖μ‖₊ : ENNReal) < (P.changeOriginSeries l).radius :=
    hμ.trans_le (P.le_changeOriginSeries_radius l)
  have hs := (P.changeOriginSeries l).hasSum (x := μ)
    (by rw [Metric.mem_eball, edist_zero_right]; exact hrad)
  have hs2 := hs.mapL (ContinuousMultilinearMap.apply 𝕂 (fun _ : Fin l => 𝕂) 𝕂 (fun _ => 1))
  have hval : (ContinuousMultilinearMap.apply 𝕂 (fun _ : Fin l => 𝕂) 𝕂 (fun _ => 1))
      ((P.changeOriginSeries l).sum μ) =
        iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂) := by
    change P.changeOrigin μ l (fun _ => 1) = _
    rw [huniq, FormalMultilinearSeries.ofScalars_apply_eq]
    simp
  rw [hval] at hs2
  have hterm : ∀ m, (ContinuousMultilinearMap.apply 𝕂 (fun _ : Fin l => 𝕂) 𝕂 (fun _ => 1))
      (P.changeOriginSeries l m (fun _ => μ)) =
        (((l + m).choose m : ℕ) : 𝕂) * c (l + m) * μ ^ m := by
    intro m
    simp only [ContinuousMultilinearMap.apply_apply, FormalMultilinearSeries.changeOriginSeries,
      _root_.sum_apply, FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    have hx : ∀ x : {s : Finset (Fin (l + m)) // s.card = m},
        P (l + m) ((x : Finset (Fin (l + m))).piecewise (fun _ => μ) fun _ => 1) =
          c (l + m) * μ ^ m := by
      rintro ⟨s, hs⟩
      simp only [P, FormalMultilinearSeries.ofScalars, _root_.smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul]
      congr 1
      simp [Finset.piecewise, Finset.prod_ite_mem, hs]
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  simp only [hterm] at hs2
  exact hs2

/-- Helper (no book label, l06:thm:jordanblock): powers of the nilpotent Jordan block are shifts,
`(J_k(0)ʲ)_{rc} = 1` iff `c = r + j`. -/
theorem jordanBlock_zero_pow {R : Type*} [CommRing R] (k j : ℕ) :
    (jordanBlock k (0 : R)) ^ j =
      Matrix.of fun r c : Fin k => if (c : ℕ) = r + j then 1 else 0 := by
  induction j with
  | zero =>
    ext r c
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ j ih =>
    ext r c
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [of_apply, jordanBlock, ite_mul, one_mul, zero_mul]
    by_cases hc : (c : ℕ) = r + (j + 1)
    · rw [ite_eq_left hc, Finset.sum_eq_single ⟨r + j, by have := c.isLt; omega⟩]
      · simp [Fin.ext_iff, hc, add_assoc]
      · intro t _ ht
        rw [ite_eq_right]
        intro h
        exact ht (Fin.ext h)
      · simp
    · rw [ite_eq_right hc]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp_all [Fin.ext_iff]; omega)

/-- Helper (no book label, l06:thm:jordanblock): `J_k(λ) = λI + J_k(0)`. -/
theorem jordanBlock_eq_smul_one_add {R : Type*} [CommRing R] (k : ℕ) (μ : R) :
    jordanBlock k μ = μ • (1 : Matrix (Fin k) (Fin k) R) + jordanBlock k 0 := by
  ext i j
  simp only [jordanBlock, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
      smul_eq_mul]
  split_ifs <;> simp_all

/-- Helper (no book label, l06:thm:jordanblock): `J_k(0)ʲ = 0` for `j ≥ k`. -/
theorem jordanBlock_zero_pow_eq_zero {R : Type*} [CommRing R] (k j : ℕ) (hj : k ≤ j) :
    (jordanBlock k (0 : R)) ^ j = 0 := by
  rw [jordanBlock_zero_pow]
  ext r c
  simp only [of_apply, Matrix.zero_apply]
  rw [ite_eq_right]
  have := c.isLt
  omega

/-- Helper (no book label, l06:thm:jordanblock): entries of `∑_{l<k} aₗ J_k(0)ˡ`, the upper
triangular Toeplitz matrix with `l`th superdiagonal `aₗ`. -/
theorem sum_smul_jordanBlock_zero_pow_apply {R : Type*} [CommRing R] (k : ℕ) (a : ℕ → R) (i j : Fin
    k) :
    (∑ l ∈ Finset.range k, a l • (jordanBlock k (0 : R)) ^ l) i j =
      if i ≤ j then a ((j : ℕ) - i) else 0 := by
  rw [Matrix.sum_apply]
  simp only [jordanBlock_zero_pow, Matrix.smul_apply, of_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  split_ifs with hij
  · rw [Finset.sum_eq_single ((j : ℕ) - i)]
    · rw [ite_eq_left]
      rw [Fin.le_iff_val_le_val] at hij
      omega
    · intro l _ hl
      rw [ite_eq_right]
      omega
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  · refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right]
    rw [Fin.le_iff_val_le_val] at hij
    omega

/-- Helper (no book label, l06:thm:jordanblock): binomial expansion
`J_k(λ)ʲ = ∑_{l<k} C(j,l) λ^{j-l} J_k(0)ˡ`. -/
theorem jordanBlock_pow_eq_sum {R : Type*} [CommRing R] (k : ℕ) (μ : R) (j : ℕ) :
    (jordanBlock k μ) ^ j = ∑ l ∈ Finset.range k,
      ((j.choose l : R) * μ ^ (j - l)) • (jordanBlock k (0 : R)) ^ l := by
  set N := jordanBlock k (0 : R)
  have hc : Commute N (μ • (1 : Matrix (Fin k) (Fin k) R)) :=
    (Commute.one_right N).smul_right μ
  rw [jordanBlock_eq_smul_one_add, add_comm, hc.add_pow]
  set F : ℕ → Matrix (Fin k) (Fin k) R := fun l => ((j.choose l : R) * μ ^ (j - l)) • N ^ l
  have hF : ∀ l, N ^ l * (μ • (1 : Matrix (Fin k) (Fin k) R)) ^ (j - l) *
      ((j.choose l : ℕ) : Matrix (Fin k) (Fin k) R) =
      F l := by
    intro l
    rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul,
      ← Nat.cast_smul_eq_nsmul R, smul_smul]
  have hz : ∀ l, (j < l ∨ k ≤ l) → F l = 0 := by
    rintro l (hl | hl)
    · simp [F, Nat.choose_eq_zero_of_lt hl]
    · simp [F, N, jordanBlock_zero_pow_eq_zero k l hl]
  rw [Finset.sum_congr rfl fun l _ => hF l,
    Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left (j + 1) k)) fun l _ hl =>
      hz l (Or.inl (by simp at hl; omega))]
  exact (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right (j + 1) k))
    fun l _ hl => hz l (Or.inr (by simpa using hl))).symm

/-- Helper (no book label, l06:def:function): if the partial sums converge to `F`, then `f(A)` is
defined and equals `F`. -/
theorem matFun_eq_of_tendsto' {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    (c : ℕ → 𝕂) (A F : Matrix ι ι 𝕂) (h : Tendsto (matPartialSum c A) atTop (𝓝 F)) :
    IsMatFunDefined c A ∧ matFun c A = F :=
  ⟨⟨F, h⟩, h.limUnder_eq⟩

/-- Helper (no book label, l06:thm:jordanblock): `∑_j cⱼ C(j,l) λ^{j-l} = f^{(l)}(λ)/l!` for
`|λ| < r`. -/
theorem hasSum_choose_iteratedDeriv_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) (l : ℕ) :
    HasSum (fun j => c j * ((j.choose l : 𝕂) * μ ^ (j - l)))
      (iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂)) := by
  refine (hasSum_nat_add_iff' l).mp ?_
  have h0 : ∑ i ∈ Finset.range l, c i * ((i.choose l : 𝕂) * μ ^ (i - l)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      simp
  rw [h0, sub_zero]
  have he : (fun m => c (m + l) * (((m + l).choose l : ℕ) * μ ^ (m + l - l))) =
      fun m => (((l + m).choose m : ℕ) : 𝕂) * c (l + m) * μ ^ m := by
    funext m
    rw [Nat.add_sub_cancel, add_comm m l, Nat.choose_symm_add]
    ring
  rw [he]
  exact hasSum_iteratedDeriv_powSeriesFun c μ hμ l

/-- `l06:thm:jordanblock` If `|λ| < r`, `f(J_k(λ))` is defined and
`f(J_k(λ)) = ∑_{j<k} f^{(j)}(λ)/j! Sʲ` (`S = J_k(0)`), the upper triangular Toeplitz matrix whose
`j`th superdiagonal is `f^{(j)}(λ)/j!`. -/
theorem fun_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (k : ℕ) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanBlock k μ) ∧
    matFun c (jordanBlock k μ) = ∑ j ∈ Finset.range k,
      (iteratedDeriv j (powSeriesFun c) μ / (j.factorial : 𝕂)) • jordanBlock k (0 : 𝕂) ^ j ∧
    ∀ i j : Fin k, matFun c (jordanBlock k μ) i j =
      if i ≤ j then iteratedDeriv ((j : ℕ) - i) (powSeriesFun c) μ /
        (((j : ℕ) - i).factorial : 𝕂) else 0 := by
  have hpart : ∀ M, matPartialSum c (jordanBlock k μ) M = ∑ l ∈ Finset.range k,
      (∑ j ∈ Finset.range (M + 1), c j * ((j.choose l : 𝕂) * μ ^ (j - l))) •
        jordanBlock k (0 : 𝕂) ^ l := by
    intro M
    unfold matPartialSum
    rw [Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (jordanBlock_pow_eq_sum k μ j)]
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have htend : Tendsto (matPartialSum c (jordanBlock k μ)) atTop
      (𝓝 (∑ l ∈ Finset.range k, (iteratedDeriv l (powSeriesFun c) μ / (l.factorial : 𝕂)) •
        jordanBlock k (0 : 𝕂) ^ l)) := by
    rw [funext hpart]
    exact tendsto_finsetSum _ fun l _ =>
      (((hasSum_choose_iteratedDeriv_powSeriesFun c μ hμ l).tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)).smul_const _
  obtain ⟨hdef, heq⟩ := matFun_eq_of_tendsto' c _ _ htend
  exact ⟨hdef, heq, fun i j => by rw [heq, sum_smul_jordanBlock_zero_pow_apply]⟩

/-- `l06:thm:jordanblock` (part: e^{J_k(λ)t}) `e^{J_k(λ)t} = e^{λt}[t^{j-i}/(j-i)!]_{i ≤ j}`. -/
theorem exp_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (k : ℕ) (μ : 𝕂) (t : ℝ) :
    NormedSpace.exp ((t : 𝕂) • jordanBlock k μ) = NormedSpace.exp ((t : 𝕂) * μ) •
      Matrix.of fun i j : Fin k =>
        if i ≤ j then (t : 𝕂) ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕂) else 0 := by
  set N := jordanBlock k (0 : 𝕂)
  have hsplit : (t : 𝕂) • jordanBlock k μ =
      ((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂) + (t : 𝕂) • N := by
    rw [jordanBlock_eq_smul_one_add, smul_add, smul_smul]
  have hcomm : Commute (((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂)) ((t : 𝕂) • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have h1 : NormedSpace.exp (((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂)) =
      NormedSpace.exp ((t : 𝕂) * μ) • (1 : Matrix (Fin k) (Fin k) 𝕂) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      NormedSpace.algebraMap_exp_comm]
    rfl
  have h2 : NormedSpace.exp ((t : 𝕂) • N) = ∑ l ∈ Finset.range k,
      ((l.factorial : 𝕂)⁻¹ * (t : 𝕂) ^ l) • N ^ l := by
    rw [NormedSpace.exp_eq_tsum 𝕂]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_pow, smul_smul]
    · intro l hl
      rw [smul_pow, jordanBlock_zero_pow_eq_zero k l (by simpa using hl), smul_zero,
        smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, h1, h2, smul_one_mul]
  congr 1
  ext i j
  rw [sum_smul_jordanBlock_zero_pow_apply, of_apply]
  split_ifs
  · rw [div_eq_mul_inv, mul_comm]
  · rfl

/-- Helper (no book label, l06:thm:jordanfunction): partial sums commute with reindexing. -/
theorem matPartialSum_reindex {𝕂 ι κ : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (c : ℕ → 𝕂) (e : ι ≃ κ) (A : Matrix ι ι 𝕂) (N : ℕ) :
    matPartialSum c (reindex e e A) N = reindex e e (matPartialSum c A N) := by
  have h : ∀ B : Matrix ι ι 𝕂, reindex e e B = reindexAlgEquiv 𝕂 𝕂 e B := fun B => rfl
  simp only [matPartialSum, h, map_sum, map_smul, map_pow]

/-- Helper (no book label, l06:thm:jordanfunction): if `f(A)` is defined, so is `f` of a
reindexed `A`, and it is the reindexed `f(A)`. -/
theorem matFun_reindex {𝕂 ι κ : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (c : ℕ → 𝕂) (e : ι ≃ κ) (A : Matrix ι ι 𝕂)
    (hA : IsMatFunDefined c A) :
    IsMatFunDefined c (reindex e e A) ∧ matFun c (reindex e e A) = reindex e e (matFun c A) := by
  obtain ⟨F, hF⟩ := hA
  have hm : matFun c A = F := hF.limUnder_eq
  rw [hm]
  refine matFun_eq_of_tendsto' c _ _ ?_
  rw [funext (matPartialSum_reindex c e A)]
  exact ((continuous_id.matrix_reindex e e).tendsto F).comp hF

/-- Helper (no book label, l06:thm:jordanfunction): for a Jordan matrix whose eigenvalues lie
inside the radius, `f(J)` is defined and is the block diagonal of the `f(J_{k_b}(λ_b))`. -/
theorem matFun_jordanMatrix {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ} (μ : Fin q → 𝕂)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hr : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanMatrix μ k h) ∧
    matFun c (jordanMatrix μ k h) =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h))
        (finSigmaFinEquiv.trans (finCongr h))
        (blockDiagonal' fun b => matFun c (jordanBlock (k b) (μ b))) := by
  obtain ⟨h1, h2⟩ := fun_blockdiag c (fun b => jordanBlock (k b) (μ b))
  have hb : ∀ b, IsMatFunDefined c (jordanBlock (k b) (μ b)) :=
    fun b => (fun_jordanBlock c (k b) (μ b) (hr b)).1
  have hdef := h1.mpr hb
  obtain ⟨hJ, hJeq⟩ := matFun_reindex c (finSigmaFinEquiv.trans (finCongr h)) _ hdef
  refine ⟨hJ, ?_⟩
  unfold jordanMatrix
  rw [hJeq, h2 hb]

/-- Helper (no book label, l06:thm:jordanfunction): the eigenvalue of a nonempty Jordan block of
`A = MJM⁻¹` is an eigenvalue of `A`. -/
theorem mem_spectrum_of_jordanMatrix_conj (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k h * M⁻¹) (b : Fin q) (hb : 0 < k b) :
    μ b ∈ spectrum ℂ A := by
  set σ := finSigmaFinEquiv.trans (finCongr h)
  set e : Fin n → ℂ := Pi.single (σ ⟨b, ⟨0, hb⟩⟩) 1
  have hJe : jordanMatrix μ k h *ᵥ e = μ b • e := by
    funext r
    obtain ⟨x, rfl⟩ := σ.surjective r
    simp only [e, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul]
    unfold jordanMatrix
    rw [reindex_apply, submatrix_apply]
    change blockDiagonal' (fun b => jordanBlock (k b) (μ b)) (σ.symm (σ x))
      (σ.symm (σ ⟨b, ⟨0, hb⟩⟩)) = μ b * (Pi.single (σ ⟨b, ⟨0, hb⟩⟩) (1 : ℂ) : Fin n → ℂ) (σ x)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases x with ⟨b', i⟩
    by_cases hbb : b' = b
    · subst hbb
      rw [blockDiagonal'_apply_eq]
      by_cases hi : i = ⟨0, hb⟩
      · subst hi
        simp [jordanBlock]
      · have hne : σ ⟨b', i⟩ ≠ σ ⟨b', ⟨0, hb⟩⟩ := fun heq => hi (by
          have := σ.injective heq
          simpa using this)
        rw [Pi.single_eq_of_ne hne, mul_zero]
        simp only [jordanBlock, of_apply]
        rw [ite_eq_right hi, ite_eq_right (by simp)]
    · rw [blockDiagonal'_apply_ne _ _ _ hbb]
      have hne : σ ⟨b', i⟩ ≠ σ ⟨b, ⟨0, hb⟩⟩ := fun heq => hbb (by
        have := σ.injective heq
        exact congrArg Sigma.fst this)
      rw [Pi.single_eq_of_ne hne, mul_zero]
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hx : A *ᵥ (M *ᵥ e) = μ b • (M *ᵥ e) := by
    rw [hA, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hMinv, Matrix.mul_one,
      ← mulVec_mulVec, hJe, mulVec_smul]
  have hne : M *ᵥ e ≠ 0 := by
    intro h0
    have : M⁻¹ *ᵥ (M *ᵥ e) = e := by rw [mulVec_mulVec, hMinv, one_mulVec]
    rw [h0, mulVec_zero] at this
    have h1 : e (σ ⟨b, ⟨0, hb⟩⟩) = 1 := by simp [e]
    rw [← this] at h1
    simp at h1
  exact mem_spectrum_of_mulVec_eq_smul A hne hx

/-- `l06:thm:jordanfunction` For the Jordan decomposition `A = MJM⁻¹` (`l04:thm:jordan`) with
`|λᵢ| < r` for every eigenvalue, `f(A)` is defined, `f(A) = Mf(J)M⁻¹`, `f(J)` is the block
diagonal of the `f(J_{k}(λ))`, each given by `l06:thm:jordanblock`.
DECISION: the blocks are listed flat (`jordanMatrix μ k h`, sizes `k b ≥ 1`); the book's
two-level `diag(f(J^{(i)}))`, `f(J^{(i)}) = diag(f(J_{k_{i,j}}(λᵢ)))` is this flat block
diagonal, reindexed to `Fin n` as in `jordanMatrix`. -/
theorem fun_jordan (c : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k h * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧ matFun c A = M * matFun c (jordanMatrix μ k h) * M⁻¹ ∧
    IsMatFunDefined c (jordanMatrix μ k h) ∧
    matFun c (jordanMatrix μ k h) =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h))
        (finSigmaFinEquiv.trans (finCongr h))
        (blockDiagonal' fun b => matFun c (jordanBlock (k b) (μ b))) ∧
    ∀ b, matFun c (jordanBlock (k b) (μ b)) = ∑ j ∈ Finset.range (k b),
      (iteratedDeriv j (powSeriesFun c) (μ b) / (j.factorial : ℂ)) •
        jordanBlock (k b) (0 : ℂ) ^ j := by
  have hμ : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c :=
    fun b => hr _ (mem_spectrum_of_jordanMatrix_conj A M μ k h hM hA b (hk b))
  obtain ⟨hJ, hJeq⟩ := matFun_jordanMatrix c μ k h hμ
  obtain ⟨hs1, hs2⟩ := fun_similar c (jordanMatrix μ k h) A M hM hA
  exact ⟨hs1.mpr hJ, hs2 hJ, hJ, hJeq, fun b => (fun_jordanBlock c (k b) (μ b) (hμ b)).2.1⟩

/-- `l06:thm:jordanfunction` (part: r = ∞) If `r = ∞`, `f(A)` is defined for every `A` and depends
only on the values of `f` and its first `k - 1` derivatives at each eigenvalue (`k` the largest
block size for it).
DECISION: "depends only on" is: a second `g` with `r = ∞` agreeing in these values gives
`g(A) = f(A)`; per-block conditions `j < k b` (equivalent to the largest block). -/
theorem fun_jordan_entire (c : ℕ → ℂ) (hc : powRadius c = ⊤) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, IsMatFunDefined c A) ∧
    ∀ (c' : ℕ → ℂ), powRadius c' = ⊤ → ∀ (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
      (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n), IsUnit M.det →
      A = M * jordanMatrix μ k h * M⁻¹ →
      (∀ b, ∀ j < k b, iteratedDeriv j (powSeriesFun c) (μ b) =
        iteratedDeriv j (powSeriesFun c') (μ b)) →
      matFun c A = matFun c' A := by
  refine ⟨fun A => (convergence_entire (𝕂 := ℂ)).1 c hc n A, ?_⟩
  intro c' hc' A M q μ k h hM hA hder
  have hμ : ∀ (d : ℕ → ℂ), powRadius d = ⊤ → ∀ b, (‖μ b‖₊ : ENNReal) < powRadius d :=
    fun d hd b => hd ▸ ENNReal.coe_lt_top
  obtain ⟨hJ, hJeq⟩ := matFun_jordanMatrix c μ k h (hμ c hc)
  obtain ⟨hJ', hJeq'⟩ := matFun_jordanMatrix c' μ k h (hμ c' hc')
  rw [(fun_similar c (jordanMatrix μ k h) A M hM hA).2 hJ,
    (fun_similar c' (jordanMatrix μ k h) A M hM hA).2 hJ', hJeq, hJeq']
  congr 4
  funext b
  rw [(fun_jordanBlock c (k b) (μ b) (hμ c hc b)).2.1,
    (fun_jordanBlock c' (k b) (μ b) (hμ c' hc' b)).2.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hder b j (Finset.mem_range.mp hj)]

/-- Helper (no book label, l06:thm:interp): a polynomial has infinite radius. -/
theorem powRadius_coeff_eq_top {𝕂 : Type*} [RCLike 𝕂] (q : Polynomial 𝕂) :
    powRadius (fun j => q.coeff j) = ⊤ :=
  FormalMultilinearSeries.radius_eq_top_of_forall_image_add_eq_zero _ (q.natDegree + 1)
    fun m => FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero _
      (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

/-- Helper (no book label, l06:thm:interp): for a polynomial, `f(X)` is defined and is
`p(X)`. -/
theorem matFun_coeff_eq_aeval {𝕂 ι : Type*} [RCLike 𝕂] [Fintype ι] [DecidableEq ι]
    (q : Polynomial 𝕂) (X : Matrix ι ι 𝕂) :
    IsMatFunDefined (fun j => q.coeff j) X ∧
      matFun (fun j => q.coeff j) X = Polynomial.aeval X q := by
  refine matFun_eq_of_tendsto' _ _ _ (tendsto_atTop_of_eventually_const (i₀ := q.natDegree)
    fun N hN => ?_)
  rw [matPartialSum, Polynomial.aeval_eq_sum_range' (n := N + 1) (by omega)]

/-- Helper (no book label, l06:thm:interp): for a polynomial, the scalar function is
evaluation. -/
theorem powSeriesFun_coeff_eq_eval {𝕂 : Type*} [RCLike 𝕂] (q : Polynomial 𝕂) :
    powSeriesFun (fun j => q.coeff j) = fun x => q.eval x := by
  funext x
  rw [powSeriesFun, tsum_eq_sum (s := Finset.range (q.natDegree + 1)),
    Polynomial.eval_eq_sum_range]
  intro j hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega), zero_mul]

/-- Helper (no book label, l06:thm:interp): derivatives of a polynomial function. -/
theorem iteratedDeriv_polynomial_eval {𝕂 : Type*} [RCLike 𝕂] (q : Polynomial 𝕂) (l : ℕ) :
    iteratedDeriv l (fun x => q.eval x) = fun x => (Polynomial.derivative^[l] q).eval x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

/-- Helper (no book label, l06:thm:jordanfunction): two functions whose derivatives of order
`< k_b` agree at the eigenvalue of each Jordan block of `A` give the same `f(A)`. -/
theorem matFun_eq_of_iteratedDeriv_eq_jordan (c c' : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
    (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k h * M⁻¹)
    (hr : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c) (hr' : ∀ b, (‖μ b‖₊ : ENNReal) < powRadius c')
    (hder : ∀ b, ∀ j < k b, iteratedDeriv j (powSeriesFun c) (μ b) =
      iteratedDeriv j (powSeriesFun c') (μ b)) :
    IsMatFunDefined c A ∧ matFun c A = matFun c' A := by
  obtain ⟨hJ, hJeq⟩ := matFun_jordanMatrix c μ k h hr
  obtain ⟨hJ', hJeq'⟩ := matFun_jordanMatrix c' μ k h hr'
  obtain ⟨hs1, hs2⟩ := fun_similar c (jordanMatrix μ k h) A M hM hA
  refine ⟨hs1.mpr hJ, ?_⟩
  rw [hs2 hJ, (fun_similar c' (jordanMatrix μ k h) A M hM hA).2 hJ',
    hJeq, hJeq']
  congr 4
  funext b
  rw [(fun_jordanBlock c (k b) (μ b) (hr b)).2.1, (fun_jordanBlock c' (k b) (μ b) (hr' b)).2.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hder b j (Finset.mem_range.mp hj)]

/-- `l06:thm:interp` For real `A` with distinct eigenvalues `λᵢ` of algebraic multiplicities `mᵢ`
and `r > |λᵢ|`, the unique `p` of degree at most `n - 1` with `p^{(l)}(λᵢ) = f^{(l)}(λᵢ)`
(`l < mᵢ`) gives `f(A) = p(A) = α_{n-1}A^{n-1} + ⋯ + α₀I`.
DECISION: `f(A)` is `matFun c (toℂ A)` (for real coefficients this is `toℂ` of the real `f(A)`,
`matFun_real_complex`); the theorem also states that `p` exists uniquely. -/
theorem spectral_interp (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (toℂ A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    (∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, ∀ l < algMult (toℂ A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) ∧
    ∀ q : Polynomial ℂ, q.degree < n →
      (∀ i, ∀ l < algMult (toℂ A) (lam i),
        (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) →
      IsMatFunDefined c (toℂ A) ∧ matFun c (toℂ A) = Polynomial.aeval (toℂ A) q ∧
      Polynomial.aeval (toℂ A) q = ∑ i ∈ Finset.range n, q.coeff i • toℂ A ^ i := by
  set B := toℂ A
  have hsum := sum_algMult_eq B lam hlam hspec
  have hpos : ∀ i, 0 < algMult B (lam i) := by
    intro i
    have hi : lam i ∈ spectrum ℂ B := hspec ▸ Set.mem_range_self i
    rw [mem_spectrum_iff_charpoly_eval] at hi
    exact (Polynomial.rootMultiplicity_pos B.charpoly_monic.ne_zero).mpr hi
  refine ⟨?_, ?_⟩
  · obtain ⟨q, ⟨hq1, hq2⟩, hu⟩ := hermite lam hlam (fun i => algMult B (lam i)) hpos hsum
      (fun i l => iteratedDeriv l (powSeriesFun c) (lam i))
    exact ⟨q, ⟨hq1, fun i l hl => hq2 i ⟨l, hl⟩⟩,
      fun r ⟨hr1, hr2⟩ => hu r ⟨hr1, fun i l => hr2 i l l.2⟩⟩
  · intro q hq hcond
    obtain ⟨Q, ev, k, h, M, -, -, hM, -, -, hA, hcount⟩ := jordan_form B lam hlam hspec
    have hkle : ∀ b, k b ≤ algMult B (lam (ev b)) := by
      intro b
      rw [← (hcount (ev b)).2.1]
      exact Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    obtain ⟨hdef, heq⟩ := matFun_eq_of_iteratedDeriv_eq_jordan c (fun j => q.coeff j) B M
      (fun b => lam (ev b)) k h hM hA (fun b => hr _)
      (fun b => by rw [powRadius_coeff_eq_top]; exact ENNReal.coe_lt_top)
      (fun b j hj => by
        rw [powSeriesFun_coeff_eq_eval, iteratedDeriv_polynomial_eval]
        exact (hcond (ev b) j (lt_of_lt_of_le hj (hkle b))).symm)
    exact ⟨hdef, heq.trans (matFun_coeff_eq_aeval q B).2, aeval_matrix_eq_sum_of_degree_lt B q hq⟩

/-- `l06:cor:interpdistinct` With `n` distinct eigenvalues, `f(A) = p(A)` for the unique `p` of
degree at most `n - 1` with `p(λᵢ) = f(λᵢ)`; in Lagrange form `f(A) = ∑ f(λᵢ)Pᵢ`, `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`; `Pᵢ² = Pᵢ`, `PᵢPⱼ = 0` (`i ≠ j`), `∑ Pᵢ = I`,
`∑ λᵢPᵢ = A`.
DECISION: `f` as in `l06:thm:interp` (`r > |λᵢ|`, the radius comes from the theorem); `Pᵢ` defined
without `f`. -/
theorem spectral_interp_distinct (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (toℂ A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (toℂ A) (ℓ i)
    (∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, q.eval (lam i) = powSeriesFun c (lam i)) ∧
    (∀ q : Polynomial ℂ, q.degree < n → (∀ i, q.eval (lam i) = powSeriesFun c (lam i)) →
      IsMatFunDefined c (toℂ A) ∧ matFun c (toℂ A) = Polynomial.aeval (toℂ A) q) ∧
    matFun c (toℂ A) = ∑ i, powSeriesFun c (lam i) • P i ∧
    (∀ i, P i * P i = P i) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1 ∧
    ∑ i, lam i • P i = toℂ A := by
  intro ℓ P
  set B := toℂ A
  -- every eigenvalue is simple
  have hsum := sum_algMult_eq B lam hlam hspec
  have hpos : ∀ i, 0 < algMult B (lam i) := by
    intro i
    have hi : lam i ∈ spectrum ℂ B := hspec ▸ Set.mem_range_self i
    rw [mem_spectrum_iff_charpoly_eval] at hi
    exact (Polynomial.rootMultiplicity_pos B.charpoly_monic.ne_zero).mpr hi
  have hm1 : ∀ i, algMult B (lam i) = 1 := by
    have h1 : ∑ i : Fin n, (1 : ℕ) = ∑ i, algMult B (lam i) := by simp [hsum]
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hpos i).mp h1 i (Finset.mem_univ i)).symm
  have hcond : ∀ (d : ℕ → ℂ) (q : Polynomial ℂ),
      (∀ i, ∀ l < algMult B (lam i), (Polynomial.derivative^[l] q).eval (lam i) =
        iteratedDeriv l (powSeriesFun d) (lam i)) ↔
      ∀ i, q.eval (lam i) = powSeriesFun d (lam i) := by
    intro d q
    constructor
    · intro h i
      simpa using h i 0 (hpos i)
    · intro h i l hl
      rw [hm1] at hl
      obtain rfl : l = 0 := by omega
      simpa using h i
  -- Lagrange interpolation
  have hinj : Set.InjOn lam (Finset.univ : Finset (Fin n)) := hlam.injOn
  have hℓ : ∀ i, ℓ i = Lagrange.basis Finset.univ lam i := fun i => rfl
  have hδ : ∀ i m, (ℓ i).eval (lam m) = if i = m then 1 else 0 := by
    intro i m
    rw [hℓ]
    split_ifs with h
    · subst h
      exact Lagrange.eval_basis_self hinj (Finset.mem_univ _)
    · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
  have hdeg : ∀ y : Fin n → ℂ, (Lagrange.interpolate Finset.univ lam y).degree < n := by
    intro y
    have := Lagrange.degree_interpolate_lt (r := y) hinj
    simpa using this
  have heval : ∀ (y : Fin n → ℂ) m, (Lagrange.interpolate Finset.univ lam y).eval (lam m) = y m :=
    fun y m => Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ m)
  have haeval : ∀ y : Fin n → ℂ,
      Polynomial.aeval B (Lagrange.interpolate Finset.univ lam y) = ∑ i, y i • P i := by
    intro y
    rw [Lagrange.interpolate_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.aeval_mul, Polynomial.aeval_C, Algebra.smul_def, ← hℓ]
  have hSI := spectral_interp A lam hlam hspec c hr
  -- every polynomial evaluated at `A` is `∑ g(λᵢ)Pᵢ`
  have hpoly : ∀ g : Polynomial ℂ, Polynomial.aeval B g = ∑ i, g.eval (lam i) • P i := by
    intro g
    have hg := (spectral_interp A lam hlam hspec (fun j => g.coeff j) fun i => by
      rw [powRadius_coeff_eq_top]; exact ENNReal.coe_lt_top).2
      (Lagrange.interpolate Finset.univ lam fun i => g.eval (lam i)) (hdeg _)
      ((hcond _ _).mpr fun i => by rw [heval, powSeriesFun_coeff_eq_eval])
    rw [← (matFun_coeff_eq_aeval g B).2, hg.2.1, haeval]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, ⟨h1, h2⟩, hu⟩ := hSI.1
    exact ⟨q, ⟨h1, (hcond c q).mp h2⟩, fun r ⟨hr1, hr2⟩ => hu r ⟨hr1, (hcond c r).mpr hr2⟩⟩
  · intro q hq hev
    have := hSI.2 q hq ((hcond c q).mpr hev)
    exact ⟨this.1, this.2.1⟩
  · have := hSI.2 _ (hdeg fun i => powSeriesFun c (lam i))
      ((hcond c _).mpr fun i => heval _ i)
    rw [this.2.1, haeval]
  · intro i
    change Polynomial.aeval B (ℓ i) * Polynomial.aeval B (ℓ i) = Polynomial.aeval B (ℓ i)
    rw [← map_mul, hpoly]
    simp only [Polynomial.eval_mul, hδ, mul_ite, mul_one, mul_zero, ite_smul, one_smul,
      zero_smul]
    simp [P]
    rfl
  · intro i j hij
    change Polynomial.aeval B (ℓ i) * Polynomial.aeval B (ℓ j) = 0
    rw [← map_mul, hpoly]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Polynomial.eval_mul, hδ, hδ]
    split_ifs with h1 h2 <;> simp_all
  · have := hpoly 1
    simpa using this.symm
  · have := hpoly Polynomial.X
    simpa using this.symm

/-- Helper (no book label, l06:thm:spectralmap): `z ∈ σ(B)` iff `z` is one of the listed
eigenvalues. -/
theorem mem_spectrum_iff_of_charpoly_eq_prod {K : Type*} [Field K] (B : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (hB : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (v i))) (z : K) :
    z ∈ spectrum K B ↔ ∃ i, v i = z := by
  rw [mem_spectrum_iff_charpoly_eval, hB, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Helper (no book label, l06:thm:spectralmap): the spectrum of a complex matrix is listed by an
injective `Fin s`-family. -/
theorem exists_injective_range_eq_spectrum (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (s : ℕ) (lam : Fin s → ℂ), Function.Injective lam ∧ Set.range lam = spectrum ℂ A := by
  classical
  set S := A.charpoly.roots.toFinset
  refine ⟨S.card, fun i => (S.equivFin.symm i : ℂ),
    Subtype.val_injective.comp S.equivFin.symm.injective, ?_⟩
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    have := (S.equivFin.symm i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero] at this
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr this
  · intro hz
    have hS : z ∈ S := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    exact ⟨S.equivFin ⟨z, hS⟩, by simp⟩

/-- Helper (no book label, l06:thm:spectralmap): if every eigenvalue of a complex `A` lies inside
the radius, `f(A)` is defined (via the Jordan form). -/
theorem isMatFunDefined_of_spectrum_lt_powRadius (c : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) : IsMatFunDefined c A := by
  obtain ⟨s, lam, hlam, hσ⟩ := exists_injective_range_eq_spectrum A
  obtain ⟨Q, ev, k, h, M, -, -, hM, -, -, hA, -⟩ := jordan_form A lam hlam hσ
  have hJ := (matFun_jordanMatrix c (fun b => lam (ev b)) k h
    fun b => hr _ (hσ ▸ Set.mem_range_self _)).1
  exact (fun_similar c _ A M hM hA).1.mpr hJ

/-- `l06:thm:spectralmap` If `A` (real or complex) has eigenvalues `λ₁, …, λₙ` with multiplicity
and `r > |λᵢ|`, the eigenvalues of `f(A)` with multiplicity are `f(λ₁), …, f(λₙ)`:
`χ_{f(A)}(μ) = ∏ (μ - f(λᵢ))`, `σ(f(A)) = f(σ(A))`.
Stated for complex `A`; a real `A` with real coefficients is covered by `matFun_real_complex`
(`f(toℂ A) = toℂ f(A)`). DECISION: the theorem includes that `f(A)` is defined. -/
theorem spectral_mapping (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℂ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧
    (matFun c A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) ∧
    spectrum ℂ (matFun c A) = powSeriesFun c '' spectrum ℂ A := by
  have hspecA := mem_spectrum_iff_of_charpoly_eq_prod A mu hmu
  have hdef : IsMatFunDefined c A := isMatFunDefined_of_spectrum_lt_powRadius c A fun z hz => by
    obtain ⟨i, rfl⟩ := (hspecA z).mp hz
    exact hr i
  obtain ⟨U, hUU, hT, hTd⟩ := schur A mu hmu
  set T := Uᴴ * A * U
  have hUdet : IsUnit U.det := isUnit_det_of_left_inverse hUU
  have hUinv : U⁻¹ = Uᴴ := inv_eq_left_inv hUU
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hAT : A = U * T * U⁻¹ := by
    rw [hUinv]
    simp only [T, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  obtain ⟨hs1, hs2⟩ := fun_similar c T A U hUdet hAT
  have hTdef := hs1.mp hdef
  have hfT := (fprops c T hTdef).2.2.2.2.2 hT
    fun i => by rw [hTd]; exact hr i
  have hchar : (matFun c A).charpoly = (matFun c T).charpoly := by
    rw [hs2 hTdef, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
      nonsing_inv_mul U hUdet, Matrix.mul_one]
  have hchar' : (matFun c A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) := by
    rw [hchar, (triangular_eigenvalues (matFun c T) (Or.inl hfT.1)).1]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hfT.2, hTd]
  refine ⟨hdef, hchar', ?_⟩
  ext z
  rw [mem_spectrum_iff_of_charpoly_eq_prod _ _ hchar' z]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨mu i, (hspecA _).mpr ⟨i, rfl⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := (hspecA w).mp hw
    exact ⟨i, rfl⟩

/-- Helper (no book label, l06:cor:spectralmap): the eigenvalues of `g(A)` for a polynomial `g`
are the `g(λᵢ)`. -/
theorem charpoly_aeval_eq_prod (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (g : Polynomial ℂ) :
    (Polynomial.aeval A g).charpoly = ∏ i, (Polynomial.X - Polynomial.C (g.eval (mu i))) := by
  have h := (spectral_mapping A mu hmu (fun j => g.coeff j) fun i => by
    rw [powRadius_coeff_eq_top]; exact ENNReal.coe_lt_top).2.1
  rwa [(matFun_coeff_eq_aeval g A).2, powSeriesFun_coeff_eq_eval] at h

/-- Helper (no book label, l06:cor:spectralmap): an invertible matrix has `A⁻¹ = p(A)` for a
polynomial `p` with `p(z) = z⁻¹` at every eigenvalue `z`. -/
theorem exists_inv_eq_aeval {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A.det) :
    ∃ p : Polynomial K, A⁻¹ = Polynomial.aeval A p ∧
      ∀ z, A.charpoly.eval z = 0 → p.eval z = z⁻¹ := by
  have ha₀ : A.charpoly.coeff 0 ≠ 0 := by
    intro h0
    have := det_eq_sign_charpoly_coeff A
    rw [h0, mul_zero] at this
    exact hA.ne_zero this
  have hX := Polynomial.X_mul_divX_add A.charpoly
  refine ⟨Polynomial.C (-(A.charpoly.coeff 0)⁻¹) * A.charpoly.divX, ?_, fun z hz => ?_⟩
  · refine (inv_eq_right_inv ?_)
    have h1 := congrArg (Polynomial.aeval A) hX
    rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h1
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, eq_neg_of_add_eq_zero_left h1, smul_neg, smul_smul, neg_mul,
      inv_mul_cancel₀ ha₀, neg_smul, neg_neg, one_smul]
  · have h1 := congrArg (Polynomial.eval z) hX
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hz] at h1
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [zero_mul, zero_add] at h1
      exact ha₀ h1
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    field_simp
    linear_combination -h1

/-- Helper (no book label, l06:cor:spectralmap): the roots of `∏ (X - vᵢ)` are the `vᵢ`. -/
theorem roots_prod_X_sub_C_fin {K : Type*} [Field K] (v : Fin n → K) :
    (∏ i, (Polynomial.X - Polynomial.C (v i))).roots = Finset.univ.val.map v := by
  have h : Multiset.map (fun i => Polynomial.X - Polynomial.C (v i)) Finset.univ.val =
      Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Finset.univ.val.map v) := by
    rw [Multiset.map_map]
    rfl
  rw [Finset.prod_eq_multiset_prod, h, Polynomial.roots_multiset_prod_X_sub_C]

/-- `l06:cor:spectralmap` (part: (i)–(iii)) (i) the eigenvalues of `Aᵏ` are `λᵢᵏ` for `k ≥ 0`, and
for `k < 0` if `A` is invertible; (ii) those of `e^A` are `e^{λᵢ}`, `e^A` is invertible with
`(e^A)⁻¹ = e^{-A}`; (iii) `det e^A = e^{tr A}` and `tr f(A) = ∑ f(λᵢ)`.
Stated for complex `A`; a real `A` is covered by `matFun_real_complex` and `toℂ`.
DECISION: in (iii) `f` as in `l06:thm:spectralmap` (`r > |λᵢ|`). -/
theorem spectral_mapping_cor (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    (∀ k : ℕ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k))) ∧
    (IsUnit A.det →
      ∀ k : ℤ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k))) ∧
    (NormedSpace.exp A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (mu i))) ∧
    IsUnit (NormedSpace.exp A).det ∧ (NormedSpace.exp A)⁻¹ = NormedSpace.exp (-A) ∧
    (NormedSpace.exp A).det = Complex.exp A.trace ∧
    ∀ c : ℕ → ℂ, (∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) →
      (matFun c A).trace = ∑ i, powSeriesFun c (mu i) := by
  have hpow : ∀ k : ℕ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k)) := by
    intro k
    have := charpoly_aeval_eq_prod A mu hmu (Polynomial.X ^ k)
    simpa using this
  have hroot : ∀ i, A.charpoly.eval (mu i) = 0 := fun i =>
    (mem_spectrum_iff_charpoly_eval A (mu i)).mp ((mem_spectrum_iff_of_charpoly_eq_prod A mu hmu
        _).mpr ⟨i, rfl⟩)
  -- the exponential
  set ce : ℕ → ℂ := fun k => ((k.factorial : ℂ))⁻¹
  have hce : powRadius ce = ⊤ := (convergence_entire (𝕂 := ℂ)).2.1
  have hexpA : matFun ce A = NormedSpace.exp A :=
    (expm_spec (𝕂 := ℂ) A).2.2.2.2.1
  have hexpf : powSeriesFun ce = Complex.exp := by
    funext z
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
    simp [powSeriesFun, ce, smul_eq_mul]
  have hSM := spectral_mapping A mu hmu ce fun i => hce ▸ ENNReal.coe_lt_top
  rw [hexpA, hexpf] at hSM
  have hexpchar := hSM.2.1
  refine ⟨hpow, ?_, hexpchar, ?_, (Matrix.exp_neg A).symm, ?_, ?_⟩
  · intro hA k
    obtain ⟨p, hp, hpz⟩ := exists_inv_eq_aeval A hA
    rcases k with m | m
    · simpa using hpow m
    · rw [zpow_negSucc, ← inv_pow', hp, ← map_pow, charpoly_aeval_eq_prod A mu hmu]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Polynomial.eval_pow, hpz _ (hroot i), zpow_negSucc, inv_pow]
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A)
  · rw [det_eq_prod_roots_charpoly, hexpchar, roots_prod_X_sub_C_fin, trace_eq_sum_roots_charpoly,
      hmu,
      roots_prod_X_sub_C_fin, ← Finset.prod_eq_multiset_prod, ← Finset.sum_eq_multiset_sum,
      Complex.exp_sum]
  · intro c hc
    rw [trace_eq_sum_roots_charpoly, (spectral_mapping A mu hmu c hc).2.1, roots_prod_X_sub_C_fin,
      ← Finset.sum_eq_multiset_sum]

/-- `l06:cor:spectralmap` (part: (iv)) For real symmetric `A` and real `f` (`r > |λᵢ|`), `f(A)` is
symmetric, and positive definite iff `f(λᵢ) > 0` for all `i`.
DECISION: the (real) eigenvalues listed with multiplicity, `χ_A = ∏ (X - λᵢ)` over `ℝ`. -/
theorem spectral_mapping_symm (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (mu : Fin n → ℝ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℝ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A)ᵀ = matFun c A ∧ ((matFun c A).PosDef ↔ ∀ i, 0 < powSeriesFun c (mu i)) := by
  obtain ⟨U, hUU, hT, hTd⟩ := schur_real A mu hmu
  set T := Uᵀ * A * U
  have hUdet : IsUnit U.det := isUnit_det_of_left_inverse hUU
  have hUinv : U⁻¹ = Uᵀ := inv_eq_left_inv hUU
  have hUU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hUU
  have hTsym : Tᵀ = T := by
    simp only [T, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc]
  have hTdiag : T = diagonal mu := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [diagonal_apply_ne _ (ne_of_lt h), ← hTsym, transpose_apply]
      exact hT j i h
    · rw [diagonal_apply_eq, hTd]
    · rw [diagonal_apply_ne _ (ne_of_gt h)]
      exact hT i j h
  have hAeq : A = U * diagonal mu * U⁻¹ := by
    rw [← hTdiag, hUinv]
    simp only [T, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
    rw [Matrix.mul_assoc, hUU', Matrix.mul_one]
  obtain ⟨-, -, hf⟩ := fun_diag c A U mu hUdet hAeq hr
  have hsym : (matFun c A)ᵀ = matFun c A := by
    rw [hf, hUinv, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  refine ⟨hsym, ?_⟩
  have hchar : (matFun c A).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) := by
    rw [hf, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, nonsing_inv_mul U hUdet,
      Matrix.mul_one, charpoly_diagonal]
  exact (definite_eigenvalue_test (matFun c A) hsym _ hchar).1

section MatrixLog

/-- Helper (no book label, l08:lem:log): sums `∑ aⱼ Xᶠ⁽ʲ⁾` of powers of one matrix
commute. -/
theorem commute_sum_smul_pow (X : Matrix (Fin n) (Fin n) ℂ) (s s' : Finset ℕ) (a b : ℕ → ℝ)
    (f g : ℕ → ℕ) :
    Commute (∑ j ∈ s, a j • X ^ f j) (∑ j ∈ s', b j • X ^ g j) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ =>
    ((Commute.pow_pow_self X _ _).smul_left _).smul_right _

/-- Helper (no book label, l08:lem:log): the finite logarithm series of a unipotent
matrix, `exp(∑_{j<K} (-1)ʲ/(j+1) X^{j+1}) = I + X` when `X^K = 0`. Proof: `Q(t) = (I + tX)⁻¹ =
∑ (-tX)ʲ` and `L(t) = ∑ (-1)ʲ t^{j+1}/(j+1) X^{j+1}` give `(Q e^L)' = 0`. -/
theorem exp_log_one_add_of_pow_eq_zero (X : Matrix (Fin n) (Fin n) ℂ) {K : ℕ} (hK : 0 < K)
    (hX : X ^ K = 0) :
    NormedSpace.exp (∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j / (j + 1)) • X ^ (j + 1)) = 1 + X := by
  set L : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j / (j + 1) * t ^ (j + 1)) • X ^ (j + 1) with hLdef
  set Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
    ∑ j ∈ Finset.range K, ((-t) ^ j) • X ^ j with hQdef
  set E : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => NormedSpace.exp (L t) with hEdef
  -- `Q t = (1 + tX)⁻¹`
  have hQ1 : ∀ t : ℝ, Q t * (1 + t • X) = 1 := by
    intro t
    have h := geom_sum_mul_neg ((-t) • X) K
    have e1 : 1 - (-t) • X = 1 + t • X := by rw [neg_smul, sub_neg_eq_add]
    have e2 : ((-t) • X) ^ K = 0 := by rw [smul_pow, hX, smul_zero]
    rw [e1, e2, sub_zero] at h
    simp only [smul_pow] at h
    exact h
  have hQ1' : ∀ t : ℝ, (1 + t • X) * Q t = 1 := by
    intro t
    have h := mul_neg_geom_sum ((-t) • X) K
    have e1 : 1 - (-t) • X = 1 + t • X := by rw [neg_smul, sub_neg_eq_add]
    have e2 : ((-t) • X) ^ K = 0 := by rw [smul_pow, hX, smul_zero]
    rw [e1, e2, sub_zero] at h
    simp only [smul_pow] at h
    exact h
  have hQd : ∀ t, DifferentiableAt ℝ Q t := fun t => by
    simp only [hQdef]; fun_prop
  -- `Q' = -Q X Q`
  have hQ' : ∀ t, HasDerivAt Q (-(Q t * X * Q t)) t := by
    intro t
    have hd := (hQd t).hasDerivAt
    have hp := hd.mul (((hasDerivAt_id' t).smul_const X).const_add 1)
    have hc : HasDerivAt (fun s => Q s * (1 + s • X)) 0 t := by
      simp only [hQ1]; exact hasDerivAt_const _ _
    have e := hp.unique hc
    simp only [one_smul] at e
    have e' : deriv Q t * (1 + t • X) = -(Q t * X) := eq_neg_of_add_eq_zero_left e
    have : deriv Q t = -(Q t * X * Q t) := by
      calc deriv Q t = deriv Q t * ((1 + t • X) * Q t) := by rw [hQ1', Matrix.mul_one]
        _ = (deriv Q t * (1 + t • X)) * Q t := by rw [Matrix.mul_assoc]
        _ = -(Q t * X * Q t) := by rw [e', neg_mul]
    rw [← this]; exact hd
  -- `L' = X Q`
  have hL' : ∀ t, HasDerivAt L (X * Q t) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.range K) fun j _ =>
      ((hasDerivAt_pow (j + 1) t).const_mul ((-1 : ℝ) ^ j / (j + 1))).smul_const (X ^ (j + 1))
    refine h.congr_deriv ?_
    rw [hQdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, ← pow_succ', neg_pow]
    congr 1
    push_cast
    field_simp
    ring
  have hcomm : ∀ s t, Commute (L s - L t) (L t) := fun s t =>
    (commute_sum_smul_pow X _ _ _ _ _ _).sub_left (commute_sum_smul_pow X _ _ _ _ _ _)
  -- `E' = X Q E`
  have hE' : ∀ t, HasDerivAt E (X * Q t * E t) t := by
    intro t
    have hfun : E = fun s => NormedSpace.exp (L s - L t) * E t := by
      funext s
      rw [hEdef, ← Matrix.exp_add_of_commute _ _ (hcomm s t), sub_add_cancel]
    have h0 : HasFDerivAt NormedSpace.exp (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] _) (L t - L t) := by
      rw [sub_self]; exact hasFDerivAt_exp_zero
    have h1 := h0.comp_hasDerivAt t ((hL' t).sub_const (L t))
    have h2 := h1.mul_const (E t)
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => congrFun hfun s)
  -- `h = Q E` is constant
  have hh : ∀ t, HasDerivAt (fun s => Q s * E s) 0 t := by
    intro t
    have h := (hQ' t).mul (hE' t)
    refine h.congr_deriv ?_
    simp only [Matrix.mul_assoc, neg_mul]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 1 0
  have hQ0 : Q 0 = 1 := by
    simp only [hQdef, neg_zero]
    rw [Finset.sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb, zero_smul])
      (fun h => absurd (Finset.mem_range.2 hK) h)]
    simp
  have hE0 : E 0 = 1 := by
    simp [hEdef, hLdef]
  simp only [hQ0, hE0, Matrix.mul_one] at hconst
  have hL1 : L 1 = ∑ j ∈ Finset.range K, ((-1 : ℝ) ^ j / (j + 1)) • X ^ (j + 1) := by
    simp [hLdef]
  rw [← hL1]
  change E 1 = 1 + X
  calc E 1 = (1 + (1 : ℝ) • X) * (Q 1 * E 1) := by rw [← Matrix.mul_assoc, hQ1', Matrix.one_mul]
    _ = 1 + X := by rw [hconst, Matrix.mul_one, one_smul]

/-- Helper (no book label, l08:lem:log): `exp(cI) = e^c I` for complex `c`. -/
theorem exp_smul_one_complex (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.exp c • 1 := by
  have hf : Continuous (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) := by
    rw [Algebra.algebraMap_eq_smul_one']; fun_prop
  have h := NormedSpace.map_exp (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) hf c
  simp only [Algebra.algebraMap_eq_smul_one] at h
  refine h.symm.trans ?_
  rw [← Complex.exp_eq_exp_ℂ]

/-- Helper (no book label, l08:lem:log): a Jordan block `J_k(μ)`, `μ ≠ 0`, has a
logarithm `(log μ)I + ∑ (-1)ʲ/(j+1) (N/μ)^{j+1}` (`N = J_k(0)`). -/
theorem exists_exp_eq_jordanBlock (k : ℕ) (μ : ℂ) (hμ : μ ≠ 0) :
    ∃ Λ : Matrix (Fin k) (Fin k) ℂ, NormedSpace.exp Λ = jordanBlock k μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨0, Subsingleton.elim _ _⟩
  set N := jordanBlock k (0 : ℂ)
  have hN : N ^ k = 0 := jordanBlock_zero_pow_eq_zero k k le_rfl
  have hX : (μ⁻¹ • N) ^ k = 0 := by rw [smul_pow, hN, smul_zero]
  refine ⟨Complex.log μ • (1 : Matrix (Fin k) (Fin k) ℂ) +
    ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ j / (j + 1)) • (μ⁻¹ • N) ^ (j + 1), ?_⟩
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), exp_smul_one_complex,
    exp_log_one_add_of_pow_eq_zero _ hk hX, Complex.exp_log hμ, smul_one_mul, smul_add, smul_smul,
    mul_inv_cancel₀ hμ, one_smul, jordanBlock_eq_smul_one_add]

/-- `l08:lem:log` Every invertible `M ∈ ℂ^{n×n}` has a logarithm: a matrix `Λ ∈ ℂ^{n×n}` with
`e^Λ = M`.
DECISION: `e^Λ` is `NormedSpace.exp Λ`; complex matrices (the book's statement). -/
theorem exists_exp_eq_of_isUnit_det (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp Λ = M := by
  obtain ⟨s, lam, hlam, hσ⟩ := exists_injective_range_eq_spectrum M
  obtain ⟨q, ev, k, h, P, -, -, hP, -, -, hA, -⟩ := jordan_form M lam hlam hσ
  have hne : ∀ b, lam (ev b) ≠ 0 := by
    intro b h0
    have hmem : lam (ev b) ∈ spectrum ℂ M := hσ ▸ Set.mem_range_self _
    rw [h0, spectrum.zero_mem_iff] at hmem
    exact hmem ((Matrix.isUnit_iff_isUnit_det M).2 hM)
  choose Λb hΛb using fun b => exists_exp_eq_jordanBlock (k b) (lam (ev b)) (hne b)
  set e := finSigmaFinEquiv.trans (finCongr h)
  have hre : NormedSpace.exp (Matrix.reindex e e (Matrix.blockDiagonal' Λb)) =
      Matrix.reindex e e (NormedSpace.exp (Matrix.blockDiagonal' Λb)) := by
    have hc : Continuous fun x : Matrix (Σ b, Fin (k b)) (Σ b, Fin (k b)) ℂ =>
        Matrix.reindex e e x := continuous_id.matrix_reindex e e
    exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.toRingHom hc _).symm
  refine ⟨P * Matrix.reindex e e (Matrix.blockDiagonal' Λb) * P⁻¹, ?_⟩
  have hb : NormedSpace.exp Λb = fun b => jordanBlock (k b) (lam (ev b)) := by
    funext b; rw [← hΛb b]; exact congrFun (Pi.exp_def Λb) b
  rw [Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det P).2 hP), hre,
    Matrix.exp_blockDiagonal', hb]
  rw [hA]
  rfl

end MatrixLog

end LinearSystems

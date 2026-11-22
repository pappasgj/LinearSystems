/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.InnerProduct
import LinearSystems.Foundations.Probability

/-!
# LinearEstimation

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 24 statements (`LinearSystemsBook/Ch24.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

open ProbabilityTheory

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `mse` (book l24:def:mse; module `Estimation/LinearEstimation`):
the mean-square error
`J(φ) = E[‖φ(y) - x‖₂²]` of an estimator `φ : ℝᵐ → ℝⁿ` of `x` from `y` (Euclidean, as a dot
product). It is `0` (junk) when the squared error is not integrable. -/
noncomputable def mse (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) : ℝ :=
  ∫ ω, (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)

/-- Dictionary entry `IsMMSEEstimator` (book l24:def:mmse;
module `Estimation/LinearEstimation`):
`φ` minimizes the mean-square error over all (Borel measurable) estimators with finite
mean-square error, and has finite mean-square error itself. -/
def IsMMSEEstimator (φ : (Fin m → ℝ) → Fin n → ℝ) (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) :
    Prop :=
  Measurable φ ∧ Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) ∧
    ∀ ψ : (Fin m → ℝ) → Fin n → ℝ, Measurable ψ →
      Integrable (fun ω => (ψ (y ω) - x ω) ⬝ᵥ (ψ (y ω) - x ω)) → mse φ x y ≤ mse ψ x y

/-- `l24:def:mse` For random vectors `x ∈ ℝⁿ`, `y ∈ ℝᵐ` with finite second moments, the
mean-square error of an estimator `φ : ℝᵐ → ℝⁿ` is `J(φ) = E[‖φ(y) - x‖₂²]`; its error covariance is
`E[(e - E[e])(e - E[e])ᵀ]`, `e = φ(y) - x`; it is unbiased if `E[e] = 0`, that is, if
`E[φ(y)] = E[x]`; a linear estimator is `φ(y) = Ly + m`.
DECISION: `J` is the `mse` (a dot product); the error covariance is `covMat` of the error;
"unbiased" is `meanVec e = 0`, its equivalence with `E[φ(y)] = E[x]` stated when `φ(y)` has finite
second moments; linear estimators are written `fun η => L *ᵥ η + d` throughout (no definition). -/
theorem mse_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (φ : (Fin m → ℝ) → Fin n → ℝ) :
    let e : Ω → Fin n → ℝ := fun ω => φ (y ω) - x ω
    mse φ x y = ∫ ω, (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω) ∧
    (∀ i j, covMat e i j = ∫ ω, (e ω i - meanVec e i) * (e ω j - meanVec e j)) ∧
    (HasFiniteSecondMoments (fun ω => φ (y ω)) →
      (meanVec e = 0 ↔ meanVec (fun ω => φ (y ω)) = meanVec x)) := by
  refine ⟨rfl, fun i j => rfl, fun hφ => ?_⟩
  have key : meanVec (fun ω => φ (y ω) - x ω) =
      meanVec (fun ω => φ (y ω)) - meanVec x := by
    funext i
    simp only [meanVec, Pi.sub_apply]
    exact integral_sub ((hφ i).integrable one_le_two) ((_hx i).integrable one_le_two)
  change meanVec (fun ω => φ (y ω) - x ω) = 0 ↔ _
  rw [key, sub_eq_zero]

/-- `l24:pro:linmeas` If `x ∈ ℝⁿ` (mean `μ_x`, covariance `Σ_x`) and `v ∈ ℝᵐ` (mean `v̄`, covariance
`Σ_v`) are uncorrelated and `y = Cx + v`, then `μ_y = Cμ_x + v̄`, `Σ_xy = Σ_xCᵀ`,
`Σ_y = CΣ_xCᵀ + Σ_v`.
DECISION: `x`, `v` have finite second moments (so that the moments exist). -/
theorem linearMeasurement_moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    meanVec y = C *ᵥ meanVec x + meanVec v ∧ crossCovMat x y = covMat x * Cᵀ ∧
      covMat y = C * covMat x * Cᵀ + covMat v := by
  intro y
  have hCx : HasFiniteSecondMoments (fun ω => C *ᵥ x ω + 0) := _hx.affine C 0
  have e : y = fun ω => (C *ᵥ x ω + 0) + v ω := by funext ω; simp [y]
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [meanVec_add' hCx _hv, meanVec_affine _hx, add_zero]
  · rw [crossCovMat_add_right' _hx hCx _hv, crossCovMat_affine_right _hx _hx, _hxv, add_zero]
    rfl
  · have hvx : crossCovMat v x = 0 := by rw [crossCovMat_comm, _hxv, transpose_zero]
    rw [covMat_add' hCx _hv, covMat_eq_crossCovMat (fun ω => C *ᵥ x ω + 0),
      crossCovMat_affine _hx _hx, crossCovMat_affine_left _hx _hv, crossCovMat_affine_right _hv _hx,
      _hxv, hvx]
    simp [covMat_eq_crossCovMat]

/-- Helper (no book label, l24:lem:errorcov): moments of the error `Ly + d - x`. -/
lemma covMat_affine_sub [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    HasFiniteSecondMoments (fun ω => L *ᵥ y ω + d - x ω) ∧
    meanVec (fun ω => L *ᵥ y ω + d - x ω) = L *ᵥ meanVec y + d - meanVec x ∧
    covMat (fun ω => L *ᵥ y ω + d - x ω) = L * covMat y * Lᵀ - L * (crossCovMat x y)ᵀ -
      crossCovMat x y * Lᵀ + covMat x := by
  have e : (fun ω => L *ᵥ y ω + d - x ω) =
      fun ω => (L *ᵥ y ω + d) + ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ω + 0) := by
    funext ω; simp [neg_mulVec, sub_eq_add_neg]
  have hu := hy.affine L d
  have hw := hx.affine (-1 : Matrix (Fin n) (Fin n) ℝ) 0
  rw [e]
  refine ⟨hu.add' hw, ?_, ?_⟩
  · rw [meanVec_add' hu hw, meanVec_affine hy, meanVec_affine hx]
    simp [neg_mulVec, sub_eq_add_neg]
  · rw [covMat_add' hu hw, covMat_eq_crossCovMat (fun ω => L *ᵥ y ω + d),
      covMat_eq_crossCovMat (fun ω => (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ω + 0),
      crossCovMat_affine hy hy, crossCovMat_affine hy hx, crossCovMat_affine hx hy,
      crossCovMat_affine hx hx, crossCovMat_comm x y]
    simp only [transpose_neg, transpose_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
      Matrix.one_mul, neg_neg, covMat_eq_crossCovMat]
    abel

/-- `l24:lem:errorcov` With `Σ_y > 0` and `L⋆ = Σ_xyΣ_y⁻¹`, the error `e = Ly + m - x` of a linear
estimator has mean `Lμ_y + m - μ_x` and covariance
`(L - L⋆)Σ_y(L - L⋆)ᵀ + Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. -/
theorem affineEstimator_errorCov [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let e : Ω → Fin n → ℝ := fun ω => L *ᵥ y ω + d - x ω
    meanVec e = L *ᵥ meanVec y + d - meanVec x ∧
      covMat e = (L - Ls) * covMat y * (L - Ls)ᵀ +
        (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) := by
  intro Ls e
  obtain ⟨-, hm, hc⟩ := covMat_affine_sub _hx _hy L d
  refine ⟨hm, ?_⟩
  change covMat (fun ω => L *ᵥ y ω + d - x ω) = _
  rw [hc]
  have hu : IsUnit (covMat y).det := (isUnit_iff_isUnit_det _).mp _hSy.isUnit
  have hSit : (covMat y)⁻¹ᵀ = (covMat y)⁻¹ := by
    rw [transpose_nonsing_inv, covMat_transpose]
  simp only [Ls, transpose_sub, transpose_mul, hSit, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
  abel

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`E[eᵀe] = Tr Σ_e + μ_eᵀμ_e`. -/
lemma integral_dotProduct_self_eq [IsProbabilityMeasure (volume : Measure Ω)]
    {e : Ω → Fin n → ℝ} (he : HasFiniteSecondMoments e) :
    ∫ ω, e ω ⬝ᵥ e ω = trace (covMat e) + meanVec e ⬝ᵥ meanVec e := by
  simp only [dotProduct, trace, diag]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω => e ω i * e ω i) := fun i _ => (he i).integrable_mul (he i)
  rw [integral_finsetSum _ hint, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv := variance_eq_sub (he i)
  rw [variance_eq_integral (he i).aemeasurable] at hv
  have hc : covMat e i i = ∫ ω, (e ω i - meanVec e i) ^ 2 := by
    simp only [covMat, of_apply, pow_two]
  rw [hc]
  change ∫ a, e a i * e a i = (∫ ω, (e ω i - ∫ x, e x i) ^ 2) + (∫ x, e x i) * ∫ x, e x i
  rw [hv]
  simp only [Pi.pow_apply, pow_two]
  ring

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`Tr(MSMᵀ) ≥ 0` for `S ≥ 0`. -/
lemma trace_mul_mul_transpose_nonneg {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosSemidef)
    (M : Matrix (Fin n) (Fin m) ℝ) : 0 ≤ trace (M * S * Mᵀ) := by
  have h := hS.mul_mul_conjTranspose_same M
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact h.trace_nonneg

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`Tr(MSMᵀ) = 0` with `S > 0` forces `M = 0`. -/
lemma eq_zero_of_trace_mul_mul_transpose {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {M : Matrix (Fin n) (Fin m) ℝ} (h : trace (M * S * Mᵀ) = 0) : M = 0 := by
  have hterm : ∀ i, (M * S * Mᵀ) i i = (fun j => M i j) ⬝ᵥ (S *ᵥ fun j => M i j) := by
    intro i
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hnn : ∀ i, 0 ≤ (M * S * Mᵀ) i i := fun i => by
    rw [hterm]; simpa using hS.posSemidef.dotProduct_mulVec_nonneg (fun j => M i j)
  have h0 : ∀ i, (M * S * Mᵀ) i i = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp h i (Finset.mem_univ _)
  ext i j
  by_contra hne
  have hr : (fun j => M i j) ≠ 0 := fun hz => hne (congrFun hz j)
  have := hS.dotProduct_mulVec_pos hr
  rw [star_trivial, ← hterm, h0] at this
  exact lt_irrefl _ this

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`vᵀv ≥ 0`. -/
lemma dotProduct_self_nonneg' (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
mean-square error of an affine estimator. -/
lemma mse_affine_eq [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y)
    (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    mse (fun η => L *ᵥ η + d) x y = trace (covMat fun ω => L *ᵥ y ω + d - x ω) +
      (L *ᵥ meanVec y + d - meanVec x) ⬝ᵥ (L *ᵥ meanVec y + d - meanVec x) := by
  obtain ⟨he, hm, -⟩ := covMat_affine_sub hx hy L d
  rw [← hm]
  exact integral_dotProduct_self_eq he

/-- Helper (no book label, l24:thm:mvle, l24:pro:orthogonality):
`Cov(Ly + d - x, y) = LΣ_y - Σ_xy`. -/
lemma crossCovMat_affine_sub_left [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    crossCovMat (fun ω => L *ᵥ y ω + d - x ω) y = L * covMat y - crossCovMat x y := by
  have e : (fun ω => L *ᵥ y ω + d - x ω) =
      fun ω => (L *ᵥ y ω + d) + ((-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ω + 0) := by
    funext ω; simp [neg_mulVec, sub_eq_add_neg]
  rw [e, crossCovMat_add_left' (hy.affine L d) (hx.affine _ 0) hy,
    crossCovMat_affine_left hy hy, crossCovMat_affine_left hx hy]
  simp [covMat_eq_crossCovMat, sub_eq_add_neg]

/-- `l24:thm:mvle` For `x`, `y` with finite second moments and `Σ_y > 0`, put `L⋆ = Σ_xyΣ_y⁻¹`,
`x̂ = μ_x + L⋆(y - μ_y)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. (i) `x̂` is unbiased with error covariance `Λ`,
`0 ≤ Λ ≤ Σ_x`; (ii) every linear estimator `Ly + m` has error covariance `≥ Λ`, with equality iff
`L = L⋆`; (iii) `x̂` is the unique minimizer of the mean-square error among linear estimators, and
its mean-square error is `Tr Λ`.
DECISION: `x̂` is the linear estimator `φ⋆(η) = μ_x + L⋆(η - μ_y)`; "unique minimizer among linear
estimators": a linear estimator `η ↦ Lη + d` with the same mean-square error is `φ⋆` (as a
function). -/
theorem minVarianceLinearEstimator_spec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let Λ := covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    let e : Ω → Fin n → ℝ := fun ω => φs (y ω) - x ω
    -- (i)
    (meanVec e = 0 ∧ covMat e = Λ ∧ Λ.PosSemidef ∧ (covMat x - Λ).PosSemidef) ∧
    -- (ii)
    (∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      (covMat (fun ω => L *ᵥ y ω + d - x ω) - Λ).PosSemidef ∧
      (covMat (fun ω => L *ᵥ y ω + d - x ω) = Λ ↔ L = Ls)) ∧
    -- (iii)
    (∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      mse φs x y ≤ mse (fun η => L *ᵥ η + d) x y ∧
      (mse (fun η => L *ᵥ η + d) x y = mse φs x y → (fun η => L *ᵥ η + d) = φs)) ∧
    mse φs x y = trace Λ := by
  intro Ls Λ φs e
  set d0 := meanVec x - Ls *ᵥ meanVec y with hd0
  have hφ : φs = fun η => Ls *ᵥ η + d0 := by
    funext η; simp only [φs, d0, mulVec_sub]; abel
  have he : e = fun ω => Ls *ᵥ y ω + d0 - x ω := by
    funext ω; simp only [e, hφ]
  have hcov : ∀ L d, covMat (fun ω => L *ᵥ y ω + d - x ω) =
      (L - Ls) * covMat y * (L - Ls)ᵀ + Λ := fun L d =>
    (affineEstimator_errorCov x y _hx _hy _hSy L d).2
  have hm0 : Ls *ᵥ meanVec y + d0 - meanVec x = 0 := by simp only [d0]; abel
  have hΛ : covMat e = Λ := by rw [he, hcov, sub_self]; simp
  have hmse : ∀ L d, mse (fun η => L *ᵥ η + d) x y =
      trace ((L - Ls) * covMat y * (L - Ls)ᵀ) + trace Λ +
        (L *ᵥ meanVec y + d - meanVec x) ⬝ᵥ (L *ᵥ meanVec y + d - meanVec x) := by
    intro L d; rw [mse_affine_eq _hx _hy, hcov, trace_add]
  have hmseφ : mse φs x y = trace Λ := by
    rw [hφ, hmse, hm0, sub_self]; simp
  refine ⟨⟨?_, hΛ, ?_, ?_⟩, fun L d => ⟨?_, ?_⟩, fun L d => ⟨?_, ?_⟩, hmseφ⟩
  · rw [he, (covMat_affine_sub _hx _hy Ls d0).2.1, hm0]
  · rw [← hΛ]; exact covMat_posSemidef (he ▸ (covMat_affine_sub _hx _hy Ls d0).1)
  · have : covMat x - Λ = crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ := by
      simp only [Λ, sub_sub_cancel]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSy.inv.posSemidef.mul_mul_conjTranspose_same (crossCovMat x y)
  · rw [hcov, add_sub_cancel_right]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSy.posSemidef.mul_mul_conjTranspose_same (L - Ls)
  · rw [hcov]
    constructor
    · intro h
      have h0 : (L - Ls) * covMat y * (L - Ls)ᵀ = 0 := add_eq_right.mp h
      have := eq_zero_of_trace_mul_mul_transpose _hSy (by rw [h0, trace_zero])
      exact sub_eq_zero.mp this
    · intro h; rw [h, sub_self]; simp
  · rw [hmseφ, hmse, add_assoc]
    have h1 := trace_mul_mul_transpose_nonneg _hSy.posSemidef (L - Ls)
    have h2 := dotProduct_self_nonneg' (L *ᵥ meanVec y + d - meanVec x)
    linarith
  · intro h
    rw [hmseφ, hmse] at h
    have h1 := trace_mul_mul_transpose_nonneg _hSy.posSemidef (L - Ls)
    have h2 := dotProduct_self_nonneg' (L *ᵥ meanVec y + d - meanVec x)
    have ht : trace ((L - Ls) * covMat y * (L - Ls)ᵀ) = 0 := by linarith
    have hd : (L *ᵥ meanVec y + d - meanVec x) ⬝ᵥ (L *ᵥ meanVec y + d - meanVec x) = 0 := by
      linarith
    have hL : L = Ls := sub_eq_zero.mp (eq_zero_of_trace_mul_mul_transpose _hSy ht)
    have hdd : d = d0 := by
      have := dotProduct_self_eq_zero.mp hd
      rw [hL] at this
      simp only [d0]
      rw [← sub_eq_zero, ← this]; abel
    rw [hφ, hL, hdd]

/-- `l24:pro:orthogonality` The estimator `x̂` of `l24:thm:mvle` is the unique unbiased linear
estimator whose error is uncorrelated with the measurement: `E[(x̂ - x)(y - μ_y)ᵀ] = 0`.
DECISION: hypotheses of `l24:thm:mvle`; uniqueness: an unbiased linear estimator `η ↦ Lη + d` with
`E[(Ly + d - x)(y - μ_y)ᵀ] = 0` is `φ⋆` (as a function). -/
theorem linearEstimator_orthogonality [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    meanVec (fun ω => φs (y ω) - x ω) = 0 ∧
    Matrix.of (fun i j => ∫ ω, (φs (y ω) - x ω) i * (y ω j - meanVec y j)) = 0 ∧
    ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0 →
      Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) = 0 →
      (fun η => L *ᵥ η + d) = φs := by
  intro Ls φs
  set d0 := meanVec x - Ls *ᵥ meanVec y with hd0
  have hφ : φs = fun η => Ls *ᵥ η + d0 := by
    funext η; simp only [φs, d0, mulVec_sub]; abel
  have hu : IsUnit (covMat y).det := (isUnit_iff_isUnit_det _).mp _hSy.isUnit
  have hof : ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0 →
      Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) =
        L * covMat y - crossCovMat x y := by
    intro L d h
    rw [← crossCovMat_affine_sub_left _hx _hy L d]
    ext i j
    simp only [crossCovMat, of_apply, h, Pi.zero_apply, sub_zero]
  have hm : ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = L *ᵥ meanVec y + d - meanVec x :=
    fun L d => (covMat_affine_sub _hx _hy L d).2.1
  have hm0 : meanVec (fun ω => φs (y ω) - x ω) = 0 := by
    simp only [hφ]; rw [hm]; simp only [d0]; abel
  have hfe : (fun ω => φs (y ω) - x ω) = fun ω => Ls *ᵥ y ω + d0 - x ω := by
    funext ω; simp only [hφ]
  refine ⟨hm0, ?_, fun L d h1 h2 => ?_⟩
  · have := hof Ls d0 (hfe ▸ hm0)
    simp only [hφ]
    rw [this]
    simp only [Ls, nonsing_inv_mul_cancel_right _ _ hu, sub_self]
  · rw [hof L d h1, sub_eq_zero] at h2
    have hL : L = Ls := by
      simp only [Ls, ← h2, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
    have hdd : d = d0 := by
      rw [hm, hL] at h1
      simp only [d0]
      rw [← sub_eq_zero, ← h1]; abel
    rw [hφ, hL, hdd]

/-- `l24:thm:linmeas` For `x`, `v`, `y = Cx + v` as in `l24:pro:linmeas` with `CΣ_xCᵀ + Σ_v > 0`,
the minimum-variance linear estimator of `x` from `y` is `x̂ = μ_x + L(y - Cμ_x - v̄)`,
`L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, with error covariance
`Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x ≤ Σ_x`.
DECISION: "is the minimum-variance linear estimator" is: `L` and `Λ` are the `L⋆` and `Λ` of
`l24:thm:mvle` for this pair, and `x̂(y)` is its estimate; the error covariance is stated directly.
"Which holds whenever `Σ_v > 0`" is `linmeas_posDef`. -/
theorem linearMeasurement_estimator [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ)
    (_hpos : (C * covMat x * Cᵀ + covMat v).PosDef) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    let L := covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹
    let Λ := covMat x - covMat x * Cᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * C * covMat x
    let xh : Ω → Fin n → ℝ := fun ω => meanVec x + L *ᵥ (y ω - C *ᵥ meanVec x - meanVec v)
    crossCovMat x y * (covMat y)⁻¹ = L ∧
    covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ = Λ ∧
    (∀ ω, meanVec x + (crossCovMat x y * (covMat y)⁻¹) *ᵥ (y ω - meanVec y) = xh ω) ∧
    covMat (fun ω => xh ω - x ω) = Λ ∧ (covMat x - Λ).PosSemidef := by
  intro y L Λ xh
  obtain ⟨hmy0, hxy0, hSy0⟩ := linearMeasurement_moments x v _hx _hv _hxv C
  have hmy : meanVec y = C *ᵥ meanVec x + meanVec v := hmy0
  have hxy : crossCovMat x y = covMat x * Cᵀ := hxy0
  have hSy : covMat y = C * covMat x * Cᵀ + covMat v := hSy0
  have hy : HasFiniteSecondMoments y := by
    have h := (_hx.affine C 0).add' _hv
    simpa [y] using h
  have hSxt : (covMat x)ᵀ = covMat x := covMat_transpose x
  have hN := _hpos
  rw [← hSy] at hN
  have hu : IsUnit (covMat y).det := (isUnit_iff_isUnit_det _).mp hN.isUnit
  have hSit : (covMat y)⁻¹ᵀ = (covMat y)⁻¹ := by rw [transpose_nonsing_inv, covMat_transpose]
  have h1 : crossCovMat x y * (covMat y)⁻¹ = L := by simp only [L, hxy, hSy]
  have h2 : covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ = Λ := by
    simp only [Λ, hxy, hSy, transpose_mul, hSxt, transpose_transpose, Matrix.mul_assoc]
  have h3 : ∀ ω, meanVec x + (crossCovMat x y * (covMat y)⁻¹) *ᵥ (y ω - meanVec y) = xh ω := by
    intro ω; simp only [xh, h1, hmy, sub_add_eq_sub_sub]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · have e : (fun ω => xh ω - x ω) = fun ω => L *ᵥ y ω + (meanVec x - L *ᵥ meanVec y) - x ω := by
      funext ω; rw [← h3 ω, ← h1, mulVec_sub]; abel
    rw [e, (covMat_affine_sub _hx hy L _).2.2, ← h2, ← h1]
    simp only [transpose_mul, hSit, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
    abel
  · have : covMat x - Λ = (C * covMat x)ᵀ * (C * covMat x * Cᵀ + covMat v)⁻¹ * (C * covMat x) := by
      simp only [Λ, transpose_mul, hSxt, Matrix.mul_assoc, sub_sub_cancel]
    rw [this]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hpos.inv.posSemidef.conjTranspose_mul_mul_same (C * covMat x)

/-- `l24:thm:linmeas` (part: `Σ_v > 0` suffices) `CΣ_xCᵀ + Σ_v > 0` holds whenever `Σ_v > 0`. -/
theorem linearMeasurement_estimator_posDef [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSv : (covMat v).PosDef) :
    (C * covMat x * Cᵀ + covMat v).PosDef := by
  have h := (covMat_posSemidef _hx).mul_mul_conjTranspose_same C
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact PosDef.posSemidef_add h _hSv

/-- `l24:pro:information` For `Σ_x > 0`, `Σ_v > 0`, the gain and error covariance of
`l24:thm:linmeas` are `L = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹CᵀΣ_v⁻¹` and `Λ = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹`, so
`Λ⁻¹ = Σ_x⁻¹ + CᵀΣ_v⁻¹C` and `L = ΛCᵀΣ_v⁻¹`.
DECISION: a matrix identity, for any `Σ_x = Σ_xᵀ > 0`, `Σ_v = Σ_vᵀ > 0` (the random vectors only
supply these matrices). -/
theorem linearMeasurement_information_form (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ ∧ Λ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ ∧
      Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C ∧ L = Λ * Cᵀ * Sv⁻¹ := by
  intro L Λ
  have hCSC : (C * Sx * Cᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSx.posSemidef.mul_mul_conjTranspose_same C
  have hN : (C * Sx * Cᵀ + Sv).PosDef := PosDef.posSemidef_add hCSC _hSv
  have hSxi : Sx⁻¹.PosDef := _hSx.inv
  have hSvi : Sv⁻¹.PosDef := _hSv.inv
  have hCSvC : (Cᵀ * Sv⁻¹ * C).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hSvi.posSemidef.conjTranspose_mul_mul_same C
  have hM : (Cᵀ * Sv⁻¹ * C + Sx⁻¹).PosDef := PosDef.posSemidef_add hCSvC hSxi
  obtain ⟨_⟩ := _hSx.isUnit.nonempty_invertible
  obtain ⟨_⟩ := _hSv.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hN.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hM.isUnit.nonempty_invertible
  have hΛ : Λ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ := by
    have hw := add_mul_mul_inv_eq_sub (A := Sx⁻¹) (U := Cᵀ) (C := Sv⁻¹) (V := C)
      (isUnit_nonsing_inv_iff.mpr _hSx.isUnit) (isUnit_nonsing_inv_iff.mpr _hSv.isUnit)
      (by rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm]; exact hN.isUnit)
    rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm Sv] at hw
    rw [add_comm, hw]
  have hΛi : Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C := by
    rw [hΛ, inv_inv_of_invertible, add_comm]
  have hpush : (Cᵀ * Sv⁻¹ * C + Sx⁻¹) * (Sx * Cᵀ) = Cᵀ * Sv⁻¹ * (C * Sx * Cᵀ + Sv) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, inv_mul_of_invertible,
      Matrix.mul_one, inv_mul_cancel_left_of_invertible]
  have hL : L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ := by
    have : Sx * Cᵀ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * (Cᵀ * Sv⁻¹ * (C * Sx * Cᵀ + Sv)) := by
      rw [← hpush, ← Matrix.mul_assoc, inv_mul_of_invertible, Matrix.one_mul]
    simp only [L]
    rw [this, Matrix.mul_assoc, mul_inv_cancel_right_of_invertible]
    simp only [Matrix.mul_assoc]
  refine ⟨hL, hΛ, hΛi, ?_⟩
  rw [hL, hΛ]

/-- Helper (no book label, l24:thm:regls): for symmetric `P`, `uᵀPv = vᵀPu`. -/
lemma dotProduct_mulVec_comm_of_symm (P : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P)
    (u v : Fin m → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP, dotProduct_comm]

/-- Helper (no book label, l24:thm:regls): expansion of the quadratic form of a symmetric `P`
at a sum. -/
lemma quadForm_add_of_symm (P : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ = P) (u v : Fin m → ℝ) :
    (u + v) ⬝ᵥ (P *ᵥ (u + v)) = u ⬝ᵥ (P *ᵥ u) + 2 * (v ⬝ᵥ (P *ᵥ u)) + v ⬝ᵥ (P *ᵥ v) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_comm_of_symm P hP u v]
  ring

/-- Helper (no book label, l24:thm:regls): expansion of the regularized least-squares cost
`(a - Cz)ᵀP(a - Cz) + (z - μ)ᵀQ(z - μ)` at `z + d`. -/
lemma regLSCost_add (C : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (hQ : Qᵀ = Q) (a : Fin m → ℝ) (μ z d : Fin n → ℝ) :
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (a - C *ᵥ z) ⬝ᵥ (P *ᵥ (a - C *ᵥ z)) + (z - μ) ⬝ᵥ (Q *ᵥ (z - μ))
    J (z + d) = J z + 2 * (d ⬝ᵥ (Q *ᵥ (z - μ) - Cᵀ *ᵥ (P *ᵥ (a - C *ᵥ z)))) +
      d ⬝ᵥ ((Cᵀ * P * C + Q) *ᵥ d) := by
  intro J
  simp only [J]
  have h1 : a - C *ᵥ (z + d) = (a - C *ᵥ z) + -(C *ᵥ d) := by rw [mulVec_add]; abel
  have h2 : z + d - μ = (z - μ) + d := by abel
  rw [h1, h2, quadForm_add_of_symm P hP, quadForm_add_of_symm Q hQ]
  simp only [dotProduct_sub, neg_dotProduct, mulVec_neg, dotProduct_neg, add_mulVec,
    dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec _ Cᵀ, vecMul_transpose]
  ring

/-- `l24:thm:regls` For `Σ_x > 0`, `Σ_v > 0`, the estimate `x̂` of `l24:thm:linmeas` is the unique
minimizer over `z ∈ ℝⁿ` of `J(z) = (y - v̄ - Cz)ᵀΣ_v⁻¹(y - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)`, and
the Hessian of `J` is `2Λ⁻¹`.
DECISION: stated for every measured value `η` of `y` and any `μ_x`, `v̄`, `Σ_x`, `Σ_v > 0`; the
Hessian `H` of the quadratic `J` is given by `J(z + h) + J(z - h) - 2J(z) = hᵀHh` for all `z`,
`h`. -/
theorem regularizedLeastSquares_estimator (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) (μx : Fin n → ℝ)
    (vbar η : Fin m → ℝ) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    let xh := μx + L *ᵥ (η - C *ᵥ μx - vbar)
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    (∀ z, J xh ≤ J z) ∧ (∀ z, J z = J xh → z = xh) ∧
      ∀ z h, J (z + h) + J (z - h) - 2 * J z = h ⬝ᵥ ((2 • Λ⁻¹) *ᵥ h) := by
  intro L Λ xh J
  obtain ⟨hL, -, hΛi, -⟩ := linearMeasurement_information_form Sx Sv C _hSx _hSv
  have hSvt : Sv⁻¹ᵀ = Sv⁻¹ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using _hSv.inv.isHermitian.eq
  have hSxt : Sx⁻¹ᵀ = Sx⁻¹ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using _hSx.inv.isHermitian.eq
  have hCSvC : (Cᵀ * Sv⁻¹ * C).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      _hSv.inv.posSemidef.conjTranspose_mul_mul_same C
  have hM : (Cᵀ * Sv⁻¹ * C + Sx⁻¹).PosDef := PosDef.posSemidef_add hCSvC _hSx.inv
  obtain ⟨_⟩ := hM.isUnit.nonempty_invertible
  have hexp : ∀ z d, J (z + d) = J z + 2 * (d ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx) -
      Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)))) + d ⬝ᵥ ((Cᵀ * Sv⁻¹ * C + Sx⁻¹) *ᵥ d) :=
    fun z d => regLSCost_add C Sv⁻¹ Sx⁻¹ hSvt hSxt (η - vbar) μx z d
  have hML : (Cᵀ * Sv⁻¹ * C + Sx⁻¹) * L = Cᵀ * Sv⁻¹ := by
    change (Cᵀ * Sv⁻¹ * C + Sx⁻¹) * (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) = _
    rw [hL, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_inv_of_invertible, Matrix.one_mul]
  have hgrad : Sx⁻¹ *ᵥ (xh - μx) - Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ xh)) = 0 := by
    have e1 : xh - μx = L *ᵥ (η - C *ᵥ μx - vbar) := by simp only [xh]; abel
    have e2 : η - vbar - C *ᵥ xh = (η - C *ᵥ μx - vbar) - C *ᵥ (L *ᵥ (η - C *ᵥ μx - vbar)) := by
      simp only [xh, mulVec_add]; abel
    rw [e1, e2]
    have key : Cᵀ *ᵥ (Sv⁻¹ *ᵥ (C *ᵥ (L *ᵥ (η - C *ᵥ μx - vbar)))) +
        Sx⁻¹ *ᵥ (L *ᵥ (η - C *ᵥ μx - vbar)) = Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ μx - vbar)) := by
      have := congrArg (· *ᵥ (η - C *ᵥ μx - vbar)) hML
      simp only [Matrix.add_mul, add_mulVec, ← mulVec_mulVec] at this
      exact this
    generalize L *ᵥ (η - C *ᵥ μx - vbar) = w at key ⊢
    generalize η - C *ᵥ μx - vbar = r at key ⊢
    rw [mulVec_sub, mulVec_sub, ← key]
    abel
  have hmin : ∀ d, J (xh + d) = J xh + d ⬝ᵥ ((Cᵀ * Sv⁻¹ * C + Sx⁻¹) *ᵥ d) := by
    intro d; rw [hexp, hgrad, dotProduct_zero, mul_zero, add_zero]
  refine ⟨fun z => ?_, fun z hz => ?_, fun z h => ?_⟩
  · have h := hmin (z - xh)
    rw [add_sub_cancel] at h
    have := hM.posSemidef.dotProduct_mulVec_nonneg (z - xh)
    simp only [star_trivial] at this
    linarith
  · have h := hmin (z - xh)
    rw [add_sub_cancel, hz] at h
    by_contra hne
    have := hM.dotProduct_mulVec_pos (x := z - xh) (sub_ne_zero.mpr hne)
    simp only [star_trivial] at this
    linarith
  · have h1 := hexp z h
    have h2 := hexp z (-h)
    rw [← sub_eq_add_neg] at h2
    have hΛM : Λ⁻¹ = Cᵀ * Sv⁻¹ * C + Sx⁻¹ := by rw [hΛi, add_comm]
    rw [h1, h2, hΛM, smul_mulVec, dotProduct_smul]
    simp only [mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    ring

/-- `l24:cor:ridge` If `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I`, `Σ_v = β²I`, then
`x̂ = (CᵀC + (β/α)²I)⁻¹Cᵀy`, the minimizer of `‖y - Cz‖₂² + (β/α)²‖z‖₂²`.
DECISION: `α, β > 0` (so that the covariances are positive definite); `x̂` is the formula of
`l24:thm:linmeas` at a measured value `η`; "the minimizer" includes uniqueness. -/
theorem ridge_estimator (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (_hα : 0 < α) (_hβ : 0 < β)
    (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let K : (Fin n → ℝ) → ℝ := fun z => (η - C *ᵥ z) ⬝ᵥ (η - C *ᵥ z) + (β / α) ^ 2 * (z ⬝ᵥ z)
    xh = (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η) ∧
      (∀ z, K xh ≤ K z) ∧ ∀ z, K z = K xh → z = xh := by
  intro Sx Sv xh K
  have ha2 : 0 < α ^ 2 := by positivity
  have hb2 : 0 < β ^ 2 := by positivity
  have hscal : ∀ {k : ℕ} (c : ℝ), c ≠ 0 →
      ((c • 1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • 1 := by
    intro k c hc
    apply inv_eq_left_inv
    rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hc, one_smul]
  have hSx : Sx.PosDef := by
    simpa [Sx] using (PosDef.one (n := Fin n) (R := ℝ)).smul ha2
  have hSv : Sv.PosDef := by
    simpa [Sv] using (PosDef.one (n := Fin m) (R := ℝ)).smul hb2
  obtain ⟨hmin, huniq, -⟩ := regularizedLeastSquares_estimator Sx Sv C hSx hSv 0 0 η
  obtain ⟨hL, -, -, -⟩ := linearMeasurement_information_form Sx Sv C hSx hSv
  have hSxi : Sx⁻¹ = (α ^ 2)⁻¹ • 1 := hscal _ ha2.ne'
  have hSvi : Sv⁻¹ = (β ^ 2)⁻¹ • 1 := hscal _ hb2.ne'
  have hKJ : ∀ z, K z = β ^ 2 * ((η - 0 - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - 0 - C *ᵥ z)) +
      (z - 0) ⬝ᵥ (Sx⁻¹ *ᵥ (z - 0))) := by
    intro z
    simp only [K, hSxi, hSvi, sub_zero, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      div_pow]
    field_simp
  refine ⟨?_, fun z => ?_, fun z hz => ?_⟩
  · simp only [xh, zero_add, mulVec_zero, sub_zero]
    rw [hL, hSvi, hSxi, mulVec_mulVec]
    congr 1
    have hM : (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
      have h1 : (Cᵀ * C).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
      exact PosDef.posSemidef_add h1 ((PosDef.one).smul (by positivity))
    have e : Cᵀ * ((β ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) * C +
        (α ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (β ^ 2)⁻¹ • (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [smul_add, smul_smul, div_pow]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      congr 2
      field_simp
    have hinv : ((β ^ 2)⁻¹ • (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))⁻¹ =
        β ^ 2 • (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM.isUnit),
        mul_inv_cancel₀ hb2.ne', one_smul]
    rw [e, hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [inv_mul_cancel₀ hb2.ne', one_smul]
  · have := hmin z
    rw [hKJ, hKJ]
    exact mul_le_mul_of_nonneg_left this hb2.le
  · rw [hKJ, hKJ] at hz
    exact huniq z (mul_left_cancel₀ hb2.ne' hz)

/-- `l24:pro:limits` (part: i, uninformative prior) With `v̄ = 0`, `Σ_v > 0`, `C` of full column
rank and `Σ_x = α²Σ₀`, `Σ₀ > 0`: as `α → ∞`, `x̂ → (CᵀΣ_v⁻¹C)⁻¹CᵀΣ_v⁻¹y` and `Λ → (CᵀΣ_v⁻¹C)⁻¹`; the
limit is the weighted least-squares solution (minimizer of `(y - Cz)ᵀΣ_v⁻¹(y - Cz)`), and for
`Σ_v = β²I` it is the least-squares solution `(CᵀC)⁻¹Cᵀy`.
DECISION: `x̂`, `Λ` are the formulas of `l24:thm:linmeas` at a measured value `η`, for any prior
mean `μ_x`; "the weighted least-squares solution of Exercise l03:prob:wls" is stated as the
minimizer of the weighted residual; `β ≠ 0`. -/
theorem linearMeasurement_limit_uninformative (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = n)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (S0 : Matrix (Fin n) (Fin n) ℝ) (_hSv : Sv.PosDef)
    (_hS0 : S0.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun α =>
      μx + ((α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun α =>
      α ^ 2 • S0 - (α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹ * C * (α ^ 2 • S0)
    let zwls := ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ η
    Tendsto xh atTop (𝓝 zwls) ∧ Tendsto Λ atTop (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) ∧
    (∀ z, (η - C *ᵥ zwls) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) ≤ (η - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ z))) ∧
    ∀ β : ℝ, β ≠ 0 → Sv = β ^ 2 • 1 → zwls = ((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ η := by
  intro xh Λ zwls
  have hnm : n ≤ m := _hC ▸ C.rank_le_height
  have hCCu : IsUnit (Cᵀ * C).det := (left_inverse C hnm _hC).1
  have hinj : Function.Injective C.mulVec := by
    intro u v huv
    have := congrArg (fun w => (Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ w)) huv
    simpa [mulVec_mulVec, nonsing_inv_mul _ hCCu] using this
  have hG : (Cᵀ * Sv⁻¹ * C).PosDef := by
    have := _hSv.inv.conjTranspose_mul_mul_same hinj
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hGu : IsUnit (Cᵀ * Sv⁻¹ * C).det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  -- the information form for α ≠ 0
  have hform : ∀ α : ℝ, α ≠ 0 →
      xh α = μx + ((Cᵀ * Sv⁻¹ * C + (α ^ 2)⁻¹ • S0⁻¹)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) ∧
      Λ α = (Cᵀ * Sv⁻¹ * C + (α ^ 2)⁻¹ • S0⁻¹)⁻¹ := by
    intro α hα
    have ha : 0 < α ^ 2 := by positivity
    have hSx : (α ^ 2 • S0).PosDef := _hS0.smul ha
    obtain ⟨hL, hΛ, -, -⟩ := linearMeasurement_information_form (α ^ 2 • S0) Sv C hSx _hSv
    have hinvS : (α ^ 2 • S0)⁻¹ = (α ^ 2)⁻¹ • S0⁻¹ := by
      obtain ⟨_⟩ := _hS0.isUnit.nonempty_invertible
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, inv_mul_of_invertible, inv_mul_cancel₀ ha.ne', one_smul]
    rw [hinvS] at hL hΛ
    exact ⟨by simp only [xh]; rw [hL], hΛ⟩
  have ht : Tendsto (fun α : ℝ => (α ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hc : Continuous fun t : ℝ => Cᵀ * Sv⁻¹ * C + t • S0⁻¹ :=
    continuous_const.add (continuous_id.smul
    continuous_const)
  have hinvc : ContinuousAt (fun t : ℝ => (Cᵀ * Sv⁻¹ * C + t • S0⁻¹)⁻¹) 0 := by
    refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
    rw [Ring.inverse_eq_inv']; apply continuousAt_inv₀; simpa using hG.det_pos.ne'
  have hlim : Tendsto (fun α : ℝ => (Cᵀ * Sv⁻¹ * C + (α ^ 2)⁻¹ • S0⁻¹)⁻¹) atTop
      (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) := by
    have := hinvc.tendsto.comp ht
    simp only [zero_smul, add_zero] at this
    exact this
  have hev : ∀ᶠ α : ℝ in atTop, α ≠ 0 := eventually_ne_atTop 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => (X * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) :=
      ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mulVec
        continuous_const
    have hcont : Continuous fun X : Matrix (Fin n) (Fin n) ℝ =>
        μx + (X * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) := continuous_const.add h0
    have h1 := (hcont.tendsto _).comp hlim
    have heq : μx + ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ (η - C *ᵥ μx) = zwls := by
      simp only [zwls, mulVec_sub, mulVec_mulVec]
      rw [show (Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹ * C = 1 by
        rw [show (Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹ * C = (Cᵀ * Sv⁻¹ * C)⁻¹ * (Cᵀ * Sv⁻¹ * C) by
          simp only [Matrix.mul_assoc], nonsing_inv_mul _ hGu], one_mulVec]
      abel
    rw [heq] at h1
    exact h1.congr' (hev.mono fun α hα => ((hform α hα).1).symm)
  · exact hlim.congr' (hev.mono fun α hα => ((hform α hα).2).symm)
  · intro z
    have hSvt : Sv⁻¹ᵀ = Sv⁻¹ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using _hSv.inv.isHermitian.eq
    have hM : Cᵀ * (Sv⁻¹ * (C * ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹))) = Cᵀ * Sv⁻¹ := by
      rw [show Cᵀ * (Sv⁻¹ * (C * ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹))) =
          (Cᵀ * Sv⁻¹ * C) * (Cᵀ * Sv⁻¹ * C)⁻¹ * (Cᵀ * Sv⁻¹) by simp only [Matrix.mul_assoc],
        mul_nonsing_inv _ hGu, Matrix.one_mul]
    have hgrad : Cᵀ *ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) = 0 := by
      simp only [zwls, mulVec_sub, mulVec_mulVec]
      rw [hM, sub_self]
    have e : η - C *ᵥ z = (η - C *ᵥ zwls) + -(C *ᵥ (z - zwls)) := by
      rw [mulVec_sub]; abel
    rw [e, quadForm_add_of_symm _ hSvt]
    have hcross : -(C *ᵥ (z - zwls)) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) = 0 := by
      rw [neg_dotProduct, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hgrad,
        zero_dotProduct, neg_zero]
    have hnn := _hSv.inv.posSemidef.dotProduct_mulVec_nonneg (-(C *ᵥ (z - zwls)))
    simp only [star_trivial] at hnn
    rw [hcross]; linarith
  · intro β hβ hSv
    have hb : 0 < β ^ 2 := by positivity
    have hSvi : Sv⁻¹ = (β ^ 2)⁻¹ • 1 := by
      rw [hSv]; apply inv_eq_left_inv
      rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ hb.ne', one_smul]
    have hGi : (Cᵀ * Sv⁻¹ * C)⁻¹ = β ^ 2 • (Cᵀ * C)⁻¹ := by
      rw [hSvi]
      apply inv_eq_left_inv
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
      rw [inv_mul_cancel₀ hb.ne', one_smul, nonsing_inv_mul _ hCCu]
    simp only [zwls]
    rw [hGi, hSvi]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    rw [inv_mul_cancel₀ hb.ne', one_smul]

/-- `l24:pro:limits` (part: ii, noise-free measurement) With `v̄ = 0`, `C` of full row rank,
`Σ_x > 0`, `Σ_v = β²I`: as `β → 0`, `x̂ → μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(y - Cμ_x)` and
`Λ → Σ_x - Σ_xCᵀ(CΣ_xCᵀ)⁻¹CΣ_x`; the limit satisfies `Cx̂ = y` and minimizes
`(z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` among the solutions of `Cz = y`; for `μ_x = 0`, `Σ_x = I` it is the
minimum-norm solution `Cᵀ(CCᵀ)⁻¹y`.
DECISION: `β → 0` from above (`𝓝[>] 0`); formulas of `l24:thm:linmeas` at a measured value `η`; the
minimum-norm solution of `l03:thm:minnorm` is `Cᵀ(CCᵀ)⁻¹η`. -/
theorem linearMeasurement_limit_noiseFree (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = m)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun β =>
      μx + (Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun β =>
      Sx - Sx * Cᵀ * (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * C * Sx
    let zs := μx + (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) *ᵥ (η - C *ᵥ μx)
    Tendsto xh (𝓝[>] 0) (𝓝 zs) ∧
    Tendsto Λ (𝓝[>] 0) (𝓝 (Sx - Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹ * C * Sx)) ∧
    C *ᵥ zs = η ∧
    (∀ z, C *ᵥ z = η → (zs - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (zs - μx)) ≤ (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))) ∧
    (μx = 0 → Sx = 1 → zs = (Cᵀ * (C * Cᵀ)⁻¹) *ᵥ η) := by
  intro xh Λ zs
  have hmn : m ≤ n := _hC ▸ C.rank_le_width
  have hCCu : IsUnit (C * Cᵀ).det := (right_inverse C hmn _hC).1
  have hinj : Function.Injective Cᵀ.mulVec := by
    intro u v huv
    have := congrArg (fun w => (C * Cᵀ)⁻¹ *ᵥ (C *ᵥ w)) huv
    simpa [mulVec_mulVec, nonsing_inv_mul _ hCCu] using this
  have hG : (C * Sx * Cᵀ).PosDef := by
    have := _hSx.conjTranspose_mul_mul_same hinj
    simpa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hGd : (C * Sx * Cᵀ).det ≠ 0 := hG.det_pos.ne'
  -- continuity of β ↦ (CΣCᵀ + β²I)⁻¹ at 0
  have hc : Continuous fun β : ℝ => C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    continuous_const.add ((continuous_pow 2).smul continuous_const)
  have hinvc : ContinuousAt (fun β : ℝ => (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹)
      0 := by
    refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
    rw [Ring.inverse_eq_inv']; apply continuousAt_inv₀; simpa using hGd
  have hlim : Tendsto (fun β : ℝ => (C * Sx * Cᵀ + β ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹)
      (𝓝[>] 0) (𝓝 (C * Sx * Cᵀ)⁻¹) := by
    have := hinvc.tendsto
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hGu : IsUnit (C * Sx * Cᵀ).det := isUnit_iff_ne_zero.mpr hGd
  have hCzs : C *ᵥ zs = η := by
    simp only [zs, mulVec_add, mulVec_mulVec]
    rw [show C * (Sx * Cᵀ * (C * Sx * Cᵀ)⁻¹) = 1 by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hGu], one_mulVec]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous fun X : Matrix (Fin m) (Fin m) ℝ =>
        μx + (Sx * Cᵀ * X) *ᵥ (η - C *ᵥ μx) :=
      continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mulVec
        continuous_const)
    exact (hcont.tendsto _).comp hlim
  · have h1 : Continuous fun X : Matrix (Fin m) (Fin m) ℝ => Sx * Cᵀ * X * C * Sx :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
        continuous_const
    have hcont : Continuous fun X : Matrix (Fin m) (Fin m) ℝ => Sx - Sx * Cᵀ * X * C * Sx :=
      continuous_const.sub h1
    exact (hcont.tendsto _).comp hlim
  · exact hCzs
  · intro z hz
    have hSxt : Sx⁻¹ᵀ = Sx⁻¹ := by
      simpa [conjTranspose_eq_transpose_of_trivial] using _hSx.inv.isHermitian.eq
    have hd : C *ᵥ (z - zs) = 0 := by
      rw [mulVec_sub, hz, hCzs, sub_self]
    have e : z - μx = (zs - μx) + (z - zs) := by abel
    rw [e, quadForm_add_of_symm _ hSxt]
    have hcross : (z - zs) ⬝ᵥ (Sx⁻¹ *ᵥ (zs - μx)) = 0 := by
      have : zs - μx = (Sx * Cᵀ) *ᵥ ((C * Sx * Cᵀ)⁻¹ *ᵥ (η - C *ᵥ μx)) := by
        simp [zs, mulVec_mulVec, Matrix.mul_assoc]
      obtain ⟨_⟩ := _hSx.isUnit.nonempty_invertible
      rw [this, mulVec_mulVec, ← Matrix.mul_assoc, inv_mul_of_invertible, Matrix.one_mul,
        dotProduct_mulVec, vecMul_transpose, hd, zero_dotProduct]
    have hnn := _hSx.inv.posSemidef.dotProduct_mulVec_nonneg (z - zs)
    simp only [star_trivial] at hnn
    rw [hcross]; linarith
  · rintro rfl rfl
    simp [zs]

/-- `l24:def:mmse` For `x`, `y` with finite second moments, an MMSE estimator of `x` from `y` is a
function `φ⋆ : ℝᵐ → ℝⁿ` minimizing `J(φ) = E[‖φ(y) - x‖₂²]` over all `φ` for which the expectation
is finite.
DECISION: the `IsMMSEEstimator`: `φ` ranges over Borel measurable functions with integrable
squared error (so that `φ(y)` is a random vector and `J(φ)` is finite), and `φ⋆` is one of them. -/
theorem isMMSEEstimator_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (φs : (Fin m → ℝ) → Fin n → ℝ) :
    IsMMSEEstimator φs x y ↔ Measurable φs ∧
      Integrable (fun ω => (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω)) ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → mse φs x y ≤ mse φ x y := by
  exact Iff.rfl

/-- Helper (no book label, l24:thm:condmean): `∫ f (g - E[g | m]) = 0` for `m`-measurable
`f ∈ L²` and `g ∈ L²`. -/
lemma integral_mul_sub_condExp_eq_zero [IsProbabilityMeasure (volume : Measure Ω)]
    {mΩ : MeasurableSpace Ω} (hm : mΩ ≤ ‹MeasureSpace Ω›.toMeasurableSpace)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[mΩ] f) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    ∫ ω, f ω * (g ω - (condExp mΩ volume g) ω) = 0 := by
  have hce2 : MemLp (condExp mΩ volume g) 2 := hg2.condExp one_le_two
  have hfg : Integrable (f * g) := hf2.integrable_mul hg2
  have hfc : Integrable (fun ω => f ω * (condExp mΩ volume g) ω) := hf2.integrable_mul hce2
  have hpull := condExp_mul_of_stronglyMeasurable_left hf hfg (hg2.integrable one_le_two)
  have h1 : ∫ ω, f ω * (condExp mΩ volume g) ω = ∫ ω, f ω * g ω :=
    calc ∫ ω, f ω * (condExp mΩ volume g) ω = ∫ ω, (f * condExp mΩ volume g) ω := rfl
      _ = ∫ ω, (condExp mΩ volume (f * g)) ω := (integral_congr_ae hpull).symm
      _ = ∫ ω, (f * g) ω := integral_condExp hm
      _ = ∫ ω, f ω * g ω := rfl
  have hfg' : Integrable (fun ω => f ω * g ω) := hfg
  simp_rw [mul_sub]
  rw [integral_sub hfg' hfc, h1, sub_self]

/-- `l24:thm:condmean` The MMSE estimator is `φ⋆(y) = E[x | y]`: for every estimator `φ`,
`J(φ) = E[‖φ(y) - E[x | y]‖₂²] + E[‖E[x | y] - x‖₂²] ≥ J(φ⋆)`, with equality iff
`φ(y) = E[x | y]` with probability one.
DECISION: `x`, `y` measurable with finite second moments; `E[x | y]` is `condExp` given `σ(y)`;
`φ⋆` is a Borel function with `φ⋆(y) = E[x | y]` a.s. (Doob–Dynkin), asserted to exist and to be an
MMSE estimator; "every estimator" ranges over Borel `φ` with finite `J(φ)`. -/
theorem condExp_isMMSEEstimator [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hxm : Measurable x) (_hym : Measurable y) :
    let ce := condExp (MeasurableSpace.comap y inferInstance) volume x
    ∃ φs : (Fin m → ℝ) → Fin n → ℝ, Measurable φs ∧ (fun ω => φs (y ω)) =ᵐ[volume] ce ∧
      IsMMSEEstimator φs x y ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) →
        mse φ x y = (∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) +
          (∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) ∧
        mse φs x y ≤ mse φ x y ∧
        (mse φ x y = mse φs x y ↔ (fun ω => φ (y ω)) =ᵐ[volume] ce) := by
  intro ce
  have hm : MeasurableSpace.comap y inferInstance ≤ ‹MeasureSpace Ω›.toMeasurableSpace :=
    _hym.comap_le
  have hxi : Integrable x := integrable_pi_iff.mpr fun i => (_hx i).integrable one_le_two
  have hx2 : MemLp x 2 := memLp_pi_iff.mpr _hx
  -- components of `ce`
  have hcomp : ∀ i, (fun ω => ce ω i) =ᵐ[volume]
      condExp (MeasurableSpace.comap y inferInstance) volume (fun ω => x ω i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp_condExp_comm hxi
  have hce2 : HasFiniteSecondMoments ce := memLp_pi_iff.mp (hx2.condExp one_le_two)
  have hcesm : StronglyMeasurable[MeasurableSpace.comap y inferInstance] ce :=
    stronglyMeasurable_condExp
  obtain ⟨φs, hφsm, hceφ⟩ := hcesm.exists_eq_measurable_comp
  have hφs : Measurable φs := hφsm.measurable
  -- `b = ce - x`
  have hb2 : HasFiniteSecondMoments (fun ω => ce ω - x ω) := fun i => (hce2 i).sub (_hx i)
  have hbb : Integrable (fun ω => (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) :=
    integrable_finsetSum _ fun i _ => (hb2 i).integrable_mul (hb2 i)
  -- Pythagoras
  have hpyth : ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) →
      Integrable (fun ω => (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) ∧
      mse φ x y = (∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) +
        (∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := by
    intro φ hφ hint
    have hφym : Measurable fun ω => φ (y ω) - x ω := (hφ.comp _hym).sub _hxm
    have he2 : HasFiniteSecondMoments fun ω => φ (y ω) - x ω :=
      ((hasFiniteSecondMoments_spec _ hφym).1).mpr hint
    have ha2 : HasFiniteSecondMoments fun ω => φ (y ω) - ce ω := fun i => by
      convert (he2 i).sub (hb2 i) using 1; funext ω; simp
    have haa : Integrable (fun ω => (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω)) :=
      integrable_finsetSum _ fun i _ => (ha2 i).integrable_mul (ha2 i)
    have hab : Integrable (fun ω => (φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω)) :=
      integrable_finsetSum _ fun i _ => (ha2 i).integrable_mul (hb2 i)
    have hab0 : ∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω) = 0 := by
      have hint' : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          Integrable (fun ω => (φ (y ω) - ce ω) i * (ce ω - x ω) i) :=
        fun i _ => (ha2 i).integrable_mul (hb2 i)
      simp only [dotProduct]
      rw [integral_finsetSum _ hint']
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsm : StronglyMeasurable[MeasurableSpace.comap y inferInstance]
          (fun ω => (φ (y ω) - ce ω) i) := by
        have h1 : Measurable[MeasurableSpace.comap y inferInstance] (fun ω => φ (y ω) i) :=
          (measurable_pi_apply i).comp (hφ.comp (comap_measurable y))
        exact h1.stronglyMeasurable.sub
          ((continuous_apply i).comp_stronglyMeasurable hcesm)
      have hz := integral_mul_sub_condExp_eq_zero hm hsm (ha2 i) (_hx i)
      calc ∫ ω, (φ (y ω) - ce ω) i * (ce ω - x ω) i
          = ∫ ω, -((φ (y ω) - ce ω) i * (x ω i -
              condExp (MeasurableSpace.comap y inferInstance) volume (fun ω => x ω i) ω)) := by
            refine integral_congr_ae ?_
            filter_upwards [hcomp i] with ω hω
            simp only [Pi.sub_apply] at hω ⊢
            rw [hω]; ring
        _ = 0 := by rw [MeasureTheory.integral_neg, hz, neg_zero]
    have hexp : (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) = fun ω =>
        (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω) +
          (2 * ((φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω)) + (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := by
      funext ω
      have e : φ (y ω) - x ω = (φ (y ω) - ce ω) + (ce ω - x ω) := by abel
      rw [e, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (ce ω - x ω)]
      ring
    refine ⟨haa, ?_⟩
    change ∫ ω, (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω) = _
    have h2 : Integrable (fun ω => 2 * ((φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω))) := hab.const_mul 2
    have h2b : Integrable (fun ω => 2 * ((φ (y ω) - ce ω) ⬝ᵥ (ce ω - x ω)) +
        (ce ω - x ω) ⬝ᵥ (ce ω - x ω)) := h2.add hbb
    rw [hexp, integral_add haa h2b, integral_add h2 hbb,
      MeasureTheory.integral_const_mul, hab0]
    ring
  have hφce : ∀ ω, φs (y ω) = ce ω := fun ω => (congrFun hceφ ω).symm
  have hmseφs : mse φs x y = ∫ ω, (ce ω - x ω) ⬝ᵥ (ce ω - x ω) := by
    simp only [mse, hφce]
  have hle : ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → mse φs x y ≤ mse φ x y := by
    intro φ hφ hint
    rw [(hpyth φ hφ hint).2, hmseφs]
    have : 0 ≤ ∫ ω, (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω) :=
      integral_nonneg fun ω => dotProduct_self_nonneg' _
    linarith
  refine ⟨φs, hφs, Filter.Eventually.of_forall hφce, ⟨hφs, ?_, hle⟩,
    fun φ hφ hint => ⟨(hpyth φ hφ hint).2, hle φ hφ hint, ?_⟩⟩
  · simp only [hφce]; exact hbb
  · rw [(hpyth φ hφ hint).2, hmseφs, add_eq_right,
      integral_eq_zero_iff_of_nonneg
        (f := fun ω => (φ (y ω) - ce ω) ⬝ᵥ (φ (y ω) - ce ω))
        (fun ω => dotProduct_self_nonneg' _) (hpyth φ hφ hint).1]
    constructor
    · intro h
      filter_upwards [h] with ω hω
      exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hω)
    · intro h
      filter_upwards [h] with ω hω
      simp [hω]

/-- Helper (no book label, l24:cor:gaussmmse): `𝒩(μ, Σ)` (`Σ > 0`) has mean `μ` and
covariance `Σ`. -/
lemma gaussianMeasure_moments (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    (∀ i, ∫ v, v i ∂(gaussianMeasure μ S) = μ i) ∧
      ∀ i j, ∫ v, (v i - μ i) * (v j - μ j) ∂(gaussianMeasure μ S) = S i j := by
  rw [← gaussianMeasurePSD_eq_gaussianMeasure μ S hS, gaussianMeasurePSD]
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
    WithLp.measurable_ofLp _ _
  have hev : ∀ i, Measurable fun x : EuclideanSpace ℝ (Fin n) => x i :=
    fun i => (measurable_pi_apply i).comp hm
  have hmean : ∀ i, ∫ w, w i ∂(multivariateGaussian (WithLp.toLp 2 μ) S) = μ i := by
    intro i
    have h := (measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 μ)
      hS.posSemidef (i := i)).map_eq
    calc ∫ w, w i ∂(multivariateGaussian (WithLp.toLp 2 μ) S)
        = ∫ t, t ∂((multivariateGaussian (WithLp.toLp 2 μ) S).map fun x => x i) :=
          (integral_map (hev i).aemeasurable aestronglyMeasurable_id).symm
      _ = μ i := by rw [h, integral_id_gaussianReal]
  have hcov : ∀ i j,
      ∫ w, (w i - μ i) * (w j - μ j) ∂(multivariateGaussian (WithLp.toLp 2 μ) S) = S i j := by
    intro i j
    have h := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) hS.posSemidef i j
    rw [covariance] at h
    simpa only [hmean] using h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [integral_map hm.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact hmean i
  · have hf : Measurable fun v : Fin n → ℝ => (v i - μ i) * (v j - μ j) :=
      ((measurable_pi_apply i).sub_const _).mul ((measurable_pi_apply j).sub_const _)
    rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact hcov i j

/-- `l24:cor:gaussmmse` Under the hypotheses of `l24:thm:conditioning`, the MMSE estimator is the
minimum-variance linear estimator, `E[x | y] = x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)`; no estimator has
smaller mean-square error than `Tr Λ`; the error `x - x̂` is `𝒩(0, Λ)` and independent of `y`; the
conditional covariance of `x` given `y` is `Λ` whatever the value of `y`.
DECISION: `E[x | y]` is `condExp` given `σ(y)`, equal a.s.; "no estimator of any kind" ranges over
Borel `φ` with finite `J(φ)`; the conditional mean and covariance are those of
`condDistrib x y volume η`, for almost every `η`. -/
theorem gaussian_mmse_affine [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)
    let xh : Ω → Fin n → ℝ := fun ω => φs (y ω)
    condExp (MeasurableSpace.comap y inferInstance) volume x =ᵐ[volume] xh ∧
    IsMMSEEstimator φs x y ∧ mse φs x y = trace Λ ∧
    (∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
      Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → trace Λ ≤ mse φ x y) ∧
    IsGaussianVec (fun ω => x ω - xh ω) 0 Λ ∧ IndepFun (fun ω => x ω - xh ω) y ∧
    ∀ᵐ η ∂(volume.map y),
      (∀ i, ∫ v, v i ∂(condDistrib x y volume η) = φs η i) ∧
      ∀ i j, ∫ v, (v i - φs η i) * (v j - φs η j) ∂(condDistrib x y volume η) = Λ i j := by
  intro Λ φs xh
  obtain ⟨hΛt, hΛ, hxm, hym, hfx, hfe, hind, hlawe, hmeane, hcove, hcd⟩ :=
    gaussian_conditioning_aux x y μx μy Sx Sxy Sy _hxy
  obtain ⟨-, hfy, -⟩ := isGaussianVec_sum_moments x y μx μy Sx Sxy Sxyᵀ Sy _hxy
  set e : Ω → Fin n → ℝ := fun ω => x ω - xh ω with he
  have hφm : Measurable φs := measurable_const.add
    ((Matrix.mulVecLin (Sxy * Sy⁻¹)).continuous_of_finiteDimensional.measurable.comp
      (measurable_id.sub_const _))
  have hem : Measurable e := hxm.sub (hφm.comp hym)
  have hyc : Measurable[MeasurableSpace.comap y inferInstance] y := Measurable.of_comap_le le_rfl
  have hle : MeasurableSpace.comap y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hym.comap_le
  have hie : Integrable e := integrable_pi_iff.mpr fun i => hfe.integrable i
  have hixh : Integrable xh := integrable_pi_iff.mpr fun i => by
    have : (fun ω => xh ω i) = fun ω => x ω i - e ω i := by funext ω; simp [e]
    rw [this]; exact (hfx.integrable i).sub (hfe.integrable i)
  -- (1) E[x | y] = x̂
  have hce : condExp (MeasurableSpace.comap y inferInstance) volume x =ᵐ[volume] xh := by
    have hx_eq : x = xh + e := by funext ω; simp [e]
    have h1 : condExp (MeasurableSpace.comap y inferInstance) volume xh = xh :=
      condExp_of_stronglyMeasurable hle (hφm.comp hyc).stronglyMeasurable hixh
    have h2 : condExp (MeasurableSpace.comap y inferInstance) volume e =ᵐ[volume] fun _ => 0 := by
      refine (condExp_indep_eq hem.comap_le hle
        (Measurable.of_comap_le le_rfl).stronglyMeasurable
        ((IndepFun_iff_Indep _ _ _).mp hind)).trans
        (Filter.Eventually.of_forall fun _ => ?_)
      funext i
      change (∫ ω, e ω) i = 0
      rw [eval_integral (fun i => hfe.integrable i)]
      exact congrFun hmeane i
    rw [hx_eq]
    filter_upwards [condExp_add hixh hie (MeasurableSpace.comap y inferInstance), h2] with ω h h'
    rw [h, Pi.add_apply, h1, h', add_zero]
  -- (2)-(4) MMSE and its error
  obtain ⟨φ0, hφ0m, hφ0ae, hφ0, -⟩ := condExp_isMMSEEstimator x y hfx hfy hxm hym
  have hφae : (fun ω => φ0 (y ω)) =ᵐ[volume] xh := hφ0ae.trans hce
  have hsq : ∀ ω, (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω) = e ω ⬝ᵥ e ω := by
    intro ω
    rw [show φs (y ω) - x ω = -e ω by simp [e, xh], neg_dotProduct_neg]
  have hcongr : (fun ω => (φ0 (y ω) - x ω) ⬝ᵥ (φ0 (y ω) - x ω)) =ᵐ[volume]
      fun ω => (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω) := by
    filter_upwards [hφae] with ω h
    rw [h]
  have hmse0 : mse φ0 x y = mse φs x y := integral_congr_ae hcongr
  have hmmse : IsMMSEEstimator φs x y := by
    refine ⟨hφm, hφ0.2.1.congr hcongr, fun ψ hψ hψi => ?_⟩
    rw [← hmse0]; exact hφ0.2.2 ψ hψ hψi
  have htr : mse φs x y = trace Λ := by
    rw [mse]
    simp only [hsq]
    simp only [dotProduct]
    rw [MeasureTheory.integral_finsetSum (f := fun i ω => e ω i * e ω i) Finset.univ
      fun i _ => (hfe i).integrable_mul (hfe i)]
    have hΛe : trace Λ = trace (covMat e) := by rw [hcove]
    rw [hΛe, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [covMat, hmeane, e]
  refine ⟨hce, hmmse, htr, fun φ hφ hφi => htr ▸ hmmse.2.2 φ hφ hφi, ⟨hΛt, hΛ, hem, hlawe⟩,
    hind, ?_⟩
  filter_upwards [hcd] with η hη
  rw [hη]
  exact gaussianMeasure_moments _ Λ hΛ

/-- Helper (no book label, l24:thm:sequential): one linear measurement update in information form:
for `P > 0`, `V > 0`, `Λ' = P - LCP` with `L = PCᵀ(CPCᵀ + V)⁻¹` is positive definite,
`Λ'⁻¹ = P⁻¹ + CᵀV⁻¹C`, and `Λ'⁻¹x' = P⁻¹μ + CᵀV⁻¹η` for `x' = μ + L(η - Cμ)`. -/
lemma measurementUpdate_information_form {k : Type*} [Fintype k] [DecidableEq k]
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (C : Matrix k (Fin n) ℝ) (V : Matrix k k ℝ) (hV : V.PosDef)
    (μ : Fin n → ℝ) (η : k → ℝ) :
    let L := P * Cᵀ * (C * P * Cᵀ + V)⁻¹
    (P - L * C * P).PosDef ∧ (P - L * C * P)⁻¹ = P⁻¹ + Cᵀ * V⁻¹ * C ∧
      (P - L * C * P)⁻¹ *ᵥ (μ + L *ᵥ (η - C *ᵥ μ)) = P⁻¹ *ᵥ μ + (Cᵀ * V⁻¹) *ᵥ η := by
  intro L
  have hCVC : (Cᵀ * V⁻¹ * C).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hV.inv.posSemidef.conjTranspose_mul_mul_same C
  have hM : (Cᵀ * V⁻¹ * C + P⁻¹).PosDef := PosDef.posSemidef_add hCVC hP.inv
  obtain ⟨_⟩ := hM.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hP.isUnit.nonempty_invertible
  have hN : (C * P * Cᵀ + V).PosDef := by
    have : (C * P * Cᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hP.posSemidef.mul_mul_conjTranspose_same C
    exact PosDef.posSemidef_add this hV
  obtain ⟨_⟩ := hN.isUnit.nonempty_invertible
  obtain ⟨_⟩ := hV.isUnit.nonempty_invertible
  -- information form (general index type)
  have hpush : (Cᵀ * V⁻¹ * C + P⁻¹) * (P * Cᵀ) = Cᵀ * V⁻¹ * (C * P * Cᵀ + V) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, inv_mul_of_invertible,
      Matrix.mul_one, inv_mul_cancel_left_of_invertible]
  have hML : (Cᵀ * V⁻¹ * C + P⁻¹) * L = Cᵀ * V⁻¹ := by
    change _ * (P * Cᵀ * (C * P * Cᵀ + V)⁻¹) = _
    rw [← Matrix.mul_assoc, hpush, Matrix.mul_assoc, mul_inv_of_invertible, Matrix.mul_one]
  have hΛ : P - L * C * P = (Cᵀ * V⁻¹ * C + P⁻¹)⁻¹ := by
    have hw := add_mul_mul_inv_eq_sub (A := P⁻¹) (U := Cᵀ) (C := V⁻¹) (V := C)
      (isUnit_nonsing_inv_iff.mpr hP.isUnit) (isUnit_nonsing_inv_iff.mpr hV.isUnit)
      (by rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm]; exact hN.isUnit)
    rw [inv_inv_of_invertible, inv_inv_of_invertible, add_comm V] at hw
    rw [add_comm, hw]
  have hΛi : (P - L * C * P)⁻¹ = Cᵀ * V⁻¹ * C + P⁻¹ := by rw [hΛ, inv_inv_of_invertible]
  refine ⟨hΛ ▸ hM.inv, by rw [hΛi, add_comm], ?_⟩
  rw [hΛi, mulVec_add, mulVec_mulVec, hML, mulVec_sub, add_mulVec,
    mulVec_mulVec (M := Cᵀ * V⁻¹) (N := C)]
  abel

/-- Helper (no book label, l24:thm:sequential): `diag(V₁, V₂) > 0` for `V₁, V₂ > 0`. -/
lemma posDef_fromBlocks_zero {m₁ m₂ : ℕ} (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (h₁ : V₁.PosDef) (h₂ : V₂.PosDef) :
    (fromBlocks V₁ 0 0 V₂).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · exact IsHermitian.fromBlocks h₁.isHermitian (by simp) h₂.isHermitian
  · rw [← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, star_trivial]
    rw [Sum.elim_comp_inl_inr, dotProduct]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have a := h₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have b := h₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial, dotProduct] at a b
    by_cases h : x ∘ Sum.inl = 0
    · have hr : x ∘ Sum.inr ≠ 0 := by
        intro hr; apply hx; funext i; rcases i with i | i
        · exact congrFun h i
        · exact congrFun hr i
      have := h₂.dotProduct_mulVec_pos hr
      simp only [star_trivial, dotProduct] at this
      simp only [Function.comp] at this a
      linarith
    · have := h₁.dotProduct_mulVec_pos h
      simp only [star_trivial, dotProduct] at this
      simp only [Function.comp] at this b
      linarith

/-- Helper (no book label, l24:thm:sequential): `diag(V₁, V₂)⁻¹ = diag(V₁⁻¹, V₂⁻¹)` for
`V₁, V₂ > 0`. -/
lemma inv_fromBlocks_zero_diag {m₁ m₂ : ℕ} (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ)
    (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (h₁ : V₁.PosDef) (h₂ : V₂.PosDef) :
    (fromBlocks V₁ 0 0 V₂)⁻¹ = fromBlocks V₁⁻¹ 0 0 V₂⁻¹ := by
  obtain ⟨_⟩ := h₁.isUnit.nonempty_invertible
  obtain ⟨_⟩ := h₂.isUnit.nonempty_invertible
  apply inv_eq_left_inv
  rw [fromBlocks_multiply]
  simp [inv_mul_of_invertible, fromBlocks_one]

/-- Helper (no book label, l24:thm:sequential): positive definite matrices with equal inverses
are equal. -/
lemma eq_of_nonsing_inv_eq {k : Type*} [Fintype k] [DecidableEq k] {A B : Matrix k k ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (h : A⁻¹ = B⁻¹) : A = B := by
  rw [← nonsing_inv_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), h,
    nonsing_inv_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB.isUnit)]

/-- `l24:thm:sequential` (part: two measurements) For `y₁ = C₁x + v₁`, `y₂ = C₂x + v₂` (`x`, `v₁`,
`v₂` pairwise uncorrelated, `vᵢ` of mean zero and covariance `Vᵢ > 0`, prior `(μ_x, Σ_x)`,
`Σ_x > 0`), the recursion `x̂₀ = μ_x`, `Λ₀ = Σ_x`, `Lᵢ = Λᵢ₋₁Cᵢᵀ(CᵢΛᵢ₋₁Cᵢᵀ + Vᵢ)⁻¹`,
`x̂ᵢ = x̂ᵢ₋₁ + Lᵢ(yᵢ - Cᵢx̂ᵢ₋₁)`, `Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁ = (Λᵢ₋₁⁻¹ + CᵢᵀVᵢ⁻¹Cᵢ)⁻¹` gives the
minimum-variance linear estimate `x̂₂` of `x` from `y = (y₁, y₂)` and its error covariance `Λ₂`.
DECISION: stated for measured values `η₁`, `η₂` and the matrices only: the batch estimate and
covariance are the formulas of `l24:thm:linmeas` with `C = [C₁; C₂]` and `Σ_v = diag(V₁, V₂)` (the
covariance of the stacked noise; `v̄ = 0`); `Σ_x`, `Vᵢ` symmetric positive definite. -/
theorem sequential_estimator {m₁ m₂ : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef)
    (μx : Fin n → ℝ)
    (C₁ : Matrix (Fin m₁) (Fin n) ℝ) (C₂ : Matrix (Fin m₂) (Fin n) ℝ)
    (V₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (V₂ : Matrix (Fin m₂) (Fin m₂) ℝ) (_hV₁ : V₁.PosDef)
    (_hV₂ : V₂.PosDef) (η₁ : Fin m₁ → ℝ) (η₂ : Fin m₂ → ℝ) :
    let L₁ := Sx * C₁ᵀ * (C₁ * Sx * C₁ᵀ + V₁)⁻¹
    let x₁ := μx + L₁ *ᵥ (η₁ - C₁ *ᵥ μx)
    let Λ₁ := Sx - L₁ * C₁ * Sx
    let L₂ := Λ₁ * C₂ᵀ * (C₂ * Λ₁ * C₂ᵀ + V₂)⁻¹
    let x₂ := x₁ + L₂ *ᵥ (η₂ - C₂ *ᵥ x₁)
    let Λ₂ := Λ₁ - L₂ * C₂ * Λ₁
    let C : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ := Matrix.fromRows C₁ C₂
    let Sv : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks V₁ 0 0 V₂
    Λ₁ = (Sx⁻¹ + C₁ᵀ * V₁⁻¹ * C₁)⁻¹ ∧ Λ₂ = (Λ₁⁻¹ + C₂ᵀ * V₂⁻¹ * C₂)⁻¹ ∧
    x₂ = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (Sum.elim η₁ η₂ - C *ᵥ μx) ∧
    Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx := by
  intro L₁ x₁ Λ₁ L₂ x₂ Λ₂ C Sv
  have hSv : Sv.PosDef := posDef_fromBlocks_zero V₁ V₂ _hV₁ _hV₂
  obtain ⟨h1pd, h1i, h1x⟩ := measurementUpdate_information_form Sx _hSx C₁ V₁ _hV₁ μx η₁
  obtain ⟨h2pd, h2i, h2x⟩ := measurementUpdate_information_form Λ₁ h1pd C₂ V₂ _hV₂ x₁ η₂
  obtain ⟨hBpd, hBi, hBx⟩ := measurementUpdate_information_form Sx _hSx C Sv hSv μx (Sum.elim η₁ η₂)
  have hSvi : Sv⁻¹ = fromBlocks V₁⁻¹ 0 0 V₂⁻¹ := inv_fromBlocks_zero_diag V₁ V₂ _hV₁ _hV₂
  have hCC : Cᵀ * Sv⁻¹ * C = C₁ᵀ * V₁⁻¹ * C₁ + C₂ᵀ * V₂⁻¹ * C₂ := by
    simp only [C, hSvi, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  have hCη : (Cᵀ * Sv⁻¹) *ᵥ Sum.elim η₁ η₂ = (C₁ᵀ * V₁⁻¹) *ᵥ η₁ + (C₂ᵀ * V₂⁻¹) *ᵥ η₂ := by
    simp only [C, hSvi, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mulVec_sumElim]
    simp
  have hinv2 : Λ₂⁻¹ = (Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx)⁻¹ := by
    rw [h2i, h1i, hBi, hCC, add_assoc]
  have hΛ₂ : Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
    eq_of_nonsing_inv_eq h2pd hBpd hinv2
  refine ⟨?_, ?_, ?_, hΛ₂⟩
  · rw [← h1i, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h1pd.isUnit)]
  · rw [← h2i, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h2pd.isUnit)]
  · have hd := (isUnit_iff_isUnit_det _).mp h2pd.isUnit
    have key : Λ₂⁻¹ *ᵥ x₂ =
        Λ₂⁻¹ *ᵥ (μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (Sum.elim η₁ η₂ - C *ᵥ μx)) := by
      rw [h2x, h1x, hinv2, hBx, hCη, add_assoc]
    have := congrArg (fun v => Λ₂ *ᵥ v) key
    have hd' : IsUnit (Λ₂).det := hd
    simp only [mulVec_mulVec] at this
    rwa [mul_nonsing_inv Λ₂ hd', one_mulVec, one_mulVec] at this

/-- Helper (no book label, l24:thm:sequential): for the stacked `C = [C₁; …; C_N]`,
`Cᵀ diag(W₁, …, W_N) C = ∑ᵢ CᵢᵀWᵢCᵢ`. -/
lemma sigma_transpose_blockDiag_mul {N : ℕ} {mi : Fin N → ℕ}
    (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ) (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let B : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Wi
    Cᵀ * B * C = ∑ i, (Ci i)ᵀ * Wi i * Ci i := by
  intro C B
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp_rw [Matrix.mul_apply]
  simp only [C, B, transpose_apply, of_apply, Fintype.sum_sigma, blockDiagonal'_apply]
  simp only [mul_dite, mul_zero, Finset.sum_dite_irrel, Finset.sum_const_zero,
    Finset.sum_dite_eq', Finset.mem_univ, ite_true, cast_eq]

/-- Helper (no book label, l24:thm:sequential): for the stacked `C` and `η`,
`Cᵀ diag(W₁, …, W_N) η = ∑ᵢ CᵢᵀWᵢηᵢ`. -/
lemma sigma_transpose_blockDiag_mulVec {N : ℕ} {mi : Fin N → ℕ}
    (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ) (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ)
    (ηi : ∀ i, Fin (mi i) → ℝ) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let B : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Wi
    (Cᵀ * B) *ᵥ (fun p => ηi p.1 p.2) = ∑ i, ((Ci i)ᵀ * Wi i) *ᵥ ηi i := by
  intro C B
  ext a
  rw [Finset.sum_apply]
  simp only [mulVec, dotProduct]
  simp_rw [Matrix.mul_apply]
  simp only [C, B, transpose_apply, of_apply, Fintype.sum_sigma, blockDiagonal'_apply]
  simp only [mul_dite, mul_zero, Finset.sum_dite_irrel, Finset.sum_const_zero,
    Finset.sum_dite_eq', Finset.mem_univ, ite_true, cast_eq]

/-- Helper (no book label, l24:thm:sequential): the `(i, j)` entry of `diag(W₁, …, W_N) x`. -/
lemma blockDiag_mulVec_apply {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (x : (Σ i, Fin (mi i)) → ℝ) (i : Fin N)
    (j : Fin (mi i)) :
    ((blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ) *ᵥ x) ⟨i, j⟩ =
      (Wi i *ᵥ fun k => x ⟨i, k⟩) j := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, blockDiagonal'_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hb]
  · simp

/-- Helper (no book label, l24:thm:sequential): `xᵀ diag(W₁, …, W_N) x = ∑ᵢ xᵢᵀWᵢxᵢ`. -/
lemma blockDiag_dotProduct {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (x : (Σ i, Fin (mi i)) → ℝ) :
    x ⬝ᵥ ((blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ) *ᵥ x) =
      ∑ i, (fun j => x ⟨i, j⟩) ⬝ᵥ (Wi i *ᵥ fun j => x ⟨i, j⟩) := by
  rw [dotProduct, Fintype.sum_sigma]
  simp only [blockDiag_mulVec_apply, dotProduct]

/-- Helper (no book label, l24:thm:sequential): `diag(W₁, …, W_N) > 0` when every `Wᵢ > 0`. -/
lemma posDef_blockDiagonal' {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (h : ∀ i, (Wi i).PosDef) :
    (blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [IsHermitian, blockDiagonal'_conjTranspose]
    congr 1; funext i; exact (h i).isHermitian.eq
  · simp only [star_trivial]
    rw [blockDiag_dotProduct]
    obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
      by_contra hc; push Not at hc; exact hx (funext hc)
    have hi : (fun j => x ⟨p.1, j⟩) ≠ 0 := fun h0 => hp (congrFun h0 p.2)
    refine Finset.sum_pos' (fun i _ => ?_) ⟨p.1, Finset.mem_univ _, ?_⟩
    · have := (h i).posSemidef.dotProduct_mulVec_nonneg (fun j => x ⟨i, j⟩)
      simpa using this
    · have := (h p.1).dotProduct_mulVec_pos hi
      simpa using this

/-- Helper (no book label, l24:thm:sequential): `diag(W₁, …, W_N)⁻¹ = diag(W₁⁻¹, …, W_N⁻¹)` when
every `Wᵢ > 0`. -/
lemma inv_blockDiagonal' {N : ℕ} {mi : Fin N → ℕ}
    (Wi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (h : ∀ i, (Wi i).PosDef) :
    (blockDiagonal' Wi : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ)⁻¹ =
      blockDiagonal' fun i => (Wi i)⁻¹ := by
  apply inv_eq_left_inv
  rw [← blockDiagonal'_mul]
  have : (fun i => (Wi i)⁻¹ * Wi i) = fun _ => 1 := by
    funext i; exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (h i).isUnit)
  rw [this]; exact blockDiagonal'_one

/-- Helper (no book label, l24:thm:sequential): the sum over the first `k + 1` measurements of
the order `σ` is the sum over the first `k` plus measurement `σ(k)`. -/
lemma sum_ite_lt_succ {N : ℕ} {M : Type*} [AddCommMonoid M] (σ : Equiv.Perm (Fin N)) (k : ℕ)
    (hk : k < N) (f : Fin N → M) :
    ∑ i, (if (σ.symm i).val < k + 1 then f i else 0) =
      ∑ i, (if (σ.symm i).val < k then f i else 0) + f (σ ⟨k, hk⟩) := by
  have h : ∀ i, (if (σ.symm i).val < k + 1 then f i else 0) =
      (if (σ.symm i).val < k then f i else 0) + (if i = σ ⟨k, hk⟩ then f i else 0) := by
    intro i
    have e : i = σ ⟨k, hk⟩ ↔ (σ.symm i).val = k := by
      constructor
      · rintro rfl; simp
      · intro h; rw [← Equiv.apply_symm_apply σ i]; congr 1; exact Fin.ext h
    by_cases h1 : (σ.symm i).val < k
    · have : i ≠ σ ⟨k, hk⟩ := fun hi => by rw [e] at hi; omega
      simp [h1, this, show (σ.symm i).val < k + 1 by omega]
    · by_cases h2 : (σ.symm i).val = k
      · simp [e.mpr h2]
      · have : i ≠ σ ⟨k, hk⟩ := fun hi => h2 (e.mp hi)
        simp [h1, this, show ¬ (σ.symm i).val < k + 1 by omega]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- `l24:thm:sequential` (part: any number, any order) The same holds for any number `N` of
measurements `yᵢ = Cᵢx + vᵢ` (dimensions `mᵢ`) processed in any order `σ`.
DECISION: the stacked measurement is indexed by `Σ i, Fin (mᵢ)`, with block-diagonal noise
covariance `blockDiagonal' V`; the recursion is any sequence `(x̂ₖ, Λₖ)` satisfying the update of
`l24:thm:sequential` with the measurement `σ(k)` at step `k + 1`. -/
theorem sequential_estimator_general (N : ℕ) (mi : Fin N → ℕ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (_hSx : Sx.PosDef) (μx : Fin n → ℝ) (Ci : ∀ i, Matrix (Fin (mi i)) (Fin n) ℝ)
    (Vi : ∀ i, Matrix (Fin (mi i)) (Fin (mi i)) ℝ) (_hV : ∀ i, (Vi i).PosDef)
    (ηi : ∀ i, Fin (mi i) → ℝ) (σ : Equiv.Perm (Fin N)) (xh : ℕ → Fin n → ℝ)
    (Λ : ℕ → Matrix (Fin n) (Fin n) ℝ) (_h0 : xh 0 = μx) (_hΛ0 : Λ 0 = Sx)
    (_hstep : ∀ (k : ℕ) (hk : k < N),
      let i := σ ⟨k, hk⟩
      let Lk := Λ k * (Ci i)ᵀ * (Ci i * Λ k * (Ci i)ᵀ + Vi i)⁻¹
      xh (k + 1) = xh k + Lk *ᵥ (ηi i - Ci i *ᵥ xh k) ∧ Λ (k + 1) = Λ k - Lk * Ci i * Λ k) :
    let C : Matrix (Σ i, Fin (mi i)) (Fin n) ℝ := Matrix.of fun p j => Ci p.1 p.2 j
    let Sv : Matrix (Σ i, Fin (mi i)) (Σ i, Fin (mi i)) ℝ := blockDiagonal' Vi
    let η : (Σ i, Fin (mi i)) → ℝ := fun p => ηi p.1 p.2
    xh N = μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx) ∧
      Λ N = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx := by
  intro C Sv η
  have claim : ∀ k, k ≤ N → (Λ k).PosDef ∧
      (Λ k)⁻¹ = Sx⁻¹ + ∑ i, (if (σ.symm i).val < k then (Ci i)ᵀ * (Vi i)⁻¹ * Ci i else 0) ∧
      (Λ k)⁻¹ *ᵥ xh k = Sx⁻¹ *ᵥ μx +
        ∑ i, (if (σ.symm i).val < k then ((Ci i)ᵀ * (Vi i)⁻¹) *ᵥ ηi i else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [_hΛ0, _h0, _hSx]
    | succ k ih =>
      intro hk1
      have hk : k < N := by omega
      obtain ⟨hpd, hinv, hvec⟩ := ih hk.le
      obtain ⟨hx, hΛ⟩ := _hstep k hk
      obtain ⟨pd', inv', vec'⟩ := measurementUpdate_information_form (Λ k) hpd (Ci (σ ⟨k, hk⟩))
        (Vi (σ ⟨k, hk⟩)) (_hV _) (xh k) (ηi (σ ⟨k, hk⟩))
      rw [hΛ, hx]
      refine ⟨pd', ?_, ?_⟩
      · rw [inv', hinv, sum_ite_lt_succ σ k hk, add_assoc]
      · rw [vec', hvec, sum_ite_lt_succ σ k hk, add_assoc]
  obtain ⟨hpd, hinv, hvec⟩ := claim N le_rfl
  have hall : ∀ i : Fin N, (σ.symm i).val < N := fun i => (σ.symm i).isLt
  simp only [hall, ite_true] at hinv hvec
  have hSv : Sv.PosDef := posDef_blockDiagonal' Vi _hV
  obtain ⟨hBpd, hBi, hBx⟩ := measurementUpdate_information_form Sx _hSx C Sv hSv μx η
  have hSvi : Sv⁻¹ = blockDiagonal' fun i => (Vi i)⁻¹ := inv_blockDiagonal' Vi _hV
  have hCC : Cᵀ * Sv⁻¹ * C = ∑ i, (Ci i)ᵀ * (Vi i)⁻¹ * Ci i := by
    rw [hSvi]; exact sigma_transpose_blockDiag_mul Ci _
  have hCη : (Cᵀ * Sv⁻¹) *ᵥ η = ∑ i, ((Ci i)ᵀ * (Vi i)⁻¹) *ᵥ ηi i := by
    rw [hSvi]; exact sigma_transpose_blockDiag_mulVec Ci _ ηi
  have hinvN : (Λ N)⁻¹ = (Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx)⁻¹ := by
    rw [hinv, hBi, hCC]
  have hΛN := eq_of_nonsing_inv_eq hpd hBpd hinvN
  refine ⟨?_, hΛN⟩
  have hd : IsUnit (Λ N).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  have key : (Λ N)⁻¹ *ᵥ xh N =
      (Λ N)⁻¹ *ᵥ (μx + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)) := by
    rw [hvec, hinvN, hBx, hCη]
  have := congrArg (fun v => Λ N *ᵥ v) key
  simp only [mulVec_mulVec] at this
  rwa [mul_nonsing_inv _ hd, one_mulVec, one_mulVec] at this

end LinearSystems

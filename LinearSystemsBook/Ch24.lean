/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 24 (Optimal Linear Estimation)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label. It builds on the
Ch. 23 probability notions (`HasFiniteSecondMoments`, `meanVec`, `covMat`, `crossCovMat`);
the definitions new with it are in the library: `mse`,
`IsMMSEEstimator` (module `Estimation/LinearEstimation`) and `gaussianPdf`, `gaussianMeasure`,
`IsGaussianVec` (module `Foundations/Probability`).

Conventions:
- the probability space is a measure space `Ω` whose `volume` is a probability measure; random
  vectors are `x : Ω → Fin n → ℝ`, `E[·]` is `∫ ω, ·`, independence is Mathlib's `IndepFun` /
  `iIndepFun`, "with probability one" is `∀ᵐ ω` (as Ch. 23);
- the joint moments of §24.1 are `μ_x = meanVec x`, `Σ_x = covMat x`, `Σ_xy = crossCovMat x y`,
  `Σ_yx = Σ_xyᵀ`, `Σ_y = covMat y`; `L⋆ = Σ_xyΣ_y⁻¹` and `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_xyᵀ` are written out;
- a linear estimator `Ly + m` is the function `fun η => L *ᵥ η + d` (`d` for the book's `m`, which
  is also a dimension here);
- a jointly Gaussian pair `(x, y)` is `IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) …` with block
  covariance `fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y` on `Fin n ⊕ Fin m`;
- `E[x | y]` is Mathlib's `condExp` given `σ(y)`; a conditional distribution of `x` given `y = η` is
  Mathlib's `condDistrib x y volume η`, for almost every `η` (law of `y`);
- `X ≤ Y` is `(Y - X).PosSemidef`; `≈` is half a unit in the last printed digit (`conv-approx`);
  `θ°` is `θ * π / 180`.
-/

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

namespace LinearSystemsBook.Ch24

open LinearSystems

variable {n m : ℕ} {Ω : Type*} [MeasureSpace Ω]

/-! ### 24.1 The estimation problem -/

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
      (meanVec e = 0 ↔ meanVec (fun ω => φ (y ω)) = meanVec x)) :=
  LinearSystems.mse_spec x y _hx _hy φ

/-- `l24:ex:scalar` `x`, `v` uncorrelated scalars, means `0`, variances `σ_x² = 4`, `σ_v² = 1`,
`y = x + v`. The error `ℓy - x = (ℓ - 1)x + ℓv` of `x̂ = ℓy` has mean `0` and variance
`J(ℓ) = (ℓ - 1)²σ_x² + ℓ²σ_v² = 4(ℓ - 1)² + ℓ²`; `J'(ℓ) = 8(ℓ - 1) + 2ℓ`, the minimizer is
`ℓ⋆ = 4/5`, the minimum `J(ℓ⋆) = 4·(1/25) + 16/25 = 4/5`; `J(0) = σ_x² = 4`, `J(1) = σ_v² = 1`;
`ℓ⋆ = σ_x²/(σ_x² + σ_v²)` and the error variance `σ_x²σ_v²/(σ_x² + σ_v²)` is below both.
DECISION: scalar random variables are `Ω → ℝ` in `L²`; "means zero, variances 4, 1, uncorrelated"
is `E[x] = E[v] = 0`, `E[x²] = 4`, `E[v²] = 1`, `E[xv] = 0`; `J(ℓ) = E[(ℓy - x)²]`. -/
theorem scalar_example [IsProbabilityMeasure (volume : Measure Ω)] (x v : Ω → ℝ)
    (_hx : MemLp x 2) (_hv : MemLp v 2) (_hmx : ∫ ω, x ω = 0) (_hmv : ∫ ω, v ω = 0)
    (_hvx : ∫ ω, x ω ^ 2 = 4) (_hvv : ∫ ω, v ω ^ 2 = 1) (_hxv : ∫ ω, x ω * v ω = 0) :
    let y : Ω → ℝ := fun ω => x ω + v ω
    let J : ℝ → ℝ := fun ℓ => ∫ ω, (ℓ * y ω - x ω) ^ 2
    (∀ ℓ : ℝ, ∀ ω, ℓ * y ω - x ω = (ℓ - 1) * x ω + ℓ * v ω) ∧
    (∀ ℓ : ℝ, ∫ ω, (ℓ * y ω - x ω) = 0) ∧
    (∀ ℓ : ℝ, variance (fun ω => ℓ * y ω - x ω) volume = J ℓ) ∧
    (∀ ℓ : ℝ, J ℓ = (ℓ - 1) ^ 2 * 4 + ℓ ^ 2 * 1) ∧
    (∀ ℓ : ℝ, (ℓ - 1) ^ 2 * 4 + ℓ ^ 2 * 1 = 4 * (ℓ - 1) ^ 2 + ℓ ^ 2) ∧
    (∀ ℓ : ℝ, HasDerivAt J (8 * (ℓ - 1) + 2 * ℓ) ℓ) ∧
    (∀ ℓ : ℝ, J (4 / 5) ≤ J ℓ) ∧ (∀ ℓ : ℝ, J ℓ = J (4 / 5) → ℓ = 4 / 5) ∧
    J (4 / 5) = 4 * (1 / 25) + 16 / 25 ∧ (4 * (1 / 25) + 16 / 25 : ℝ) = 4 / 5 ∧
    J 0 = 4 ∧ J 1 = 1 ∧ (4 / 5 : ℝ) = 4 / (4 + 1) ∧
    J (4 / 5) = 4 * 1 / (4 + 1) ∧ (4 * 1 / (4 + 1) : ℝ) < 4 ∧ (4 * 1 / (4 + 1) : ℝ) < 1 := by
  intro y J
  have hpt : ∀ ℓ : ℝ, ∀ ω, ℓ * y ω - x ω = (ℓ - 1) * x ω + ℓ * v ω := fun ℓ ω => by
    simp only [y]; ring
  have hix := _hx.integrable one_le_two
  have hiv := _hv.integrable one_le_two
  have hmean : ∀ ℓ : ℝ, ∫ ω, (ℓ * y ω - x ω) = 0 := by
    intro ℓ
    simp_rw [hpt ℓ]
    rw [integral_add (hix.const_mul _) (hiv.const_mul _), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, _hmx, _hmv]
    ring
  have hJ : ∀ ℓ : ℝ, J ℓ = (ℓ - 1) ^ 2 * 4 + ℓ ^ 2 * 1 := by
    intro ℓ
    have e : (fun ω => (ℓ * y ω - x ω) ^ 2) = fun ω =>
        (ℓ - 1) ^ 2 * x ω ^ 2 + (2 * (ℓ - 1) * ℓ * (x ω * v ω) + ℓ ^ 2 * v ω ^ 2) := by
      funext ω; rw [hpt]; ring
    simp only [J]
    have i1 : Integrable (fun ω => (ℓ - 1) ^ 2 * x ω ^ 2) := _hx.integrable_sq.const_mul _
    have i2 : Integrable (fun ω => 2 * (ℓ - 1) * ℓ * (x ω * v ω)) :=
      (_hx.integrable_mul _hv).const_mul _
    have i3 : Integrable (fun ω => ℓ ^ 2 * v ω ^ 2) := _hv.integrable_sq.const_mul _
    have i23 : Integrable (fun ω => 2 * (ℓ - 1) * ℓ * (x ω * v ω) + ℓ ^ 2 * v ω ^ 2) :=
      i2.add i3
    rw [e, integral_add i1 i23, integral_add i2 i3,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, _hvx, _hvv, _hxv]
    ring
  have hJf : J = fun ℓ => 5 * ℓ ^ 2 - 8 * ℓ + 4 := by funext ℓ; rw [hJ]; ring
  have hJ45 : J (4 / 5) = 4 / 5 := by rw [hJf]; norm_num
  refine ⟨hpt, hmean, fun ℓ => ?_, hJ, fun ℓ => by ring, fun ℓ => ?_, fun ℓ => ?_,
    fun ℓ h => ?_, by rw [hJ45]; norm_num, by norm_num, by rw [hJf]; norm_num,
    by rw [hJf]; norm_num, by norm_num, by rw [hJ45]; norm_num, by norm_num, by norm_num⟩
  · have hI : Integrable (fun ω => ℓ * y ω - x ω) := by
      simp_rw [hpt ℓ]; exact (hix.const_mul _).add (hiv.const_mul _)
    rw [variance_eq_integral hI.aemeasurable]
    simp only [hmean, sub_zero, J]
  · rw [hJf]
    have := (((hasDerivAt_id' ℓ).pow 2).const_mul 5).sub ((hasDerivAt_id' ℓ).const_mul 8)
      |>.add_const 4
    convert this using 1
    norm_num; ring
  · rw [hJf]; nlinarith [sq_nonneg (ℓ - 4 / 5)]
  · rw [hJf] at h; simp only at h
    nlinarith [sq_nonneg (ℓ - 4 / 5)]

/-- `l24:pro:linmeas` If `x ∈ ℝⁿ` (mean `μ_x`, covariance `Σ_x`) and `v ∈ ℝᵐ` (mean `v̄`, covariance
`Σ_v`) are uncorrelated and `y = Cx + v`, then `μ_y = Cμ_x + v̄`, `Σ_xy = Σ_xCᵀ`,
`Σ_y = CΣ_xCᵀ + Σ_v`.
DECISION: `x`, `v` have finite second moments (so that the moments exist). -/
theorem linmeas_moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (_hxv : crossCovMat x v = 0) (C : Matrix (Fin m) (Fin n) ℝ) :
    let y : Ω → Fin m → ℝ := fun ω => C *ᵥ x ω + v ω
    meanVec y = C *ᵥ meanVec x + meanVec v ∧ crossCovMat x y = covMat x * Cᵀ ∧
      covMat y = C * covMat x * Cᵀ + covMat v :=
  LinearSystems.linearMeasurement_moments x v _hx _hv _hxv C

/-! ### 24.2 The minimum-variance linear estimator -/

/-- `l24:lem:errorcov` With `Σ_y > 0` and `L⋆ = Σ_xyΣ_y⁻¹`, the error `e = Ly + m - x` of a linear
estimator has mean `Lμ_y + m - μ_x` and covariance
`(L - L⋆)Σ_y(L - L⋆)ᵀ + Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. -/
theorem errorcov [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let e : Ω → Fin n → ℝ := fun ω => L *ᵥ y ω + d - x ω
    meanVec e = L *ᵥ meanVec y + d - meanVec x ∧
      covMat e = (L - Ls) * covMat y * (L - Ls)ᵀ +
        (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) :=
  LinearSystems.affineEstimator_errorCov x y _hx _hy _hSy L d

/-- `l24:thm:mvle` For `x`, `y` with finite second moments and `Σ_y > 0`, put `L⋆ = Σ_xyΣ_y⁻¹`,
`x̂ = μ_x + L⋆(y - μ_y)`, `Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`. (i) `x̂` is unbiased with error covariance `Λ`,
`0 ≤ Λ ≤ Σ_x`; (ii) every linear estimator `Ly + m` has error covariance `≥ Λ`, with equality iff
`L = L⋆`; (iii) `x̂` is the unique minimizer of the mean-square error among linear estimators, and
its mean-square error is `Tr Λ`.
DECISION: `x̂` is the linear estimator `φ⋆(η) = μ_x + L⋆(η - μ_y)`; "unique minimizer among linear
estimators": a linear estimator `η ↦ Lη + d` with the same mean-square error is `φ⋆` (as a
function). -/
theorem mvle [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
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
    mse φs x y = trace Λ :=
  LinearSystems.minVarianceLinearEstimator_spec x y _hx _hy _hSy

/-- `l24:pro:orthogonality` The estimator `x̂` of `l24:thm:mvle` is the unique unbiased linear
estimator whose error is uncorrelated with the measurement: `E[(x̂ - x)(y - μ_y)ᵀ] = 0`.
DECISION: hypotheses of `l24:thm:mvle`; uniqueness: an unbiased linear estimator `η ↦ Lη + d` with
`E[(Ly + d - x)(y - μ_y)ᵀ] = 0` is `φ⋆` (as a function). -/
theorem orthogonality [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (_hSy : (covMat y).PosDef) :
    let Ls := crossCovMat x y * (covMat y)⁻¹
    let φs : (Fin m → ℝ) → Fin n → ℝ := fun η => meanVec x + Ls *ᵥ (η - meanVec y)
    meanVec (fun ω => φs (y ω) - x ω) = 0 ∧
    Matrix.of (fun i j => ∫ ω, (φs (y ω) - x ω) i * (y ω j - meanVec y j)) = 0 ∧
    ∀ (L : Matrix (Fin n) (Fin m) ℝ) (d : Fin n → ℝ),
      meanVec (fun ω => L *ᵥ y ω + d - x ω) = 0 →
      Matrix.of (fun i j => ∫ ω, (L *ᵥ y ω + d - x ω) i * (y ω j - meanVec y j)) = 0 →
      (fun η => L *ᵥ η + d) = φs :=
  LinearSystems.linearEstimator_orthogonality x y _hx _hy _hSy

/-- `l24:ex:twocomp` `z = (z₁, z₂)` with mean `(2, 1)` and covariance `Σ = [2, 1; 1, 1]`; estimate
`x = z₁` from `y = z₂`: `μ_x = 2`, `μ_y = 1`, `Σ_x = 2`, `Σ_xy = 1`, `Σ_y = 1`, `L⋆ = 1`,
`Λ = 2 - 1·1·1 = 1`, `ẑ₁ = 2 + (z₂ - 1) = z₂ + 1`; the prior variance `2` is cut in half; the error
`z₂ + 1 - z₁` has variance `[-1, 1]Σ[-1, 1]ᵀ = 2 - 2 + 1 = 1` and covariance with `z₂`
`[-1, 1]Σ[0, 1]ᵀ = -1 + 1 = 0`. Estimating `z₂` from `z₁`: `L⋆ = ½`, `ẑ₂ = 1 + ½(z₁ - 2) = ½z₁`,
`Λ = 1 - ½ = ½`; `ρ = 1/√2` in both directions, each variance reduced by `1 - ρ² = ½`. For any
scalar pair, `Λ = Σ_x(1 - ρ²)`.
DECISION: `z` has finite second moments; scalars are `Fin 1` vectors (`![z ω 0]`), so that the
moments are the Ch. 23 matrices; `ρ = Σ_xy/√(Σ_xΣ_y)`; "for any scalar pair" assumes
`Σ_x, Σ_y > 0` (so that `ρ` is defined); "what a measurement is worth …" is a remark. -/
theorem twocomp_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    (∀ z : Ω → Fin 2 → ℝ, HasFiniteSecondMoments z → meanVec z = ![2, 1] → covMat z = S →
      let x : Ω → Fin 1 → ℝ := fun ω => ![z ω 0]
      let y : Ω → Fin 1 → ℝ := fun ω => ![z ω 1]
      meanVec x = ![2] ∧ meanVec y = ![1] ∧ covMat x = !![2] ∧ crossCovMat x y = !![1] ∧
      covMat y = !![1] ∧ crossCovMat x y * (covMat y)⁻¹ = !![1] ∧
      covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ = !![1] ∧
      (2 - 1 * 1 * 1 : ℝ) = 1 ∧
      (∀ ω, ![2] + !![1] *ᵥ (y ω - ![1]) = ![z ω 1 + 1]) ∧ (1 : ℝ) = 2 / 2 ∧
      variance (fun ω => z ω 1 + 1 - z ω 0) volume = 1 ∧
      ![-1, 1] ⬝ᵥ (S *ᵥ ![-1, 1]) = 2 - 2 + 1 ∧ (2 - 2 + 1 : ℝ) = 1 ∧
      ∫ ω, (z ω 1 + 1 - z ω 0) * (z ω 1 - 1) = 0 ∧
      ![-1, 1] ⬝ᵥ (S *ᵥ ![0, 1]) = -1 + 1 ∧ (-1 + 1 : ℝ) = 0 ∧
      crossCovMat y x * (covMat x)⁻¹ = !![1 / 2] ∧
      (∀ ω, ![1] + !![1 / 2] *ᵥ (x ω - ![2]) = ![1 / 2 * z ω 0]) ∧
      covMat y - crossCovMat y x * (covMat x)⁻¹ * (crossCovMat y x)ᵀ = !![1 / 2] ∧
      (1 - 1 / 2 : ℝ) = 1 / 2 ∧
      crossCovMat x y 0 0 / Real.sqrt (covMat x 0 0 * covMat y 0 0) = 1 / Real.sqrt 2 ∧
      crossCovMat y x 0 0 / Real.sqrt (covMat y 0 0 * covMat x 0 0) = 1 / Real.sqrt 2 ∧
      (1 : ℝ) = 2 * (1 - (1 / Real.sqrt 2) ^ 2) ∧ (1 / 2 : ℝ) = 1 * (1 - (1 / Real.sqrt 2) ^ 2) ∧
      1 - (1 / Real.sqrt 2) ^ 2 = 1 / 2) ∧
    ∀ x y : Ω → Fin 1 → ℝ, HasFiniteSecondMoments x → HasFiniteSecondMoments y →
      0 < covMat x 0 0 → 0 < covMat y 0 0 →
      (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) 0 0 =
        covMat x 0 0 *
          (1 - (crossCovMat x y 0 0 / Real.sqrt (covMat x 0 0 * covMat y 0 0)) ^ 2) := by
  intro S
  have hsq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨fun z hz hm hS => ?_, fun x y hx hy hSx hSy => ?_⟩
  · intro x y
    let F : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let G : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let V : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
    have hx : x = fun ω => F *ᵥ z ω + 0 := by
      funext ω; ext i; fin_cases i; simp [x, F, dotProduct, Fin.sum_univ_two]
    have hy : y = fun ω => G *ᵥ z ω + 0 := by
      funext ω; ext i; fin_cases i; simp [y, G, dotProduct, Fin.sum_univ_two]
    have hmx : meanVec x = ![2] := by
      rw [hx, meanVec_affine hz, hm]; ext i; fin_cases i; simp [F]
    have hmy : meanVec y = ![1] := by
      rw [hy, meanVec_affine hz, hm]; ext i; fin_cases i; simp [G]
    have cxx : covMat x = !![2] := by
      rw [covMat_eq_crossCovMat, hx, crossCovMat_affine hz hz, ← covMat_eq_crossCovMat, hS]
      apply fin_one_mat_ext; simp [F, S, Matrix.mul_apply, Fin.sum_univ_two]
    have cxy : crossCovMat x y = !![1] := by
      rw [hx, hy, crossCovMat_affine hz hz, ← covMat_eq_crossCovMat, hS]
      apply fin_one_mat_ext; simp [F, G, S, Matrix.mul_apply, Fin.sum_univ_two]
    have cyx : crossCovMat y x = !![1] := by
      rw [crossCovMat_comm, cxy]; apply fin_one_mat_ext; simp
    have cyy : covMat y = !![1] := by
      rw [covMat_eq_crossCovMat, hy, crossCovMat_affine hz hz, ← covMat_eq_crossCovMat, hS]
      apply fin_one_mat_ext; simp [G, S, Matrix.mul_apply, Fin.sum_univ_two]
    have i1 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1] := by
      apply fin_one_mat_ext; rw [inv_fin_one_apply]; simp
    have i2 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
      apply fin_one_mat_ext; rw [inv_fin_one_apply]; simp
    -- error e = V z + 1
    have he : (fun ω => z ω 1 + 1 - z ω 0) = fun ω => (V *ᵥ z ω + ![1] : Fin 1 → ℝ) 0 := by
      funext ω; simp [V, dotProduct, Fin.sum_univ_two]; ring
    have hVS : V * S * Vᵀ = !![1] := by
      apply fin_one_mat_ext; simp [V, S, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hVSG : V * S * Gᵀ = !![0] := by
      apply fin_one_mat_ext; simp [V, G, S, Matrix.mul_apply, Fin.sum_univ_two]
    have hme : meanVec (fun ω => V *ᵥ z ω + ![1]) = 0 := by
      rw [meanVec_affine hz, hm]; ext i; fin_cases i; simp [V]; norm_num
    refine ⟨hmx, hmy, cxx, cxy, cyy, ?_, ?_, by norm_num, fun ω => ?_, by norm_num, ?_, ?_,
      by norm_num, ?_, ?_, by norm_num, ?_, fun ω => ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cxy, cyy, i1]; apply fin_one_mat_ext; simp
    · rw [cxx, cxy, cyy, i1]; apply fin_one_mat_ext; simp [vecHead, Function.swap]; norm_num
    · ext i; fin_cases i; simp [y]; ring
    · have hv : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (covMat z *ᵥ v) = variance (fun ω => v ⬝ᵥ z ω) volume :=
        (covMat_eq_secondMoment_sub z hz).2.2.2.2.2.2.1
      have e2 : (fun ω => z ω 1 + 1 - z ω 0) = fun ω => ![-1, 1] ⬝ᵥ z ω + 1 := by
        funext ω; simp [dotProduct, Fin.sum_univ_two]; ring
      rw [e2, variance_add_const (X := fun ω => ![-1, 1] ⬝ᵥ z ω) (hz.dot _).aestronglyMeasurable,
        ← hv, hS]
      simp [S, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp [S, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · simp_rw [congrFun he]
      have h := congrFun (congrFun (crossCovMat_affine hz hz V ![1] G 0) 0) 0
      rw [← covMat_eq_crossCovMat, hS, hVSG] at h
      simp only [crossCovMat, of_apply, hme, ← hy, hmy] at h
      simpa [G, vecHead, vecTail] using h
    · simp [S, mulVec, dotProduct, Fin.sum_univ_two]
    · rw [cyx, cxx, i2]; apply fin_one_mat_ext; simp
    · ext i; fin_cases i; simp [x]; ring
    · rw [cyy, cyx, cxx, i2]; apply fin_one_mat_ext; simp [vecHead, Function.swap]; norm_num
    · rw [cxy, cxx, cyy]; simp
    · rw [cyx, cxx, cyy]; simp
    · rw [hsq]; norm_num
    · rw [hsq]; norm_num
    · rw [hsq]; norm_num
  · have hd : (covMat x - crossCovMat x y * (covMat y)⁻¹ * (crossCovMat x y)ᵀ) 0 0 =
        covMat x 0 0 - crossCovMat x y 0 0 ^ 2 / covMat y 0 0 := by
      simp [Matrix.sub_apply, Matrix.mul_apply]; ring
    rw [hd, div_pow, Real.sq_sqrt (mul_nonneg hSx.le hSy.le)]
    field_simp

/-! ### 24.3 Linear measurements -/

/-- `l24:thm:linmeas` For `x`, `v`, `y = Cx + v` as in `l24:pro:linmeas` with `CΣ_xCᵀ + Σ_v > 0`,
the minimum-variance linear estimator of `x` from `y` is `x̂ = μ_x + L(y - Cμ_x - v̄)`,
`L = Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹`, with error covariance
`Λ = Σ_x - Σ_xCᵀ(CΣ_xCᵀ + Σ_v)⁻¹CΣ_x ≤ Σ_x`.
DECISION: "is the minimum-variance linear estimator" is: `L` and `Λ` are the `L⋆` and `Λ` of
`l24:thm:mvle` for this pair, and `x̂(y)` is its estimate; the error covariance is stated directly.
"Which holds whenever `Σ_v > 0`" is `linmeas_posDef`. -/
theorem linmeas [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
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
    covMat (fun ω => xh ω - x ω) = Λ ∧ (covMat x - Λ).PosSemidef :=
  LinearSystems.linearMeasurement_estimator x v _hx _hv _hxv C _hpos

/-- `l24:thm:linmeas` (part: `Σ_v > 0` suffices) `CΣ_xCᵀ + Σ_v > 0` holds whenever `Σ_v > 0`. -/
theorem linmeas_posDef [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (v : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hv : HasFiniteSecondMoments v)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSv : (covMat v).PosDef) :
    (C * covMat x * Cᵀ + covMat v).PosDef :=
  LinearSystems.linearMeasurement_estimator_posDef x v _hx _hv C _hSv

/-- Helper (l24:ex:beacons, l24:ex:beaconsseq): the beacon directions `80°, 85°, 90°, 95°` through
`10°` and `5°`. -/
theorem beacons_trig :
    Real.cos (80 * Real.pi / 180) = Real.sin (Real.pi / 18) ∧
    Real.sin (80 * Real.pi / 180) = Real.cos (Real.pi / 18) ∧
    Real.cos (85 * Real.pi / 180) = Real.sin (Real.pi / 36) ∧
    Real.sin (85 * Real.pi / 180) = Real.cos (Real.pi / 36) ∧
    Real.cos (90 * Real.pi / 180) = 0 ∧ Real.sin (90 * Real.pi / 180) = 1 ∧
    Real.cos (95 * Real.pi / 180) = -Real.sin (Real.pi / 36) ∧
    Real.sin (95 * Real.pi / 180) = Real.cos (Real.pi / 36) := by
  have e80 : 80 * Real.pi / 180 = Real.pi / 2 - Real.pi / 18 := by ring
  have e85 : 85 * Real.pi / 180 = Real.pi / 2 - Real.pi / 36 := by ring
  have e90 : 90 * Real.pi / 180 = Real.pi / 2 := by ring
  have e95 : 95 * Real.pi / 180 = Real.pi / 36 + Real.pi / 2 := by ring
  rw [e80, e85, e90, e95, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
-- certified numerics: `nlinarith`/`linarith` over many decimal bounds need more heartbeats
/-- Helper (l24:ex:beacons, l24:ex:beaconsseq): certified numerics for the information matrices
`Σ_x⁻¹ + ∑ cᵢcᵢᵀ` of the beacons at `80°` (`(a, b)`), `85°` (`(s, k)`), `90°`, `95°` (`(-s, k)`),
from `sin`, `cos` of `10°` and `5°` to `10⁻⁹`: the determinants are positive, the traces of the
inverses are within `0.005` of the book's values, and the four-beacon inverse matches the book. -/
theorem beacons_numerics (a b s k : ℝ) (ha1 : 0.173648177 < a) (ha2 : a < 0.173648178)
    (hb1 : 0.984807752 < b) (hb2 : b < 0.984807754) (hs1 : 0.087155742 < s)
    (hs2 : s < 0.087155743) (hk1 : 0.996194698 < k) (hk2 : k < 0.996194699) :
    0 < ((1 / 4 + a ^ 2) * (4 + b ^ 2) - (a * b) ^ 2) ∧
    |(4 + b ^ 2) / ((1 / 4 + a ^ 2) * (4 + b ^ 2) - (a * b) ^ 2) + (1 / 4 + a ^ 2) / ((1 / 4 + a ^
        2) * (4 + b ^ 2) - (a * b) ^ 2) - 3.85| < 0.005 ∧
    0 < ((1 / 4 + a ^ 2 + s ^ 2) * (4 + b ^ 2 + k ^ 2) - (a * b + s * k) ^ 2) ∧
    |(4 + b ^ 2 + k ^ 2) / ((1 / 4 + a ^ 2 + s ^ 2) * (4 + b ^ 2 + k ^ 2) - (a * b + s * k) ^ 2) +
        (1 / 4 + a ^ 2 + s ^ 2) / ((1 / 4 + a ^ 2 + s ^ 2) * (4 + b ^ 2 + k ^ 2) - (a * b + s * k)
        ^ 2) - 3.79| < 0.005 ∧
    0 < ((1 / 4 + a ^ 2 + s ^ 2) * (5 + b ^ 2 + k ^ 2) - (a * b + s * k) ^ 2) ∧
    |(5 + b ^ 2 + k ^ 2) / ((1 / 4 + a ^ 2 + s ^ 2) * (5 + b ^ 2 + k ^ 2) - (a * b + s * k) ^ 2) +
        (1 / 4 + a ^ 2 + s ^ 2) / ((1 / 4 + a ^ 2 + s ^ 2) * (5 + b ^ 2 + k ^ 2) - (a * b + s * k)
        ^ 2) - 3.74| < 0.005 ∧
    0 < ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) - (a * b) ^ 2) ∧
    |(5 + b ^ 2 + 2 * k ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) - (a * b) ^
        2) + (1 / 4 + a ^ 2 + 2 * s ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) -
        (a * b) ^ 2) - 3.56| < 0.005 ∧
    |(5 + b ^ 2 + 2 * k ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) - (a * b) ^
        2) - 3.429| < 0.0005 ∧
    |-(a * b) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) - (a * b) ^ 2) - (-0.074)| <
        0.0005 ∧
    |(1 / 4 + a ^ 2 + 2 * s ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) - (a * b)
        ^ 2) - 0.127| < 0.0005 ∧
    |Real.sqrt ((1 / 4 + a ^ 2 + 2 * s ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^
        2) - (a * b) ^ 2)) - 0.36| < 0.005 ∧
    |Real.sqrt ((5 + b ^ 2 + 2 * k ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) -
        (a * b) ^ 2)) - 1.85| < 0.005 ∧
    |Real.sqrt (((5 + b ^ 2 + 2 * k ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2 * k ^ 2) -
        (a * b) ^ 2) + (1 / 4 + a ^ 2 + 2 * s ^ 2) / ((1 / 4 + a ^ 2 + 2 * s ^ 2) * (5 + b ^ 2 + 2
        * k ^ 2) - (a * b) ^ 2)) / 4.25) - 0.91| < 0.005 := by
  have hA : 0.0301536 < a ^ 2 ∧ a ^ 2 < 0.0301537 := ⟨by nlinarith, by nlinarith⟩
  have hB : 0.9698463 < b ^ 2 ∧ b ^ 2 < 0.9698464 := ⟨by nlinarith, by nlinarith⟩
  have hS : 0.0075961 < s ^ 2 ∧ s ^ 2 < 0.0075962 := ⟨by nlinarith, by nlinarith⟩
  have hK : 0.9924038 < k ^ 2 ∧ k ^ 2 < 0.9924039 := ⟨by nlinarith, by nlinarith⟩
  have hP : 0.1710100 < a * b ∧ a * b < 0.1710101 := ⟨by nlinarith, by nlinarith⟩
  have hQ : 0.0868240 < s * k ∧ s * k < 0.0868241 := ⟨by nlinarith, by nlinarith⟩
  have hd1 := det_bounds (m11 := 1 / 4 + a ^ 2) (m22 := 4 + b ^ 2) (p := a * b)
    (l1 := 0.2801536) (u1 := 0.2801537) (l2 := 4.9698463) (u2 := 4.9698464)
    (lp := 0.1710100) (up := 0.1710101)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hd1
  have hd2 := det_bounds (m11 := 1 / 4 + a ^ 2 + s ^ 2) (m22 := 4 + b ^ 2 + k ^ 2) (p := a * b + s
      * k)
    (l1 := 0.2877497) (u1 := 0.2877499) (l2 := 5.9622501) (u2 := 5.9622503)
    (lp := 0.2578340) (up := 0.2578342)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hd2
  have hd3 := det_bounds (m11 := 1 / 4 + a ^ 2 + s ^ 2) (m22 := 5 + b ^ 2 + k ^ 2) (p := a * b + s
      * k)
    (l1 := 0.2877497) (u1 := 0.2877499) (l2 := 6.9622501) (u2 := 6.9622503)
    (lp := 0.2578340) (up := 0.2578342)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hd3
  have hd4 := det_bounds (m11 := 1 / 4 + a ^ 2 + 2 * s ^ 2) (m22 := 5 + b ^ 2 + 2 * k ^ 2) (p := a
      * b)
    (l1 := 0.2953458) (u1 := 0.2953461) (l2 := 7.9546539) (u2 := 7.9546542)
    (lp := 0.1710100) (up := 0.1710101)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at hd4
  refine ⟨by linarith, ?_, by linarith, ?_, by linarith, ?_, by linarith, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · rw [← add_div]
    exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · rw [← add_div]
    exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · rw [← add_div]
    exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · rw [← add_div]
    exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · exact abs_div_sub_lt (by linarith) (by linarith) (by linarith)
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num)
      (by rw [lt_div_iff₀ (by linarith)]; linarith) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num)
      (by rw [lt_div_iff₀ (by linarith)]; linarith) (by rw [div_lt_iff₀ (by linarith)]; linarith)
  · rw [← add_div, div_div]
    exact abs_sqrt_sub_lt (by norm_num) (by norm_num)
      (by rw [lt_div_iff₀ (by linarith)]; linarith) (by rw [div_lt_iff₀ (by linarith)]; linarith)

set_option maxHeartbeats 1000000 in
-- certified numerics: the matrix computations need more than the default heartbeats
/-- `l24:ex:beacons` Range measurements `yᵢ = cᵢᵀx + vᵢ`, `cᵢ = (cos θᵢ, sin θᵢ)`, `Σ_v = I`,
prior `μ_x = (1, 1)`, `Σ_x = diag(4, ¼)`. One beacon at `30°`: `c₁ = (√3/2, ½)`,
`CΣ_xCᵀ + 1 = 4·¾ + ¼·¼ + 1 = 65/16`, `L = (16/65)Σ_xc₁ = (16/65)(2√3, ⅛) ≈ (0.853, 0.031)`,
`Λ = Σ_x - (16/65)Σ_xc₁c₁ᵀΣ_x ≈ [1.046, -0.107; -0.107, 0.246]`; the standard deviations become
`√1.046 ≈ 1.02` (from `2`) and `√0.246 ≈ 0.496` (from `0.5`), and the coordinates become negatively
correlated. Four beacons at `80°, 85°, 90°, 95°`: `Λ ≈ [3.429, -0.074; -0.074, 0.127]`, standard
deviations `√0.127 ≈ 0.36`, `√3.429 ≈ 1.85`; `Tr Λ ≈ 1.29` (one beacon), `≈ 3.56` (four), against
`Tr Σ_x = 4.25`; root-mean-square ratios `(Tr Λ/Tr Σ_x)^{1/2} ≈ 0.55`, `0.91`.
DECISION: the gain and covariance are the formulas of `l24:thm:linmeas` (`Σ_v = I`, `v̄ = 0`); a
printed `√1.046 ≈ 1.02` is stated for the exact `Λ`; "a factor of about two", "hardly at all",
"four are worth less than one" and the closing sentence are remarks. -/
theorem beacons_example :
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1 / 4]
    let c1 : Fin 2 → ℝ := ![Real.sqrt 3 / 2, 1 / 2]
    let C1 : Matrix (Fin 1) (Fin 2) ℝ := !![Real.sqrt 3 / 2, 1 / 2]
    let L1 := Sx * C1ᵀ * (C1 * Sx * C1ᵀ + 1)⁻¹
    let Λ1 := Sx - Sx * C1ᵀ * (C1 * Sx * C1ᵀ + 1)⁻¹ * C1 * Sx
    let deg : ℝ → ℝ := fun θ => θ * Real.pi / 180
    let C4 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j =>
      ![![Real.cos (deg 80), Real.sin (deg 80)], ![Real.cos (deg 85), Real.sin (deg 85)],
        ![Real.cos (deg 90), Real.sin (deg 90)], ![Real.cos (deg 95), Real.sin (deg 95)]] i j
    let Λ4 := Sx - Sx * C4ᵀ * (C4 * Sx * C4ᵀ + 1)⁻¹ * C4 * Sx
    c1 = ![Real.cos (deg 30), Real.sin (deg 30)] ∧
    (C1 * Sx * C1ᵀ + 1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 4 * (3 / 4) + 1 / 4 * (1 / 4) + 1 ∧
    (4 * (3 / 4) + 1 / 4 * (1 / 4) + 1 : ℝ) = 65 / 16 ∧
    (fun i => L1 i 0) = (16 / 65 : ℝ) • (Sx *ᵥ c1) ∧
    Sx *ᵥ c1 = ![2 * Real.sqrt 3, 1 / 8] ∧
    |(16 / 65 : ℝ) * (2 * Real.sqrt 3) - 0.853| < 0.0005 ∧
    |(16 / 65 : ℝ) * (1 / 8) - 0.031| < 0.0005 ∧
    Λ1 = Sx - (16 / 65 : ℝ) • (Sx * vecMulVec c1 c1 * Sx) ∧
    |Λ1 0 0 - 1.046| < 0.0005 ∧ |Λ1 0 1 - (-0.107)| < 0.0005 ∧
    |Λ1 1 0 - (-0.107)| < 0.0005 ∧ |Λ1 1 1 - 0.246| < 0.0005 ∧
    Real.sqrt (Sx 0 0) = 2 ∧ Real.sqrt (Sx 1 1) = 0.5 ∧
    |Real.sqrt (Λ1 0 0) - 1.02| < 0.005 ∧ |Real.sqrt (Λ1 1 1) - 0.496| < 0.0005 ∧ Λ1 0 1 < 0 ∧
    |Λ4 0 0 - 3.429| < 0.0005 ∧ |Λ4 0 1 - (-0.074)| < 0.0005 ∧
    |Λ4 1 0 - (-0.074)| < 0.0005 ∧ |Λ4 1 1 - 0.127| < 0.0005 ∧
    |Real.sqrt (Λ4 1 1) - 0.36| < 0.005 ∧ |Real.sqrt (Λ4 0 0) - 1.85| < 0.005 ∧
    |trace Λ1 - 1.29| < 0.005 ∧ |trace Λ4 - 3.56| < 0.005 ∧ trace Sx = 4.25 ∧
    |Real.sqrt (trace Λ1 / trace Sx) - 0.55| < 0.005 ∧
    |Real.sqrt (trace Λ4 / trace Sx) - 0.91| < 0.005 := by
  intro Sx c1 C1 L1 Λ1 deg C4 Λ4
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3l : 1.7320508 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h3u : Real.sqrt 3 < 1.7320509 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hN : C1 * Sx * C1ᵀ + 1 = !![65 / 16] := by
    ext i j; fin_cases i; fin_cases j
    simp [C1, Sx, vecHead, vecTail, Function.swap]
    nlinarith [h3]
  have hNi : (C1 * Sx * C1ᵀ + 1)⁻¹ = !![16 / 65] := by
    rw [hN]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; norm_num
  have hΛ1 : Λ1 = !![68 / 65, -(4 * Real.sqrt 3) / 65; -(4 * Real.sqrt 3) / 65, 16 / 65] := by
    simp only [Λ1]; rw [hNi]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C1, Sx, vecHead, vecTail, Function.swap] <;> nlinarith [h3]
  have htr : trace Λ1 = 84 / 65 := by rw [hΛ1, trace_fin_two]; simp; norm_num
  have htrS : trace Sx = 4.25 := by simp [Sx, trace_fin_two]; norm_num
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := beacons_trig
  obtain ⟨ha1, ha2, hb1, hb2⟩ := sin_cos_pi_div_18
  obtain ⟨hs1, hs2, hk1, hk2⟩ := sin_cos_pi_div_36
  set a := Real.sin (Real.pi / 18)
  set b := Real.cos (Real.pi / 18)
  set s := Real.sin (Real.pi / 36)
  set k := Real.cos (Real.pi / 36)
  obtain ⟨-, -, -, -, -, -, hd4, htr4, h00, h01, h11, hq11, hq00, hqtr⟩ :=
    beacons_numerics a b s k ha1 ha2 hb1 hb2 hs1 hs2 hk1 hk2
  have hSxd : Sx = Matrix.diagonal ![4, 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hSx : Sx.PosDef := by
    rw [hSxd, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hinfo : Λ4 = (C4ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * C4 + Sx⁻¹)⁻¹ :=
    (linearMeasurement_information_form Sx 1 C4 hSx Matrix.PosDef.one).2.1
  have hSxi : Sx⁻¹ = !![1 / 4, 0; 0, 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Sx]
  have hM : C4ᵀ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * C4 + Sx⁻¹ =
      !![1 / 4 + a ^ 2 + 2 * s ^ 2, a * b; a * b, 5 + b ^ 2 + 2 * k ^ 2] := by
    rw [hSxi, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C4, deg, Matrix.mul_apply, Fin.sum_univ_four, Function.swap, t1, t2, t3, t4, t5, t6,
        t7, t8] <;> ring
  have hΛ4 := hinfo
  rw [hM, inv_fin_two_symm _ _ _ hd4.ne'] at hΛ4
  refine ⟨?_, by rw [hN]; simp; norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htrS, ?_, ?_⟩
  · have : deg 30 = Real.pi / 6 := by simp only [deg]; ring
    rw [this, Real.cos_pi_div_six, Real.sin_pi_div_six]
  · funext i; simp only [L1]; rw [hNi]
    fin_cases i <;> simp [Sx, C1, c1, Matrix.mul_apply, vecHead, vecTail, Function.swap] <;> ring
  · ext i; fin_cases i <;> simp [Sx, c1, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [abs_sub_lt_iff]; constructor <;> nlinarith
  · rw [abs_sub_lt_iff]; constructor <;> norm_num
  · rw [hΛ1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Sx, c1, vecHead, vecTail] <;> ring_nf; nlinarith [h3]
  · rw [show Λ1 0 0 = 68 / 65 by rw [hΛ1]; rfl, abs_lt]; constructor <;> norm_num
  · rw [show Λ1 0 1 = -(4 * Real.sqrt 3) / 65 by rw [hΛ1]; rfl, abs_lt]
    constructor <;> nlinarith
  · rw [show Λ1 1 0 = -(4 * Real.sqrt 3) / 65 by rw [hΛ1]; rfl, abs_lt]
    constructor <;> nlinarith
  · rw [show Λ1 1 1 = 16 / 65 by rw [hΛ1]; rfl, abs_lt]; constructor <;> norm_num
  · rw [show Sx 0 0 = 2 ^ 2 by norm_num [Sx], Real.sqrt_sq (by norm_num)]
  · rw [show Sx 1 1 = 0.5 ^ 2 by norm_num [Sx], Real.sqrt_sq (by norm_num)]
  · rw [show Λ1 0 0 = 68 / 65 by rw [hΛ1]; rfl]
    exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show Λ1 1 1 = 16 / 65 by rw [hΛ1]; rfl]
    exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [show Λ1 0 1 = -(4 * Real.sqrt 3) / 65 by rw [hΛ1]; rfl]
    exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
  · rw [hΛ4]; exact h00
  · rw [hΛ4]; exact h01
  · rw [hΛ4]; exact h01
  · rw [hΛ4]; exact h11
  · rw [hΛ4]; exact hq11
  · rw [hΛ4]; exact hq00
  · rw [htr, abs_sub_lt_iff]; constructor <;> norm_num
  · rw [hΛ4, trace_fin_two]; exact htr4
  · rw [htr, htrS]
    exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [hΛ4, trace_fin_two, htrS]; exact hqtr

/-- `l24:pro:information` For `Σ_x > 0`, `Σ_v > 0`, the gain and error covariance of
`l24:thm:linmeas` are `L = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹CᵀΣ_v⁻¹` and `Λ = (CᵀΣ_v⁻¹C + Σ_x⁻¹)⁻¹`, so
`Λ⁻¹ = Σ_x⁻¹ + CᵀΣ_v⁻¹C` and `L = ΛCᵀΣ_v⁻¹`.
DECISION: a matrix identity, for any `Σ_x = Σ_xᵀ > 0`, `Σ_v = Σ_vᵀ > 0` (the random vectors only
supply these matrices). -/
theorem information (Sx : Matrix (Fin n) (Fin n) ℝ) (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    L = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ * Cᵀ * Sv⁻¹ ∧ Λ = (Cᵀ * Sv⁻¹ * C + Sx⁻¹)⁻¹ ∧
      Λ⁻¹ = Sx⁻¹ + Cᵀ * Sv⁻¹ * C ∧ L = Λ * Cᵀ * Sv⁻¹ :=
  LinearSystems.linearMeasurement_information_form Sx Sv C _hSx _hSv

/-! ### 24.4 Least squares revisited -/

/-- `l24:thm:regls` For `Σ_x > 0`, `Σ_v > 0`, the estimate `x̂` of `l24:thm:linmeas` is the unique
minimizer over `z ∈ ℝⁿ` of `J(z) = (y - v̄ - Cz)ᵀΣ_v⁻¹(y - v̄ - Cz) + (z - μ_x)ᵀΣ_x⁻¹(z - μ_x)`, and
the Hessian of `J` is `2Λ⁻¹`.
DECISION: stated for every measured value `η` of `y` and any `μ_x`, `v̄`, `Σ_x`, `Σ_v > 0`; the
Hessian `H` of the quadratic `J` is given by `J(z + h) + J(z - h) - 2J(z) = hᵀHh` for all `z`,
`h`. -/
theorem regls (Sx : Matrix (Fin n) (Fin n) ℝ) (Sv : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (_hSx : Sx.PosDef) (_hSv : Sv.PosDef) (μx : Fin n → ℝ)
    (vbar η : Fin m → ℝ) :
    let L := Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹
    let Λ := Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx
    let xh := μx + L *ᵥ (η - C *ᵥ μx - vbar)
    let J : (Fin n → ℝ) → ℝ := fun z =>
      (η - vbar - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - vbar - C *ᵥ z)) + (z - μx) ⬝ᵥ (Sx⁻¹ *ᵥ (z - μx))
    (∀ z, J xh ≤ J z) ∧ (∀ z, J z = J xh → z = xh) ∧
      ∀ z h, J (z + h) + J (z - h) - 2 * J z = h ⬝ᵥ ((2 • Λ⁻¹) *ᵥ h) :=
  LinearSystems.regularizedLeastSquares_estimator Sx Sv C _hSx _hSv μx vbar η

/-- `l24:cor:ridge` If `μ_x = 0`, `v̄ = 0`, `Σ_x = α²I`, `Σ_v = β²I`, then
`x̂ = (CᵀC + (β/α)²I)⁻¹Cᵀy`, the minimizer of `‖y - Cz‖₂² + (β/α)²‖z‖₂²`.
DECISION: `α, β > 0` (so that the covariances are positive definite); `x̂` is the formula of
`l24:thm:linmeas` at a measured value `η`; "the minimizer" includes uniqueness. -/
theorem ridge (C : Matrix (Fin m) (Fin n) ℝ) (α β : ℝ) (_hα : 0 < α) (_hβ : 0 < β)
    (η : Fin m → ℝ) :
    let Sx : Matrix (Fin n) (Fin n) ℝ := α ^ 2 • 1
    let Sv : Matrix (Fin m) (Fin m) ℝ := β ^ 2 • 1
    let xh := (0 : Fin n → ℝ) + (Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let K : (Fin n → ℝ) → ℝ := fun z => (η - C *ᵥ z) ⬝ᵥ (η - C *ᵥ z) + (β / α) ^ 2 * (z ⬝ᵥ z)
    xh = (Cᵀ * C + (β / α) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η) ∧
      (∀ z, K xh ≤ K z) ∧ ∀ z, K z = K xh → z = xh :=
  LinearSystems.ridge_estimator C α β _hα _hβ η

/-- `l24:pro:limits` (part: i, uninformative prior) With `v̄ = 0`, `Σ_v > 0`, `C` of full column
rank and `Σ_x = α²Σ₀`, `Σ₀ > 0`: as `α → ∞`, `x̂ → (CᵀΣ_v⁻¹C)⁻¹CᵀΣ_v⁻¹y` and `Λ → (CᵀΣ_v⁻¹C)⁻¹`; the
limit is the weighted least-squares solution (minimizer of `(y - Cz)ᵀΣ_v⁻¹(y - Cz)`), and for
`Σ_v = β²I` it is the least-squares solution `(CᵀC)⁻¹Cᵀy`.
DECISION: `x̂`, `Λ` are the formulas of `l24:thm:linmeas` at a measured value `η`, for any prior
mean `μ_x`; "the weighted least-squares solution of Exercise l03:prob:wls" is stated as the
minimizer of the weighted residual; `β ≠ 0`. -/
theorem limits_prior (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = n)
    (Sv : Matrix (Fin m) (Fin m) ℝ) (S0 : Matrix (Fin n) (Fin n) ℝ) (_hSv : Sv.PosDef)
    (_hS0 : S0.PosDef) (μx : Fin n → ℝ) (η : Fin m → ℝ) :
    let xh : ℝ → Fin n → ℝ := fun α =>
      μx + ((α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹) *ᵥ (η - C *ᵥ μx)
    let Λ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun α =>
      α ^ 2 • S0 - (α ^ 2 • S0) * Cᵀ * (C * (α ^ 2 • S0) * Cᵀ + Sv)⁻¹ * C * (α ^ 2 • S0)
    let zwls := ((Cᵀ * Sv⁻¹ * C)⁻¹ * Cᵀ * Sv⁻¹) *ᵥ η
    Tendsto xh atTop (𝓝 zwls) ∧ Tendsto Λ atTop (𝓝 (Cᵀ * Sv⁻¹ * C)⁻¹) ∧
    (∀ z, (η - C *ᵥ zwls) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ zwls)) ≤ (η - C *ᵥ z) ⬝ᵥ (Sv⁻¹ *ᵥ (η - C *ᵥ z))) ∧
    ∀ β : ℝ, β ≠ 0 → Sv = β ^ 2 • 1 → zwls = ((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ η :=
  LinearSystems.linearMeasurement_limit_uninformative C _hC Sv S0 _hSv _hS0 μx η

/-- `l24:pro:limits` (part: ii, noise-free measurement) With `v̄ = 0`, `C` of full row rank,
`Σ_x > 0`, `Σ_v = β²I`: as `β → 0`, `x̂ → μ_x + Σ_xCᵀ(CΣ_xCᵀ)⁻¹(y - Cμ_x)` and
`Λ → Σ_x - Σ_xCᵀ(CΣ_xCᵀ)⁻¹CΣ_x`; the limit satisfies `Cx̂ = y` and minimizes
`(z - μ_x)ᵀΣ_x⁻¹(z - μ_x)` among the solutions of `Cz = y`; for `μ_x = 0`, `Σ_x = I` it is the
minimum-norm solution `Cᵀ(CCᵀ)⁻¹y`.
DECISION: `β → 0` from above (`𝓝[>] 0`); formulas of `l24:thm:linmeas` at a measured value `η`; the
minimum-norm solution of `l03:thm:minnorm` is `Cᵀ(CCᵀ)⁻¹η`. -/
theorem limits_noisefree (C : Matrix (Fin m) (Fin n) ℝ) (_hC : C.rank = m)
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
    (μx = 0 → Sx = 1 → zs = (Cᵀ * (C * Cᵀ)⁻¹) *ᵥ η) :=
  LinearSystems.linearMeasurement_limit_noiseFree C _hC Sx _hSx μx η

/-- `l24:ex:linefit` Samples `y = (1, 2, 4)` of `a + bt` at `t = 0, 1, 2`: `C = [1, 0; 1, 1; 1, 2]`,
`CᵀC = [3, 3; 3, 5]`, `Cᵀy = (7, 10)`; `Σ_v = I`, `μ_x = 0`, `Σ_x = α²I`, ridge estimate
`x̂ = (CᵀC + α⁻²I)⁻¹Cᵀy`. For `α = 1`, `x̂ = [4, 3; 3, 6]⁻¹(7, 10) = (1/15)[6, -3; -3, 4](7, 10)
= (4/5, 19/15)`, `Λ = (CᵀC + I)⁻¹ = (1/15)[6, -3; -3, 4]`. As `α → ∞`,
`x̂ → (CᵀC)⁻¹Cᵀy = (1/6)[5, -3; -3, 3](7, 10) = (5/6, 3/2)` and `Λ → (CᵀC)⁻¹`; as `α → 0`, `x̂ → 0`.
The slope moves from `1.5` to about `1.27`, the intercept from `0.83` to `0.8`.
DECISION: `x̂(α)`, `Λ(α)` are the formulas of `l24:thm:linmeas` (`v̄ = 0`), stated equal to the
ridge and information forms for every `α > 0`; limits as `α → ∞` and `α → 0⁺`. -/
theorem linefit_example :
    let C : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2]
    let η : Fin 3 → ℝ := ![1, 2, 4]
    let xh : ℝ → Fin 2 → ℝ := fun α =>
      (0 : Fin 2 → ℝ) + ((α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ *
        (C * (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ + 1)⁻¹) *ᵥ (η - C *ᵥ 0 - 0)
    let Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun α =>
      α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ *
        (C * (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ + 1)⁻¹ * C *
          (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Cᵀ * C = !![3, 3; 3, 5] ∧ Cᵀ *ᵥ η = ![7, 10] ∧
    (∀ α : ℝ, 0 < α → xh α = (Cᵀ * C + (α ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η)) ∧
    (∀ α : ℝ, 0 < α → Λ α = (Cᵀ * C + (α ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) ∧
    xh 1 = (!![4, 3; 3, 6] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ ![7, 10] ∧
    (!![4, 3; 3, 6] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1 / 15 : ℝ) • (!![6, -3; -3, 4] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ((1 / 15 : ℝ) • (!![6, -3; -3, 4] : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![7, 10] = ![4 / 5, 19 / 15] ∧
    Λ 1 = (Cᵀ * C + 1)⁻¹ ∧
    (Cᵀ * C + 1)⁻¹ = (1 / 15 : ℝ) • (!![6, -3; -3, 4] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Tendsto xh atTop (𝓝 ((Cᵀ * C)⁻¹ *ᵥ (Cᵀ *ᵥ η))) ∧
    (Cᵀ * C)⁻¹ = (1 / 6 : ℝ) • (!![5, -3; -3, 3] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ((1 / 6 : ℝ) • (!![5, -3; -3, 3] : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![7, 10] = ![5 / 6, 3 / 2] ∧
    Tendsto Λ atTop (𝓝 (Cᵀ * C)⁻¹) ∧ Tendsto xh (𝓝[>] 0) (𝓝 0) ∧
    |(19 / 15 : ℝ) - 1.27| < 0.005 ∧ |(5 / 6 : ℝ) - 0.83| < 0.005 ∧ (4 / 5 : ℝ) = 0.8 ∧
    (3 / 2 : ℝ) = 1.5 := by
  intro C η xh Λ
  have hCC : Cᵀ * C = !![3, 3; 3, 5] := by
    ext i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [C, Fin.sum_univ_succ] <;> norm_num
  have hCη : Cᵀ *ᵥ η = ![7, 10] := by
    ext i; fin_cases i <;> simp [C, η, mulVec, dotProduct, Fin.sum_univ_succ] <;> norm_num
  have hinv1 : (!![4, 3; 3, 6] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1 / 15 : ℝ) • (!![6, -3; -3, 4] : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hinv2 : (Cᵀ * C)⁻¹ = (1 / 6 : ℝ) • (!![5, -3; -3, 3] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hCC]; apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hCC1 : Cᵀ * C + 1 = !![4, 3; 3, 6] := by
    rw [hCC]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hSv : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := PosDef.one
  have hform : ∀ α : ℝ, 0 < α →
      xh α = (Cᵀ * C + (α ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ (Cᵀ *ᵥ η) ∧
      Λ α = (Cᵀ * C + (α ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
    intro α hα
    have ha : 0 < α ^ 2 := by positivity
    have hSx : (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := PosDef.one.smul ha
    obtain ⟨hL, hΛ, -, -⟩ := linearMeasurement_information_form _ _ C hSx hSv
    have hinvS : (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (α ^ 2)⁻¹ • 1 := by
      apply inv_eq_left_inv
      rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ ha.ne', one_smul]
    simp only [hinvS, inv_one, Matrix.mul_one] at hL hΛ
    refine ⟨?_, hΛ⟩
    simp only [xh, zero_add, mulVec_zero, sub_zero]
    rw [hL, mulVec_mulVec]
  have hdet : IsUnit (Cᵀ * C).det := by
    rw [hCC, isUnit_iff_ne_zero, det_fin_two_of]; norm_num
  have hrank : C.rank = 2 := by
    apply le_antisymm (by simpa using C.rank_le_width)
    have h1 := rank_mul_le_right Cᵀ C
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hdet)] at h1
    simpa using h1
  obtain ⟨hlx, hlΛ, -, -⟩ := linearMeasurement_limit_uninformative C hrank 1 1 hSv PosDef.one 0 η
  have hxeq : (fun α : ℝ => (0 : Fin 2 → ℝ) + ((α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ *
      (C * (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ + 1)⁻¹) *ᵥ (η - C *ᵥ 0)) = xh := by
    funext α; simp [xh]
  rw [hxeq] at hlx
  simp only [inv_one, Matrix.mul_one] at hlx hlΛ
  rw [← mulVec_mulVec] at hlx
  have h1 := hform 1 one_pos
  simp only [one_pow, inv_one, one_smul] at h1
  refine ⟨hCC, hCη, fun α hα => (hform α hα).1, fun α hα => (hform α hα).2, ?_, hinv1, ?_,
    h1.2, by rw [hCC1, hinv1], hlx, hinv2, ?_, hlΛ, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [h1.1, hCC1, hCη]
  · ext i; fin_cases i <;> simp <;> norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · have hc : Continuous fun α : ℝ => C * (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) := by fun_prop
    have hinvc : ContinuousAt (fun α : ℝ => (C * (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ +
        (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) 0 := by
      refine (continuousAt_matrix_inv _ ?_).comp hc.continuousAt
      rw [Ring.inverse_eq_inv']; apply continuousAt_inv₀; simp
    have hF : Continuous fun q : ℝ × Matrix (Fin 3) (Fin 3) ℝ => (0 : Fin 2 → ℝ) +
        ((q.1 ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Cᵀ * q.2) *ᵥ (η - C *ᵥ 0 - 0) := by
      fun_prop
    have hxc : ContinuousAt xh 0 :=
      hF.continuousAt.comp (f := fun α : ℝ => (α, (C * (α ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        Cᵀ + (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹)) (continuousAt_id.prodMk hinvc)
    have h0 : xh 0 = 0 := by simp [xh]
    have := hxc.tendsto
    rw [h0] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-! ### 24.5 Gaussian random vectors -/

/-- `l24:def:gaussian` For `μ ∈ ℝⁿ` and `Σ = Σᵀ > 0`, `x ~ 𝒩(μ, Σ)` if it has the density
`p_x(v) = (2π)^{-n/2}(det Σ)^{-1/2} exp(-½(v - μ)ᵀΣ⁻¹(v - μ))`; `w ~ 𝒩(0, I)` is standard.
DECISION: the `IsGaussianVec x μ Σ` (`x` measurable with law `gaussianMeasure μ Σ`, Lebesgue
measure with density `gaussianPdf μ Σ`), stated as its unfolding; standard is
`IsGaussianVec w 0 1`. -/
theorem gaussian_spec (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVec x μ S ↔ Sᵀ = S ∧ S.PosDef ∧ Measurable x ∧
      volume.map x = volume.withDensity fun v => ENNReal.ofReal (gaussianPdf μ S v)) ∧
    ∀ v, gaussianPdf μ S v = (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)))) :=
  LinearSystems.isGaussianVec_spec x μ S

/-- `l24:lem:standard` (i) `w ~ 𝒩(0, Iₙ)` iff its components are independent `𝒩(0, 1)`; (ii) for
invertible `G` and `μ`, `x ~ 𝒩(μ, GGᵀ)` iff `w = G⁻¹(x - μ) ~ 𝒩(0, I)`; in particular
`x ~ 𝒩(μ, Σ)` iff `Σ^{-1/2}(x - μ)` is standard.
DECISION: `w`, `x` measurable; `𝒩(0, 1)` is Mathlib's `gaussianReal 0 1`; `Σ^{-1/2}` is `R⁻¹` for
the symmetric positive definite square root `R` of `Σ` (`R * R = Σ`), quantified over such `R`. -/
theorem standard [IsProbabilityMeasure (volume : Measure Ω)] :
    (∀ w : Ω → Fin n → ℝ, Measurable w →
      (IsGaussianVec w 0 1 ↔ iIndepFun (fun i ω => w ω i) ∧
        ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1)) ∧
    (∀ (G : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), IsUnit G.det →
      Measurable x →
      (IsGaussianVec x μ (G * Gᵀ) ↔ IsGaussianVec (fun ω => G⁻¹ *ᵥ (x ω - μ)) 0 1)) ∧
    ∀ (S R : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), Rᵀ = R → R.PosDef →
      R * R = S → Measurable x →
      (IsGaussianVec x μ S ↔ IsGaussianVec (fun ω => R⁻¹ *ᵥ (x ω - μ)) 0 1) :=
  LinearSystems.isGaussianVec_standard

/-- `l24:pro:moments` If `x ~ 𝒩(μ, Σ)` then `x` has finite second moments, mean `μ` and
covariance `Σ`. -/
theorem moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S :=
  LinearSystems.isGaussianVec_moments x μ S _hx

/-- `l24:ex:plane` `x ~ 𝒩(μ, Σ)`, `μ = (2, 1)`, `Σ = [2, 1; 1, 1]`: `x₁` has mean `2` and standard
deviation `√2`, `x₂` mean `1` and standard deviation `1`, correlation `ρ = 1/√(2·1) = 1/√2`;
`E[‖x - μ‖₂²] = Tr Σ = 3`; the density is `(1/2π) exp(-½(v - μ)ᵀ[1, -1; -1, 2](v - μ))`, since
`det Σ = 1` and `Σ⁻¹ = [1, -1; -1, 2]`.
DECISION: the standard deviation is `√(variance)`; `ρ = Σ₁₂/(σ₁σ₂)`; the closing sentence is a
remark. -/
theorem plane_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let μ : Fin 2 → ℝ := ![2, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    ∀ x : Ω → Fin 2 → ℝ, IsGaussianVec x μ S →
      ∫ ω, x ω 0 = 2 ∧ Real.sqrt (variance (fun ω => x ω 0) volume) = Real.sqrt 2 ∧
      ∫ ω, x ω 1 = 1 ∧ Real.sqrt (variance (fun ω => x ω 1) volume) = 1 ∧
      covMat x 0 1 / (Real.sqrt 2 * 1) = 1 / Real.sqrt (2 * 1) ∧
      1 / Real.sqrt (2 * 1) = 1 / Real.sqrt 2 ∧
      ∫ ω, (x ω - μ) ⬝ᵥ (x ω - μ) = trace S ∧ trace S = 3 ∧
      (∀ v, gaussianPdf μ S v =
        1 / (2 * Real.pi) * Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (!![1, -1; -1, 2] *ᵥ (v - μ))))) ∧
      S.det = 1 ∧ S⁻¹ = !![1, -1; -1, 2] := by
  intro μ S x hx
  obtain ⟨hfm, hmean, hcov⟩ := isGaussianVec_moments x μ S hx
  have hxm := hx.2.2.1
  have hm : ∀ i, ∫ ω, x ω i = μ i := fun i => congrFun hmean i
  have hc : ∀ i j, ∫ ω, (x ω i - μ i) * (x ω j - μ j) = S i j := by
    intro i j
    have := congrFun (congrFun hcov i) j
    simpa only [covMat, of_apply, hmean] using this
  have hvar : ∀ i, variance (fun ω => x ω i) volume = S i i := by
    intro i
    rw [variance_eq_integral (X := fun ω => x ω i) ((measurable_pi_apply i).comp hxm).aemeasurable,
      hm, ← hc i i]
    congr 1; funext ω; ring
  have hdet : S.det = 1 := by simp [S, det_fin_two]; norm_num
  have hinv : S⁻¹ = !![1, -1; -1, 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [S] <;> norm_num
  have htr : trace S = 3 := by simp [S, trace, Fin.sum_univ_two]; norm_num
  refine ⟨by rw [hm]; rfl, by rw [hvar]; rfl, by rw [hm]; rfl, by rw [hvar]; simp [S], ?_,
    by norm_num, ?_, htr, fun v => ?_, hdet, hinv⟩
  · rw [hcov]; simp [S]
  · simp only [dotProduct, Pi.sub_apply]
    rw [MeasureTheory.integral_finsetSum (f := fun i ω => (x ω i - μ i) * (x ω i - μ i)) Finset.univ
      fun i _ => (hfm.centered i _).integrable_mul (hfm.centered i _)]
    simp only [hc, trace, diag]
  · simp only [gaussianPdf, hdet, hinv, Fintype.card_fin]
    norm_num
    rw [Real.rpow_neg_one, mul_inv]
    ring

/-- `l24:pro:ellipsoid` For `x ~ 𝒩(μ, Σ)` with spectral decomposition `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal
`uᵢ`, `λᵢ > 0`) and `E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}`: (i) `E_α` is the ellipsoid with center
`μ` and semi-axes `√(αλᵢ)` along `uᵢ`; for a unit `c`, `cᵀx` has variance `cᵀΣc`, smallest
(`= λ_min`) along its eigenvector and largest (`= λ_max`) along its eigenvector;
(ii) `Pr(x ∈ E_α) = Pr(‖w‖₂² ≤ α)` for a standard `w`, the chi-square distribution function with
`n` degrees of freedom at `α`, independent of `μ` and `Σ`.
DECISION: `α > 0`; "the ellipsoid with center `μ` and semi-axes `√(αλᵢ)` along `uᵢ`" is
`{μ + ∑ sᵢuᵢ : ∑ (sᵢ/√(αλᵢ))² ≤ 1}`; `λ_min`/`λ_max` are any `λᵢ` below/above all others, attained
at `uᵢ`; `Pr(‖w‖₂² ≤ α)` is the `𝒩(0, I)` measure of `{v : vᵀv ≤ α}`, the chi-square distribution
function by definition (no chi-square object), and the same for every standard `w` on `Ω`. -/
theorem ellipsoid [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) (lam : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) (_hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (_hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (_hlam : ∀ i, 0 < lam i) (α : ℝ)
    (_hα : 0 < α) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    -- (i)
    E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} ∧
    (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c)) ∧
    (∀ i, (∀ j, lam i ≤ lam j) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → lam i ≤ c ⬝ᵥ (S *ᵥ c)) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    (∀ i, (∀ j, lam j ≤ lam i) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → c ⬝ᵥ (S *ᵥ c) ≤ lam i) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    -- (ii)
    volume (x ⁻¹' E) = gaussianMeasure (0 : Fin n → ℝ) 1 {v | v ⬝ᵥ v ≤ α} ∧
    ∀ w : Ω → Fin n → ℝ, IsGaussianVec w 0 1 → volume (x ⁻¹' E) = volume {ω | w ω ⬝ᵥ w ω ≤ α} :=
  LinearSystems.gaussian_confidence_ellipsoid x μ S _hx lam u _hu _hS _hlam α _hα

/-- `l24:thm:affine` If `x ~ 𝒩(μ, Σ)` in `ℝⁿ`, `F ∈ ℝ^{p×n}` has full row rank `p` and `b ∈ ℝᵖ`,
then `Fx + b ~ 𝒩(Fμ + b, FΣFᵀ)`. -/
theorem affine_gaussian {p : ℕ} (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (_hx : IsGaussianVec x μ S) (F : Matrix (Fin p) (Fin n) ℝ) (_hF : F.rank = p)
    (b : Fin p → ℝ) :
    IsGaussianVec (fun ω => F *ᵥ x ω + b) (F *ᵥ μ + b) (F * S * Fᵀ) :=
  LinearSystems.isGaussianVec_affine x μ S _hx F _hF b

/-- `l24:def:gaussian` (part: degenerate extension, the remark after `l24:thm:affine`) For
`Σ = Σᵀ > 0` the extended convention agrees with the definition:
`x = μ + Gw` for some `G` with `GGᵀ = Σ` and some standard `w` iff `x ~ 𝒩(μ, Σ)`.
DECISION: the book's remark extends `𝒩(μ, Σ)` to `Σ ≥ 0` (`IsGaussianVecPSD`); Ch. 25–26 use this
sense. This lemma states that the two senses agree when `Σ > 0` (with `w` on the same probability
space as `x`). -/
theorem gaussianPSD_iff [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosDef) (_hSt : Sᵀ = S) :
    IsGaussianVecPSD x μ S ↔ IsGaussianVec x μ S :=
  LinearSystems.isGaussianVecPSD_iff_isGaussianVec x μ S _hS _hSt

/-- `l24:def:gaussian` (part: degenerate law, the remark after `l24:thm:affine`) The convention is
well posed: if `x = μ + Gw` with `GGᵀ = Σ ≥ 0` and `w` standard, the
law of `x` is `𝒩(μ, Σ)` (`gaussianMeasurePSD μ Σ`), whatever `G`; for `Σ > 0` this law is the one
of Definition `l24:def:gaussian` (density `p_x`).
DECISION: the possibly degenerate law is Mathlib's `multivariateGaussian` (`gaussianMeasurePSD`);
"depends on `G` only through `Σ`" is stated as: the law is `gaussianMeasurePSD μ Σ` for every
admissible `G`, `w`. -/
theorem gaussianPSD_law [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVecPSD x μ S → Measurable x ∧ volume.map x = gaussianMeasurePSD μ S) ∧
    (S.PosDef → gaussianMeasurePSD μ S = gaussianMeasure μ S) :=
  LinearSystems.isGaussianVecPSD_law x μ S

/-- `l24:pro:uncorr` If `(x, y)` is jointly Gaussian with positive definite joint covariance and
`x`, `y` are uncorrelated (`Σ_xy = 0`), they are independent.
DECISION: jointly Gaussian is `IsGaussianVec` of `Sum.elim (x ω) (y ω)` (which includes the
positive definite covariance). -/
theorem uncorr [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μ : Fin n ⊕ Fin m → ℝ) (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) μ S) (_hc : crossCovMat x y = 0) :
    IndepFun x y :=
  LinearSystems.indepFun_of_gaussian_uncorrelated x y μ S _hxy _hc

/-! ### 24.6 Conditioning and the optimal estimator -/

/-- `l24:def:mmse` For `x`, `y` with finite second moments, an MMSE estimator of `x` from `y` is a
function `φ⋆ : ℝᵐ → ℝⁿ` minimizing `J(φ) = E[‖φ(y) - x‖₂²]` over all `φ` for which the expectation
is finite.
DECISION: the `IsMMSEEstimator`: `φ` ranges over Borel measurable functions with integrable
squared error (so that `φ(y)` is a random vector and `J(φ)` is finite), and `φ⋆` is one of them. -/
theorem mmse_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y)
    (φs : (Fin m → ℝ) → Fin n → ℝ) :
    IsMMSEEstimator φs x y ↔ Measurable φs ∧
      Integrable (fun ω => (φs (y ω) - x ω) ⬝ᵥ (φs (y ω) - x ω)) ∧
      ∀ φ : (Fin m → ℝ) → Fin n → ℝ, Measurable φ →
        Integrable (fun ω => (φ (y ω) - x ω) ⬝ᵥ (φ (y ω) - x ω)) → mse φs x y ≤ mse φ x y :=
  LinearSystems.isMMSEEstimator_spec x y _hx _hy φs

/-- `l24:thm:condmean` The MMSE estimator is `φ⋆(y) = E[x | y]`: for every estimator `φ`,
`J(φ) = E[‖φ(y) - E[x | y]‖₂²] + E[‖E[x | y] - x‖₂²] ≥ J(φ⋆)`, with equality iff
`φ(y) = E[x | y]` with probability one.
DECISION: `x`, `y` measurable with finite second moments; `E[x | y]` is `condExp` given `σ(y)`;
`φ⋆` is a Borel function with `φ⋆(y) = E[x | y]` a.s. (Doob–Dynkin), asserted to exist and to be an
MMSE estimator; "every estimator" ranges over Borel `φ` with finite `J(φ)`. -/
theorem condmean [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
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
        (mse φ x y = mse φs x y ↔ (fun ω => φ (y ω)) =ᵐ[volume] ce) :=
  LinearSystems.condExp_isMMSEEstimator x y _hx _hy _hxm _hym

/-- `l24:lem:schur` For `Σ = [Σ_x, Σ_xy; Σ_yx, Σ_y]` symmetric positive definite, `L = Σ_xyΣ_y⁻¹`,
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`: `Σ = [I, L; 0, I][Λ, 0; 0, Σ_y][I, 0; Lᵀ, I]`, `Λ > 0`,
`det Σ = det Λ det Σ_y`, and `Σ⁻¹ = [Λ⁻¹, -Λ⁻¹L; -LᵀΛ⁻¹, Σ_y⁻¹ + LᵀΛ⁻¹L]`.
DECISION: symmetry is `Σ_yx = Σ_xyᵀ`, so `Σ = fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`, positive definite. -/
theorem schur (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ) (_hS : (fromBlocks Sx Sxy Sxyᵀ Sy).PosDef) :
    let L := Sxy * Sy⁻¹
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    fromBlocks Sx Sxy Sxyᵀ Sy = fromBlocks 1 L 0 1 * fromBlocks Λ 0 0 Sy * fromBlocks 1 0 Lᵀ 1 ∧
    Λ.PosDef ∧ (fromBlocks Sx Sxy Sxyᵀ Sy).det = Λ.det * Sy.det ∧
    (fromBlocks Sx Sxy Sxyᵀ Sy)⁻¹ = fromBlocks Λ⁻¹ (-(Λ⁻¹ * L)) (-(Lᵀ * Λ⁻¹))
      (Sy⁻¹ + Lᵀ * Λ⁻¹ * L) :=
  LinearSystems.fromBlocks_schur_factorization Sx Sxy Sy _hS

/-- `l24:lem:conddens` If `y ∈ ℝᵐ`, `ẽ ∈ ℝⁿ` are independent with densities `p_y`, `p_ẽ`, `g` is
measurable and `x = g(y) + ẽ`, then the conditional density of `x` given `y = η` is
`p_{x|y}(v | η) = p_ẽ(v - g(η))`.
DECISION: `y`, `ẽ` measurable; a density is a measurable `p ≥ 0` with law `= volume.withDensity p`;
the conditional density is the density of the regular conditional distribution
`condDistrib x y volume η`, for almost every `η` (law of `y`). -/
theorem conddens [IsProbabilityMeasure (volume : Measure Ω)] (y : Ω → Fin m → ℝ)
    (e : Ω → Fin n → ℝ) (_hy : Measurable y) (_he : Measurable e) (_hind : IndepFun y e)
    (py : (Fin m → ℝ) → ℝ) (pe : (Fin n → ℝ) → ℝ) (_hpy : Measurable py) (_hpe : Measurable pe)
    (_hpy0 : ∀ v, 0 ≤ py v) (_hpe0 : ∀ v, 0 ≤ pe v)
    (_hlawy : volume.map y = volume.withDensity fun v => ENNReal.ofReal (py v))
    (_hlawe : volume.map e = volume.withDensity fun v => ENNReal.ofReal (pe v))
    (g : (Fin m → ℝ) → Fin n → ℝ) (_hg : Measurable g) :
    let x : Ω → Fin n → ℝ := fun ω => g (y ω) + e ω
    ∀ᵐ η ∂(volume.map y),
      condDistrib x y volume η = volume.withDensity fun v => ENNReal.ofReal (pe (v - g η)) :=
  LinearSystems.condDistrib_add_indep_density y e _hy _he _hind py pe _hpy _hpe _hpy0 _hpe0 _hlawy
    _hlawe g _hg

/-- `l24:thm:conditioning` If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and positive
definite covariance `[Σ_x, Σ_xy; Σ_yx, Σ_y]`, then given `y = η`, `x` is Gaussian,
`x | (y = η) ~ 𝒩(μ_x + Σ_xyΣ_y⁻¹(η - μ_y), Σ_x - Σ_xyΣ_y⁻¹Σ_yx)`.
DECISION: jointly Gaussian as in `uncorr`, covariance `fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`; the
conditional distribution is `condDistrib x y volume η` for almost every `η` (law of `y`);
"is Gaussian" includes `Λ = Λᵀ > 0`. -/
theorem conditioning [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    Λᵀ = Λ ∧ Λ.PosDef ∧
      ∀ᵐ η ∂(volume.map y),
        condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ :=
  LinearSystems.gaussian_conditioning x y μx μy Sx Sxy Sy _hxy

/-- `l24:cor:gaussmmse` Under the hypotheses of `l24:thm:conditioning`, the MMSE estimator is the
minimum-variance linear estimator, `E[x | y] = x̂ = μ_x + Σ_xyΣ_y⁻¹(y - μ_y)`; no estimator has
smaller mean-square error than `Tr Λ`; the error `x - x̂` is `𝒩(0, Λ)` and independent of `y`; the
conditional covariance of `x` given `y` is `Λ` whatever the value of `y`.
DECISION: `E[x | y]` is `condExp` given `σ(y)`, equal a.s.; "no estimator of any kind" ranges over
Borel `φ` with finite `J(φ)`; the conditional mean and covariance are those of
`condDistrib x y volume η`, for almost every `η`. -/
theorem gaussmmse [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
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
      ∀ i j, ∫ v, (v i - φs η i) * (v j - φs η j) ∂(condDistrib x y volume η) = Λ i j :=
  LinearSystems.gaussian_mmse_affine x y μx μy Sx Sxy Sy _hxy

/-- `l24:ex:condplane` For `x ~ 𝒩((2, 1), [2, 1; 1, 1])` observed `x₂ = 3`: by
`l24:thm:conditioning`, `x₁ | (x₂ = 3) ~ 𝒩(2 + 1·(3 - 1), 2 - 1) = 𝒩(4, 1)`; before, `x₁` was
`𝒩(2, 2)`; `x₂ = 3` is two standard deviations above its mean; the conditional mean moves up by `2`
and the variance halves; a `90%` interval for `x₁` is `4 ± 1.645`; in the other direction
`x₂ | (x₁ = η) ~ 𝒩(½η, ½)`.
DECISION: scalars are `Fin 1` vectors; the conditional laws are `condDistrib` for almost every
observed value (law of the observed coordinate), stated for every value `η` through the formula of
`l24:thm:conditioning`, evaluated at `η = 3`; "a 90% interval" is `|Pr(4 - 1.645 ≤ x₁ ≤ 4 + 1.645)
- 0.90| < 0.005` under `𝒩(4, 1)`; "whichever value is observed …" is a remark (the variance does
not depend on `η`).
The `90%` interval (`Φ(1.645) ≈ 0.95`) is proved numerically by the library's
`gaussianReal_Icc_1645`: alternating Taylor bounds of `e^{-x²/2}`, integrated. -/
theorem condplane_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let μ : Fin 2 → ℝ := ![2, 1]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    ∀ x : Ω → Fin 2 → ℝ, IsGaussianVec x μ S →
      let x1 : Ω → Fin 1 → ℝ := fun ω => ![x ω 0]
      let x2 : Ω → Fin 1 → ℝ := fun ω => ![x ω 1]
      (∀ᵐ η ∂(volume.map x2),
        condDistrib x1 x2 volume η = gaussianMeasure ![2 + 1 * (η 0 - 1)] !![2 - 1]) ∧
      (2 + 1 * (3 - 1) : ℝ) = 4 ∧ (2 - 1 : ℝ) = 1 ∧
      IsGaussianVec x1 ![2] !![2] ∧ ((3 : ℝ) - 1) / Real.sqrt 1 = 2 ∧ (4 - 2 : ℝ) = 2 ∧
      (1 : ℝ) = 2 / 2 ∧
      |(gaussianReal 4 1 (Set.Icc (4 - 1.645) (4 + 1.645))).toReal - 0.90| < 0.005 ∧
      ∀ᵐ η ∂(volume.map x1),
        condDistrib x2 x1 volume η = gaussianMeasure ![1 / 2 * η 0] !![1 / 2] := by
  intro μ S x hx x1 x2
  -- joint laws of (x₁, x₂) and (x₂, x₁)
  set e1 : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (finSumFinEquiv (m := 1) (n := 1)).symm
  set e2 : Fin 2 ≃ Fin 1 ⊕ Fin 1 := (Equiv.swap 0 1).trans (finSumFinEquiv (m := 1) (n := 1)).symm
  have h12 := hx.reindex e1
  have h21 := hx.reindex e2
  have hz12 : (fun ω k => x ω (e1.symm k)) = fun ω => Sum.elim (x1 ω) (x2 ω) := by
    funext ω k; rcases k with k | k <;> fin_cases k <;> rfl
  have hz21 : (fun ω k => x ω (e2.symm k)) = fun ω => Sum.elim (x2 ω) (x1 ω) := by
    funext ω k; rcases k with k | k <;> fin_cases k <;> rfl
  have hm12 : (fun k => μ (e1.symm k)) = Sum.elim ![2] ![1] := by
    funext k; rcases k with k | k <;> fin_cases k <;> rfl
  have hm21 : (fun k => μ (e2.symm k)) = Sum.elim ![1] ![2] := by
    funext k; rcases k with k | k <;> fin_cases k <;> rfl
  have hS12 : S.reindex e1 e1 = fromBlocks !![2] !![1] !![1]ᵀ !![1] := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hS21 : S.reindex e2 e2 = fromBlocks !![1] !![1] !![1]ᵀ !![2] := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  rw [hz12, hm12, hS12] at h12
  rw [hz21, hm21, hS21] at h21
  obtain ⟨-, -, hc12⟩ := gaussian_conditioning x1 x2 ![2] ![1] !![2] !![1] !![1] h12
  obtain ⟨-, -, hc21⟩ := gaussian_conditioning x2 x1 ![1] ![2] !![1] !![1] !![2] h21
  -- the marginal of x₁ (l24:thm:affine with F = [1 0])
  have hx1 : IsGaussianVec x1 ![2] !![2] := by
    set F : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    have hF : F.rank = 1 := by
      rw [← rank_self_mul_transpose]
      have : F * Fᵀ = 1 := by ext i j; fin_cases i; fin_cases j; simp [F, vecHead, Function.swap]
      rw [this, rank_one, Fintype.card_fin]
    have h := isGaussianVec_affine x μ S hx F hF 0
    have e1 : (fun ω => F *ᵥ x ω + 0) = x1 := by
      funext ω k; fin_cases k; simp [F, x1, dotProduct, Fin.sum_univ_two]
    have e2 : F *ᵥ μ + 0 = ![2] := by
      funext k; fin_cases k; simp [F, μ]
    have e3 : F * S * Fᵀ = !![2] := by
      ext i j; fin_cases i; fin_cases j; simp [F, S, Matrix.mul_apply, Fin.sum_univ_two]
    rwa [e1, e2, e3] at h
  have hinv1 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1] := by
    rw [show (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = 1 by
      ext i j; fin_cases i; fin_cases j; rfl, inv_one]
  have hinv2 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / 2] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp
  refine ⟨?_, by norm_num, by norm_num, hx1, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · filter_upwards [hc12] with η h
    rw [h, hinv1]
    congr 1
    · funext k; fin_cases k; simp [vecHead]
    · ext i j; fin_cases i; fin_cases j; simp [vecHead, Function.swap]
  · exact LinearSystems.gaussianReal_Icc_1645 4
  · filter_upwards [hc21] with η h
    rw [h, hinv2]
    congr 1
    · funext k; fin_cases k; simp [vecHead]; ring
    · ext i j; fin_cases i; fin_cases j; simp [vecHead, Function.swap]; norm_num

/-- `l24:ex:nonlinear` `y` takes `-1, 0, 1` each with probability `⅓` and `x = y²`: `E[x | y] = y²`,
the MMSE estimator has error zero; `μ_y = 0`, `Σ_y = E[y²] = ⅔`, `μ_x = ⅔`, the cross-covariance
`E[y³] - μ_xμ_y = 0`, so `L⋆ = 0`, `x̂ = μ_x = ⅔` and `Λ = Σ_x = E[x²] - μ_x² = ⅔ - 4/9 = 2/9`.
DECISION: `y` measurable with `Pr(y = k) = ⅓` for `k ∈ {-1, 0, 1}`; scalars are `Fin 1` vectors;
"the MMSE estimator has error zero" is: `η ↦ η²` is an MMSE estimator with `J = 0`; the closing
sentences are remarks. -/
theorem nonlinear_example [IsProbabilityMeasure (volume : Measure Ω)] :
    ∀ y : Ω → ℝ, Measurable y → volume (y ⁻¹' {-1}) = 1 / 3 → volume (y ⁻¹' {0}) = 1 / 3 →
      volume (y ⁻¹' {1}) = 1 / 3 →
      let yv : Ω → Fin 1 → ℝ := fun ω => ![y ω]
      let xv : Ω → Fin 1 → ℝ := fun ω => ![y ω ^ 2]
      let φs : (Fin 1 → ℝ) → Fin 1 → ℝ := fun η => ![η 0 ^ 2]
      condExp (MeasurableSpace.comap yv inferInstance) volume xv =ᵐ[volume] xv ∧
      IsMMSEEstimator φs xv yv ∧ mse φs xv yv = 0 ∧
      meanVec yv = 0 ∧ covMat yv = !![2 / 3] ∧ ∫ ω, y ω ^ 2 = 2 / 3 ∧ meanVec xv = ![2 / 3] ∧
      crossCovMat xv yv = 0 ∧ crossCovMat xv yv 0 0 = (∫ ω, y ω ^ 3) - 2 / 3 * 0 ∧
      (∫ ω, y ω ^ 3) - (2 / 3 : ℝ) * 0 = 0 ∧
      crossCovMat xv yv * (covMat yv)⁻¹ = 0 ∧
      (∀ ω, meanVec xv + (crossCovMat xv yv * (covMat yv)⁻¹) *ᵥ (yv ω - meanVec yv) = ![2 / 3]) ∧
      covMat xv - crossCovMat xv yv * (covMat yv)⁻¹ * (crossCovMat xv yv)ᵀ = covMat xv ∧
      covMat xv 0 0 = (∫ ω, (y ω ^ 2) ^ 2) - (2 / 3) ^ 2 ∧
      ∫ ω, (y ω ^ 2) ^ 2 = 2 / 3 ∧ (2 / 3 - 4 / 9 : ℝ) = 2 / 9 ∧ covMat xv = !![2 / 9] := by
  intro y hy h1 h2 h3 yv xv φs
  have hI := integral_comp_three hy h1 h2 h3
  have hae := ae_mem_three hy h1 h2 h3
  have hb : ∀ k : ℕ, MemLp (fun ω => y ω ^ k) 2 := fun k =>
    MemLp.of_bound ((hy.pow_const k).aestronglyMeasurable) 1 (by
      filter_upwards [hae] with ω hω
      have hy1 : |y ω| ≤ 1 := by rcases hω with h | h | h <;> simp [h]
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) hy1)
  have hyv : HasFiniteSecondMoments yv := fun i => by
    fin_cases i; simpa [yv] using hb 1
  have hxv : HasFiniteSecondMoments xv := fun i => by
    fin_cases i; simpa [xv] using hb 2
  have hφc : Continuous φs := continuous_pi fun i => by
    fin_cases i; simp only [φs]; fun_prop
  have hyvm : Measurable yv := measurable_pi_iff.mpr fun i => by fin_cases i; simpa [yv] using hy
  have hxe : xv = φs ∘ yv := by funext ω; simp [xv, φs, yv]
  have hmy : meanVec yv = 0 := by
    ext i; fin_cases i; simp only [meanVec, yv]; simpa using hI id
  have hmx : meanVec xv = ![2 / 3] := by
    ext i; fin_cases i; simp only [meanVec, xv]
    have := hI fun t => t ^ 2; norm_num at this ⊢; rw [this]
  have hy2 : ∫ ω, y ω ^ 2 = 2 / 3 := by have := hI fun t => t ^ 2; norm_num at this; exact this
  have hy3 : ∫ ω, y ω ^ 3 = 0 := by have := hI fun t => t ^ 3; norm_num at this; exact this
  have hy4 : ∫ ω, (y ω ^ 2) ^ 2 = 2 / 3 := by
    have := hI fun t => (t ^ 2) ^ 2; norm_num at this; exact this
  have hcyy : covMat yv = !![2 / 3] := by
    apply fin_one_mat_ext
    rw [covMat_eq_crossCovMat, crossCovMat_apply_eq_sub hyv hyv, hmy]
    simp only [yv]; norm_num; simp_rw [← pow_two]; exact hy2
  have hcxy00 : crossCovMat xv yv 0 0 = (∫ ω, y ω ^ 3) - 2 / 3 * 0 := by
    rw [crossCovMat_apply_eq_sub hxv hyv, hmx, hmy]
    simp only [xv, yv]; norm_num
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
  have hcxy : crossCovMat xv yv = 0 := by
    apply fin_one_mat_ext; rw [hcxy00, hy3]; simp
  have hcxx00 : covMat xv 0 0 = (∫ ω, (y ω ^ 2) ^ 2) - (2 / 3) ^ 2 := by
    rw [covMat_eq_crossCovMat, crossCovMat_apply_eq_sub hxv hxv, hmx]
    simp only [xv]; norm_num; congr 1; funext ω; ring
  have hφy : ∀ ω, φs (yv ω) = xv ω := fun ω => (congrFun hxe ω).symm
  have hmse : mse φs xv yv = 0 := by
    simp only [mse, hφy]; simp
  refine ⟨?_, ⟨hφc.measurable, ?_, fun ψ _ _ => ?_⟩, hmse, hmy, hcyy, hy2, hmx, hcxy, hcxy00,
    by rw [hy3]; norm_num, by rw [hcxy]; simp, fun ω => by rw [hcxy, hmx]; simp,
    by rw [hcxy]; simp, hcxx00, hy4, by norm_num, ?_⟩
  · have hsm : StronglyMeasurable[MeasurableSpace.comap yv inferInstance] xv := by
      rw [hxe]; exact (hφc.measurable.comp (comap_measurable yv)).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable hyvm.comap_le hsm
      (integrable_pi_iff.mpr fun i => (hxv i).integrable one_le_two)]
  · have : (fun ω => (φs (yv ω) - xv ω) ⬝ᵥ (φs (yv ω) - xv ω)) = fun _ => 0 := by
      funext ω; rw [hφy]; simp
    rw [this]; exact integrable_const _
  · rw [hmse]; exact integral_nonneg fun ω => dotProduct_self_nonneg' _
  · apply fin_one_mat_ext; rw [hcxx00, hy4]; norm_num

/-! ### 24.7 Sequential measurements -/

/-- `l24:thm:sequential` (part: two measurements) For `y₁ = C₁x + v₁`, `y₂ = C₂x + v₂` (`x`, `v₁`,
`v₂` pairwise uncorrelated, `vᵢ` of mean zero and covariance `Vᵢ > 0`, prior `(μ_x, Σ_x)`,
`Σ_x > 0`), the recursion `x̂₀ = μ_x`, `Λ₀ = Σ_x`, `Lᵢ = Λᵢ₋₁Cᵢᵀ(CᵢΛᵢ₋₁Cᵢᵀ + Vᵢ)⁻¹`,
`x̂ᵢ = x̂ᵢ₋₁ + Lᵢ(yᵢ - Cᵢx̂ᵢ₋₁)`, `Λᵢ = Λᵢ₋₁ - LᵢCᵢΛᵢ₋₁ = (Λᵢ₋₁⁻¹ + CᵢᵀVᵢ⁻¹Cᵢ)⁻¹` gives the
minimum-variance linear estimate `x̂₂` of `x` from `y = (y₁, y₂)` and its error covariance `Λ₂`.
DECISION: stated for measured values `η₁`, `η₂` and the matrices only: the batch estimate and
covariance are the formulas of `l24:thm:linmeas` with `C = [C₁; C₂]` and `Σ_v = diag(V₁, V₂)` (the
covariance of the stacked noise; `v̄ = 0`); `Σ_x`, `Vᵢ` symmetric positive definite. -/
theorem sequential {m₁ m₂ : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ) (_hSx : Sx.PosDef) (μx : Fin n → ℝ)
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
    Λ₂ = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
  LinearSystems.sequential_estimator Sx _hSx μx C₁ C₂ V₁ V₂ _hV₁ _hV₂ η₁ η₂

/-- `l24:thm:sequential` (part: any number, any order) The same holds for any number `N` of
measurements `yᵢ = Cᵢx + vᵢ` (dimensions `mᵢ`) processed in any order `σ`.
DECISION: the stacked measurement is indexed by `Σ i, Fin (mᵢ)`, with block-diagonal noise
covariance `blockDiagonal' V`; the recursion is any sequence `(x̂ₖ, Λₖ)` satisfying the update of
`l24:thm:sequential` with the measurement `σ(k)` at step `k + 1`. -/
theorem sequential_general (N : ℕ) (mi : Fin N → ℕ) (Sx : Matrix (Fin n) (Fin n) ℝ)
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
      Λ N = Sx - Sx * Cᵀ * (C * Sx * Cᵀ + Sv)⁻¹ * C * Sx :=
  LinearSystems.sequential_estimator_general N mi Sx _hSx μx Ci Vi _hV ηi σ xh Λ _h0 _hΛ0 _hstep

set_option maxHeartbeats 1000000 in
-- certified numerics: the matrix computations need more than the default heartbeats
/-- `l24:ex:beaconsseq` The four beacons of `l24:ex:beacons` (`80°, 85°, 90°, 95°`) one at a time
from `Λ₀ = diag(4, ¼)`: `Tr Λ₀ = 4.25`, `Tr Λ₁ ≈ 3.85`, `Tr Λ₂ ≈ 3.79`, `Tr Λ₃ ≈ 3.74`,
`Tr Λ₄ ≈ 3.56`; `Λ₄` equals the batch covariance exactly (`≈ [3.429, -0.074; -0.074, 0.127]`); the
standard deviations go `0.5 → 0.36` and `2 → 1.85`.
DECISION: each step is the update of `l24:thm:sequential` with `Cᵢ = [cos θᵢ, sin θᵢ]`, `Vᵢ = 1`;
"each gain is a 2-vector and each inverse a number" (shapes) and the closing sentences are
remarks. -/
theorem beaconsseq_example :
    let deg : ℝ → ℝ := fun θ => θ * Real.pi / 180
    let row : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun θ => !![Real.cos (deg θ), Real.sin (deg θ)]
    let step : Matrix (Fin 2) (Fin 2) ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Λ θ =>
      Λ - Λ * (row θ)ᵀ * (row θ * Λ * (row θ)ᵀ + 1)⁻¹ * row θ * Λ
    let Λ0 : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1 / 4]
    let Λ1 := step Λ0 80
    let Λ2 := step Λ1 85
    let Λ3 := step Λ2 90
    let Λ4 := step Λ3 95
    let C4 : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j => (row (![80, 85, 90, 95] i)) 0 j
    trace Λ0 = 4.25 ∧ |trace Λ1 - 3.85| < 0.005 ∧ |trace Λ2 - 3.79| < 0.005 ∧
    |trace Λ3 - 3.74| < 0.005 ∧ |trace Λ4 - 3.56| < 0.005 ∧
    Λ4 = Λ0 - Λ0 * C4ᵀ * (C4 * Λ0 * C4ᵀ + 1)⁻¹ * C4 * Λ0 ∧
    |Λ4 0 0 - 3.429| < 0.0005 ∧ |Λ4 0 1 - (-0.074)| < 0.0005 ∧
    |Λ4 1 0 - (-0.074)| < 0.0005 ∧ |Λ4 1 1 - 0.127| < 0.0005 ∧
    Real.sqrt (Λ0 1 1) = 0.5 ∧ |Real.sqrt (Λ4 1 1) - 0.36| < 0.005 ∧
    Real.sqrt (Λ0 0 0) = 2 ∧ |Real.sqrt (Λ4 0 0) - 1.85| < 0.005 := by
  intro deg row step Λ0 Λ1 Λ2 Λ3 Λ4 C4
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := beacons_trig
  obtain ⟨ha1, ha2, hb1, hb2⟩ := sin_cos_pi_div_18
  obtain ⟨hs1, hs2, hk1, hk2⟩ := sin_cos_pi_div_36
  set a := Real.sin (Real.pi / 18)
  set b := Real.cos (Real.pi / 18)
  set s := Real.sin (Real.pi / 36)
  set k := Real.cos (Real.pi / 36)
  obtain ⟨hd1, htr1, hd2, htr2, hd3, htr3, hd4, htr4, h00, h01, h11, hq11, hq00, -⟩ :=
    beacons_numerics a b s k ha1 ha2 hb1 hb2 hs1 hs2 hk1 hk2
  have hΛ0 : Λ0.PosDef := by
    rw [show Λ0 = Matrix.diagonal ![4, 1 / 4] by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hΛ0i : Λ0⁻¹ = !![1 / 4, 0; 0, 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Λ0]
  -- one update in information form
  have hstep : ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ), P.PosDef →
      (step P θ).PosDef ∧
        (step P θ)⁻¹ = P⁻¹ + (row θ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * row θ :=
    fun P θ hP => by
      obtain ⟨h1, h2, -⟩ := measurementUpdate_information_form P hP (row θ) 1 Matrix.PosDef.one 0 0
      exact ⟨h1, h2⟩
  obtain ⟨p1, i1⟩ := hstep Λ0 80 hΛ0
  obtain ⟨p2, i2⟩ := hstep Λ1 85 p1
  obtain ⟨p3, i3⟩ := hstep Λ2 90 p2
  obtain ⟨p4, i4⟩ := hstep Λ3 95 p3
  have hrow : ∀ θ, (row θ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * row θ =
      !![Real.cos (deg θ) ^ 2, Real.cos (deg θ) * Real.sin (deg θ);
        Real.cos (deg θ) * Real.sin (deg θ), Real.sin (deg θ) ^ 2] := fun θ => by
    rw [inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [row, Matrix.mul_apply, Function.swap] <;> ring
  have e1 : Λ1⁻¹ = !![1 / 4 + a ^ 2, a * b; a * b, 4 + b ^ 2] := by
    rw [i1, hΛ0i, hrow]; simp only [deg, t1, t2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have e2 : Λ2⁻¹ = !![1 / 4 + a ^ 2 + s ^ 2, a * b + s * k; a * b + s * k, 4 + b ^ 2 + k ^ 2] := by
    rw [i2, e1, hrow]; simp only [deg, t3, t4]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have e3 : Λ3⁻¹ = !![1 / 4 + a ^ 2 + s ^ 2, a * b + s * k; a * b + s * k, 5 + b ^ 2 + k ^ 2] := by
    rw [i3, e2, hrow]; simp only [deg, t5, t6]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have e4 : Λ4⁻¹ = !![1 / 4 + a ^ 2 + 2 * s ^ 2, a * b; a * b, 5 + b ^ 2 + 2 * k ^ 2] := by
    rw [i4, e3, hrow]; simp only [deg, t7, t8]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have inv_inv : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef → P = P⁻¹⁻¹ := fun P hP =>
    (Matrix.nonsing_inv_nonsing_inv P hP.det_pos.ne'.isUnit).symm
  have f1 := inv_inv Λ1 p1
  rw [e1, inv_fin_two_symm _ _ _ hd1.ne'] at f1
  have f2 := inv_inv Λ2 p2
  rw [e2, inv_fin_two_symm _ _ _ hd2.ne'] at f2
  have f3 := inv_inv Λ3 p3
  rw [e3, inv_fin_two_symm _ _ _ hd3.ne'] at f3
  have f4 := inv_inv Λ4 p4
  rw [e4, inv_fin_two_symm _ _ _ hd4.ne'] at f4
  -- the batch update has the same information matrix
  obtain ⟨pb, ib, -⟩ := measurementUpdate_information_form Λ0 hΛ0 C4 1 Matrix.PosDef.one 0 0
  have hbatch : Λ4 = Λ0 - Λ0 * C4ᵀ * (C4 * Λ0 * C4ᵀ + 1)⁻¹ * C4 * Λ0 := by
    refine eq_of_nonsing_inv_eq p4 pb ?_
    rw [e4, ib, hΛ0i, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C4, row, deg, Matrix.mul_apply, Fin.sum_univ_four, Function.swap, t1, t2, t3, t4, t5,
        t6, t7, t8] <;> ring
  refine ⟨by simp [Λ0, trace_fin_two]; norm_num, ?_, ?_, ?_, ?_, hbatch, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [f1, trace_fin_two]; exact htr1
  · rw [f2, trace_fin_two]; exact htr2
  · rw [f3, trace_fin_two]; exact htr3
  · rw [f4, trace_fin_two]; exact htr4
  · rw [f4]; exact h00
  · rw [f4]; exact h01
  · rw [f4]; exact h01
  · rw [f4]; exact h11
  · rw [show Λ0 1 1 = 0.5 ^ 2 by norm_num [Λ0], Real.sqrt_sq (by norm_num)]
  · rw [f4]; exact hq11
  · rw [show Λ0 0 0 = 2 ^ 2 by norm_num [Λ0], Real.sqrt_sq (by norm_num)]
  · rw [f4]; exact hq00

end LinearSystemsBook.Ch24

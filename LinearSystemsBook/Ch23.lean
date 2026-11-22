/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 23 (Linear Quadratic Stochastic Control)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with it are in the
library: `HasFiniteSecondMoments`, `meanVec`, `covMat`, `secondMomentMat`, `crossCovMat` (module
`Foundations/Probability`) and `IsLinStochSystem`, `stochTraj`, `IsNonanticipativeInput`,
`IsOpenLoopInput`, `IsPrescientInput`, `IsStateFeedbackInput`, `stochCost`, `lqsMinCost`,
`lqsValue`, `avgCost` (module `OptimalControl/LQStochastic`).

Conventions:
- the probability space is a measure space `Ω` whose `volume` is a probability measure (as the
  approved Ch. 14 `variance-indep`); a random vector in `ℝⁿ` is `x : Ω → Fin n → ℝ`, "with
  probability one" is `∀ᵐ ω`, independence is Mathlib's `IndepFun` / `iIndepFun`, and `E[·]` is
  `∫ ω, ·`;
- the system of l23:def:system is `IsLinStochSystem N W μ₀ Σ₀ x₀ w` (noise data) with the states
  `stochTraj A B 0 x₀ w u`; inputs are processes `u : ℕ → Ω → Fin m → ℝ` of the information
  pattern at hand, with measurable laws and finite second moments; the infinite horizon is
  `∀ N, IsLinStochSystem N …`;
- the Riccati matrices and gains are the approved Ch. 20 `riccatiSeq` and `lqrGain`; weights
  `Q, Q_f ≥ 0`, `R > 0` are `PosSemidef` / `PosDef`;
- minimum expected costs (`J⋆`, `J_ol`, `J_pre`, `V_t`) are real `sInf`s (`lqsMinCost`,
  `lqsValue`), as Ch. 20's `lqrValue`; the average cost is `EReal`-valued (`avgCost`);
- `X ≤ Y` is `(Y - X).PosSemidef`; `≈` is half a unit in the last printed digit (`conv-approx`).
-/

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

namespace LinearSystemsBook.Ch23

open LinearSystems

variable {n m : ℕ} {Ω : Type*} [MeasureSpace Ω]

/-- `l23:def:randomvector` A random vector in `ℝⁿ` has finite second moments if
`E[‖x‖₂²] = ∑ᵢ E[xᵢ²] < ∞`; then its mean, covariance and second-moment matrix are
`μ = E[x]`, `Σ = E[(x - μ)(x - μ)ᵀ]`, `M = E[xxᵀ]`, entry by entry.
DECISION: a random vector is a measurable `x : Ω → ℝⁿ`; "finite second moments" is the
`HasFiniteSecondMoments` (each component in `L²`), stated equivalent to integrability of `‖x‖₂²`
with `E‖x‖₂² = ∑ᵢ E[xᵢ²]`; `μ`, `Σ`, `M` are the `meanVec`, `covMat`, `secondMomentMat`,
stated as their entrywise unfoldings. -/
theorem randomvector_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : Measurable x) :
    (HasFiniteSecondMoments x ↔ Integrable (fun ω => x ω ⬝ᵥ x ω)) ∧
    (HasFiniteSecondMoments x → ∫ ω, x ω ⬝ᵥ x ω = ∑ i, ∫ ω, x ω i ^ 2) ∧
    (∀ i, meanVec x i = ∫ ω, x ω i) ∧
    (∀ i j, covMat x i j = ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) ∧
    (∀ i j, secondMomentMat x i j = ∫ ω, x ω i * x ω j) :=
  LinearSystems.hasFiniteSecondMoments_spec x _hx

/-- `l23:pro:covariance` For a random vector with finite second moments, mean `μ`, covariance `Σ`
and second-moment matrix `M`: (i) `M = Σ + μμᵀ`, so `M = Σ` when `μ = 0`; (ii) `Σ`, `M` are
symmetric and positive semidefinite, and `vᵀΣv = var(vᵀx)` for every `v`; (iii) `Σ = 0` iff
`x = μ` with probability one. -/
theorem covariance [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) :
    let μ := meanVec x
    let S := covMat x
    let M := secondMomentMat x
    M = S + vecMulVec μ μ ∧ (μ = 0 → M = S) ∧
    Sᵀ = S ∧ Mᵀ = M ∧ S.PosSemidef ∧ M.PosSemidef ∧
    (∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume) ∧
    (S = 0 ↔ ∀ᵐ ω, x ω = μ) :=
  LinearSystems.covMat_eq_secondMoment_sub x _hx

/-- `l23:pro:affine` If `x` has finite second moments, mean `μ` and covariance `Σ`, and
`y = Fx + c` with deterministic `F ∈ ℝ^{p×n}`, `c ∈ ℝᵖ`, then `y` has finite second moments, mean
`Fμ + c` and covariance `FΣFᵀ`. -/
theorem affine [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ} (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    let y : Ω → Fin p → ℝ := fun ω => F *ᵥ x ω + c
    HasFiniteSecondMoments y ∧ meanVec y = F *ᵥ meanVec x + c ∧
      covMat y = F * covMat x * Fᵀ :=
  LinearSystems.meanVec_covMat_affine x _hx F c

/-- `l23:pro:trace` For `x` with finite second moments, mean `μ`, covariance `Σ`, second-moment
matrix `M`, and `P = Pᵀ`: `E[xᵀPx] = Tr(PM) = Tr(PΣ) + μᵀPμ`; in particular `E[xᵀPx] = Tr(PΣ)` when
`μ = 0`. -/
theorem trace_quadratic [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) ∧
    trace (P * secondMomentMat x) = trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) ∧
    (meanVec x = 0 → ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x)) :=
  LinearSystems.expectation_quadratic_trace x _hx P _hP

/-- Helper (no book label, l23:ex:fourpoint): a measurable `x` taking `k` distinct values with
probability `1/k` each has `E[g(x)] = (1/k) ∑ g(pₖ)`. -/
lemma integral_of_uniform_points [IsProbabilityMeasure (volume : Measure Ω)] {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] {K : ℕ} (hK : 0 < K) (pts : Fin K → E)
    (hinj : Function.Injective pts) (x : Ω → E) (hx : Measurable x)
    (hp : ∀ k, volume (x ⁻¹' {pts k}) = 1 / K) :
    (∀ᵐ ω, ∃ k, x ω = pts k) ∧ ∀ g : E → ℝ, ∫ ω, g (x ω) = (1 / K : ℝ) * ∑ k, g (pts k) := by
  set S : Fin K → Set Ω := fun k => x ⁻¹' {pts k} with hS
  have hSm : ∀ k, MeasurableSet (S k) := fun k => hx (measurableSet_singleton _)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun ω hk hl => hkl (hinj ?_)
    simp only [S, Set.mem_preimage, Set.mem_singleton_iff] at hk hl
    rw [← hk, ← hl]
  have hU : volume (⋃ k, S k) = 1 := by
    rw [measure_iUnion hdisj hSm, tsum_fintype]
    simp only [S, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, ENNReal.mul_inv_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top K)]
  have hae : ∀ᵐ ω, ω ∈ ⋃ k, S k := by
    rw [ae_iff]
    have : {ω | ω ∉ ⋃ k, S k} = (⋃ k, S k)ᶜ := rfl
    rw [this, prob_compl_eq_one_sub (MeasurableSet.iUnion hSm), hU, tsub_self]
  refine ⟨hae.mono fun ω hω => ?_, fun g => ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω; exact ⟨k, hk⟩
  have hcongr : (fun ω => g (x ω)) =ᵐ[volume]
      fun ω => ∑ k, (S k).indicator (fun _ => g (pts k)) ω := by
    filter_upwards [hae] with ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
    have hk' : x ω = pts k := hk
    rw [Finset.sum_eq_single k (fun l _ hlk => Set.indicator_of_notMem (fun hl => hlk (hinj
      (by have : x ω = pts l := hl; rw [← this, hk']))) _) (by simp),
      Set.indicator_of_mem hk, hk']
  rw [integral_congr_ae hcongr, MeasureTheory.integral_finsetSum _ fun k _ =>
    (integrable_const _).indicator (hSm k)]
  simp only [MeasureTheory.integral_indicator_const _ (hSm _), measureReal_def, S, hp,
    smul_eq_mul, Finset.mul_sum]
  congr 1; funext k
  simp [ENNReal.toReal_inv]

/-- `l23:ex:fourpoint` `x` takes each of `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(0, -1)` with probability
`¼`: `μ = 0` (the average of the points), `Σ = M = ¼(…) = ½I`; the components are uncorrelated,
each of variance `½`, but not independent (`x₁ = ±1` forces `x₂ = 0`). For `P = [2, 1; 1, 3]`,
`E[xᵀPx] = Tr(PΣ) = ½(2 + 3) = 5/2`, and `xᵀPx` takes the values `2, 3, 2, 3` (average `5/2`). For
`y = Fx + c`, `F = [1, 1; 0, 1]`, `c = (1, 0)`: mean `c`, covariance
`FΣFᵀ = ½[1, 1; 0, 1][1, 0; 1, 1] = ½[2, 1; 1, 1]`, second-moment matrix
`½[2, 1; 1, 1] + [1, 0; 0, 0] = [2, ½; ½, ½]`; the values of `y` are `(2, 0)`, `(2, 1)`, `(0, 0)`,
`(0, -1)`, with average `(1, 0)` and average outer product entries `¼(4 + 4 + 0 + 0) = 2`,
`¼(0 + 2 + 0 + 0) = ½`, `¼(0 + 1 + 0 + 1) = ½`.
DECISION: "takes each value with probability `¼`" is: `x` measurable and
`Pr(x = pₖ) = ¼` for each of the four points; "far from independent" is `¬ IndepFun x₁ x₂`; the
closing remarks ("whatever the distribution", "indistinguishable") are not formalized. -/
theorem fourpoint_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let pts : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let c : Fin 2 → ℝ := ![1, 0]
    ∀ x : Ω → Fin 2 → ℝ, Measurable x → (∀ k, volume (x ⁻¹' {pts k}) = 1 / 4) →
      let y : Ω → Fin 2 → ℝ := fun ω => F *ᵥ x ω + c
      meanVec x = (1 / 4 : ℝ) • ∑ k, pts k ∧ meanVec x = 0 ∧ covMat x = secondMomentMat x ∧
      covMat x = (1 / 4 : ℝ) • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) + !![0, 0; 0, 1] +
        !![1, 0; 0, 0] + !![0, 0; 0, 1]) ∧
      covMat x = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      covMat x 0 1 = 0 ∧ variance (fun ω => x ω 0) volume = 1 / 2 ∧
      variance (fun ω => x ω 1) volume = 1 / 2 ∧
      ¬ IndepFun (fun ω => x ω 0) (fun ω => x ω 1) ∧
      (∀ᵐ ω, (x ω 0 = 1 ∨ x ω 0 = -1) → x ω 1 = 0) ∧
      ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x) ∧
      trace (P * covMat x) = 1 / 2 * (2 + 3) ∧ (1 / 2 : ℝ) * (2 + 3) = 5 / 2 ∧
      (fun k => pts k ⬝ᵥ (P *ᵥ pts k)) = ![2, 3, 2, 3] ∧ ((2 + 3 + 2 + 3) / 4 : ℝ) = 5 / 2 ∧
      meanVec y = c ∧ covMat y = F * covMat x * Fᵀ ∧
      F * covMat x * Fᵀ = (1 / 2 : ℝ) • (F * !![1, 0; 1, 1]) ∧
      (1 / 2 : ℝ) • (F * !![1, 0; 1, 1]) = (1 / 2 : ℝ) • !![2, 1; 1, 1] ∧
      secondMomentMat y = (1 / 2 : ℝ) • !![2, 1; 1, 1] + !![1, 0; 0, 0] ∧
      (1 / 2 : ℝ) • (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) + !![1, 0; 0, 0] =
        !![2, 1 / 2; 1 / 2, 1 / 2] ∧
      (fun k => F *ᵥ pts k + c) = ![![2, 0], ![2, 1], ![0, 0], ![0, -1]] ∧
      (1 / 4 : ℝ) • ((![2, 0] : Fin 2 → ℝ) + ![2, 1] + ![0, 0] + ![0, -1]) = c ∧
      (1 / 4 : ℝ) * (4 + 4 + 0 + 0) = 2 ∧ (1 / 4 : ℝ) * (0 + 2 + 0 + 0) = 1 / 2 ∧
      (1 / 4 : ℝ) * (0 + 1 + 0 + 1) = 1 / 2 := by
  intro pts P F c x hx hp y
  have hinj : Function.Injective pts := by
    intro i j h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;> simp [pts] at h0 h1 ⊢ <;> linarith
  obtain ⟨hae, hint'⟩ := integral_of_uniform_points (K := 4) (by norm_num) pts hinj x hx
    (fun k => by rw [hp k]; norm_num)
  have hint : ∀ g : (Fin 2 → ℝ) → ℝ, ∫ ω, g (x ω) =
      1 / 4 * (g (pts 0) + g (pts 1) + g (pts 2) + g (pts 3)) := fun g => by
    rw [hint' g, Fin.sum_univ_four]; norm_num
  have hm : meanVec x = 0 := by
    funext i; simp only [meanVec]
    rw [hint (fun v => v i)]; fin_cases i <;> simp [pts]
  have hsm : secondMomentMat x = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; simp only [secondMomentMat, of_apply]
    rw [hint (fun v => v i * v j)]
    fin_cases i <;> fin_cases j <;> simp [pts] <;> norm_num
  have hcov : covMat x = secondMomentMat x := by
    ext i j; simp [covMat, secondMomentMat, hm]
  have hcx : covMat x = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hcov.trans hsm
  have hx0 : ∀ i, Measurable fun ω => x ω i := fun i => (measurable_pi_apply i).comp hx
  have hvar : ∀ i : Fin 2, variance (fun ω => x ω i) volume = 1 / 2 := by
    intro i
    rw [variance_eq_integral (hx0 i).aemeasurable]
    have : ∫ ω, x ω i = 0 := congrFun hm i
    rw [this, hint (fun v => (v i - 0) ^ 2)]
    fin_cases i <;> simp [pts] <;> norm_num
  have hmy : meanVec y = c := by
    funext i; simp only [meanVec, y]
    rw [hint (fun v => (F *ᵥ v + c) i)]
    fin_cases i <;> simp [pts, F, c]
    norm_num
  refine ⟨by rw [hm]; ext i; fin_cases i <;> simp [pts, Fin.sum_univ_four], hm, hcov, ?_, hcx,
    by rw [hcx]; simp, hvar 0, hvar 1, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, hmy, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [hcx]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · intro h
    have h2 := h.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have := h2.integral_mul_eq_mul_integral (((hx0 0).pow_const 2).aestronglyMeasurable)
      (((hx0 1).pow_const 2).aestronglyMeasurable)
    simp only [Function.comp_def, id] at this
    rw [show (fun ω => x ω 0 ^ 2) * (fun ω => x ω 1 ^ 2) = fun ω => x ω 0 ^ 2 * x ω 1 ^ 2 from rfl,
      hint (fun v => v 0 ^ 2 * v 1 ^ 2), hint (fun v => v 0 ^ 2), hint (fun v => v 1 ^ 2)] at this
    simp [pts] at this
  · filter_upwards [hae] with ω ⟨k, hk⟩
    rw [hk]; fin_cases k <;> simp [pts]
  · rw [hint (fun v => v ⬝ᵥ (P *ᵥ v)), hcx]
    simp [pts, P, trace, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · rw [hcx]; simp [P, trace, Fin.sum_univ_two]; norm_num
  · funext k; fin_cases k <;> simp [pts, P, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j
    rw [hcx]
    simp only [covMat, of_apply, hmy]
    rw [hint (fun v => ((F *ᵥ v + c) i - c i) * ((F *ᵥ v + c) j - c j))]
    fin_cases i <;> fin_cases j <;>
      simp [pts, F, c, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hcx]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [F]
    norm_num
  · ext i j
    simp only [secondMomentMat, of_apply, y]
    rw [hint (fun v => (F *ᵥ v + c) i * (F *ᵥ v + c) j)]
    fin_cases i <;> fin_cases j <;> simp [pts, F, c]
    all_goals norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp
    norm_num
  · funext k; fin_cases k <;> ext i <;> fin_cases i <;> simp [pts, F, c]
    all_goals norm_num
  · ext i; fin_cases i <;> simp [c]
    norm_num

/-- `l23:def:independent` Random vectors `x ∈ ℝⁿ`, `y ∈ ℝᵖ` are independent if
`Pr(x ∈ S, y ∈ T) = Pr(x ∈ S)Pr(y ∈ T)` for all Borel `S`, `T`; a family `x⁽¹⁾, x⁽²⁾, …` is
independent if every finite subfamily satisfies the product rule. `x`, `y` are uncorrelated if the
cross-covariance `E[(x - μ_x)(y - μ_y)ᵀ]` vanishes, i.e. `E[xyᵀ] = μ_xμ_yᵀ`.
DECISION: independence is Mathlib's `IndepFun` / `iIndepFun` (stated equivalent to the product
rules, for measurable vectors); the cross-covariance is the `crossCovMat`; the equivalence
with `E[xyᵀ] = μ_xμ_yᵀ` is stated for finite second moments. -/
theorem independent_spec [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ) (y : Ω → Fin p → ℝ) (_hx : Measurable x) (_hy : Measurable y) :
    (IndepFun x y ↔ ∀ S T, MeasurableSet S → MeasurableSet T →
      volume (x ⁻¹' S ∩ y ⁻¹' T) = volume (x ⁻¹' S) * volume (y ⁻¹' T)) ∧
    (∀ f : ℕ → Ω → Fin n → ℝ, (∀ k, Measurable (f k)) →
      (iIndepFun f ↔ ∀ (s : Finset ℕ) (S : ℕ → Set (Fin n → ℝ)), (∀ k, MeasurableSet (S k)) →
        volume (⋂ k ∈ s, f k ⁻¹' S k) = ∏ k ∈ s, volume (f k ⁻¹' S k))) ∧
    (∀ i j, crossCovMat x y i j = ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j)) ∧
    (HasFiniteSecondMoments x → HasFiniteSecondMoments y →
      (crossCovMat x y = 0 ↔
        Matrix.of (fun i j => ∫ ω, x ω i * y ω j) = vecMulVec (meanVec x) (meanVec y))) :=
  LinearSystems.independent_spec x y _hx _hy

/-- `l23:pro:sum` If `x, y ∈ ℝⁿ` (finite second moments) are uncorrelated, `x + y` has mean
`μ_x + μ_y` and covariance `Σ_x + Σ_y`; in particular when `x`, `y` are independent. -/
theorem sum_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (x y : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y) :
    (crossCovMat x y = 0 →
      meanVec (x + y) = meanVec x + meanVec y ∧ covMat (x + y) = covMat x + covMat y) ∧
    (IndepFun x y → crossCovMat x y = 0) :=
  LinearSystems.covMat_add_of_uncorrelated x y _hx _hy

/-- `l23:pro:substitution` Let `x ∈ ℝⁿ`, `w ∈ ℝᵖ` be independent and `g : ℝⁿ × ℝᵖ → ℝ` with
`E|g(x, w)| < ∞`, and `h(z) = E[g(z, w)]`. Then `E[g(x, w)] = E[h(x)]`.
DECISION: `x`, `w` measurable (random vectors) and `g` Borel measurable, so that `g(x, w)` is a
random variable; `E|g(x, w)| < ∞` is integrability. -/
theorem substitution [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ} (x : Ω → Fin n → ℝ)
    (w : Ω → Fin p → ℝ) (_hx : Measurable x) (_hw : Measurable w) (_hind : IndepFun x w)
    (g : (Fin n → ℝ) × (Fin p → ℝ) → ℝ) (_hg : Measurable g)
    (_hint : Integrable (fun ω => g (x ω, w ω))) :
    let h : (Fin n → ℝ) → ℝ := fun z => ∫ ω, g (z, w ω)
    ∫ ω, g (x ω, w ω) = ∫ ω, h (x ω) :=
  LinearSystems.expectation_substitution_indep x w _hx _hw _hind g _hg _hint

/-- `l23:def:system` A linear stochastic system on `{0, …, N}`: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`t = 0, …, N-1`, with (i) noise `w(0), …, w(N-1)` of mean zero and covariance `W = Wᵀ ≥ 0`;
(ii) `x(0)` of mean `μ₀`, covariance `Σ₀` and second-moment matrix `X = Σ₀ + μ₀μ₀ᵀ`; (iii)
`x(0), w(0), …, w(N-1)` independent. An input sequence makes `x(1), …, x(N)` random vectors.
DECISION: the `IsLinStochSystem` (noise and initial state have finite second moments) and
`stochTraj` (stated: its recursion); "random vectors" for inputs with finite second moments is:
the states have finite second moments. -/
theorem system_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    (IsLinStochSystem N W μ₀ S₀ x₀ w ↔ W.PosSemidef ∧
      (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
      HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
      iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochTraj A B 0 x₀ w u 0 = x₀ ∧
      ∀ t ω, stochTraj A B 0 x₀ w u (t + 1) ω =
        A *ᵥ stochTraj A B 0 x₀ w u t ω + B *ᵥ u t ω + w t ω) ∧
    (IsLinStochSystem N W μ₀ S₀ x₀ w →
      Wᵀ = W ∧ secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ ∧
      ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t < N, HasFiniteSecondMoments (u t)) →
        ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t)) :=
  LinearSystems.isLinStochSystem_spec A B N W μ₀ S₀ x₀ w

/-- `l23:pro:propagation` For a deterministic input `u(0), …, u(N-1)`, with `μ(t)`, `Σ(t)` the mean
and covariance of `x(t)`: `x(t)` is independent of `w(t), …, w(N-1)`, and for `t < N`,
`μ(t+1) = Aμ(t) + Bu(t)`, `Σ(t+1) = AΣ(t)Aᵀ + W`; consequently
`μ(t) = Aᵗμ₀ + ∑_{j<t} A^{t-1-j}Bu(j)` and `Σ(t) = AᵗΣ₀(Aᵀ)ᵗ + ∑_{j<t} AʲW(Aᵀ)ʲ`.
DECISION: "independent of `w(t), …, w(N-1)`" is independence of `x(t)` and the vector
`(w(t), …, w(N-1))`, for `t ≤ N`; the closed forms for `t ≤ N`. -/
theorem propagation [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Fin m → ℝ) :
    let x := stochTraj A B 0 x₀ w (fun t _ => u t)
    (∀ t ≤ N, IndepFun (x t) (fun ω (k : Fin (N - t)) => w (t + k) ω)) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t < N, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t ∧
      covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    ∀ t ≤ N, meanVec (x t) = (A ^ t) *ᵥ μ₀ + ∑ j ∈ Finset.range t, (A ^ (t - 1 - j) * B) *ᵥ u j ∧
      covMat (x t) = A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j :=
  LinearSystems.stochSystem_mean_cov_propagation A B N W μ₀ S₀ x₀ w _hsys u

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:randomwalk): powers of a `1 × 1` matrix. -/
lemma pow_one_one (a : ℝ) (t : ℕ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ) ^ t = !![a ^ t] := by
  induction t with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ t ih => rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [pow_succ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:randomwalk): the geometric sum of `a^{2j}`. -/
lemma randomwalk_geom (a : ℝ) (ha : a ^ 2 ≠ 1) (t : ℕ) :
    ∑ j ∈ Finset.range t, a ^ (2 * j) = (1 - a ^ (2 * t)) / (1 - a ^ 2) := by
  simp_rw [pow_mul]
  rw [geom_sum_eq ha]
  have h1 : a ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ha
  have h2 : 1 - a ^ 2 ≠ 0 := fun h => ha (by linarith)
  field_simp
  ring

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:randomwalk): for `a² ≥ 1` the sum of `a^{2j}` is at least `t`. -/
lemma randomwalk_sum_ge (a : ℝ) (ha : 1 ≤ a ^ 2) (t : ℕ) :
    (t : ℝ) ≤ ∑ j ∈ Finset.range t, a ^ (2 * j) := by
  have : ∑ _j ∈ Finset.range t, (1 : ℝ) ≤ ∑ j ∈ Finset.range t, a ^ (2 * j) :=
    Finset.sum_le_sum fun j _ => by rw [pow_mul]; exact one_le_pow₀ ha
  simpa using this

/-- `l23:ex:randomwalk` `x(t+1) = ax(t) + w(t)`, noise variance `W > 0`, `x(0)` of mean zero and
variance `Σ₀`: `Σ(t) = a^{2t}Σ₀ + W∑_{j<t} a^{2j} = a^{2t}Σ₀ + W(1 - a^{2t})/(1 - a²)` (`a² ≠ 1`).
For `a = 1` (random walk) `Σ(t) = Σ₀ + tW` grows without bound, linearly, while the mean stays `0`.
For `a = ½`, `Σ(t) = 4^{-t}Σ₀ + (4/3)W(1 - 4^{-t}) → (4/3)W`, independent of `Σ₀`; for `Σ₀ = 2`,
`W = 1`: `2, 3/2, 11/8, 43/32`, decreasing toward `4/3`. For `a = 2` the variance grows like
`4ᵗ`. The steady-state variance `W/(1 - a²)` solves `Σ = a²Σ + W`; for `|a| > 1` it is negative and
`Σ(t)` runs away from it; the limit of `Σ(t)` exists, and equals the fixed point, exactly when
`|a| < 1`.
DECISION: `1 × 1` matrices with `B = 0`, `u = 0`, `Σ₀ ≥ 0`; `Σ(t)` is the displayed formula `s`,
stated equal to the covariance of the state for `t ≤ N` of every such system; the limits are of `s`
as `t → ∞`; "grows like `4ᵗ`" is `s(t)/4ᵗ → Σ₀ + W/3 > 0`; "decreasing toward `4/3`" is strictly
decreasing with every value above `4/3`; "runs away" is `s(t) → ∞`; the remarks on the unit
circle and on what a controller must prevent are not formalized. -/
theorem randomwalk_example [IsProbabilityMeasure (volume : Measure Ω)] (a W S₀ : ℝ) (hW : 0 < W)
    (hS₀ : 0 ≤ S₀) :
    let s : ℝ → ℝ → ℝ → ℕ → ℝ := fun a S₀ W t =>
      a ^ (2 * t) * S₀ + W * ∑ j ∈ Finset.range t, a ^ (2 * j)
    (∀ (N : ℕ) (x₀ : Ω → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ),
      IsLinStochSystem N !![W] 0 !![S₀] x₀ w → ∀ t ≤ N,
        covMat (stochTraj !![a] (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 x₀ w (fun _ _ => 0) t) =
          !![s a S₀ W t] ∧
        meanVec (stochTraj !![a] (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 x₀ w (fun _ _ => 0) t) = 0) ∧
    (a ^ 2 ≠ 1 → ∀ t, s a S₀ W t = a ^ (2 * t) * S₀ + W * (1 - a ^ (2 * t)) / (1 - a ^ 2)) ∧
    (∀ t : ℕ, s 1 S₀ W t = S₀ + t * W) ∧ Tendsto (s 1 S₀ W) atTop atTop ∧
    (∀ t : ℕ, s (1 / 2) S₀ W t = (4 : ℝ)⁻¹ ^ t * S₀ + 4 / 3 * W * (1 - (4 : ℝ)⁻¹ ^ t)) ∧
    Tendsto (s (1 / 2) S₀ W) atTop (𝓝 (4 / 3 * W)) ∧
    s (1 / 2) 2 1 0 = 2 ∧ s (1 / 2) 2 1 1 = 3 / 2 ∧ s (1 / 2) 2 1 2 = 11 / 8 ∧
    s (1 / 2) 2 1 3 = 43 / 32 ∧ (∀ t, s (1 / 2) 2 1 (t + 1) < s (1 / 2) 2 1 t) ∧
    (∀ t, 4 / 3 < s (1 / 2) 2 1 t) ∧
    Tendsto (fun t => s 2 S₀ W t / 4 ^ t) atTop (𝓝 (S₀ + W / 3)) ∧ 0 < S₀ + W / 3 ∧
    (a ^ 2 ≠ 1 → W / (1 - a ^ 2) = a ^ 2 * (W / (1 - a ^ 2)) + W) ∧
    (1 < |a| → W / (1 - a ^ 2) < 0 ∧ Tendsto (s a S₀ W) atTop atTop) ∧
    ((∃ L, Tendsto (s a S₀ W) atTop (𝓝 L)) ↔ |a| < 1) ∧
    (|a| < 1 → Tendsto (s a S₀ W) atTop (𝓝 (W / (1 - a ^ 2)))) := by
  intro s
  -- closed form
  have hclosed : ∀ b S V : ℝ, b ^ 2 ≠ 1 → ∀ t,
      s b S V t = b ^ (2 * t) * S + V * (1 - b ^ (2 * t)) / (1 - b ^ 2) := fun b S V hb t => by
    simp only [s]; rw [randomwalk_geom b hb t]; ring
  have hhalf : ∀ S V : ℝ, ∀ t : ℕ,
      s (1 / 2) S V t = (4 : ℝ)⁻¹ ^ t * S + 4 / 3 * V * (1 - (4 : ℝ)⁻¹ ^ t) := fun S V t => by
    rw [hclosed _ _ _ (by norm_num) t]
    have : (1 / 2 : ℝ) ^ (2 * t) = (4 : ℝ)⁻¹ ^ t := by rw [pow_mul]; norm_num
    rw [this]; ring
  have h4 : Tendsto (fun t : ℕ => (4 : ℝ)⁻¹ ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  -- growth for a² ≥ 1
  have hgrow : ∀ b : ℝ, 1 ≤ b ^ 2 → Tendsto (s b S₀ W) atTop atTop := by
    intro b hb
    refine tendsto_atTop_mono (fun t => ?_)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hW)
    simp only [s]
    have h1 := randomwalk_sum_ge b hb t
    have h2 : 0 ≤ b ^ (2 * t) * S₀ := mul_nonneg (by rw [pow_mul]; positivity) hS₀
    nlinarith
  -- convergence for |a| < 1
  have hconv : |a| < 1 → Tendsto (s a S₀ W) atTop (𝓝 (W / (1 - a ^ 2))) := by
    intro ha
    have ha2 : a ^ 2 < 1 := by nlinarith [abs_nonneg a, sq_abs a]
    have hp : Tendsto (fun t : ℕ => a ^ (2 * t)) atTop (𝓝 0) := by
      simp_rw [pow_mul]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ha2
    have := ((hp.mul_const S₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul W |>.div_const
      (1 - a ^ 2)))
    simp only [zero_mul, zero_add, sub_zero, mul_one] at this
    exact this.congr fun t => (hclosed a S₀ W (by linarith) t).symm ▸ by ring
  refine ⟨fun N x₀ w hsys t ht => ?_, fun ha t => hclosed a S₀ W ha t, fun t => ?_, ?_,
    hhalf S₀ W, ?_, ?_, ?_, ?_, ?_, fun t => ?_, fun t => ?_, ?_, by positivity,
    fun ha => ?_, fun ha => ?_, ⟨fun ⟨L, hL⟩ => ?_, fun ha => ⟨_, hconv ha⟩⟩, hconv⟩
  · have h := (stochSystem_mean_cov_propagation !![a] (0 : Matrix (Fin 1) (Fin 1) ℝ) N !![W] 0
      !![S₀] x₀ w hsys (fun _ => 0)).2.2.2.2 t ht
    refine ⟨?_, ?_⟩
    · rw [h.2, ← transpose_pow, pow_one_one]
      simp_rw [← transpose_pow, pow_one_one]
      ext i j; fin_cases i; fin_cases j
      simp only [s, Matrix.add_apply, Matrix.sum_apply]
      simp only [cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, smul_cons,
        smul_eq_mul, smul_empty, tail_cons, empty_vecMul, add_zero, Matrix.symm_of, empty_mul,
        coe_rowEquiv, row_of, transpose_of, Fin.zero_eta, Fin.isValue, Matrix.mul_apply,
        Finset.univ_unique, Fin.default_eq_zero, of_apply, cons_val', cons_val_fin_one,
        Finset.sum_const, Finset.card_singleton, one_smul]
      rw [Finset.mul_sum]
      congr 1
      · rw [pow_mul']; ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_mul']; ring
    · rw [h.1]; simp
  · simp only [s, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · exact hgrow 1 (by norm_num)
  · have := (h4.mul_const S₀).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h4).const_mul (4 / 3 * W))
    simp only [zero_mul, zero_add, sub_zero, mul_one] at this
    exact this.congr fun t => (hhalf S₀ W t).symm
  · simp [s]
  · simp [s]; norm_num
  · simp [s, Finset.sum_range_succ]; norm_num
  · simp [s, Finset.sum_range_succ]; norm_num
  · rw [hhalf, hhalf, pow_succ]
    have : 0 < (4 : ℝ)⁻¹ ^ t := by positivity
    nlinarith
  · rw [hhalf]
    have : 0 < (4 : ℝ)⁻¹ ^ t := by positivity
    nlinarith
  · have e : ∀ t : ℕ, s 2 S₀ W t / 4 ^ t = S₀ + W / 3 * (1 - (4 : ℝ)⁻¹ ^ t) := fun t => by
      rw [hclosed 2 S₀ W (by norm_num) t]
      have h4t : (2 : ℝ) ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
      rw [h4t, inv_pow]
      have : (4 : ℝ) ^ t ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [e]
    have := tendsto_const_nhds (x := S₀) |>.add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h4).const_mul (W / 3))
    simpa using this
  · have h : 1 - a ^ 2 ≠ 0 := fun h => ha (by linarith)
    field_simp; ring
  · have ha2 : 1 < a ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
    exact ⟨div_neg_of_pos_of_neg hW (by linarith), hgrow a ha2.le⟩
  · by_contra hn
    have ha2 : 1 ≤ a ^ 2 := by
      push Not at hn; nlinarith [abs_nonneg a, sq_abs a]
    exact not_tendsto_nhds_of_tendsto_atTop (hgrow a ha2) L hL

/-- `l23:pro:steady` If `A` is Schur, the Stein equation `Σ = AΣAᵀ + W` has exactly one solution,
`Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ`, symmetric and positive semidefinite, and for every `Σ₀` the covariances
of l23:pro:propagation (any deterministic input) satisfy `Σ(t) → Σ_ss`.
DECISION: `W = Wᵀ ≥ 0` (the noise covariance); the series is summable with sum `Σ_ss`; the
covariances are those of every system on the infinite horizon (`∀ N, IsLinStochSystem N …`) with
initial covariance `Σ₀`, under every deterministic input. -/
theorem steady [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (_hA : IsSchur A) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : W.PosSemidef) :
    let Sss := ∑' j : ℕ, A ^ j * W * Aᵀ ^ j
    Summable (fun j : ℕ => A ^ j * W * Aᵀ ^ j) ∧ Sss = A * Sss * Aᵀ + W ∧
    (∀ S, S = A * S * Aᵀ + W → S = Sss) ∧ Sss.PosSemidef ∧
    ∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ), (∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) →
      ∀ u : ℕ → Fin m → ℝ,
        Tendsto (fun t => covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t)) atTop (𝓝 Sss) :=
  LinearSystems.stochSystem_steady_covariance A B _hA W _hW

/-- Helper (no book label, l23:ex:stein): the powers `Aᵏ = 2⁻ᵏ[1, k/2; 0, 1]`. -/
lemma stein_pow (k : ℕ) :
    (!![1 / 2, 1 / 4; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k =
      ((1 / 2 : ℝ) ^ k) • !![1, (k : ℝ) / 2; 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Helper (no book label, l23:ex:stein): the tail `AᵏS(Aᵀ)ᵏ` at `S = Σ_ss`, entrywise. -/
lemma stein_tail (k : ℕ) :
    (!![1 / 2, 1 / 4; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k *
        (!![41 / 27, 2 / 9; 2 / 9, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![1 / 2, 1 / 4; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ^ k =
      ((1 / 2 : ℝ) ^ k) ^ 2 • (!![41 / 27 + 2 / 9 * (k : ℝ) + 1 / 3 * (k : ℝ) ^ 2,
        2 / 9 + 2 / 3 * (k : ℝ); 2 / 9 + 2 / 3 * (k : ℝ), 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← transpose_pow, stein_pow, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← pow_two]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecHead, vecTail] <;> ring

/-- `l23:ex:stein` `A = [½, ¼; 0, ½]` (both eigenvalues `½`), `W = I`. With
`Σ = [s₁, s₂; s₂, s₃]`, `Σ = AΣAᵀ + I` is the displayed entrywise system, solved bottom up:
`s₃ = 4/3`, `s₂ = ¼s₂ + 1/6` gives `s₂ = 2/9`, `s₁ = ¼s₁ + 1/18 + 1/12 + 1` gives `s₁ = 41/27`; so
`Σ_ss = [41/27, 2/9; 2/9, 4/3] ≈ [1.519, 0.222; 0.222, 1.333]`. Three terms of the series give
`≈ [1.438, 0.188; 0.188, 1.313]` and twenty agree with `Σ_ss` to five decimals. `s₃ = 4/3` is the
value of l23:ex:randomwalk (`a = ½`, unit noise), and the components are positively correlated.
DECISION: "three terms give" is the exact partial sum `[23/16, 3/16; 3/16, 21/16]`, whose printed
values are ties, stated within `≤ 0.0005` (round half up); "agree to five decimals" is entrywise
error `< 5·10⁻⁶`; "positively correlated" is `s₂ > 0`; the closing remarks are not formalized. -/
theorem stein_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 0, 1 / 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Sss : Matrix (Fin 2) (Fin 2) ℝ := ∑' j : ℕ, A ^ j * W * Aᵀ ^ j
    let part : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k => ∑ j ∈ Finset.range k, A ^ j * W * Aᵀ ^ j
    spectrum ℂ (toℂ A) = {1 / 2} ∧ IsSchur A ∧
    (∀ s₁ s₂ s₃ : ℝ,
      A * !![s₁, s₂; s₂, s₃] * Aᵀ + W =
        !![1 / 4 * s₁ + 1 / 4 * s₂ + 1 / 16 * s₃, 1 / 4 * s₂ + 1 / 8 * s₃;
           1 / 4 * s₂ + 1 / 8 * s₃, 1 / 4 * s₃] + !![1, 0; 0, 1] ∧
      (!![s₁, s₂; s₂, s₃] = A * !![s₁, s₂; s₂, s₃] * Aᵀ + W ↔
        s₃ = 1 / 4 * s₃ + 1 ∧ s₂ = 1 / 4 * s₂ + 1 / 8 * s₃ ∧
        s₁ = 1 / 4 * s₁ + 1 / 4 * s₂ + 1 / 16 * s₃ + 1)) ∧
    (∀ s₃ : ℝ, s₃ = 1 / 4 * s₃ + 1 ↔ s₃ = 4 / 3) ∧
    (∀ s₂ : ℝ, s₂ = 1 / 4 * s₂ + 1 / 6 ↔ s₂ = 2 / 9) ∧ (1 / 8 : ℝ) * (4 / 3) = 1 / 6 ∧
    (∀ s₁ : ℝ, s₁ = 1 / 4 * s₁ + 1 / 18 + 1 / 12 + 1 ↔ s₁ = 41 / 27) ∧
    (1 / 4 : ℝ) * (2 / 9) = 1 / 18 ∧ (1 / 16 : ℝ) * (4 / 3) = 1 / 12 ∧
    Sss = !![41 / 27, 2 / 9; 2 / 9, 4 / 3] ∧
    |(41 / 27 : ℝ) - 1.519| < 0.0005 ∧ |(2 / 9 : ℝ) - 0.222| < 0.0005 ∧
    |(4 / 3 : ℝ) - 1.333| < 0.0005 ∧
    part 3 = !![23 / 16, 3 / 16; 3 / 16, 21 / 16] ∧
    |(23 / 16 : ℝ) - 1.438| ≤ 0.0005 ∧ |(3 / 16 : ℝ) - 0.188| ≤ 0.0005 ∧
    |(21 / 16 : ℝ) - 1.313| ≤ 0.0005 ∧
    (∀ i j, |part 20 i j - Sss i j| < 0.000005) ∧
    Sss 1 1 = 4 / 3 * 1 ∧ 0 < Sss 0 1 := by
  intro A W Sss part
  have hspec : spectrum ℂ (toℂ A) = {1 / 2} := by
    rw [spectrum_toℂ_fin_two A (1 / 2) (1 / 2) fun μ => by simp [A], Set.pair_eq_singleton]
  have hS : IsSchur A := fun μ hμ => by
    rw [hspec, Set.mem_singleton_iff] at hμ
    rw [hμ]; norm_num
  obtain ⟨-, hStein, huniq, -⟩ := stein_series hS (PosSemidef.one (n := Fin 2) (R := ℝ))
  have hid : ∀ s₁ s₂ s₃ : ℝ, A * !![s₁, s₂; s₂, s₃] * Aᵀ + W =
      !![1 / 4 * s₁ + 1 / 4 * s₂ + 1 / 16 * s₃, 1 / 4 * s₂ + 1 / 8 * s₃;
         1 / 4 * s₂ + 1 / 8 * s₃, 1 / 4 * s₃] + !![1, 0; 0, 1] := fun s₁ s₂ s₃ => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, W, vecHead, vecTail] <;> ring
  have hSss : Sss = !![41 / 27, 2 / 9; 2 / 9, 4 / 3] := by
    refine (huniq _ ?_).symm
    rw [hid]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hSt : Sss = A * Sss * Aᵀ + W := hStein
  have hk : ∀ k, Sss = part k + A ^ k * Sss * Aᵀ ^ k := by
    intro k
    induction k with
    | zero => simp [part]
    | succ k ih =>
      conv_lhs => rw [ih]
      conv_lhs => rw [hSt]
      rw [pow_succ A k, pow_succ' Aᵀ k]
      simp only [part, Finset.sum_range_succ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      abel
  refine ⟨hspec, hS, fun s₁ s₂ s₃ => ⟨hid s₁ s₂ s₃, ?_⟩, fun s₃ => ⟨fun h => by linarith,
    fun h => by rw [h]; norm_num⟩, fun s₂ => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩,
    by norm_num, fun s₁ => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩, by norm_num,
    by norm_num, hSss, by norm_num [abs_lt], by norm_num [abs_lt], by norm_num [abs_lt], ?_,
    by norm_num [abs_le], by norm_num [abs_le], by norm_num [abs_le], fun i j => ?_, ?_, ?_⟩
  · rw [hid]
    constructor
    · intro h
      have h11 := congrFun (congrFun h 1) 1
      have h01 := congrFun (congrFun h 0) 1
      have h00 := congrFun (congrFun h 0) 0
      simp at h11 h01 h00
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h3, h2, h1⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · simp only [part, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [stein_pow, stein_pow, stein_pow, ← transpose_pow, ← transpose_pow, ← transpose_pow,
      stein_pow, stein_pow, stein_pow]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, vecHead, vecTail] <;> norm_num
  · have h := congrFun (congrFun (hk 20) i) j
    simp only [Matrix.add_apply] at h
    have e : part 20 i j - Sss i j = -((A ^ 20 * Sss * Aᵀ ^ 20) i j) := by linarith
    rw [e, abs_neg, hSss, stein_tail]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [abs_lt]
  · rw [hSss]; simp
  · rw [hSss]; simp

/-- `l23:pro:feedback` Under `u(t) = Kx(t)`, `A_K = A + BK`, the closed-loop mean, covariance and
second-moment matrix satisfy `μ(t+1) = A_Kμ(t)`, `Σ(t+1) = A_KΣ(t)A_Kᵀ + W`,
`M(t+1) = A_KM(t)A_Kᵀ + W`, and for `Q ≥ 0`, `R > 0` the expected stage cost is
`E[xᵀQx + uᵀRu] = Tr((Q + KᵀRK)M(t))`.
DECISION: `u` is the input process with `u(t) = Kx(t)` along its own states (`stochTraj`); the
recursions for `t < N`, the stage cost for `t ≤ N`; the Schur part is `feedback_steady`. -/
theorem feedback [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (K : Matrix (Fin m) (Fin n) ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    (∀ t < N, meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) ∧
      covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W ∧
      secondMomentMat (x (t + 1)) = AK * secondMomentMat (x t) * AKᵀ + W) ∧
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ), Q.PosSemidef → R.PosDef →
      ∀ t ≤ N, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) :=
  LinearSystems.stochSystem_feedback_covariance A B N W μ₀ S₀ x₀ w _hsys K u _hu

/-- `l23:pro:feedback` (part: steady) If `A_K` is Schur, then `M(t) → Σ_ss^K`, the unique solution
of `Σ = A_KΣA_Kᵀ + W`, and the expected stage cost converges to `Tr((Q + KᵀRK)Σ_ss^K)`.
DECISION: on the infinite horizon (`∀ N, IsLinStochSystem N …`). -/
theorem feedback_steady [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (_hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    ∃ SK : Matrix (Fin n) (Fin n) ℝ, SK = AK * SK * AKᵀ + W ∧
      (∀ S, S = AK * S * AKᵀ + W → S = SK) ∧
      Tendsto (fun t => secondMomentMat (x t)) atTop (𝓝 SK) ∧
      Tendsto (fun t => ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
        (𝓝 (trace ((Q + Kᵀ * R * K) * SK))) :=
  LinearSystems.stochSystem_feedback_steady A B W μ₀ S₀ x₀ w _hsys K _hK u _hu Q R _hQ _hR

/-- `l23:def:policy` Information patterns: (i) state feedback `u(t) = π_t(x(t))`; (ii)
nonanticipative `u(t) = ψ_t(x(0), w(0), …, w(t-1))`, equivalently a function of
`x(0), …, x(t)`; (iii) open-loop `u(t) = ψ_t(x(0))`; (iv) prescient, a function of
`x(0), w(0), …, w(N-1)`; each `u(t)` must have finite second moments.
DECISION: the `IsStateFeedbackInput`, `IsNonanticipativeInput`, `IsOpenLoopInput`,
`IsPrescientInput` (measurable laws), stated as unfoldings; the equivalence in (ii) is stated for
the system's states; the names (policy, control law) are not formalized. -/
theorem policy_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Ω → Fin m → ℝ) :
    (IsStateFeedbackInput A B 0 N x₀ w u ↔ ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      (∀ t, Measurable (π t)) ∧ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
        ∀ ω, u t ω = π t (stochTraj A B 0 x₀ w u t ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω)) ∧
    (IsOpenLoopInput N x₀ u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω)) ∧
    (IsPrescientInput N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin N → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun k => w k ω)) :=
  LinearSystems.stochPolicy_spec A B N W μ₀ S₀ x₀ w _hsys u

/-- `l23:def:problem` For weights `Q, Q_f ≥ 0`, `R > 0`, the expected cost of an input is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)]`; the LQ stochastic control problem is to
minimize `J` over nonanticipative inputs, equivalently state-feedback policies; `J⋆` is the
minimum value.
DECISION: `J` is the `stochCost` (stated: its unfolding), `J⋆` the `lqsMinCost`
over `IsNonanticipativeInput 0 N x₀ w`; "equivalently the state-feedback policy" is stated: the
infimum over state-feedback inputs is the same. -/
theorem problem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      sInf {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      lqsMinCost A B Q R Qf N x₀ w (IsStateFeedbackInput A B 0 N x₀ w) :=
  LinearSystems.lqsProblem_spec A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys



/-- `l23:ex:onestep` `N = 1`, scalars `a`, `b ≠ 0`, `q, q_f ≥ 0`, `r > 0`, policy
`u(0) = π₀(x(0))`: `J = E[qx(0)² + rπ₀(x(0))² + q_f(ax(0) + bπ₀(x(0)) + w(0))²]`. The cross term
`2q_f E[(ax(0) + bπ₀(x(0)))w(0)]` vanishes and `E[w(0)²] = W`, so `J = E[g(x(0))] + q_fW` with
`g(z) = qz² + rπ₀(z)² + q_f(az + bπ₀(z))²`. For fixed `z`, `g` is the quadratic
`(r + b²q_f)v² + 2abq_fzv + (q + a²q_f)z²` in `v = π₀(z)`, minimized by
`π₀⋆(z) = -abq_f z/(r + b²q_f)`, the LQR gain `K₀` of l20:thm:riccati for `N = 1`, with minimum
`p₀z²`, `p₀ = q + a²q_f - a²b²q_f²/(r + b²q_f)` (the Riccati step); `J⋆ = p₀X + q_fW`,
`X = E[x(0)²]`.
DECISION: scalar random variables `x(0)`, `w(0)` (independent, square integrable, `E[w(0)] = 0`,
`E[w(0)²] = W`); policies are measurable `π₀` with `π₀(x(0))` square integrable; the gain and the
Riccati step are the approved `lqrGain`, `riccatiStep` on `1 × 1` matrices; `J⋆` is the infimum
over policies; "the noise contributes a constant" and "optimal on average is optimal for each
state" are the stated identities; the general remark is not formalized. -/
theorem onestep_example [IsProbabilityMeasure (volume : Measure Ω)] (a b q qf r W : ℝ)
    (_hb : b ≠ 0) (_hq : 0 ≤ q) (_hqf : 0 ≤ qf) (_hr : 0 < r) (x₀ w₀ : Ω → ℝ)
    (_hx : MemLp x₀ 2) (_hw : MemLp w₀ 2) (_hind : IndepFun x₀ w₀) (_hw0 : ∫ ω, w₀ ω = 0)
    (_hW : ∫ ω, w₀ ω ^ 2 = W) :
    let Jπ : (ℝ → ℝ) → ℝ := fun π₀ => ∫ ω, (q * x₀ ω ^ 2 + r * π₀ (x₀ ω) ^ 2 +
      qf * (a * x₀ ω + b * π₀ (x₀ ω) + w₀ ω) ^ 2)
    let g : (ℝ → ℝ) → ℝ → ℝ := fun π₀ z => q * z ^ 2 + r * π₀ z ^ 2 + qf * (a * z + b * π₀ z) ^ 2
    let πs : ℝ → ℝ := fun z => -(a * b * qf / (r + b ^ 2 * qf)) * z
    let p₀ : ℝ := q + a ^ 2 * qf - a ^ 2 * b ^ 2 * qf ^ 2 / (r + b ^ 2 * qf)
    let X : ℝ := ∫ ω, x₀ ω ^ 2
    (∀ π₀ : ℝ → ℝ, Measurable π₀ → MemLp (fun ω => π₀ (x₀ ω)) 2 →
      2 * qf * ∫ ω, (a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω = 0 ∧
      Jπ π₀ = (∫ ω, g π₀ (x₀ ω)) + qf * W) ∧
    (∀ (π₀ : ℝ → ℝ) (z : ℝ), g π₀ z =
      (r + b ^ 2 * qf) * π₀ z ^ 2 + 2 * a * b * qf * z * π₀ z + (q + a ^ 2 * qf) * z ^ 2) ∧
    (∀ z v : ℝ, (r + b ^ 2 * qf) * πs z ^ 2 + 2 * a * b * qf * z * πs z + (q + a ^ 2 * qf) * z ^ 2 ≤
      (r + b ^ 2 * qf) * v ^ 2 + 2 * a * b * qf * z * v + (q + a ^ 2 * qf) * z ^ 2) ∧
    (∀ z, (r + b ^ 2 * qf) * πs z ^ 2 + 2 * a * b * qf * z * πs z + (q + a ^ 2 * qf) * z ^ 2 =
      p₀ * z ^ 2) ∧
    lqrGain !![a] !![b] !![r] !![qf] = !![-(a * b * qf / (r + b ^ 2 * qf))] ∧
    riccatiStep !![a] !![b] !![q] !![r] !![qf] = !![p₀] ∧
    sInf {J | ∃ π₀ : ℝ → ℝ, Measurable π₀ ∧ MemLp (fun ω => π₀ (x₀ ω)) 2 ∧ J = Jπ π₀} =
      p₀ * X + qf * W ∧
    Jπ πs = p₀ * X + qf * W := by
  intro Jπ g πs p₀ X
  have hS : 0 < r + b ^ 2 * qf := by positivity
  have hSne : r + b ^ 2 * qf ≠ 0 := hS.ne'
  have hg : ∀ (π₀ : ℝ → ℝ) (z : ℝ), g π₀ z =
      (r + b ^ 2 * qf) * π₀ z ^ 2 + 2 * a * b * qf * z * π₀ z + (q + a ^ 2 * qf) * z ^ 2 :=
    fun π₀ z => by simp only [g]; ring
  have hmin : ∀ z v : ℝ,
      (r + b ^ 2 * qf) * v ^ 2 + 2 * a * b * qf * z * v + (q + a ^ 2 * qf) * z ^ 2 =
        p₀ * z ^ 2 + (r + b ^ 2 * qf) * (v - πs z) ^ 2 := fun z v => by
    simp only [p₀, πs]; field_simp; ring
  have hval : ∀ z, (r + b ^ 2 * qf) * πs z ^ 2 + 2 * a * b * qf * z * πs z +
      (q + a ^ 2 * qf) * z ^ 2 = p₀ * z ^ 2 := fun z => by rw [hmin]; simp
  have hgle : ∀ (π₀ : ℝ → ℝ) z, p₀ * z ^ 2 ≤ g π₀ z := fun π₀ z => by
    rw [hg, hmin]; exact le_add_of_nonneg_right (by positivity)
  -- the decomposition of the cost for an admissible policy
  have hdec : ∀ π₀ : ℝ → ℝ, Measurable π₀ → MemLp (fun ω => π₀ (x₀ ω)) 2 →
      Integrable (fun ω => g π₀ (x₀ ω)) ∧
      2 * qf * ∫ ω, (a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω = 0 ∧
      Jπ π₀ = (∫ ω, g π₀ (x₀ ω)) + qf * W := by
    intro π₀ hπ hπL
    have hy : MemLp (fun ω => a * x₀ ω + b * π₀ (x₀ ω)) 2 :=
      (_hx.const_mul a).add (hπL.const_mul b)
    have iy2 : Integrable fun ω => (a * x₀ ω + b * π₀ (x₀ ω)) ^ 2 :=
      (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).1 hy
    have ix2 : Integrable fun ω => x₀ ω ^ 2 :=
      (memLp_two_iff_integrable_sq _hx.aestronglyMeasurable).1 _hx
    have iπ2 : Integrable fun ω => π₀ (x₀ ω) ^ 2 :=
      (memLp_two_iff_integrable_sq hπL.aestronglyMeasurable).1 hπL
    have iw2 : Integrable fun ω => w₀ ω ^ 2 :=
      (memLp_two_iff_integrable_sq _hw.aestronglyMeasurable).1 _hw
    have iyw : Integrable fun ω => (a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω := hy.integrable_mul _hw
    have ig : Integrable fun ω => g π₀ (x₀ ω) :=
      ((ix2.const_mul q).add (iπ2.const_mul r)).add (iy2.const_mul qf)
    -- independence kills the cross term
    have hind : IndepFun ((fun z => a * z + b * π₀ z) ∘ x₀) (id ∘ w₀) :=
      _hind.comp ((measurable_const.mul measurable_id).add (measurable_const.mul hπ)) measurable_id
    have hcross : ∫ ω, (a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω = 0 := by
      have := hind.integral_mul_eq_mul_integral hy.aestronglyMeasurable _hw.aestronglyMeasurable
      rw [show (fun ω => (a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω) =
        ((fun z => a * z + b * π₀ z) ∘ x₀) * (id ∘ w₀) from rfl, this]
      simp only [Function.comp_def, id, _hw0, mul_zero]
    refine ⟨ig, by rw [hcross, mul_zero], ?_⟩
    have e : ∀ ω, q * x₀ ω ^ 2 + r * π₀ (x₀ ω) ^ 2 +
        qf * (a * x₀ ω + b * π₀ (x₀ ω) + w₀ ω) ^ 2 =
        g π₀ (x₀ ω) + (2 * qf * ((a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω) + qf * w₀ ω ^ 2) :=
      fun ω => by simp only [g]; ring
    simp only [Jπ]
    simp_rw [e]
    rw [MeasureTheory.integral_add (f := fun ω => g π₀ (x₀ ω))
        (g := fun ω => 2 * qf * ((a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω) + qf * w₀ ω ^ 2) ig
        ((iyw.const_mul _).add (iw2.const_mul _)),
      MeasureTheory.integral_add (f := fun ω => 2 * qf * ((a * x₀ ω + b * π₀ (x₀ ω)) * w₀ ω))
        (g := fun ω => qf * w₀ ω ^ 2) (iyw.const_mul _) (iw2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hcross, _hW]
    ring
  have ix2 : Integrable fun ω => x₀ ω ^ 2 :=
    (memLp_two_iff_integrable_sq _hx.aestronglyMeasurable).1 _hx
  have hlow : ∀ π₀ : ℝ → ℝ, Measurable π₀ → MemLp (fun ω => π₀ (x₀ ω)) 2 →
      p₀ * X + qf * W ≤ Jπ π₀ := by
    intro π₀ hπ hπL
    obtain ⟨ig, -, hJ⟩ := hdec π₀ hπ hπL
    rw [hJ, ← MeasureTheory.integral_const_mul]
    linarith [MeasureTheory.integral_mono (ix2.const_mul p₀) ig fun ω => hgle π₀ (x₀ ω)]
  have hπs : Measurable πs := measurable_const.mul measurable_id
  have hπsL : MemLp (fun ω => πs (x₀ ω)) 2 := _hx.const_mul _
  have hJs : Jπ πs = p₀ * X + qf * W := by
    obtain ⟨-, -, hJ⟩ := hdec πs hπs hπsL
    rw [hJ, ← MeasureTheory.integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hg, hval]
  refine ⟨fun π₀ hπ hπL => (hdec π₀ hπ hπL).2, hg, fun z v => ?_, hval, ?_, ?_, ?_, hJs⟩
  · rw [hmin z v, hval]
    exact le_add_of_nonneg_right (by positivity)
  · rw [lqrGain_one_one]; exact one_one_congr (by field_simp)
  · rw [riccatiStep_one_one]; exact one_one_congr (by simp only [p₀]; field_simp)
  · have hbdd : BddBelow {J | ∃ π₀ : ℝ → ℝ, Measurable π₀ ∧ MemLp (fun ω => π₀ (x₀ ω)) 2 ∧
        J = Jπ π₀} := ⟨p₀ * X + qf * W, by rintro _ ⟨π₀, hπ, hπL, rfl⟩; exact hlow π₀ hπ hπL⟩
    exact le_antisymm (csInf_le hbdd ⟨πs, hπs, hπsL, hJs.symm⟩)
      (le_csInf ⟨_, πs, hπs, hπsL, rfl⟩ fun _ ⟨π₀, hπ, hπL, hJ⟩ => hJ ▸ hlow π₀ hπ hπL)

/-- `l23:def:value` `V_t(z)`, the least expected cost-to-go from the deterministic `x(t) = z` over
nonanticipative inputs from time `t` on, `u(j) = ψ_j(w(t), …, w(j-1))`; in particular
`V_N(z) = zᵀQ_f z`.
DECISION: the `lqsValue` (stated: its unfolding). -/
theorem value_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (w : ℕ → Ω → Fin n → ℝ) :
    (∀ t z, lqsValue A B Q R Qf N w t z =
      sInf {J | ∃ u, IsNonanticipativeInput t N (fun _ => z) w u ∧
        J = stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u}) ∧
    ∀ z, lqsValue A B Q R Qf N w N z = z ⬝ᵥ (Qf *ᵥ z) :=
  LinearSystems.lqsValue_spec A B Q Qf R _hQ _hQf _hR N w

/-- `l23:thm:bellman` For `t = N-1, …, 0` and every `z`,
`V_t(z) = zᵀQz + inf_v (vᵀRv + E[V_{t+1}(Az + Bv + w(t))])`, the expectation over `w(t)` alone;
the infimum is attained, and the state-feedback policy whose law `π_t(z)` is the minimizer attains
`V_t(z)` from every `(t, z)`.
DECISION: under the system's noise hypotheses; the infimum is `⨅ v`; "the minimizer" is a
measurable selection `π` of minimizers (stated to exist); "attains from every `(t, z)`" is: every
input that follows `π` along its own states from `(t, z)` is nonanticipative and has cost
`V_t(z)`. -/
theorem bellman [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let V := lqsValue A B Q R Qf N w
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v =>
      v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) + ⨅ v, G t z v) ∧
    (∀ t < N, ∀ z, ∃ v, G t z v = ⨅ v', G t z v') ∧
    ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
      (∀ t < N, ∀ z, G t z (π t z) = ⨅ v, G t z v) ∧
      ∀ t ≤ N, ∀ z (u : ℕ → Ω → Fin m → ℝ),
        (∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t (fun _ => z) w u j ω)) →
        IsNonanticipativeInput t N (fun _ => z) w u ∧
          stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u = V t z :=
  LinearSystems.lqsValue_bellman A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:pro:onestep` For `P = Pᵀ`, `c ∈ ℝ`, and `w` of mean zero and covariance `W`:
`E[(y + w)ᵀP(y + w) + c] = yᵀPy + Tr(WP) + c` for every `y`.
DECISION: `w` has finite second moments. -/
theorem onestep [IsProbabilityMeasure (volume : Measure Ω)] (w : Ω → Fin n → ℝ)
    (_hw : HasFiniteSecondMoments w) (_hμ : meanVec w = 0) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : covMat w = W) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) (c : ℝ) :
    ∀ y : Fin n → ℝ, ∫ ω, ((y + w ω) ⬝ᵥ (P *ᵥ (y + w ω)) + c) =
      y ⬝ᵥ (P *ᵥ y) + trace (W * P) + c :=
  LinearSystems.expectation_quadratic_onestep w _hw _hμ W _hW P _hP c

/-- `l23:lem:square` For `P' = P'ᵀ ≥ 0`, `S = R + BᵀP'B` (so `S > 0`), `K = -S⁻¹BᵀP'A` and
`P = Q + AᵀP'A - AᵀP'BS⁻¹BᵀP'A`: for all `z`, `v`,
`zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv) = zᵀPz + (v - Kz)ᵀS(v - Kz)`; so the left side is minimized
uniquely at `v = Kz`, with minimum `zᵀPz`, and `P = Pᵀ ≥ 0`.
DECISION: the chapter's weights `Q ≥ 0`, `R > 0`; `K` and `P` are also stated to be the approved
`lqrGain A B R P'` and `riccatiStep A B Q R P'`. -/
theorem square (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (_hP' : P'.PosSemidef) :
    let S := R + Bᵀ * P' * B
    let K := -(S⁻¹ * Bᵀ * P' * A)
    let P := Q + Aᵀ * P' * A - Aᵀ * P' * B * S⁻¹ * Bᵀ * P' * A
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    S.PosDef ∧
    (∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z))) ∧
    (∀ z, L z (K *ᵥ z) = z ⬝ᵥ (P *ᵥ z)) ∧ (∀ z v, v ≠ K *ᵥ z → z ⬝ᵥ (P *ᵥ z) < L z v) ∧
    P.PosSemidef ∧ K = lqrGain A B R P' ∧ P = riccatiStep A B Q R P' :=
  LinearSystems.riccatiStep_completion_of_squares A B Q R _hQ _hR P' _hP'

/-- `l23:lem:noisysquare` With `P_t`, `K_t` of l20:thm:riccati (`P_N = Q_f`),
`S_t = R + BᵀP_{t+1}B`, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})` (the sum of `Tr(WP_j)`,
`j = t+1, …, N`): for every nonanticipative input from time `t` and deterministic `x(t) = z`,
`E[∑_{j=t}^{N-1} (xᵀQx + uᵀRu) + x(N)ᵀQ_f x(N)]`
`= zᵀP_tz + c_t + E[∑_{j=t}^{N-1} (u - K_jx)ᵀS_j(u - K_jx)]`.
The same holds from a random `x(t)` independent of `w(t), …, w(N-1)`, with `E[x(t)ᵀP_tx(t)]`.
DECISION: under the system's noise hypotheses and the chapter's weights; `P_t` is the approved
`riccatiSeq`, `K_t` the approved `lqrGain A B R P_{t+1}`; the random `x(t)` has finite second
moments and the inputs are nonanticipative from `(t, x(t))`. -/
theorem noisysquare [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    c N = 0 ∧ (∀ t < N, c t = c (t + 1) + trace (W * P (t + 1))) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsNonanticipativeInput t N (fun _ => z) w u →
      let x := stochTraj A B t (fun _ => z) w u
      stochCost Q R Qf t N x u = z ⬝ᵥ (P t *ᵥ z) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))) ∧
    ∀ t ≤ N, ∀ (ξ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      IsNonanticipativeInput t N ξ w u →
      let x := stochTraj A B t ξ w u
      stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) :=
  LinearSystems.lqs_noisy_completion_of_squares A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:thm:solution` With `P_N = Q_f`, `S_t`, `K_t`, `P_t` the Riccati recursion and gains of
l20:thm:riccati, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})`: (i) `V_t(z) = zᵀP_tz + c_t`,
`t = 0, …, N`; (ii) `u(t) = K_tx(t)` is optimal from every state at every time, and any optimal
nonanticipative input has `u(t) = K_tx(t)` with probability one for each `t`; (iii)
`J⋆ = E[x(0)ᵀP_0x(0)] + c_0 = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t)`, `X = E[x(0)x(0)ᵀ] = Σ₀ + μ₀μ₀ᵀ`.
DECISION: `P_t`, `K_t` as in `noisysquare`; "optimal from every state at every time" is: from
every `(t, z)` (value `V_t(z)`) and from `x(0)` (value `J⋆`), every input following `K_t x(t)`
along its own states is nonanticipative and attains the optimum; "any optimal input" is one from
`x(0)` attaining `J⋆`; certainty equivalence (the gains do not involve `W`, `μ₀`, `Σ₀`) is the
form of `K_t`. -/
theorem solution [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w)
    (∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t (fun _ => z) w u j ω) →
      IsNonanticipativeInput t N (fun _ => z) w u ∧
        stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u =
          lqsValue A B Q R Qf N w t z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ j < N, ∀ ω, u j ω = K j *ᵥ stochTraj A B 0 x₀ w u j ω) →
      IsNonanticipativeInput 0 N x₀ w u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ w u t ω) ∧
    Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 ∧
    (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 =
      trace (secondMomentMat x₀ * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t) ∧
    secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ :=
  LinearSystems.lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- Helper (no book label, l23:ex:integrator): the trace of a `1 × 1` product. -/
lemma trace_one_one (a b : ℝ) :
    trace ((!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![b]) = a * b := by
  simp [trace]

/-- Helper (no book label, l23:ex:integrator): the integrator's Riccati step. -/
lemma integrator_step (p : ℝ) :
    riccatiStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![p] =
      !![1 + p - p ^ 2 / (1 + p)] := by
  rw [one_eq_one_one, riccatiStep_one_one]
  exact one_one_congr (by ring)

/-- Helper (no book label, l23:ex:integrator): the integrator's Riccati matrices. -/
lemma integrator_P :
    let P := riccatiSeq (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 1) (fun _ => 1) 1 3
    P 3 = !![1] ∧ P 2 = !![3 / 2] ∧ P 1 = !![8 / 5] ∧ P 0 = !![21 / 13] := by
  intro P
  have h3 : P 3 = !![1] := by simp only [P, riccatiSeq_self]; exact one_eq_one_one
  have h2 : P 2 = !![3 / 2] := by
    simp only [P]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 2 < 3)]
    change riccatiStep 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (P 3) = _
    rw [h3, integrator_step]; exact one_one_congr (by norm_num)
  have h1 : P 1 = !![8 / 5] := by
    simp only [P]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 1 < 3)]
    change riccatiStep 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (P 2) = _
    rw [h2, integrator_step]; exact one_one_congr (by norm_num)
  have h0 : P 0 = !![21 / 13] := by
    simp only [P]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 0 < 3)]
    change riccatiStep 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (P 1) = _
    rw [h1, integrator_step]; exact one_one_congr (by norm_num)
  exact ⟨h3, h2, h1, h0⟩

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:fourcosts): the integrator's path cost from `x(0) = 1` in the
scalar inputs `uₜ` and noises `wₜ`. -/
lemma fourcosts_path (w : ℕ → Ω → Fin 1 → ℝ) (u : ℕ → Ω → Fin 1 → ℝ) (ω : Ω) :
    lqrCost (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      1 0 3
      (fun j => stochTraj 1 1 0 (fun _ => ![1]) w u j ω) (fun j => u j ω) =
    1 + u 0 ω 0 ^ 2 + (1 + u 0 ω 0 + w 0 ω 0) ^ 2 + u 1 ω 0 ^ 2 +
      (1 + u 0 ω 0 + w 0 ω 0 + u 1 ω 0 + w 1 ω 0) ^ 2 + u 2 ω 0 ^ 2 +
      (1 + u 0 ω 0 + w 0 ω 0 + u 1 ω 0 + w 1 ω 0 + u 2 ω 0 + w 2 ω 0) ^ 2 := by
  simp [lqrCost, stochTraj, dotProduct, vecHead, Finset.sum_range_succ]
  ring

/-- Helper (no book label, l23:ex:fourcosts): the path cost is at least `V(w)`, with equality at
the prescient optimum. -/
lemma fourcosts_V_le (u0 u1 u2 a b c : ℝ) :
    (21 / 13 + 16 / 13 * a + 6 / 13 * b + 2 / 13 * c +
        8 / 13 * a ^ 2 + 6 / 13 * b ^ 2 + 5 / 13 * c ^ 2 +
        6 / 13 * a * b + 2 / 13 * a * c + 4 / 13 * b * c) ≤
      1 + u0 ^ 2 + (1 + u0 + a) ^ 2 + u1 ^ 2 + (1 + u0 + a + u1 + b) ^ 2 +
      u2 ^ 2 + (1 + u0 + a + u1 + b + u2 + c) ^ 2 ∧
    (u0 = -8 / 13 - 8 / 13 * a - 3 / 13 * b - 1 / 13 * c →
      u1 = -3 / 13 - 3 / 13 * a - 6 / 13 * b - 2 / 13 * c →
      u2 = -1 / 13 - 1 / 13 * a - 2 / 13 * b - 5 / 13 * c →
      1 + u0 ^ 2 + (1 + u0 + a) ^ 2 + u1 ^ 2 + (1 + u0 + a + u1 + b) ^ 2 +
        u2 ^ 2 + (1 + u0 + a + u1 + b + u2 + c) ^ 2 =
        (21 / 13 + 16 / 13 * a + 6 / 13 * b + 2 / 13 * c +
            8 / 13 * a ^ 2 + 6 / 13 * b ^ 2 + 5 / 13 * c ^ 2 +
            6 / 13 * a * b + 2 / 13 * a * c + 4 / 13 * b * c)) := by
  have key : 1 + u0 ^ 2 + (1 + u0 + a) ^ 2 + u1 ^ 2 + (1 + u0 + a + u1 + b) ^ 2 +
      u2 ^ 2 + (1 + u0 + a + u1 + b + u2 + c) ^ 2 =
        (21 / 13 + 16 / 13 * a + 6 / 13 * b + 2 / 13 * c +
          8 / 13 * a ^ 2 + 6 / 13 * b ^ 2 + 5 / 13 * c ^ 2 +
          6 / 13 * a * b + 2 / 13 * a * c + 4 / 13 * b * c) +
        (4 * ((u0 - (-8 / 13 - 8 / 13 * a - 3 / 13 * b - 1 / 13 * c)) +
          (u1 - (-3 / 13 - 3 / 13 * a - 6 / 13 * b - 2 / 13 * c)) / 2 +
          (u2 - (-1 / 13 - 1 / 13 * a - 2 / 13 * b - 5 / 13 * c)) / 4) ^ 2 +
        2 * ((u1 - (-3 / 13 - 3 / 13 * a - 6 / 13 * b - 2 / 13 * c)) +
          (u2 - (-1 / 13 - 1 / 13 * a - 2 / 13 * b - 5 / 13 * c)) / 4) ^ 2 +
        13 / 8 * (u2 - (-1 / 13 - 1 / 13 * a - 2 / 13 * b - 5 / 13 * c)) ^ 2) := by
    ring
  refine ⟨by rw [key]; exact le_add_of_nonneg_right (by positivity), fun h0 h1 h2 => ?_⟩
  rw [key, h0, h1, h2]; ring

/-- Helper (no book label, l23:ex:fourcosts): `E[V(w)] = 61/26` for the integrator's noise. -/
lemma fourcosts_EV [IsProbabilityMeasure (volume : Measure Ω)] (w : ℕ → Ω → Fin 1 → ℝ)
    (hsys : IsLinStochSystem 3 !![1 / 2] ![1] 0 (fun _ => ![1]) w) :
    Integrable (fun ω => (21 / 13 + 16 / 13 * w 0 ω 0 + 6 / 13 * w 1 ω 0 + 2 / 13 * w 2 ω 0 +
        8 / 13 * w 0 ω 0 ^ 2 + 6 / 13 * w 1 ω 0 ^ 2 + 5 / 13 * w 2 ω 0 ^ 2 +
        6 / 13 * w 0 ω 0 * w 1 ω 0 + 2 / 13 * w 0 ω 0 * w 2 ω 0 + 4 / 13 * w 1 ω 0 * w 2 ω 0)) ∧
    ∫ ω, (21 / 13 + 16 / 13 * w 0 ω 0 + 6 / 13 * w 1 ω 0 + 2 / 13 * w 2 ω 0 +
        8 / 13 * w 0 ω 0 ^ 2 + 6 / 13 * w 1 ω 0 ^ 2 + 5 / 13 * w 2 ω 0 ^ 2 +
        6 / 13 * w 0 ω 0 * w 1 ω 0 + 2 / 13 * w 0 ω 0 * w 2 ω 0 + 4 / 13 * w 1 ω 0 * w 2 ω 0) =
      61 / 26 := by
  set b : Ω → Fin 3 → ℝ := fun ω k => w k ω 0 with hb
  have hwF : ∀ k : Fin 3, MemLp (fun ω => w k ω 0) 2 := fun k => (hsys.2.1 k k.2).1 0
  have hbF : HasFiniteSecondMoments b := fun k => hwF k
  have hmean : ∀ k : Fin 3, ∫ ω, w k ω 0 = 0 := fun k =>
    congrFun (hsys.2.1 k k.2).2.1 0
  have hsq : ∀ k : Fin 3, ∫ ω, w k ω 0 * w k ω 0 = 1 / 2 := fun k => by
    have := congrFun (congrFun (hsys.2.1 k k.2).2.2 0) 0
    simp only [covMat, of_apply, hsys.2.1 k k.2 |>.2.1, Pi.zero_apply, sub_zero] at this
    rw [this]; rfl
  have hind := hsys.iIndepFun_noise 0
  have hcross : ∀ k l : Fin 3, k ≠ l → ∫ ω, w k ω 0 * w l ω 0 = 0 := by
    intro k l hkl
    have hkl' : (⟨k, by simp⟩ : Fin (3 - 0)) ≠ ⟨l, by simp⟩ := by
      intro h; exact hkl (Fin.ext (by simpa using congrArg Fin.val h))
    have h := (hind.indepFun hkl').comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    simp only [zero_add] at h
    have := h.integral_mul_eq_mul_integral ((hwF k).aestronglyMeasurable)
      ((hwF l).aestronglyMeasurable)
    simp only [Function.comp_def] at this
    rw [show (fun ω => w k ω 0 * w l ω 0) = (fun ω => w k ω 0) * (fun ω => w l ω 0) from rfl,
      this, hmean k, zero_mul]
  have hmb : meanVec b = 0 := funext fun k => hmean k
  have hsm : secondMomentMat b = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext k l
    simp only [secondMomentMat, of_apply, b]
    by_cases hkl : k = l
    · subst hkl; simp [hsq]
    · simp [hkl, hcross k l hkl]
  let L : Fin 3 → ℝ := ![16 / 13, 6 / 13, 2 / 13]
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![8 / 13, 3 / 13, 1 / 13; 3 / 13, 6 / 13, 2 / 13;
    1 / 13, 2 / 13, 5 / 13]
  have hV : ∀ ω, (21 / 13 + 16 / 13 * w 0 ω 0 + 6 / 13 * w 1 ω 0 + 2 / 13 * w 2 ω 0 +
      8 / 13 * w 0 ω 0 ^ 2 + 6 / 13 * w 1 ω 0 ^ 2 + 5 / 13 * w 2 ω 0 ^ 2 +
      6 / 13 * w 0 ω 0 * w 1 ω 0 + 2 / 13 * w 0 ω 0 * w 2 ω 0 + 4 / 13 * w 1 ω 0 * w 2 ω 0) =
      21 / 13 + (L ⬝ᵥ b ω + b ω ⬝ᵥ (M *ᵥ b ω)) := fun ω => by
    simp [L, M, b, dotProduct, mulVec, Fin.sum_univ_three]; ring
  have iL : Integrable fun ω => L ⬝ᵥ b ω := by
    simp only [dotProduct]
    exact integrable_finsetSum _ fun k _ => (hbF.integrable k).const_mul _
  have iM := hbF.integrable_bilin hbF M
  have hMs : Mᵀ = M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp_rw [hV]
  refine ⟨(integrable_const _).add (iL.add iM), ?_⟩
  rw [MeasureTheory.integral_add (f := fun _ => (21 / 13 : ℝ))
      (g := fun ω => L ⬝ᵥ b ω + b ω ⬝ᵥ (M *ᵥ b ω)) (integrable_const _) (iL.add iM),
    MeasureTheory.integral_add (f := fun ω => L ⬝ᵥ b ω) (g := fun ω => b ω ⬝ᵥ (M *ᵥ b ω)) iL iM,
    meanVec_dot hbF, hmb,
    (expectation_quadratic_trace b hbF M hMs).1, hsm]
  simp [M, trace, Fin.sum_univ_three]
  norm_num

/-- Helper (no book label, l23:ex:fourcosts): the prescient minimum is `J_pre = 61/26`. -/
lemma fourcosts_prescient [IsProbabilityMeasure (volume : Measure Ω)] (w : ℕ → Ω → Fin 1 → ℝ)
    (hsys : IsLinStochSystem 3 !![1 / 2] ![1] 0 (fun _ => ![1]) w) :
    lqsMinCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 3 (fun _ => ![1])
      w (IsPrescientInput 3 (fun _ => ![1]) w) = 61 / 26 := by
  obtain ⟨iV, hEV⟩ := fourcosts_EV w hsys
  have hwF : ∀ k < 3, HasFiniteSecondMoments (w k) := fun k hk => (hsys.2.1 k hk).1
  -- the lower bound
  have hlow : ∀ u : ℕ → Ω → Fin 1 → ℝ, IsPrescientInput 3 (fun _ => ![1]) w u →
      61 / 26 ≤ stochCost 1 1 1 0 3 (stochTraj 1 1 0 (fun _ => ![1]) w u) u := by
    intro u hu
    have hxF := stochTraj_hasFiniteSecondMoments (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (hasFiniteSecondMoments_const ![1]) hwF (t := 0) (u := u) fun j _ hj => (hu j hj).1
    rw [← hEV]
    refine MeasureTheory.integral_mono iV (integrable_lqrCost hxF fun j hj => (hu j hj).1)
      fun ω => ?_
    simp only
    rw [fourcosts_path]
    exact (fourcosts_V_le _ _ _ _ _ _).1
  -- the prescient optimum
  let us : ℕ → Ω → Fin 1 → ℝ := fun t ω =>
    if t = 0 then ![-8 / 13 - 8 / 13 * w 0 ω 0 - 3 / 13 * w 1 ω 0 - 1 / 13 * w 2 ω 0]
    else if t = 1 then ![-3 / 13 - 3 / 13 * w 0 ω 0 - 6 / 13 * w 1 ω 0 - 2 / 13 * w 2 ω 0]
    else ![-1 / 13 - 1 / 13 * w 0 ω 0 - 2 / 13 * w 1 ω 0 - 5 / 13 * w 2 ω 0]
  have hwM : ∀ k : ℕ, k < 3 → MemLp (fun ω => w k ω 0) 2 := fun k hk => (hwF k hk) 0
  have hpre : IsPrescientInput 3 (fun _ => ![1]) w us := by
    intro t ht
    have hlin : ∀ c0 c1 c2 c3 : ℝ, HasFiniteSecondMoments
        (fun ω => ![c0 - c1 * w 0 ω 0 - c2 * w 1 ω 0 - c3 * w 2 ω 0]) := fun c0 c1 c2 c3 i => by
      fin_cases i
      exact (((memLp_const c0).sub ((hwM 0 (by norm_num)).const_mul c1)).sub
        ((hwM 1 (by norm_num)).const_mul c2)).sub ((hwM 2 (by norm_num)).const_mul c3)
    have hmeas : ∀ c0 c1 c2 c3 : ℝ, Measurable fun v : (Fin 1 → ℝ) × (Fin 3 → Fin 1 → ℝ) =>
        ![c0 - c1 * v.2 0 0 - c2 * v.2 1 0 - c3 * v.2 2 0] := fun c0 c1 c2 c3 => by
      refine measurable_pi_iff.2 fun i => ?_
      fin_cases i
      simp only [Fin.zero_eta, Fin.isValue, cons_val_zero]
      fun_prop
    interval_cases t
    · exact ⟨hlin _ _ _ _, _, hmeas (-8 / 13) (8 / 13) (3 / 13) (1 / 13), fun ω => rfl⟩
    · exact ⟨hlin _ _ _ _, _, hmeas (-3 / 13) (3 / 13) (6 / 13) (2 / 13), fun ω => rfl⟩
    · exact ⟨hlin _ _ _ _, _, hmeas (-1 / 13) (1 / 13) (2 / 13) (5 / 13), fun ω => rfl⟩
  have hcost : stochCost 1 1 1 0 3 (stochTraj 1 1 0 (fun _ => ![1]) w us) us = 61 / 26 := by
    rw [← hEV]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [fourcosts_path]
    exact (fourcosts_V_le _ _ _ _ _ _).2 (by simp [us]) (by simp [us]) (by simp [us])
  have hbdd : BddBelow {J | ∃ u : ℕ → Ω → Fin 1 → ℝ, IsPrescientInput 3 (fun _ => ![1]) w u ∧
      J = stochCost 1 1 1 0 3 (stochTraj 1 1 0 (fun _ => ![1]) w u) u} :=
    ⟨0, by
      rintro _ ⟨u, -, hJ⟩
      rw [hJ]
      exact stochCost_nonneg PosSemidef.one PosSemidef.one PosDef.one _ _ _ _⟩
  exact le_antisymm (csInf_le hbdd ⟨us, hpre, hcost.symm⟩)
    (le_csInf ⟨_, us, hpre, rfl⟩ fun _ ⟨u, hu, hJ⟩ => hJ ▸ hlow u hu)

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:fourcosts): the integrator with `R = 0`-free `B = 0` Riccati
step is `P ↦ 1 + P`. -/
lemma fourcosts_nc_step (p : ℝ) :
    riccatiStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![p] =
      !![1 + p] := by
  rw [one_eq_one_one, show (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![0] by
    ext i j; fin_cases i; fin_cases j; rfl, riccatiStep_one_one]
  exact one_one_congr (by ring)

/-- Helper (no book label, l23:ex:fourcosts): the second-moment matrix of a constant. -/
lemma secondMomentMat_const [IsProbabilityMeasure (volume : Measure Ω)] (z : Fin n → ℝ) :
    secondMomentMat (fun _ : Ω => z) = vecMulVec z z := by
  ext i j; simp [secondMomentMat, vecMulVec_apply]

/-- `l23:ex:integrator` `x(t+1) = x(t) + u(t) + w(t)`, `q = r = q_f = 1`, `N = 3`, `W = ½`,
`X = E[x(0)²] = 2`. The Riccati recursion is `P_t = 1 + P_{t+1} - P_{t+1}²/(1 + P_{t+1}) =
1 + P_{t+1}/(1 + P_{t+1})`: `P_3 = 1`, `P_2 = 3/2`, `P_1 = 8/5`, `P_0 = 21/13`, ratios
`P_{3-n} = F_{2n+2}/F_{2n+1}` of Fibonacci numbers; gains `K_t = -P_{t+1}/(1 + P_{t+1})`:
`K_2 = -½`, `K_1 = -3/5`, `K_0 = -8/13`; noise constants `c_3 = 0`, `c_2 = ½`, `c_1 = ½ + ¾ = 5/4`,
`c_0 = 5/4 + 4/5 = 41/20`; `J⋆ = XP_0 + c_0 = 42/13 + 41/20 = 1373/260 ≈ 5.281`, of which
`42/13 ≈ 3.231` is the deterministic cost and `41/20 = 2.05` the noise cost, more than `3W = 1.5`.
DECISION: `1 × 1` matrices; `P_t`, `K_t` are the approved `riccatiSeq`, `lqrGain`; `J⋆` is stated
for every system with `W = ½` and `E[x(0)²] = 2` (`secondMomentMat x₀ = [2]`); the Fibonacci
numbers are `Nat.fib`; the comparison with Exercise l21:prob:fibonacci and the closing remarks are
not formalized. -/
theorem integrator_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => 1) (fun _ => 1) 1 3
    let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => lqrGain A B 1 (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t 3, trace (!![1 / 2] * P j)
    (∀ p : ℝ, 1 + p ≠ 0 → 1 + p - p ^ 2 / (1 + p) = 1 + p / (1 + p)) ∧
    P 3 = !![1] ∧ P 2 = !![3 / 2] ∧ P 1 = !![8 / 5] ∧ P 0 = !![21 / 13] ∧
    (∀ k ≤ 3, P (3 - k) = !![(Nat.fib (2 * k + 2) : ℝ) / Nat.fib (2 * k + 1)]) ∧
    (∀ t < 3, K t = !![-(P (t + 1) 0 0 / (1 + P (t + 1) 0 0))]) ∧
    K 2 = !![-1 / 2] ∧ K 1 = !![-3 / 5] ∧ K 0 = !![-8 / 13] ∧
    c 3 = 0 ∧ c 2 = 1 / 2 ∧ c 1 = 1 / 2 + 3 / 4 ∧ (1 / 2 + 3 / 4 : ℝ) = 5 / 4 ∧
    c 0 = 5 / 4 + 4 / 5 ∧ (5 / 4 + 4 / 5 : ℝ) = 41 / 20 ∧
    (∀ (μ₀ : Fin 1 → ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Ω → Fin 1 → ℝ)
      (w : ℕ → Ω → Fin 1 → ℝ), IsLinStochSystem 3 !![1 / 2] μ₀ S₀ x₀ w →
      secondMomentMat x₀ = !![2] →
      lqsMinCost A B 1 1 1 3 x₀ w (IsNonanticipativeInput 0 3 x₀ w) = 2 * (21 / 13) + 41 / 20) ∧
    (2 * (21 / 13) + 41 / 20 : ℝ) = 42 / 13 + 41 / 20 ∧ (42 / 13 + 41 / 20 : ℝ) = 1373 / 260 ∧
    |(1373 / 260 : ℝ) - 5.281| < 0.0005 ∧ |(42 / 13 : ℝ) - 3.231| < 0.0005 ∧
    (41 / 20 : ℝ) = 2.05 ∧ 3 * (1 / 2 : ℝ) = 1.5 ∧ (1.5 : ℝ) < 41 / 20 := by
  intro A B P K c
  have hPP := integrator_P
  have h3 : P 3 = !![1] := hPP.1
  have h2 : P 2 = !![3 / 2] := hPP.2.1
  have h1 : P 1 = !![8 / 5] := hPP.2.2.1
  have h0 : P 0 = !![21 / 13] := hPP.2.2.2
  have hK : ∀ t, K t = !![-(P (t + 1) 0 0 / (1 + P (t + 1) 0 0))] := fun t => by
    simp only [K, A, B]
    rw [eta_one_one (P (t + 1)), one_eq_one_one, lqrGain_one_one]
    refine one_one_congr ?_
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    field_simp
  have hc : ∀ t, c t = ∑ j ∈ Finset.Ioc t 3, 1 / 2 * P j 0 0 := fun t =>
    Finset.sum_congr rfl fun j _ => by rw [eta_one_one (P j), trace_one_one]; simp
  have e3 : P 3 0 0 = 1 := by rw [h3]; rfl
  have e2 : P 2 0 0 = 3 / 2 := by rw [h2]; rfl
  have e1 : P 1 0 0 = 8 / 5 := by rw [h1]; rfl
  have e0 : P 0 0 0 = 21 / 13 := by rw [h0]; rfl
  refine ⟨fun p hp => by field_simp; ring, h3, h2, h1, h0, fun k hk => ?_, fun t _ => hK t,
    ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, fun μ₀ S₀ x₀ w hsys hX => ?_,
    by norm_num, by norm_num, by norm_num [abs_lt], by norm_num [abs_lt], by norm_num,
    by norm_num, by norm_num⟩
  · interval_cases k
    · rw [h3]; exact one_one_congr (by norm_num [Nat.fib_add_two])
    · rw [h2]; exact one_one_congr (by norm_num [Nat.fib_add_two])
    · rw [h1]; exact one_one_congr (by norm_num [Nat.fib_add_two])
    · rw [h0]; exact one_one_congr (by norm_num [Nat.fib_add_two])
  · rw [hK, e3]; exact one_one_congr (by norm_num)
  · rw [hK, e2]; exact one_one_congr (by norm_num)
  · rw [hK, e1]; exact one_one_congr (by norm_num)
  · rw [hc]; rfl
  · rw [hc]; simp [e3]
  · rw [hc]; simp [Finset.sum_Ioc_succ_top, e3, e2]; norm_num
  · rw [hc]; simp [Finset.sum_Ioc_succ_top, e3, e2, e1]; norm_num
  · have hsol := lqs_riccati_solution A B 1 1 1 PosSemidef.one PosSemidef.one PosDef.one 3
      !![1 / 2] μ₀ S₀ x₀ w hsys
    obtain ⟨-, -, -, -, hJ, hJ2, -⟩ := hsol
    rw [hJ, hJ2, hX]
    change trace (!![2] * P 0) + ∑ t ∈ Finset.Icc 1 3, trace (!![1 / 2] * P t) = _
    rw [eta_one_one (P 0), trace_one_one]
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1),
      Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton]
    rw [eta_one_one (P 1), eta_one_one (P 2), eta_one_one (P 3), trace_one_one,
      trace_one_one, trace_one_one, e0, e1, e2, e3]
    norm_num

/-- Helper (no book label, l23:ex:doubleint): `R + BᵀPB` for the double integrator at
`P = [a, b; b, c]`. -/
lemma doubleint_S (a b c : ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = !![1 + c] := by
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Helper (no book label, l23:ex:doubleint): one Riccati step for the double integrator. -/
lemma doubleint_step (a b c : ℝ) (hs : 1 + c ≠ 0) :
    riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) 1 !![a, b; b, c] =
    !![1 + a - b ^ 2 / (1 + c), a + b - b * (b + c) / (1 + c);
      a + b - b * (b + c) / (1 + c), a + 2 * b + c - (b + c) ^ 2 / (1 + c)] := by
  rw [riccatiStep, doubleint_S, inv_one_one _]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  ring

/-- Helper (no book label, l23:ex:doubleint): the double integrator's LQR gain. -/
lemma doubleint_gain (a b c : ℝ) (hs : 1 + c ≠ 0) :
    lqrGain (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) 1
      !![a, b; b, c] = !![-b / (1 + c), -(b + c) / (1 + c)] := by
  rw [lqrGain, doubleint_S, inv_one_one _]
  ext i j
  fin_cases i; fin_cases j <;> simp [vecHead, vecTail] <;> field_simp

/-- Helper (no book label, l23:ex:doubleint): mean and covariance of a constant. -/
lemma meanVec_covMat_const [IsProbabilityMeasure (volume : Measure Ω)] (z : Fin n → ℝ) :
    meanVec (fun _ : Ω => z) = z ∧ covMat (fun _ : Ω => z) = 0 := by
  refine ⟨funext fun i => by simp [meanVec], ?_⟩
  ext i j; simp [covMat, meanVec]

/-- `l23:ex:doubleint` Forward-Euler cart, `A = [1, 1; 0, 1]`, `B = (0, 1)ᵀ`,
`Q = Q_f = [1, 0; 0, 0]`, `R = 1`, `N = 2`, noise on the velocity, `W = [0, 0; 0, σ²]`, known
`x(0) = (1, 0)`. Riccati: `P_2 = [1, 0; 0, 0]`, `P_1 = [2, 1; 1, 1]`, `P_0 = ½[5, 4; 4, 6]`,
`K_1 = [0, 0]`, `K_0 = -½[1, 2]`; `c_2 = 0`, `c_1 = Tr(WP_2) = 0`,
`c_0 = c_1 + Tr(WP_1) = σ²`; `J⋆ = x(0)ᵀP_0x(0) + σ² = 5/2 + σ²`. The disturbance `ν(1)` costs
nothing; `ν(0)` costs `σ²(P_1)₂₂ = σ²`. Along the optimal closed loop `x(1)` has mean `(1, -½)` and
covariance `W`, `u(1) = 0`, and `x(2)` has mean `(½, -½)` and covariance
`AWAᵀ + W = σ²[1, 1; 1, 2]`.
DECISION: every `σ`; the system is any with this `W` and the deterministic `x(0) = (1, 0)`
(`x₀ = fun _ => (1, 0)`, mean `(1, 0)`, covariance `0`); "costs nothing" / "costs `σ²(P_1)₂₂`" are
`Tr(WP_2) = 0` and `Tr(WP_1) = σ²(P_1)₂₂ = σ²`; the optimal closed loop is any input following
`K_t x(t)` along its own states; the explanatory sentences are not formalized. -/
theorem doubleint_example [IsProbabilityMeasure (volume : Measure Ω)] (σ : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, σ ^ 2]
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => 1) Q 2
    let K : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun t => lqrGain A B 1 (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t 2, trace (W * P j)
    P 2 = !![1, 0; 0, 0] ∧ P 1 = !![2, 1; 1, 1] ∧ P 0 = (1 / 2 : ℝ) • !![5, 4; 4, 6] ∧
    K 1 = !![0, 0] ∧ K 0 = -(1 / 2 : ℝ) • !![1, 2] ∧
    c 2 = 0 ∧ trace (W * P 2) = 0 ∧ c 1 = 0 ∧ c 0 = c 1 + trace (W * P 1) ∧ c 0 = σ ^ 2 ∧
    trace (W * P 1) = σ ^ 2 * P 1 1 1 ∧ P 1 1 1 = 1 ∧
    ![1, 0] ⬝ᵥ (P 0 *ᵥ ![1, 0]) + σ ^ 2 = 5 / 2 + σ ^ 2 ∧
    ∀ (w : ℕ → Ω → Fin 2 → ℝ), IsLinStochSystem 2 W ![1, 0] 0 (fun _ => ![1, 0]) w →
      lqsMinCost A B Q 1 Q 2 (fun _ => ![1, 0]) w
          (IsNonanticipativeInput 0 2 (fun _ => ![1, 0]) w) = 5 / 2 + σ ^ 2 ∧
      ∀ u : ℕ → Ω → Fin 1 → ℝ,
        (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 (fun _ => ![1, 0]) w u t ω) →
        let x := stochTraj A B 0 (fun _ => ![1, 0]) w u
        meanVec (x 1) = ![1, -1 / 2] ∧ covMat (x 1) = W ∧ (∀ ω, u 1 ω = 0) ∧
        meanVec (x 2) = ![1 / 2, -1 / 2] ∧ covMat (x 2) = A * W * Aᵀ + W ∧
        A * W * Aᵀ + W = σ ^ 2 • !![1, 1; 1, 2] := by
  intro A B Q W P K c
  have h2 : P 2 = !![1, 0; 0, 0] := by simp only [P, riccatiSeq_self]; rfl
  have h1 : P 1 = !![2, 1; 1, 1] := by
    simp only [P]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 1 < 2)]
    change riccatiStep A B Q 1 (P 2) = _
    rw [h2, show (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 0] from rfl]
    rw [doubleint_step 1 0 0 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have h0 : P 0 = (1 / 2 : ℝ) • !![5, 4; 4, 6] := by
    simp only [P]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 0 < 2)]
    change riccatiStep A B Q 1 (P 1) = _
    rw [h1, doubleint_step 2 1 1 (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hK1 : K 1 = !![0, 0] := by
    change lqrGain A B 1 (P 2) = _
    rw [h2, show (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 0] from rfl,
      doubleint_gain 1 0 0 (by norm_num)]
    ext i j; fin_cases i; fin_cases j <;> norm_num
  have hK0 : K 0 = -(1 / 2 : ℝ) • !![1, 2] := by
    change lqrGain A B 1 (P 1) = _
    rw [h1, doubleint_gain 2 1 1 (by norm_num)]
    ext i j; fin_cases i; fin_cases j <;> norm_num
  have htW2 : trace (W * P 2) = 0 := by
    rw [h2]; simp [W, trace, Fin.sum_univ_two]
  have htW1 : trace (W * P 1) = σ ^ 2 * P 1 1 1 := by
    rw [h1]; simp [W, trace, Fin.sum_univ_two]
  have hP11 : P 1 1 1 = 1 := by rw [h1]; simp
  have hc2 : c 2 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by
    simp only [c]; rw [show Finset.Ioc 1 2 = {2} from rfl, Finset.sum_singleton, htW2]
  have hc0 : c 0 = c 1 + trace (W * P 1) := by
    simp only [c]
    rw [show Finset.Ioc 0 2 = {1, 2} from rfl, show Finset.Ioc 1 2 = {2} from rfl,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hc0' : c 0 = σ ^ 2 := by rw [hc0, hc1, htW1, hP11]; ring
  have hquad : ![1, 0] ⬝ᵥ (P 0 *ᵥ ![1, 0]) + σ ^ 2 = 5 / 2 + σ ^ 2 := by
    rw [h0]; simp [dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  refine ⟨h2, h1, h0, hK1, hK0, hc2, htW2, hc1, hc0, hc0', htW1, hP11, hquad,
    fun w hsys => ⟨?_, fun u hu => ?_⟩⟩
  · obtain ⟨-, -, -, -, hJ, -⟩ := lqs_riccati_solution A B Q Q 1 posSemidef_one_zero_zero_zero
      posSemidef_one_zero_zero_zero PosDef.one 2 W ![1, 0] 0 (fun _ => ![1, 0]) w hsys
    rw [hJ]
    change (∫ _ : Ω, ![1, 0] ⬝ᵥ (P 0 *ᵥ ![1, 0])) + c 0 = _
    rw [integral_const, probReal_univ, one_smul, hc0', hquad]
  · intro x
    have hw : ∀ j < 2, HasFiniteSecondMoments (w j) := fun j hj => (hsys.2.1 j hj).1
    have hna := feedback_isNonanticipative A B (N := 2) (G := K)
      (hasFiniteSecondMoments_const ![1, 0]) hw fun j _ _ ω => hu j ω
    have hdet := stochTraj_noiseDet A B (fun _ => ![1, 0]) w u (fun j h1 h2 => (hna j h1 h2).2)
    have hx0 : ∀ ω, x 0 ω = ![1, 0] := fun ω => rfl
    have e1 : x 1 = (fun _ => ![1, -1 / 2]) + w 0 := by
      funext ω
      simp only [x]
      rw [stochTraj_succ A B _ _ _ (le_refl 0), hu 0 ω, hK0]
      rw [show stochTraj A B 0 (fun _ => ![1, 0]) w u 0 ω = ![1, 0] from rfl]
      ext i; fin_cases i <;> simp [A, B, dotProduct, vecHead, vecTail]
      norm_num
    obtain ⟨hF1, hm1, hc1'⟩ := stochTraj_step_moments hsys (by norm_num : 0 < 2)
      (fun _ => ![1, -1 / 2]) (hasFiniteSecondMoments_const _)
      ⟨fun _ => ![1, -1 / 2], measurable_const, fun _ => rfl⟩
    obtain ⟨hmc, hcc⟩ := meanVec_covMat_const (Ω := Ω) (![1, -1 / 2] : Fin 2 → ℝ)
    have hmx1 : meanVec (x 1) = ![1, -1 / 2] := by rw [e1, hm1, hmc]
    have hcx1 : covMat (x 1) = W := by rw [e1, hc1', hcc, zero_add]
    have hu1 : ∀ ω, u 1 ω = 0 := fun ω => by rw [hu 1 ω, hK1]; ext i; fin_cases i; simp [mulVec]
    have hxF1 : HasFiniteSecondMoments (x 1) := by rw [e1]; exact hF1
    obtain ⟨hyF, hym, hyc⟩ := meanVec_covMat_affine (x 1) hxF1 A 0
    obtain ⟨φ, hφ, hxφ⟩ := hdet 1 (Nat.zero_le 1) (by norm_num)
    have e2 : x 2 = (fun ω => A *ᵥ x 1 ω + 0) + w 1 := by
      funext ω
      simp only [x, Pi.add_apply, add_zero]
      rw [stochTraj_succ A B _ _ _ (Nat.zero_le 1), hu1 ω, mulVec_zero, add_zero]
    obtain ⟨-, hm2, hc2'⟩ := stochTraj_step_moments hsys (by norm_num : 1 < 2)
      (fun ω => A *ᵥ x 1 ω + 0) hyF
      ⟨fun v => A *ᵥ φ v + 0, by fun_prop, fun ω => by
        change A *ᵥ stochTraj A B 0 (fun _ => ![1, 0]) w u 1 ω + 0 = _; rw [hxφ]⟩
    refine ⟨hmx1, hcx1, hu1, ?_, ?_, ?_⟩
    · rw [e2, hm2, hym, hmx1]
      ext i; fin_cases i <;> simp [A]
      norm_num
    · rw [e2, hc2', hyc, hcx1]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, W, vecHead, vecTail]; ring

/-- `l23:def:average` On the infinite horizon, with `Q ≥ 0`, `R > 0`, the average cost of a
nonanticipative input is `J_av = limsup_N (1/N)E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]`; the
average-cost problem is to minimize it over such inputs.
DECISION: the `avgCost` (`EReal`; stated: its unfolding); the infinite horizon is
`∀ N, IsLinStochSystem N …` and nonanticipative is `∀ N, IsNonanticipativeInput 0 N x₀ w u`; the
problem is a name. -/
theorem average_spec (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    avgCost Q R x u = limsup (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
      (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) : EReal)) atTop :=
  LinearSystems.avgCost_spec Q R x u

/-- `l23:lem:dualtrace` For Schur `F`, symmetric `W`, `Q̃`, and `Σ`, `P` the (unique) solutions of
`Σ = FΣFᵀ + W` and `P = FᵀPF + Q̃`: `Tr(Q̃Σ) = Tr(WP)`. -/
theorem dualtrace (F : Matrix (Fin n) (Fin n) ℝ) (_hF : IsSchur F) (W Qt : Matrix (Fin n) (Fin n) ℝ)
    (_hW : Wᵀ = W) (_hQt : Qtᵀ = Qt) (S P : Matrix (Fin n) (Fin n) ℝ) (_hS : S = F * S * Fᵀ + W)
    (_hP : P = Fᵀ * P * F + Qt) :
    trace (Qt * S) = trace (W * P) :=
  LinearSystems.stein_dual_trace F _hF W Qt _hW _hQt S P _hS _hP

/-- `l23:thm:average` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
stabilizing DARE solution of l21:thm:stability, `K = -(R + BᵀPB)⁻¹BᵀPA`. (i) Every nonanticipative
input has `J_av ≥ Tr(WP)`; (ii) `u = Kx` has `J_av = Tr(WP)` and its running average converges;
(iii) the optimal average cost is `Tr(WP)`, independent of the distribution of `x(0)`, and the
optimal policy depends on neither `X` nor `W`.
DECISION: "the stabilizing DARE solution" is written out from approved pieces (`Pᵀ = P`,
`R + BᵀPB > 0`, `P = riccatiStep A B Q R P`, `A + B·lqrGain A B R P` Schur), not the Ch. 21
definitions; `K = lqrGain A B R P`; stabilizable / detectable are the approved discrete-time
notions; the system is on the infinite horizon; (iii) is the infimum of `avgCost` over
nonanticipative inputs; "independent of `x(0)`" and "depends on neither `X` nor `W`" are the form
of the statement (the value and `K` do not involve them). -/
theorem average [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (_hR : R.PosDef)
    (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B) (_hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hPsym : Pᵀ = P) (_hPd : (R + Bᵀ * P * B).PosDef)
    (_hP : P = riccatiStep A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let K := lqrGain A B R P
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P)))) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = ((trace (W * P) : ℝ) : EReal) :=
  LinearSystems.lqs_average_cost_optimal A B Q R C _hR _hQC _hAB _hAC P _hPsym _hPd _hP _hPs W μ₀ S₀
    x₀ w _hsys

/-- Helper (no book label, l23:ex:average): the expected stage costs of an input `u` with finite
second moments, summed over `t < N`, are the sum of the expected stage costs. -/
lemma integral_stage_sum [IsProbabilityMeasure (volume : Measure Ω)]
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {x : ℕ → Ω → Fin n → ℝ}
    {u : ℕ → Ω → Fin m → ℝ} (hx : ∀ t, HasFiniteSecondMoments (x t))
    (hu : ∀ t, HasFiniteSecondMoments (u t)) (N : ℕ) :
    (∫ ω, ∑ t ∈ Finset.range N, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) =
      ∑ t ∈ Finset.range N, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) :=
  MeasureTheory.integral_finsetSum _ fun t _ =>
    ((hx t).integrable_bilin (hx t) Q).add ((hu t).integrable_bilin (hu t) R)

/-- Helper (no book label, l23:ex:average): a stabilizing constant gain `u = Kx` on the infinite
horizon has the average cost `Tr((Q + KᵀRK)Σ_K)`, with `Σ_K` the limit of the second moments. -/
lemma avgCost_feedback [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    ∃ SK : Matrix (Fin n) (Fin n) ℝ, SK = (A + B * K) * SK * (A + B * K)ᵀ + W ∧
      (∀ S, S = (A + B * K) * S * (A + B * K)ᵀ + W → S = SK) ∧
      Tendsto (fun t => secondMomentMat (stochTraj A B 0 x₀ w u t)) atTop (𝓝 SK) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u =
        ((trace ((Q + Kᵀ * R * K) * SK) : ℝ) : EReal) := by
  have hx₀ : HasFiniteSecondMoments x₀ := (hsys 0).2.2.1
  have hw : ∀ N, ∀ j < N, HasFiniteSecondMoments (w j) := fun N j hj => ((hsys N).2.1 j hj).1
  have hna : ∀ N, IsNonanticipativeInput 0 N x₀ w u := fun N =>
    feedback_isNonanticipative A B (N := N) (G := fun _ => K) hx₀ (hw N) fun j _ _ ω => hu j ω
  have hxF : ∀ t, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t) := fun t =>
    stochTraj_hasFiniteSecondMoments A B hx₀ (hw t) (fun j h1 h2 => (hna t j h1 h2).1) t le_rfl
  have huF : ∀ t, HasFiniteSecondMoments (u t) := fun t =>
    (hna (t + 1) t (Nat.zero_le t) (Nat.lt_succ_self t)).1
  obtain ⟨SK, hSK, huniq, hM, hcost⟩ := stochSystem_feedback_steady A B W μ₀ S₀ x₀ w hsys K hK u
    hu Q R hQ hR
  refine ⟨SK, hSK, huniq, hM, ?_⟩
  unfold avgCost
  simp_rw [integral_stage_sum hxF huF]
  exact (EReal.tendsto_coe.2 hcost.cesaro).limsup_eq

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:average): bounds on `√5`. -/
lemma sqrt5_bounds : 2.236 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 := by
  have h := (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:ex:average): the scalar DARE `p = 1 + p - p²/(1 + p)` for `p > -1`
is `p² = 1 + p`. -/
lemma average_dare (p : ℝ) (hp : -1 < p) :
    !![p] = riccatiStep (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![p] ↔
      p ^ 2 = 1 + p := by
  rw [integrator_step]
  have h1 : 1 + p ≠ 0 := by linarith
  constructor
  · intro h
    have h' := congrFun (congrFun h 0) 0
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one] at h'
    field_simp at h'
    linarith
  · intro h
    refine one_one_congr ?_
    field_simp
    linarith

/-- `l23:ex:average` `x(t+1) = x(t) + u(t) + w(t)`, `q = r = 1`: the DARE `p = 1 + p - p²/(1 + p)`,
i.e. `p² = 1 + p`, has positive root `φ = (1 + √5)/2 ≈ 1.618`; `K = -p/(1 + p) = -φ/φ² = -1/φ ≈
-0.618`, `1 + K = 1 - 1/φ = 1/φ² = (3 - √5)/2 ≈ 0.382` (using `1 + φ = φ²`). By l23:thm:average
`J⋆_av = Wφ`; for `W = ½`, `φ/2 ≈ 0.809`. The closed-loop steady-state variance is
`Σ_ss = W/(1 - φ⁻⁴) ≈ 0.585` (`W = ½`), and the stage cost `(q + rK²)Σ_ss = (1 + φ⁻²)W/(1 - φ⁻⁴) =
Wφ²/(φ² - 1) = Wφ` (since `φ² - 1 = φ`). The deadbeat gain `K = -1`: closed loop `x(t+1) = w(t)`,
variance `W`, stage cost `2W = 1`; `K = -½`: multiplier `½`, variance `W/(1 - ¼) = (4/3)W`, stage
cost `(1 + ¼)(4/3)W = (5/3)W ≈ 0.833`; the optimum `0.809` is below both. Without control the
second moment `X + tW` is unbounded and the average cost infinite.
DECISION: `1 × 1` matrices; `p > -1` for the DARE's equivalence with `p² = 1 + p`; "positive root"
is: the unique positive solution; for every gain `k` with `|1 + k| < 1` (so `-1/φ`, `-1`, `-½`),
the closed loop `u = kx` of every system with `W > 0` on the infinite horizon has second moment
tending to `W/(1 - (1 + k)²)` and average cost `(1 + k²)W/(1 - (1 + k)²)`, and the displayed values
are these formulas at the three gains; `J⋆_av = Wφ` and the no-control claims are stated for
the same systems; the
coincidence with l21:ex:scalar and the figure (decay of the mean, rise of the variance, "settles
within three steps") are not formalized. -/
theorem average_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let one : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∀ p : ℝ, -1 < p → (!![p] = riccatiStep one one one one !![p] ↔ p ^ 2 = 1 + p)) ∧
    (∀ p : ℝ, 0 < p → p ^ 2 = 1 + p → p = φ) ∧ 0 < φ ∧ φ ^ 2 = 1 + φ ∧
    |φ - 1.618| < 0.0005 ∧
    lqrGain one one one !![φ] = !![-(φ / (1 + φ))] ∧ -(φ / (1 + φ)) = -(φ / φ ^ 2) ∧
    -(φ / φ ^ 2) = -1 / φ ∧ |(-1 / φ) - (-0.618)| < 0.0005 ∧
    1 + (-1 / φ) = 1 / φ ^ 2 ∧ 1 / φ ^ 2 = (3 - Real.sqrt 5) / 2 ∧
    |(3 - Real.sqrt 5) / 2 - 0.382| < 0.0005 ∧
    (∀ W : ℝ, 0 < W → ∀ (μ₀ : Fin 1 → ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Ω → Fin 1 → ℝ)
      (w : ℕ → Ω → Fin 1 → ℝ), (∀ N, IsLinStochSystem N !![W] μ₀ S₀ x₀ w) →
      sInf {J | ∃ u : ℕ → Ω → Fin 1 → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
        J = avgCost one one (stochTraj one one 0 x₀ w u) u} = ((W * φ : ℝ) : EReal) ∧
      (∀ k : ℝ, |1 + k| < 1 → ∀ u : ℕ → Ω → Fin 1 → ℝ,
        (∀ t ω, u t ω = !![k] *ᵥ stochTraj one one 0 x₀ w u t ω) →
        Tendsto (fun t => secondMomentMat (stochTraj one one 0 x₀ w u t)) atTop
          (𝓝 !![W / (1 - (1 + k) ^ 2)]) ∧
        avgCost one one (stochTraj one one 0 x₀ w u) u =
          (((1 + k ^ 2) * (W / (1 - (1 + k) ^ 2)) : ℝ) : EReal)) ∧
      avgCost one one (stochTraj one one 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) = ⊤ ∧
      ∀ t : ℕ, secondMomentMat (stochTraj one one 0 x₀ w (fun _ _ => 0) t) =
        secondMomentMat x₀ + (t * W : ℝ) • one) ∧
    |(1 / 2 : ℝ) * φ - 0.809| < 0.0005 ∧
    (1 / 2 : ℝ) / (1 - φ ^ (-4 : ℤ)) = (1 / 2) / (1 - (1 + (-1 / φ)) ^ 2) ∧
    |(1 / 2 : ℝ) / (1 - φ ^ (-4 : ℤ)) - 0.585| < 0.0005 ∧
    (∀ W : ℝ, (1 + (-1 / φ) ^ 2) * (W / (1 - φ ^ (-4 : ℤ))) =
        (1 + φ ^ (-2 : ℤ)) * W / (1 - φ ^ (-4 : ℤ)) ∧
      (1 + φ ^ (-2 : ℤ)) * W / (1 - φ ^ (-4 : ℤ)) = W * φ ^ 2 / (φ ^ 2 - 1) ∧
      W * φ ^ 2 / (φ ^ 2 - 1) = W * φ) ∧ φ ^ 2 - 1 = φ ∧
    (∀ W : ℝ, W / (1 - (1 + (-1 : ℝ)) ^ 2) = W ∧ (1 + (-1 : ℝ) ^ 2) * W = 2 * W ∧
      W / (1 - (1 + (-1 / 2 : ℝ)) ^ 2) = 4 / 3 * W ∧
      (1 + (-1 / 2 : ℝ) ^ 2) * (4 / 3 * W) = 5 / 3 * W) ∧
    2 * (1 / 2 : ℝ) = 1 ∧ |5 / 3 * (1 / 2 : ℝ) - 0.833| < 0.0005 ∧
    (1 / 2 : ℝ) * φ < 1 ∧ (1 / 2 : ℝ) * φ < 5 / 3 * (1 / 2) := by
  intro φ one
  have hs := (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  obtain ⟨hs1, hs2⟩ := sqrt5_bounds
  have hφpos : 0 < φ := by simp only [φ]; positivity
  have hφne : φ ≠ 0 := hφpos.ne'
  have hφ2 : φ ^ 2 = 1 + φ := by simp only [φ]; linear_combination (1 / 4 : ℝ) * hs
  have hφ1 : 1.618 < φ ∧ φ < 1.61805 := by simp only [φ]; constructor <;> linarith
  have hinv : 1 / φ = φ - 1 := by field_simp; linarith
  have hinv2 : 1 / φ ^ 2 = 2 - φ := by
    rw [hφ2]; field_simp; nlinarith
  have hz2 : φ ^ (-2 : ℤ) = 2 - φ := by
    rw [_root_.zpow_neg, zpow_ofNat, ← one_div, hinv2]
  have hz4 : φ ^ (-4 : ℤ) = (2 - φ) ^ 2 := by
    rw [show (-4 : ℤ) = 2 * (-2) by norm_num, _root_.zpow_mul', hz2]; norm_cast
  have hone : one = !![1] := one_eq_one_one
  have hgain : lqrGain one one one !![φ] = !![-(φ / (1 + φ))] := by
    rw [hone, lqrGain_one_one]; exact one_one_congr (by field_simp)
  refine ⟨fun p hp => average_dare p hp, fun p hp hp2 => ?_, hφpos, hφ2, ?_, hgain,
    by rw [hφ2], by field_simp, ?_, ?_, ?_, ?_, fun W hW μ₀ S₀ x₀ w hsys => ?_, ?_, ?_, ?_,
    fun W => ⟨?_, ?_, ?_⟩, by linarith, fun W => ⟨by norm_num, by ring, ?_, by ring⟩,
    by norm_num, by norm_num [abs_lt], by linarith, by linarith⟩
  · have : (p - φ) * (p - (1 - Real.sqrt 5) / 2) = 0 := by
      simp only [φ]; linear_combination hp2 - (1 / 4 : ℝ) * hs
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [neg_div, hinv, abs_lt]; constructor <;> linarith
  · rw [hinv2, neg_div, hinv]; ring
  · rw [hinv2]; simp only [φ]; ring
  · rw [abs_lt]; constructor <;> linarith
  · have hQ : one.PosSemidef := PosSemidef.one
    have hR : one.PosDef := PosDef.one
    have hAB : IsStabilizableDT one one := by
      rw [hone]; exact isStabilizableDT_one_one 1 1 one_ne_zero
    have hAC : IsDetectableDT one one := by
      rw [isDetectableDT_iff_transpose, transpose_one]; exact hAB
    have hPsym : (!![φ] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![φ] := by
      ext i j; fin_cases i; fin_cases j; rfl
    have hPd : (one + oneᵀ * !![φ] * one).PosDef := by
      rw [hone, gain_S_one_one, posDef_one_one]; linarith
    have hP : !![φ] = riccatiStep one one one one !![φ] := (average_dare φ (by linarith)).2 hφ2
    have hcl : one + one * lqrGain one one one !![φ] = !![1 / (1 + φ)] := by
      rw [hgain, hone]; ext i j; fin_cases i; fin_cases j; simp; field_simp; ring
    have hPs : IsSchur (one + one * lqrGain one one one !![φ]) := by
      rw [hcl, isSchur_one_one, abs_of_pos (by positivity)]
      rw [div_lt_one (by linarith)]; linarith
    have hx₀ : HasFiniteSecondMoments x₀ := (hsys 0).2.2.1
    have hw : ∀ N, ∀ j < N, HasFiniteSecondMoments (w j) := fun N j hj => ((hsys N).2.1 j hj).1
    have hsm0 : ∀ t : ℕ, secondMomentMat (stochTraj one one 0 x₀ w (fun _ _ => 0) t) =
        secondMomentMat x₀ + (t * W : ℝ) • one := by
      intro t
      have hp := (stochSystem_mean_cov_propagation one one t !![W] μ₀ S₀ x₀ w (hsys t)
        (fun _ => 0)).2.2.2.2 t le_rfl
      have hF : HasFiniteSecondMoments (stochTraj one one 0 x₀ w (fun _ _ => 0) t) :=
        stochTraj_hasFiniteSecondMoments one one hx₀ (hw t)
          (fun _ _ _ => hasFiniteSecondMoments_const 0) t le_rfl
      rw [(covMat_eq_secondMoment_sub _ hF).1, (covMat_eq_secondMoment_sub _ hx₀).1,
        (hsys 0).2.2.2.1, (hsys 0).2.2.2.2.1]
      change covMat (stochTraj one one 0 x₀ w (fun t _ => (fun _ => (0 : Fin 1 → ℝ)) t) t) +
        vecMulVec (meanVec (stochTraj one one 0 x₀ w (fun t _ => (fun _ => (0 : Fin 1 → ℝ)) t)
          t)) (meanVec (stochTraj one one 0 x₀ w (fun t _ => (fun _ => (0 : Fin 1 → ℝ)) t) t)) = _
      rw [hp.1, hp.2]
      simp only [one, one_pow, transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec,
        mulVec_zero, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_range]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.add_apply]; ring
    refine ⟨?_, fun k hk u hu => ?_, ?_, ?_⟩
    · have h := (lqs_average_cost_optimal one one one one one hR (by simp [one]) hAB hAC !![φ]
        hPsym hPd hP hPs !![W] μ₀ S₀ x₀ w hsys).2.2
      rw [h, trace_one_one]
    · have hK : IsSchur (one + one * !![k]) := by
        rw [hone, show (!![1] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * !![k] = !![1 + k] by
          ext i j; fin_cases i; fin_cases j; simp, isSchur_one_one]
        exact hk
      obtain ⟨SK, -, huniq, hM, havg⟩ := avgCost_feedback one one !![W] μ₀ S₀ x₀ w hsys !![k] hK
        u hu one one hQ hR
      have hk2 : (1 + k) ^ 2 < 1 := by nlinarith [abs_lt.1 hk]
      have hd : 1 - (1 + k) ^ 2 ≠ 0 := by linarith
      have hSK : SK = !![W / (1 - (1 + k) ^ 2)] := by
        refine (huniq _ ?_).symm
        rw [hone]; ext i j; fin_cases i; fin_cases j
        simp [vecHead, vecTail]
        field_simp; ring
      refine ⟨hSK ▸ hM, ?_⟩
      have hm : (!![1] + !![k]ᵀ * !![1] * !![k] : Matrix (Fin 1) (Fin 1) ℝ) = !![1 + k ^ 2] := by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
      rw [havg, hSK, hone, hm, trace_one_one]
    · have hsm := hsm0
      set x := stochTraj one one 0 x₀ w (fun _ _ => (0 : Fin 1 → ℝ)) with hx
      have hxF : ∀ t, HasFiniteSecondMoments (x t) := fun t =>
        stochTraj_hasFiniteSecondMoments one one hx₀ (hw t)
          (fun _ _ _ => hasFiniteSecondMoments_const 0) t le_rfl
      have hX : 0 ≤ secondMomentMat x₀ 0 0 :=
        integral_nonneg fun ω => mul_self_nonneg _
      have hstage : ∀ t : ℕ, ∫ ω, (x t ω ⬝ᵥ (one *ᵥ x t ω) +
          (0 : Fin 1 → ℝ) ⬝ᵥ (one *ᵥ (0 : Fin 1 → ℝ))) = secondMomentMat x₀ 0 0 + t * W := by
        intro t
        simp only [mulVec_zero, dotProduct_zero, add_zero]
        rw [(expectation_quadratic_trace (x t) (hxF t) one (by simp [one])).1, hsm t]
        simp [one, trace]
      have hsum : ∀ N : ℕ, ∑ t ∈ Finset.range N, (t : ℝ) * 2 = N * (N - 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have havgN : ∀ N : ℕ, 1 ≤ N → (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (x t ω ⬝ᵥ (one *ᵥ x t ω) + (fun _ _ => (0 : Fin 1 → ℝ)) t ω ⬝ᵥ
            (one *ᵥ (fun _ _ => (0 : Fin 1 → ℝ)) t ω)) =
          secondMomentMat x₀ 0 0 + W * (N - 1) / 2 := by
        intro N hN
        rw [integral_stage_sum hxF (fun _ => hasFiniteSecondMoments_const 0)]
        simp only [hstage, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have h2 : ∑ t ∈ Finset.range N, (t : ℝ) * W = W * (N * (N - 1)) / 2 := by
          rw [← Finset.sum_mul, show ∑ t ∈ Finset.range N, (t : ℝ) =
            (∑ t ∈ Finset.range N, (t : ℝ) * 2) / 2 by rw [← Finset.sum_mul]; ring, hsum]
          ring
        rw [h2]
        have : (N : ℝ) ≠ 0 := by positivity
        field_simp
      have hT : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (x t ω ⬝ᵥ (one *ᵥ x t ω) + (fun _ _ => (0 : Fin 1 → ℝ)) t ω ⬝ᵥ
            (one *ᵥ (fun _ _ => (0 : Fin 1 → ℝ)) t ω))) atTop atTop := by
        have hlin : Tendsto (fun N : ℕ => W / 2 * (N : ℝ) + -(W / 2)) atTop atTop :=
          tendsto_atTop_add_const_right _ _
            ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity))
        refine tendsto_atTop_mono' _ ?_ hlin
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [havgN N hN]
        nlinarith
      unfold avgCost
      exact (EReal.tendsto_coe_atTop.comp hT).limsup_eq
    · exact hsm0
  · rw [abs_lt]; constructor <;> linarith
  · rw [hz4, neg_div, hinv]; ring_nf
  · rw [hz4]
    have hd : 0 < 1 - (2 - φ) ^ 2 := by nlinarith
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; nlinarith
  · rw [neg_div, neg_sq, div_pow, one_pow, hinv2, hz2]; ring
  · have hd : 1 - φ ^ (-4 : ℤ) ≠ 0 := by rw [hz4]; nlinarith
    have hd' : φ ^ 2 - 1 ≠ 0 := by nlinarith
    rw [hz4] at hd
    rw [hz2, hz4, div_eq_div_iff hd hd']
    linear_combination W * (φ ^ 2 - 4 * φ + 3) * hφ2
  · have hd' : φ ^ 2 - 1 = φ := by linarith
    rw [hd']; field_simp
  · field_simp; ring

/-- `l23:pro:ordering` For every instance of l23:def:problem, `J_pre ≤ J⋆ ≤ J_ol ≤ J_nc`.
DECISION: `J_pre`, `J⋆`, `J_ol` are the `lqsMinCost` over prescient, nonanticipative and
open-loop inputs (§23.5); `J_nc` is the cost of the zero input. -/
theorem ordering [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsPrescientInput N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ≤
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) :=
  LinearSystems.lqs_information_ordering A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:pro:openloop` With `P_t`, `K_t` of l20:thm:riccati and `E_t = ∑_{j<t} AʲW(Aᵀ)ʲ` (the
covariance of the noise part `e(t)`, §23.5):
`J_ol = Tr(XP_0) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, attained by the certainty-equivalent
open-loop input `u(t) = K_t x̄(t)` (the deterministic LQR input from `x(0)`, noise set to its
mean); and `J_nc = Tr(XP_0^nc) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)` with `P_N^nc = Q_f`,
`P_t^nc = Q + AᵀP_{t+1}^ncA`.
DECISION: `x̄` is the noiseless trajectory `stochTraj A B 0 x₀ 0 u` (pathwise in `x(0)`); "attained
by" is: every input with `u(t) = K_t x̄(t)` along its own noiseless states is open-loop and has
expected cost `J_ol`; `P^nc` is `riccatiSeq` with `B = 0` (its recursion stated). -/
theorem openloop [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let Pnc := riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q)
      (fun _ => R) Qf N
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) = trace (X * P 0) + noise ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      IsOpenLoopInput N x₀ u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise) ∧
    Pnc N = Qf ∧ (∀ t < N, Pnc t = Q + Aᵀ * Pnc (t + 1) * A) ∧
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) =
      trace (X * Pnc 0) + noise :=
  LinearSystems.lqs_openloop_cost A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys

/-- `l23:ex:fourcosts` l23:ex:integrator from the known `x(0) = 1` (`X = 1`):
`J⋆ = 21/13 + 41/20 = 953/260 ≈ 3.665`; `A = 1` gives `E_t = tW = t/2`, noise cost
`q(E_1 + E_2) + q_fE_3 = ½ + 1 + 3/2 = 3`, `P_0^nc = q + q + q + q_f = 4`;
`J_ol = 21/13 + 3 = 60/13 ≈ 4.615`, `J_nc = 4 + 3 = 7`. The optimal open-loop sequence is
`u(0) = K_0 = -8/13`, `x̄(1) = 5/13`, `u(1) = -3/13`, `x̄(2) = 2/13`, `u(2) = -1/13`.
`J_pre = 61/26 ≈ 2.346`, and `2.346 ≤ 3.665 ≤ 4.615 ≤ 7`. The gaps: `7 - 4.615 = 2.385`,
`4.615 - 3.665 = 0.95 = 3 - 41/20`, `3.665 - 2.346 = 1.319`.
DECISION: `1 × 1` matrices; the costs are stated for every system with `W = ½` and the
deterministic `x(0) = 1`; the gaps are the exact differences, each `≈` its printed value
(`0.95` exact); `J_pre = 61/26` (from Exercise l23:prob:prescient) is stated; the closing remark
on the price of causality is not formalized. -/
theorem fourcosts_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let one : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P := riccatiSeq (fun _ => one) (fun _ => one) (fun _ => one) (fun _ => one) one 3
    let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => lqrGain one one one (P (t + 1))
    let E : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t =>
      ∑ j ∈ Finset.range t, one ^ j * !![1 / 2] * oneᵀ ^ j
    let Pnc := riccatiSeq (fun _ => one) (fun _ => (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => one)
      (fun _ => one) one 3
    (21 / 13 + 41 / 20 : ℝ) = 953 / 260 ∧ |(953 / 260 : ℝ) - 3.665| < 0.0005 ∧
    (∀ t : ℕ, E t = !![(t : ℝ) / 2]) ∧ (E 1 + E 2) 0 0 + (E 3) 0 0 = 1 / 2 + 1 + 3 / 2 ∧
    (1 / 2 + 1 + 3 / 2 : ℝ) = 3 ∧ Pnc 0 = !![1 + 1 + 1 + 1] ∧ (1 + 1 + 1 + 1 : ℝ) = 4 ∧
    (21 / 13 + 3 : ℝ) = 60 / 13 ∧ |(60 / 13 : ℝ) - 4.615| < 0.0005 ∧ (4 + 3 : ℝ) = 7 ∧
    K 0 = !![-8 / 13] ∧
    (∀ u : ℕ → Ω → Fin 1 → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj one one 0 (fun _ => ![1]) (fun _ _ => 0) u t ω) →
      ∀ ω, u 0 ω = ![-8 / 13] ∧
        stochTraj one one 0 (fun _ => ![1]) (fun _ _ => 0) u 1 ω = ![5 / 13] ∧
        u 1 ω = ![-3 / 13] ∧
        stochTraj one one 0 (fun _ => ![1]) (fun _ _ => 0) u 2 ω = ![2 / 13] ∧
        u 2 ω = ![-1 / 13]) ∧
    (∀ w : ℕ → Ω → Fin 1 → ℝ, IsLinStochSystem 3 !![1 / 2] ![1] 0 (fun _ => ![1]) w →
      lqsMinCost one one one one one 3 (fun _ => ![1]) w
          (IsNonanticipativeInput 0 3 (fun _ => ![1]) w) = 953 / 260 ∧
      lqsMinCost one one one one one 3 (fun _ => ![1]) w (IsOpenLoopInput 3 (fun _ => ![1])) =
        60 / 13 ∧
      stochCost one one one 0 3 (stochTraj one one 0 (fun _ => ![1]) w (fun _ _ => 0))
          (fun _ _ => 0) = 7 ∧
      lqsMinCost one one one one one 3 (fun _ => ![1]) w (IsPrescientInput 3 (fun _ => ![1]) w) =
        61 / 26) ∧
    |(61 / 26 : ℝ) - 2.346| < 0.0005 ∧
    (61 / 26 : ℝ) ≤ 953 / 260 ∧ (953 / 260 : ℝ) ≤ 60 / 13 ∧ (60 / 13 : ℝ) ≤ 7 ∧
    |(7 - 60 / 13 : ℝ) - 2.385| < 0.0005 ∧ (60 / 13 - 953 / 260 : ℝ) = 0.95 ∧
    (3 - 41 / 20 : ℝ) = 0.95 ∧ |(953 / 260 - 61 / 26 : ℝ) - 1.319| < 0.0005 := by
  intro one P K E Pnc
  have hPP := integrator_P
  have h3 : P 3 = !![1] := hPP.1
  have h2 : P 2 = !![3 / 2] := hPP.2.1
  have h1 : P 1 = !![8 / 5] := hPP.2.2.1
  have h0 : P 0 = !![21 / 13] := hPP.2.2.2
  have hK : ∀ t, K t = !![-(P (t + 1) 0 0 / (1 + P (t + 1) 0 0))] := fun t => by
    simp only [K, one]
    rw [eta_one_one (P (t + 1)), one_eq_one_one, lqrGain_one_one]
    refine one_one_congr ?_
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    field_simp
  have hK0 : K 0 = !![-8 / 13] := by
    rw [hK, h1]; exact one_one_congr (by norm_num)
  have hK1 : K 1 = !![-3 / 5] := by
    rw [hK, h2]; exact one_one_congr (by norm_num)
  have hK2 : K 2 = !![-1 / 2] := by
    rw [hK, h3]; exact one_one_congr (by norm_num)
  have hE : ∀ t : ℕ, E t = !![(t : ℝ) / 2] := fun t => by
    simp only [E, one, one_pow, transpose_one, Matrix.one_mul, Matrix.mul_one,
      Finset.sum_const, Finset.card_range]
    ext i j; fin_cases i; fin_cases j; simp; ring
  have hPnc : Pnc 0 = !![1 + 1 + 1 + 1] := by
    have e3 : Pnc 3 = !![1] := by simp only [Pnc, riccatiSeq_self]; exact one_eq_one_one
    have e2 : Pnc 2 = !![1 + 1] := by
      simp only [Pnc]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 2 < 3)]
      change riccatiStep 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (Pnc 3) = _
      rw [e3, fourcosts_nc_step]
    have e1 : Pnc 1 = !![1 + 1 + 1] := by
      simp only [Pnc]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 1 < 3)]
      change riccatiStep 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (Pnc 2) = _
      rw [e2, fourcosts_nc_step]; exact one_one_congr (by ring)
    simp only [Pnc]; rw [riccatiSeq_of_lt _ _ _ _ _ _ (by norm_num : 0 < 3)]
    change riccatiStep 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 (Pnc 1) = _
    rw [e1, fourcosts_nc_step]; exact one_one_congr (by ring)
  have hX : secondMomentMat (fun _ : Ω => (![1] : Fin 1 → ℝ)) = !![1] := by
    rw [secondMomentMat_const]; ext i j; fin_cases i; fin_cases j; simp
  have hnoise : (∑ t ∈ Finset.Ico 1 3, trace (one * E t)) + trace (one * E 3) = 3 := by
    simp only [one, Matrix.one_mul, hE]
    simp [Finset.sum_Ico_succ_top, trace]; norm_num
  refine ⟨by norm_num, by norm_num [abs_lt], hE, ?_, by norm_num, hPnc, by norm_num, by norm_num,
    by norm_num [abs_lt], by norm_num, hK0, fun u hu ω => ?_, fun w hsys => ?_,
    by norm_num [abs_lt], by norm_num, by norm_num, by norm_num, by norm_num [abs_lt],
    by norm_num, by norm_num, by norm_num [abs_lt]⟩
  · rw [hE, hE, hE]; simp
  · have hx0 : stochTraj one one 0 (fun _ => ![1]) (fun _ _ => 0) u 0 ω = ![1] := rfl
    have hx1 : stochTraj one one 0 (fun _ => ![1]) (fun _ _ => 0) u 1 ω = ![5 / 13] := by
      rw [stochTraj_succ one one _ _ _ (le_refl 0), hu 0 ω, hK0]
      simp only [one, Matrix.one_mulVec, add_zero]
      rw [hx0]
      ext i; fin_cases i; simp; norm_num
    have hu1 : u 1 ω = ![-3 / 13] := by
      rw [hu 1 ω, hx1, hK1]; ext i; fin_cases i; simp [mulVec, dotProduct]; norm_num
    have hx2 : stochTraj one one 0 (fun _ => ![1]) (fun _ _ => 0) u 2 ω = ![2 / 13] := by
      rw [stochTraj_succ one one _ _ _ (Nat.zero_le 1), hx1, hu1]
      ext i; fin_cases i; simp [one]; norm_num
    have hu0 : u 0 ω = ![-8 / 13] := by
      rw [hu 0 ω, hK0, hx0]
      ext i; fin_cases i; simp [mulVec, dotProduct]
    refine ⟨hu0, hx1, hu1, hx2, ?_⟩
    rw [hu 2 ω, hx2, hK2]; ext i; fin_cases i; simp [mulVec, dotProduct]; norm_num
  · have hQ : one.PosSemidef := PosSemidef.one
    have hR : one.PosDef := PosDef.one
    obtain ⟨-, -, -, -, hJ, hJ2, -⟩ := lqs_riccati_solution one one one one one hQ hQ hR 3
      !![1 / 2] ![1] 0 (fun _ => ![1]) w hsys
    obtain ⟨hol, -, -, -, hnc⟩ := lqs_openloop_cost one one one one one hQ hQ hR 3 !![1 / 2] ![1] 0
      (fun _ => ![1]) w hsys
    have htr : ∀ a b : ℝ, trace ((!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![b]) = a * b :=
      trace_one_one
    refine ⟨?_, ?_, ?_, fourcosts_prescient w hsys⟩
    · rw [hJ, hJ2, hX]
      change trace (!![1] * P 0) + ∑ t ∈ Finset.Icc 1 3, trace (!![1 / 2] * P t) = _
      rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2 + 1),
        Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1), Finset.Icc_self, Finset.sum_singleton,
        h0, h1, h2, h3, htr, htr, htr, htr]
      norm_num
    · rw [hol, hX]
      change trace (!![1] * P 0) + ((∑ t ∈ Finset.Ico 1 3, trace (one * E t)) +
        trace (one * E 3)) = _
      rw [hnoise, h0, htr]; norm_num
    · rw [hnc, hX]
      change trace (!![1] * Pnc 0) + ((∑ t ∈ Finset.Ico 1 3, trace (one * E t)) +
        trace (one * E 3)) = _
      rw [hnoise, hPnc, htr]; norm_num

end LinearSystemsBook.Ch23

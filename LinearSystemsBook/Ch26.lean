/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 26 (Linear Quadratic Gaussian Control)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with it are in the
library: `kfPredCov`, `kfFiltCov` (module `Estimation/KalmanFilter`) and `IsLQGAdmissible`,
`lqgPred`, `lqgFilt`, `IsStationaryLQGInput`, `lqgEstValue` (module `OptimalControl/LQG`). It also
uses Ch. 25's concepts (`IsGaussMarkov`, `gmOutput`, `condEst`, `condErrCov`, `kfGain`, `kfRic`,
`kfPred`, `kfFilt`, `IsStabilizingFilterARE`, `observerPred`), Ch. 24's Gaussian notions
(`IsGaussianVec`, `gaussianMeasurePSD`) and Ch. 23's (`stochTraj`, `stochCost`, `lqsMinCost`,
`avgCost`, `secondMomentMat`, `covMat`, `crossCovMat`, `HasFiniteSecondMoments`,
`IsNonanticipativeInput`) and Ch. 21's (`IsDARESolution`, `IsStabilizingDARESolution`).

Conventions:
- the probability space, random vectors, `E[·] = ∫ ω, ·`, "with probability one" (`∀ᵐ ω`) and
  independence (`IndepFun`, `iIndepFun`) are Ch. 23's; the model of l26:def:problem is Ch. 25's
  `IsGaussMarkov W V μ₀ Σ₀ x₀ w v` (infinite family, so it serves every horizon `N`), the states
  are `stochTraj A B 0 x₀ w u` and the outputs `gmOutput C x v`;
- Gaussian notions are Ch. 24's, as Ch. 25 uses them: `e ~ 𝒩(0, Σ)` with `Σ > 0` (the
  innovations, `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V > 0`) is `IsGaussianVec e 0 Σ`; a possibly singular
  law (the estimation errors, the corrections `ε(t)`) is `HasLaw · (gaussianMeasurePSD 0 Σ)`;
- a policy is an input process `u` with `IsLQGAdmissible A B C N x₀ w v u`; on the infinite
  horizon, `∀ N`;
- the expected cost is Ch. 23's `stochCost`; `J⋆_LQG` is Ch. 23's `lqsMinCost` over
  `IsLQGAdmissible` (a real `sInf`); the average cost is Ch. 23's `avgCost` (`EReal`);
- the Kalman filter run along the closed loop is `lqgPred` / `lqgFilt` (`x̂(t ∣ t-1)`,
  `x̂(t ∣ t)`); its covariances are `kfPredCov` / `kfFiltCov`, its matrices
  `M_t = kfGain C V (kfPredCov … t)`;
- the regulator is the approved Ch. 20 `riccatiSeq` / `lqrGain`, `K_t = lqrGain A B R P_{t+1}`;
- claims about the time-`t` quantities of a horizon-`N` problem are made for `t ≤ N` (inputs after
  `N - 1` are not constrained by the policy);
- `X ≤ Y` is `(Y - X).PosSemidef`; `≈` is half a unit in the last printed digit (`conv-approx`);
  a block matrix is `Matrix.fromBlocks` on `Fin n ⊕ Fin n`, moved to `Fin (n + n)` by
  `finSumFinEquiv` where a `Fin`-indexed notion (`IsSchur`, `covMat`) is needed.
-/

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

namespace LinearSystemsBook.Ch26

open LinearSystems

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

/-! ### 26.1 The LQG problem -/

/-- `l26:def:problem` For the Gauss–Markov model of l25:def:model on `{0, …, N}`, a policy is a
sequence of Borel control laws `u(t) = π_t(Y_t)`, `Y_t = (y(0), …, y(t))`, admissible if each
`u(t)` has finite second moments; for `Q, Q_f ≥ 0`, `R > 0` the expected cost is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_fx(N)]`, and `J⋆_LQG` is its minimum over
admissible policies.
DECISION: the model is `IsGaussMarkov` (Ch. 25); admissibility is the `IsLQGAdmissible`
(stated: its unfolding); `J` is Ch. 23's `stochCost`, `J⋆_LQG` Ch. 23's `lqsMinCost` over
`IsLQGAdmissible` (a real `sInf`; "the admissible policy that minimizes" is a name, existence is
l26:thm:separation). -/
theorem problem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u ↔
      ∃ π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
        ∀ t < N, HasFiniteSecondMoments (u t) ∧
          ∀ ω, u t ω = π t (fun j => C *ᵥ stochTraj A B 0 x₀ w u j ω + v j ω)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      sInf {J | ∃ u, IsLQGAdmissible A B C N x₀ w v u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
  LinearSystems.lqgProblem_spec A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm

/-- `l26:lem:feedback` (part: errors) Run the Kalman filter with the inputs actually applied. For
every `t`: `x̃(t ∣ t) = (I - M_tC)x̃(t ∣ t-1) - M_tv(t)`, `x̃(t+1 ∣ t) = Ax̃(t ∣ t) + w(t)`,
`e(t) = Cx̃(t ∣ t-1) + v(t)`, `x̃(0 ∣ -1) = x(0) - μ₀`; these are the same functions of the noises
as with `u ≡ 0`, whatever the policy; and the filter's covariances and matrices involve only
`(A, C, W, V, Σ₀)`.
DECISION: the identities hold for every sample `ω` (the filter is run pathwise, `lqgPred`,
`lqgFilt`); "for every `t`" is `t ≤ N` (`t < N` for `x̃(t+1 ∣ t)`); "same functions as with
`u ≡ 0`" is equality with the errors and innovations of the zero input; "involve only
`(A, C, W, V, Σ₀)`" is: the covariance component of Ch. 25's `kfPred` along the loop is
`kfPredCov A C W V Σ₀` and the matrices are `kfGain C V (kfPredCov … t)`. -/
theorem feedback_errors [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (kfPredCov A C W V S₀ t)
    let err : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin n → ℝ := fun u' t ω =>
      stochTraj A B 0 x₀ w u' t ω - lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω
    let errf : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin n → ℝ := fun u' t ω =>
      stochTraj A B 0 x₀ w u' t ω - lqgFilt A B C W V μ₀ S₀ x₀ w v u' t ω
    let inn : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → Fin p → ℝ := fun u' t ω =>
      gmOutput C (stochTraj A B 0 x₀ w u') v t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω
    (∀ t ≤ N, ∀ ω, errf u t ω = (1 - M t * C) *ᵥ err u t ω - M t *ᵥ v t ω) ∧
    (∀ t < N, ∀ ω, err u (t + 1) ω = A *ᵥ errf u t ω + w t ω) ∧
    (∀ t ≤ N, ∀ ω, inn u t ω = C *ᵥ err u t ω + v t ω) ∧
    (∀ ω, err u 0 ω = x₀ ω - μ₀) ∧
    (∀ t ≤ N, ∀ ω, err u t ω = err (fun _ _ => 0) t ω ∧ errf u t ω = errf (fun _ _ => 0) t ω ∧
      inn u t ω = inn (fun _ _ => 0) t ω) ∧
    (∀ t ω, (kfPred A B C W V (fun j => u j ω) μ₀ S₀
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).2 = kfPredCov A C W V S₀ t) :=
  LinearSystems.lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:lem:feedback` (part: information) `x̂(t ∣ t-1)` is a function of `Y_{t-1}`, `x̂(t ∣ t)` is
a function of `Y_t`, and `Y_t` and `(e(0), …, e(t))` are functions of each other.
DECISION: "a function of" is a Borel measurable function, with pointwise equality for every
sample; records are functions `Fin k → ℝᵖ`; `t ≤ N`. -/
theorem feedback_information [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω
    ∀ t ≤ N,
      (∃ f : (Fin t → Fin p → ℝ) → Fin n → ℝ, Measurable f ∧
        ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω = f (fun j => y j ω)) ∧
      (∃ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g ∧
        ∀ ω, lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω = g (fun j => y j ω)) ∧
      (∃ h : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable h ∧
        ∀ ω, (fun j : Fin (t + 1) => e j ω) = h (fun j => y j ω)) ∧
      (∃ k : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ), Measurable k ∧
        ∀ ω, (fun j : Fin (t + 1) => y j ω) = k (fun j => e j ω)) :=
  LinearSystems.lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:lem:feedback` (part: distributions) (iii) `e(0), e(1), …` are independent,
`e(t) ~ 𝒩(0, Σ_e(t))`, `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V`, and `e(t+1)` is independent of `Y_t`;
(iv) `x̃(t ∣ t) ~ 𝒩(0, Σ(t ∣ t))` and `x̃(t+1 ∣ t) ~ 𝒩(0, Σ(t+1 ∣ t))` are independent of `Y_t`;
(v) `x̂(t ∣ t) = E[x(t) ∣ Y_t]`, `x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]`, with error covariances
`Σ(t ∣ t)`, `Σ(t+1 ∣ t)`, the same for every admissible policy.
DECISION: on the horizon, `e(0), …, e(N)` (`Fin (N + 1)`), `t ≤ N` and `t < N` for the
`t + 1` quantities; conditional expectations are Ch. 25's `condEst` (a.e. equality), the error
covariances its `condErrCov`; "the same for every policy" is that they equal the policy-free
`kfFiltCov`, `kfPredCov`. -/
theorem feedback_distributions [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ xp t ω
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    iIndepFun (fun t : Fin (N + 1) => e t) ∧
    (∀ t ≤ N, IsGaussianVec (e t) 0 (C * kfPredCov A C W V S₀ t * Cᵀ + V)) ∧
    (∀ t < N, IndepFun (e (t + 1)) (Y t)) ∧
    (∀ t ≤ N, HasLaw (fun ω => x t ω - xf t ω) (gaussianMeasurePSD 0 (kfFiltCov A C W V S₀ t))
        volume ∧
      IndepFun (fun ω => x t ω - xf t ω) (Y t)) ∧
    (∀ t < N, HasLaw (fun ω => x (t + 1) ω - xp (t + 1) ω)
        (gaussianMeasurePSD 0 (kfPredCov A C W V S₀ (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - xp (t + 1) ω) (Y t)) ∧
    (∀ t ≤ N, xf t =ᵐ[volume] condEst x y t (t + 1) ∧
      condErrCov x y t (t + 1) = kfFiltCov A C W V S₀ t) ∧
    (∀ t < N, xp (t + 1) =ᵐ[volume] condEst x y (t + 1) (t + 1) ∧
      condErrCov x y (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1)) :=
  LinearSystems.lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:pro:cost` Under any admissible policy, for `t = 0, …, N`,
`E[x(t)ᵀQx(t)] = E[x̂(t ∣ t)ᵀQx̂(t ∣ t)] + Tr(QΣ(t ∣ t))`, likewise with `Q_f`; consequently
`J = E[∑_{t<N} (x̂(t ∣ t)ᵀQx̂(t ∣ t) + u(t)ᵀRu(t)) + x̂(N ∣ N)ᵀQ_fx̂(N ∣ N)]
  + ∑_{t<N} Tr(QΣ(t ∣ t)) + Tr(Q_fΣ(N ∣ N))`.
DECISION: under the weights of l26:def:problem. -/
theorem cost [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let x := stochTraj A B 0 x₀ w u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sf := kfFiltCov A C W V S₀
    (∀ t ≤ N, ∫ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) + trace (Q * Sf t)) ∧
    (∀ t ≤ N,
      ∫ ω, x t ω ⬝ᵥ (Qf *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (Qf *ᵥ xf t ω)) + trace (Qf * Sf t)) ∧
    stochCost Q R Qf 0 N x u =
      (∫ ω, ((∑ t ∈ Finset.range N, (xf t ω ⬝ᵥ (Q *ᵥ xf t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        xf N ω ⬝ᵥ (Qf *ᵥ xf N ω))) +
      (∑ t ∈ Finset.range N, trace (Q * Sf t)) + trace (Qf * Sf N) :=
  LinearSystems.lqg_cost_decomposition A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm u _hu

/-! ### 26.2 Dynamics of the estimate -/

/-- `l26:pro:estimate` Under any admissible policy, `x̂(0 ∣ 0) = μ₀ + ε(0)` and
`x̂(t+1 ∣ t+1) = Ax̂(t ∣ t) + Bu(t) + ε(t+1)`, `ε(t) = M_te(t)`. The `ε(t)` are independent,
`ε(t) ~ 𝒩(0, W̃_t)`, `W̃_t = M_tΣ_e(t)M_tᵀ = Σ(t ∣ t-1) - Σ(t ∣ t) ≥ 0`, and `ε(t+1)` is independent
of `Y_t`, hence of `x̂(j ∣ j)` and `u(j)` for all `j ≤ t`.
DECISION: on the horizon (`ε(0), …, ε(N)`; `t < N` for `t + 1`); the identities hold for every
sample. -/
theorem estimate [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : IsLQGAdmissible A B C N x₀ w v u) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
    let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
    let Sp := kfPredCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Se : ℕ → Matrix (Fin p) (Fin p) ℝ := fun t => C * Sp t * Cᵀ + V
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * Se t * (M t)ᵀ
    let ε : ℕ → Ω → Fin n → ℝ := fun t ω => M t *ᵥ (y t ω - C *ᵥ xp t ω)
    let Y : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y j ω
    (∀ ω, xf 0 ω = μ₀ + ε 0 ω) ∧
    (∀ t < N, ∀ ω, xf (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω + ε (t + 1) ω) ∧
    iIndepFun (fun t : Fin (N + 1) => ε t) ∧
    (∀ t ≤ N, HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume ∧
      Wt t = Sp t - kfFiltCov A C W V S₀ t ∧
      (Wt t).PosSemidef) ∧
    (∀ t < N, IndepFun (ε (t + 1)) (Y t) ∧
      ∀ j ≤ t, IndepFun (ε (t + 1)) (xf j) ∧ IndepFun (ε (t + 1)) (u j)) :=
  LinearSystems.lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm u _hu

/-- `l26:def:value` `𝒱_N(ẑ) = ẑᵀQ_fẑ + Tr(Q_fΣ(N ∣ N))` and, for `t = N-1, …, 0`,
`𝒱_t(ẑ) = ẑᵀQẑ + Tr(QΣ(t ∣ t)) + inf_v (vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))])`.
DECISION: the `lqgEstValue` (stated: its unfolding), with the filtered covariances `Σ_f`
and the corrections `ε` as arguments (l26:thm:dp instantiates them). -/
theorem value_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sf : ℕ → Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → Ω → Fin n → ℝ) (N : ℕ) :
    (∀ z, lqgEstValue A B Q R Qf Sf ε N N z = z ⬝ᵥ (Qf *ᵥ z) + trace (Qf * Sf N)) ∧
    ∀ t < N, ∀ z, lqgEstValue A B Q R Qf Sf ε N t z =
      z ⬝ᵥ (Q *ᵥ z) + trace (Q * Sf t) +
        ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) +
          ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v + ε (t + 1) ω)) :=
  LinearSystems.lqgEstValue_spec A B Q Qf R Sf ε N

/-- `l26:thm:dp` With `P_t`, `K_t`, `S_t = R + BᵀP_{t+1}B` of l20:thm:riccati,
`γ_N = Tr(Q_fΣ(N ∣ N))`,
`γ_t = γ_{t+1} + Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1})`: (i) `𝒱_t(ẑ) = ẑᵀP_tẑ + γ_t`, `t ≤ N`, and the
infimum is attained uniquely at `v = K_tẑ`; (ii) every admissible policy has
`J = E[𝒱_0(x̂(0 ∣ 0))] + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`, with
`E[𝒱_0(x̂(0 ∣ 0))] = Tr(P_0X̂_0) + γ_0`, `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ] = μ₀μ₀ᵀ + W̃_0`.
DECISION: `𝒱` is `lqgEstValue` with `Σ_f = kfFiltCov …` and corrections `ε` that are any random
vectors with `ε(t) ~ 𝒩(0, W̃_t)`, `t ≤ N` (only their laws enter); `γ_t` is written in closed form
`Tr(Q_fΣ(N ∣ N)) + ∑_{t ≤ j < N} (Tr(QΣ(j ∣ j)) + Tr(P_{j+1}W̃_{j+1}))` (the recursion's solution).
-/
theorem dp [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ε : ℕ → Ω → Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let 𝒱 := lqgEstValue A B Q R Qf Sf ε N
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v' =>
      v' ⬝ᵥ (R *ᵥ v') + ∫ ω, 𝒱 (t + 1) (A *ᵥ z + B *ᵥ v' + ε (t + 1) ω)
    (∀ t ≤ N, HasLaw (ε t) (gaussianMeasurePSD 0 (Wt t)) volume) →
    (∀ t ≤ N, ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t) ∧
    (∀ t < N, ∀ z, G t z (K t *ᵥ z) = ⨅ v', G t z v' ∧
      ∀ v', G t z v' = ⨅ v'', G t z v'' → v' = K t *ᵥ z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u →
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        (∫ ω, 𝒱 0 (xf 0 ω)) +
          ∫ ω, ∑ t ∈ Finset.range N,
            (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω)) ∧
      (∫ ω, 𝒱 0 (xf 0 ω)) = trace (P 0 * secondMomentMat (xf 0)) + γ 0 ∧
      secondMomentMat (xf 0) = vecMulVec μ₀ μ₀ + Wt 0) :=
  LinearSystems.lqgEstValue_riccati A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm ε

/-! ### 26.3 The separation theorem -/

/-- `l26:thm:separation` (i) `u(t) = K_tx̂(t ∣ t)` is optimal, and every optimal admissible policy
has `u(t) = K_tx̂(t ∣ t)` a.s. for each `t`; (ii)
`J⋆_LQG = Tr(P_0X̂_0) + γ_0 = μ₀ᵀP_0μ₀ + Tr(P_0W̃_0)
+ Tr(Q_fΣ(N ∣ N)) + ∑_{t<N} (Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1}))`; (iii) the gains come from the
backward Riccati recursion of `(A, B, Q, R, Q_f)` and the filter matrices from the forward one of
`(A, C, W, V, Σ₀)`; (iv) the optimal controller is `x̂(t ∣ t) = (I - M_tC)x̂(t ∣ t-1) + M_ty(t)`,
`u(t) = K_tx̂(t ∣ t)`, `x̂(t+1 ∣ t) = (A + BK_t)x̂(t ∣ t)` from `x̂(0 ∣ -1) = μ₀`, with direct
feedthrough `K_tM_t` from `y(t)` to `u(t)`.
DECISION: "the policy" is every input process with `u(t) = K_tx̂(t ∣ t)` for `t < N` along its own
closed loop (one exists, stated); "optimal" is admissible with `J = J⋆_LQG`; `X̂_0` is
`μ₀μ₀ᵀ + W̃_0` (l26:thm:dp); (iii) is stated as the defining equalities of `K_t` and `M_t` (their
data are visible in the statement; "completed before any output is observed" is that neither
depends on `y`); in (iv) the feedthrough is `u(t) = K_t(I - M_tC)x̂(t ∣ t-1) + K_tM_ty(t)`. -/
theorem separation [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin n) (Fin p) ℝ := fun t => kfGain C V (Sp t)
    let Wt : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => M t * (C * Sp t * Cᵀ + V) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (Qf * Sf N) +
      ∑ j ∈ Finset.Ico t N, (trace (Q * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v)
    let IsLQGCtrl : (ℕ → Ω → Fin m → ℝ) → Prop := fun u =>
      ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω
    (∃ u, IsLQGCtrl u) ∧
    (∀ u, IsLQGCtrl u → IsLQGAdmissible A B C N x₀ w v u ∧
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u, IsLQGAdmissible A B C N x₀ w v u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) ∧
    Jstar = trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 ∧
    trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 =
      μ₀ ⬝ᵥ (P 0 *ᵥ μ₀) + trace (P 0 * Wt 0) + trace (Qf * Sf N) +
        ∑ t ∈ Finset.range N, (trace (Q * Sf t) + trace (P (t + 1) * Wt (t + 1))) ∧
    (∀ t, K t = lqrGain A B R
        (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N (t + 1)) ∧
      M t = kfGain C V (kfPredCov A C W V S₀ t)) ∧
    (∀ u, IsLQGCtrl u →
      let y := gmOutput C (stochTraj A B 0 x₀ w u) v
      let xp := lqgPred A B C W V μ₀ S₀ x₀ w v u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      (∀ ω, xp 0 ω = μ₀) ∧
      ∀ t < N, ∀ ω, xf t ω = (1 - M t * C) *ᵥ xp t ω + M t *ᵥ y t ω ∧
        u t ω = K t *ᵥ xf t ω ∧ xp (t + 1) ω = (A + B * K t) *ᵥ xf t ω ∧
        u t ω = (K t * (1 - M t * C)) *ᵥ xp t ω + (K t * M t) *ᵥ y t ω) :=
  LinearSystems.lqg_separation A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `inv1`. -/
lemma inv1 (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  rw [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_fin_one]
  ext i j; fin_cases i; fin_cases j; simp [Ring.inverse_eq_inv']

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `eq11`. -/
lemma eq11 (M : Matrix (Fin 1) (Fin 1) ℝ) : M = !![M 0 0] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `riccatiStep_one`. -/
lemma riccatiStep_one (P : Matrix (Fin 1) (Fin 1) ℝ) :
    riccatiStep (n := 1) (m := 1) 1 1 1 1 P = !![1 + P 0 0 - P 0 0 * (1 + P 0 0)⁻¹ * P 0 0] := by
  have h : (1 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * P * 1) = !![1 + P 0 0] := by
    rw [eq11 (1 + _)]; simp
  unfold riccatiStep
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `lqrGain_one`. -/
lemma lqrGain_one (P : Matrix (Fin 1) (Fin 1) ℝ) :
    lqrGain (n := 1) (m := 1) 1 1 1 P = !![-((1 + P 0 0)⁻¹ * P 0 0)] := by
  have h : (1 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * P * 1) = !![1 + P 0 0] := by
    rw [eq11 (1 + _)]; simp
  unfold lqrGain
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMul, dotProduct]

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `kfGain_one`. -/
lemma kfGain_one (S : Matrix (Fin 1) (Fin 1) ℝ) :
    kfGain (n := 1) (p := 1) 1 1 S = !![S 0 0 * (S 0 0 + 1)⁻¹] := by
  have h : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * S * 1ᵀ + 1) = !![S 0 0 + 1] := by
    rw [eq11 (_ + 1)]; simp
  unfold kfGain
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `filt_one`. -/
lemma filt_one (S : Matrix (Fin 1) (Fin 1) ℝ) (h : S 0 0 + 1 ≠ 0) :
    S - kfGain (n := 1) (p := 1) 1 1 S * 1 * S = !![S 0 0 * (S 0 0 + 1)⁻¹] := by
  rw [kfGain_one]
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.vecMul, dotProduct]
  field_simp
  ring

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `kfPredCov_one_succ`. -/
lemma kfPredCov_one_succ (W S₀ : Matrix (Fin 1) (Fin 1) ℝ) (t : ℕ) :
    kfPredCov (n := 1) (p := 1) 1 1 W 1 S₀ (t + 1) =
      1 * (kfPredCov (n := 1) (p := 1) 1 1 W 1 S₀ t - kfGain (n := 1) (p := 1) 1 1
        (kfPredCov (n := 1) (p := 1) 1 1 W 1 S₀ t) * 1 *
        kfPredCov (n := 1) (p := 1) 1 1 W 1 S₀ t) * 1ᵀ + W := rfl

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Pq`. -/
noncomputable abbrev Pq :=
  riccatiSeq (n := 1) (m := 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 3

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Pq_step`. -/
lemma Pq_step (t : ℕ) (ht : t < 3) :
    Pq t = riccatiStep (n := 1) (m := 1) 1 1 1 1 (Pq (t + 1)) := by
  rw [Pq, riccatiSeq, ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Pq3`. -/
lemma Pq3 : Pq 3 = !![1] := by
  rw [Pq, riccatiSeq, ite_eq_right_of_eq_false _ _ (by simp), eq11 1]; simp

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Pq2`. -/
lemma Pq2 : Pq 2 = !![3/2] := by
  rw [Pq_step 2 (by norm_num), Pq3, riccatiStep_one]; norm_num

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Pq1`. -/
lemma Pq1 : Pq 1 = !![8/5] := by
  rw [Pq_step 1 (by norm_num), Pq2, riccatiStep_one]; norm_num

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Pq0`. -/
lemma Pq0 : Pq 0 = !![21/13] := by
  rw [Pq_step 0 (by norm_num), Pq1, riccatiStep_one]; norm_num

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Sq`. -/
noncomputable abbrev Sq := kfPredCov (n := 1) (p := 1) 1 1 !![1/2] 1 !![2]

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Sq_succ`. -/
lemma Sq_succ (t : ℕ) (h : Sq t 0 0 + 1 ≠ 0) :
    Sq (t + 1) = !![Sq t 0 0 * (Sq t 0 0 + 1)⁻¹ + 1/2] := by
  rw [Sq, kfPredCov_one_succ, ← Sq, filt_one _ h]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Sq0`. -/
lemma Sq0 : Sq 0 = !![2] := rfl

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Sq1`. -/
lemma Sq1 : Sq 1 = !![7/6] := by rw [Sq_succ 0 (by rw [Sq0]; norm_num), Sq0]; norm_num

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Sq2`. -/
lemma Sq2 : Sq 2 = !![27/26] := by rw [Sq_succ 1 (by rw [Sq1]; norm_num), Sq1]; norm_num

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Sq3`. -/
lemma Sq3 : Sq 3 = !![107/106] := by rw [Sq_succ 2 (by rw [Sq2]; norm_num), Sq2]; norm_num

/-- Helper (l26:ex:scalar, l26:ex:scalarcost): 1×1 computation `Fq`. -/
lemma Fq (t : ℕ) (h : Sq t 0 0 + 1 ≠ 0) :
    kfFiltCov (n := 1) (p := 1) 1 1 !![1/2] 1 !![2] t = !![Sq t 0 0 * (Sq t 0 0 + 1)⁻¹] :=
  filt_one _ h

/-- `l26:ex:scalar` `x(t+1) = x(t) + u(t) + w(t)`, `y(t) = x(t) + v(t)`, `q = r = q_f = 1`, `N = 3`,
`W = ½`, `V = 1`, `x(0) ~ 𝒩(0, 2)` (so `X = 2`). Regulator: `P_3 = 1`, `P_2 = 3/2`, `P_1 = 8/5`,
`P_0 = 21/13`, `K_2 = -½`, `K_1 = -3/5`, `K_0 = -8/13`, `S_t = 1 + P_{t+1}` (`2`, `5/2`, `13/5`),
`c_0 = 41/20`. Filter: `Σ(t ∣ t) = Σ(t ∣ t-1)/(Σ(t ∣ t-1) + 1)`, `Σ(t+1 ∣ t) = Σ(t ∣ t) + ½`,
`M_t = Σ(t ∣ t)`; from `2`: `2/3, 7/6, 7/13, 27/26, 27/53, 107/106, 107/213`; `W̃_t` =
`4/3, 49/78, 729/1378, 11449/22578`. The controller predicts `x̂(t+1 ∣ t) = (1 + K_t)x̂(t ∣ t)`.
`γ_3 = 107/213`, `γ_2 = 161/106`, `γ_1 = 7857/2756`, `γ_0 = 186967/41340`,
`J⋆_LQG = P_0W̃_0 + γ_0 = 276007/41340 ≈ 6.677`; full information `1373/260 ≈ 5.281`, about `1.40`
less.
DECISION: `1 × 1` matrices; the model is every `IsGaussMarkov ½ 1 0 2 x₀ w v` (so the claims about
`J⋆_LQG`, `X` and the controller are for all of them); "about `1.40`" is within half a unit of
the last digit; the remarks on Example l26:ex:scalarcost and on the pattern of the two recursions
are not formalized. -/
theorem scalar_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let one : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P := riccatiSeq (fun _ => one) (fun _ => one) (fun _ => one) (fun _ => one) one 3
    let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => lqrGain one one one (P (t + 1))
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => one + oneᵀ * P (t + 1) * one
    let c : ℝ := ∑ j ∈ Finset.Icc 1 3, trace (!![1 / 2] * P j)
    let Sp := kfPredCov one one !![1 / 2] one !![2]
    let Sf := kfFiltCov one one !![1 / 2] one !![2]
    let M : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => kfGain one one (Sp t)
    let Wt : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => M t * (one * Sp t * oneᵀ + one) * (M t)ᵀ
    let γ : ℕ → ℝ := fun t => trace (one * Sf 3) +
      ∑ j ∈ Finset.Ico t 3, (trace (one * Sf j) + trace (P (j + 1) * Wt (j + 1)))
    P 3 = !![1] ∧ P 2 = !![3 / 2] ∧ P 1 = !![8 / 5] ∧ P 0 = !![21 / 13] ∧
    K 2 = !![-1 / 2] ∧ K 1 = !![-3 / 5] ∧ K 0 = !![-8 / 13] ∧
    (∀ t < 3, S t = !![1 + P (t + 1) 0 0]) ∧ S 2 = !![2] ∧ S 1 = !![5 / 2] ∧ S 0 = !![13 / 5] ∧
    c = 41 / 20 ∧
    (∀ t, Sf t = !![Sp t 0 0 / (Sp t 0 0 + 1)] ∧ Sp (t + 1) = Sf t + !![1 / 2] ∧ M t = Sf t) ∧
    Sp 0 = !![2] ∧ Sf 0 = !![2 / 3] ∧ Sp 1 = !![7 / 6] ∧ Sf 1 = !![7 / 13] ∧
    Sp 2 = !![27 / 26] ∧ Sf 2 = !![27 / 53] ∧ Sp 3 = !![107 / 106] ∧ Sf 3 = !![107 / 213] ∧
    (∀ t ≤ 3, Wt t = Sp t - Sf t) ∧
    (2 - 2 / 3 : ℝ) = 4 / 3 ∧ Wt 0 = !![4 / 3] ∧
    (7 / 6 - 7 / 13 : ℝ) = 49 / 78 ∧ Wt 1 = !![49 / 78] ∧
    (27 / 26 - 27 / 53 : ℝ) = 729 / 1378 ∧ Wt 2 = !![729 / 1378] ∧
    (107 / 106 - 107 / 213 : ℝ) = 11449 / 22578 ∧ Wt 3 = !![11449 / 22578] ∧
    γ 3 = 107 / 213 ∧
    γ 2 = γ 3 + 27 / 53 + P 3 0 0 * Wt 3 0 0 ∧ γ 2 = 161 / 106 ∧
    γ 1 = γ 2 + 7 / 13 + P 2 0 0 * Wt 2 0 0 ∧ γ 1 = 7857 / 2756 ∧
    γ 0 = γ 1 + 2 / 3 + P 1 0 0 * Wt 1 0 0 ∧ γ 0 = 186967 / 41340 ∧
    (∀ (x₀ : Ω → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ),
      IsGaussMarkov !![1 / 2] one 0 !![2] x₀ w v →
      secondMomentMat x₀ = !![2] ∧
      lqsMinCost one one one one one 3 x₀ w (IsNonanticipativeInput 0 3 x₀ w) = 1373 / 260 ∧
      lqsMinCost one one one one one 3 x₀ w (IsLQGAdmissible one one one 3 x₀ w v) =
        P 0 0 0 * Wt 0 0 0 + γ 0 ∧
      ∀ u : ℕ → Ω → Fin 1 → ℝ,
        (∀ t < 3, ∀ ω, u t ω = K t *ᵥ lqgFilt one one one !![1 / 2] one 0 !![2] x₀ w v u t ω) →
        ∀ t < 3, ∀ ω,
          lqgFilt one one one !![1 / 2] one 0 !![2] x₀ w v u t ω =
            lqgPred one one one !![1 / 2] one 0 !![2] x₀ w v u t ω + Sf t *ᵥ
              (gmOutput one (stochTraj one one 0 x₀ w u) v t ω -
                lqgPred one one one !![1 / 2] one 0 !![2] x₀ w v u t ω) ∧
          lqgPred one one one !![1 / 2] one 0 !![2] x₀ w v u (t + 1) ω =
            (1 + K t) *ᵥ lqgFilt one one one !![1 / 2] one 0 !![2] x₀ w v u t ω) ∧
    (21 / 13 : ℝ) * (4 / 3) + 186967 / 41340 = 276007 / 41340 ∧
    |(276007 / 41340 : ℝ) - 6.677| < 0.0005 ∧ |(1373 / 260 : ℝ) - 5.281| < 0.0005 ∧
    |(276007 / 41340 : ℝ) - 1373 / 260 - 1.40| < 0.005 := by
  intro one P K S c Sp Sf M Wt γ
  have hP : ∀ k, P k = Pq k := fun _ => rfl
  have hSp : ∀ k, Sp k = Sq k := fun _ => rfl
  have hpos : ∀ t, 0 < Sq t 0 0 := by
    intro t
    induction t with
    | zero => rw [Sq0]; norm_num
    | succ t ih =>
      rw [Sq_succ t (by positivity)]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      positivity
  have hne : ∀ t, Sq t 0 0 + 1 ≠ 0 := fun t => by linarith [hpos t]
  have hSf : ∀ t, Sf t = !![Sq t 0 0 * (Sq t 0 0 + 1)⁻¹] := fun t => Fq t (hne t)
  have hM : ∀ t, M t = Sf t := fun t => by
    change kfGain (n := 1) (p := 1) 1 1 (Sq t) = _
    rw [kfGain_one, hSf]
  have hWt : ∀ t, Wt t = Sp t - Sf t := by
    intro t
    change kfGain (n := 1) (p := 1) 1 1 (Sq t) * (1 * Sq t * 1ᵀ + 1) *
      (kfGain (n := 1) (p := 1) 1 1 (Sq t))ᵀ = Sq t - Sf t
    have h1 : (1 * Sq t * 1ᵀ + 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![Sq t 0 0 + 1] := by
      rw [eq11 (_ + 1)]; simp
    rw [kfGain_one, h1, hSf]
    have h := hne t
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    field_simp
    ring
  have hK : ∀ t, K t = lqrGain (n := 1) (m := 1) 1 1 1 (Pq (t + 1)) := fun _ => rfl
  have hS : ∀ t, S t = !![1 + P (t + 1) 0 0] := by
    intro t
    change 1 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * P (t + 1) * 1 = _
    rw [eq11 (1 + _)]; simp
  have F0 : Sf 0 = !![2/3] := by rw [hSf, Sq0]; norm_num
  have F1 : Sf 1 = !![7/13] := by rw [hSf, Sq1]; norm_num
  have F2 : Sf 2 = !![27/53] := by rw [hSf, Sq2]; norm_num
  have F3 : Sf 3 = !![107/213] := by rw [hSf, Sq3]; norm_num
  have W0 : Wt 0 = !![4/3] := by
    rw [hWt, F0, hSp, Sq0]; ext i j; fin_cases i; fin_cases j; norm_num
  have W1 : Wt 1 = !![49/78] := by
    rw [hWt, F1, hSp, Sq1]; ext i j; fin_cases i; fin_cases j; norm_num
  have W2 : Wt 2 = !![729/1378] := by
    rw [hWt, F2, hSp, Sq2]; ext i j; fin_cases i; fin_cases j; norm_num
  have W3 : Wt 3 = !![11449/22578] := by
    rw [hWt, F3, hSp, Sq3]; ext i j; fin_cases i; fin_cases j; norm_num
  have g3 : γ 3 = 107 / 213 := by
    simp only [γ, Finset.Ico_self, Finset.sum_empty, add_zero, F3]
    norm_num [Matrix.trace_fin_one]
  have hγ : ∀ t < 3, γ t = γ (t + 1) + Sf t 0 0 + P (t + 1) 0 0 * Wt (t + 1) 0 0 := by
    intro t ht
    simp only [γ, one]
    rw [Finset.sum_eq_sum_Ico_succ_bot ht]
    simp only [Matrix.trace_fin_one, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_one]
    ring
  have g2 : γ 2 = γ 3 + 27 / 53 + P 3 0 0 * Wt 3 0 0 := by
    rw [hγ 2 (by norm_num), F2]; simp
  have g1 : γ 1 = γ 2 + 7 / 13 + P 2 0 0 * Wt 2 0 0 := by
    rw [hγ 1 (by norm_num), F1]; simp
  have g0 : γ 0 = γ 1 + 2 / 3 + P 1 0 0 * Wt 1 0 0 := by
    rw [hγ 0 (by norm_num), F0]; simp
  have v2 : γ 2 = 161 / 106 := by rw [g2, g3, W3, hP, Pq3]; norm_num
  have v1 : γ 1 = 7857 / 2756 := by rw [g1, v2, W2, hP, Pq2]; norm_num
  have v0 : γ 0 = 186967 / 41340 := by rw [g0, v1, W1, hP, Pq1]; norm_num
  have K0 : K 0 = !![-8/13] := by rw [hK, Pq1, lqrGain_one]; norm_num
  have K1 : K 1 = !![-3/5] := by rw [hK, Pq2, lqrGain_one]; norm_num
  have K2 : K 2 = !![-1/2] := by rw [hK, Pq3, lqrGain_one]; norm_num
  have S0 : S 0 = !![13/5] := by rw [hS, hP, Pq1]; norm_num
  have S1 : S 1 = !![5/2] := by rw [hS, hP, Pq2]; norm_num
  have S2 : S 2 = !![2] := by rw [hS, hP, Pq3]; norm_num
  refine ⟨Pq3, Pq2, Pq1, Pq0, K2, K1, K0, fun t _ => hS t, S2, S1, S0, ?_, ?_, Sq0, F0, Sq1, F1,
    Sq2, F2, Sq3, F3,
    fun t _ => hWt t, by norm_num, W0, by norm_num, W1, by norm_num, W2, by norm_num, W3, g3, g2,
    v2, g1, v1, g0, v0, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · change ∑ j ∈ Finset.Icc 1 3, trace (!![1 / 2] * Pq j) = 41 / 20
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    norm_num [Matrix.trace_fin_one, Matrix.mul_apply, Pq1, Pq2, Pq3]
  · intro t
    refine ⟨by rw [hSf, hSp, div_eq_mul_inv], ?_, hM t⟩
    rw [hSp, Sq_succ t (hne t), hSf]
    ext i j; fin_cases i; fin_cases j; simp
  · intro x₀ w v hgm
    have h3 := lqg_cost_three_terms one one one one one one Matrix.PosSemidef.one
      Matrix.PosSemidef.one Matrix.PosDef.one 3 !![1/2] one 0 !![2] x₀ w v hgm
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [secondMomentMat_of_isGaussMarkov hgm]
      ext i j; fin_cases i; fin_cases j; simp
    · rw [h3.2.2.1]
      change trace ((!![2] + vecMulVec 0 0) * P 0) + ∑ t ∈ Finset.Icc 1 3, trace (!![1/2] * P t) = _
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp only [hP, Pq0]
      norm_num [Matrix.trace_fin_one, Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, Pq1,
        Pq2, Pq3]
    · rw [h3.2.1]
      change trace ((!![2] + vecMulVec 0 0) * P 0) + ∑ t ∈ Finset.Icc 1 3, trace (!![1/2] * P t) +
        ∑ t ∈ Finset.range 3, trace ((K t)ᵀ * S t * K t * Sf t) = _
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, K0, K1, K2, S0, S1, S2, F0, F1, F2,
        W0, v0, hP, Pq0]
      norm_num [Matrix.trace_fin_one, Matrix.mul_apply, vecMulVec, Matrix.vecMul, dotProduct, Pq1,
        Pq2, Pq3]
    · intro u hu t ht ω
      have hk : ∀ j, (kfPred one one one !![1 / 2] one (fun j => u j ω) 0 !![2]
          (fun j => gmOutput one (stochTraj one one 0 x₀ w u) v j ω) j).2 = Sp j :=
        fun j => kfPred_snd_eq_kfPredCov _ _ _ _ _ _ _ _ _ j
      refine ⟨?_, ?_⟩
      · change _ + kfGain one one _ *ᵥ _ = _
        rw [hk]
        change _ + M t *ᵥ _ = _
        rw [hM, Matrix.one_mulVec]
        rfl
      · have hp : lqgPred one one one !![1 / 2] one 0 !![2] x₀ w v u (t + 1) ω =
            one *ᵥ lqgFilt one one one !![1 / 2] one 0 !![2] x₀ w v u t ω + one *ᵥ u t ω := rfl
        rw [hp, hu t ht ω]
        change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _ + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ _ = _
        rw [Matrix.one_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]

/-! ### 26.4 Three sources of cost -/

/-- `l26:thm:three` With `c_0 = ∑_{t=1}^N Tr(WP_t)` and `X = Σ₀ + μ₀μ₀ᵀ`, every admissible policy
has
`J = Tr(XP_0) + c_0 + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))
  + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`; consequently
`J⋆_LQG = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t) + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))`. The first two terms are
the full-information optimum `J⋆` of l23:thm:solution, and `K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t`.
DECISION: `J⋆` of l23:thm:solution is Ch. 23's `lqsMinCost` over `IsNonanticipativeInput 0 N x₀ w`
for the same `x₀`, `w`; the identity is for `t < N`; the under-braced names are not formalized. -/
theorem three [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let Sf := kfFiltCov A C W V S₀
    let c₀ : ℝ := ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    let X := S₀ + vecMulVec μ₀ μ₀
    let E : ℝ := ∑ t ∈ Finset.range N, trace ((K t)ᵀ * S t * K t * Sf t)
    (∀ u : ℕ → Ω → Fin m → ℝ, IsLQGAdmissible A B C N x₀ w v u →
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        trace (X * P 0) + c₀ + E +
          ∫ ω, ∑ t ∈ Finset.range N,
            (u t ω - K t *ᵥ xf t ω) ⬝ᵥ (S t *ᵥ (u t ω - K t *ᵥ xf t ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) = trace (X * P 0) + c₀ + E ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) = trace (X * P 0) + c₀ ∧
    ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t :=
  LinearSystems.lqg_cost_three_terms A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm

/-- `l26:ex:scalarcost` For l26:ex:scalar: `K_0²S_0 = (64/169)(13/5) = 64/65`,
`K_1²S_1 = (9/25)(5/2) =
9/10`, `K_2²S_2 = (1/4)·2 = ½`, checked by `1 + P_{t+1} - P_t`; the cost of not knowing the state is
`(64/65)(2/3) + (9/10)(7/13) + ½(27/53) = 128/195 + 63/130 + 27/106 = 2885/2067 ≈ 1.396`, and
`J⋆_LQG = 42/13 + 41/20 + 2885/2067 = 276007/41340`. The three contributions are `0.656`, `0.485`,
`0.255`, and `J⋆_LQG` splits as `3.231 + 2.050 + 1.396`.
DECISION: `1 × 1` matrices from the `riccatiSeq` / `lqrGain` and the `kfFiltCov`;
`J⋆_LQG` for every model of l26:ex:scalar; the explanations of the decrease and of which term a
better sensor changes are not formalized. -/
theorem scalarcost_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let one : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P := riccatiSeq (fun _ => one) (fun _ => one) (fun _ => one) (fun _ => one) one 3
    let K : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => lqrGain one one one (P (t + 1))
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => one + oneᵀ * P (t + 1) * one
    let Sf := kfFiltCov one one !![1 / 2] one !![2]
    (K 0)ᵀ * S 0 * K 0 = !![64 / 169 * (13 / 5)] ∧ (64 / 169 * (13 / 5) : ℝ) = 64 / 65 ∧
    (K 1)ᵀ * S 1 * K 1 = !![9 / 25 * (5 / 2)] ∧ (9 / 25 * (5 / 2) : ℝ) = 9 / 10 ∧
    (K 2)ᵀ * S 2 * K 2 = !![1 / 4 * 2] ∧ (1 / 4 * 2 : ℝ) = 1 / 2 ∧
    (1 + P 1 0 0 - P 0 0 0 = 64 / 65) ∧ (1 + (8 / 5 : ℝ) - 21 / 13 = 64 / 65) ∧
    (1 + P 2 0 0 - P 1 0 0 = 9 / 10) ∧ (1 + P 3 0 0 - P 2 0 0 = 1 / 2) ∧
    Sf 0 = !![2 / 3] ∧ Sf 1 = !![7 / 13] ∧ Sf 2 = !![27 / 53] ∧
    ∑ t ∈ Finset.range 3, trace ((K t)ᵀ * S t * K t * Sf t) =
      64 / 65 * (2 / 3) + 9 / 10 * (7 / 13) + 1 / 2 * (27 / 53) ∧
    (64 / 65 * (2 / 3) : ℝ) = 128 / 195 ∧ (9 / 10 * (7 / 13) : ℝ) = 63 / 130 ∧
    (1 / 2 * (27 / 53) : ℝ) = 27 / 106 ∧
    (128 / 195 + 63 / 130 + 27 / 106 : ℝ) = 2885 / 2067 ∧ |(2885 / 2067 : ℝ) - 1.396| < 0.0005 ∧
    (∀ (x₀ : Ω → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ),
      IsGaussMarkov !![1 / 2] one 0 !![2] x₀ w v →
      lqsMinCost one one one one one 3 x₀ w (IsLQGAdmissible one one one 3 x₀ w v) =
        42 / 13 + 41 / 20 + 2885 / 2067) ∧
    (42 / 13 + 41 / 20 + 2885 / 2067 : ℝ) = 276007 / 41340 ∧
    |(128 / 195 : ℝ) - 0.656| < 0.0005 ∧ |(63 / 130 : ℝ) - 0.485| < 0.0005 ∧
    |(27 / 106 : ℝ) - 0.255| < 0.0005 ∧
    |(42 / 13 : ℝ) - 3.231| < 0.0005 ∧ (41 / 20 : ℝ) = 2.050 := by
  intro one P K S Sf
  have hP : ∀ k, P k = Pq k := fun _ => rfl
  have hSf : ∀ k, Sf k = kfFiltCov (n := 1) (p := 1) 1 1 !![1/2] 1 !![2] k := fun _ => rfl
  have hK : ∀ t, K t = lqrGain (n := 1) (m := 1) 1 1 1 (Pq (t + 1)) := fun _ => rfl
  have hS : ∀ t, S t = 1 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * Pq (t + 1) * 1 := fun _ => rfl
  have F0 : Sf 0 = !![2/3] := by rw [hSf, Fq 0 (by rw [Sq0]; norm_num), Sq0]; norm_num
  have F1 : Sf 1 = !![7/13] := by rw [hSf, Fq 1 (by rw [Sq1]; norm_num), Sq1]; norm_num
  have F2 : Sf 2 = !![27/53] := by rw [hSf, Fq 2 (by rw [Sq2]; norm_num), Sq2]; norm_num
  have K0 : K 0 = !![-8/13] := by rw [hK, Pq1, lqrGain_one]; norm_num
  have K1 : K 1 = !![-3/5] := by rw [hK, Pq2, lqrGain_one]; norm_num
  have K2 : K 2 = !![-1/2] := by rw [hK, Pq3, lqrGain_one]; norm_num
  have S0 : S 0 = !![13/5] := by
    rw [hS, Pq1]; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  have S1 : S 1 = !![5/2] := by
    rw [hS, Pq2]; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  have S2 : S 2 = !![2] := by
    rw [hS, Pq3]; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  have hE : ∑ t ∈ Finset.range 3, trace ((K t)ᵀ * S t * K t * Sf t) =
      64 / 65 * (2 / 3) + 9 / 10 * (7 / 13) + 1 / 2 * (27 / 53) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, K0, K1, K2, S0, S1, S2, F0, F1, F2]
    norm_num [Matrix.trace_fin_one, Matrix.mul_apply]
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, ?_, F0, F1, F2,
    hE, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [K0, S0]; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · rw [K1, S1]; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · rw [K2, S2]; ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply]
  · rw [hP, hP, Pq1, Pq0]; norm_num
  · rw [hP, hP, Pq2, Pq1]; norm_num
  · rw [hP, hP, Pq3, Pq2]; norm_num
  · intro x₀ w v hgm
    have h3 := (three one one one one one one Matrix.PosSemidef.one Matrix.PosSemidef.one
      Matrix.PosDef.one 3 !![1/2] one 0 !![2] x₀ w v hgm).2.1
    rw [h3]
    change trace ((!![2] + vecMulVec 0 0) * P 0) + ∑ t ∈ Finset.Icc 1 3, trace (!![1/2] * P t) +
      ∑ t ∈ Finset.range 3, trace ((K t)ᵀ * S t * K t * Sf t) = _
    rw [hE, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [hP]
    norm_num [Matrix.trace_fin_one, Matrix.mul_apply, vecMulVec, Pq0, Pq1, Pq2, Pq3]

/-- Helper (l26:ex:doubleint): the transposes of the data. -/
lemma di2_T :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = !![1; 0] ∧
    (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = !![0; 1] ∧
    (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ = !![0, 1] ∧
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply]

/-- Helper (l26:ex:doubleint): `R + BᵀPB` for `B = (0, 1)ᵀ`, `R = 1`. -/
lemma di2_S (P : Matrix (Fin 2) (Fin 2) ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) + (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * P *
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = !![1 + P 1 1] := by
  rw [di2_T.2.2.1]
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Helper (l26:ex:doubleint): `CΣCᵀ + V` for `C = [1, 0]`, `V = 1`. -/
lemma di2_E (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * S * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![S 0 0 + 1] := by
  rw [di2_T.1]
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Helper (l26:ex:doubleint): `CΣCᵀ + V` for `C = [0, 1]`, `V = 1`. -/
lemma di2_E' (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) * S * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![S 1 1 + 1] := by
  rw [di2_T.2.1]
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `l26:ex:doubleint` The forward-Euler cart `A = [1, 1; 0, 1]`, `B = (0, 1)ᵀ`, `Q = Q_f = e₁e₁ᵀ`,
`R = 1`, `N = 2`, `W = e₂e₂ᵀ`, `C = [1, 0]`, `V = 1`, `x(0) ~ 𝒩((1, 0)ᵀ, I)` (`X = I + e₁e₁ᵀ`).
Regulator: `P_1 = [2, 1; 1, 1]`, `P_0 = ½[5, 4; 4, 6]`, `K_1 = 0`, `K_0 = -½[1, 2]`,
`S_0 = 1 + (P_1)₂₂ = 2`, `c_0 = 1`, full-information cost `Tr(XP_0) + c_0 = 11/2 + 5/2 + 1 = 9`.
Filter: `M_0 = (½, 0)ᵀ`, `Σ(0 ∣ 0) = diag(½, 1)`, `Σ(1 ∣ 0) = [3/2, 1; 1, 2]`, `M_1 = (3/5, 2/5)ᵀ`,
`Σ(1 ∣ 1) = [3/5, 2/5; 2/5, 8/5]`. Third term: `K_0ᵀS_0K_0 = ½[1, 2; 2, 4]`,
`Tr(K_0ᵀS_0K_0Σ(0 ∣ 0)) = ½(½ + 4) = 9/4`, zero at `t = 1` whatever `Σ(1 ∣ 1)`;
`J⋆_LQG = 9 + 9/4 = 45/4`. The weight has rank one with range spanned by `(1, 2)ᵀ`; of the `9/4`,
`¼` comes from the position error of variance `½` (halved by the sensor) and `2` from the velocity
error of variance `1` (not reduced). With a velocity sensor `C = [0, 1]` the third term is `3/2`.
DECISION: the model is every `IsGaussMarkov W 1 (1, 0) I x₀ w v`; "halved" / "cannot reduce" are
`Σ(0 ∣ 0)₁₁ = ½(Σ₀)₁₁`, `Σ(0 ∣ 0)₂₂ = (Σ₀)₂₂`; "range spanned by" is the range of the linear map;
the closing design remark is not formalized. -/
theorem doubleint_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let μ₀ : Fin 2 → ℝ := ![1, 0]
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2
    let K : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let c₀ : ℝ := ∑ t ∈ Finset.Icc 1 2, trace (W * P t)
    let X := S₀ + vecMulVec μ₀ μ₀
    let Sp := kfPredCov A C W V S₀
    let Sf := kfFiltCov A C W V S₀
    let M : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun t => kfGain C V (Sp t)
    let G := (K 0)ᵀ * S 0 * K 0
    X = 1 + vecMulVec ![1, 0] ![1, 0] ∧
    P 1 = !![2, 1; 1, 1] ∧ P 0 = (1 / 2 : ℝ) • !![5, 4; 4, 6] ∧ K 1 = !![0, 0] ∧
    K 0 = -(1 / 2 : ℝ) • !![1, 2] ∧ S 0 = !![1 + P 1 1 1] ∧ S 0 = !![2] ∧ c₀ = 1 ∧
    trace (P 0) = 11 / 2 ∧ P 0 0 0 = 5 / 2 ∧ trace (X * P 0) = trace (P 0) + P 0 0 0 ∧
    trace (X * P 0) + c₀ = 11 / 2 + 5 / 2 + 1 ∧ (11 / 2 + 5 / 2 + 1 : ℝ) = 9 ∧
    M 0 = !![1 / 2; 0] ∧ Sf 0 = !![1 / 2, 0; 0, 1] ∧ Sp 1 = !![3 / 2, 1; 1, 2] ∧
    M 1 = !![3 / 5; 2 / 5] ∧ Sf 1 = !![3 / 5, 2 / 5; 2 / 5, 8 / 5] ∧
    G = (1 / 2 : ℝ) • !![1, 2; 2, 4] ∧ trace (G * Sf 0) = 1 / 2 * (1 / 2 + 4) ∧
    (1 / 2 * (1 / 2 + 4) : ℝ) = 9 / 4 ∧
    (∀ T : Matrix (Fin 2) (Fin 2) ℝ, trace ((K 1)ᵀ * S 1 * K 1 * T) = 0) ∧
    (∀ (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ),
      IsGaussMarkov W V μ₀ S₀ x₀ w v →
      lqsMinCost A B Q R Q 2 x₀ w (IsNonanticipativeInput 0 2 x₀ w) = 9 ∧
      lqsMinCost A B Q R Q 2 x₀ w (IsLQGAdmissible A B C 2 x₀ w v) = 9 + 9 / 4) ∧
    (9 + 9 / 4 : ℝ) = 45 / 4 ∧
    G.rank = 1 ∧ LinearMap.range G.mulVecLin = Submodule.span ℝ {![1, 2]} ∧
    (1 / 2 * 1 * (1 / 2) : ℝ) = 1 / 4 ∧ (1 / 2 * 4 * 1 : ℝ) = 2 ∧ (1 / 4 + 2 : ℝ) = 9 / 4 ∧
    Sf 0 0 0 = 1 / 2 * S₀ 0 0 ∧ Sf 0 1 1 = S₀ 1 1 ∧
    ∑ t ∈ Finset.range 2, trace ((K t)ᵀ * S t * K t * kfFiltCov A !![0, 1] W V S₀ t) =
      3 / 2 := by
  intro A B Q R W C V μ₀ S₀ P K S c₀ X Sp Sf M G
  obtain ⟨hCt, hC't, hBt, hAt⟩ := di2_T
  have h12 : (!![1, 2] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = !![1; 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  have h00t : (!![0, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  have hP2 : P 2 = Q := by
    change riccatiSeq _ _ _ _ _ _ _ = _
    rw [riccatiSeq, ite_eq_right_of_eq_false _ _ (by simp)]
  have hstep : ∀ t < 2, P t = riccatiStep A B Q R (P (t + 1)) := fun t ht => by
    change riccatiSeq _ _ _ _ _ _ _ = _
    rw [riccatiSeq, ite_eq_left_of_eq_true _ _ (eq_true ht)]
  have hP1 : P 1 = !![2, 1; 1, 1] := by
    rw [hstep 1 (by norm_num), hP2]
    unfold riccatiStep
    rw [di2_S, inv1, hAt, hBt]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hP0 : P 0 = (1 / 2 : ℝ) • !![5, 4; 4, 6] := by
    rw [hstep 0 (by norm_num), hP1]
    unfold riccatiStep
    rw [di2_S, inv1, hAt, hBt]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : ∀ t, S t = !![1 + P (t + 1) 1 1] := fun t => di2_S _
  have hK : ∀ t, K t = -(!![(1 + P (t + 1) 1 1)⁻¹] * Bᵀ * P (t + 1) * A) := fun t => by
    change -((R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A) = _
    rw [show R + Bᵀ * P (t + 1) * B = _ from di2_S _, inv1]
  have hK1 : K 1 = !![0, 0] := by
    rw [hK, hP2, hBt]
    ext i j; fin_cases i; fin_cases j <;>
      norm_num [A, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hK0 : K 0 = -(1 / 2 : ℝ) • !![1, 2] := by
    rw [hK, hP1, hBt]
    ext i j; fin_cases i; fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hS0 : S 0 = !![2] := by rw [hS, hP1]; norm_num
  have hG : G = (1 / 2 : ℝ) • !![1, 2; 2, 4] := by
    change (K 0)ᵀ * S 0 * K 0 = _
    rw [hK0, hS0, Matrix.transpose_smul, h12]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hgain : ∀ T : Matrix (Fin 2) (Fin 2) ℝ, kfGain C V T = !![T 0 0 * (T 0 0 + 1)⁻¹;
      T 1 0 * (T 0 0 + 1)⁻¹] := fun T => by
    unfold kfGain
    rw [show C * T * Cᵀ + V = _ from di2_E T, inv1, hCt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hSp0 : Sp 0 = 1 := rfl
  have hSf : ∀ t, Sf t = Sp t - M t * C * Sp t := fun _ => rfl
  have hSp1 : Sp 1 = A * Sf 0 * Aᵀ + W := rfl
  have hM0 : M 0 = !![1 / 2; 0] := by
    change kfGain C V (Sp 0) = _
    rw [hgain, hSp0]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hSf0 : Sf 0 = !![1 / 2, 0; 0, 1] := by
    rw [hSf, hM0, hSp0]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hSp1' : Sp 1 = !![3 / 2, 1; 1, 2] := by
    rw [hSp1, hSf0, hAt]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hM1 : M 1 = !![3 / 5; 2 / 5] := by
    change kfGain C V (Sp 1) = _
    rw [hgain, hSp1']; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hSf1 : Sf 1 = !![3 / 5, 2 / 5; 2 / 5, 8 / 5] := by
    rw [hSf, hM1, hSp1']
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : X = 1 + vecMulVec ![1, 0] ![1, 0] := rfl
  have htrX : trace (X * P 0) = trace (P 0) + P 0 0 0 := by
    rw [hX, hP0]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec]
    ring
  have htr : trace (P 0) = 11 / 2 := by rw [hP0]; simp [Matrix.trace_fin_two]; norm_num
  have h00 : P 0 0 0 = 5 / 2 := by rw [hP0]; simp; norm_num
  have hc : c₀ = 1 := by
    change ∑ t ∈ Finset.Icc 1 2, trace (W * P t) = 1
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num), hP1, hP2]
    simp [W, Q, Matrix.trace_fin_two]
  have hK1z : ∀ T : Matrix (Fin 2) (Fin 2) ℝ, trace ((K 1)ᵀ * S 1 * K 1 * T) = 0 := fun T => by
    rw [hK1, h00t]; simp
  have hGtr : trace (G * Sf 0) = 1 / 2 * (1 / 2 + 4) := by
    rw [hG, hSf0]
    simp [Matrix.trace_fin_two]
    norm_num
  have hrange : LinearMap.range G.mulVecLin = Submodule.span ℝ {![1, 2]} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(x 0 + 2 * x 1) / 2, ?_⟩
      ext i; fin_cases i <;>
        simp [hG, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -mul_eq_mul_right_iff,
          -mul_eq_mul_left_iff] <;> ring
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨![2, 0], ?_⟩
      ext i; fin_cases i <;> simp [hG, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hX, hP1, hP0, hK1, hK0, hS 0, hS0, hc, htr, h00, htrX,
    by rw [htrX, htr, h00, hc], by norm_num, hM0, hSf0, hSp1', hM1, hSf1, hG, hGtr, by norm_num,
    hK1z, ?_, by norm_num, ?_, hrange, by norm_num, by norm_num, by norm_num,
    by rw [hSf0]; simp [S₀], by rw [hSf0]; simp [S₀], ?_⟩
  · intro x₀ w v hgm
    have hQ : Q.PosSemidef := by
      have : Q = Matrix.diagonal ![1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
      rw [this, Matrix.posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
    have h3 := three A B C Q Q R hQ hQ Matrix.PosDef.one 2 W V μ₀ S₀ x₀ w v hgm
    refine ⟨?_, ?_⟩
    · rw [h3.2.2.1]
      change trace (X * P 0) + c₀ = _
      rw [htrX, htr, h00, hc]; norm_num
    rw [h3.2.1]
    change trace (X * P 0) + c₀ + ∑ t ∈ Finset.range 2, trace ((K t)ᵀ * S t * K t * Sf t) = _
    rw [Finset.sum_range_succ, Finset.sum_range_one, hK1z, htrX, htr, h00, hc]
    rw [show (K 0)ᵀ * S 0 * K 0 = G from rfl, hGtr]; norm_num
  · change Module.finrank ℝ (LinearMap.range G.mulVecLin) = 1
    rw [hrange]
    exact finrank_span_singleton (fun h => by simpa using congrFun h 0)
  · have hSf' : kfFiltCov A !![0, 1] W V S₀ 0 = !![1, 0; 0, 1 / 2] := by
      change S₀ - kfGain !![0, 1] V S₀ * !![0, 1] * S₀ = _
      unfold kfGain
      rw [show (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) * S₀ * (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ +
        V = _ from di2_E' S₀, inv1, hC't]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [S₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_one, hK1z, hSf']
    change trace (G * _) + 0 = _
    rw [hG]
    simp [Matrix.trace_fin_two]
    norm_num

/-- `l26:pro:perstep` Let `P` solve the DARE for `(A, B, Q, R)` with `A_K = A + BK` Schur,
`K = -(R + BᵀPB)⁻¹BᵀPA`, `S = R + BᵀPB`; let `Σ̂` be the stabilizing solution of the filter ARE,
`Σ_e = CΣ̂Cᵀ + V`, `M = Σ̂CᵀΣ_e⁻¹`, `Σ̂_f = Σ̂ - MCΣ̂`, `W̃ = Σ̂ - Σ̂_f = MΣ_eMᵀ`; and let `Ξ` be
the
unique solution of `Ξ = A_KΞA_Kᵀ + W̃`. Then
`Tr((Q + KᵀRK)Ξ) + Tr(QΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f) = Tr(WP) + Tr(KᵀSKΣ̂_f)`.
DECISION: the weights and noise covariances of l26:def:problem (`Q ≥ 0`, `R > 0`, `W ≥ 0`, `V > 0`);
the DARE is Ch. 21's `IsDARESolution`, `K = lqrGain A B R P`; the filter ARE is Ch. 25's
`IsStabilizingFilterARE`, `M = kfGain C V Σ̂`; "`W̃ = MΣ_eMᵀ`" and "the unique solution" are stated
claims. -/
theorem perstep {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (_hW : W.PosSemidef) (_hV : V.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsDARESolution A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let AK := A + B * K
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    Wt = M * (C * Sh * Cᵀ + V) * Mᵀ ∧
    (∃! Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt) ∧
    ∀ Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt →
      trace ((Q + Kᵀ * R * K) * Ξ) + trace (Q * Shf) = trace (P * Wt) + trace (Q * Shf) ∧
      trace (P * Wt) + trace (Q * Shf) = trace (W * P) + trace (Kᵀ * S * K * Shf) :=
  LinearSystems.lqg_stationary_perstep A B C Q R W V _hQ _hR _hW _hV P _hP _hPs Sh _hSh

/-! ### 26.5 The stationary LQG controller -/

omit [MeasureSpace Ω] in
/-- `l26:def:stationary` With `P` the stabilizing DARE solution, `K = -(R + BᵀPB)⁻¹BᵀPA`, and `Σ̂`
the stabilizing filter-ARE solution, `M = Σ̂CᵀΣ_e⁻¹`, the stationary LQG controller is
`x̂(t ∣ t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))`, `u(t) = Kx̂(t ∣ t)`,
`x̂(t+1 ∣ t) = Ax̂(t ∣ t) + Bu(t)` from an arbitrary `x̂(0 ∣ -1)`; its closed loop is its
interconnection with the plant.
DECISION: the `IsStationaryLQGInput` (stated: it holds iff some controller-state sequence
from `ξ = x̂(0 ∣ -1)` obeys the three equations along the closed loop); the closed loop is a name.
-/
theorem stationary_spec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsStabilizingDARESolution A B Q R P) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (_hSh : IsStabilizingFilterARE A C W V Sh) (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    IsStationaryLQGInput A B C K M ξ x₀ w v u ↔
      ∃ xh : ℕ → Ω → Fin n → ℝ, (∀ ω, xh 0 ω = ξ) ∧
        ∀ t ω, u t ω = K *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) ∧
          xh (t + 1) ω = A *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) + B *ᵥ u t ω :=
  LinearSystems.isStationaryLQGInput_spec A B C Q R W V P _hP Sh _hSh ξ x₀ w v u

/-- `l26:pro:closedloop` With `x̂_f(t) = x̂(t ∣ t)`, `x̃_f(t) = x(t) - x̂(t ∣ t)`:
`x = x̂_f + x̃_f`,
`u = Kx̂_f`, and
`(x̂_f, x̃_f)(t+1) = [A + BK, MCA; 0, (I - MC)A](x̂_f, x̃_f)(t) + G_cl(w(t), v(t+1))`,
`G_cl = [MC, M; I - MC, -M]`; the noise `(w(t), v(t+1))` has covariance `diag(W, V)`, is
independent of the closed-loop state at `t`, and independent across `t`. The closed-loop matrix
has spectrum `σ(A + BK) ∪ σ((I - MC)A) = σ(A + BK) ∪ σ(A - LC)`, `L = AM`, with multiplicity. If
`(A, B)` is stabilizable, `(A, C_Q)` detectable (`Q = C_QᵀC_Q`), `(A, C)` detectable and `(A, G)`
stabilizable (`W = GGᵀ`), the closed-loop matrix is Schur, and the closed-loop covariance converges,
from every initial condition and covariance, to the unique solution of the closed-loop Stein
equation.
DECISION: under l26:def:stationary's hypotheses and the model `IsGaussMarkov`; `x̂(t ∣ t)` is the
controller's correction of Ch. 25's `observerPred` with `L = AM`; block matrices are `fromBlocks`
on `Fin n ⊕ Fin n`, stacked vectors `Sum.elim`; "covariance `diag(W, V)`" is `cov w(t) = W`,
`cov v(t+1) = V`, cross-covariance `0`; "spectrum with multiplicity" is the factorization of the
characteristic polynomial; Schur and the covariance use the matrix moved to `Fin (n + n)` by
`finSumFinEquiv`; "every initial condition and covariance" is every `ξ` and every prior
`(μ₀, Σ₀)` of the model (both are arguments). -/
theorem closedloop [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    let x := stochTraj A B 0 x₀ w u
    let y := gmOutput C x v
    let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => y j ω) t
    let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
    let ef : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - xf t ω
    let Acl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
    let Gcl : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin p) ℝ := fromBlocks (M * C) M (1 - M * C) (-M)
    let Dn : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ := fromBlocks W 0 0 V
    let e := finSumFinEquiv (m := n) (n := n)
    IsStationaryLQGInput A B C K M ξ x₀ w v u →
    (∀ t ω, x t ω = xf t ω + ef t ω ∧ u t ω = K *ᵥ xf t ω ∧
      Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
        Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω)) ∧
    (∀ t, covMat (w t) = W ∧ covMat (v (t + 1)) = V ∧ crossCovMat (w t) (v (t + 1)) = 0 ∧
      IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω))) ∧
    iIndepFun (fun t ω => (w t ω, v (t + 1) ω)) ∧
    Acl.charpoly = (A + B * K).charpoly * ((1 - M * C) * A).charpoly ∧
    ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly ∧
    ∀ (CQ : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin n) (Fin n) ℝ),
      Q = CQᵀ * CQ → W = G * Gᵀ → IsStabilizableDT A B → IsDetectableDT A CQ →
      IsDetectableDT A C → IsStabilizableDT A G →
      IsSchur (reindex e e Acl) ∧
      ∃! Ξ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * Dn * Gclᵀ ∧
        Tendsto (fun t => covMat (fun ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm)) atTop
          (𝓝 (reindex e e Ξ)) :=
  LinearSystems.lqg_stationary_closedloop A B C Q R _hQ _hR W V P _hP Sh _hSh μ₀ S₀ x₀ w v _hgm ξ u

/-- `l26:thm:average` Under l26:pro:closedloop's hypotheses, with `P`, `K`, `S = R + BᵀPB`, `Σ̂`,
`M`,
`Σ̂_f` as in l26:pro:perstep and `J_av` the average cost of l23:def:average over admissible policies
`u(t) = π_t(Y_t)`, `t ≥ 0`: (i) every admissible policy has `J_av ≥ Tr(WP) + Tr(KᵀSKΣ̂_f)`; (ii) the
stationary LQG controller, from any `x̂(0 ∣ -1)` and any prior, has `J_av = Tr(WP) + Tr(KᵀSKΣ̂_f)`
and its running average converges; (iii) `J⋆_av = Tr(WP) + Tr(KᵀSKΣ̂_f) = Tr(PW̃) + Tr(QΣ̂_f)`,
independent of the prior, and the optimal controller depends on neither `μ₀` nor `Σ₀`.
DECISION: admissible on the infinite horizon is `∀ N, IsLQGAdmissible …`; the stationary
controller is `IsStationaryLQGInput` (stated also to be admissible); `J⋆_av` is the `sInf` of
`avgCost` over admissible policies; "independent of the prior" and "depends on neither" are the
form of the statement (the value, `K` and `M` do not involve `μ₀`, `Σ₀`, which are arguments). -/
theorem average [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (CQ G : Matrix (Fin n) (Fin n) ℝ) (_hQC : Q = CQᵀ * CQ) (_hWG : W = G * Gᵀ)
    (_hAB : IsStabilizableDT A B) (_hACQ : IsDetectableDT A CQ) (_hAC : IsDetectableDT A C)
    (_hAG : IsStabilizableDT A G)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    let Jav : ℝ := trace (W * P) + trace (Kᵀ * S * K * Shf)
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) →
      (Jav : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav)) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = (Jav : EReal) ∧
    Jav = trace (P * Wt) + trace (Q * Shf) :=
  LinearSystems.lqg_average_cost_optimal A B C Q R _hQ _hR W V CQ G _hQC _hWG _hAB _hACQ _hAC _hAG P
    _hP Sh _hSh μ₀ S₀ x₀ w v _hgm

/-- Helper (l26:ex:scalarss): `tr11`. -/
lemma tr11 (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![a] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (l26:ex:scalarss): `one11`. -/
lemma one11 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![1] := by rw [eq11 1]; simp

/-- Helper (l26:ex:scalarss): `lqrGain_R`. -/
lemma lqrGain_R (r p : ℝ) :
    lqrGain (n := 1) (m := 1) 1 1 !![r] !![p] = !![-((r + p)⁻¹ * p)] := by
  have h : (!![r] + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * !![p] * 1) = !![r + p] := by
    rw [eq11 (_ + _)]; simp
  unfold lqrGain
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l26:ex:scalarss): `riccatiStep_R`. -/
lemma riccatiStep_R (r p : ℝ) :
    riccatiStep (n := 1) (m := 1) 1 1 1 !![r] !![p] = !![1 + p - p * (r + p)⁻¹ * p] := by
  have h : (!![r] + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * !![p] * 1) = !![r + p] := by
    rw [eq11 (_ + _)]; simp
  unfold riccatiStep
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l26:ex:scalarss): `kfGain_V`. -/
lemma kfGain_V (V s : ℝ) :
    kfGain (n := 1) (p := 1) 1 !![V] !![s] = !![s * (s + V)⁻¹] := by
  have h : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * !![s] * 1ᵀ + !![V]) = !![s + V] := by
    rw [eq11 (_ + _)]; simp
  unfold kfGain
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l26:ex:scalarss): `kfRic_V`. -/
lemma kfRic_V (w V s : ℝ) :
    kfRic (n := 1) (p := 1) 1 1 !![w] !![V] !![s] = !![s + w - s * (s + V)⁻¹ * s] := by
  have h : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * !![s] * 1ᵀ + !![V]) = !![s + V] := by
    rw [eq11 (_ + _)]; simp
  unfold kfRic
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l26:ex:scalarss): `kfRic_one`. -/
lemma kfRic_one (w s : ℝ) :
    kfRic (n := 1) (p := 1) 1 1 !![w] 1 !![s] = !![s + w - s * (s + 1)⁻¹ * s] := by
  have h : ((1 : Matrix (Fin 1) (Fin 1) ℝ) * !![s] * 1ᵀ + 1) = !![s + 1] := by
    rw [eq11 (_ + 1)]; simp
  unfold kfRic
  rw [h, inv1]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (l26:ex:scalarss): `spec11`. -/
lemma spec11 (a : ℝ) : spectrum ℂ (toℂ !![a]) = {(a : ℂ)} := by
  have : toℂ !![a] = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (a : ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [toℂ, Matrix.algebraMap_eq_diagonal]
  rw [this, spectrum.scalar_eq]

/-- Helper (l26:ex:scalarss): `posDef11`. -/
lemma posDef11 (a : ℝ) (h : 0 < a) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  have : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) = a • 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [this]; exact Matrix.PosDef.one.smul h

/-- Helper (l26:ex:scalarss): `spec_tri`. -/
lemma spec_tri (a b d : ℝ) : spectrum ℂ (toℂ !![a, b; 0, d]) = {(a : ℂ), (d : ℂ)} := by
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two]
  simp [toℂ, Matrix.algebraMap_eq_diagonal, sub_eq_zero]

/-- Helper (l26:ex:scalarss): `scalarss_g31`. -/
lemma scalarss_g31 (r q : ℝ) (_hr : 0 < r)
    (h : IsStabilizingDARESolution (n := 1) (m := 1) 1 1 1 !![r] !![q]) :
    (lqrGain (n := 1) (m := 1) 1 1 !![r] !![q])ᵀ * (!![r] + 1ᵀ * !![q] * 1) *
      lqrGain (n := 1) (m := 1) 1 1 !![r] !![q] = 1 := by
  revert r q
  rintro r q hr ⟨⟨-, hS, hric⟩, -⟩
  have hSe : (!![r] + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * !![q] * (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      !![r + q] := by
    rw [eq11 (_ + _)]; simp
  rw [hSe] at hS
  have hpos : 0 < r + q := by simpa using hS.diag_pos (i := 0)
  have hq : q * (r + q)⁻¹ * q = 1 := by
    have h := congrFun (congrFun (show !![q] = riccatiStep (n := 1) (m := 1) 1 1 1 !![r] !![q]
      from hric) 0) 0
    rw [riccatiStep_R] at h; simp at h; linarith
  change (lqrGain (n := 1) (m := 1) 1 1 !![r] !![q])ᵀ * (!![r] + 1ᵀ * !![q] * 1) *
    lqrGain (n := 1) (m := 1) 1 1 !![r] !![q] = 1
  rw [lqrGain_R, tr11,
    show (!![r] + 1ᵀ * !![q] * 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![r + q] from hSe, one11]
  ext i j; fin_cases i; fin_cases j
  simp only [cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, neg_smul,
    smul_cons, smul_eq_mul, smul_empty, neg_cons, neg_empty, tail_cons, empty_vecMul, add_zero,
    Matrix.symm_of, empty_mul, coe_rowEquiv, row_of, Fin.zero_eta, Fin.isValue, mul_neg, neg_neg,
    of_apply, cons_val', cons_val_fin_one]
  rw [← hq]; field_simp

/-- Helper (l26:ex:scalarss): `scalarss_g32`. -/
lemma scalarss_g32 (V : ℝ) (hV : 0 < V) :
    IsStabilizingFilterARE (n := 1) (p := 1) 1 1 !![1 / 2] !![V]
      !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] ∧
    !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] -
        kfGain (n := 1) (p := 1) 1 !![V] !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] * 1 *
          !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] =
      !![(1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)) * V /
        ((1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)) + V)] := by
  have ht : Real.sqrt (1 / 4 + 2 * V) * Real.sqrt (1 / 4 + 2 * V) = 1 / 4 + 2 * V :=
    Real.mul_self_sqrt (by positivity)
  have htp : 0 < Real.sqrt (1 / 4 + 2 * V) := Real.sqrt_pos.mpr (by positivity)
  set σ := 1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V) with hσ
  have hσp : 0 < σ := by positivity
  have hσV : 0 < σ + V := by positivity
  have hare : 2 * σ ^ 2 = σ + V := by rw [hσ]; linear_combination (1 / 2) * ht
  refine ⟨⟨⟨(posDef11 σ hσp).posSemidef, ?_⟩, ?_⟩, ?_⟩
  · rw [kfRic_V]; ext i j; fin_cases i; fin_cases j; simp
    field_simp
    linear_combination -hare + ht
  · rw [kfGain_V]
    have : (1 - 1 * !![σ * (σ + V)⁻¹] * 1 : Matrix (Fin 1) (Fin 1) ℝ) = !![V / (σ + V)] := by
      rw [eq11 (_ - _)]; simp; field_simp; ring
    rw [this]; intro μ hμ
    rw [spec11, Set.mem_singleton_iff] at hμ
    rw [hμ, Complex.norm_real, Real.norm_eq_abs, abs_lt, lt_div_iff₀ hσV, div_lt_iff₀ hσV]
    constructor
    · linarith only [hσp, hV]
    · linarith only [hσp]
  · rw [kfGain_V]
    ext i j; fin_cases i; fin_cases j; simp
    field_simp
    rw [hσ]; ring

/-- Helper (l26:ex:scalarss): `scalarss_limit`. -/
lemma scalarss_limit :
    Tendsto (fun V : ℝ => (1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)) * V /
      ((1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)) + V) / Real.sqrt (V / 2)) atTop (𝓝 1) := by
  have hu : Tendsto (fun V : ℝ => Real.sqrt (V / 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  have hu0 : Tendsto (fun V : ℝ => (Real.sqrt (V / 2))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hu
  have hv0 : Tendsto (fun V : ℝ => (2 * V)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have h4 : Real.sqrt (0 + 4) = 2 := by
    rw [zero_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : Tendsto (fun V : ℝ => Real.sqrt ((2 * V)⁻¹ + 4)) atTop (𝓝 2) := by
    have := (Real.continuous_sqrt.tendsto (0 + 4)).comp (hv0.add_const 4)
    rwa [h4] at this
  set a : ℝ → ℝ := fun V => 1 / 4 * (Real.sqrt (V / 2))⁻¹ + 1 / 2 * Real.sqrt ((2 * V)⁻¹ + 4)
    with ha_def
  have ha : Tendsto a atTop (𝓝 1) := by
    have := (hu0.const_mul (1 / 4)).add (hs.const_mul (1 / 2))
    convert this using 2; norm_num
  have hb : Tendsto (fun V => (1 + a V * (1 / 2 * (Real.sqrt (V / 2))⁻¹))⁻¹) atTop (𝓝 1) := by
    have := ((ha.mul (hu0.const_mul (1 / 2))).const_add 1).inv₀ (by norm_num)
    convert this using 2; norm_num
  have := ha.mul hb
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with V hV
  have hup : 0 < Real.sqrt (V / 2) := Real.sqrt_pos.mpr (by positivity)
  have htp : 0 < Real.sqrt (1 / 4 + 2 * V) := Real.sqrt_pos.mpr (by positivity)
  have hst : Real.sqrt ((2 * V)⁻¹ + 4) = Real.sqrt (1 / 4 + 2 * V) / Real.sqrt (V / 2) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1; field_simp; ring
  have huu : Real.sqrt (V / 2) * Real.sqrt (V / 2) = V / 2 := Real.mul_self_sqrt (by positivity)
  simp only [ha_def, hst]
  generalize Real.sqrt (1 / 4 + 2 * V) = t at htp ⊢
  generalize Real.sqrt (V / 2) = u at hup huu ⊢
  have hVu : V = 2 * (u * u) := by linarith
  subst hVu
  field_simp
  ring

local notation "I1" => (1 : Matrix (Fin 1) (Fin 1) ℝ)

lemma ssavg_ctrl (a : ℝ) (ha : a ≠ 0) :
    IsStabilizableDT I1 !![a] := by
  refine isStabilizableDT_of_isSchur (K := !![-a⁻¹]) (isSchur_of_isNilpotent ⟨1, ?_⟩)
  ext i j; fin_cases i; fin_cases j; simp [ha]

lemma scalarss_avg [IsProbabilityMeasure (volume : Measure Ω)] (φ : ℝ) (hφ : 0 < φ)
    (hφ2 : 1 + φ = φ ^ 2)
    (hP : IsStabilizingDARESolution I1 I1 I1 I1 !![φ])
    (hSh : IsStabilizingFilterARE I1 I1 !![1 / 2] I1 !![1])
    (hK : lqrGain I1 I1 I1 !![φ] = !![-1 / φ])
    (hM : kfGain I1 I1 !![1] = !![1 / 2])
    (hS : I1 + I1ᵀ * !![φ] *
      I1 = !![1 + φ])
    (μ₀ : Fin 1 → ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Ω → Fin 1 → ℝ)
    (w : ℕ → Ω → Fin 1 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ)
    (hgm : IsGaussMarkov !![1 / 2] I1 μ₀ S₀ x₀ w v) :
    sInf {J | ∃ u : ℕ → Ω → Fin 1 → ℝ, (∀ N, IsLQGAdmissible I1 I1 I1 N x₀ w v u) ∧
        J = avgCost I1 I1 (stochTraj I1 I1 0 x₀ w u) u} = ((1 / 2 * φ + 1 / 2 : ℝ) : EReal) ∧
      sInf {J | ∃ u : ℕ → Ω → Fin 1 → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
        J = avgCost I1 I1 (stochTraj I1 I1 0 x₀ w u) u} = ((1 / 2 * φ : ℝ) : EReal) := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  let G : Matrix (Fin 1) (Fin 1) ℝ := !![(Real.sqrt 2)⁻¹]
  have hWG : (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) = G * Gᵀ := by
    ext i j; fin_cases i; fin_cases j
    simp [G, Matrix.mul_apply]
    field_simp; linarith
  have hAB : IsStabilizableDT I1 I1 := by
    simpa [← one11] using ssavg_ctrl 1 one_ne_zero
  have hAG : IsStabilizableDT I1 G := ssavg_ctrl _ (by positivity)
  have hAC : IsDetectableDT I1 I1 := by
    rw [isDetectableDT_iff_transpose]; simpa using hAB
  have hQC : I1 = I1ᵀ * I1 := by simp
  have hJ : trace ((!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) * !![φ]) = 1 / 2 * φ := by
    simp [Matrix.trace_fin_one]
  have hKSK : trace ((lqrGain I1 I1 I1 !![φ])ᵀ *
      (I1 + I1ᵀ * !![φ] * I1) *
      lqrGain I1 I1 I1 !![φ] *
      (!![1] - kfGain I1 I1 !![1] * I1 * !![1])) = 1 / 2 := by
    rw [hK, hS, hM, tr11]
    simp [Matrix.trace_fin_one, hφ2]
    field_simp
    norm_num
  obtain ⟨-, -, h1, -⟩ := average I1 I1 I1 I1 I1 Matrix.PosSemidef.one
    Matrix.PosDef.one !![1 / 2] I1 I1 G hQC hWG hAB hAC hAC hAG !![φ] hP !![1] hSh μ₀ S₀ x₀ w v hgm
  obtain ⟨-, -, h2⟩ := lqs_average_cost_optimal I1 I1 I1 I1 I1
    Matrix.PosDef.one hQC hAB hAC !![φ] hP.1.1 hP.1.2.1 hP.1.2.2 hP.2 !![1 / 2] μ₀ S₀ x₀ w
    (isLinStochSystem_of_isGaussMarkov hgm)
  refine ⟨?_, ?_⟩
  · rw [h1]; congr 1; rw [hJ, hKSK]
  · rw [h2, hJ]

/-- `l26:ex:scalarss` `x(t+1) = x(t) + u(t) + w(t)`, `y(t) = x(t) + v(t)`, `q = r = 1`, `W = ½`,
`V = 1`. Regulator: `P = φ = (1 + √5)/2`, `K = -1/φ ≈ -0.618`, `S = 1 + φ = φ²`,
`A + BK = 1/φ² ≈ 0.382`. Filter: `Σ̂ = Σ̂ + ½ - Σ̂²/(Σ̂ + 1)`, i.e. `2Σ̂² - Σ̂ - 1 = 0`, positive
root
`Σ̂ = 1`; `M = ½`, `Σ̂_f = ½`, `W̃ = ½`, `A - LC = ½`. The closed loop has eigenvalues `0.382`,
`0.5`;
`K²SΣ̂_f = ½`; `J⋆_av = ½φ + ½ = (3 + √5)/4 ≈ 1.309`, against `½φ ≈ 0.809` with full information.
Estimate side: `Ξ = ½/(1 - φ⁻⁴) = ¼ + 3√5/20 ≈ 0.585`, stage cost `(1 + φ⁻²)Ξ = ½φ`, plus `qΣ̂_f`
gives `1.309`. `KᵀSK = Q + P - P = Q`, so the third term is `qΣ̂_f` whatever `R` is.
`Σ̂_f(V) = Σ̂V/(Σ̂ + V)`, `Σ̂ = ¼ + ½√(¼ + 2V)`, is `0` for a perfect sensor and grows like
`√(V/2)`.
DECISION: `1 × 1` matrices; "positive root" is: the unique positive solution (and the equation
is equivalent to the ARE for `Σ̂ > -1`); the stabilizing solutions are Ch. 21's / Ch. 25's
predicates; the closed loop is l26:pro:closedloop's matrix; `J⋆_av` for every model
`IsGaussMarkov ½ 1 μ₀ Σ₀ x₀ w v`; "whatever `R` is" is: for every `r > 0` and the stabilizing DARE
solution for `(1, 1, 1, r)`, `KᵀSK = 1`; "`0` for a perfect sensor" is the formula at `V = 0`,
"grows like" is a ratio tending to `1`; the references to exercises and to the figure are not
formalized. -/
theorem scalarss_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let one : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K := lqrGain one one one !![φ]
    let M := kfGain one one !![1]
    let Acl : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fromBlocks (one + one * K) (M * one * one) 0 ((1 - M * one) * one)
    let Shf : ℝ → ℝ := fun V => (1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)) * V /
      ((1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)) + V)
    IsStabilizingDARESolution one one one one !![φ] ∧
    K = !![-1 / φ] ∧ |(-1 / φ) - (-0.618)| < 0.0005 ∧
    one + oneᵀ * !![φ] * one = !![1 + φ] ∧ 1 + φ = φ ^ 2 ∧
    one + one * K = !![1 / φ ^ 2] ∧ |1 / φ ^ 2 - 0.382| < 0.0005 ∧
    (∀ s : ℝ, -1 < s → (!![s] = kfRic one one !![1 / 2] one !![s] ↔
      s = s + 1 / 2 - s ^ 2 / (s + 1)) ∧
      (s = s + 1 / 2 - s ^ 2 / (s + 1) ↔ 2 * s ^ 2 - s - 1 = 0)) ∧
    (∀ s : ℝ, 0 < s → 2 * s ^ 2 - s - 1 = 0 → s = 1) ∧
    IsStabilizingFilterARE one one !![1 / 2] one !![1] ∧
    M = !![1 / 2] ∧ !![1] - M * one * !![1] = !![1 / 2] ∧
    !![1] - (!![1] - M * one * !![1]) = !![1 / 2] ∧ one - one * M * one = !![1 / 2] ∧
    spectrum ℂ (toℂ (reindex finSumFinEquiv finSumFinEquiv Acl)) =
      {((1 / φ ^ 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)} ∧ |(1 / 2 : ℝ) - 0.5| < 0.0005 ∧
    (Kᵀ * !![1 + φ] * K * !![1 / 2] = !![1 / 2]) ∧ φ ^ (-2 : ℤ) * φ ^ 2 * (1 / 2) = 1 / 2 ∧
    (∀ (μ₀ : Fin 1 → ℝ) (S₀ : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Ω → Fin 1 → ℝ)
      (w : ℕ → Ω → Fin 1 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ), IsGaussMarkov !![1 / 2] one μ₀ S₀ x₀ w v →
      sInf {J | ∃ u : ℕ → Ω → Fin 1 → ℝ, (∀ N, IsLQGAdmissible one one one N x₀ w v u) ∧
        J = avgCost one one (stochTraj one one 0 x₀ w u) u} = ((1 / 2 * φ + 1 / 2 : ℝ) : EReal) ∧
      sInf {J | ∃ u : ℕ → Ω → Fin 1 → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
        J = avgCost one one (stochTraj one one 0 x₀ w u) u} = ((1 / 2 * φ : ℝ) : EReal)) ∧
    1 / 2 * φ + 1 / 2 = (3 + Real.sqrt 5) / 4 ∧ |(3 + Real.sqrt 5) / 4 - 1.309| < 0.0005 ∧
    |1 / 2 * φ - 0.809| < 0.0005 ∧
    (1 / 2) / (1 - φ ^ (-4 : ℤ)) =
      (1 / φ ^ 2) * ((1 / 2) / (1 - φ ^ (-4 : ℤ))) * (1 / φ ^ 2) + 1 / 2 ∧
    (1 / 2) / (1 - φ ^ (-4 : ℤ)) = 1 / 4 + 3 * Real.sqrt 5 / 20 ∧
    |(1 / 2) / (1 - φ ^ (-4 : ℤ)) - 0.585| < 0.0005 ∧
    (1 / φ ^ 2) ^ 2 = φ ^ (-4 : ℤ) ∧
    (1 + φ ^ (-2 : ℤ)) * ((1 / 2) / (1 - φ ^ (-4 : ℤ))) = 1 / 2 * φ ∧
    |1 / 2 * φ + 1 * (1 / 2) - 1.309| < 0.0005 ∧
    Kᵀ * !![1 + φ] * K = one + oneᵀ * !![φ] * one - !![φ] ∧
    one + oneᵀ * !![φ] * one - !![φ] = one ∧
    (∀ (r p' : ℝ), 0 < r → IsStabilizingDARESolution one one one !![r] !![p'] →
      (lqrGain one one !![r] !![p'])ᵀ * (!![r] + oneᵀ * !![p'] * one) *
        lqrGain one one !![r] !![p'] = one) ∧
    (∀ V : ℝ, 0 < V →
      IsStabilizingFilterARE one one !![1 / 2] !![V]
        !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] ∧
      !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] -
          kfGain one !![V] !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] * one *
            !![1 / 4 + 1 / 2 * Real.sqrt (1 / 4 + 2 * V)] = !![Shf V]) ∧
    Shf 0 = 0 ∧
    Tendsto (fun V => Shf V / Real.sqrt (V / 2)) atTop (𝓝 1) := by
  intro φ one K M Acl Shf
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5l : 2.236 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5u : Real.sqrt 5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
  have hφp : 0 < φ := by rw [hφ]; positivity
  have hφ2 : φ ^ 2 = φ + 1 := by rw [hφ]; linear_combination (1 / 4) * h5
  have hinv : 1 / φ = (Real.sqrt 5 - 1) / 2 := by
    rw [div_eq_iff hφp.ne', hφ]; linear_combination (-1 / 4) * h5
  have hinv2 : 1 / φ ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [div_eq_iff (by positivity), hφ]; linear_combination ((Real.sqrt 5 - 1) / 8) * h5
  have hz2 : φ ^ (-2 : ℤ) = (3 - Real.sqrt 5) / 2 := by
    rw [_root_.zpow_neg, zpow_ofNat, ← one_div, hinv2]
  have hz4 : φ ^ (-4 : ℤ) = (7 - 3 * Real.sqrt 5) / 2 := by
    rw [show (-4 : ℤ) = -2 * 2 by norm_num, _root_.zpow_mul, hz2,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    linear_combination (1 / 4) * h5
  have hq : (1 / 2) / (1 - φ ^ (-4 : ℤ)) = 1 / 4 + 3 * Real.sqrt 5 / 20 := by
    rw [hz4, div_eq_iff (by intro h; linarith)]; linear_combination (-9 / 40) * h5
  have g3 : |(-1 / φ) - (-0.618)| < 0.0005 := by
    rw [neg_div, hinv, abs_lt]; constructor <;> linarith
  have g5 : 1 + φ = φ ^ 2 := by rw [hφ2]; ring
  have g7 : |1 / φ ^ 2 - 0.382| < 0.0005 := by
    rw [hinv2, abs_lt]; constructor <;> linarith
  have g9 : ∀ s : ℝ, 0 < s → 2 * s ^ 2 - s - 1 = 0 → s = 1 := by
    intro s hs h
    have : (s - 1) * (2 * s + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have g18 : φ ^ (-2 : ℤ) * φ ^ 2 * (1 / 2) = 1 / 2 := by
    rw [_root_.zpow_neg, zpow_ofNat, inv_mul_cancel₀ (by positivity), one_mul]
  have g20 : 1 / 2 * φ + 1 / 2 = (3 + Real.sqrt 5) / 4 := by rw [hφ]; ring
  have g21 : |(3 + Real.sqrt 5) / 4 - 1.309| < 0.0005 := by
    rw [abs_lt]; constructor <;> linarith
  have g22 : |1 / 2 * φ - 0.809| < 0.0005 := by
    rw [hφ, abs_lt]; constructor <;> linarith
  have g23 : (1 / 2) / (1 - φ ^ (-4 : ℤ)) =
      (1 / φ ^ 2) * ((1 / 2) / (1 - φ ^ (-4 : ℤ))) * (1 / φ ^ 2) + 1 / 2 := by
    rw [hq, hinv2]; linear_combination ((13 - 3 * Real.sqrt 5) / 80) * h5
  have g24 := hq
  have g25 : |(1 / 2) / (1 - φ ^ (-4 : ℤ)) - 0.585| < 0.0005 := by
    rw [hq, abs_lt]; constructor <;> linarith
  have g26 : (1 / φ ^ 2) ^ 2 = φ ^ (-4 : ℤ) := by
    rw [hinv2, hz4]; linear_combination (1 / 4) * h5
  have g27 : (1 + φ ^ (-2 : ℤ)) * ((1 / 2) / (1 - φ ^ (-4 : ℤ))) = 1 / 2 * φ := by
    rw [hz2, hq, hφ]; linear_combination (-3 / 40) * h5
  have g28 : |1 / 2 * φ + 1 * (1 / 2) - 1.309| < 0.0005 := by
    rw [hφ, abs_lt]; constructor <;> linarith
  have g5' : 1 + φ = φ ^ 2 := by rw [hφ2]; ring
  have hK : K = !![-1 / φ] := by
    change lqrGain (n := 1) (m := 1) 1 1 1 !![φ] = _
    rw [lqrGain_one]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.empty_val']
    rw [g5', neg_div]
    field_simp
  have hM : M = !![1 / 2] := by
    change kfGain (n := 1) (p := 1) 1 1 !![1] = _
    rw [kfGain_one]
    ext i j; fin_cases i; fin_cases j; norm_num
  have m4 : one + oneᵀ * !![φ] * one = !![1 + φ] := by
    ext i j; fin_cases i; fin_cases j; simp [one]
  have m6 : one + one * K = !![1 / φ ^ 2] := by
    rw [hK, neg_div, hinv, hinv2]; ext i j; fin_cases i; fin_cases j; simp [one]; ring
  have m12 : !![1] - M * one * !![1] = !![1 / 2] := by
    rw [hM]; ext i j; fin_cases i; fin_cases j; simp [one]; norm_num
  have m13 : !![1] - (!![1] - M * one * !![1]) = !![1 / 2] := by
    rw [m12]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have m14 : one - one * M * one = !![1 / 2] := by
    rw [hM]; ext i j; fin_cases i; fin_cases j; simp [one]; norm_num
  have m29 : Kᵀ * !![1 + φ] * K = one + oneᵀ * !![φ] * one - !![φ] := by
    rw [m4, hK, tr11]; ext i j; fin_cases i; fin_cases j; simp
    field_simp
    linear_combination hφ2 + (-1 / 2) * h5
  have m30 : one + oneᵀ * !![φ] * one - !![φ] = one := by
    rw [m4]; ext i j; fin_cases i; fin_cases j; simp [one]
  have m17 : Kᵀ * !![1 + φ] * K * !![1 / 2] = !![1 / 2] := by
    rw [m29, m30]; ext i j; fin_cases i; fin_cases j; simp [one]
  have m33 : Shf 0 = 0 := by simp [Shf]
  have g1 : IsStabilizingDARESolution one one one one !![φ] := by
    refine ⟨⟨tr11 φ, ?_, ?_⟩, ?_⟩
    · rw [m4]; exact posDef11 _ (by linarith)
    · change _ = riccatiStep (n := 1) (m := 1) 1 1 1 1 !![φ]
      rw [riccatiStep_one]; ext i j; fin_cases i; fin_cases j
      simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_fin_one]
      rw [g5']; field_simp; linear_combination -hφ2
    · change IsSchur (one + one * K)
      rw [m6]; intro μ hμ
      rw [spec11, Set.mem_singleton_iff] at hμ
      rw [hμ, Complex.norm_real, Real.norm_eq_abs, hinv2, abs_lt]; constructor <;> linarith
  have g10 : IsStabilizingFilterARE one one !![1 / 2] one !![1] := by
    refine ⟨⟨by rw [← one11]; exact Matrix.PosSemidef.one, ?_⟩, ?_⟩
    · change _ = kfRic (n := 1) (p := 1) 1 1 !![1 / 2] 1 !![1]
      rw [kfRic_one]; ext i j; fin_cases i; fin_cases j; norm_num
    · change IsSchur (one - one * M * one)
      rw [m14]; intro μ hμ
      rw [spec11, Set.mem_singleton_iff] at hμ
      rw [hμ, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have g15 : spectrum ℂ (toℂ (reindex finSumFinEquiv finSumFinEquiv Acl)) =
      {((1 / φ ^ 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)} := by
    have h1 : M * one * one = !![1 / 2] := by rw [hM]; simp [one]
    have h2 : (1 - M * one) * one = !![1 / 2] := by
      rw [hM]; ext i j; fin_cases i; fin_cases j; simp [one]; norm_num
    have : reindex finSumFinEquiv finSumFinEquiv Acl = !![1 / φ ^ 2, 1 / 2; 0, 1 / 2] := by
      simp only [Acl]; rw [m6, h1, h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply] <;> rfl
    rw [this, spec_tri]
  have g8 : ∀ s : ℝ, -1 < s → (!![s] = kfRic one one !![1 / 2] one !![s] ↔
      s = s + 1 / 2 - s ^ 2 / (s + 1)) ∧
      (s = s + 1 / 2 - s ^ 2 / (s + 1) ↔ 2 * s ^ 2 - s - 1 = 0) := by
    intro s hs
    have hs1 : 0 < s + 1 := by linarith
    refine ⟨?_, ?_⟩
    · change !![s] = kfRic (n := 1) (p := 1) 1 1 !![1 / 2] 1 !![s] ↔ _
      rw [kfRic_one, show s ^ 2 / (s + 1) = s * (s + 1)⁻¹ * s by ring]
      exact ⟨fun h => by simpa using congrFun (congrFun h 0) 0, fun h => by rw [← h]⟩
    · have key : s = s + 1 / 2 - s ^ 2 / (s + 1) ↔ s ^ 2 / (s + 1) = 1 / 2 := by
        constructor <;> intro h <;> linarith
      rw [key, div_eq_iff hs1.ne']; constructor <;> intro h <;> linarith
  refine ⟨g1, hK, g3, m4, g5, m6, g7, g8, g9, g10, hM, m12, m13, m14, g15, by norm_num, m17, g18,
    ?_, g20, g21, g22, g23, g24, g25, g26, g27, g28, m29, m30,
    fun r q hr h => scalarss_g31 r q hr h, fun V hV => scalarss_g32 V hV, m33, ?_⟩
  · intro μ₀ S₀ x₀ w v hgm
    exact scalarss_avg φ hφp g5 g1 g10 hK hM m4 μ₀ S₀ x₀ w v hgm
  · exact scalarss_limit

local notation "diA" => (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
local notation "diB" => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)
local notation "diC" => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)

lemma di_inv1 (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  rw [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_fin_one]
  ext i j; fin_cases i; fin_cases j; simp [Ring.inverse_eq_inv']

lemma di_spectrum_pair (X : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) (htr : X 0 0 + X 1 1 = 2 * x)
    (hdet : X 0 0 * X 1 1 - X 0 1 * X 1 0 = x ^ 2 + y ^ 2) :
    spectrum ℂ (toℂ X) = {(⟨x, y⟩ : ℂ), starRingEnd ℂ ⟨x, y⟩} := by
  apply spectrum_toℂ_fin_two
  intro μ
  apply Complex.ext
  · simp; linear_combination (-μ.re) * htr + hdet
  · simp; linear_combination (-μ.im) * htr

lemma di_norm_lt (X : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) (htr : X 0 0 + X 1 1 = 2 * x)
    (hdet : X 0 0 * X 1 1 - X 0 1 * X 1 0 = x ^ 2 + y ^ 2) (h : x ^ 2 + y ^ 2 < 1) : IsSchur X := by
  intro μ hμ
  rw [di_spectrum_pair X x y htr hdet] at hμ
  have hn : ‖(⟨x, y⟩ : ℂ)‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]; nlinarith
  rcases hμ with rfl | hμ
  · exact hn
  · rw [Set.mem_singleton_iff] at hμ; rw [hμ, Complex.norm_conj]; exact hn

/-- The filter ARE solution of l26:ex:doubleintss as a function of `τ`. -/
noncomputable def diSh (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2 * τ ^ 2 * (1 + τ), 1 / 2 * τ * (1 + τ); 1 / 2 * τ * (1 + τ), 1 + τ]

lemma di_tau :
    let τ := Real.sqrt ((1 + Real.sqrt 17) / 2)
    τ ^ 4 = τ ^ 2 + 4 ∧ 0 < τ ∧ 1.60048518 < τ ∧ τ < 1.60048519 ∧ 2.5615528125 < τ ^ 2 ∧
      τ ^ 2 < 2.561552813 ∧ 4.0997273 < τ ^ 3 ∧ τ ^ 3 < 4.0997274 := by
  intro τ
  have hs : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  have hsl : 4.123105625 < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsu : Real.sqrt 17 < 4.123105626 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hτ2 : τ ^ 2 = (1 + Real.sqrt 17) / 2 := Real.sq_sqrt (by positivity)
  have hτp : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτl : 1.60048518 < τ := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hτu : τ < 1.60048519 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hτ2l : 2.5615528125 < τ ^ 2 := by rw [hτ2]; linarith
  have hτ2u : τ ^ 2 < 2.561552813 := by rw [hτ2]; linarith
  refine ⟨by rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring, hτ2]; linear_combination (1 / 4) * hs,
    hτp, hτl, hτu, hτ2l, hτ2u, ?_, ?_⟩
  · rw [show τ ^ 3 = τ * τ ^ 2 by ring]; nlinarith
  · rw [show τ ^ 3 = τ * τ ^ 2 by ring]; nlinarith

lemma di_Ct : diCᵀ = !![1; 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

lemma di_At : diAᵀ = !![1, 0; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

lemma di_Bt : diBᵀ = !![0, 1] := by
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.transpose_apply]

lemma di_Ginv (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    (1 / 2 * τ ^ 2 * (1 + τ) + 1)⁻¹ = -τ ^ 3 / 2 + τ ^ 2 / 2 + 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination (-τ ^ 2 / 4) * hτ4)

lemma di_Cinv (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    (diC * diSh τ * diCᵀ + 1)⁻¹ =
      !![-τ ^ 3 / 2 + τ ^ 2 / 2 + 1] := by
  have hG : diC * diSh τ * diCᵀ + 1 =
      !![1 / 2 * τ ^ 2 * (1 + τ) + 1] := by
    rw [di_Ct]; ext i j; fin_cases i; fin_cases j; simp [diSh]
  rw [hG, di_inv1, di_Ginv τ hτ4]

lemma di_M (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    kfGain diC 1 (diSh τ) =
      !![τ ^ 3 / 2 - τ ^ 2 / 2; τ ^ 2 / 2 - τ / 2] := by
  unfold kfGain
  rw [di_Cinv τ hτ4, di_Ct]
  ext i j; fin_cases i <;> fin_cases j
  · simp [diSh, Matrix.mul_apply]; linear_combination (-τ ^ 2 / 4) * hτ4
  · simp [diSh, Matrix.mul_apply]; linear_combination (-τ / 4) * hτ4

lemma di_ALC (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    diA - diA *
      kfGain diC 1 (diSh τ) * diC =
      !![1 - (τ ^ 3 / 2 - τ / 2), 1; -(τ ^ 2 / 2 - τ / 2), 1] := by
  rw [di_M τ hτ4]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma di_pair (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    (1 - (τ ^ 3 / 2 - τ / 2)) + 1 = 2 * ((2 - τ ^ 3 / 2 + τ / 2) / 2) ∧
    (1 - (τ ^ 3 / 2 - τ / 2)) * 1 - 1 * (-(τ ^ 2 / 2 - τ / 2)) =
      ((2 - τ ^ 3 / 2 + τ / 2) / 2) ^ 2 + ((τ - 1) / 2) ^ 2 :=
  ⟨by ring, by linear_combination (1 / 16 - τ ^ 2 / 16) * hτ4⟩

lemma di_filterARE (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) :
    IsStabilizingFilterARE diA diC
      !![0, 0; 0, 1] 1 (diSh τ) := by
  refine ⟨⟨(posDef_fin_two_of _ _ _ (by positivity) ?_).posSemidef, ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (τ * (1 + τ)), mul_pos hτp (by linarith : (0 : ℝ) < 1 + τ)]
  · unfold kfRic
    rw [di_Cinv τ hτ4, di_Ct, di_At]
    ext i j; fin_cases i <;> fin_cases j
    · simp [diSh]
      linear_combination
        (-τ ^ 5 / 8 - 3 * τ ^ 4 / 8 - 3 * τ ^ 3 / 8 + τ ^ 2 / 8 + τ / 2 + 1 / 4) * hτ4
    · simp [diSh]
      linear_combination (-τ ^ 4 / 8 - τ ^ 3 / 4 - τ ^ 2 / 8 + τ / 4 + 1 / 4) * hτ4
    · simp [diSh]
      linear_combination (-τ ^ 4 / 8 - τ ^ 3 / 4 - τ ^ 2 / 8 + τ / 4 + 1 / 4) * hτ4
    · simp [diSh]
      linear_combination (-τ ^ 3 / 8 - τ ^ 2 / 8 + 1 / 4) * hτ4
  · rw [di_ALC τ hτ4]
    obtain ⟨htr, hdet⟩ := di_pair τ hτ4
    exact di_norm_lt _ _ _ htr hdet (by rw [← hdet]; linarith only [h2, h3])

/-- The stabilizing DARE solution of l26:ex:doubleintss as a function of `τ`. -/
noncomputable def diP (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + τ, 1 / 2 * τ * (1 + τ); 1 / 2 * τ * (1 + τ), 1 / 2 * τ ^ 2 * (1 + τ)]

lemma di_ZShZ (τ : ℝ) :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * diSh τ *
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      diP τ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diSh, diP, Matrix.mul_apply, Fin.sum_univ_two]

lemma di_S (τ : ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) + diBᵀ * diP τ *
      diB =
      !![1 / 2 * τ ^ 2 * (1 + τ) + 1] := by
  rw [di_Bt]; ext i j; fin_cases i; fin_cases j; simp [diP]; ring

lemma di_K (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    lqrGain diA diB 1 (diP τ) =
      !![-(τ ^ 2 / 2 - τ / 2), -(τ ^ 3 / 2 - τ / 2)] := by
  unfold lqrGain
  rw [di_S, di_inv1, di_Ginv τ hτ4, di_Bt]
  ext i j; fin_cases i; fin_cases j
  · simp [diP]; linear_combination (τ / 4) * hτ4
  · simp [diP]; linear_combination (τ ^ 2 / 4 + τ / 4) * hτ4

lemma di_ABK (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    diA + diB *
      lqrGain diA diB 1
        (diP τ) = !![1, 1; -(τ ^ 2 / 2 - τ / 2), 1 - (τ ^ 3 / 2 - τ / 2)] := by
  rw [di_K τ hτ4]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

lemma di_pair2 (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    1 + (1 - (τ ^ 3 / 2 - τ / 2)) = 2 * ((2 - τ ^ 3 / 2 + τ / 2) / 2) ∧
    1 * (1 - (τ ^ 3 / 2 - τ / 2)) - 1 * (-(τ ^ 2 / 2 - τ / 2)) =
      ((2 - τ ^ 3 / 2 + τ / 2) / 2) ^ 2 + ((τ - 1) / 2) ^ 2 :=
  ⟨by ring, by linear_combination (1 / 16 - τ ^ 2 / 16) * hτ4⟩

lemma di_DARE (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) :
    IsStabilizingDARESolution diA
      diB !![1, 0; 0, 0] 1 (diP τ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [diP, Matrix.transpose_apply]
  · rw [di_S]
    have : (!![1 / 2 * τ ^ 2 * (1 + τ) + 1] : Matrix (Fin 1) (Fin 1) ℝ) =
        (1 / 2 * τ ^ 2 * (1 + τ) + 1) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [this]; exact Matrix.PosDef.one.smul (by positivity)
  · unfold riccatiStep
    rw [di_S, di_inv1, di_Ginv τ hτ4, di_Bt, di_At]
    ext i j; fin_cases i <;> fin_cases j
    · simp [diP]
      linear_combination (-τ ^ 3 / 8 - τ ^ 2 / 8 + 1 / 4) * hτ4
    · simp [diP]
      linear_combination (-τ ^ 4 / 8 - τ ^ 3 / 4 - τ ^ 2 / 8 + τ / 4 + 1 / 4) * hτ4
    · simp [diP]
      linear_combination (-τ ^ 4 / 8 - τ ^ 3 / 4 - τ ^ 2 / 8 + τ / 4 + 1 / 4) * hτ4
    · simp [diP]
      linear_combination
        (-τ ^ 5 / 8 - 3 * τ ^ 4 / 8 - 3 * τ ^ 3 / 8 + τ ^ 2 / 8 + τ / 2 + 1 / 4) * hτ4
  · rw [di_ABK τ hτ4]
    obtain ⟨htr, hdet⟩ := di_pair2 τ hτ4
    exact di_norm_lt _ _ _ htr hdet (by rw [← hdet]; linarith only [h2, h3])

lemma di_ctrl :
    IsStabilizableDT diA diB ∧
    IsDetectableDT diA diC ∧
    IsDetectableDT diA (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    IsStabilizableDT diA (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨isStabilizableDT_of_isSchur (K := !![-1, -2]) (isSchur_of_isNilpotent ⟨2, ?_⟩),
    (isDetectableDT_iff_transpose _ _).2
      (isStabilizableDT_of_isSchur (K := !![-2, -1]) (isSchur_of_isNilpotent ⟨2, ?_⟩)),
    (isDetectableDT_iff_transpose _ _).2
      (isStabilizableDT_of_isSchur (K := !![-2, -1; 0, 0]) (isSchur_of_isNilpotent ⟨2, ?_⟩)),
    isStabilizableDT_of_isSchur (K := !![0, 0; -1, -2]) (isSchur_of_isNilpotent ⟨2, ?_⟩)⟩ <;>
  · rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma di_unique (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : IsStabilizingDARESolution diA
      diB !![1, 0; 0, 0] 1 P) : P = diP τ := by
  obtain ⟨hAB, hAC, -, -⟩ := di_ctrl
  have hQC : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      diCᵀ * diC := by
    rw [di_Ct]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hQ : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [hQC]; simpa using lqr_psd_conj Matrix.PosSemidef.one diC
  obtain ⟨-, -, -, -, P0, hP0, -⟩ := riccatiSeq_tendsto_dare _ _ _ _ hQ Matrix.PosDef.one hAB
  have u := (ihlqr_stabilizing_solution _ _ _ _ _ Matrix.PosDef.one hQC hAB hAC P0 hP0).2.2.1
  exact (u P hP).trans (u _ (di_DARE τ hτ4 hτp h3 h2)).symm

lemma di_spec_sq {k l : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) (Y : Matrix (Fin l) (Fin l) ℝ)
    (h : X.charpoly = Y.charpoly ^ 2) : spectrum ℂ (toℂ X) = spectrum ℂ (toℂ Y) := by
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (toℂ Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : toℂ Z = Z.map Complex.ofRealHom := by ext i j; simp [toℂ]
    rw [this, Matrix.charpoly_map]
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, hc, hc, h,
    Polynomial.map_pow]
  simp [Polynomial.IsRoot]

lemma di_Shf (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    diSh τ - kfGain diC 1 (diSh τ) *
      diC * diSh τ =
      !![τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2; τ ^ 2 / 2 - τ / 2, τ] := by
  rw [di_M τ hτ4]
  ext i j; fin_cases i <;> fin_cases j
  · simp [diSh]; linear_combination (-τ ^ 2 / 4) * hτ4
  · simp [diSh]; linear_combination (-τ / 4) * hτ4
  · simp [diSh]; linear_combination (-τ / 4) * hτ4
  · simp [diSh]; linear_combination (-1 / 4) * hτ4

lemma di_KSK (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    (lqrGain diA diB 1
        (diP τ))ᵀ * ((1 : Matrix (Fin 1) (Fin 1) ℝ) +
          diBᵀ * diP τ * diB) *
      lqrGain diA diB 1
        (diP τ) = !![1, 1 + τ; 1 + τ, (1 + τ) ^ 2] := by
  have hKt : (!![-(τ ^ 2 / 2 - τ / 2), -(τ ^ 3 / 2 - τ / 2)] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
      !![-(τ ^ 2 / 2 - τ / 2); -(τ ^ 3 / 2 - τ / 2)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  rw [di_K τ hτ4, di_S, hKt]
  ext i j; fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply]; linear_combination (τ ^ 3 / 8 - τ ^ 2 / 8 + 1 / 4) * hτ4
  · simp [Matrix.mul_apply]; linear_combination (τ ^ 4 / 8 - τ ^ 2 / 8 + τ / 4 + 1 / 4) * hτ4
  · simp [Matrix.mul_apply]; linear_combination (τ ^ 4 / 8 - τ ^ 2 / 8 + τ / 4 + 1 / 4) * hτ4
  · simp [Matrix.mul_apply]
    linear_combination (τ ^ 5 / 8 + τ ^ 4 / 8 - τ ^ 3 / 8 + τ ^ 2 / 8 + τ / 2 + 1 / 4) * hτ4

lemma di_M2 (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    kfGain diC 1 (diSh τ) =
      (diSh τ 0 0 + 1)⁻¹ • !![diSh τ 0 0; diSh τ 0 1] := by
  rw [di_M τ hτ4]
  have e0 : diSh τ 0 0 = 1 / 2 * τ ^ 2 * (1 + τ) := rfl
  have e1 : diSh τ 0 1 = 1 / 2 * τ * (1 + τ) := rfl
  rw [e0, e1, di_Ginv τ hτ4]
  ext i j; fin_cases i <;> fin_cases j
  · simp; linear_combination (τ ^ 2 / 4) * hτ4
  · simp; linear_combination (τ / 4) * hτ4

lemma di_norm_approx (τ : ℝ) (h2l : 2.5615528125 < τ ^ 2) (h2u : τ ^ 2 < 2.561552813)
    (h3l : 4.0997273 < τ ^ 3) (h3u : τ ^ 3 < 4.0997274) (z : ℂ)
    (hz : ‖z‖ ^ 2 = 1 - τ ^ 3 / 2 + τ ^ 2 / 2) : |‖z‖ - 0.48| < 0.005 := by
  have h0 := norm_nonneg z
  rw [abs_lt]; constructor <;> nlinarith

lemma di_norm_pair (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    ‖(⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩ : ℂ)‖ ^ 2 = 1 - τ ^ 3 / 2 + τ ^ 2 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_mk]
  linear_combination (-(1 / 16 - τ ^ 2 / 16)) * hτ4

set_option maxHeartbeats 1000000 in
-- the many `fin_cases`/`linear_combination` steps over `τ` exceed the default limit
/-- `l26:ex:doubleintss` The forward-Euler cart with a position sensor, `C = [1, 0]`,
`Q = e₁e₁ᵀ`, `R = 1`, `W = e₂e₂ᵀ`, `V = 1`. Filter (l25:ex:cvsteady), `τ = √((1 + √17)/2) ≈ 1.6005`:
`Σ̂ = [½τ²(1 + τ), ½τ(1 + τ); ½τ(1 + τ), 1 + τ] ≈ [3.3306, 2.0810; 2.0810, 2.6005]`,
`L ≈ (1.2496, 0.4805)ᵀ`, `σ(A - LC) = {0.375 ± 0.300i}`. Regulator:
`P ≈ [2.600, 2.081; 2.081, 3.331]`,
`K ≈ [-0.481, -1.250]`, `σ(A + BK) = {0.375 ± 0.300i}`. With `Z = [0, 1; 1, 0]`: `ZAᵀZ = A`,
`ZCᵀ = B`, `ZWZ = Q`, and `P = ZΣ̂Z` exactly. The closed loop has the double pair `0.375 ± 0.300i`,
of modulus `0.48`. `M = (Σ̂₁₁ + 1)⁻¹(Σ̂₁₁, Σ̂₁₂)ᵀ ≈ (0.7691, 0.4805)ᵀ`,
`Σ̂_f ≈ [0.7691, 0.4805; 0.4805, 1.6005]`, velocity entry exactly `τ`; `S = 1 + P₂₂ ≈ 4.331 = Σ_e`;
`J⋆_av = Tr(WP) + Tr(KᵀSKΣ̂_f) ≈ 3.331 + 14.092 = 17.42`; `KᵀSK ≈ [1.00, 2.60; 2.60, 6.76]`, and
`1.60` is the largest entry of `Σ̂_f`; each design moved a double eigenvalue at `1` to modulus
`0.48`; with `Ξ = A_KΞA_Kᵀ + W̃`: `Tr((Q + KᵀRK)Ξ) ≈ 16.653`, `Tr(QΣ̂_f) ≈ 0.769`, the same total.
DECISION: `P` is the stabilizing DARE solution (Ch. 21) and `Σ̂` the stated matrix, shown to be
the stabilizing filter-ARE solution; `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹` (`= AM`); a conjugate pair
`a ± bi` is a spectrum `{λ, conj λ}` with `λ ≈ a + bi`; "double pair" is that the closed-loop
spectrum equals `σ(A + BK)` and the characteristic polynomial is a square; `J⋆_av` for every model
with these data; "four times" and the commentary on aggressiveness are not formalized. -/
theorem doubleintss_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let τ : ℝ := Real.sqrt ((1 + Real.sqrt 17) / 2)
    let Sh : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / 2 * τ ^ 2 * (1 + τ), 1 / 2 * τ * (1 + τ); 1 / 2 * τ * (1 + τ), 1 + τ]
    let M := kfGain C V Sh
    let L := A * M
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    |τ - 1.6005| < 0.00005 ∧
    |Sh 0 0 - 3.3306| < 0.00005 ∧ |Sh 0 1 - 2.0810| < 0.00005 ∧ |Sh 1 1 - 2.6005| < 0.00005 ∧
    IsStabilizingFilterARE A C W V Sh ∧ L = A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ ∧
    |L 0 0 - 1.2496| < 0.00005 ∧ |L 1 0 - 0.4805| < 0.00005 ∧
    (∃ μ : ℂ, spectrum ℂ (toℂ (A - L * C)) = {μ, (starRingEnd ℂ) μ} ∧
      |μ.re - 0.375| < 0.0005 ∧ |μ.im - 0.300| < 0.0005) ∧
    (∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingDARESolution A B Q R P) ∧
    ∀ P : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingDARESolution A B Q R P →
      let K := lqrGain A B R P
      let S := R + Bᵀ * P * B
      let Acl : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
        fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)
      |P 0 0 - 2.600| < 0.0005 ∧ |P 0 1 - 2.081| < 0.0005 ∧ |P 1 0 - 2.081| < 0.0005 ∧
      |P 1 1 - 3.331| < 0.0005 ∧ |K 0 0 - (-0.481)| < 0.0005 ∧ |K 0 1 - (-1.250)| < 0.0005 ∧
      (∃ μ : ℂ, spectrum ℂ (toℂ (A + B * K)) = {μ, (starRingEnd ℂ) μ} ∧
        |μ.re - 0.375| < 0.0005 ∧ |μ.im - 0.300| < 0.0005) ∧
      spectrum ℂ (toℂ (A + B * K)) = spectrum ℂ (toℂ (A - L * C)) ∧
      Z * Aᵀ * Z = A ∧ Z * Cᵀ = B ∧ Z * W * Z = Q ∧ P = Z * Sh * Z ∧
      spectrum ℂ (toℂ (reindex finSumFinEquiv finSumFinEquiv Acl)) =
        spectrum ℂ (toℂ (A + B * K)) ∧
      Acl.charpoly = (A + B * K).charpoly ^ 2 ∧
      (∀ μ ∈ spectrum ℂ (toℂ (A + B * K)), |‖μ‖ - 0.48| < 0.005) ∧
      A.charpoly = (Polynomial.X - 1) ^ 2 ∧
      M = (Sh 0 0 + 1)⁻¹ • !![Sh 0 0; Sh 0 1] ∧
      |M 0 0 - 0.7691| < 0.00005 ∧ |M 1 0 - 0.4805| < 0.00005 ∧
      |Shf 0 0 - 0.7691| < 0.00005 ∧ |Shf 0 1 - 0.4805| < 0.00005 ∧
      |Shf 1 0 - 0.4805| < 0.00005 ∧ |Shf 1 1 - 1.6005| < 0.00005 ∧ Shf 1 1 = τ ∧
      S = !![1 + P 1 1] ∧ |S 0 0 - 4.331| < 0.0005 ∧ S = C * Sh * Cᵀ + V ∧
      |trace (W * P) - 3.331| < 0.0005 ∧ |trace (Kᵀ * S * K * Shf) - 14.092| < 0.0005 ∧
      |(3.331 + 14.092 : ℝ) - 17.42| < 0.005 ∧
      (∀ (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Ω → Fin 2 → ℝ)
        (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ), IsGaussMarkov W V μ₀ S₀ x₀ w v →
        ∃ J : ℝ, sInf {J' | ∃ u : ℕ → Ω → Fin 1 → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
          J' = avgCost Q R (stochTraj A B 0 x₀ w u) u} = (J : EReal) ∧
          J = trace (W * P) + trace (Kᵀ * S * K * Shf) ∧ |J - 17.42| < 0.005) ∧
      |(Kᵀ * S * K) 0 0 - 1.00| < 0.005 ∧ |(Kᵀ * S * K) 0 1 - 2.60| < 0.005 ∧
      |(Kᵀ * S * K) 1 0 - 2.60| < 0.005 ∧ |(Kᵀ * S * K) 1 1 - 6.76| < 0.005 ∧
      |Shf 1 1 - 1.60| < 0.005 ∧ (∀ i j, Shf i j ≤ Shf 1 1) ∧
      (∃ Ξ : Matrix (Fin 2) (Fin 2) ℝ, Ξ = (A + B * K) * Ξ * (A + B * K)ᵀ + Wt) ∧
      ∀ Ξ : Matrix (Fin 2) (Fin 2) ℝ, Ξ = (A + B * K) * Ξ * (A + B * K)ᵀ + Wt →
        |trace ((Q + Kᵀ * R * K) * Ξ) - 16.653| < 0.0005 ∧ |trace (Q * Shf) - 0.769| < 0.0005 ∧
        trace ((Q + Kᵀ * R * K) * Ξ) + trace (Q * Shf) =
          trace (W * P) + trace (Kᵀ * S * K * Shf) := by
  intro A B C Q R W V Z τ Sh M L Shf Wt
  obtain ⟨hτ4, hτp, hτl, hτu, hτ2l, hτ2u, hτ3l, hτ3u⟩ := di_tau
  have hSh : Sh = diSh τ := rfl
  have hM : M = !![τ ^ 3 / 2 - τ ^ 2 / 2; τ ^ 2 / 2 - τ / 2] := di_M τ hτ4
  have hL : L = !![τ ^ 3 / 2 - τ / 2; τ ^ 2 / 2 - τ / 2] := by
    change A * M = _
    rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨htr, hdet⟩ := di_pair τ hτ4
  refine ⟨?_, ?_, ?_, ?_, di_filterARE τ hτ4 hτp hτ3l hτ2u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · change |1 / 2 * τ ^ 2 * (1 + τ) - 3.3306| < 0.00005
    rw [abs_lt]; constructor <;> linarith
  · change |1 / 2 * τ * (1 + τ) - 2.0810| < 0.00005
    rw [abs_lt]; constructor <;> linarith
  · change |1 + τ - 2.6005| < 0.00005
    rw [abs_lt]; constructor <;> linarith
  · simp only [L, M, kfGain, Matrix.mul_assoc]
  · rw [hL, abs_lt]; simp; constructor <;> linarith
  · rw [hL, abs_lt]; simp; constructor <;> linarith
  · refine ⟨⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩, ?_, ?_, ?_⟩
    · change spectrum ℂ (toℂ (A - A * M * C)) = _
      rw [show A - A * M * C = _ from di_ALC τ hτ4]; exact di_spectrum_pair _ _ _ htr hdet
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  · exact ⟨diP τ, di_DARE τ hτ4 hτp hτ3l hτ2u⟩
  · intro P hP K S Acl
    obtain rfl : P = diP τ := di_unique τ hτ4 hτp hτ3l hτ2u P hP
    obtain ⟨hAB, hAC, hACQ, hAG⟩ := di_ctrl
    have hK : K = !![-(τ ^ 2 / 2 - τ / 2), -(τ ^ 3 / 2 - τ / 2)] := di_K τ hτ4
    have hABK : A + B * K = !![1, 1; -(τ ^ 2 / 2 - τ / 2), 1 - (τ ^ 3 / 2 - τ / 2)] := di_ABK τ hτ4
    have hSm : S = !![1 / 2 * τ ^ 2 * (1 + τ) + 1] := di_S τ
    have hShf : Shf = !![τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2; τ ^ 2 / 2 - τ / 2, τ] :=
      di_Shf τ hτ4
    have hKSK : Kᵀ * S * K = !![1, 1 + τ; 1 + τ, (1 + τ) ^ 2] := di_KSK τ hτ4
    obtain ⟨htr2, hdet2⟩ := di_pair2 τ hτ4
    have hspec : spectrum ℂ (toℂ (A + B * K)) =
        {(⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩ : ℂ),
          starRingEnd ℂ ⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩} := by
      rw [hABK]; exact di_spectrum_pair _ _ _ htr2 hdet2
    have hspecL : spectrum ℂ (toℂ (A - L * C)) =
        {(⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩ : ℂ),
          starRingEnd ℂ ⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩} := by
      change spectrum ℂ (toℂ (A - A * M * C)) = _
      rw [show A - A * M * C = _ from di_ALC τ hτ4]; exact di_spectrum_pair _ _ _ htr hdet
    have hX : (1 - M * C) * A = !![1 - τ ^ 3 / 2 + τ ^ 2 / 2, 1 - τ ^ 3 / 2 + τ ^ 2 / 2;
        -(τ ^ 2 / 2) + τ / 2, 1 - τ ^ 2 / 2 + τ / 2] := by
      rw [hM]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring
    have hcp : ((1 - M * C) * A).charpoly = (A + B * K).charpoly := by
      have ht : ((1 - M * C) * A).trace = (A + B * K).trace := by
        rw [hX, hABK]; simp [Matrix.trace_fin_two]; ring
      have hd : ((1 - M * C) * A).det = (A + B * K).det := by
        rw [hX, hABK]; simp [Matrix.det_fin_two]; ring
      rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd]
    have hcl : Acl.charpoly = (A + B * K).charpoly ^ 2 := by
      change (fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A)).charpoly = _
      rw [Matrix.charpoly_fromBlocks_zero₂₁, hcp, sq]
    have hShA : IsStabilizingFilterARE A C W V Sh := di_filterARE τ hτ4 hτp hτ3l hτ2u
    have hQC2 : Q = (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
    have hWG : W = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 0, 1])ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, Matrix.mul_apply, Fin.sum_univ_two]
    have hQ : Q.PosSemidef := by
      rw [hQC2]
      simpa using lqr_psd_conj Matrix.PosSemidef.one (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
    have hW : W.PosSemidef := by
      have : W = (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 * !![0, 0; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [W, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this]; exact lqr_psd_conj Matrix.PosSemidef.one _
    have hps := perstep A B C Q R W V hQ Matrix.PosDef.one hW Matrix.PosDef.one (diP τ) hP.1 hP.2 Sh
      hShA
    have htWP : (W * diP τ).trace = 1 / 2 * τ ^ 2 * (1 + τ) := by
      simp [W, diP, Matrix.trace_fin_two]
    have htKS : (Kᵀ * S * K * Shf).trace = 5 * τ ^ 3 / 2 + 3 * τ ^ 2 / 2 := by
      rw [hKSK, hShf]; simp [Matrix.trace_fin_two]; ring
    have hPe : ∀ i j, diP τ i j = !![1 + τ, 1 / 2 * τ * (1 + τ); 1 / 2 * τ * (1 + τ),
        1 / 2 * τ ^ 2 * (1 + τ)] i j := fun _ _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨(2 - τ ^ 3 / 2 + τ / 2) / 2, (τ - 1) / 2⟩, hspec, ?_, ?_⟩,
      by rw [hspec, hspecL], ?_, ?_, ?_, (di_ZShZ τ).symm,
      di_spec_sq _ _ (by rw [Matrix.charpoly_reindex, hcl]), hcl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change |1 + τ - 2.600| < 0.0005
      rw [abs_lt]; constructor <;> linarith
    · change |1 / 2 * τ * (1 + τ) - 2.081| < 0.0005
      rw [abs_lt]; constructor <;> linarith
    · change |1 / 2 * τ * (1 + τ) - 2.081| < 0.0005
      rw [abs_lt]; constructor <;> linarith
    · change |1 / 2 * τ ^ 2 * (1 + τ) - 3.331| < 0.0005
      rw [abs_lt]; constructor <;> linarith
    · rw [hK, abs_lt]; simp; constructor <;> linarith
    · rw [hK, abs_lt]; simp; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
    · change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * diAᵀ *
        !![0, 1; 1, 0] = !![1, 1; 0, 1]
      rw [di_At]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * diCᵀ =
        !![0; 1]
      rw [di_Ct]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 0, 1] * !![0, 1; 1, 0] =
        !![1, 0; 0, 0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro μ hμ
      rw [hspec] at hμ
      rcases hμ with rfl | hμ
      · exact di_norm_approx τ hτ2l hτ2u hτ3l hτ3u _ (di_norm_pair τ hτ4)
      · rw [Set.mem_singleton_iff] at hμ; rw [hμ, Complex.norm_conj]
        exact di_norm_approx τ hτ2l hτ2u hτ3l hτ3u _ (di_norm_pair τ hτ4)
    · rw [Matrix.charpoly_fin_two]
      have ht : A.trace = 2 := by simp [A, Matrix.trace_fin_two]; norm_num
      have hd : A.det = 1 := by simp [A, Matrix.det_fin_two]
      rw [ht, hd]; simp only [map_one, map_ofNat]; ring
    · exact di_M2 τ hτ4
    · rw [hM, abs_lt]; simp; constructor <;> linarith
    · rw [hM, abs_lt]; simp; constructor <;> linarith
    · rw [hShf, abs_lt]; simp; constructor <;> linarith
    · rw [hShf, abs_lt]; simp; constructor <;> linarith
    · rw [hShf, abs_lt]; simp; constructor <;> linarith
    · rw [hShf, abs_lt]; simp; constructor <;> linarith
    · rw [hShf]; simp
    · rw [hSm]; ext i j; fin_cases i; fin_cases j; simp [diP]; ring
    · rw [hSm, abs_lt]; simp; constructor <;> linarith
    · rw [hSm]
      change _ = diC * diSh τ * diCᵀ + 1
      rw [di_Ct]; ext i j; fin_cases i; fin_cases j; simp [diSh]
    · rw [htWP, abs_lt]; constructor <;> linarith
    · rw [htKS, abs_lt]; constructor <;> linarith
    · intro μ₀ S₀ x₀ w v hgm
      obtain ⟨-, -, hinf, -⟩ := average A B C Q R hQ Matrix.PosDef.one W V _ _ hQC2 hWG hAB hACQ hAC
        hAG (diP τ) hP Sh hShA μ₀ S₀ x₀ w v hgm
      exact ⟨_, hinf, rfl, by rw [htWP, htKS, abs_lt]; constructor <;> linarith⟩
    · rw [hKSK, abs_lt]; simp; norm_num
    · rw [hKSK, abs_lt]; simp; constructor <;> linarith
    · rw [hKSK, abs_lt]; simp; constructor <;> linarith
    · rw [hKSK, abs_lt]; simp; constructor <;> linarith
    · rw [hShf, abs_lt]; simp; constructor <;> linarith
    · intro i j; rw [hShf]; fin_cases i <;> fin_cases j <;> simp <;> nlinarith
    · exact hps.2.1.exists
    · intro Ξ hΞ
      obtain ⟨e1, e2⟩ := hps.2.2 Ξ hΞ
      have hq : (Q * Shf).trace = τ ^ 3 / 2 - τ ^ 2 / 2 := by
        rw [hShf]; simp [Q, Matrix.trace_fin_two]
      rw [hq] at e1 e2 ⊢
      rw [htWP, htKS] at e2
      have e : ((Q + Kᵀ * R * K) * Ξ).trace = 5 * τ ^ 3 / 2 + 5 * τ ^ 2 / 2 := by
        linear_combination e1 + e2
      refine ⟨?_, ?_, by rw [htWP, htKS]; linear_combination e1 + e2⟩
      · rw [e, abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith

/-- `l26:pro:placement` The stationary LQG controller is the current-observer-based controller of
l18:def:dt(ii) with feedback gain `K` and `M` in place of the observer gain, and its closed loop has
error matrix `(I - MC)A`. If `m = p = 1`, `(A, B)` controllable and `(A, C)` observable, then `K` is
the unique gain placing the eigenvalues of `A + BK` where the LQG regulator puts them, and `L = AM`
the unique gain placing those of `A - LC` where the LQG filter puts them.
DECISION: "is the current-observer-based controller" is: along the closed loop,
`x̂(t+1 ∣ t+1) = x̄(t+1) + M(y(t+1) - Cx̄(t+1))`, `x̄(t+1) = Ax̂(t ∣ t) + Bu(t)`,
`u(t) = Kx̂(t ∣ t)`;
the closed loop with error matrix `(I - MC)A` is l26:pro:closedloop (the exercise is not
formalized); "places the eigenvalues where … puts them, with multiplicity" is equality of
characteristic polynomials; controllable / observable are the discrete-time rank conditions; the
Ackermann sentence restates the uniqueness and is not formalized separately. -/
theorem placement [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (_hSh : IsStabilizingFilterARE A C W V Sh) :
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    (∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ), IsGaussMarkov W V μ₀ S₀ x₀ w v →
      ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
        let y := gmOutput C (stochTraj A B 0 x₀ w u) v
        let xh : ℕ → Ω → Fin n → ℝ := fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
          (fun j => y j ω) t
        let xf : ℕ → Ω → Fin n → ℝ := fun t ω => xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)
        ∀ t ω, u t ω = K *ᵥ xf t ω ∧
          xf (t + 1) ω = (A *ᵥ xf t ω + B *ᵥ u t ω) +
            M *ᵥ (y (t + 1) ω - C *ᵥ (A *ᵥ xf t ω + B *ᵥ u t ω))) ∧
    (m = 1 → p = 1 → (ctrbMatrix A B).rank = n → (obsMatrix A C).rank = n →
      (∀ K' : Matrix (Fin m) (Fin n) ℝ, (A + B * K').charpoly = (A + B * K).charpoly → K' = K) ∧
      ∀ L' : Matrix (Fin n) (Fin p) ℝ, (A - L' * C).charpoly = (A - A * M * C).charpoly →
        L' = A * M) :=
  LinearSystems.lqg_placement A B C Q R _hQ _hR W V P _hP Sh _hSh

/-- Helper (l26:ex:deadbeat): `stein_iter`. -/
lemma stein_iter {k : ℕ} (A G Ξ : Matrix (Fin k) (Fin k) ℝ) (h : Ξ = A * Ξ * Aᵀ + G)
    (N : ℕ) :
    Ξ = (∑ j ∈ Finset.range N, A ^ j * G * Aᵀ ^ j) + A ^ N * Ξ * Aᵀ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    conv_lhs => rw [ih]
    conv_lhs => rw [h]
    rw [pow_succ, pow_succ']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel

/-- Helper (l26:ex:deadbeat): `Acl4`. -/
noncomputable abbrev Acl4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1; -1, -1, 1, 1; 0, 0, 0, 0; 0, 0, -1, 0]

/-- Helper (l26:ex:deadbeat): `G4`. -/
noncomputable abbrev G4 : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 0, 1; 1, 0, 1; 0, 0, -1; -1, 1, -1]

/-- Helper (l26:ex:deadbeat): `D3`. -/
noncomputable abbrev D3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Helper (l26:ex:deadbeat): `Acl2`. -/
lemma Acl2 : Acl4 ^ 2 = !![0, 0, 1, 2; 0, 0, -3, -2; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Helper (l26:ex:deadbeat): `Acl3`. -/
lemma Acl3 : Acl4 ^ 3 = !![0, 0, -2, 0; 0, 0, 2, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  rw [pow_succ, Acl2]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Helper (l26:ex:deadbeat): `Acl4_pow`. -/
lemma Acl4_pow : Acl4 ^ 4 = 0 := by
  rw [show Acl4 ^ 4 = Acl4 ^ 2 * Acl4 ^ 2 by rw [← pow_add], Acl2]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]

/-- Helper (l26:ex:deadbeat): `GDG`. -/
lemma GDG : G4 * D3 * G4ᵀ = !![1, 1, -1, -1; 1, 1, -1, -1; -1, -1, 1, 1; -1, -1, 1, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]

/-- Helper (l26:ex:deadbeat): `T1`. -/
lemma T1 : Acl4ᵀ = !![1, -1, 0, 0; 1, -1, 0, 0; 1, 1, 0, -1; 1, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

/-- Helper (l26:ex:deadbeat): `T2`. -/
lemma T2 :
    (!![0, 0, 1, 2; 0, 0, -3, -2; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)ᵀ =
    !![0, 0, 0, 0; 0, 0, 0, 0; 1, -3, 0, 0; 2, -2, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

/-- Helper (l26:ex:deadbeat): `T3`. -/
lemma T3 :
    (!![0, 0, -2, 0; 0, 0, 2, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)ᵀ =
    !![0, 0, 0, 0; 0, 0, 0, 0; -2, 2, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]

/-- Helper (l26:ex:deadbeat): `Xi_sum`. -/
lemma Xi_sum :
    (!![19, -21, -1, -1; -21, 51, -1, -5; -1, -1, 1, 1; -1, -5, 1, 3] : Matrix (Fin 4) (Fin 4) ℝ) =
    ∑ j ∈ Finset.range 4, Acl4 ^ j * (G4 * D3 * G4ᵀ) * Acl4ᵀ ^ j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← Matrix.transpose_pow, Acl2, Acl3,
    pow_zero, pow_one, zero_add, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, GDG, T2, T3]
  rw [T1]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num

/-- Helper (l26:ex:deadbeat): `spec_sq_zero`. -/
lemma spec_sq_zero {k : ℕ} (N : Matrix (Fin k) (Fin k) ℂ) (h : N * N = 0) (hN : N ≠ 0) :
    spectrum ℂ N = {0} := by
  ext z
  simp only [spectrum.mem_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra hz0
    apply hz
    refine (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (B := z⁻¹ • 1 + (z⁻¹ * z⁻¹) • N) ?_)
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      smul_mul_smul_comm, smul_mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul, h, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, smul_zero, mul_inv_cancel₀ hz0, one_smul,
      show z * (z⁻¹ * z⁻¹) = z⁻¹ by field_simp]
    abel
  · rintro rfl hu
    rw [map_zero, zero_sub, IsUnit.neg_iff] at hu
    apply hN
    obtain ⟨u, rfl⟩ := hu
    have : (u : Matrix (Fin k) (Fin k) ℂ) = u⁻¹ * (u * u) := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [this, h, Matrix.mul_zero]

/-- Helper (l26:ex:deadbeat): `toℂ_mul`. -/
lemma toℂ_mul {k l q : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) (Y : Matrix (Fin l) (Fin q) ℝ) :
    toℂ (X * Y) = toℂ X * toℂ Y := by
  simp only [toℂ]
  exact Matrix.map_mul (f := Complex.ofRealHom)

lemma di_unique_filter (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) (Sh : Matrix (Fin 2) (Fin 2) ℝ)
    (hSh : IsStabilizingFilterARE diA diC !![0, 0; 0, 1] 1 Sh) : Sh = diSh τ := by
  obtain ⟨-, hAC, -, hAG⟩ := di_ctrl
  have hW : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 0, 1])ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
      ]
  obtain ⟨-, Sh0, -, -, -, -, -, u, -⟩ :=
    kalman_steady_state diA diC (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 Matrix.PosDef.one hAC
      hAG
  rw [← hW] at u
  exact (u Sh hSh).trans (u _ (di_filterARE τ hτ4 hτp h3 h2)).symm

/-- The stationary covariance of `l26:ex:deadbeat` for the optimal gains, as a function of `τ`. -/
noncomputable def dbXi (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![49 * τ ^ 3 / 34 + 69 * τ ^ 2 / 34 + 9 * τ / 17 + 4 / 17,
      -9 * τ ^ 3 / 68 - 19 * τ ^ 2 / 34 - 21 * τ / 68 - 8 / 17, 0, 0;
    -9 * τ ^ 3 / 68 - 19 * τ ^ 2 / 34 - 21 * τ / 68 - 8 / 17,
      9 * τ ^ 3 / 34 + 2 * τ ^ 2 / 17 + 21 * τ / 34 + 16 / 17, 0, 0;
    0, 0, τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2;
    0, 0, τ ^ 2 / 2 - τ / 2, τ]

/-- The optimal closed-loop matrix of `l26:ex:deadbeat`. -/
noncomputable def dbAcl (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 3 / 2 - τ ^ 2 / 2;
    -(τ ^ 2 / 2 - τ / 2), 1 - (τ ^ 3 / 2 - τ / 2), τ ^ 2 / 2 - τ / 2, τ ^ 2 / 2 - τ / 2;
    0, 0, 1 - τ ^ 3 / 2 + τ ^ 2 / 2, 1 - τ ^ 3 / 2 + τ ^ 2 / 2;
    0, 0, -(τ ^ 2 / 2) + τ / 2, 1 - τ ^ 2 / 2 + τ / 2]

/-- The optimal closed-loop noise matrix of `l26:ex:deadbeat`. -/
noncomputable def dbG (τ : ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  !![τ ^ 3 / 2 - τ ^ 2 / 2, 0, τ ^ 3 / 2 - τ ^ 2 / 2;
    τ ^ 2 / 2 - τ / 2, 0, τ ^ 2 / 2 - τ / 2;
    1 - (τ ^ 3 / 2 - τ ^ 2 / 2), 0, -(τ ^ 3 / 2 - τ ^ 2 / 2);
    -(τ ^ 2 / 2 - τ / 2), 1, -(τ ^ 2 / 2 - τ / 2)]

lemma db_blocks (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    kfGain diC 1 (diSh τ) * diC * diA = !![τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 3 / 2 - τ ^ 2 / 2;
      τ ^ 2 / 2 - τ / 2, τ ^ 2 / 2 - τ / 2] ∧
    (1 - kfGain diC 1 (diSh τ) * diC) * diA =
      !![1 - τ ^ 3 / 2 + τ ^ 2 / 2, 1 - τ ^ 3 / 2 + τ ^ 2 / 2;
      -(τ ^ 2 / 2) + τ / 2, 1 - τ ^ 2 / 2 + τ / 2] ∧
    kfGain diC 1 (diSh τ) * diC = !![τ ^ 3 / 2 - τ ^ 2 / 2, 0; τ ^ 2 / 2 - τ / 2, 0] ∧
    1 - kfGain diC 1 (diSh τ) * diC = !![1 - (τ ^ 3 / 2 - τ ^ 2 / 2), 0; -(τ ^ 2 / 2 - τ / 2), 1] ∧
    -kfGain diC 1 (diSh τ) = !![-(τ ^ 3 / 2 - τ ^ 2 / 2); -(τ ^ 2 / 2 - τ / 2)] := by
  rw [di_M τ hτ4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

lemma db_Acl (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diA + diB * lqrGain diA diB 1 (diP τ)) (kfGain diC 1 (diSh τ) * diC * diA) 0
        ((1 - kfGain diC 1 (diSh τ) * diC) * diA)) = dbAcl τ := by
  obtain ⟨h1, h2, -⟩ := db_blocks τ hτ4
  rw [di_ABK τ hτ4, h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma db_G (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (kfGain diC 1 (diSh τ) * diC) (kfGain diC 1 (diSh τ))
        (1 - kfGain diC 1 (diSh τ) * diC) (-kfGain diC 1 (diSh τ))) = dbG τ := by
  obtain ⟨-, -, h3, h4, h5⟩ := db_blocks τ hτ4
  rw [h4, h5, h3, di_M τ hτ4]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma db_D :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply] <;> rfl

lemma db_Aclt (τ : ℝ) : (dbAcl τ)ᵀ =
    !![1, -(τ ^ 2 / 2 - τ / 2), 0, 0;
      1, 1 - (τ ^ 3 / 2 - τ / 2), 0, 0;
      τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2, 1 - τ ^ 3 / 2 + τ ^ 2 / 2, -(τ ^ 2 / 2) + τ / 2;
      τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2, 1 - τ ^ 3 / 2 + τ ^ 2 / 2,
        1 - τ ^ 2 / 2 + τ / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma db_Gt (τ : ℝ) : (dbG τ)ᵀ =
    !![τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2, 1 - (τ ^ 3 / 2 - τ ^ 2 / 2), -(τ ^ 2 / 2 - τ / 2);
      0, 0, 0, 1;
      τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 2 / 2 - τ / 2, -(τ ^ 3 / 2 - τ ^ 2 / 2),
        -(τ ^ 2 / 2 - τ / 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma db_stein (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    dbXi τ = dbAcl τ * dbXi τ * (dbAcl τ)ᵀ +
      dbG τ * (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * (dbG τ)ᵀ := by
  rw [db_Aclt, db_Gt]
  ext i j; fin_cases i <;> fin_cases j
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 5/8 + τ ^ 4/8 - τ ^ 2/4) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 4/8 + τ ^ 3/8 + 9 * τ ^ 2/136 + 25 * τ/136 + 4/17) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 5/8 - τ ^ 4/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 4/8 - τ ^ 3/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 4/8 + τ ^ 3/8 + 9 * τ ^ 2/136 + 25 * τ/136 + 4/17) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination
      (-9 * τ ^ 5/136 + 5 * τ ^ 4/136 - 49 * τ ^ 3/136 + 37 * τ ^ 2/136 + 2 * τ/17) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 4/8 - τ ^ 3/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 3/8 - τ ^ 2/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 5/8 - τ ^ 4/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 4/8 - τ ^ 3/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 5/8 + τ ^ 4/8 + τ ^ 2/4) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 4/8 + τ ^ 3/8 + τ/4) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 4/8 - τ ^ 3/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (τ ^ 3/8 - τ ^ 2/8) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 4/8 + τ ^ 3/8 + τ/4) * hτ4
  · simp [dbXi, dbAcl, dbG]
    linear_combination (-τ ^ 3/8 + τ ^ 2/8 + 1/4) * hτ4

lemma db_schur (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) : IsSchur (dbAcl τ) := by
  have hS := (di_DARE τ hτ4 hτp h3 h2).2
  obtain ⟨-, hX, -⟩ := db_blocks τ hτ4
  have hcp : ((1 - kfGain diC 1 (diSh τ) * diC) * diA).charpoly =
      (diA + diB * lqrGain diA diB 1 (diP τ)).charpoly := by
    have ht : ((1 - kfGain diC 1 (diSh τ) * diC) * diA).trace =
        (diA + diB * lqrGain diA diB 1 (diP τ)).trace := by
      rw [hX, di_ABK τ hτ4]; simp [Matrix.trace_fin_two]; ring
    have hd : ((1 - kfGain diC 1 (diSh τ) * diC) * diA).det =
        (diA + diB * lqrGain diA diB 1 (diP τ)).det := by
      rw [hX, di_ABK τ hτ4]; simp [Matrix.det_fin_two]; ring
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, ht, hd]
  intro μ hμ
  rw [← db_Acl τ hτ4, di_spec_sq _ (diA + diB * lqrGain diA diB 1 (diP τ)) (by
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, hcp]; ring)] at hμ
  exact hS μ hμ

lemma db_unique (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) (Ξ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΞ : Ξ = dbAcl τ * Ξ * (dbAcl τ)ᵀ +
      dbG τ * (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * (dbG τ)ᵀ) :
    Ξ = dbXi τ := by
  have hS := db_schur τ hτ4 hτp h3 h2
  have hSt : IsSchur (dbAcl τ)ᵀ := fun μ hμ => hS μ (by rwa [spectrum_toℂ_transpose] at hμ)
  have h := eq_zero_of_stein_homog (M := (dbAcl τ)ᵀ) (D := Ξ - dbXi τ) hSt (by
    rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [hΞ, db_stein τ hτ4]
    abel)
  exact sub_eq_zero.1 h

lemma di_QW :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, 0] ∧
    (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 0; 0, 1])ᵀ := by
  have hQC : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, hQC, ?_⟩
  · rw [hQC]
    simpa using lqr_psd_conj Matrix.PosSemidef.one (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma di_Jval (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    trace ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * diP τ) +
      trace ((lqrGain diA diB 1 (diP τ))ᵀ * (1 + diBᵀ * diP τ * diB) * lqrGain diA diB 1 (diP τ) *
        (diSh τ - kfGain diC 1 (diSh τ) * diC * diSh τ)) =
      1 / 2 * τ ^ 2 * (1 + τ) + (5 * τ ^ 3 / 2 + 3 * τ ^ 2 / 2) := by
  rw [di_KSK τ hτ4, di_Shf τ hτ4]
  simp [diP, Matrix.trace_fin_two]
  ring

lemma db_Xi11 (τ : ℝ) (hl : 1.60048518 < τ) (hu : τ < 1.60048519) (h2l : 2.5615528125 < τ ^ 2)
    (h2u : τ ^ 2 < 2.561552813) (h3l : 4.0997273 < τ ^ 3) (h3u : τ ^ 3 < 4.0997274) :
    |dbXi τ 1 1 - 3.3| < 0.05 := by
  norm_num [dbXi, abs_lt]
  constructor <;> linarith

lemma db_block [IsProbabilityMeasure (volume : Measure Ω)] (P Sh : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : IsStabilizingDARESolution diA diB !![1, 0; 0, 0] 1 P)
    (hSh : IsStabilizingFilterARE diA diC !![0, 0; 0, 1] 1 Sh) :
    let K := lqrGain diA diB 1 P
    let M := kfGain diC 1 Sh
    let Acl : Matrix (Fin 4) (Fin 4) ℝ := reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diA + diB * K) (M * diC * diA) 0 ((1 - M * diC) * diA))
    let Gcl : Matrix (Fin 4) (Fin 3) ℝ := reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (M * diC) M (1 - M * diC) (-M))
    let D : Matrix (Fin 3) (Fin 3) ℝ := reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (∃ J : ℝ, (∀ (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Ω → Fin 2 → ℝ)
        (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ),
        IsGaussMarkov !![0, 0; 0, 1] 1 μ₀ S₀ x₀ w v →
        ∀ (ξ : Fin 2 → ℝ) (u : ℕ → Ω → Fin 1 → ℝ),
          IsStationaryLQGInput diA diB diC K M ξ x₀ w v u →
          avgCost !![1, 0; 0, 0] 1 (stochTraj diA diB 0 x₀ w u) u = (J : EReal)) ∧
      |J - 17.4| < 0.05) ∧
    (∃ Ξ : Matrix (Fin 4) (Fin 4) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * D * Gclᵀ) ∧
    ∀ Ξ : Matrix (Fin 4) (Fin 4) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * D * Gclᵀ → |Ξ 1 1 - 3.3| < 0.05 := by
  intro K M Acl Gcl D
  obtain ⟨hτ4, hτp, hτl, hτu, hτ2l, hτ2u, hτ3l, hτ3u⟩ := di_tau
  obtain rfl : P = diP _ := di_unique _ hτ4 hτp hτ3l hτ2u P hP
  obtain rfl : Sh = diSh _ := di_unique_filter _ hτ4 hτp hτ3l hτ2u Sh hSh
  obtain ⟨hAB, hAC, hACQ, hAG⟩ := di_ctrl
  obtain ⟨hQ, hQC, hWG⟩ := di_QW
  have hA : Acl = dbAcl _ := db_Acl _ hτ4
  have hG : Gcl = dbG _ := db_G _ hτ4
  have hD : D = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := db_D
  refine ⟨⟨_, fun μ₀ S₀ x₀ w v hgm ξ u hu =>
      ((average diA diB diC _ 1 hQ Matrix.PosDef.one _ 1 _ _ hQC hWG hAB hACQ hAC hAG _ hP _ hSh
        μ₀ S₀ x₀ w v hgm).2.1 ξ u hu).2.1, ?_⟩,
    ⟨dbXi _, by rw [hA, hG, hD]; exact db_stein _ hτ4⟩, fun Ξ hΞ => ?_⟩
  · rw [di_Jval _ hτ4, abs_lt]; constructor <;> linarith
  · rw [hA, hG, hD] at hΞ
    rw [db_unique _ hτ4 hτp hτ3l hτ2u Ξ hΞ]
    exact db_Xi11 _ hτl hτu hτ2l hτ2u hτ3l hτ3u

/-- Helper (l26:ex:deadbeat): the stationary covariance of the mixed loop `mx1`. -/
noncomputable def mx1Xi (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2*τ^2 + 2*τ + 1, -τ^2 - τ - 1, 0, 0;
    -τ^2 - τ - 1, τ^2 + 2*τ + 2, 0, 0;
    0, 0, τ^3/2 - τ^2/2, τ^2/2 - τ/2;
    0, 0, τ^2/2 - τ/2, τ]

/-- Helper (l26:ex:deadbeat): the closed-loop matrix of `mx1`. -/
noncomputable def mx1Acl (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, τ ^ 3 / 2 - τ ^ 2 / 2, τ ^ 3 / 2 - τ ^ 2 / 2;
    -1, -1, τ ^ 2 / 2 - τ / 2, τ ^ 2 / 2 - τ / 2;
    0, 0, 1 - τ ^ 3 / 2 + τ ^ 2 / 2, 1 - τ ^ 3 / 2 + τ ^ 2 / 2;
    0, 0, -(τ ^ 2 / 2) + τ / 2, 1 - τ ^ 2 / 2 + τ / 2]

lemma mx1_Aclt (τ : ℝ) : (mx1Acl τ)ᵀ =
    !![1, -1, 0, 0;
      1, -1, 0, 0;
      τ^3/2 - τ^2/2, τ^2/2 - τ/2, -τ^3/2 + τ^2/2 + 1, -τ^2/2 + τ/2;
      τ^3/2 - τ^2/2, τ^2/2 - τ/2, -τ^3/2 + τ^2/2 + 1, -τ^2/2 + τ/2 + 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mx1Acl] <;> ring

lemma mx1_stein (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    mx1Xi τ = mx1Acl τ * mx1Xi τ * (mx1Acl τ)ᵀ +
      dbG τ * (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * (dbG τ)ᵀ := by
  rw [mx1_Aclt, db_Gt]
  ext i j; fin_cases i <;> fin_cases j
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^5/8 + τ^4/8 - τ^2/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^4/8 + τ^3/8 - τ/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^5/8 - τ^4/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^4/8 - τ^3/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^4/8 + τ^3/8 - τ/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^3/8 + τ^2/8 - 1/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^4/8 - τ^3/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^3/8 - τ^2/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^5/8 - τ^4/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^4/8 - τ^3/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^5/8 + τ^4/8 + τ^2/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^4/8 + τ^3/8 + τ/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^4/8 - τ^3/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (τ^3/8 - τ^2/8) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^4/8 + τ^3/8 + τ/4) * hτ4
  · simp [mx1Xi, mx1Acl, dbG]
    linear_combination (-τ^3/8 + τ^2/8 + 1/4) * hτ4

noncomputable def mx1H (_τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 2, 1, 0;
    2, 4, 0, 0;
    1, 0, 1, 0;
    0, 0, 0, 0]

lemma mx1_KK (_τ : ℝ) : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
    (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ) = !![2, 2; 2, 4] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

lemma mx1_trace (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    trace (mx1H τ * mx1Xi τ) = τ^3/2 + 7*τ^2/2 + 8*τ + 6 := by
  simp [Matrix.trace, mx1H, mx1Xi, Fin.sum_univ_four]
  linear_combination (0) * hτ4

/-- Helper (l26:ex:deadbeat): the stationary covariance of the mixed loop `mx2`. -/
noncomputable def mx2Xi (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![τ^3/2 + 3*τ^2/2 + 2*τ + 2, -τ^2/2 - 3*τ/2, -1, -1;
    -τ^2/2 - 3*τ/2, τ^3 + 2*τ^2 + τ + 3, -1, -τ^3/2 - τ^2/2 + τ - 2;
    -1, -1, 1, 1;
    -1, -τ^3/2 - τ^2/2 + τ - 2, 1, 3]

/-- Helper (l26:ex:deadbeat): the closed-loop matrix of `mx2`. -/
noncomputable def mx2Acl (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
    -(τ ^ 2 / 2 - τ / 2), 1 - (τ ^ 3 / 2 - τ / 2), 1, 1;
    0, 0, 0, 0;
    0, 0, -1, 0]

lemma mx2_Aclt (τ : ℝ) : (mx2Acl τ)ᵀ =
    !![1, -τ^2/2 + τ/2, 0, 0;
      1, -τ^3/2 + τ/2 + 1, 0, 0;
      1, 1, 0, -1;
      1, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mx2Acl] <;> ring

noncomputable def mx2G : Matrix (Fin 4) (Fin 3) ℝ :=
  !![1, 0, 1;
    1, 0, 1;
    0, 0, -1;
    -1, 1, -1]

lemma mx2_Gt : mx2Gᵀ =
    !![1, 1, 0, -1;
      0, 0, 0, 1;
      1, 1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mx2G]

lemma mx2_stein (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    mx2Xi τ = mx2Acl τ * mx2Xi τ * (mx2Acl τ)ᵀ +
      mx2G * (!![0, 0, 0; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) * (mx2G)ᵀ := by
  rw [mx2_Aclt, mx2_Gt]
  ext i j; fin_cases i <;> fin_cases j
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (0) * hτ4
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (τ^2/4 + 3*τ/4 + 1/2) * hτ4
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (τ^2/4 + 3*τ/4 + 1/2) * hτ4
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (-τ^5/4 - τ^4/2 + τ^3/8 + 5*τ^2/8 + 1/4) * hτ4
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (0) * hτ4
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (0) * hτ4
  · simp [mx2Xi, mx2Acl, mx2G]
  · simp [mx2Xi, mx2Acl, mx2G]
    linear_combination (0) * hτ4

noncomputable def mx2H (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![τ^4/4 - τ^3/2 + τ^2/4 + 1, τ^5/4 - τ^4/4 - τ^3/4 + τ^2/4, 1, 0;
    τ^5/4 - τ^4/4 - τ^3/4 + τ^2/4, τ^6/4 - τ^4/2 + τ^2/4, 0, 0;
    1, 0, 1, 0;
    0, 0, 0, 0]

lemma mx2_KK (τ : ℝ) : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
    (!![-(τ ^ 2 / 2 - τ / 2), -(τ ^ 3 / 2 - τ / 2)] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ *
      (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (!![-(τ ^ 2 / 2 - τ / 2), -(τ ^ 3 / 2 - τ / 2)] : Matrix (Fin 1) (Fin 2) ℝ) =
    !![τ^4/4 - τ^3/2 + τ^2/4 + 1, τ^5/4 - τ^4/4 - τ^3/4 + τ^2/4;
      τ^5/4 - τ^4/4 - τ^3/4 + τ^2/4, τ^6/4 - τ^4/2 + τ^2/4] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

lemma mx2_trace (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    trace (mx2H τ * mx2Xi τ) = τ^3/2 + 7*τ^2/2 + 8*τ + 6 := by
  simp [Matrix.trace, mx2H, mx2Xi, Fin.sum_univ_four]
  linear_combination (τ^5/4 + τ^4/2 - τ^3/8 - τ^2/8 + 3*τ/2 + 5/4) * hτ4

lemma isSchur_of_charpoly_eq' {k : ℕ} {X Y : Matrix (Fin k) (Fin k) ℝ}
    (h : X.charpoly = Y.charpoly) (hY : IsSchur Y) : IsSchur X := by
  have hc : ∀ (Z : Matrix (Fin k) (Fin k) ℝ),
      (toℂ Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro Z
    have : toℂ Z = Z.map Complex.ofRealHom := by ext i j; simp [toℂ]
    rw [this, Matrix.charpoly_map]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, h, ← hc,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  exact hY μ hμ

lemma isSchur_blocks {k : ℕ} (X Z Y : Matrix (Fin k) (Fin k) ℝ) (hX : IsSchur X)
    (hY : IsSchur Y) : IsSchur (reindex finSumFinEquiv finSumFinEquiv (fromBlocks X Z 0 Y)) := by
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (toℂ Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : toℂ Z = Z.map Complex.ofRealHom := by ext i k; simp [toℂ]
    rw [this, Matrix.charpoly_map]
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul, Polynomial.root_mul] at hμ
  rcases hμ with h | h
  · exact hX μ (by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
  · exact hY μ (by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)

lemma isSchur_sq_zero {X : Matrix (Fin 2) (Fin 2) ℝ} (h : X * X = 0) : IsSchur X :=
  isSchur_of_isNilpotent ⟨2, by rw [sq, h]⟩

lemma mx1_Acl (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diA + diB * (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ))
        (kfGain diC 1 (diSh τ) * diC * diA) 0 ((1 - kfGain diC 1 (diSh τ) * diC) * diA)) =
      mx1Acl τ := by
  obtain ⟨h1, h2, -⟩ := db_blocks τ hτ4
  have hK : diA + diB * (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ) = !![1, 1; -1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  rw [hK, h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mx1_schur (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) :
    IsSchur (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diA + diB * (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ))
        (kfGain diC 1 (diSh τ) * diC * diA) 0 ((1 - kfGain diC 1 (diSh τ) * diC) * diA))) := by
  refine isSchur_blocks _ _ _ (isSchur_sq_zero ?_) (isSchur_of_charpoly_eq' ?_
    (di_filterARE τ hτ4 hτp h3 h2).2)
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  · rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

lemma mx1_H (τ : ℝ) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
          (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ))
        !![1, 0; 0, 0] !![1, 0; 0, 0] !![1, 0; 0, 0]) = mx1H τ := by
  rw [mx1_KK τ]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mx2_Acl (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diA + diB * lqrGain diA diB 1 (diP τ))
        ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC * diA) 0
        ((1 - (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC) * diA)) = mx2Acl τ := by
  have h1 : (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC * diA = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have h2 : (1 - (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC) * diA = !![0, 0; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [di_ABK τ hτ4, h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mx2_G :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC)
        (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) (1 - (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC)
        (-(!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ))) =
      mx2G := by
  have h1 : (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC = !![1, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have h2 : 1 - (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC = !![0, 0; -1, 1] := by
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have h3 : -(!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) = !![-1; -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [h2, h1, h3]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mx2_schur (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) (hτp : 0 < τ) (h3 : 4.0997273 < τ ^ 3)
    (h2 : τ ^ 2 < 2.561552813) :
    IsSchur (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (diA + diB * lqrGain diA diB 1 (diP τ))
        ((!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC * diA) 0
        ((1 - (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) * diC) * diA))) := by
  refine isSchur_blocks _ _ _ (di_DARE τ hτ4 hτp h3 h2).2 (isSchur_sq_zero ?_)
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma mx2_H (τ : ℝ) (hτ4 : τ ^ 4 = τ ^ 2 + 4) :
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        (lqrGain diA diB 1 (diP τ))ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * lqrGain diA diB 1 (diP τ))
        !![1, 0; 0, 0] !![1, 0; 0, 0] !![1, 0; 0, 0]) = mx2H τ := by
  rw [di_K τ hτ4, mx2_KK τ]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mx_J (τ : ℝ) (hl : 1.60048518 < τ) (hu : τ < 1.60048519) (h2l : 2.5615528125 < τ ^ 2)
    (h2u : τ ^ 2 < 2.561552813) (h3l : 4.0997273 < τ ^ 3) (h3u : τ ^ 3 < 4.0997274) :
    |(τ ^ 3 / 2 + 7 * τ ^ 2 / 2 + 8 * τ + 6) - 29.8| < 0.05 := by
  rw [abs_lt]; constructor <;> linarith

-- Section 2

/-- Helper (l26:ex:deadbeat): the two mixed-gain average costs, `≈ 29.8`. -/
lemma db_mixed [IsProbabilityMeasure (volume : Measure Ω)] (P Sh : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : IsStabilizingDARESolution !![1, 1; 0, 1] !![0; 1] !![1, 0; 0, 0] 1 P)
    (hSh : IsStabilizingFilterARE !![1, 1; 0, 1] !![1, 0] !![0, 0; 0, 1] 1 Sh) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Kdb : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -2]
    let Mdb : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let Jav : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 2) (Fin 1) ℝ → EReal → Prop := fun K M J =>
      ∀ (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Ω → Fin 2 → ℝ)
        (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ), IsGaussMarkov W V μ₀ S₀ x₀ w v →
        ∀ (ξ : Fin 2 → ℝ) (u : ℕ → Ω → Fin 1 → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
          avgCost Q R (stochTraj A B 0 x₀ w u) u = J
    let K := lqrGain A B R P
    let M := kfGain C V Sh
    (∃ J : ℝ, Jav Kdb M J ∧ |J - 29.8| < 0.05) ∧ (∃ J : ℝ, Jav K Mdb J ∧ |J - 29.8| < 0.05) := by
  intro A B C Q R W V Kdb Mdb Jav K M
  obtain ⟨hτ4, hτp, hτl, hτu, hτ2l, hτ2u, hτ3l, hτ3u⟩ := di_tau
  obtain rfl : P = diP _ := di_unique _ hτ4 hτp hτ3l hτ2u P hP
  obtain rfl : Sh = diSh _ := di_unique_filter _ hτ4 hτp hτ3l hτ2u Sh hSh
  have hQs : Qᵀ = Q := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hRs : Rᵀ = R := by simp [R]
  refine ⟨⟨_, fun μ₀ S₀ x₀ w v hgm ξ u hu => ?_, mx_J _ hτl hτu hτ2l hτ2u hτ3l hτ3u⟩,
    ⟨_, fun μ₀ S₀ x₀ w v hgm ξ u hu => ?_, mx_J _ hτl hτu hτ2l hτ2u hτ3l hτ3u⟩⟩
  · obtain ⟨-, -, -, -, -, h6⟩ := closedloop_any A B C Q R W V Kdb M μ₀ S₀ x₀ w v hgm ξ u hu
    have hJ := ((h6 (mx1_schur _ hτ4 hτp hτ3l hτ2u)).2.2 hQs hRs (mx1Xi _) (by
      have := mx1_stein _ hτ4
      rw [← mx1_Acl _ hτ4, ← db_G _ hτ4, ← db_D] at this
      exact this)).1
    have htr := mx1_trace _ hτ4
    rw [← mx1_H] at htr
    rw [hJ]
    exact congrArg (fun r : ℝ => (r : EReal)) htr
  · obtain ⟨-, -, -, -, -, h6⟩ := closedloop_any A B C Q R W V K Mdb μ₀ S₀ x₀ w v hgm ξ u hu
    have hJ := ((h6 (mx2_schur _ hτ4 hτp hτ3l hτ2u)).2.2 hQs hRs (mx2Xi _) (by
      have := mx2_stein _ hτ4
      rw [← mx2_Acl _ hτ4, ← mx2_G, ← db_D] at this
      exact this)).1
    have htr := mx2_trace _ hτ4
    rw [← mx2_H _ hτ4] at htr
    rw [hJ]
    exact congrArg (fun r : ℝ => (r : EReal)) htr


/-- `l26:ex:deadbeat` For the cart of l26:ex:doubleintss, `K_db = [-1, -2]` puts both eigenvalues of
`A + BK_db = [1, 1; -1, -1]` at zero, and `M_db = (1, 1)ᵀ` both eigenvalues of
`(I - M_dbC)A = [0, 0; -1, 0]` at zero. The closed loop with these gains is the displayed `A_cl`,
with `A_cl⁴ = 0`, so its Stein equation is solved by
`Ξ_cl = ∑_{j=0}^3 A_cl^jG_cl diag(W, V)G_clᵀ(A_clᵀ)^j`, which is the displayed matrix, and
`J_av = 157`. The LQG controller has `J_av ≈ 17.4`. The variance of `x̂_{f,2}` is `51` against
`3.3` for the LQG loop; the deadbeat gain with the LQG filter, or the LQG gain with the deadbeat
observer, each gives `J_av ≈ 29.8`.
DECISION: "eigenvalues at zero" is a zero spectrum; `A_cl`, `G_cl` are l26:pro:closedloop's, moved
to `Fin 4`; `J_av` is `avgCost` of the stationary loop `IsStationaryLQGInput` with the given
gains, from every `x̂(0 ∣ -1)` and for every model with these data; the LQG loop uses the
stabilizing solutions of l26:ex:doubleintss; "`3.3`" is the `(2, 2)` entry (the velocity estimate)
of the LQG closed-loop Stein solution; "nine times" and the closing commentary are not
formalized. -/
theorem deadbeat_example [IsProbabilityMeasure (volume : Measure Ω)] :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Kdb : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -2]
    let Mdb : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let Acl : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 2) (Fin 1) ℝ →
        Matrix (Fin 4) (Fin 4) ℝ := fun A' K M =>
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (A' + B * K) (M * C * A') 0 ((1 - M * C) * A'))
    let Gcl : Matrix (Fin 2) (Fin 1) ℝ → Matrix (Fin 4) (Fin 3) ℝ := fun M =>
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (M * C) M (1 - M * C) (-M))
    let D : Matrix (Fin 3) (Fin 3) ℝ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks W 0 0 V)
    let Ξdb : Matrix (Fin 4) (Fin 4) ℝ :=
      !![19, -21, -1, -1; -21, 51, -1, -5; -1, -1, 1, 1; -1, -5, 1, 3]
    let Jav : Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 2) (Fin 1) ℝ → EReal → Prop := fun K M J =>
      ∀ (μ₀ : Fin 2 → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Ω → Fin 2 → ℝ)
        (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ), IsGaussMarkov W V μ₀ S₀ x₀ w v →
        ∀ (ξ : Fin 2 → ℝ) (u : ℕ → Ω → Fin 1 → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
          avgCost Q R (stochTraj A B 0 x₀ w u) u = J
    A + B * Kdb = !![1, 1; -1, -1] ∧ spectrum ℂ (toℂ (A + B * Kdb)) = {0} ∧
    (1 - Mdb * C) * A = !![0, 0; -1, 0] ∧ spectrum ℂ (toℂ ((1 - Mdb * C) * A)) = {0} ∧
    Acl A Kdb Mdb = !![1, 1, 1, 1; -1, -1, 1, 1; 0, 0, 0, 0; 0, 0, -1, 0] ∧
    Acl A Kdb Mdb ^ 4 = 0 ∧
    Ξdb = ∑ j ∈ Finset.range 4,
      Acl A Kdb Mdb ^ j * (Gcl Mdb * D * (Gcl Mdb)ᵀ) * (Acl A Kdb Mdb)ᵀ ^ j ∧
    Ξdb = Acl A Kdb Mdb * Ξdb * (Acl A Kdb Mdb)ᵀ + Gcl Mdb * D * (Gcl Mdb)ᵀ ∧
    (∀ Ξ : Matrix (Fin 4) (Fin 4) ℝ,
      Ξ = Acl A Kdb Mdb * Ξ * (Acl A Kdb Mdb)ᵀ + Gcl Mdb * D * (Gcl Mdb)ᵀ → Ξ = Ξdb) ∧
    Jav Kdb Mdb 157 ∧ Ξdb 1 1 = 51 ∧
    (∃ P Sh : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingDARESolution A B Q R P ∧
      IsStabilizingFilterARE A C W V Sh) ∧
    ∀ (P Sh : Matrix (Fin 2) (Fin 2) ℝ), IsStabilizingDARESolution A B Q R P →
      IsStabilizingFilterARE A C W V Sh →
      let K := lqrGain A B R P
      let M := kfGain C V Sh
      (∃ J : ℝ, Jav K M J ∧ |J - 17.4| < 0.05) ∧
      (∃ Ξ : Matrix (Fin 4) (Fin 4) ℝ, Ξ = Acl A K M * Ξ * (Acl A K M)ᵀ + Gcl M * D * (Gcl M)ᵀ) ∧
      (∀ Ξ : Matrix (Fin 4) (Fin 4) ℝ,
        Ξ = Acl A K M * Ξ * (Acl A K M)ᵀ + Gcl M * D * (Gcl M)ᵀ → |Ξ 1 1 - 3.3| < 0.05) ∧
      (∃ J : ℝ, Jav Kdb M J ∧ |J - 29.8| < 0.05) ∧
      (∃ J : ℝ, Jav K Mdb J ∧ |J - 29.8| < 0.05) := by
  intro A B C Q R W V Kdb Mdb Acl Gcl D Ξdb Jav
  have h1 : A + B * Kdb = !![1, 1; -1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Kdb, Matrix.mul_apply]
  have h3 : (1 - Mdb * C) * A = !![0, 0; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, C, Mdb, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hMCA : Mdb * C * A = !![1, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, C, Mdb, Matrix.mul_apply]
  have hAcl : Acl A Kdb Mdb = Acl4 := by
    simp only [Acl]
    rw [h1, h3, hMCA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply] <;> rfl
  have hMC : Mdb * C = !![1, 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Mdb, Matrix.mul_apply]
  have h1MC : 1 - Mdb * C = !![0, 0; -1, 1] := by
    rw [hMC]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hnM : -Mdb = !![-1; -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Mdb]
  have hG : Gcl Mdb = G4 := by
    simp only [Gcl]
    rw [h1MC, hMC, hnM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply] <;> rfl
  have hD : D = D3 := by
    simp only [D]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, W, V] <;> rfl
  have hX : Ξdb = !![19, -21, -1, -1; -21, 51, -1, -5; -1, -1, 1, 1; -1, -5, 1, 3] := rfl
  have hsum := Xi_sum
  have hstein : Ξdb = Acl4 * Ξdb * Acl4ᵀ + G4 * D3 * G4ᵀ := by
    rw [hX, GDG, T1]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨h1, ?_, h3, ?_, hAcl, by rw [hAcl]; exact Acl4_pow, by rw [hAcl, hG, hD, hX]; exact hsum,
    by rw [hAcl, hG, hD]; exact hstein, ?_, ?_, rfl, ?_, ?_⟩
  · rw [h1]
    apply spec_sq_zero
    · rw [← toℂ_mul]
      have : (!![1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 1; -1, -1] = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      rw [this]; ext i j; simp [toℂ]
    · intro h0
      have := congrFun (congrFun h0 0) 0
      simp [toℂ] at this
  · rw [h3]
    apply spec_sq_zero
    · rw [← toℂ_mul]
      have : (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; -1, 0] = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      rw [this]; ext i j; simp [toℂ]
    · intro h0
      have := congrFun (congrFun h0 1) 0
      simp [toℂ] at this
  · intro Ξ hΞ
    rw [hAcl, hG, hD] at hΞ
    have := stein_iter _ _ _ hΞ 4
    rw [← Matrix.transpose_pow, Acl4_pow, Matrix.transpose_zero, Matrix.mul_zero,
      add_zero, ← hsum] at this
    exact this
  · intro μ₀ S₀ x₀ w v hgm ξ u hu
    obtain ⟨-, -, -, -, -, h6⟩ := closedloop_any A B C Q R W V Kdb Mdb μ₀ S₀ x₀ w v hgm ξ u hu
    have hschur : IsSchur (Acl A Kdb Mdb) := by
      rw [hAcl]; exact isSchur_of_isNilpotent ⟨4, Acl4_pow⟩
    have hQs : Qᵀ = Q := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hRs : Rᵀ = R := by simp [R]
    have hJ := ((h6 hschur).2.2 hQs hRs Ξdb (by
      change Ξdb = Acl A Kdb Mdb * Ξdb * (Acl A Kdb Mdb)ᵀ + Gcl Mdb * D * (Gcl Mdb)ᵀ
      rw [hAcl, hG, hD]; exact hstein)).1
    have hK2 : Q + Kdbᵀ * R * Kdb = !![2, 2; 2, 4] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Q, Kdb, R, Matrix.mul_apply, Matrix.transpose_apply]
    have hH : reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Q + Kdbᵀ * R * Kdb) Q Q Q) =
        (!![2, 2, 1, 0; 2, 4, 0, 0; 1, 0, 1, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) := by
      rw [hK2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, Q] <;> rfl
    have htr : trace ((!![2, 2, 1, 0; 2, 4, 0, 0; 1, 0, 1, 0; 0, 0, 0, 0] :
        Matrix (Fin 4) (Fin 4) ℝ) *
        !![19, -21, -1, -1; -21, 51, -1, -5; -1, -1, 1, 1; -1, -5, 1, 3]) = 157 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num
    rw [hJ, hH, hX, htr]
    rfl
  · obtain ⟨hτ4, hτp, -, -, -, hτ2u, hτ3l, -⟩ := di_tau
    exact ⟨_, _, di_DARE _ hτ4 hτp hτ3l hτ2u, di_filterARE _ hτ4 hτp hτ3l hτ2u⟩
  · intro P Sh hP hSh
    obtain ⟨h1, h2, h3⟩ := db_block (Ω := Ω) P Sh hP hSh
    obtain ⟨h4, h5⟩ := db_mixed (Ω := Ω) P Sh hP hSh
    exact ⟨h1, h2, h3, h4, h5⟩

end LinearSystemsBook.Ch26

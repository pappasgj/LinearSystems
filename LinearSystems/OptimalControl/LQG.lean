/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Estimation.KalmanFilter
import LinearSystems.Foundations.Probability
import LinearSystems.OptimalControl.LQStochastic
import LinearSystems.OptimalControl.LQRFinite
import LinearSystems.OptimalControl.Riccati
import LinearSystems.Foundations.Spectrum
import LinearSystems.OptimalControl.LQRInfinite
import LinearSystems.Structure.Stabilizability
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability

/-!
# LQG

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 26 statements (`LinearSystemsBook/Ch26.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

open ProbabilityTheory

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsLQGAdmissible` (book l26:def:problem;
module `OptimalControl/LQG`): `u` is an
admissible output-feedback policy on `{0, …, N-1}`: `u(t) = π_t(Y_t)` for Borel measurable control
laws `π_t : (ℝᵖ)^{t+1} → ℝᵐ` of the record `Y_t = (y(0), …, y(t))`, where `y = gmOutput C x v`
along the states `x = stochTraj A B 0 x₀ w u`, and each `u(t)` has finite second moments.
(`y(j)`, `j ≤ t`, depends on `u` only before `t`, so the condition is not circular.)
DECISION: `π_t` takes the record as a function `Fin (t + 1) → ℝᵖ` rather than a vector of
`ℝ^{p(t+1)}` (the two are measurably isomorphic). -/
def IsLQGAdmissible (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∃ π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
    ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∀ ω, u t ω = π t (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω)

/-- Dictionary entry `lqgPred` (book l26:lem:feedback (`x̂(t ∣ t-1)`);
module `OptimalControl/LQG`): the
Kalman filter of Ch. 25 (`kfPred`, from `(μ₀, Σ₀)`) run, sample by sample, on the outputs
`y = gmOutput C x v` of the closed loop `x = stochTraj A B 0 x₀ w u` and the inputs actually
applied: the predicted estimate `x̂(t ∣ t-1)` as a random vector. -/
noncomputable def lqgPred (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) :
    Ω → Fin n → ℝ :=
  fun ω => (kfPred A B C W V (fun j => u j ω) μ₀ S₀
    (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).1

/-- Dictionary entry `lqgFilt` (book l26:lem:feedback (`x̂(t ∣ t)`);
module `OptimalControl/LQG`): the
filtered estimate `x̂(t ∣ t)` of the same filter run along the closed loop (Ch. 25's `kfFilt`). -/
noncomputable def lqgFilt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) :
    Ω → Fin n → ℝ :=
  fun ω => (kfFilt A B C W V (fun j => u j ω) μ₀ S₀
    (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).1

/-- Dictionary entry `IsStationaryLQGInput` (book l26:def:stationary;
module `OptimalControl/LQG`): `u` is
the input of the controller `x̂(t ∣ t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))`, `u(t) = Kx̂(t ∣ t)`,
`x̂(t + 1 ∣ t) = Ax̂(t ∣ t) + Bu(t)` from `x̂(0 ∣ -1) = ξ`, in closed loop with the plant
`x = stochTraj A B 0 x₀ w u`, `y = gmOutput C x v`, at every `t ≥ 0`.
DECISION: the predictions are Ch. 25's `observerPred` with gain `L = AM` (the same recursion);
the gains `K`, `M` are arguments (l26:def:stationary takes them from the two Riccati equations). -/
def IsStationaryLQGInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ t ω,
    let y : ℕ → Fin p → ℝ := fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω
    let z := observerPred A B C (A * M) (fun j => u j ω) ξ y t
    u t ω = K *ᵥ (z + M *ᵥ (y t - C *ᵥ z))

/-- Dictionary entry `lqgEstValue` (book l26:def:value;
module `OptimalControl/LQG`): the Bellman
recursion on the estimate, `𝒱_N(ẑ) = ẑᵀQ_fẑ + Tr(Q_fΣ_f(N))` and, for `t < N`,
`𝒱_t(ẑ) = ẑᵀQẑ + Tr(QΣ_f(t)) + inf_v (vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t + 1))])`.
DECISION: the filtered covariances `Σ_f(t) = Σ(t ∣ t)` and the corrections `ε(t)` are arguments
(l26:thm:dp takes `Σ_f = kfFiltCov …` and `ε(t) ~ 𝒩(0, W̃_t)`; the expectation depends only on the
law of `ε(t + 1)`); the infimum is a real `⨅` (bounded below for `Q, Q_f ≥ 0`, `R > 0`); values for
`t > N` are the terminal formula (junk, never used). -/
noncomputable def lqgEstValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ)
    (Sf : ℕ → Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → Ω → Fin n → ℝ) (N : ℕ) (t : ℕ)
    (z : Fin n → ℝ) : ℝ :=
  if t < N then
    z ⬝ᵥ (Q *ᵥ z) + (Q * Sf t).trace +
      ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) +
        ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v + ε (t + 1) ω))
  else z ⬝ᵥ (Qf *ᵥ z) + (Qf * Sf N).trace
termination_by N - t

/-- An extended-sense Gaussian `x ~ 𝒩(μ, Σ)` (`Σ ≥ 0`) has finite second moments, mean `μ` and
covariance `Σ`. -/
lemma isGaussianVecPSD_moments [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    {μ : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hx : IsGaussianVecPSD x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S := by
  obtain ⟨-, -, k, G, w, hGG, hw, hxw⟩ := hx
  obtain ⟨hw2, hwm, hwc⟩ := isGaussianVec_moments w 0 1 hw
  have hx' : x = fun ω => G *ᵥ w ω + μ := funext fun ω => by rw [hxw, add_comm]
  obtain ⟨h1, h2, h3⟩ := meanVec_covMat_affine w hw2 G μ
  subst hx'
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, hwm, mulVec_zero, zero_add]
  · rw [h3, hwc, Matrix.mul_one, hGG]

/-- The Gauss–Markov model of l25:def:model is a linear stochastic system (l23:def:system) on every
horizon. -/
lemma isLinStochSystem_of_isGaussMarkov [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} {μ₀ : Fin n → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {v : ℕ → Ω → Fin p → ℝ} (h : IsGaussMarkov W V μ₀ S₀ x₀ w v) (N : ℕ) :
    IsLinStochSystem N W μ₀ S₀ x₀ w := by
  obtain ⟨-, hw, -, hx, -, -, -, hind⟩ := h
  obtain ⟨hx2, hxm, hxc⟩ := isGaussianVecPSD_moments hx
  refine ⟨(hw 0).2.1, fun t _ => isGaussianVecPSD_moments (hw t), hx2, hxm, hxc, ?_⟩
  let g : Fin (N + 1) → Option (ℕ ⊕ ℕ) := Fin.cons none (fun k => some (Sum.inl (k : ℕ)))
  have hg : Function.Injective g := by
    intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp_all [g, Fin.ext_iff]
  rw [iIndepFun_iff_iIndep]
  convert hind.precomp hg using 1
  ext i : 1
  induction i using Fin.cases <;> simp [g]

/-- The second-moment matrix of the Gauss–Markov initial state is `Σ₀ + μ₀μ₀ᵀ`. -/
lemma secondMomentMat_of_isGaussMarkov [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} {μ₀ : Fin n → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {v : ℕ → Ω → Fin p → ℝ} (h : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ := by
  obtain ⟨hx2, hxm, hxc⟩ := isGaussianVecPSD_moments h.2.2.2.1
  rw [(covMat_eq_secondMoment_sub x₀ hx2).1, hxm, hxc]

/-- `l26:def:problem` For the Gauss–Markov model of l25:def:model on `{0, …, N}`, a policy is a
sequence of Borel control laws `u(t) = π_t(Y_t)`, `Y_t = (y(0), …, y(t))`, admissible if each
`u(t)` has finite second moments; for `Q, Q_f ≥ 0`, `R > 0` the expected cost is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_fx(N)]`, and `J⋆_LQG` is its minimum over
admissible policies.
DECISION: the model is `IsGaussMarkov` (Ch. 25); admissibility is the `IsLQGAdmissible`
(stated: its unfolding); `J` is Ch. 23's `stochCost`, `J⋆_LQG` Ch. 23's `lqsMinCost` over
`IsLQGAdmissible` (a real `sInf`; "the admissible policy that minimizes" is a name, existence is
l26:thm:separation). -/
theorem lqgProblem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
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
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} := by
  refine ⟨fun u => Iff.rfl, fun u => ?_, rfl⟩
  simp only [stochCost, lqrCost, Finset.range_eq_Ico]

/-- Helper (l26:lem:feedback): the covariance component of Ch. 25's `kfPred` does not depend on
the inputs or the outputs; it is `kfPredCov`. -/
lemma kfPred_snd_eq_kfPredCov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfPred A B C W V u μ₀ S₀ y t).2 = kfPredCov A C W V S₀ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [kfPred, kfPredCov, ih]

omit [MeasureSpace Ω] in
/-- Helper (l26:lem:feedback): one step of the states from time `0`. -/
lemma stochTraj_zero_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    stochTraj A B 0 ξ w u (t + 1) ω = A *ᵥ stochTraj A B 0 ξ w u t ω + B *ᵥ u t ω + w t ω := by
  simp [stochTraj]

/-- Helper (l26:lem:feedback): the measurement update in error form. -/
lemma filt_err_alg {p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (x xp : Fin n → ℝ) (v : Fin p → ℝ) :
    x - (xp + M *ᵥ (C *ᵥ x + v - C *ᵥ xp)) = (1 - M * C) *ᵥ (x - xp) - M *ᵥ v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub]
  abel

/-- Helper (l26:lem:feedback): the time update in error form. -/
lemma pred_err_alg (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x xf wt : Fin n → ℝ) (ut : Fin m → ℝ) :
    A *ᵥ x + B *ᵥ ut + wt - (A *ᵥ xf + B *ᵥ ut) = A *ᵥ (x - xf) + wt := by
  rw [Matrix.mulVec_sub]
  abel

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
theorem lqg_feedback_errors [IsProbabilityMeasure (volume : Measure Ω)]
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
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t).2 = kfPredCov A C W V S₀ t) := by
  intro M err errf inn
  have hcov : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, (kfPred A B C W V (fun j => u' j ω) μ₀ S₀
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u') v j ω) t).2 = kfPredCov A C W V S₀ t :=
    fun u' t ω => kfPred_snd_eq_kfPredCov A B C W V _ μ₀ S₀ _ t
  have hf : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω,
      errf u' t ω = (1 - M t * C) *ᵥ err u' t ω - M t *ᵥ v t ω := by
    intro u' t ω
    have h := filt_err_alg C (M t) (stochTraj A B 0 x₀ w u' t ω)
      (lqgPred A B C W V μ₀ S₀ x₀ w v u' t ω) (v t ω)
    simp only [M] at h ⊢
    rw [← h]
    simp only [errf, lqgFilt, lqgPred, kfFilt, gmOutput]
    rw [kfPred_snd_eq_kfPredCov]
  have hs : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, err u' (t + 1) ω = A *ᵥ errf u' t ω + w t ω := by
    intro u' t ω
    have h := pred_err_alg A B (stochTraj A B 0 x₀ w u' t ω)
      (lqgFilt A B C W V μ₀ S₀ x₀ w v u' t ω) (w t ω) (u' t ω)
    rw [← h]
    simp only [err, stochTraj_zero_succ]
    rfl
  have hi : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, inn u' t ω = C *ᵥ err u' t ω + v t ω := by
    intro u' t ω
    simp only [inn, err, gmOutput, Matrix.mulVec_sub]
    abel
  have h0 : ∀ (u' : ℕ → Ω → Fin m → ℝ) ω, err u' 0 ω = x₀ ω - μ₀ := fun u' ω => rfl
  have hind : ∀ (u' : ℕ → Ω → Fin m → ℝ) t ω, err u' t ω = err (fun _ _ => 0) t ω := by
    intro u' t
    induction t with
    | zero => intro ω; rw [h0, h0]
    | succ t ih => intro ω; rw [hs, hs, hf, hf, ih]
  refine ⟨fun t _ ω => hf u t ω, fun t _ ω => hs u t ω, fun t _ ω => hi u t ω, h0 u,
    fun t _ ω => ⟨hind u t ω, by rw [hf, hf, hind u t ω], by rw [hi, hi, hind u t ω]⟩,
    hcov u⟩

/-- Helper (l26:lem:feedback): the filter's prediction as a function of the output record, when
the inputs are given by the control laws `π`. -/
noncomputable def predRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) :
    (t : ℕ) → (Fin t → Fin p → ℝ) → Fin n → ℝ
  | 0, _ => μ₀
  | t + 1, r =>
    A *ᵥ (predRec A B C W V μ₀ S₀ π t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (r (Fin.last t) - C *ᵥ predRec A B C W V μ₀ S₀ π t (fun j => r j.castSucc))) +
      B *ᵥ π t r

/-- Helper: multiplication by a fixed matrix is measurable. -/
lemma measurable_mulVec' {a b : ℕ} (G : Matrix (Fin a) (Fin b) ℝ) :
    Measurable (fun x : Fin b → ℝ => G *ᵥ x) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

/-- Helper (l26:lem:feedback): `predRec` is Borel measurable. -/
lemma measurable_predRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) (hπ : ∀ t, Measurable (π t)) :
    ∀ t, Measurable (predRec A B C W V μ₀ S₀ π t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hz : Measurable (fun r : Fin (t + 1) → Fin p → ℝ =>
        predRec A B C W V μ₀ S₀ π t (fun j => r j.castSucc)) :=
      ih.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
    have hl : Measurable (fun r : Fin (t + 1) → Fin p → ℝ => r (Fin.last t)) :=
      measurable_pi_apply _
    exact ((measurable_mulVec' A).comp (hz.add ((measurable_mulVec' _).comp
      (hl.sub ((measurable_mulVec' C).comp hz))))).add ((measurable_mulVec' B).comp (hπ t))

omit [MeasureSpace Ω] in
/-- Helper (l26:lem:feedback): along an admissible closed loop, the prediction is `predRec` of
the output record. -/
lemma lqgPred_eq_predRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ)
    (hu : ∀ t < N, ∀ ω, u t ω = π t (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω)) :
    ∀ t ≤ N, ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      predRec A B C W V μ₀ S₀ π t (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
  intro t
  induction t with
  | zero => intro _ ω; rfl
  | succ t ih =>
    intro ht ω
    have ih' := ih (Nat.le_of_succ_le ht) ω
    simp only [lqgPred] at ih' ⊢
    rw [kfPred, kfPred_snd_eq_kfPredCov, ih', predRec, ← hu t (Nat.lt_of_succ_le ht) ω]
    simp only [Fin.val_castSucc, Fin.val_last]

/-- Helper (l26:lem:feedback): the outputs rebuilt from the innovations,
`y(j) = e(j) + C x̂(j ∣ j-1)`, by strong recursion on `j`. -/
noncomputable def outRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) (e : ℕ → Fin p → ℝ) (j : ℕ) :
    Fin p → ℝ :=
  e j + C *ᵥ predRec A B C W V μ₀ S₀ π j (fun i : Fin j => outRec A B C W V μ₀ S₀ π e i)
termination_by j
decreasing_by exact i.2

/-- Helper (l26:lem:feedback): each `outRec … j` is a measurable function of the innovations. -/
lemma measurable_outRec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ) (hπ : ∀ t, Measurable (π t)) (j : ℕ) :
    Measurable (fun e : ℕ → Fin p → ℝ => outRec A B C W V μ₀ S₀ π e j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have h : (fun e : ℕ → Fin p → ℝ => outRec A B C W V μ₀ S₀ π e j) = fun e =>
        e j + C *ᵥ predRec A B C W V μ₀ S₀ π j (fun i : Fin j => outRec A B C W V μ₀ S₀ π e i) := by
      funext e; rw [outRec]
    rw [h]
    exact (measurable_pi_apply j).add ((measurable_mulVec' C).comp
      ((measurable_predRec A B C W V μ₀ S₀ π hπ j).comp
        (measurable_pi_iff.mpr fun i => ih i i.2)))

/-- `l26:lem:feedback` (part: information) `x̂(t ∣ t-1)` is a function of `Y_{t-1}`, `x̂(t ∣ t)` is
a function of `Y_t`, and `Y_t` and `(e(0), …, e(t))` are functions of each other.
DECISION: "a function of" is a Borel measurable function, with pointwise equality for every
sample; records are functions `Fin k → ℝᵖ`; `t ≤ N`. -/
theorem lqg_feedback_information [IsProbabilityMeasure (volume : Measure Ω)]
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
        ∀ ω, (fun j : Fin (t + 1) => y j ω) = k (fun j => e j ω)) := by
  intro y e t ht
  obtain ⟨π, hπ, hu⟩ := _hu
  have hu' : ∀ t < N, ∀ ω, u t ω = π t (fun j => y j ω) := fun t h ω => (hu t h).2 ω
  have hP := lqgPred_eq_predRec A B C N W V μ₀ S₀ x₀ w v u π hu'
  set F := predRec A B C W V μ₀ S₀ π with hF
  have hFm := measurable_predRec A B C W V μ₀ S₀ π hπ
  -- the record up to `j ≤ t` inside a record of length `t + 1`
  let sub : (j : Fin (t + 1)) → (Fin (t + 1) → Fin p → ℝ) → Fin j → Fin p → ℝ :=
    fun j r i => r ⟨i, i.2.trans j.2⟩
  have hsub : ∀ j, Measurable (sub j) := fun j =>
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  refine ⟨⟨F t, hFm t, fun ω => hP t ht ω⟩, ⟨fun r => F t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (r (Fin.last t) - C *ᵥ F t (fun j => r j.castSucc)),
    ?_, fun ω => ?_⟩, ⟨fun r j => r j - C *ᵥ F j (sub j r), ?_, fun ω => ?_⟩,
    ⟨fun r j => outRec A B C W V μ₀ S₀ π (fun i => if h : i < t + 1 then r ⟨i, h⟩ else 0) j,
      ?_, fun ω => ?_⟩⟩
  · have hz : Measurable (fun r : Fin (t + 1) → Fin p → ℝ => F t (fun j => r j.castSucc)) :=
      (hFm t).comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
    exact hz.add ((measurable_mulVec' _).comp
      ((measurable_pi_apply _).sub ((measurable_mulVec' C).comp hz)))
  · simp only [lqgFilt, kfFilt, kfPred_snd_eq_kfPredCov]
    have := hP t ht ω
    simp only [lqgPred] at this
    rw [this]
    simp only [Fin.val_castSucc, Fin.val_last, y]
  · exact measurable_pi_iff.mpr fun j => (measurable_pi_apply j).sub
      ((measurable_mulVec' C).comp ((hFm j).comp (hsub j)))
  · funext j
    simp only [e, sub]
    rw [hP j (by omega) ω]
  · refine measurable_pi_iff.mpr fun j => ?_
    exact (measurable_outRec A B C W V μ₀ S₀ π hπ j).comp
      (measurable_pi_iff.mpr fun i => by
        by_cases h : i < t + 1
        · simp only [h, dite_true]; exact measurable_pi_apply _
        · simp only [h, dite_false]; exact measurable_const)
  · funext j
    have key : ∀ k, k < t + 1 → outRec A B C W V μ₀ S₀ π
        (fun i => if h : i < t + 1 then e i ω else 0) k = y k ω := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        rw [outRec]
        have hpre : (fun i : Fin k => outRec A B C W V μ₀ S₀ π
            (fun i => if h : i < t + 1 then e i ω else 0) i) = fun i : Fin k => y i ω :=
          funext fun i => ih i i.2 (i.2.trans hk)
        rw [hpre, dite_eq_left hk]
        simp only [e, y]
        rw [hP k (by omega) ω, hF]
        abel
    exact (key j j.2).symm

/-- Helper (l26:lem:feedback (v)): `E[X ∣ σ(Y)] = X̂` when `X = X̂ + E` with `X̂` a measurable
function of `Y` and `E` integrable, independent of `Y`, of mean zero. -/
lemma condExp_comap_eq_of_split [IsProbabilityMeasure (volume : Measure Ω)] {k q : ℕ}
    (Yv : Ω → Fin k → Fin q → ℝ) (hY : Measurable Yv) (X Xh E : Ω → Fin n → ℝ)
    (hsplit : X = Xh + E) (g : (Fin k → Fin q → ℝ) → Fin n → ℝ) (hg : Measurable g)
    (hXh : ∀ ω, Xh ω = g (Yv ω)) (hEm : Measurable E) (hXi : Integrable X) (hEi : Integrable E)
    (hE0 : ∫ ω, E ω = 0) (hind : IndepFun E Yv) :
    volume[X | MeasurableSpace.comap Yv inferInstance] =ᵐ[volume] Xh := by
  have hm : MeasurableSpace.comap Yv inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hY.comap_le
  have hXhm : StronglyMeasurable[MeasurableSpace.comap Yv inferInstance] Xh := by
    have : Measurable[MeasurableSpace.comap Yv inferInstance] Xh := by
      rw [show Xh = g ∘ Yv from funext hXh]
      exact hg.comp (comap_measurable Yv)
    exact this.stronglyMeasurable
  have hXhi : Integrable Xh := by
    have : Xh = X - E := by rw [hsplit]; simp
    rw [this]; exact hXi.sub hEi
  have hE := condExp_indep_eq hEm.comap_le hm (comap_measurable E).stronglyMeasurable
    ((IndepFun_iff_Indep E Yv volume).1 hind)
  rw [hsplit]
  refine (condExp_add hXhi hEi _).trans ?_
  rw [condExp_of_stronglyMeasurable hm hXhm hXhi]
  filter_upwards [hE] with ω hω
  rw [Pi.add_apply, hω, hE0, add_zero]

omit [MeasureSpace Ω] in
/-- Helper (l26:lem:feedback): the covariance component of Ch. 25's `kfFilt` is `kfFiltCov`. -/
lemma kfFilt_snd_eq_kfFiltCov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfFilt A B C W V u μ₀ S₀ y t).2 = kfFiltCov A C W V S₀ t := by
  simp only [kfFilt, kfFiltCov, kfPred_snd_eq_kfPredCov]

/-- Helper: finite second moments give integrability. -/
lemma integrable_of_hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    {k : ℕ} {x : Ω → Fin k → ℝ} (h : HasFiniteSecondMoments x) : Integrable x :=
  Integrable.of_eval fun i => (h i).integrable one_le_two

/-- `l26:lem:feedback` (part: distributions) (iii) `e(0), e(1), …` are independent,
`e(t) ~ 𝒩(0, Σ_e(t))`, `Σ_e(t) = CΣ(t ∣ t-1)Cᵀ + V`, and `e(t+1)` is independent of `Y_t`;
(iv) `x̃(t ∣ t) ~ 𝒩(0, Σ(t ∣ t))` and `x̃(t+1 ∣ t) ~ 𝒩(0, Σ(t+1 ∣ t))` are independent of `Y_t`;
(v) `x̂(t ∣ t) = E[x(t) ∣ Y_t]`, `x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]`, with error covariances
`Σ(t ∣ t)`, `Σ(t+1 ∣ t)`, the same for every admissible policy.
DECISION: on the horizon, `e(0), …, e(N)` (`Fin (N + 1)`), `t ≤ N` and `t < N` for the
`t + 1` quantities; conditional expectations are Ch. 25's `condEst` (a.e. equality), the error
covariances its `condErrCov`; "the same for every policy" is that they equal the policy-free
`kfFiltCov`, `kfPredCov`. -/
theorem lqg_feedback_distributions [IsProbabilityMeasure (volume : Measure Ω)]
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
      condErrCov x y (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1)) := by
  intro x y xp xf e Y
  -- the zero-input model
  let u0 : ℕ → Ω → Fin m → ℝ := fun _ _ => 0
  let x0 := stochTraj A B 0 x₀ w u0
  let y0 := gmOutput C x0 v
  let xp0 := lqgPred A B C W V μ₀ S₀ x₀ w v u0
  let xf0 := lqgFilt A B C W V μ₀ S₀ x₀ w v u0
  let e0 : ℕ → Ω → Fin p → ℝ := fun t ω => y0 t ω - C *ᵥ xp0 t ω
  let Y0 : (t : ℕ) → Ω → Fin (t + 1) → Fin p → ℝ := fun t ω j => y0 j ω
  have hadm0 : IsLQGAdmissible A B C N x₀ w v u0 :=
    ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨fun _ => memLp_const 0, fun _ => rfl⟩⟩
  obtain ⟨hpi, hpim, hpu⟩ := _hu
  -- the errors and innovations do not depend on the policy (part (i))
  obtain ⟨-, -, -, -, hsame, -⟩ :=
    lqg_feedback_errors A B C N W V μ₀ S₀ x₀ w v _hgm u ⟨hpi, hpim, hpu⟩
  have he : ∀ t ≤ N, e t = e0 t := fun t ht => funext fun ω => (hsame t ht ω).2.2
  have herr : ∀ t ≤ N, (fun ω => x t ω - xp t ω) = fun ω => x0 t ω - xp0 t ω :=
    fun t ht => funext fun ω => (hsame t ht ω).1
  have herrf : ∀ t ≤ N, (fun ω => x t ω - xf t ω) = fun ω => x0 t ω - xf0 t ω :=
    fun t ht => funext fun ω => (hsame t ht ω).2.1
  have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u ⟨hpi, hpim, hpu⟩
  have fi0 := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u0 hadm0
  have innov := kalman_innovations A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  have meas := kalman_measurement_update A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  have tim := kalman_time_update A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  obtain ⟨-, filt⟩ := kalman_filter A B C W V μ₀ S₀ (fun _ => 0) x₀ w v _hgm
  -- measurability of the zero-input signals
  obtain ⟨-, -, -, -, hx₀m, hwm, hvm, -⟩ := id _hgm
  have hx0m : ∀ t, Measurable (x0 t) := by
    intro t
    induction t with
    | zero => exact hx₀m
    | succ t ih =>
      have : x0 (t + 1) = fun ω => A *ᵥ x0 t ω + w t ω := funext fun ω => by
        rw [show x0 (t + 1) ω = _ from stochTraj_zero_succ A B x₀ w u0 t ω]
        change A *ᵥ x0 t ω + B *ᵥ (0 : Fin m → ℝ) + w t ω = _
        rw [Matrix.mulVec_zero, add_zero]
      rw [this]
      exact ((measurable_mulVec' A).comp ih).add (hwm t)
  have hY0m : ∀ t, Measurable (Y0 t) := fun t =>
    measurable_pi_iff.2 fun j => ((measurable_mulVec' C).comp (hx0m j)).add (hvm j)
  have hxf0m : ∀ t ≤ N, Measurable (xf0 t) := fun t ht => by
    obtain ⟨-, ⟨g, hg, hgx⟩, -, -⟩ := fi0 t ht
    rw [show xf0 t = g ∘ Y0 t from funext hgx]; exact hg.comp (hY0m t)
  have hxp0m : ∀ t ≤ N, Measurable (xp0 t) := fun t ht => by
    obtain ⟨⟨f, hf, hfx⟩, -, -, -⟩ := fi0 t ht
    have hr : Measurable (fun ω (j : Fin t) => y0 j ω) :=
      measurable_pi_iff.2 fun j => ((measurable_mulVec' C).comp (hx0m j)).add (hvm j)
    rw [show xp0 t = f ∘ (fun ω (j : Fin t) => y0 j ω) from funext hfx]; exact hf.comp hr
  -- the record under the policy is a measurable function of the zero-input record
  have hYrec : ∀ t ≤ N, ∃ φ : (Fin (t + 1) → Fin p → ℝ) → (Fin (t + 1) → Fin p → ℝ),
      Measurable φ ∧ Y t = fun ω => φ (Y0 t ω) := by
    intro t ht
    obtain ⟨-, -, -, ⟨k, hk, hky⟩⟩ := fi t ht
    obtain ⟨-, -, ⟨h0, hh0, hh0e⟩, -⟩ := fi0 t ht
    refine ⟨k ∘ h0, hk.comp hh0, funext fun ω => ?_⟩
    have : (fun j : Fin (t + 1) => e j ω) = fun j : Fin (t + 1) => e0 j ω :=
      funext fun j => congrFun (he j (by have := j.2; omega)) ω
    change (fun j : Fin (t + 1) => y j ω) = k (h0 (fun j => y0 j ω))
    rw [hky, ← hh0e]
    exact congrArg k this
  have hYm : ∀ t ≤ N, Measurable (Y t) := fun t ht => by
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht
    rw [hφY]; exact hφ.comp (hY0m t)
  -- finite second moments of the states
  have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
    (isLinStochSystem_of_isGaussMarkov _hgm N)
  have hxi : ∀ t ≤ N, Integrable (x t) := fun t ht =>
    integrable_of_hasFiniteSecondMoments (hLS.2.2 u (fun t ht => (hpu t ht).1) t ht)
  have hx0i : ∀ t ≤ N, Integrable (x0 t) := fun t ht =>
    integrable_of_hasFiniteSecondMoments (hLS.2.2 u0 (fun _ _ _ => memLp_const 0) t ht)
  -- the zero-input estimates are the conditional means (Theorem l25:thm:filter)
  have hce4 : ∀ t, (fun ω => x0 t ω - xf0 t ω) =ᵐ[volume]
      fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω := fun t => by
    have f3 : condEst x0 y0 t (t + 1) =ᵐ[volume] xf0 t := (filt t).2.2.1
    filter_upwards [f3] with ω hω
    rw [hω]
  have hcov4 : ∀ t, condErrCov x0 y0 t (t + 1) = kfFiltCov A C W V S₀ t := fun t => by
    have h4 : (kfFilt A B C W V (fun _ => 0) μ₀ S₀ 0 t).2 = condErrCov x0 y0 t (t + 1) :=
      (filt t).2.2.2.1 0
    rw [← h4, kfFilt_snd_eq_kfFiltCov]
  have hce5 : ∀ t, (fun ω => x0 (t + 1) ω - xp0 (t + 1) ω) =ᵐ[volume]
      fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω := fun t => by
    have f5 : condEst x0 y0 (t + 1) (t + 1) =ᵐ[volume] xp0 (t + 1) := (filt t).2.2.2.2.1
    filter_upwards [f5] with ω hω
    rw [hω]
  have hcov5 : ∀ t, condErrCov x0 y0 (t + 1) (t + 1) = kfPredCov A C W V S₀ (t + 1) :=
    fun t => by
      have h6 : (kfPred A B C W V (fun _ => 0) μ₀ S₀ 0 (t + 1)).2 =
          condErrCov x0 y0 (t + 1) (t + 1) := (filt t).2.2.2.2.2.1 0
      rw [← h6, kfPred_snd_eq_kfPredCov]
  -- parts (iv): the errors, their laws and their independence of the record
  have hP4 : ∀ t ≤ N, HasLaw (fun ω => x t ω - xf t ω)
      (gaussianMeasurePSD 0 (kfFiltCov A C W V S₀ t)) volume ∧
      IndepFun (fun ω => x t ω - xf t ω) (Y t) := by
    intro t ht
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht
    rw [herrf t ht]
    have hl : HasLaw (fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x0 y0 t (t + 1))) volume := (meas t).2.2.2.1
    have hi : IndepFun (fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω) (Y0 t) := (meas t).2.2.2.2
    rw [hcov4 t] at hl
    refine ⟨hl.congr (hce4 t), ?_⟩
    rw [hφY]
    exact (hi.congr (hce4 t).symm (ae_eq_refl _)).comp measurable_id hφ
  have hP5 : ∀ t < N, HasLaw (fun ω => x (t + 1) ω - xp (t + 1) ω)
      (gaussianMeasurePSD 0 (kfPredCov A C W V S₀ (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - xp (t + 1) ω) (Y t) := by
    intro t ht
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht.le
    rw [herr (t + 1) ht]
    have hl : HasLaw (fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x0 y0 (t + 1) (t + 1))) volume := (tim t).2.2.2.1
    have hi : IndepFun (fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω) (Y0 t) :=
      (tim t).2.2.2.2
    rw [hcov5 t] at hl
    refine ⟨hl.congr (hce5 t), ?_⟩
    rw [hφY]
    exact (hi.congr (hce5 t).symm (ae_eq_refl _)).comp measurable_id hφ
  refine ⟨?_, ?_, ?_, hP4, hP5, ?_, ?_⟩
  · -- (iii) the innovations are independent
    have : (fun t : Fin (N + 1) => e t) = fun t : Fin (N + 1) => e0 t :=
      funext fun t => he t (by have := t.2; omega)
    rw [this]
    exact (innov N).2.2.1
  · intro t ht
    rw [he t ht]
    have h := (innov t).1
    rw [kfPred_snd_eq_kfPredCov] at h
    exact h
  · intro t ht
    obtain ⟨φ, hφ, hφY⟩ := hYrec t ht.le
    rw [he (t + 1) ht, hφY]
    exact (innov (t + 1)).2.1.comp measurable_id hφ
  · -- (v) `x̂(t ∣ t) = E[x(t) ∣ Y_t]`
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, -⟩ := fi t ht
    have hm : outSigma y0 (t + 1) ≤ (inferInstance : MeasurableSpace Ω) := (hY0m t).comap_le
    have hEm : Measurable (fun ω => x t ω - xf t ω) := by
      rw [herrf t ht]; exact (hx0m t).sub (hxf0m t ht)
    have hEi : Integrable (fun ω => x t ω - xf t ω) := by
      rw [herrf t ht]; exact ((hx0i t ht).sub integrable_condExp).congr (hce4 t).symm
    have hE0 : ∫ ω, x t ω - xf t ω = 0 := by
      rw [herrf t ht, integral_congr_ae (hce4 t)]
      change ∫ ω, x0 t ω - (volume[x0 t | outSigma y0 (t + 1)]) ω = 0
      rw [integral_sub (hx0i t ht) integrable_condExp, integral_condExp hm, sub_self]
    have hc : condEst x y t (t + 1) =ᵐ[volume] xf t :=
      condExp_comap_eq_of_split (Y t) (hYm t ht) (x t) (xf t) (fun ω => x t ω - xf t ω)
        (funext fun ω => by simp) g hg hgx hEm (hxi t ht) hEi hE0 (hP4 t ht).2
    refine ⟨hc.symm, ?_⟩
    calc condErrCov x y t (t + 1) = secondMomentMat (fun ω => x t ω - xf t ω) :=
          secondMomentMat_congr_ae (by filter_upwards [hc] with ω hω; rw [hω])
      _ = secondMomentMat (fun ω => x0 t ω - xf0 t ω) := by rw [herrf t ht]
      _ = secondMomentMat (fun ω => x0 t ω - condEst x0 y0 t (t + 1) ω) :=
          secondMomentMat_congr_ae (hce4 t)
      _ = kfFiltCov A C W V S₀ t := hcov4 t
  · -- (v) `x̂(t+1 ∣ t) = E[x(t+1) ∣ Y_t]`
    intro t ht
    obtain ⟨⟨f, hf, hfx⟩, -, -, -⟩ := fi (t + 1) ht
    have hm : outSigma y0 (t + 1) ≤ (inferInstance : MeasurableSpace Ω) := (hY0m t).comap_le
    have hEm : Measurable (fun ω => x (t + 1) ω - xp (t + 1) ω) := by
      rw [herr (t + 1) ht]; exact (hx0m (t + 1)).sub (hxp0m (t + 1) ht)
    have hEi : Integrable (fun ω => x (t + 1) ω - xp (t + 1) ω) := by
      rw [herr (t + 1) ht]
      exact ((hx0i (t + 1) ht).sub integrable_condExp).congr (hce5 t).symm
    have hE0 : ∫ ω, x (t + 1) ω - xp (t + 1) ω = 0 := by
      rw [herr (t + 1) ht, integral_congr_ae (hce5 t)]
      change ∫ ω, x0 (t + 1) ω - (volume[x0 (t + 1) | outSigma y0 (t + 1)]) ω = 0
      rw [integral_sub (hx0i (t + 1) ht) integrable_condExp, integral_condExp hm, sub_self]
    have hc : condEst x y (t + 1) (t + 1) =ᵐ[volume] xp (t + 1) :=
      condExp_comap_eq_of_split (Y t) (hYm t ht.le) (x (t + 1)) (xp (t + 1))
        (fun ω => x (t + 1) ω - xp (t + 1) ω) (funext fun ω => by simp) f hf hfx hEm
        (hxi (t + 1) ht) hEi hE0 (hP5 t ht).2
    refine ⟨hc.symm, ?_⟩
    calc condErrCov x y (t + 1) (t + 1) = secondMomentMat (fun ω => x (t + 1) ω - xp (t + 1) ω) :=
          secondMomentMat_congr_ae (by filter_upwards [hc] with ω hω; rw [hω])
      _ = secondMomentMat (fun ω => x0 (t + 1) ω - xp0 (t + 1) ω) := by rw [herr (t + 1) ht]
      _ = secondMomentMat (fun ω => x0 (t + 1) ω - condEst x0 y0 (t + 1) (t + 1) ω) :=
          secondMomentMat_congr_ae (hce5 t)
      _ = kfPredCov A C W V S₀ (t + 1) := hcov5 t

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:cost): a quadratic form as a double sum. -/
lemma dotProduct_mulVec_eq_sum {k : ℕ} (G : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℝ) :
    z ⬝ᵥ (G *ᵥ z) = ∑ i, ∑ j, G i j * (z i * z j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Helper (l26:pro:cost): integrability and the integral of a quadratic form of a random vector
with finite second moments. -/
lemma integral_quad [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) {Z : Ω → Fin k → ℝ} (hZ : ∀ i, MemLp (fun ω => Z ω i) 2) :
    Integrable (fun ω => Z ω ⬝ᵥ (G *ᵥ Z ω)) ∧
      ∫ ω, Z ω ⬝ᵥ (G *ᵥ Z ω) = ∑ i, ∑ j, G i j * ∫ ω, Z ω i * Z ω j := by
  have hij : ∀ i j, Integrable (fun ω => Z ω i * Z ω j) := fun i j =>
    (hZ i).integrable_mul (hZ j)
  simp only [dotProduct_mulVec_eq_sum]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hij i j).const_mul _, ?_⟩
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · exact fun j _ => (hij i j).const_mul _
  · exact fun i _ => integrable_finsetSum _ fun j _ => (hij i j).const_mul _

/-- Helper (l26:pro:cost): `E[XᵀGX] = E[X̂ᵀGX̂] + Tr(G E[DDᵀ])` for `X = X̂ + D` with `D`
independent of `X̂` and of mean zero. -/
lemma integral_quad_split [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) (X Xh D : Ω → Fin k → ℝ) (hX : ∀ ω, X ω = Xh ω + D ω)
    (hXh : ∀ i, MemLp (fun ω => Xh ω i) 2) (hD : ∀ i, MemLp (fun ω => D ω i) 2)
    (hind : IndepFun Xh D) (hD0 : ∀ i, ∫ ω, D ω i = 0) :
    ∫ ω, X ω ⬝ᵥ (G *ᵥ X ω) = (∫ ω, Xh ω ⬝ᵥ (G *ᵥ Xh ω)) + trace (G * secondMomentMat D) := by
  have hXm : ∀ i, MemLp (fun ω => X ω i) 2 := fun i => by
    simp only [hX, Pi.add_apply]; exact (hXh i).add (hD i)
  have hcross : ∀ i j, ∫ ω, Xh ω i * D ω j = 0 := fun i j => by
    have h : IndepFun (fun ω => Xh ω i) (fun ω => D ω j) :=
      hind.comp (measurable_pi_apply i) (measurable_pi_apply j)
    rw [h.integral_fun_mul_eq_mul_integral (hXh i).aestronglyMeasurable (hD j).aestronglyMeasurable]
    simp [hD0 j]
  have hcross' : ∀ i j, ∫ ω, D ω i * Xh ω j = 0 := fun i j => by
    simp_rw [mul_comm (D _ i)]; exact hcross j i
  have hent : ∀ i j, ∫ ω, X ω i * X ω j =
      (∫ ω, Xh ω i * Xh ω j) + ∫ ω, D ω i * D ω j := fun i j => by
    have e : (fun ω => X ω i * X ω j) = fun ω => (Xh ω i * Xh ω j + Xh ω i * D ω j) +
        (D ω i * Xh ω j + D ω i * D ω j) := funext fun ω => by simp only [hX, Pi.add_apply]; ring
    have i1 : Integrable (fun ω => Xh ω i * Xh ω j) := (hXh i).integrable_mul (hXh j)
    have i2 : Integrable (fun ω => Xh ω i * D ω j) := (hXh i).integrable_mul (hD j)
    have i3 : Integrable (fun ω => D ω i * Xh ω j) := (hD i).integrable_mul (hXh j)
    have i4 : Integrable (fun ω => D ω i * D ω j) := (hD i).integrable_mul (hD j)
    rw [e]
    refine (integral_add (f := fun ω => Xh ω i * Xh ω j + Xh ω i * D ω j)
      (g := fun ω => D ω i * Xh ω j + D ω i * D ω j) (i1.add i2) (i3.add i4)).trans ?_
    rw [show ∫ ω, Xh ω i * Xh ω j + Xh ω i * D ω j = _ from integral_add i1 i2,
      show ∫ ω, D ω i * Xh ω j + D ω i * D ω j = _ from integral_add i3 i4, hcross, hcross']
    ring
  rw [(integral_quad G hXm).2, (integral_quad G hXh).2]
  simp only [hent, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [trace, diag, Matrix.mul_apply, secondMomentMat, of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_comm (D _ j)]

/-- Helper (l26:pro:cost): the integral of a running sum plus a terminal term. -/
lemma integral_sum_add {N : ℕ} (a b : ℕ → Ω → ℝ) (c : Ω → ℝ)
    (ha : ∀ t < N, Integrable (a t)) (hb : ∀ t < N, Integrable (b t)) (hc : Integrable c) :
    ∫ ω, (∑ t ∈ Finset.range N, (a t ω + b t ω)) + c ω =
      (∑ t ∈ Finset.range N, ((∫ ω, a t ω) + ∫ ω, b t ω)) + ∫ ω, c ω := by
  have hab : ∀ t ∈ Finset.range N, Integrable (fun ω => a t ω + b t ω) := fun t ht =>
    (ha t (Finset.mem_range.1 ht)).add (hb t (Finset.mem_range.1 ht))
  rw [integral_add (integrable_finsetSum _ hab) hc, MeasureTheory.integral_finsetSum _ hab]
  congr 1
  exact Finset.sum_congr rfl fun t ht =>
    integral_add (ha t (Finset.mem_range.1 ht)) (hb t (Finset.mem_range.1 ht))

/-- `l26:pro:cost` Under any admissible policy, for `t = 0, …, N`,
`E[x(t)ᵀQx(t)] = E[x̂(t ∣ t)ᵀQx̂(t ∣ t)] + Tr(QΣ(t ∣ t))`, likewise with `Q_f`; consequently
`J = E[∑_{t<N} (x̂(t ∣ t)ᵀQx̂(t ∣ t) + u(t)ᵀRu(t)) + x̂(N ∣ N)ᵀQ_fx̂(N ∣ N)]
  + ∑_{t<N} Tr(QΣ(t ∣ t)) + Tr(Q_fΣ(N ∣ N))`.
DECISION: under the weights of l26:def:problem. -/
theorem lqg_cost_decomposition [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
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
      (∑ t ∈ Finset.range N, trace (Q * Sf t)) + trace (Qf * Sf N) := by
  have lqgFilt_split : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
      (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
      (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (_hu : IsLQGAdmissible A B C N x₀ w v u),
      let x := stochTraj A B 0 x₀ w u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ (∀ i, MemLp (fun ω => xf t ω i) 2) ∧
        (∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2) ∧
        IndepFun (xf t) (fun ω => x t ω - xf t ω) ∧ (∀ i, ∫ ω, (x t ω i - xf t ω i) = 0) ∧
        secondMomentMat (fun ω => x t ω - xf t ω) = kfFiltCov A C W V S₀ t := by
    intro p A B C N W V μ₀ S₀ x₀ w v _hgm u _hu x xf
    have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    obtain ⟨hpi, hpim, hpu⟩ := _hu
    have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
      (isLinStochSystem_of_isGaussMarkov _hgm N)
    have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht =>
      hLS.2.2 u (fun t ht => (hpu t ht).1) t ht
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, ⟨k, hk, hky⟩⟩ := fi t ht
    have hYm : Measurable (fun ω (j : Fin (t + 1)) =>
        gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
      rw [show (fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) =
        k ∘ fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω -
          C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u j ω from funext hky]
      exact hk.comp (measurable_pi_iff.2 fun j => (fd.2.1 j (by have := j.2; omega)).2.2.1)
    have hm : outSigma (gmOutput C (stochTraj A B 0 x₀ w u) v) (t + 1) ≤
        (inferInstance : MeasurableSpace Ω) := hYm.comap_le
    obtain ⟨-, hind⟩ := fd.2.2.2.1 t ht
    obtain ⟨hce0, hcov⟩ := fd.2.2.2.2.2.1 t ht
    have hce : xf t =ᵐ[volume] condEst x (gmOutput C x v) t (t + 1) := hce0
    have hxv : MemLp (x t) 2 := memLp_pi_iff.2 (hx2 t ht)
    have hcv : MemLp (condEst x (gmOutput C x v) t (t + 1)) 2 := hxv.condExp one_le_two
    have hDae : (fun ω => x t ω - xf t ω) =ᵐ[volume]
        fun ω => x t ω - condEst x (gmOutput C x v) t (t + 1) ω := by
      filter_upwards [hce] with ω hω
      rw [hω]
    have hDv : MemLp (fun ω => x t ω - xf t ω) 2 := (hxv.sub hcv).ae_eq hDae.symm
    have hD2 : ∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2 := memLp_pi_iff.1 hDv
    refine ⟨hx2 t ht, fun i => ?_, hD2, ?_, fun i => ?_, ?_⟩
    · have : (fun ω => xf t ω i) = fun ω => x t ω i - (x t ω i - xf t ω i) :=
        funext fun ω => by ring
      rw [this]; exact (hx2 t ht i).sub (hD2 i)
    · exact (hind.comp measurable_id hg).symm.congr
        (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm)) (Filter.EventuallyEq.of_eq rfl)
    · have hi : ∀ j, Integrable (fun ω => (fun ω => x t ω - xf t ω) ω j) := fun j =>
        (hD2 j).integrable one_le_two
      rw [show ∫ ω, (x t ω i - xf t ω i) = ∫ ω, (fun ω => x t ω - xf t ω) ω i from rfl,
        ← eval_integral hi, integral_congr_ae hDae]
      change (∫ ω, x t ω - (volume[x t | outSigma (gmOutput C x v) (t + 1)]) ω) i = 0
      rw [integral_sub (hxv.integrable one_le_two) integrable_condExp, integral_condExp hm,
        sub_self, Pi.zero_apply]
    · rw [← hcov]
      exact secondMomentMat_congr_ae hDae
  intro x xf Sf
  obtain ⟨hpi, hpim, hpu⟩ := id _hu
  have hsplit := lqgFilt_split A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
  have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht => (hsplit t ht).1
  have hq : ∀ (G : Matrix (Fin n) (Fin n) ℝ), ∀ t ≤ N,
      ∫ ω, x t ω ⬝ᵥ (G *ᵥ x t ω) = (∫ ω, xf t ω ⬝ᵥ (G *ᵥ xf t ω)) + trace (G * Sf t) := by
    intro G t ht
    obtain ⟨-, hxf2, hD2, hind, hD0, hsm⟩ := hsplit t ht
    rw [show Sf t = kfFiltCov A C W V S₀ t from rfl, ← hsm]
    exact integral_quad_split G (x t) (xf t) (fun ω => x t ω - xf t ω)
      (fun ω => by simp) hxf2 hD2 hind hD0
  refine ⟨hq Q, hq Qf, ?_⟩
  have hxq : ∀ (G : Matrix (Fin n) (Fin n) ℝ), ∀ t ≤ N,
      Integrable (fun ω => x t ω ⬝ᵥ (G *ᵥ x t ω)) := fun G t ht =>
    (integral_quad G (hx2 t ht)).1
  have hxfq : ∀ (G : Matrix (Fin n) (Fin n) ℝ), ∀ t ≤ N,
      Integrable (fun ω => xf t ω ⬝ᵥ (G *ᵥ xf t ω)) := fun G t ht =>
    (integral_quad G (hsplit t ht).2.1).1
  have huq : ∀ t < N, Integrable (fun ω => u t ω ⬝ᵥ (R *ᵥ u t ω)) := fun t ht =>
    (integral_quad R (hpu t ht).1).1
  simp only [stochCost, lqrCost, ← Finset.range_eq_Ico]
  rw [integral_sum_add (fun t ω => x t ω ⬝ᵥ (Q *ᵥ x t ω)) (fun t ω => u t ω ⬝ᵥ (R *ᵥ u t ω))
      (fun ω => x N ω ⬝ᵥ (Qf *ᵥ x N ω)) (fun t ht => hxq Q t ht.le) huq (hxq Qf N le_rfl),
    integral_sum_add (fun t ω => xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) (fun t ω => u t ω ⬝ᵥ (R *ᵥ u t ω))
      (fun ω => xf N ω ⬝ᵥ (Qf *ᵥ xf N ω)) (fun t ht => hxfq Q t ht.le) huq (hxfq Qf N le_rfl),
    hq Qf N le_rfl,
    Finset.sum_congr rfl fun t ht => by rw [hq Q t (Finset.mem_range.1 ht).le]]
  rw [show ∀ a b c : ℕ → ℝ, ∑ t ∈ Finset.range N, (a t + b t + c t) =
      ∑ t ∈ Finset.range N, (a t + c t) + ∑ t ∈ Finset.range N, b t from fun a b c => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring]
  ring

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:estimate): the predicted covariances are symmetric. -/
lemma kfPredCov_transpose {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (hV : Vᵀ = V) (hS₀ : S₀ᵀ = S₀) :
    ∀ t, (kfPredCov A C W V S₀ t)ᵀ = kfPredCov A C W V S₀ t := by
  intro t
  induction t with
  | zero => exact hS₀
  | succ t ih =>
    simp only [kfPredCov, kfGain, transpose_add, transpose_mul, transpose_sub,
      transpose_nonsing_inv, transpose_transpose, ih, hW, hV, Matrix.mul_assoc]

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:estimate): `M Σ_e Mᵀ = Σ - MCΣ` for `M = ΣCᵀΣ_e⁻¹`, `Σ_e = CΣCᵀ + V`
invertible and symmetric, `Σ` symmetric. -/
lemma kfGain_cov {p : ℕ} (C : Matrix (Fin p) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (Sg : Matrix (Fin n) (Fin n) ℝ) (hSg : Sgᵀ = Sg) (hSe : (C * Sg * Cᵀ + V)ᵀ = C * Sg * Cᵀ + V)
    (hdet : IsUnit (C * Sg * Cᵀ + V).det) :
    kfGain C V Sg * (C * Sg * Cᵀ + V) * (kfGain C V Sg)ᵀ =
      Sg - (Sg - kfGain C V Sg * C * Sg) := by
  simp only [kfGain, transpose_mul, transpose_nonsing_inv, hSe, transpose_transpose, hSg,
    sub_sub_cancel]
  rw [Matrix.mul_assoc (Sg * Cᵀ) _ (C * Sg * Cᵀ + V), nonsing_inv_mul _ hdet, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:estimate): one step of the filtered estimate. -/
lemma kfFilt_succ_fst {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    (kfFilt A B C W V u μ₀ S₀ y (t + 1)).1 = A *ᵥ (kfFilt A B C W V u μ₀ S₀ y t).1 + B *ᵥ u t +
      kfGain C V (kfPredCov A C W V S₀ (t + 1)) *ᵥ
        (y (t + 1) - C *ᵥ (kfPred A B C W V u μ₀ S₀ y (t + 1)).1) := by
  rw [← kfPred_snd_eq_kfPredCov A B C W V u μ₀ S₀ y (t + 1)]
  rfl

/-- `l26:pro:estimate` Under any admissible policy, `x̂(0 ∣ 0) = μ₀ + ε(0)` and
`x̂(t+1 ∣ t+1) = Ax̂(t ∣ t) + Bu(t) + ε(t+1)`, `ε(t) = M_te(t)`. The `ε(t)` are independent,
`ε(t) ~ 𝒩(0, W̃_t)`, `W̃_t = M_tΣ_e(t)M_tᵀ = Σ(t ∣ t-1) - Σ(t ∣ t) ≥ 0`, and `ε(t+1)` is independent
of `Y_t`, hence of `x̂(j ∣ j)` and `u(j)` for all `j ≤ t`.
DECISION: on the horizon (`ε(0), …, ε(N)`; `t < N` for `t + 1`); the identities hold for every
sample. -/
theorem lqg_estimate_dynamics [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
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
      ∀ j ≤ t, IndepFun (ε (t + 1)) (xf j) ∧ IndepFun (ε (t + 1)) (u j)) := by
  intro y xp xf Sp M Se Wt ε Y
  have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
  have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
  obtain ⟨hpi, hpim, hpu⟩ := _hu
  have hSp : ∀ t, (Sp t)ᵀ = Sp t := kfPredCov_transpose A C W V S₀ (_hgm.2.1 0).1 _hgm.1.1
    _hgm.2.2.2.1.1
  -- the record `Y_j` is a measurable function of `Y_t` for `j ≤ t`
  have hproj : ∀ j t (hjt : j ≤ t), Measurable
      (fun (c : Fin (t + 1) → Fin p → ℝ) (i : Fin (j + 1)) => c ⟨i, by have := i.2; omega⟩) :=
    fun j t _ => measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine ⟨fun ω => rfl, fun t _ ω => ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · change (kfFilt A B C W V (fun j => u j ω) μ₀ S₀ (fun j => y j ω) (t + 1)).1 = _
    rw [kfFilt_succ_fst]
    rfl
  · exact fd.1.comp (fun t z => M t *ᵥ z) fun t => measurable_mulVec' _
  · have he := fd.2.1 t ht
    have hdet : IsUnit (Se t).det := (Matrix.isUnit_iff_isUnit_det _).1 he.2.1.isUnit
    have hWt : Wt t = Sp t - kfFiltCov A C W V S₀ t :=
      kfGain_cov C V (Sp t) (hSp t) he.1 hdet
    obtain ⟨-, -, k, G, w', hGG, hw', hx⟩ :=
      (isGaussianVecPSD_iff_isGaussianVec _ _ _ he.2.1 he.1).2 he
    have hPSD : (Wt t).PosSemidef := by
      simpa only [transpose_transpose] using lqr_psd_conj he.2.1.posSemidef (M t)ᵀ
    refine ⟨?_, hWt, hPSD⟩
    have hεG : IsGaussianVecPSD (ε t) 0 (Wt t) := by
      refine ⟨?_, hPSD, k, M t * G, w', ?_, hw', fun ω => ?_⟩
      · have h1 := hPSD.1
        rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
      · change M t * G * (M t * G)ᵀ = M t * Se t * (M t)ᵀ
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G, hGG]
        exact (Matrix.mul_assoc _ _ _).symm
      · change M t *ᵥ (y t ω - C *ᵥ xp t ω) = 0 + (M t * G) *ᵥ w' ω
        rw [show y t ω - C *ᵥ xp t ω = 0 + G *ᵥ w' ω from hx ω, zero_add, zero_add,
          mulVec_mulVec]
    have hl := (isGaussianVecPSD_law (ε t) 0 (Wt t)).1 hεG
    exact ⟨hl.1.aemeasurable, hl.2⟩
  · have h := fd.2.2.1 t ht
    refine ⟨h.comp (measurable_mulVec' _) measurable_id, fun j hj => ⟨?_, ?_⟩⟩
    · obtain ⟨-, ⟨g, hg, hgx⟩, -, -⟩ := fi j (by omega)
      exact (h.comp (measurable_mulVec' (M (t + 1))) (hg.comp (hproj j t hj))).congr
        (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm))
    · exact (h.comp (measurable_mulVec' (M (t + 1))) ((hpim j).comp (hproj j t hj))).congr
        (Filter.EventuallyEq.of_eq rfl)
        (Filter.EventuallyEq.of_eq (funext fun ω => ((hpu j (by omega)).2 ω).symm))

/-- Helper (l26:thm:dp): a random vector with law `𝒩(0, Σ)` (extended sense, `Σ ≥ 0`) has finite
second moments, mean zero and second moment `Σ`. -/
lemma moments_of_hasLaw_gaussianMeasurePSD [IsProbabilityMeasure (volume : Measure Ω)]
    {k : ℕ} {Wm : Matrix (Fin k) (Fin k) ℝ} (hW : Wm.PosSemidef) {ε : Ω → Fin k → ℝ}
    (h : HasLaw ε (gaussianMeasurePSD 0 Wm)) :
    (∀ i, MemLp (fun ω => ε ω i) 2) ∧ (∀ i, ∫ ω, ε ω i = 0) ∧ secondMomentMat ε = Wm := by
  set ν := multivariateGaussian (WithLp.toLp 2 (0 : Fin k → ℝ)) Wm with hν
  have hL : gaussianMeasurePSD 0 Wm = ν.map WithLp.ofLp := rfl
  have hpi : ∀ i, MemLp (fun x : EuclideanSpace ℝ (Fin k) => x i) 2 ν := fun i =>
    IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hmem : ∀ i, MemLp (fun z : Fin k → ℝ => z i) 2 (gaussianMeasurePSD 0 Wm) := fun i => by
    rw [hL]
    exact (memLp_map_measure_iff (g := fun z : Fin k → ℝ => z i)
      (measurable_pi_apply i).aestronglyMeasurable (by fun_prop)).2 (hpi i)
  have hint : ∀ i, ∫ x, x i ∂ν = 0 := fun i => by
    have := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
      (IsGaussian.integrable_id (μ := ν))
    simp only [EuclideanSpace.proj, PiLp.proj_apply, id] at this
    rw [this, hν, integral_id_multivariateGaussian]
    rfl
  have hcomp : ∀ f : (Fin k → ℝ) → ℝ, Measurable f → ∫ ω, f (ε ω) = ∫ x, f (WithLp.ofLp x) ∂ν :=
    fun f hf => by
      rw [show (∫ ω, f (ε ω)) = (volume : Measure Ω)[f ∘ ε] from rfl,
        h.integral_comp hf.aestronglyMeasurable, hL, integral_map (by fun_prop)
          hf.aestronglyMeasurable]
  refine ⟨fun i => h.memLp_comp (hmem i), fun i => ?_, ?_⟩
  · rw [hcomp (fun z => z i) (measurable_pi_apply i)]
    exact hint i
  · ext i j
    simp only [secondMomentMat, Matrix.of_apply]
    rw [hcomp (fun z => z i * z j) ((measurable_pi_apply i).mul (measurable_pi_apply j))]
    have hc := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 (0 : Fin k → ℝ)) hW i j
    rw [covariance_eq_sub (hpi i) (hpi j), hint i, hint j, mul_zero, sub_zero] at hc
    exact hc

/-- Helper (l26:thm:dp): a matrix applied to an L² random vector is L². -/
lemma memLp_mulVec {k l : ℕ} {X : Ω → Fin l → ℝ}
    (hX : ∀ i, MemLp (fun ω => X ω i) 2) (G : Matrix (Fin k) (Fin l) ℝ) (i : Fin k) :
    MemLp (fun ω => (G *ᵥ X ω) i) 2 := by
  simp only [mulVec, dotProduct]
  exact memLp_finsetSum _ fun j _ => (hX j).const_mul _

/-- Helper (l26:thm:dp): `E[(a + ε)ᵀP(a + ε)] = aᵀPa + Tr(P W̃)` for a constant `a` and
`ε ~ 𝒩(0, W̃)`. -/
lemma integral_quad_const_add [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (Pm : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) {Wm : Matrix (Fin k) (Fin k) ℝ}
    (hW : Wm.PosSemidef) {ε : Ω → Fin k → ℝ} (h : HasLaw ε (gaussianMeasurePSD 0 Wm)) :
    Integrable (fun ω => (a + ε ω) ⬝ᵥ (Pm *ᵥ (a + ε ω))) ∧
      ∫ ω, (a + ε ω) ⬝ᵥ (Pm *ᵥ (a + ε ω)) = a ⬝ᵥ (Pm *ᵥ a) + trace (Pm * Wm) := by
  obtain ⟨h2, h0, hsm⟩ := moments_of_hasLaw_gaussianMeasurePSD hW h
  have ha : ∀ i, MemLp (fun _ : Ω => a i) 2 := fun i => memLp_const _
  have hsum : ∀ i, MemLp (fun ω => (a + ε ω) i) 2 := fun i => (ha i).add (h2 i)
  refine ⟨(integral_quad Pm hsum).1, ?_⟩
  rw [integral_quad_split Pm (fun ω => a + ε ω) (fun _ => a) ε (fun _ => rfl) ha h2
    (indepFun_const_left a ε) h0, hsm, MeasureTheory.integral_const]
  simp

/-- Helper (l26:thm:dp): `E[ZᵀGZ] = Tr(G E[ZZᵀ])` for `Z` with finite second moments. -/
lemma integral_quad_trace [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (G : Matrix (Fin k) (Fin k) ℝ) {Z : Ω → Fin k → ℝ} (hZ : ∀ i, MemLp (fun ω => Z ω i) 2) :
    ∫ ω, Z ω ⬝ᵥ (G *ᵥ Z ω) = trace (G * secondMomentMat Z) := by
  rw [(integral_quad G hZ).2]
  simp only [trace, diag, secondMomentMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)

/-- Helper (l26:thm:dp): `E[(a + D)(a + D)ᵀ] = aaᵀ + E[DDᵀ]` for `D` of mean zero. -/
lemma secondMomentMat_const_add [IsProbabilityMeasure (volume : Measure Ω)] {k : ℕ}
    (a : Fin k → ℝ) {D : Ω → Fin k → ℝ} (hD : ∀ i, MemLp (fun ω => D ω i) 2)
    (hD0 : ∀ i, ∫ ω, D ω i = 0) :
    secondMomentMat (fun ω => a + D ω) = vecMulVec a a + secondMomentMat D := by
  ext i j
  rw [Matrix.add_apply, vecMulVec_apply]
  simp only [secondMomentMat, of_apply, Pi.add_apply]
  have h1 : ∀ i, Integrable (fun ω => D ω i) := fun i => (hD i).integrable one_le_two
  have h2 : Integrable (fun ω => D ω i * D ω j) := (hD i).integrable_mul (hD j)
  have hl : Integrable (fun ω => a i * D ω j + a j * D ω i) :=
    ((h1 j).const_mul _).add ((h1 i).const_mul _)
  rw [show (fun ω => (a i + D ω i) * (a j + D ω j)) =
      fun ω => (a i * a j + (a i * D ω j + a j * D ω i)) + D ω i * D ω j from
    funext fun ω => by ring]
  have hcl : Integrable (fun ω => a i * a j + (a i * D ω j + a j * D ω i)) :=
    (integrable_const _).add hl
  rw [integral_add hcl h2, integral_add (integrable_const _) hl,
    integral_add ((h1 j).const_mul _) ((h1 i).const_mul _)]
  simp [MeasureTheory.integral_const_mul, hD0]

/-- `l26:def:value` `𝒱_N(ẑ) = ẑᵀQ_fẑ + Tr(Q_fΣ(N ∣ N))` and, for `t = N-1, …, 0`,
`𝒱_t(ẑ) = ẑᵀQẑ + Tr(QΣ(t ∣ t)) + inf_v (vᵀRv + E[𝒱_{t+1}(Aẑ + Bv + ε(t+1))])`.
DECISION: the `lqgEstValue` (stated: its unfolding), with the filtered covariances `Σ_f`
and the corrections `ε` as arguments (l26:thm:dp instantiates them). -/
theorem lqgEstValue_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sf : ℕ → Matrix (Fin n) (Fin n) ℝ) (ε : ℕ → Ω → Fin n → ℝ) (N : ℕ) :
    (∀ z, lqgEstValue A B Q R Qf Sf ε N N z = z ⬝ᵥ (Qf *ᵥ z) + trace (Qf * Sf N)) ∧
    ∀ t < N, ∀ z, lqgEstValue A B Q R Qf Sf ε N t z =
      z ⬝ᵥ (Q *ᵥ z) + trace (Q * Sf t) +
        ⨅ v : Fin m → ℝ, (v ⬝ᵥ (R *ᵥ v) +
          ∫ ω, lqgEstValue A B Q R Qf Sf ε N (t + 1) (A *ᵥ z + B *ᵥ v + ε (t + 1) ω)) := by
  refine ⟨fun z => ?_, fun t ht z => ?_⟩
  · rw [lqgEstValue, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl N))]
  · rw [lqgEstValue, ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- `l26:thm:dp` With `P_t`, `K_t`, `S_t = R + BᵀP_{t+1}B` of l20:thm:riccati,
`γ_N = Tr(Q_fΣ(N ∣ N))`,
`γ_t = γ_{t+1} + Tr(QΣ(t ∣ t)) + Tr(P_{t+1}W̃_{t+1})`: (i) `𝒱_t(ẑ) = ẑᵀP_tẑ + γ_t`, `t ≤ N`, and the
infimum is attained uniquely at `v = K_tẑ`; (ii) every admissible policy has
`J = E[𝒱_0(x̂(0 ∣ 0))] + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`, with
`E[𝒱_0(x̂(0 ∣ 0))] = Tr(P_0X̂_0) + γ_0`, `X̂_0 = E[x̂(0 ∣ 0)x̂(0 ∣ 0)ᵀ] = μ₀μ₀ᵀ + W̃_0`.
DECISION: `𝒱` is `lqgEstValue` with `Σ_f = kfFiltCov …` and corrections `ε` that are any random
vectors with `ε(t) ~ 𝒩(0, W̃_t)`, `t ≤ N` (only their laws enter); `γ_t` is written in closed form
`Tr(Q_fΣ(N ∣ N)) + ∑_{t ≤ j < N} (Tr(QΣ(j ∣ j)) + Tr(P_{j+1}W̃_{j+1}))` (the recursion's solution). -/
theorem lqgEstValue_riccati [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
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
      secondMomentMat (xf 0) = vecMulVec μ₀ μ₀ + Wt 0) := by
  have lqgFilt_split : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
      (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
      (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (_hu : IsLQGAdmissible A B C N x₀ w v u),
      let x := stochTraj A B 0 x₀ w u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ (∀ i, MemLp (fun ω => xf t ω i) 2) ∧
        (∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2) ∧
        IndepFun (xf t) (fun ω => x t ω - xf t ω) ∧ (∀ i, ∫ ω, (x t ω i - xf t ω i) = 0) ∧
        secondMomentMat (fun ω => x t ω - xf t ω) = kfFiltCov A C W V S₀ t := by
    intro p A B C N W V μ₀ S₀ x₀ w v _hgm u _hu x xf
    have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    obtain ⟨hpi, hpim, hpu⟩ := _hu
    have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
      (isLinStochSystem_of_isGaussMarkov _hgm N)
    have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht =>
      hLS.2.2 u (fun t ht => (hpu t ht).1) t ht
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, ⟨k, hk, hky⟩⟩ := fi t ht
    have hYm : Measurable (fun ω (j : Fin (t + 1)) =>
        gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
      rw [show (fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) =
        k ∘ fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω -
          C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u j ω from funext hky]
      exact hk.comp (measurable_pi_iff.2 fun j => (fd.2.1 j (by have := j.2; omega)).2.2.1)
    have hm : outSigma (gmOutput C (stochTraj A B 0 x₀ w u) v) (t + 1) ≤
        (inferInstance : MeasurableSpace Ω) := hYm.comap_le
    obtain ⟨-, hind⟩ := fd.2.2.2.1 t ht
    obtain ⟨hce0, hcov⟩ := fd.2.2.2.2.2.1 t ht
    have hce : xf t =ᵐ[volume] condEst x (gmOutput C x v) t (t + 1) := hce0
    have hxv : MemLp (x t) 2 := memLp_pi_iff.2 (hx2 t ht)
    have hcv : MemLp (condEst x (gmOutput C x v) t (t + 1)) 2 := hxv.condExp one_le_two
    have hDae : (fun ω => x t ω - xf t ω) =ᵐ[volume]
        fun ω => x t ω - condEst x (gmOutput C x v) t (t + 1) ω := by
      filter_upwards [hce] with ω hω
      rw [hω]
    have hDv : MemLp (fun ω => x t ω - xf t ω) 2 := (hxv.sub hcv).ae_eq hDae.symm
    have hD2 : ∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2 := memLp_pi_iff.1 hDv
    refine ⟨hx2 t ht, fun i => ?_, hD2, ?_, fun i => ?_, ?_⟩
    · have : (fun ω => xf t ω i) = fun ω => x t ω i - (x t ω i - xf t ω i) :=
        funext fun ω => by ring
      rw [this]; exact (hx2 t ht i).sub (hD2 i)
    · exact (hind.comp measurable_id hg).symm.congr
        (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm)) (Filter.EventuallyEq.of_eq rfl)
    · have hi : ∀ j, Integrable (fun ω => (fun ω => x t ω - xf t ω) ω j) := fun j =>
        (hD2 j).integrable one_le_two
      rw [show ∫ ω, (x t ω i - xf t ω i) = ∫ ω, (fun ω => x t ω - xf t ω) ω i from rfl,
        ← eval_integral hi, integral_congr_ae hDae]
      change (∫ ω, x t ω - (volume[x t | outSigma (gmOutput C x v) (t + 1)]) ω) i = 0
      rw [integral_sub (hxv.integrable one_le_two) integrable_condExp, integral_condExp hm,
        sub_self, Pi.zero_apply]
    · rw [← hcov]
      exact secondMomentMat_congr_ae hDae
  intro P K S Sp Sf M Wt γ 𝒱 G hε
  -- the regulator side: `P_t = Ric(P_{t+1})`, `P_N = Q_f`, `P_t ⪰ 0`
  have hPN : P N = Qf := riccatiSeq_self _ _ _ _ _ _
  have hPt : ∀ t < N, P t = riccatiStep A B Q R (P (t + 1)) := fun t ht =>
    riccatiSeq_of_lt _ _ _ _ _ _ ht
  have hPpsd : ∀ t ≤ N, (P t).PosSemidef :=
    riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf
  -- `W̃_t ⪰ 0` (the innovation covariance is positive definite, e.g. for the zero policy)
  have hadm0 : IsLQGAdmissible A B C N x₀ w v (fun _ _ => (0 : Fin m → ℝ)) :=
    ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨fun _ => memLp_const 0, fun _ => rfl⟩⟩
  have hWt : ∀ t ≤ N, (Wt t).PosSemidef := fun t ht =>
    ((lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm _ hadm0).2.2.2.1 t ht).2.2
  -- completion of squares at each stage
  have hsq : ∀ t < N, ∀ z v', z ⬝ᵥ (Q *ᵥ z) + v' ⬝ᵥ (R *ᵥ v') +
      (A *ᵥ z + B *ᵥ v') ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v')) =
        z ⬝ᵥ (P t *ᵥ z) + (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun t ht z v' => by
    obtain ⟨-, h2, -, -, -, hK, hP⟩ :=
      riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)
    rw [hPt t ht, ← hP]
    have := h2 z v'
    rw [hK] at this
    exact this
  have hlt : ∀ t < N, ∀ z v', v' ≠ K t *ᵥ z → z ⬝ᵥ (P t *ᵥ z) < z ⬝ᵥ (Q *ᵥ z) +
      v' ⬝ᵥ (R *ᵥ v') + (A *ᵥ z + B *ᵥ v') ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v')) :=
    fun t ht z v' hv => by
      obtain ⟨-, -, -, h4, -, hK, hP⟩ :=
        riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)
      rw [hPt t ht, ← hP]
      exact h4 z v' (by rw [hK]; exact hv)
  have hSpd : ∀ t < N, (S t).PosDef := fun t ht =>
    (riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)).1
  have hγ : ∀ t < N, γ t = γ (t + 1) + trace (Q * Sf t) + trace (P (t + 1) * Wt (t + 1)) :=
    fun t ht => by
      simp only [γ]
      rw [Finset.sum_eq_sum_Ico_succ_bot ht]
      ring
  -- the stage cost `G` given the closed form of `𝒱_{t+1}`
  have hGf : ∀ t < N, (∀ z, 𝒱 (t + 1) z = z ⬝ᵥ (P (t + 1) *ᵥ z) + γ (t + 1)) → ∀ z v',
      G t z v' = z ⬝ᵥ (Q *ᵥ z) + v' ⬝ᵥ (R *ᵥ v') +
        (A *ᵥ z + B *ᵥ v') ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v')) - z ⬝ᵥ (Q *ᵥ z) +
          (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) := fun t ht hV z v' => by
    obtain ⟨hint, hval⟩ := integral_quad_const_add (P (t + 1)) (A *ᵥ z + B *ᵥ v')
      (hWt (t + 1) ht) (hε (t + 1) ht)
    simp only [G, hV]
    rw [integral_add hint (integrable_const _), hval, MeasureTheory.integral_const]
    simp only [probReal_univ, one_smul]
    ring
  have hinf : ∀ t < N, (∀ z, 𝒱 (t + 1) z = z ⬝ᵥ (P (t + 1) *ᵥ z) + γ (t + 1)) → ∀ z,
      ⨅ v', G t z v' = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) := fun t ht hV z => by
    have hG : ∀ v', G t z v' = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) +
          (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun v' => by
      rw [hGf t ht hV z v', hsq t ht z v']; ring
    have hq : ∀ v', 0 ≤ (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun v' =>
      lqr_res_nonneg (hSpd t ht) _
    refine le_antisymm ((ciInf_le ⟨z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)), ?_⟩ (K t *ᵥ z)).trans ?_)
      (le_ciInf fun v' => ?_)
    · rintro _ ⟨v', rfl⟩
      change _ ≤ G t z v'
      rw [hG v']; linarith [hq v']
    · rw [hG, sub_self, mulVec_zero, dotProduct_zero, add_zero]
    · change _ ≤ G t z v'
      rw [hG v']; linarith [hq v']
  -- (i) by backward induction
  have hV : ∀ k t, t + k = N → ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t := by
    intro k
    induction k with
    | zero =>
      intro t ht z
      rw [show t = N by omega]
      change lqgEstValue A B Q R Qf Sf ε N N z = _
      rw [(lqgEstValue_spec A B Q Qf R Sf ε N).1 z, hPN]
      simp [γ]
    | succ k ih =>
      intro t ht z
      have htN : t < N := by omega
      have hV1 := ih (t + 1) (by omega)
      change lqgEstValue A B Q R Qf Sf ε N t z = _
      rw [(lqgEstValue_spec A B Q Qf R Sf ε N).2 t htN z]
      change z ⬝ᵥ (Q *ᵥ z) + trace (Q * Sf t) + ⨅ v', G t z v' = _
      rw [hinf t htN hV1 z, hγ t htN]
      ring
  have hVt : ∀ t ≤ N, ∀ z, 𝒱 t z = z ⬝ᵥ (P t *ᵥ z) + γ t := fun t ht => hV (N - t) t (by omega)
  refine ⟨hVt, fun t ht z => ?_, ?_⟩
  · -- (ii) the minimizer
    have hV1 := hVt (t + 1) ht
    have hG : ∀ v', G t z v' = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (trace (P (t + 1) * Wt (t + 1)) + γ (t + 1)) +
          (v' - K t *ᵥ z) ⬝ᵥ (S t *ᵥ (v' - K t *ᵥ z)) := fun v' => by
      rw [hGf t ht hV1 z v', hsq t ht z v']; ring
    refine ⟨?_, fun v' hv' => ?_⟩
    · rw [hinf t ht hV1 z, hG, sub_self, mulVec_zero, dotProduct_zero, add_zero]
    · by_contra hne
      have h1 := hlt t ht z v' hne
      rw [hinf t ht hV1 z, hGf t ht hV1 z v'] at hv'
      linarith
  · intro u hu xf
    have est := lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    have hsp := lqgFilt_split A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    obtain ⟨π, hπm, hpu⟩ := id hu
    set y := gmOutput C (stochTraj A B 0 x₀ w u) v with hy
    set η : ℕ → Ω → Fin n → ℝ := fun t ω =>
      M t *ᵥ (y t ω - C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω) with hη
    have he0 : ∀ ω, xf 0 ω = μ₀ + η 0 ω := est.1
    have hes : ∀ t < N, ∀ ω, xf (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω + η (t + 1) ω := est.2.1
    have hlaw : ∀ t ≤ N, HasLaw (η t) (gaussianMeasurePSD 0 (Wt t)) volume :=
      fun t ht => (est.2.2.2.1 t ht).1
    have hηm : ∀ t ≤ N, (∀ i, MemLp (fun ω => η t ω i) 2) ∧ (∀ i, ∫ ω, η t ω i = 0) ∧
        secondMomentMat (η t) = Wt t := fun t ht =>
      moments_of_hasLaw_gaussianMeasurePSD (hWt t ht) (hlaw t ht)
    have hxf2 : ∀ t ≤ N, ∀ i, MemLp (fun ω => xf t ω i) 2 := fun t ht => (hsp t ht).2.1
    have hu2 : ∀ t < N, ∀ i, MemLp (fun ω => u t ω i) 2 := fun t ht => (hpu t ht).1
    have hr2 : ∀ t < N, ∀ i, MemLp (fun ω => (u t ω - K t *ᵥ xf t ω) i) 2 := fun t ht i =>
      (hu2 t ht i).sub (memLp_mulVec (hxf2 t ht.le) (K t) i)
    -- one stage of the telescoping identity
    have hstage : ∀ j < N,
        (∫ ω, xf (j + 1) ω ⬝ᵥ (P (j + 1) *ᵥ xf (j + 1) ω)) =
          (∫ ω, xf j ω ⬝ᵥ (P j *ᵥ xf j ω)) - (∫ ω, xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) -
            (∫ ω, u j ω ⬝ᵥ (R *ᵥ u j ω)) +
            (∫ ω, (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω))) +
            trace (P (j + 1) * Wt (j + 1)) := fun j hj => by
      obtain ⟨g, hgm, hg⟩ := (fi j hj.le).2.1
      have hind : IndepFun (η (j + 1)) (fun ω (i : Fin (j + 1)) => y i ω) :=
        (est.2.2.2.2 j hj).1
      let F : (Fin (j + 1) → Fin p → ℝ) → Fin n → ℝ := fun Yv => A *ᵥ g Yv + B *ᵥ π j Yv
      have hFm : Measurable F :=
        ((measurable_mulVec' A).comp hgm).add ((measurable_mulVec' B).comp (hπm j))
      have haeq : (fun ω => A *ᵥ xf j ω + B *ᵥ u j ω) = F ∘ fun ω (i : Fin (j + 1)) => y i ω :=
        funext fun ω => by
          simp only [F, Function.comp_apply]
          rw [← hg ω, ← (hpu j hj).2 ω]
      have hindF : IndepFun (fun ω => A *ᵥ xf j ω + B *ᵥ u j ω) (η (j + 1)) := by
        rw [haeq]; exact (hind.comp measurable_id hFm).symm
      have ha2 : ∀ i, MemLp (fun ω => (A *ᵥ xf j ω + B *ᵥ u j ω) i) 2 := fun i =>
        (memLp_mulVec (hxf2 j hj.le) A i).add (memLp_mulVec (hu2 j hj) B i)
      obtain ⟨hη2, hη0, hηs⟩ := hηm (j + 1) hj
      rw [integral_quad_split (P (j + 1)) (xf (j + 1)) _ (η (j + 1)) (hes j hj) ha2 hη2 hindF hη0,
        hηs]
      have hpt : ∀ ω, (A *ᵥ xf j ω + B *ᵥ u j ω) ⬝ᵥ (P (j + 1) *ᵥ (A *ᵥ xf j ω + B *ᵥ u j ω)) =
          xf j ω ⬝ᵥ (P j *ᵥ xf j ω) - xf j ω ⬝ᵥ (Q *ᵥ xf j ω) - u j ω ⬝ᵥ (R *ᵥ u j ω) +
            (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω)) := fun ω => by
        have := hsq j hj (xf j ω) (u j ω); linarith
      have iP : Integrable (fun ω => xf j ω ⬝ᵥ (P j *ᵥ xf j ω)) :=
        (integral_quad _ (hxf2 j hj.le)).1
      have iQ : Integrable (fun ω => xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) :=
        (integral_quad _ (hxf2 j hj.le)).1
      have iR : Integrable (fun ω => u j ω ⬝ᵥ (R *ᵥ u j ω)) := (integral_quad _ (hu2 j hj)).1
      have iS : Integrable (fun ω => (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω))) :=
        (integral_quad _ (hr2 j hj)).1
      have iPQ : Integrable (fun ω => xf j ω ⬝ᵥ (P j *ᵥ xf j ω) - xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) :=
        iP.sub iQ
      have iPQR : Integrable (fun ω => xf j ω ⬝ᵥ (P j *ᵥ xf j ω) - xf j ω ⬝ᵥ (Q *ᵥ xf j ω) -
          u j ω ⬝ᵥ (R *ᵥ u j ω)) := iPQ.sub iR
      rw [integral_congr_ae (ae_of_all _ hpt), integral_add iPQR iS, integral_sub iPQ iR,
        integral_sub iP iQ]
    have htel : (∫ ω, xf N ω ⬝ᵥ (P N *ᵥ xf N ω)) - ∫ ω, xf 0 ω ⬝ᵥ (P 0 *ᵥ xf 0 ω) =
        ∑ j ∈ Finset.range N, ((∫ ω, (u j ω - K j *ᵥ xf j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ xf j ω))) +
          trace (P (j + 1) * Wt (j + 1)) - ((∫ ω, xf j ω ⬝ᵥ (Q *ᵥ xf j ω)) +
            ∫ ω, u j ω ⬝ᵥ (R *ᵥ u j ω))) := by
      rw [← Finset.sum_range_sub (fun j => ∫ ω, xf j ω ⬝ᵥ (P j *ᵥ xf j ω))]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hstage j (Finset.mem_range.1 hj)]
      ring
    obtain ⟨-, -, hJ⟩ :=
      lqg_cost_decomposition A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm u hu
    have hsm0 : secondMomentMat (xf 0) = vecMulVec μ₀ μ₀ + Wt 0 := by
      rw [show xf 0 = fun ω => μ₀ + η 0 ω from funext he0,
        secondMomentMat_const_add μ₀ (hηm 0 (Nat.zero_le _)).1 (hηm 0 (Nat.zero_le _)).2.1,
        (hηm 0 (Nat.zero_le _)).2.2]
    have hV0 : (∫ ω, 𝒱 0 (xf 0 ω)) = trace (P 0 * secondMomentMat (xf 0)) + γ 0 := by
      simp only [hVt 0 (Nat.zero_le _)]
      rw [integral_add (integral_quad _ (hxf2 0 (Nat.zero_le _))).1 (integrable_const _),
        integral_quad_trace _ (hxf2 0 (Nat.zero_le _)), MeasureTheory.integral_const]
      simp
    refine ⟨?_, hV0, hsm0⟩
    rw [hJ, hV0, ← integral_quad_trace _ (hxf2 0 (Nat.zero_le _)),
      integral_sum_add (fun t ω => xf t ω ⬝ᵥ (Q *ᵥ xf t ω)) (fun t ω => u t ω ⬝ᵥ (R *ᵥ u t ω))
        (fun ω => xf N ω ⬝ᵥ (Qf *ᵥ xf N ω))
        (fun t ht => (integral_quad _ (hxf2 t ht.le)).1)
        (fun t ht => (integral_quad _ (hu2 t ht)).1)
        (integral_quad _ (hxf2 N le_rfl)).1,
      MeasureTheory.integral_finsetSum _ fun t ht =>
        (integral_quad _ (hr2 t (Finset.mem_range.1 ht))).1]
    rw [hPN] at htel
    simp only [γ, ← Finset.range_eq_Ico, Finset.sum_add_distrib, Finset.sum_sub_distrib] at htel ⊢
    linarith

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): the filtered estimate is the measurement update of the
prediction. -/
lemma lqgFilt_eq_pred {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω = lqgPred A B C W V μ₀ S₀ x₀ w v u t ω +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (gmOutput C (stochTraj A B 0 x₀ w u) v t ω -
        C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω) := by
  simp only [lqgFilt, lqgPred, kfFilt]
  rw [kfPred_snd_eq_kfPredCov]

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): the time update of the filter along the closed loop. -/
lemma lqgPred_succ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    lqgPred A B C W V μ₀ S₀ x₀ w v u (t + 1) ω =
      A *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω + B *ᵥ u t ω := by
  rw [lqgFilt_eq_pred]
  simp only [lqgPred]
  rw [kfPred, kfPred_snd_eq_kfPredCov]

/-- Helper (l26:thm:separation): the prediction of the LQG controller `u(t) = K_tx̂(t ∣ t)` as a
function of the output record. -/
noncomputable def ctrlPred {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : (t : ℕ) → (Fin t → Fin p → ℝ) → Fin n → ℝ
  | 0, _ => μ₀
  | t + 1, r =>
    A *ᵥ (ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc))) +
    B *ᵥ (K t *ᵥ (ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
      kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc))))

/-- Helper (l26:thm:separation): the control law of the LQG controller on the record `Y_t`. -/
noncomputable def ctrlPol {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (r : Fin (t + 1) → Fin p → ℝ) : Fin m → ℝ :=
  K t *ᵥ (ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
    kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
      (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc)))

/-- Helper (l26:thm:separation): `ctrlPred` and `ctrlPol` are Borel measurable. -/
lemma measurable_ctrlPol {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    Measurable (ctrlPred A B C W V S₀ μ₀ K t) ∧ Measurable (ctrlPol A B C W V S₀ μ₀ K t) := by
  have step : ∀ t, Measurable (ctrlPred A B C W V S₀ μ₀ K t) →
      Measurable (fun r : Fin (t + 1) → Fin p → ℝ =>
        ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc) +
          kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
            (r (Fin.last t) - C *ᵥ ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc))) :=
    fun t ih => by
      have hz : Measurable (fun r : Fin (t + 1) → Fin p → ℝ =>
          ctrlPred A B C W V S₀ μ₀ K t (fun j => r j.castSucc)) :=
        ih.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
      exact hz.add ((measurable_mulVec' _).comp
        ((measurable_pi_apply _).sub ((measurable_mulVec' C).comp hz)))
  have hP : ∀ t, Measurable (ctrlPred A B C W V S₀ μ₀ K t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      exact ((measurable_mulVec' A).comp (step t ih)).add
        ((measurable_mulVec' B).comp ((measurable_mulVec' (K t)).comp (step t ih)))
  exact ⟨hP t, (measurable_mulVec' (K t)).comp (step t (hP t))⟩

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): along a closed loop with `u(t) = K_tx̂(t ∣ t)`, `t < N`, the
prediction is `ctrlPred` of the record and `u(t)` is `ctrlPol` of the record. -/
lemma lqgCtrl_rec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) :
    let y := gmOutput C (stochTraj A B 0 x₀ w u) v
    (∀ t ≤ N, ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      ctrlPred A B C W V S₀ μ₀ K t (fun j => y j ω)) ∧
    ∀ t < N, ∀ ω, u t ω = ctrlPol A B C W V S₀ μ₀ K t (fun j => y j ω) := by
  intro y
  have hP : ∀ t ≤ N, ∀ ω, lqgPred A B C W V μ₀ S₀ x₀ w v u t ω =
      ctrlPred A B C W V S₀ μ₀ K t (fun j => y j ω) := by
    intro t
    induction t with
    | zero => intro _ ω; rfl
    | succ t ih =>
      intro ht ω
      rw [lqgPred_succ, hu t (by omega) ω, lqgFilt_eq_pred, ih (by omega) ω, ctrlPred]
      simp only [Fin.val_castSucc, Fin.val_last]
      rfl
  refine ⟨hP, fun t ht ω => ?_⟩
  rw [hu t ht ω, lqgFilt_eq_pred, hP t ht.le ω, ctrlPol]
  simp only [Fin.val_castSucc, Fin.val_last]
  rfl

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): the closed loop of the LQG controller, state and prediction. -/
noncomputable def ctrlPair {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (ω : Ω) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x₀ ω, μ₀)
  | t + 1 =>
    let q := ctrlPair A B C W V S₀ μ₀ K x₀ w v ω t
    let xf := q.2 + kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (C *ᵥ q.1 + v t ω - C *ᵥ q.2)
    (A *ᵥ q.1 + B *ᵥ (K t *ᵥ xf) + w t ω, A *ᵥ xf + B *ᵥ (K t *ᵥ xf))

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): a closed loop with `u(t) = K_tx̂(t ∣ t)` at every `t` exists. -/
lemma exists_lqgCtrl {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : ℕ → Ω → Fin m → ℝ, ∀ t, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω := by
  let q := ctrlPair A B C W V S₀ μ₀ K x₀ w v
  let u : ℕ → Ω → Fin m → ℝ := fun t ω => K t *ᵥ ((q ω t).2 +
    kfGain C V (kfPredCov A C W V S₀ t) *ᵥ (C *ᵥ (q ω t).1 + v t ω - C *ᵥ (q ω t).2))
  have hx : ∀ s ω, stochTraj A B 0 x₀ w u s ω = (q ω s).1 := by
    intro s ω
    induction s with
    | zero => rfl
    | succ s ih => rw [stochTraj_zero_succ, ih]; rfl
  have hy : ∀ s ω, gmOutput C (stochTraj A B 0 x₀ w u) v s ω = C *ᵥ (q ω s).1 + v s ω :=
    fun s ω => by change C *ᵥ stochTraj A B 0 x₀ w u s ω + v s ω = _; rw [hx]
  have hz : ∀ s ω, lqgPred A B C W V μ₀ S₀ x₀ w v u s ω = (q ω s).2 := by
    intro s ω
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [lqgPred_succ, lqgFilt_eq_pred, ih, hy]
      rfl
  refine ⟨u, fun t ω => ?_⟩
  rw [lqgFilt_eq_pred, hz, hy]

/-- Helper (l26:thm:separation): a closed loop with `u(t) = K_tx̂(t ∣ t)`, `t < N`, is
admissible. -/
lemma lqgCtrl_admissible [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ t < N, ∀ ω, u t ω = K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) :
    IsLQGAdmissible A B C N x₀ w v u := by
  set x := stochTraj A B 0 x₀ w u with hxdef
  set xp := lqgPred A B C W V μ₀ S₀ x₀ w v u with hxp
  set xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u with hxf
  obtain ⟨-, hrec⟩ := lqgCtrl_rec A B C N W V μ₀ S₀ x₀ w v K u hu
  have hx0 : HasFiniteSecondMoments x₀ := (isGaussianVecPSD_moments hgm.2.2.2.1).1
  have hw : ∀ t, HasFiniteSecondMoments (w t) := fun t => (isGaussianVecPSD_moments (hgm.2.1 t)).1
  have hv : ∀ t, HasFiniteSecondMoments (v t) := fun t =>
    (isGaussianVec_moments (v t) 0 V (hgm.2.2.1 t)).1
  have hfilt : ∀ t, HasFiniteSecondMoments (x t) → HasFiniteSecondMoments (xp t) →
      HasFiniteSecondMoments (xf t) := fun t hx hp i => by
    have h : (fun ω => xf t ω i) = fun ω => (xp t ω + kfGain C V (kfPredCov A C W V S₀ t) *ᵥ
        (C *ᵥ x t ω + v t ω - C *ᵥ xp t ω)) i :=
      funext fun ω => by rw [hxf, lqgFilt_eq_pred]; rfl
    rw [h]
    exact (hp i).add (memLp_mulVec (X := fun ω => C *ᵥ x t ω + v t ω - C *ᵥ xp t ω)
      (fun j => ((memLp_mulVec hx C j).add (hv t j)).sub (memLp_mulVec hp C j)) _ i)
  have hut : ∀ t < N, HasFiniteSecondMoments (xf t) → HasFiniteSecondMoments (u t) :=
    fun t ht hf i => by
      have h : (fun ω => u t ω i) = fun ω => (K t *ᵥ xf t ω) i :=
        funext fun ω => by rw [hu t ht ω]
      rw [h]
      exact memLp_mulVec hf (K t) i
  have hL2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ HasFiniteSecondMoments (xp t) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hx0, fun i => memLp_const (μ₀ i)⟩
    | succ t ih =>
      intro ht
      obtain ⟨hx, hp⟩ := ih (by omega)
      have hf := hfilt t hx hp
      have hu2 := hut t (by omega) hf
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have h : (fun ω => x (t + 1) ω i) = fun ω => (A *ᵥ x t ω + B *ᵥ u t ω + w t ω) i :=
          funext fun ω => by rw [hxdef, stochTraj_zero_succ]
        rw [h]
        exact ((memLp_mulVec hx A i).add (memLp_mulVec hu2 B i)).add (hw t i)
      · have h : (fun ω => xp (t + 1) ω i) = fun ω => (A *ᵥ xf t ω + B *ᵥ u t ω) i :=
          funext fun ω => by rw [hxp, lqgPred_succ]
        rw [h]
        exact (memLp_mulVec hf A i).add (memLp_mulVec hu2 B i)
  refine ⟨ctrlPol A B C W V S₀ μ₀ K, fun t => (measurable_ctrlPol A B C W V S₀ μ₀ K t).2,
    fun t ht => ⟨hut t ht (hfilt t (hL2 t ht.le).1 (hL2 t ht.le).2), hrec t ht⟩⟩

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:separation): `Tr(P aaᵀ) = aᵀPa`. -/
lemma trace_mul_vecMulVec_self {k : ℕ} (Pm : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) :
    trace (Pm * vecMulVec a a) = a ⬝ᵥ (Pm *ᵥ a) := by
  rw [trace]
  simp only [diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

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
theorem lqg_separation [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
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
        u t ω = (K t * (1 - M t * C)) *ᵥ xp t ω + (K t * M t) *ᵥ y t ω) := by
  have lqgFilt_split : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
      (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
      (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
      (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (_hu : IsLQGAdmissible A B C N x₀ w v u),
      let x := stochTraj A B 0 x₀ w u
      let xf := lqgFilt A B C W V μ₀ S₀ x₀ w v u
      ∀ t ≤ N, HasFiniteSecondMoments (x t) ∧ (∀ i, MemLp (fun ω => xf t ω i) 2) ∧
        (∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2) ∧
        IndepFun (xf t) (fun ω => x t ω - xf t ω) ∧ (∀ i, ∫ ω, (x t ω i - xf t ω i) = 0) ∧
        secondMomentMat (fun ω => x t ω - xf t ω) = kfFiltCov A C W V S₀ t := by
    intro p A B C N W V μ₀ S₀ x₀ w v _hgm u _hu x xf
    have fd := lqg_feedback_distributions A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    have fi := lqg_feedback_information A B C N W V μ₀ S₀ x₀ w v _hgm u _hu
    obtain ⟨hpi, hpim, hpu⟩ := _hu
    have hLS := (isLinStochSystem_spec A B N W μ₀ S₀ x₀ w).2.2
      (isLinStochSystem_of_isGaussMarkov _hgm N)
    have hx2 : ∀ t ≤ N, HasFiniteSecondMoments (x t) := fun t ht =>
      hLS.2.2 u (fun t ht => (hpu t ht).1) t ht
    intro t ht
    obtain ⟨-, ⟨g, hg, hgx⟩, -, ⟨k, hk, hky⟩⟩ := fi t ht
    have hYm : Measurable (fun ω (j : Fin (t + 1)) =>
        gmOutput C (stochTraj A B 0 x₀ w u) v j ω) := by
      rw [show (fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) =
        k ∘ fun ω (j : Fin (t + 1)) => gmOutput C (stochTraj A B 0 x₀ w u) v j ω -
          C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u j ω from funext hky]
      exact hk.comp (measurable_pi_iff.2 fun j => (fd.2.1 j (by have := j.2; omega)).2.2.1)
    have hm : outSigma (gmOutput C (stochTraj A B 0 x₀ w u) v) (t + 1) ≤
        (inferInstance : MeasurableSpace Ω) := hYm.comap_le
    obtain ⟨-, hind⟩ := fd.2.2.2.1 t ht
    obtain ⟨hce0, hcov⟩ := fd.2.2.2.2.2.1 t ht
    have hce : xf t =ᵐ[volume] condEst x (gmOutput C x v) t (t + 1) := hce0
    have hxv : MemLp (x t) 2 := memLp_pi_iff.2 (hx2 t ht)
    have hcv : MemLp (condEst x (gmOutput C x v) t (t + 1)) 2 := hxv.condExp one_le_two
    have hDae : (fun ω => x t ω - xf t ω) =ᵐ[volume]
        fun ω => x t ω - condEst x (gmOutput C x v) t (t + 1) ω := by
      filter_upwards [hce] with ω hω
      rw [hω]
    have hDv : MemLp (fun ω => x t ω - xf t ω) 2 := (hxv.sub hcv).ae_eq hDae.symm
    have hD2 : ∀ i, MemLp (fun ω => x t ω i - xf t ω i) 2 := memLp_pi_iff.1 hDv
    refine ⟨hx2 t ht, fun i => ?_, hD2, ?_, fun i => ?_, ?_⟩
    · have : (fun ω => xf t ω i) = fun ω => x t ω i - (x t ω i - xf t ω i) :=
        funext fun ω => by ring
      rw [this]; exact (hx2 t ht i).sub (hD2 i)
    · exact (hind.comp measurable_id hg).symm.congr
        (Filter.EventuallyEq.of_eq (funext fun ω => (hgx ω).symm)) (Filter.EventuallyEq.of_eq rfl)
    · have hi : ∀ j, Integrable (fun ω => (fun ω => x t ω - xf t ω) ω j) := fun j =>
        (hD2 j).integrable one_le_two
      rw [show ∫ ω, (x t ω i - xf t ω i) = ∫ ω, (fun ω => x t ω - xf t ω) ω i from rfl,
        ← eval_integral hi, integral_congr_ae hDae]
      change (∫ ω, x t ω - (volume[x t | outSigma (gmOutput C x v) (t + 1)]) ω) i = 0
      rw [integral_sub (hxv.integrable one_le_two) integrable_condExp, integral_condExp hm,
        sub_self, Pi.zero_apply]
    · rw [← hcov]
      exact secondMomentMat_congr_ae hDae
  intro P K Sp Sf M Wt γ Jstar IsLQGCtrl
  have hPpsd : ∀ t ≤ N, (P t).PosSemidef :=
    riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf
  have hSpd : ∀ t < N, (R + Bᵀ * P (t + 1) * B).PosDef := fun t ht =>
    (riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1)) (hPpsd (t + 1) ht)).1
  set c := trace (P 0 * (vecMulVec μ₀ μ₀ + Wt 0)) + γ 0 with hc
  -- the residual of a policy at stage `t`
  let res : (ℕ → Ω → Fin m → ℝ) → ℕ → Ω → ℝ := fun u t ω =>
    (u t ω - K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) ⬝ᵥ
      ((R + Bᵀ * P (t + 1) * B) *ᵥ (u t ω - K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω))
  -- every admissible policy costs `c` plus the expected residuals (l26:thm:dp)
  have hJ : ∀ u, IsLQGAdmissible A B C N x₀ w v u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
        c + ∫ ω, ∑ t ∈ Finset.range N, res u t ω := by
    intro u hu
    have est := lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v _hgm u hu
    have hε : ∀ t ≤ N, HasLaw (fun ω => M t *ᵥ (gmOutput C (stochTraj A B 0 x₀ w u) v t ω -
        C *ᵥ lqgPred A B C W V μ₀ S₀ x₀ w v u t ω)) (gaussianMeasurePSD 0 (Wt t)) volume :=
      fun t ht => (est.2.2.2.1 t ht).1
    obtain ⟨-, -, h3⟩ := lqgEstValue_riccati A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm _ hε
    obtain ⟨h31, h32, h33⟩ := h3 u hu
    rw [h31, h32, h33]
  -- the residual sum is integrable and nonnegative
  have hres : ∀ u, IsLQGAdmissible A B C N x₀ w v u → ∀ t < N,
      Integrable (res u t) ∧ 0 ≤ᵐ[volume] res u t := by
    intro u hu t ht
    have hsp := lqgFilt_split A B C N W V μ₀ S₀ x₀ w v _hgm u hu t ht.le
    obtain ⟨_, _, hpu⟩ := id hu
    have hr2 : ∀ i, MemLp (fun ω =>
        (u t ω - K t *ᵥ lqgFilt A B C W V μ₀ S₀ x₀ w v u t ω) i) 2 := fun i =>
      ((hpu t ht).1 i).sub (memLp_mulVec hsp.2.1 (K t) i)
    exact ⟨(integral_quad _ hr2).1, ae_of_all _ fun ω => lqr_res_nonneg (hSpd t ht) _⟩
  have hsum : ∀ u, IsLQGAdmissible A B C N x₀ w v u →
      Integrable (fun ω => ∑ t ∈ Finset.range N, res u t ω) ∧
        0 ≤ᵐ[volume] fun ω => ∑ t ∈ Finset.range N, res u t ω := by
    intro u hu
    refine ⟨integrable_finsetSum _ fun t ht => (hres u hu t (Finset.mem_range.1 ht)).1, ?_⟩
    have hae : ∀ᵐ ω ∂volume, ∀ t ∈ Finset.range N, 0 ≤ res u t ω :=
      (Filter.eventually_all_finset _).2 fun t ht => (hres u hu t (Finset.mem_range.1 ht)).2
    filter_upwards [hae] with ω hω
    exact Finset.sum_nonneg hω
  -- the LQG controller: admissible, with zero residuals
  have hctrl : ∀ u, IsLQGCtrl u → IsLQGAdmissible A B C N x₀ w v u ∧
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = c := by
    intro u hu
    have had := lqgCtrl_admissible A B C N W V μ₀ S₀ x₀ w v _hgm K u hu
    refine ⟨had, ?_⟩
    rw [hJ u had]
    have h0 : (fun ω => ∑ t ∈ Finset.range N, res u t ω) = fun _ => 0 :=
      funext fun ω => Finset.sum_eq_zero fun t ht => by
        simp only [res]
        rw [← hu t (Finset.mem_range.1 ht) ω, sub_self, mulVec_zero, dotProduct_zero]
    rw [h0, MeasureTheory.integral_zero, add_zero]
  obtain ⟨us, hus⟩ := exists_lqgCtrl A B C W V μ₀ S₀ x₀ w v K
  have hus' : IsLQGCtrl us := fun t _ ω => hus t ω
  have hJs : Jstar = c := by
    refine IsLeast.csInf_eq ⟨⟨us, (hctrl us hus').1, (hctrl us hus').2.symm⟩, ?_⟩
    rintro J ⟨u, hu, rfl⟩
    rw [hJ u hu]
    exact le_add_of_nonneg_right (integral_nonneg_of_ae (hsum u hu).2)
  refine ⟨⟨us, hus'⟩, fun u hu => ⟨(hctrl u hu).1, (hctrl u hu).2.trans hJs.symm⟩,
    fun u hu hopt t ht => ?_, hJs, ?_, fun t => ⟨rfl, rfl⟩, fun u hu => ?_⟩
  · -- (i) an optimal policy has zero residuals a.s.
    rw [hJ u hu, hJs] at hopt
    have hint : ∫ ω, ∑ t ∈ Finset.range N, res u t ω = 0 := by linarith
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hsum u hu).2 (hsum u hu).1).1 hint
    have hae : ∀ᵐ ω ∂volume, ∀ t ∈ Finset.range N, 0 ≤ res u t ω :=
      (Filter.eventually_all_finset _).2 fun t ht => (hres u hu t (Finset.mem_range.1 ht)).2
    filter_upwards [hz, hae] with ω hω hω0
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hω0).1 hω t (Finset.mem_range.2 ht)
    exact sub_eq_zero.1 ((lqr_res_eq_zero (hSpd t ht) _).1 h1)
  · -- (ii) the expanded value
    rw [hc, mul_add, trace_add, trace_mul_vecMulVec_self]
    simp only [γ, Finset.range_eq_Ico]
    ring
  · -- (iv) the controller equations
    intro y xp xf
    refine ⟨fun ω => rfl, fun t ht ω => ?_⟩
    have hf : xf t ω = xp t ω + M t *ᵥ (y t ω - C *ᵥ xp t ω) :=
      lqgFilt_eq_pred _ _ _ _ _ _ _ _ _ _ _ _ _
    have hf' : xf t ω = (1 - M t * C) *ᵥ xp t ω + M t *ᵥ y t ω := by
      rw [hf, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec]
      abel
    have hut : u t ω = K t *ᵥ xf t ω := hu t ht ω
    refine ⟨hf', hut, ?_, ?_⟩
    · change lqgPred A B C W V μ₀ S₀ x₀ w v u (t + 1) ω = _
      rw [lqgPred_succ, hut, add_mulVec, mulVec_mulVec]
    · rw [hut, hf', mulVec_add, mulVec_mulVec, mulVec_mulVec]

/-- `l26:thm:three` With `c_0 = ∑_{t=1}^N Tr(WP_t)` and `X = Σ₀ + μ₀μ₀ᵀ`, every admissible policy
has
`J = Tr(XP_0) + c_0 + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))
  + E[∑_{t<N} (u(t) - K_tx̂(t ∣ t))ᵀS_t(u(t) - K_tx̂(t ∣ t))]`; consequently
`J⋆_LQG = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t) + ∑_{t<N} Tr(K_tᵀS_tK_tΣ(t ∣ t))`. The first two terms are
the full-information optimum `J⋆` of l23:thm:solution, and `K_tᵀS_tK_t = Q + AᵀP_{t+1}A - P_t`.
DECISION: `J⋆` of l23:thm:solution is Ch. 23's `lqsMinCost` over `IsNonanticipativeInput 0 N x₀ w`
for the same `x₀`, `w`; the identity is for `t < N`; the under-braced names are not formalized. -/
theorem lqg_cost_three_terms [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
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
    ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t := by
  intro P K S Sf c₀ X E
  have hgm0 := _hgm
  have hPs : ∀ t ≤ N, (P t)ᵀ = P t := fun t ht =>
    transpose_eq_of_posSemidef (riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf t ht)
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef _hR.posSemidef
  have h4 : ∀ t < N, (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - P t := by
    intro t ht
    have hSpd : (S t).PosDef := riccatiSeq_gain_posDef (fun _ => _hQ) (fun _ => _hR) _hQf ht
    have hSs : (S t)ᵀ = S t := by
      simp only [S, transpose_add, transpose_mul, transpose_transpose, hRs, hPs (t + 1) ht,
        Matrix.mul_assoc]
    obtain ⟨hSK, hstep, -⟩ := riccatiStep_eq_gain A B Q R (P (t + 1))
      (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
    have hPt : P t = riccatiStep A B Q R (P (t + 1)) := riccatiSeq_of_lt _ _ _ _ _ _ ht
    have hT : Aᵀ * P (t + 1) * B = -((K t)ᵀ * S t) := by
      have h : (S t * K t)ᵀ = (-(Bᵀ * P (t + 1) * A))ᵀ := congrArg Matrix.transpose hSK
      rw [transpose_mul, hSs, transpose_neg, transpose_mul, transpose_mul, transpose_transpose,
        hPs (t + 1) ht] at h
      rw [h, neg_neg, Matrix.mul_assoc]
    rw [hPt, hstep]
    change (K t)ᵀ * S t * K t = Q + Aᵀ * P (t + 1) * A - (Q + Aᵀ * P (t + 1) * (A + B * K t))
    rw [Matrix.mul_add (Aᵀ * P (t + 1)), ← Matrix.mul_assoc (Aᵀ * P (t + 1)) B, hT,
      Matrix.neg_mul]
    abel
  have h3 : lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      trace (X * P 0) + c₀ := by
    obtain ⟨-, -, -, -, h5, h6, h7⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w
        (isLinStochSystem_of_isGaussMarkov _hgm N)
    change _ = trace ((S₀ + vecMulVec μ₀ μ₀) * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t)
    rw [h5, h6, h7]
  have hsep := lqg_separation A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v _hgm
  obtain ⟨-, -, -, hJ, -, -, -⟩ := hsep
  have h2 : lqsMinCost A B Q R Qf N x₀ w (IsLQGAdmissible A B C N x₀ w v) =
      trace (X * P 0) + c₀ + E := by
    obtain ⟨hVpd, hw, -, hx0, -⟩ := _hgm
    have hWs : Wᵀ = W := (hw 0).1
    have hS0s : S₀ᵀ = S₀ := hx0.1
    have hVs : Vᵀ = V := transpose_eq_of_posSemidef hVpd.posSemidef
    set Sp := kfPredCov A C W V S₀ with hSp
    have hgain : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = Y →
        kfGain C V Y * C * Y = Y * Cᵀ * (C * Y * Cᵀ + V)⁻¹ * C * Y := fun _ _ => rfl
    have hGs : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = Y → (C * Y * Cᵀ + V)ᵀ = C * Y * Cᵀ + V := by
      intro Y h
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, h, hVs,
        Matrix.mul_assoc]
    have hgs : ∀ Y : Matrix (Fin n) (Fin n) ℝ, Yᵀ = Y →
        (kfGain C V Y * C * Y)ᵀ = kfGain C V Y * C * Y := by
      intro Y h
      rw [hgain Y h]
      simp only [transpose_mul, transpose_transpose, h, transpose_nonsing_inv]
      rw [hGs Y h]
      simp only [Matrix.mul_assoc]
    have hSps : ∀ t, (Sp t)ᵀ = Sp t := by
      intro t
      induction t with
      | zero => exact hS0s
      | succ t ih =>
        change (A * (Sp t - kfGain C V (Sp t) * C * Sp t) * Aᵀ + W)ᵀ = _
        rw [transpose_add, hWs, transpose_mul, transpose_mul, transpose_transpose, transpose_sub,
          ih, hgs _ ih, ← Matrix.mul_assoc]
        rfl
    have hWt : ∀ t, kfGain C V (Sp t) * (C * Sp t * Cᵀ + V) * (kfGain C V (Sp t))ᵀ =
        Sp t - Sf t := by
      intro t
      have hf : Sp t - Sf t = kfGain C V (Sp t) * C * Sp t := sub_sub_cancel _ _
      rw [hf, hgain _ (hSps t)]
      unfold kfGain
      set G := C * Sp t * Cᵀ + V
      rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hGs _ (hSps t), transpose_transpose,
        hSps t]
      by_cases hG : IsUnit G.det
      · rw [Matrix.mul_assoc (Sp t * Cᵀ * G⁻¹) G, ← Matrix.mul_assoc G G⁻¹,
          Matrix.mul_nonsing_inv _ hG, Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      · rw [Matrix.nonsing_inv_apply_not_isUnit _ hG]; simp
    have hIcc : ∀ (f : ℕ → ℝ) (k : ℕ),
        ∑ t ∈ Finset.Icc 1 k, f t = ∑ t ∈ Finset.range k, f (t + 1) := by
      intro f k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
    beta_reduce at hJ
    simp only [hWt] at hJ
    rw [hJ]
    have hterm : ∀ j ∈ Finset.Ico 0 N,
        trace (Q * Sf j) + trace (P (j + 1) * (Sp (j + 1) - Sf (j + 1))) =
        trace (W * P (j + 1)) + trace ((K j)ᵀ * S j * K j * Sf j) +
          (trace (P j * Sf j) - trace (P (j + 1) * Sf (j + 1))) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [h4 j hj.2, show Sp (j + 1) = A * Sf j * Aᵀ + W from rfl]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, trace_add,
        trace_sub]
      rw [Matrix.trace_mul_comm (P (j + 1)) W,
        show trace (P (j + 1) * (A * Sf j * Aᵀ)) = trace (Aᵀ * P (j + 1) * A * Sf j) by
          calc trace (P (j + 1) * (A * Sf j * Aᵀ)) = trace ((A * Sf j) * (Aᵀ * P (j + 1))) := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = trace ((Aᵀ * P (j + 1)) * (A * Sf j)) := Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.range_eq_Ico, Finset.sum_add_distrib,
      Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun j => trace (P j * Sf j))]
    have hPN : P N = Qf := riccatiSeq_self _ _ _ _ _ _
    simp only [c₀, E, X, hIcc, hPN]
    rw [show Sp 0 = S₀ from rfl, Matrix.mul_add, Matrix.mul_sub, trace_add, trace_sub,
      Matrix.add_mul,
      trace_add, Matrix.trace_mul_comm S₀, Matrix.trace_mul_comm (vecMulVec μ₀ μ₀)]
    ring
  refine ⟨fun u hu => ?_, h2, h3, h4⟩
  intro xf
  have est := lqg_estimate_dynamics A B C N W V μ₀ S₀ x₀ w v hgm0 u hu
  obtain ⟨-, -, hdp⟩ := lqgEstValue_riccati A B C Q Qf R _hQ _hQf _hR N W V μ₀ S₀ x₀ w v hgm0 _
    (fun t ht => (est.2.2.2.1 t ht).1)
  obtain ⟨e1, e2, e3⟩ := hdp u hu
  rw [e1, e2, e3, ← h2, hJ]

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
theorem lqg_stationary_perstep {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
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
      trace (P * Wt) + trace (Q * Shf) = trace (W * P) + trace (Kᵀ * S * K * Shf) := by
  intro K AK S M Shf Wt
  obtain ⟨⟨hShpsd, hShric⟩, -⟩ := _hSh
  have hShs : Shᵀ = Sh := transpose_eq_of_posSemidef hShpsd
  have hPs : Pᵀ = P := _hP.1
  have hVs : Vᵀ = V := transpose_eq_of_posSemidef _hV.posSemidef
  set Se := C * Sh * Cᵀ + V with hSe
  have hSepd : Se.PosDef := by
    have h1 := lqr_psd_conj hShpsd Cᵀ
    rw [transpose_transpose] at h1
    rw [hSe, add_comm]
    exact _hV.add_posSemidef h1
  have hSes : Seᵀ = Se := by
    rw [hSe, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hShs, hVs,
      Matrix.mul_assoc]
  have hSeu : IsUnit Se.det := isUnit_iff_ne_zero.mpr hSepd.det_pos.ne'
  have hM : M = Sh * Cᵀ * Se⁻¹ := rfl
  have hMt : Mᵀ = Se⁻¹ * C * Sh := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose, hShs, transpose_nonsing_inv,
      hSes, Matrix.mul_assoc]
  have hWt : Wt = M * C * Sh := by simp only [Wt, Shf, sub_sub_cancel]
  have h1 : Wt = M * Se * Mᵀ := by
    rw [hWt, hMt, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Se⁻¹ Se, Matrix.nonsing_inv_mul _ hSeu, Matrix.one_mul]
  have hWtpsd : Wt.PosSemidef := by
    have h := lqr_psd_conj hSepd.posSemidef Mᵀ
    rw [transpose_transpose] at h
    rw [h1]; exact h
  have hAKt : IsSchur AKᵀ := by
    unfold IsSchur
    rw [spectrum_toℂ_transpose]
    exact _hPs
  have h2 : ∃! Ξ : Matrix (Fin n) (Fin n) ℝ, Ξ = AK * Ξ * AKᵀ + Wt := by
    obtain ⟨Ξ, -, hΞ⟩ := exists_stein_solution hAKt hWtpsd
    rw [transpose_transpose] at hΞ
    refine ⟨Ξ, hΞ, fun Ξ' hΞ' => ?_⟩
    have hd : Ξ' - Ξ = AKᵀᵀ * (Ξ' - Ξ) * AKᵀ := by
      calc Ξ' - Ξ = (AK * Ξ' * AKᵀ + Wt) - (AK * Ξ * AKᵀ + Wt) := by rw [← hΞ', ← hΞ]
        _ = AKᵀᵀ * (Ξ' - Ξ) * AKᵀ := by
          rw [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]; abel
    exact sub_eq_zero.mp (eq_zero_of_stein_homog hAKt hd)
  -- the regulator side
  have hjos : P = AKᵀ * P * AK + Q + Kᵀ * R * K := dare_joseph _hP
  have hq : Q + Kᵀ * R * K = P - AKᵀ * P * AK := by
    rw [eq_sub_iff_add_eq]
    conv_rhs => rw [hjos]
    abel
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef _hR.posSemidef
  have hSs : Sᵀ = S := by
    simp only [S, transpose_add, transpose_mul, transpose_transpose, hRs, hPs, Matrix.mul_assoc]
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr _hP.2.1.det_pos.ne'
  have hKSK : Kᵀ * S * K = Q + Aᵀ * P * A - P := by
    have hK : K = -(S⁻¹ * Bᵀ * P * A) := rfl
    have hKt : Kᵀ = -(Aᵀ * P * B * S⁻¹) := by
      rw [hK, transpose_neg, transpose_mul, transpose_mul, transpose_mul, transpose_nonsing_inv,
        hSs, hPs, transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hstep := _hP.2.2
    unfold riccatiStep at hstep
    rw [hKt, hK, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    calc Aᵀ * P * B * S⁻¹ * S * (S⁻¹ * Bᵀ * P * A)
        = Aᵀ * P * B * (S⁻¹ * S) * (S⁻¹ * Bᵀ * P * A) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * P * B * S⁻¹ * Bᵀ * P * A := by
          rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q + Aᵀ * P * A - (Q + Aᵀ * P * A - Aᵀ * P * B * S⁻¹ * Bᵀ * P * A) := by abel
      _ = Q + Aᵀ * P * A - P := by congr 1; exact hstep.symm
  -- the filter side
  have hric : Sh = A * Shf * Aᵀ + W := by
    have h := hShric
    unfold kfRic at h
    rw [h]
    simp only [Shf, M, kfGain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  refine ⟨h1, h2, fun Ξ hΞ => ?_⟩
  have ht : trace (P * Ξ) = trace (AKᵀ * P * AK * Ξ) + trace (P * Wt) := by
    conv_lhs => rw [hΞ]
    rw [Matrix.mul_add, trace_add, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hq, Matrix.sub_mul, trace_sub, ht]; ring
  · have hPSh : trace (P * Sh) = trace (Aᵀ * P * A * Shf) + trace (W * P) := by
      conv_lhs => rw [hric]
      rw [Matrix.mul_add, trace_add, Matrix.trace_mul_comm P W, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hWt' : Wt = Sh - Shf := rfl
    rw [hWt', Matrix.mul_sub, trace_sub, hPSh, hKSK, Matrix.sub_mul, Matrix.add_mul, trace_sub,
      trace_add]
    ring

omit [MeasureSpace Ω] in
/-- `l26:def:stationary` With `P` the stabilizing DARE solution, `K = -(R + BᵀPB)⁻¹BᵀPA`, and `Σ̂`
the stabilizing filter-ARE solution, `M = Σ̂CᵀΣ_e⁻¹`, the stationary LQG controller is
`x̂(t ∣ t) = x̂(t ∣ t-1) + M(y(t) - Cx̂(t ∣ t-1))`, `u(t) = Kx̂(t ∣ t)`,
`x̂(t+1 ∣ t) = Ax̂(t ∣ t) + Bu(t)` from an arbitrary `x̂(0 ∣ -1)`; its closed loop is its
interconnection with the plant.
DECISION: the `IsStationaryLQGInput` (stated: it holds iff some controller-state sequence
from `ξ = x̂(0 ∣ -1)` obeys the three equations along the closed loop); the closed loop is a name. -/
theorem isStationaryLQGInput_spec {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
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
          xh (t + 1) ω = A *ᵥ (xh t ω + M *ᵥ (y t ω - C *ᵥ xh t ω)) + B *ᵥ u t ω := by
  intro K M y
  constructor
  · intro hu
    refine ⟨fun t ω => observerPred A B C (A * M) (fun j => u j ω) ξ
      (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t, fun ω => rfl, fun t ω => ⟨hu t ω, ?_⟩⟩
    simp only [observerPred, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  · rintro ⟨xh, h0, hx⟩ t ω
    have key : ∀ t, xh t ω = observerPred A B C (A * M) (fun j => u j ω) ξ
        (fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω) t := by
      intro t
      induction t with
      | zero => exact h0 ω
      | succ t ih =>
        rw [(hx t ω).2, observerPred, ← ih, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
        abel
    have := (hx t ω).1
    rw [key t] at this
    exact this

/-- Helper (l26:pro:closedloop): for `F` Schur, `Fᵗ → 0`. -/
lemma tendsto_pow_zero_of_isSchur {k : ℕ} {F : Matrix (Fin k) (Fin k) ℝ} (hF : IsSchur F) :
    Tendsto (fun t : ℕ => F ^ t) atTop (𝓝 0) := by
  have hv := (isSchur_iff_tendsto_pow_mulVec F).1 hF
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have := (continuous_apply i).tendsto _ |>.comp (hv (Pi.single j 1))
  have he : ∀ X : Matrix (Fin k) (Fin k) ℝ, (X *ᵥ Pi.single j 1) i = X i j := fun X => by
    simp [mulVec, dotProduct, Pi.single_apply]
  simpa [Function.comp_def, he] using this

/-- Helper (l26:pro:closedloop): for `F` Schur the Stein equation `Ξ = FΞFᵀ + D` has a unique
solution, and every iteration `X(t+1) = FX(t)Fᵀ + D` converges to it. -/
lemma stein_iter_tendsto {k : ℕ} {F D : Matrix (Fin k) (Fin k) ℝ} (hF : IsSchur F)
    (X : ℕ → Matrix (Fin k) (Fin k) ℝ) (hX : ∀ t, X (t + 1) = F * X t * Fᵀ + D) :
    ∃! Ξ : Matrix (Fin k) (Fin k) ℝ, Ξ = F * Ξ * Fᵀ + D ∧ Tendsto X atTop (𝓝 Ξ) := by
  have hFt : IsSchur Fᵀ := by
    intro μ hμ; rw [spectrum_toℂ_transpose] at hμ; exact hF μ hμ
  have hhom : ∀ Z : Matrix (Fin k) (Fin k) ℝ, Z = F * Z * Fᵀ → Z = 0 := fun Z hZ =>
    eq_zero_of_stein_homog hFt (by rw [transpose_transpose]; exact hZ)
  let L : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] Matrix (Fin k) (Fin k) ℝ :=
    { toFun := fun Z => Z - F * Z * Fᵀ
      map_add' := fun a b => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c a => by simp [smul_sub] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    exact hhom Z (sub_eq_zero.1 hZ)
  obtain ⟨Ξ, hΞ⟩ := (LinearMap.injective_iff_surjective.1 hinj) D
  have hΞ' : Ξ = F * Ξ * Fᵀ + D := by
    have : Ξ - F * Ξ * Fᵀ = D := hΞ
    rw [← this]; abel
  have hΔ : ∀ t, X t - Ξ = F ^ t * (X 0 - Ξ) * (Fᵀ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have : X (t + 1) - Ξ = F * (X t - Ξ) * Fᵀ := by
        rw [hX t]; conv_lhs => rw [hΞ']
        simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [this, ih, pow_succ', pow_succ]
      simp only [Matrix.mul_assoc]
  have hlim : Tendsto X atTop (𝓝 Ξ) := by
    have h0 := tendsto_pow_zero_of_isSchur hF
    have h1 : Tendsto (fun t : ℕ => F ^ t * (X 0 - Ξ) * (Fᵀ) ^ t) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℕ => (Fᵀ) ^ t) atTop (𝓝 0) := tendsto_pow_zero_of_isSchur hFt
      simpa using (h0.mul tendsto_const_nhds).mul h2
    have := h1.add (tendsto_const_nhds (x := Ξ))
    simp only [← hΔ, sub_add_cancel, zero_add] at this
    exact this
  refine ⟨Ξ, ⟨hΞ', hlim⟩, fun Ξ' ⟨h1, h2⟩ => tendsto_nhds_unique h2 hlim⟩

/-- Helper (l26:pro:closedloop): finite second moments are closed under sums. -/
lemma hasFiniteSecondMoments_add {k : ℕ} {x y : Ω → Fin k → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω + y ω) :=
  fun i => (hx i).add (hy i)

/-- Helper (l26:pro:closedloop): stacking two vectors with finite second moments. -/
lemma hasFiniteSecondMoments_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) {x : Ω → Fin a → ℝ}
    {y : Ω → Fin b → ℝ} (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    HasFiniteSecondMoments (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) := by
  intro i
  rcases h : e.symm i with j | j
  · simpa [h] using hx j
  · simpa [h] using hy j

/-- Helper (l26:pro:closedloop): the covariance of a stacked vector is block diagonal when the two
parts are uncorrelated. -/
lemma covMat_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) (x : Ω → Fin a → ℝ)
    (y : Ω → Fin b → ℝ) (hxy : crossCovMat x y = 0) :
    covMat (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) =
      reindex e e (fromBlocks (covMat x) 0 0 (covMat y)) := by
  have hm : ∀ i, meanVec (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) i =
      Sum.elim (meanVec x) (meanVec y) (e.symm i) := by
    intro i
    rcases h : e.symm i with j | j <;> simp [meanVec, h]
  ext i j
  simp only [covMat, Matrix.of_apply, hm, reindex_apply, submatrix_apply]
  rcases hi : e.symm i with i' | i' <;> rcases hj : e.symm j with j' | j' <;>
    simp only [Function.comp_apply, hi, hj, Sum.elim_inr, Sum.elim_inl, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
      Matrix.of_apply]
  · simpa [crossCovMat] using congrFun (congrFun hxy i') j'
  · have := congrFun (congrFun hxy j') i'
    simp only [crossCovMat, Matrix.of_apply, Matrix.zero_apply] at this
    rw [← this]; congr 1; ext ω; ring

/-- Helper (l26:pro:closedloop): the covariance recursion of `z(t+1) = Fz(t) + Hν(t)` with `ν(t)`
independent of `z(t)`, and its convergence to the unique Stein solution when `F` is Schur. -/
lemma covMat_rec_tendsto [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    (F : Matrix (Fin a) (Fin a) ℝ) (H : Matrix (Fin a) (Fin b) ℝ) (Dν : Matrix (Fin b) (Fin b) ℝ)
    (z : ℕ → Ω → Fin a → ℝ) (ν : ℕ → Ω → Fin b → ℝ)
    (hrec : ∀ t ω, z (t + 1) ω = F *ᵥ z t ω + H *ᵥ ν t ω) (hind : ∀ t, IndepFun (z t) (ν t))
    (hz : ∀ t, HasFiniteSecondMoments (z t)) (hν : ∀ t, HasFiniteSecondMoments (ν t))
    (hD : ∀ t, covMat (ν t) = Dν) (hF : IsSchur F) :
    ∃! Ξ : Matrix (Fin a) (Fin a) ℝ, Ξ = F * Ξ * Fᵀ + H * Dν * Hᵀ ∧
      Tendsto (fun t => covMat (z t)) atTop (𝓝 Ξ) := by
  apply stein_iter_tendsto hF
  intro t
  obtain ⟨h1, -, h1c⟩ := meanVec_covMat_affine (z t) (hz t) F 0
  obtain ⟨h2, -, h2c⟩ := meanVec_covMat_affine (ν t) (hν t) H 0
  simp only [add_zero] at h1 h1c h2 h2c
  have hi : IndepFun (fun ω => F *ᵥ z t ω) (fun ω => H *ᵥ ν t ω) :=
    (hind t).comp (φ := fun x => F *ᵥ x) (ψ := fun x => H *ᵥ x)
      (continuous_const.matrix_mulVec continuous_id).measurable
      (continuous_const.matrix_mulVec continuous_id).measurable
  obtain ⟨hadd, hcc⟩ := covMat_add_of_uncorrelated _ _ h1 h2
  have hzt : z (t + 1) = (fun ω => F *ᵥ z t ω) + (fun ω => H *ᵥ ν t ω) := funext (hrec t)
  rw [hzt, (hadd (hcc hi)).2, h1c, h2c, hD]

/-- Helper (l26:ex:deadbeat): for `F` Schur, the Stein equation `Ξ = FΞFᵀ + D` has at most one
solution. -/
lemma stein_unique {k : ℕ} {F D Y Y' : Matrix (Fin k) (Fin k) ℝ} (hF : IsSchur F)
    (hY : Y = F * Y * Fᵀ + D) (hY' : Y' = F * Y' * Fᵀ + D) : Y = Y' := by
  have hFt : IsSchur Fᵀ := by
    intro μ hμ; rw [spectrum_toℂ_transpose] at hμ; exact hF μ hμ
  have h0 := eq_zero_of_stein_homog hFt (D := Y - Y') (by
    rw [transpose_transpose, Matrix.mul_sub, Matrix.sub_mul]
    conv_lhs => rw [hY, hY']
    abel)
  exact sub_eq_zero.1 h0

/-- Helper (l26:ex:deadbeat): the mean of a stacked vector. -/
lemma meanVec_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) (x : Ω → Fin a → ℝ)
    (y : Ω → Fin b → ℝ) :
    meanVec (fun ω => Sum.elim (x ω) (y ω) ∘ e.symm) =
      Sum.elim (meanVec x) (meanVec y) ∘ e.symm := by
  funext i
  rcases h : e.symm i with j | j <;> simp [meanVec, h]

/-- Helper (l26:ex:deadbeat): the trace is invariant under reindexing. -/
lemma trace_reindex' {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (X : Matrix ι ι ℝ) :
    trace (reindex e e X) = trace X := by
  simp only [trace, reindex_apply, submatrix_apply, diag]
  exact Equiv.sum_comp e.symm (fun i => X i i)

/-- Helper (l26:ex:deadbeat): if the means tend to `0` and the covariances to `Ξ`, the Cesàro
averages of `E[z(t)ᵀPz(t)]` tend to `Tr(PΞ)` (`P` symmetric). -/
lemma quad_cesaro_tendsto [IsProbabilityMeasure (volume : Measure Ω)] {a : ℕ}
    (z : ℕ → Ω → Fin a → ℝ) (hz : ∀ t, HasFiniteSecondMoments (z t))
    (P Ξ : Matrix (Fin a) (Fin a) ℝ) (hP : Pᵀ = P)
    (hm : Tendsto (fun t => meanVec (z t)) atTop (𝓝 0))
    (hc : Tendsto (fun t => covMat (z t)) atTop (𝓝 Ξ)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N, z t ω ⬝ᵥ (P *ᵥ z t ω)) atTop
      (𝓝 (trace (P * Ξ))) := by
  have hint : ∀ t, Integrable (fun ω => z t ω ⬝ᵥ (P *ᵥ z t ω)) := by
    intro t
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    have := ((hz t i).integrable_mul (hz t j)).const_mul (P i j)
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]; ring
  have hval : ∀ t, ∫ ω, z t ω ⬝ᵥ (P *ᵥ z t ω) =
      trace (P * covMat (z t)) + meanVec (z t) ⬝ᵥ (P *ᵥ meanVec (z t)) := by
    intro t
    obtain ⟨h1, h2, -⟩ := expectation_quadratic_trace (z t) (hz t) P hP
    rw [h1, h2]
  have hlim : Tendsto (fun t => ∫ ω, z t ω ⬝ᵥ (P *ᵥ z t ω)) atTop (𝓝 (trace (P * Ξ))) := by
    simp only [hval]
    have h1 : Tendsto (fun t => trace (P * covMat (z t))) atTop (𝓝 (trace (P * Ξ))) :=
      ((continuous_id.matrix_trace.comp (continuous_const.matrix_mul continuous_id)).tendsto
        Ξ).comp hc
    have h2 : Tendsto (fun t => meanVec (z t) ⬝ᵥ (P *ᵥ meanVec (z t))) atTop (𝓝 0) := by
      have hcont : Continuous (fun m : Fin a → ℝ => m ⬝ᵥ (P *ᵥ m)) :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      have := (hcont.tendsto 0).comp hm
      simpa [Function.comp_def] using this
    simpa using h1.add h2
  have := hlim.cesaro
  refine this.congr fun N => ?_
  rw [integral_finsetSum _ fun t _ => hint t]

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:closedloop): independent σ-algebras grouped along pairwise disjoint index sets
stay independent. -/
lemma iIndep_iSup_of_pairwiseDisjoint {ι κ Ω' : Type*} [mΩ : MeasurableSpace Ω']
    {μ : Measure Ω'}
    {m : ι → MeasurableSpace Ω'} (h_le : ∀ i, m i ≤ mΩ) (h : iIndep m μ) {S : κ → Set ι}
    (hS : Pairwise (Function.onFun Disjoint S)) :
    iIndep (fun k => ⨆ i ∈ S k, m i) μ := by
  classical
  refine iIndepSets.iIndep (m := fun k => ⨆ i ∈ S k, m i)
    (h_le := fun k => iSup₂_le fun i _ => h_le i)
    (π := fun k => piiUnionInter (fun i => {s | MeasurableSet[m i] s}) (S k))
    (h_pi := fun k => isPiSystem_piiUnionInter _
      (fun i => @MeasurableSpace.isPiSystem_measurableSet _ (m i)) _)
    (h_generate := fun k => (generateFrom_piiUnionInter_measurableSet m (S k)).symm) ?_
  rw [iIndepSets_iff]
  intro s f hf
  choose! t ht g hg hfeq using hf
  -- the index sets `t k` (k ∈ s) are pairwise disjoint
  have hdisj : ∀ k ∈ s, ∀ k' ∈ s, ∀ i, i ∈ t k → i ∈ t k' → k = k' := by
    intro k hk k' hk' i hi hi'
    by_contra hne
    exact Set.disjoint_left.1 (hS hne) (ht k hk hi) (ht k' hk' hi')
  let F : ι → Set Ω' := fun i => ⋂ k ∈ s, if i ∈ t k then g k i else Set.univ
  have hF : ∀ k ∈ s, ∀ i ∈ t k, F i = g k i := by
    intro k hk i hi
    ext ω
    simp only [F, Set.mem_iInter]
    constructor
    · intro H; simpa [hi] using H k hk
    · intro H k' hk'
      by_cases hi' : i ∈ t k'
      · obtain rfl := hdisj k hk k' hk' i hi hi'
        simpa [hi'] using H
      · simp [hi']
  let T := s.biUnion t
  have hFm : ∀ i ∈ T, MeasurableSet[m i] (F i) := by
    intro i hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 hi
    rw [hF k hk i hik]; exact hg k hk i hik
  have hinter : ⋂ k ∈ s, f k = ⋂ i ∈ T, F i := by
    ext ω
    simp only [Set.mem_iInter, T, Finset.mem_biUnion]
    constructor
    · rintro H i ⟨k, hk, hik⟩
      rw [hF k hk i hik]
      have := H k hk; rw [hfeq k hk] at this
      exact Set.mem_iInter₂.1 this i hik
    · intro H k hk
      rw [hfeq k hk]
      exact Set.mem_iInter₂.2 fun i hik => by rw [← hF k hk i hik]; exact H i ⟨k, hk, hik⟩
  rw [hinter, h.meas_biInter hFm, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [hfeq k hk, h.meas_biInter (hg k hk)]
    exact Finset.prod_congr rfl fun i hi => by rw [hF k hk i hi]
  · intro k hk k' hk' hne
    exact Finset.disjoint_left.2 fun i hi hi' => hne (hdisj k hk k' hk' i hi hi')

omit [MeasureSpace Ω] in
/-- Helper (l26:pro:closedloop): stacking a pair into one vector is measurable. -/
lemma measurable_stack {a b c : ℕ} (e : Fin a ⊕ Fin b ≃ Fin c) :
    Measurable (fun q : (Fin a → ℝ) × (Fin b → ℝ) => Sum.elim q.1 q.2 ∘ e.symm) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [Function.comp_apply]
  rcases e.symm i with j | j
  · exact (measurable_pi_apply j).comp measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

/-- Helper (l26:pro:closedloop): a linear image has finite second moments. -/
lemma affine_moments [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    {x : Ω → Fin b → ℝ} (hx : HasFiniteSecondMoments x) (F : Matrix (Fin a) (Fin b) ℝ) :
    HasFiniteSecondMoments (fun ω => F *ᵥ x ω) := by
  have := (meanVec_covMat_affine x hx F 0).1
  simpa only [add_zero] using this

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
lemma closedloop_any [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v)
    (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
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
    (IsSchur (reindex e e Acl) →
      (∃! Ξ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, Ξ = Acl * Ξ * Aclᵀ + Gcl * Dn * Gclᵀ ∧
        Tendsto (fun t => covMat (fun ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm)) atTop
          (𝓝 (reindex e e Ξ))) ∧
      (∀ t, HasFiniteSecondMoments (u t)) ∧
      (Qᵀ = Q → Rᵀ = R → ∀ Ξ : Matrix (Fin (n + n)) (Fin (n + n)) ℝ,
        Ξ = reindex e e Acl * Ξ * (reindex e e Acl)ᵀ +
          reindex e finSumFinEquiv Gcl * reindex finSumFinEquiv finSumFinEquiv Dn *
            (reindex e finSumFinEquiv Gcl)ᵀ →
        avgCost Q R x u =
          ((trace (reindex e e (fromBlocks (Q + Kᵀ * R * K) Q Q Q) * Ξ) : ℝ) : EReal) ∧
        Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
          (𝓝 (trace (reindex e e (fromBlocks (Q + Kᵀ * R * K) Q Q Q) * Ξ))))) := by
  intro x y xh xf ef Acl Gcl Dn e hu
  have hpath : ∀ t ω, x t ω = xf t ω + ef t ω ∧ u t ω = K *ᵥ xf t ω ∧
      Sum.elim (xf (t + 1) ω) (ef (t + 1) ω) =
        Acl *ᵥ Sum.elim (xf t ω) (ef t ω) + Gcl *ᵥ Sum.elim (w t ω) (v (t + 1) ω) := by
    intro t ω
    have hu' : u t ω = K *ᵥ xf t ω := hu t ω
    refine ⟨(add_sub_cancel _ _).symm, hu', ?_⟩
    have hx : xh (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω := by
      simp only [xh, xf, observerPred, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    have hx1 : x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω + w t ω := stochTraj_zero_succ A B x₀ w u t ω
    have hinn : y (t + 1) ω - C *ᵥ xh (t + 1) ω =
        C *ᵥ (A *ᵥ ef t ω) + C *ᵥ w t ω + v (t + 1) ω := by
      change C *ᵥ x (t + 1) ω + v (t + 1) ω - _ = _
      rw [hx1, hx]
      simp only [ef, Matrix.mulVec_add, Matrix.mulVec_sub]
      abel
    have hf : xf (t + 1) ω = (A + B * K) *ᵥ xf t ω + (M * C * A) *ᵥ ef t ω +
        ((M * C) *ᵥ w t ω + M *ᵥ v (t + 1) ω) := by
      change xh (t + 1) ω + M *ᵥ (y (t + 1) ω - C *ᵥ xh (t + 1) ω) = _
      rw [hinn, hx, hu']
      generalize xf t ω = z
      generalize ef t ω = d
      simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      abel
    have he : ef (t + 1) ω = (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ xf t ω +
        ((1 - M * C) * A) *ᵥ ef t ω + ((1 - M * C) *ᵥ w t ω + (-M) *ᵥ v (t + 1) ω) := by
      change x (t + 1) ω - xf (t + 1) ω = _
      rw [hf, hx1, hu']
      have hxe : x t ω = xf t ω + ef t ω := (add_sub_cancel _ _).symm
      rw [hxe]
      generalize xf t ω = z
      generalize ef t ω = d
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mulVec_add, Matrix.add_mulVec,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
        Matrix.zero_mulVec, Matrix.mul_assoc]
      abel
    simp only [Acl, Gcl, Matrix.fromBlocks_mulVec]
    rw [hf, he]
    ext i; cases i <;> simp
  have hpart2 : ∀ t, covMat (w t) = W ∧ covMat (v (t + 1)) = V ∧
      crossCovMat (w t) (v (t + 1)) = 0 ∧
      IndepFun (fun ω => (w t ω, v (t + 1) ω)) (fun ω => (xf t ω, ef t ω)) := by
    intro t
    have hwG := isGaussianVecPSD_moments (_hgm.2.1 t)
    have hvG := isGaussianVec_moments _ _ _ (_hgm.2.2.1 (t + 1))
    obtain ⟨-, -, -, -, hx, hwm, hvm, hind⟩ := _hgm
    let 𝓜 : Option (ℕ ⊕ ℕ) → MeasurableSpace Ω := fun i => match i with
      | none => MeasurableSpace.comap x₀ inferInstance
      | some (Sum.inl t) => MeasurableSpace.comap (w t) inferInstance
      | some (Sum.inr t) => MeasurableSpace.comap (v t) inferInstance
    have h_le : ∀ i, 𝓜 i ≤ ‹MeasureSpace Ω›.toMeasurableSpace := by
      rintro (_ | (t | t))
      exacts [hx.comap_le, (hwm t).comap_le, (hvm t).comap_le]
    have hwv : IndepFun (w t) (v (t + 1)) := by
      rw [IndepFun_iff_Indep]
      have := indep_iSup_of_disjoint h_le hind (S := {some (Sum.inl t)})
        (T := {some (Sum.inr (t + 1))}) (by simp)
      simpa only [iSup_singleton] using this
    -- the moments of `w(t)` and `v(t + 1)` come from the Gaussian laws
    refine ⟨hwG.2.2, hvG.2.2, crossCovMat_eq_zero_of_indepFun hwG.1 hvG.1 hwv, ?_⟩
    let T : ℕ → Set (Option (ℕ ⊕ ℕ)) := fun t =>
      {i | i = none ∨ (∃ j < t, i = some (Sum.inl j)) ∨ ∃ j ≤ t, i = some (Sum.inr j)}
    let F : ℕ → MeasurableSpace Ω := fun t => ⨆ i ∈ T t, 𝓜 i
    have hFle : ∀ t i, i ∈ T t → 𝓜 i ≤ F t := fun t i hi =>
      le_iSup₂ (f := fun i (_ : i ∈ T t) => 𝓜 i) i hi
    have hFmono : ∀ t, F t ≤ F (t + 1) := by
      intro t
      refine iSup₂_le fun i hi => hFle (t + 1) i ?_
      rcases hi with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      exacts [Or.inl h, Or.inr (Or.inl ⟨j, by omega, h⟩), Or.inr (Or.inr ⟨j, by omega, h⟩)]
    have hx0 : ∀ t, Measurable[F t] x₀ := fun t =>
      Measurable.of_comap_le (hFle t none (Or.inl rfl))
    have hw' : ∀ j t, j < t → Measurable[F t] (w j) := fun j t hj =>
      Measurable.of_comap_le (hFle t (some (Sum.inl j)) (Or.inr (Or.inl ⟨j, hj, rfl⟩)))
    have hv' : ∀ j t, j ≤ t → Measurable[F t] (v j) := fun j t hj =>
      Measurable.of_comap_le (hFle t (some (Sum.inr j)) (Or.inr (Or.inr ⟨j, hj, rfl⟩)))
    have hstep : ∀ t, Measurable[F t] (x t) → Measurable[F t] (xh t) →
        Measurable[F t] (y t) ∧ Measurable[F t] (xf t) ∧ Measurable[F t] (u t) := by
      intro t h1 h2
      have hy : Measurable[F t] (y t) :=
        ((measurable_mulVec' C).comp h1).add (hv' t t le_rfl)
      have hxf : Measurable[F t] (xf t) :=
        h2.add ((measurable_mulVec' M).comp (hy.sub ((measurable_mulVec' C).comp h2)))
      refine ⟨hy, hxf, ?_⟩
      have : u t = fun ω => K *ᵥ xf t ω := funext fun ω => hu t ω
      rw [this]; exact (measurable_mulVec' K).comp hxf
    have key : ∀ t, Measurable[F t] (x t) ∧ Measurable[F t] (xh t) := by
      intro t
      induction t with
      | zero => exact ⟨hx0 0, measurable_const⟩
      | succ t ih =>
        obtain ⟨hy, -, hu'⟩ := hstep t ih.1 ih.2
        have e1 : x (t + 1) = fun ω => A *ᵥ x t ω + B *ᵥ u t ω + w t ω :=
          funext fun ω => stochTraj_zero_succ A B x₀ w u t ω
        have e2 : xh (t + 1) = fun ω => A *ᵥ xh t ω + B *ᵥ u t ω +
            (A * M) *ᵥ (y t ω - C *ᵥ xh t ω) := rfl
        constructor
        · rw [e1]
          exact ((((measurable_mulVec' A).comp ih.1).add ((measurable_mulVec' B).comp hu')).mono
            (hFmono t) le_rfl).add (hw' t (t + 1) (by omega))
        · rw [e2]
          exact ((((measurable_mulVec' A).comp ih.2).add ((measurable_mulVec' B).comp hu')).add
            ((measurable_mulVec' (A * M)).comp (hy.sub ((measurable_mulVec' C).comp ih.2)))).mono
            (hFmono t) le_rfl
    obtain ⟨-, hxf, -⟩ := hstep t (key t).1 (key t).2
    have hef : Measurable[F t] (ef t) := (key t).1.sub hxf
    have hInd := indep_iSup_of_disjoint h_le hind
      (S := ({some (Sum.inl t), some (Sum.inr (t + 1))} : Set (Option (ℕ ⊕ ℕ)))) (T := T t) (by
        rw [Set.disjoint_left]
        rintro i hi (h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩) <;>
          rcases hi with rfl | rfl <;> simp_all; omega)
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd ?_) (hxf.prodMk hef).comap_le
    refine (MeasurableSpace.comap_prodMk (w t) (v (t + 1))).trans_le ?_
    rw [iSup_insert, iSup_singleton]
  refine ⟨hpath, hpart2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, hx, hwm, hvm, hind⟩ := _hgm
    have h_le : ∀ i : Option (ℕ ⊕ ℕ), (match i with
        | none => MeasurableSpace.comap x₀ inferInstance
        | some (Sum.inl t) => MeasurableSpace.comap (w t) inferInstance
        | some (Sum.inr t) => MeasurableSpace.comap (v t) inferInstance) ≤
          ‹MeasureSpace Ω›.toMeasurableSpace := by
      rintro (_ | (t | t))
      exacts [hx.comap_le, (hwm t).comap_le, (hvm t).comap_le]
    have key := iIndep_iSup_of_pairwiseDisjoint h_le hind
      (S := fun t : ℕ => ({some (Sum.inl t), some (Sum.inr (t + 1))} : Set (Option (ℕ ⊕ ℕ))))
      (fun a b hab => by
        simp only [Function.onFun, Set.disjoint_insert_left, Set.disjoint_singleton_left,
          Set.mem_insert_iff, Set.mem_singleton_iff, Option.some.injEq, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, or_false, false_or]
        omega)
    rw [iIndepFun_iff_iIndep]
    convert key using 2 with t
    refine (MeasurableSpace.comap_prodMk (w t) (v (t + 1))).trans ?_
    rw [iSup_insert, iSup_singleton]
  · exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  · rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  · intro hschur
    let e' := finSumFinEquiv (m := n) (n := p)
    let z : ℕ → Ω → Fin (n + n) → ℝ := fun t ω => Sum.elim (xf t ω) (ef t ω) ∘ e.symm
    let ν : ℕ → Ω → Fin (n + p) → ℝ := fun t ω => Sum.elim (w t ω) (v (t + 1) ω) ∘ e'.symm
    have hrec : ∀ t ω, z (t + 1) ω = reindex e e Acl *ᵥ z t ω + reindex e e' Gcl *ᵥ ν t ω := by
      intro t ω
      simp only [z, ν, reindex_apply, Matrix.submatrix_mulVec_equiv, (hpath t ω).2.2,
        Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
      rfl
    have hind : ∀ t, IndepFun (z t) (ν t) := fun t =>
      (hpart2 t).2.2.2.symm.comp (measurable_stack e) (measurable_stack e')
    have hx0 := (isGaussianVecPSD_moments _hgm.2.2.2.1).1
    have hv0 := (isGaussianVec_moments _ _ _ (_hgm.2.2.1 0)).1
    have hν : ∀ t, HasFiniteSecondMoments (ν t) := fun t =>
      hasFiniteSecondMoments_stack e' (isGaussianVecPSD_moments (_hgm.2.1 t)).1
        (isGaussianVec_moments _ _ _ (_hgm.2.2.1 (t + 1))).1
    have hz : ∀ t, HasFiniteSecondMoments (z t) := by
      intro t
      induction t with
      | zero =>
        have hs := hasFiniteSecondMoments_add (affine_moments hx0 C) hv0
        have hxf0 : xf 0 = fun ω => M *ᵥ (C *ᵥ x₀ ω + v 0 ω) + (ξ - M *ᵥ (C *ᵥ ξ)) := by
          funext ω
          change ξ + M *ᵥ (C *ᵥ x₀ ω + v 0 ω - C *ᵥ ξ) = _
          simp only [Matrix.mulVec_add, Matrix.mulVec_sub]; abel
        have h1 : HasFiniteSecondMoments (xf 0) := by
          rw [hxf0]; exact (meanVec_covMat_affine _ hs M _).1
        have h2 : HasFiniteSecondMoments (ef 0) := fun i => (hx0 i).sub (h1 i)
        exact hasFiniteSecondMoments_stack e h1 h2
      | succ t ih =>
        have := hasFiniteSecondMoments_add (affine_moments ih (reindex e e Acl))
          (affine_moments (hν t) (reindex e e' Gcl))
        rwa [show z (t + 1) = _ from funext (hrec t)]
    have hD : ∀ t, covMat (ν t) = reindex e' e' Dn := by
      intro t
      rw [covMat_stack e' _ _ (hpart2 t).2.2.1, (hpart2 t).1, (hpart2 t).2.1]
    obtain ⟨Ξ', ⟨hΞ1, hΞ2⟩, huniq⟩ :=
      covMat_rec_tendsto _ _ _ z ν hrec hind hz hν hD hschur
    have hst : ∀ Y : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
        reindex e e (Acl * Y * Aclᵀ + Gcl * Dn * Gclᵀ) =
          reindex e e Acl * reindex e e Y * (reindex e e Acl)ᵀ +
            reindex e e' Gcl * reindex e' e' Dn * (reindex e e' Gcl)ᵀ := by
      intro Y
      simp only [reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
      rfl
    have hback : reindex e e (reindex e.symm e.symm Ξ') = Ξ' := by
      simp [reindex_apply]
    have hu2 : ∀ t, HasFiniteSecondMoments (u t) := by
      intro t
      have hxf : HasFiniteSecondMoments (xf t) := fun i => by
        simpa [z] using hz t (e (Sum.inl i))
      rw [show u t = fun ω => K *ᵥ xf t ω from funext fun ω => (hpath t ω).2.1]
      exact affine_moments hxf K
    refine ⟨⟨reindex e.symm e.symm Ξ', ⟨?_, ?_⟩, fun Y ⟨hY1, hY2⟩ => ?_⟩, hu2, ?_⟩
    · apply (reindex e e).injective
      rw [hst, hback]; exact hΞ1
    · rw [hback]; exact hΞ2
    · apply (reindex e e).injective
      rw [hback]
      refine huniq _ ⟨?_, hY2⟩
      rw [← hst, ← hY1]
    intro hQs hRs Ξ hΞ
    have hΞe : Ξ = Ξ' := stein_unique hschur hΞ hΞ1
    -- the means: `m(t+1) = A_cl m(t)`, so `m(t) → 0`
    have hmean : ∀ t, meanVec (z (t + 1)) = reindex e e Acl *ᵥ meanVec (z t) := by
      intro t
      obtain ⟨h1, h1m, -⟩ := meanVec_covMat_affine (z t) (hz t) (reindex e e Acl) 0
      obtain ⟨h2, h2m, -⟩ := meanVec_covMat_affine (ν t) (hν t) (reindex e e' Gcl) 0
      simp only [add_zero] at h1 h1m h2 h2m
      have hi : IndepFun (fun ω => reindex e e Acl *ᵥ z t ω)
          (fun ω => reindex e e' Gcl *ᵥ ν t ω) :=
        (hind t).comp (measurable_mulVec' _) (measurable_mulVec' _)
      obtain ⟨hadd, hcc⟩ := covMat_add_of_uncorrelated _ _ h1 h2
      have hν0 : meanVec (ν t) = 0 := by
        rw [meanVec_stack, (isGaussianVecPSD_moments (_hgm.2.1 t)).2.1,
          (isGaussianVec_moments _ _ _ (_hgm.2.2.1 (t + 1))).2.1]
        funext i; rcases e'.symm i with j | j <;> simp
      have hzt : z (t + 1) = (fun ω => reindex e e Acl *ᵥ z t ω) +
          (fun ω => reindex e e' Gcl *ᵥ ν t ω) := funext (hrec t)
      rw [hzt, (hadd (hcc hi)).1, h1m, h2m, hν0, mulVec_zero, add_zero]
    have hm : Tendsto (fun t => meanVec (z t)) atTop (𝓝 0) := by
      have hpow : ∀ t, meanVec (z t) = (reindex e e Acl) ^ t *ᵥ meanVec (z 0) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [hmean, ih, mulVec_mulVec, ← pow_succ']
      rw [show (fun t => meanVec (z t)) = fun t => (reindex e e Acl) ^ t *ᵥ meanVec (z 0) from
        funext hpow]
      exact (isSchur_iff_tendsto_pow_mulVec _).1 hschur _
    -- the stage cost in the stacked coordinates
    let Hs : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks (Q + Kᵀ * R * K) Q Q Q
    have hstage : ∀ t ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω) =
        z t ω ⬝ᵥ (reindex e e Hs *ᵥ z t ω) := by
      intro t ω
      obtain ⟨h1, h2, -⟩ := hpath t ω
      simp only [z, reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
        Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
        comp_equiv_symm_dotProduct, Hs, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
      rw [h1, h2]
      have := feedback_stage Q R K (xf t ω)
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.mulVec_add,
        dotProduct_add, add_dotProduct] at this ⊢
      linarith
    have hHs : (reindex e e Hs)ᵀ = reindex e e Hs := by
      rw [reindex_apply, Matrix.transpose_submatrix]
      congr 1
      simp only [Hs, fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, hQs, hRs, Matrix.mul_assoc]
    have hlim := quad_cesaro_tendsto z hz _ Ξ' hHs hm hΞ2
    rw [← hΞe] at hlim
    refine ⟨?_, ?_⟩
    · simp only [avgCost, hstage]
      exact ((continuous_coe_real_ereal.tendsto _).comp hlim).limsup_eq
    · simp only [hstage]
      exact hlim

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
theorem lqg_stationary_closedloop [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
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
          (𝓝 (reindex e e Ξ)) := by
  intro K M x y xh xf ef Acl Gcl Dn e hu
  obtain ⟨h1, h2, h3, h4, h5', h6⟩ :=
    closedloop_any A B C Q R W V K M μ₀ S₀ x₀ w v _hgm ξ u hu
  refine ⟨h1, h2, h3, h4, h5', fun CQ G _ _ _ _ _ _ => ?_⟩
  have h5 : ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly := by
    rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (toℂ Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : toℂ Z = Z.map Complex.ofRealHom := by ext i k; simp [toℂ]
    rw [this, Matrix.charpoly_map]
  have hschur : IsSchur (reindex e e Acl) := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul, Polynomial.root_mul, h5] at hμ
    rcases hμ with h | h
    · exact _hP.2 μ (by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
    · exact _hSh.2 μ (by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
  exact ⟨hschur, (h6 hschur).1⟩

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the stationary LQG controller run on an output record `r`; its state
at `t` is the predicted estimate `x̂(t ∣ t-1)`. -/
noncomputable def obsCL (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) (r : ℕ → Fin p → ℝ) : ℕ → Fin n → ℝ
  | 0 => ξ
  | j + 1 => A *ᵥ obsCL A B C K M ξ r j +
      B *ᵥ (K *ᵥ (obsCL A B C K M ξ r j + M *ᵥ (r j - C *ᵥ obsCL A B C K M ξ r j))) +
      (A * M) *ᵥ (r j - C *ᵥ obsCL A B C K M ξ r j)

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): `obsCL` at `t` uses the record only before `t`. -/
lemma obsCL_congr (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) {r r' : ℕ → Fin p → ℝ} (t : ℕ) (h : ∀ j < t, r j = r' j) :
    obsCL A B C K M ξ r t = obsCL A B C K M ξ r' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih fun j hj => h j (by omega)
    simp only [obsCL, ih', h t (by omega)]

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the stationary LQG controller is admissible on every horizon when its
inputs have finite second moments. -/
lemma stationary_admissible {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin n → ℝ) [MeasureSpace Ω] (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : IsStationaryLQGInput A B C K M ξ x₀ w v u) (h2 : ∀ t, HasFiniteSecondMoments (u t)) :
    ∀ N, IsLQGAdmissible A B C N x₀ w v u := by
  intro N
  let ext : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ := fun t rec j =>
    if h : j < t + 1 then rec ⟨j, h⟩ else 0
  let π : (t : ℕ) → (Fin (t + 1) → Fin p → ℝ) → Fin m → ℝ := fun t rec =>
    K *ᵥ (obsCL A B C K M ξ (ext t rec) t +
      M *ᵥ (rec (Fin.last t) - C *ᵥ obsCL A B C K M ξ (ext t rec) t))
  have hmext : ∀ t j, Measurable (fun rec : Fin (t + 1) → Fin p → ℝ => ext t rec j) := by
    intro t j
    by_cases h : j < t + 1
    · simp only [ext, h, dite_true]; exact measurable_pi_apply _
    · simp only [ext, h, dite_false]; exact measurable_const
  have hmo : ∀ t s, Measurable (fun rec : Fin (t + 1) → Fin p → ℝ =>
      obsCL A B C K M ξ (ext t rec) s) := by
    intro t s
    induction s with
    | zero => exact measurable_const
    | succ s ih =>
      simp only [obsCL]
      have hr := hmext t s
      refine (((measurable_mulVec' A).comp ih).add ((measurable_mulVec' B).comp
        ((measurable_mulVec' K).comp (ih.add ((measurable_mulVec' M).comp
          (hr.sub ((measurable_mulVec' C).comp ih))))))).add
        ((measurable_mulVec' (A * M)).comp (hr.sub ((measurable_mulVec' C).comp ih)))
  refine ⟨π, fun t => ?_, fun t _ => ⟨h2 t, fun ω => ?_⟩⟩
  · exact (measurable_mulVec' K).comp ((hmo t t).add ((measurable_mulVec' M).comp
      ((measurable_pi_apply _).sub ((measurable_mulVec' C).comp (hmo t t)))))
  · let y : ℕ → Fin p → ℝ := fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω
    have hobs : ∀ s, observerPred A B C (A * M) (fun j => u j ω) ξ y s =
        obsCL A B C K M ξ y s := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        have hus : u s ω = K *ᵥ (observerPred A B C (A * M) (fun j => u j ω) ξ y s +
            M *ᵥ (y s - C *ᵥ observerPred A B C (A * M) (fun j => u j ω) ξ y s)) := hu s ω
        simp only [observerPred, obsCL, hus, ih]
    have hext : obsCL A B C K M ξ (ext t fun j => y j) t = obsCL A B C K M ξ y t :=
      obsCL_congr A B C K M ξ t fun j hj => by
        change (if h : j < t + 1 then y j else 0) = y j
        simp [show j < t + 1 by omega]
    have hut : u t ω = K *ᵥ (observerPred A B C (A * M) (fun j => u j ω) ξ y t +
        M *ᵥ (y t - C *ᵥ observerPred A B C (A * M) (fun j => u j ω) ξ y t)) := hu t ω
    rw [hut, hobs t]
    change _ = π t (fun j => y j)
    simp only [π]
    rw [hext]
    rfl

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the closed loop of the stationary LQG controller, state and
controller state together. -/
noncomputable def clPair (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (ω : Ω) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x₀ ω, ξ)
  | t + 1 =>
    let q := clPair A B C K M ξ x₀ w v ω t
    let uu := K *ᵥ (q.2 + M *ᵥ (C *ᵥ q.1 + v t ω - C *ᵥ q.2))
    (A *ᵥ q.1 + B *ᵥ uu + w t ω, A *ᵥ q.2 + B *ᵥ uu + (A * M) *ᵥ (C *ᵥ q.1 + v t ω - C *ᵥ q.2))

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the stationary LQG controller exists, from every `x̂(0 ∣ -1) = ξ`. -/
lemma exists_stationary_input {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (ξ : Fin n → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    ∃ u : ℕ → Ω → Fin m → ℝ, IsStationaryLQGInput A B C K M ξ x₀ w v u := by
  let q := clPair A B C K M ξ x₀ w v
  let u : ℕ → Ω → Fin m → ℝ := fun t ω =>
    K *ᵥ ((q ω t).2 + M *ᵥ (C *ᵥ (q ω t).1 + v t ω - C *ᵥ (q ω t).2))
  refine ⟨u, fun t ω => ?_⟩
  let y : ℕ → Fin p → ℝ := fun j => gmOutput C (stochTraj A B 0 x₀ w u) v j ω
  have hx : ∀ s, stochTraj A B 0 x₀ w u s ω = (q ω s).1 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [stochTraj_zero_succ, ih]; rfl
  have hz : ∀ s, observerPred A B C (A * M) (fun j => u j ω) ξ y s = (q ω s).2 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      simp only [observerPred, ih]
      have : y s = C *ᵥ (q ω s).1 + v s ω := by
        change C *ᵥ stochTraj A B 0 x₀ w u s ω + v s ω = _; rw [hx]
      rw [this]; rfl
  change u t ω = K *ᵥ (observerPred A B C (A * M) (fun j => u j ω) ξ y t +
    M *ᵥ (y t - C *ᵥ observerPred A B C (A * M) (fun j => u j ω) ξ y t))
  rw [hz]
  have : y t = C *ᵥ (q ω t).1 + v t ω := by
    change C *ᵥ stochTraj A B 0 x₀ w u t ω + v t ω = _; rw [hx]
  rw [this]

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average): the trace of a block matrix. -/
lemma trace_fromBlocks' {a b : ℕ} (X : Matrix (Fin a) (Fin a) ℝ)
    (Y : Matrix (Fin a) (Fin b) ℝ) (Z : Matrix (Fin b) (Fin a) ℝ) (U : Matrix (Fin b) (Fin b) ℝ) :
    trace (fromBlocks X Y Z U) = trace X + trace U := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Helper (l26:thm:average (ii) and the last identity): the stationary LQG controller has average
cost `Tr(WP) + Tr(KᵀSKΣ̂_f)` and its running average converges; `Tr(WP) + Tr(KᵀSKΣ̂_f) =
Tr(PW̃) + Tr(QΣ̂_f)`. The stationary covariance is `diag(Ξ_x̂, Σ̂_f)`. -/
lemma average_ii [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosSemidef)
    (hR : R.PosDef) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hWG : W = G * Gᵀ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
    (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C W V Sh)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let K := lqrGain A B R P
    let S := R + Bᵀ * P * B
    let M := kfGain C V Sh
    let Shf := Sh - M * C * Sh
    let Wt := Sh - Shf
    let Jav : ℝ := trace (W * P) + trace (Kᵀ * S * K * Shf)
    (∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ t, HasFiniteSecondMoments (u t)) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav)) ∧
    Jav = trace (P * Wt) + trace (Q * Shf) := by
  intro K S M Shf Wt Jav
  have hV : V.PosDef := hgm.1
  have hW : W.PosSemidef := by
    rw [hWG]; simpa using lqr_psd_conj PosSemidef.one Gᵀ
  obtain ⟨hWt, ⟨X, hX, -⟩, htr⟩ :=
    lqg_stationary_perstep A B C Q R W V hQ hR hW hV P hP.1 hP.2 Sh hSh
  have hWt' : Wt = M * (C * Sh * Cᵀ + V) * Mᵀ := hWt
  have hX' : X = (A + B * K) * X * (A + B * K)ᵀ + Wt := hX
  have htr' : trace ((Q + Kᵀ * R * K) * X) + trace (Q * Shf) = Jav :=
    (htr X hX).1.trans (htr X hX).2
  refine ⟨fun ξ u hu => ?_, ((htr X hX).2).symm⟩
  obtain ⟨-, -, -, -, -, h6⟩ := closedloop_any A B C Q R W V K M μ₀ S₀ x₀ w v hgm ξ u hu
  -- the closed loop is Schur
  have hc : ∀ {j : ℕ} (Z : Matrix (Fin j) (Fin j) ℝ),
      (toℂ Z).charpoly = Z.charpoly.map Complex.ofRealHom := by
    intro j Z
    have : toℂ Z = Z.map Complex.ofRealHom := by ext i k; simp [toℂ]
    rw [this, Matrix.charpoly_map]
  have h5 : ((1 - M * C) * A).charpoly = (A - A * M * C).charpoly := by
    rw [Matrix.charpoly_mul_comm, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hschur : IsSchur (reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A))) := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc, Matrix.charpoly_reindex,
      Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul, Polynomial.root_mul, h5] at hμ
    rcases hμ with h | h
    · exact hP.2 μ (by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
    · exact hSh.2 μ (by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hc]; exact h)
  obtain ⟨-, hu2, hJ⟩ := h6 hschur
  have hQs : Qᵀ = Q := (by simpa [conjTranspose_eq_transpose_of_trivial] using hQ.1 :
    Q.IsSymm)
  have hRs : Rᵀ = R := (by simpa [conjTranspose_eq_transpose_of_trivial] using hR.1 :
    R.IsSymm)
  have hShs : Shᵀ = Sh := (by simpa [conjTranspose_eq_transpose_of_trivial] using hSh.1.1.1 :
    Sh.IsSymm)
  have hVs : Vᵀ = V := (by simpa [conjTranspose_eq_transpose_of_trivial] using hV.1 :
    V.IsSymm)
  -- the gain identities
  have hSg : (C * Sh * Cᵀ + V).PosDef := by
    have := lqr_psd_conj hSh.1.1 Cᵀ
    rw [transpose_transpose] at this
    rw [add_comm]; exact hV.add_posSemidef this
  have hMS : M * (C * Sh * Cᵀ + V) = Sh * Cᵀ := by
    change Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * (C * Sh * Cᵀ + V) = _
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).1 hSg.isUnit)]
  have hSgs : (C * Sh * Cᵀ + V)ᵀ = C * Sh * Cᵀ + V := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hShs, hVs,
      Matrix.mul_assoc]
  have hSgM : (C * Sh * Cᵀ + V) * Mᵀ = C * Sh := by
    have := congrArg transpose hMS
    rwa [transpose_mul, hSgs, transpose_mul, transpose_transpose, hShs] at this
  have hW1 : M * C * Sh = M * (C * Sh * Cᵀ + V) * Mᵀ := by
    rw [Matrix.mul_assoc M (C * Sh * Cᵀ + V), hSgM, Matrix.mul_assoc]
  have hW2 : Sh * Cᵀ * Mᵀ = M * (C * Sh * Cᵀ + V) * Mᵀ := by rw [← hMS]
  have hare : Sh = A * Shf * Aᵀ + W := by
    have h := hSh.1.2
    simp only [kfRic] at h
    conv_lhs => rw [h]
    change _ = A * (Sh - Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * C * Sh) * Aᵀ + W
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  -- the stationary covariance `diag(Ξ_x̂, Σ̂_f)`
  let Ξs : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := fromBlocks X 0 0 Shf
  have hst : Ξs = fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A) * Ξs *
      (fromBlocks (A + B * K) (M * C * A) 0 ((1 - M * C) * A))ᵀ +
      fromBlocks (M * C) M (1 - M * C) (-M) * fromBlocks W 0 0 V *
      (fromBlocks (M * C) M (1 - M * C) (-M))ᵀ := by
    simp only [Ξs, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero]
    rw [fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc X = (A + B * K) * X * (A + B * K)ᵀ + M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hWt']; exact hX'
        _ = (A + B * K) * X * (A + B * K)ᵀ + (M * C * (A * Shf * Aᵀ + W) * (M * C)ᵀ +
            M * V * Mᵀ) := by
            rw [← hare]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
              Matrix.transpose_mul]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul]
            abel
    · symm
      calc M * C * A * Shf * ((1 - M * C) * A)ᵀ + (M * C * W * (1 - M * C)ᵀ + M * V * (-M)ᵀ)
          = M * C * (A * Shf * Aᵀ + W) * (1 - M * C)ᵀ - M * V * Mᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul,
              Matrix.transpose_neg, Matrix.mul_neg]
            abel
        _ = M * C * Sh - M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hare]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
              Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
              Matrix.mul_one]
            abel
        _ = 0 := by rw [hW1, sub_self]
    · symm
      calc (1 - M * C) * A * Shf * (M * C * A)ᵀ + ((1 - M * C) * W * (M * C)ᵀ + -M * V * Mᵀ)
          = (1 - M * C) * (A * Shf * Aᵀ + W) * (M * C)ᵀ - M * V * Mᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul,
              Matrix.neg_mul]
            abel
        _ = Sh * Cᵀ * Mᵀ - M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hare]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul,
              Matrix.mul_assoc, Matrix.transpose_mul, Matrix.one_mul]
            abel
        _ = 0 := by rw [hW2, sub_self]
    · symm
      calc (1 - M * C) * A * Shf * ((1 - M * C) * A)ᵀ +
            ((1 - M * C) * W * (1 - M * C)ᵀ + -M * V * (-M)ᵀ)
          = (1 - M * C) * (A * Shf * Aᵀ + W) * (1 - M * C)ᵀ + M * V * Mᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.transpose_mul,
              Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg]
            abel
        _ = Sh - M * C * Sh - Sh * Cᵀ * Mᵀ + M * (C * Sh * Cᵀ + V) * Mᵀ := by
            rw [← hare]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
              Matrix.mul_one, Matrix.one_mul]
            abel
        _ = Shf := by rw [hW2]; change _ = Sh - M * C * Sh; abel
  -- move to `Fin (n + n)` and read off the cost
  have hst' := congrArg (reindex finSumFinEquiv finSumFinEquiv) hst
  simp only [reindex_apply,
    Matrix.submatrix_add] at hst'
  obtain ⟨hJ1, hJ2⟩ := hJ hQs hRs (reindex finSumFinEquiv finSumFinEquiv Ξs) (by
    simp only [reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
    exact hst')
  have htrace : trace (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Q + Kᵀ * R * K) Q Q Q) *
      reindex finSumFinEquiv finSumFinEquiv Ξs) = Jav := by
    rw [reindex_apply, reindex_apply, Matrix.submatrix_mul_equiv, ← reindex_apply, trace_reindex']
    simp only [Ξs, fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, trace_fromBlocks']
    exact htr'
  refine ⟨hu2, ?_, ?_⟩
  · rw [hJ1, htrace]
  · rw [← htrace]; exact hJ2

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): a two-sided Cesàro average: `a_j → α` and `b_t → β` give
`(1/N) ∑_{t<N} a_{N-1-t} b_t → αβ`. -/
lemma tendsto_cesaro_rev {a b : ℕ → ℝ} {α β : ℝ} (ha : Tendsto a atTop (𝓝 α))
    (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a (N - 1 - t) * b t) atTop
      (𝓝 (α * β)) := by
  obtain ⟨Bd, hBd⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto b hb)
  have hBd' : ∀ t, |b t| ≤ Bd := fun t => hBd _ ⟨t, rfl⟩
  have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, α * b t) atTop
      (𝓝 (α * β)) := by
    have := hb.cesaro.const_mul α
    refine this.congr fun N => ?_
    rw [← Finset.mul_sum]; ring
  have hc : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, |a j - α|) atTop (𝓝 0) := by
    have : Tendsto (fun j => |a j - α|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j => a j - α) atTop (𝓝 0) := by
        simpa using ha.sub_const α
      have := (continuous_abs.tendsto (0 : ℝ)).comp h0
      simpa [Function.comp_def] using this
    exact this.cesaro
  have h2 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (a (N - 1 - t) - α) * b t)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (by simpa using hc.const_mul Bd)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ)⁻¹ * |∑ t ∈ Finset.range N, (a (N - 1 - t) - α) * b t|
        ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, |a (N - 1 - t) - α| * Bd := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBd' t) (abs_nonneg _)
      _ = Bd * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, |a j - α|) := by
          rw [← Finset.sum_mul, Finset.sum_range_reflect (fun j => |a j - α|) N]; ring
  have := h2.add h1
  rw [zero_add] at this
  refine this.congr fun N => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): the two-sided Cesàro average of `Tr(Γ_{N-1-t} Σ_t)`. -/
lemma tendsto_cesaro_rev_trace {k : ℕ} {Γ Sg : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {Γl Sgl : Matrix (Fin k) (Fin k) ℝ} (hΓ : Tendsto Γ atTop (𝓝 Γl))
    (hSg : Tendsto Sg atTop (𝓝 Sgl)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, trace (Γ (N - 1 - t) * Sg t)) atTop
      (𝓝 (trace (Γl * Sgl))) := by
  have hent : ∀ i j, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.range N, Γ (N - 1 - t) i j * Sg t j i) atTop (𝓝 (Γl i j * Sgl j i)) :=
    fun i j => tendsto_cesaro_rev (a := fun s => Γ s i j) (b := fun s => Sg s j i)
      (((continuous_id.matrix_elem i j).tendsto Γl).comp hΓ)
      (((continuous_id.matrix_elem j i).tendsto Sgl).comp hSg)
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => hent i j
  have he : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, trace (Γ (N - 1 - t) * Sg t) =
      ∑ i, ∑ j, (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, Γ (N - 1 - t) i j * Sg t j i := by
    intro N
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hl : trace (Γl * Sgl) = ∑ i, ∑ j, Γl i j * Sgl j i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hl]
  exact h.congr fun N => (he N).symm

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): the predicted covariances are the iterates of `Ric_f`. -/
lemma kfPredCov_eq_iterate {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    kfPredCov A C W V S₀ t = (kfRic A C W V)^[t] S₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [kfPredCov, kfRic, kfGain, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

omit [MeasureSpace Ω] in
/-- Helper (l26:thm:average (i)): `Tr(HHᵀP) ≥ 0` for `P ⪰ 0`. -/
lemma trace_mul_transpose_mul_nonneg {ι : Type*} [Fintype ι] (H : Matrix (Fin n) ι ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) : 0 ≤ trace (H * Hᵀ * P) := by
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (hP.conjTranspose_mul_mul_same H).trace_nonneg

omit [MeasureSpace Ω] in
lemma qf_nonneg {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    (d : Fin k → ℝ) : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by
  simpa using hM.dotProduct_mulVec_nonneg d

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
theorem lqg_average_cost_optimal [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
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
    Jav = trace (P * Wt) + trace (Q * Shf) := by
  have average_i : ∀ {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
      (hQ : Q.PosSemidef) (hR : R.PosDef) (V : Matrix (Fin p) (Fin p) ℝ)
      (CQ G : Matrix (Fin n) (Fin n) ℝ) (hQC : Q = CQᵀ * CQ) (hAB : IsStabilizableDT A B)
      (hACQ : IsDetectableDT A CQ) (hAC : IsDetectableDT A C) (hAG : IsStabilizableDT A G)
      (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsStabilizingDARESolution A B Q R P)
      (Sh : Matrix (Fin n) (Fin n) ℝ) (hSh : IsStabilizingFilterARE A C (G * Gᵀ) V Sh)
      (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
      (v : ℕ → Ω → Fin p → ℝ) (hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (u : ℕ → Ω → Fin m → ℝ)
      (hadm : ∀ N, IsLQGAdmissible A B C N x₀ w v u),
      ((trace (G * Gᵀ * P) + trace ((lqrGain A B R P)ᵀ * (R + Bᵀ * P * B) * lqrGain A B R P *
        (Sh - kfGain C V Sh * C * Sh)) : ℝ) : EReal) ≤
        avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    intro p A B C Q R hQ hR V CQ G hQC hAB hACQ hAC hAG P hP Sh hSh μ₀ S₀ x₀ w v hgm u hadm
    -- the regulator iterates `P⁽ʲ⁾ → P`
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun j => (riccatiStep A B Q R)^[j] 0
    obtain ⟨-, -, -, -, P0, hP0, hP0psd, -, -, -, -⟩ := riccatiSeq_tendsto_dare A B Q R hQ hR hAB
    have hPP : P = P0 :=
      (ihlqr_stabilizing_solution A B Q R CQ hR hQC hAB hACQ P0 hP0).2.2.1 P hP
    rw [← hPP] at hP0 hP0psd
    have hPlim : Tendsto Pit atTop (𝓝 P) := hP0
    have hSdet : (R + Bᵀ * P * B).det ≠ 0 :=
      (hR.add_posSemidef (lqr_psd_conj hP0psd B)).det_pos.ne'
    let Γf : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X =>
      (lqrGain A B R X)ᵀ * (R + Bᵀ * X * B) * lqrGain A B R X
    have hΓ : Tendsto (fun j => Γf (Pit j)) atTop (𝓝 (Γf P)) := by
      have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => R + Bᵀ * X * B) :=
        continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
          continuous_const)
      have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (R + Bᵀ * X * B)⁻¹) P :=
        (continuousAt_matrix_inv _
          (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSdet)).comp
          h2.continuousAt
      have hg : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ =>
          -(q.2 * Bᵀ * q.1 * A)) :=
        (((continuous_snd.matrix_mul continuous_const).matrix_mul continuous_fst).matrix_mul
          continuous_const).neg
      have hF : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ =>
          (-(q.2 * Bᵀ * q.1 * A))ᵀ * (R + Bᵀ * q.1 * B) * -(q.2 * Bᵀ * q.1 * A)) :=
        (hg.matrix_transpose.matrix_mul (continuous_const.add
          ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const))).matrix_mul hg
      exact (hF.continuousAt.comp (x := P) (continuousAt_id.prodMk hinv)).tendsto.comp hPlim
    -- the filter covariances `Σ(t ∣ t) → Σ̂_f` (Theorem l25:thm:steady)
    obtain ⟨-, Sh', -, -, -, -, -, hU, -, hconv⟩ := kalman_steady_state A C G V hgm.1 hAC hAG
    have hSS : Sh = Sh' := hU Sh hSh
    rw [← hSS] at hconv
    have hSp : Tendsto (kfPredCov A C (G * Gᵀ) V S₀) atTop (𝓝 Sh) :=
      (hconv S₀ hgm.2.2.2.1.2.1).congr fun t => (kfPredCov_eq_iterate A C _ V S₀ t).symm
    have hVdet : (C * Sh * Cᵀ + V).det ≠ 0 := by
      have := hgm.1.add_posSemidef (lqr_psd_conj hSh.1.1 Cᵀ)
      rw [transpose_transpose, add_comm] at this
      exact this.det_pos.ne'
    have hSf : Tendsto (kfFiltCov A C (G * Gᵀ) V S₀) atTop
        (𝓝 (Sh - kfGain C V Sh * C * Sh)) := by
      have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => C * X * Cᵀ + V) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add
          continuous_const
      have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (C * X * Cᵀ + V)⁻¹) Sh :=
        (continuousAt_matrix_inv _
          (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hVdet)).comp
          h2.continuousAt
      have hF : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin p) ℝ =>
          q.1 - q.1 * Cᵀ * q.2 * C * q.1) :=
        continuous_fst.sub ((((continuous_fst.matrix_mul continuous_const).matrix_mul
          continuous_snd).matrix_mul continuous_const).matrix_mul continuous_fst)
      exact (hF.continuousAt.comp (x := Sh) (continuousAt_id.prodMk hinv)).tendsto.comp hSp
    -- the two Cesàro limits
    have hc1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trace (G * Gᵀ * Pit j))
        atTop (𝓝 (trace (G * Gᵀ * P))) :=
      ((((continuous_const.matrix_mul continuous_id).matrix_trace).tendsto P).comp hPlim).cesaro
    have hc2 := tendsto_cesaro_rev_trace hΓ hSf
    -- Theorem l26:thm:three at each horizon, `Q_f = 0`, the nonnegative terms dropped
    have key : ∀ a x c e i : ℝ, a = x + c + e + i → 0 ≤ x → 0 ≤ i → c + e ≤ a := by
      intros; linarith
    have hle : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, trace (G * Gᵀ * Pit j) +
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N,
          trace (Γf (Pit (N - 1 - t)) * kfFiltCov A C (G * Gᵀ) V S₀ t) ≤
        (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
      intro N
      have hPN : ∀ t ≤ N,
          riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N t = Pit (N - t) :=
        fun t ht => riccatiSeq_const_eq_iterate A B Q 0 R N (N - t) t (by omega)
      have hPpsd : ∀ t ≤ N,
          (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N t).PosSemidef :=
        riccatiSeq_posSemidef (fun _ => hQ) (fun _ => hR) PosSemidef.zero
      have h1 := (lqg_cost_three_terms A B C Q 0 R hQ PosSemidef.zero hR N (G * Gᵀ) V μ₀ S₀ x₀ w v
        hgm).1 u
        (hadm N)
      dsimp only at h1
      have hcost : stochCost Q R 0 0 N (stochTraj A B 0 x₀ w u) u = ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
        simp only [stochCost, lqrCost, zero_mulVec, dotProduct_zero, add_zero, Finset.range_eq_Ico]
      rw [hcost] at h1
      set Pq := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N with hPq
      have e1 : ∑ t ∈ Finset.Icc 1 N, trace (G * Gᵀ * Pq t) =
          ∑ j ∈ Finset.range N, trace (G * Gᵀ * Pit j) := by
        refine (Finset.sum_nbij' (fun j => N - j) (fun t => N - t) ?_ ?_ ?_ ?_ ?_).symm
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at *; omega
        · intro j hj; simp only [Finset.mem_range] at *; omega
        · intro j hj; simp only [Finset.mem_Icc] at *; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          rw [hPN _ (by omega), Nat.sub_sub_self (by omega)]
      have e2 : ∑ t ∈ Finset.range N, trace ((lqrGain A B R (Pq (t + 1)))ᵀ *
          (R + Bᵀ * Pq (t + 1) * B) * lqrGain A B R (Pq (t + 1)) * kfFiltCov A C (G * Gᵀ) V S₀ t) =
          ∑ t ∈ Finset.range N, trace (Γf (Pit (N - 1 - t)) * kfFiltCov A C (G * Gᵀ) V S₀ t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_range] at ht
        rw [hPN (t + 1) (by omega), show N - (t + 1) = N - 1 - t by omega]
      have hX : 0 ≤ trace ((S₀ + vecMulVec μ₀ μ₀) * Pq 0) := by
        obtain ⟨-, -, k, G₀, w₀, hG₀, -, -⟩ := hgm.2.2.2.1
        rw [← hG₀, Matrix.add_mul, trace_add]
        refine add_nonneg (trace_mul_transpose_mul_nonneg G₀ (hPpsd 0 (Nat.zero_le _))) ?_
        have hvv : vecMulVec μ₀ μ₀ = replicateCol Unit μ₀ * (replicateCol Unit μ₀)ᵀ := by
          rw [vecMulVec_eq Unit]; simp
        rw [hvv]
        exact trace_mul_transpose_mul_nonneg _ (hPpsd 0 (Nat.zero_le _))
      have hI : ∀ t < N, (R + Bᵀ * Pq (t + 1) * B).PosSemidef := fun t ht =>
        hR.posSemidef.add (lqr_psd_conj (hPpsd _ (by omega)) B)
      rw [e1, e2] at h1
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [h1]
      refine le_add_of_le_of_nonneg (by linarith) (integral_nonneg fun ω => ?_)
      exact Finset.sum_nonneg fun t ht => qf_nonneg (hI t (Finset.mem_range.1 ht)) _
    unfold avgCost
    refine Eq.trans_le ?_ (limsup_le_limsup (Eventually.of_forall fun N =>
      EReal.coe_le_coe_iff.2 (hle N)))
    exact (((continuous_coe_real_ereal.tendsto _).comp (hc1.add hc2)).limsup_eq).symm
  intro K S M Shf Wt Jav
  obtain ⟨hii, hiv⟩ := average_ii A B C Q R _hQ _hR W V G _hWG P _hP Sh _hSh μ₀ S₀ x₀ w v _hgm
  have hst : ∀ (ξ : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsStationaryLQGInput A B C K M ξ x₀ w v u →
      (∀ N, IsLQGAdmissible A B C N x₀ w v u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = (Jav : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 Jav) := fun ξ u hu => by
    obtain ⟨h2, h1, h3⟩ := hii ξ u hu
    exact ⟨stationary_admissible A B C K M ξ x₀ w v u hu h2, h1, h3⟩
  have hi : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsLQGAdmissible A B C N x₀ w v u) →
      (Jav : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    subst _hWG
    exact average_i A B C Q R _hQ _hR V CQ G _hQC _hAB _hACQ _hAC _hAG P _hP Sh _hSh μ₀ S₀ x₀ w v
      _hgm
  refine ⟨hi, hst, le_antisymm ?_ (le_sInf ?_), hiv⟩
  · obtain ⟨u, hu⟩ := exists_stationary_input A B C K M 0 x₀ w v
    obtain ⟨hadm, hJ, -⟩ := hst 0 u hu
    exact sInf_le ⟨u, hadm, hJ.symm⟩
  · rintro _ ⟨u, hadm, rfl⟩
    exact hi u hadm

/-- Helper (l26:pro:placement (ii)): for a single-input controllable, single-output observable
`(A, B, C)`, a characteristic polynomial determines the state-feedback gain and the observer
gain. -/
lemma placement_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (L : Matrix (Fin n) (Fin 1) ℝ)
    (hc : (ctrbMatrix A B).rank = n) (ho : (obsMatrix A C).rank = n) :
    (∀ K' : Matrix (Fin 1) (Fin n) ℝ, (A + B * K').charpoly = (A + B * K).charpoly → K' = K) ∧
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * C).charpoly = (A - L * C).charpoly → L' = L := by
  refine ⟨fun K' hK' => ?_, fun L' hL' => ?_⟩
  · obtain ⟨-, -, hu⟩ := ackermann A B ((rank_ctrb_eq_iff_controllable A B).1 hc)
      (A + B * K).charpoly (charpoly_monic _) (charpoly_natDegree_eq_dim _ |>.trans (by simp))
    exact (hu K' hK').trans (hu K rfl).symm
  · obtain ⟨-, hu⟩ := observer_ackermann A C (fun T hT => (observableOn_iff_rank A C hT).2 ho)
      (A - L * C).charpoly (charpoly_monic _) (charpoly_natDegree_eq_dim _ |>.trans (by simp))
    exact (hu L' hL').trans (hu L rfl).symm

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
theorem lqg_placement [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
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
        L' = A * M) := by
  intro K M
  refine ⟨?_, ?_⟩
  · intro μ₀ S₀ x₀ w v _hgm ξ u hu y xh xf t ω
    refine ⟨hu t ω, ?_⟩
    have hx : xh (t + 1) ω = A *ᵥ xf t ω + B *ᵥ u t ω := by
      simp only [xh, xf, observerPred, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      abel
    change xh (t + 1) ω + M *ᵥ (y (t + 1) ω - C *ᵥ xh (t + 1) ω) = _
    rw [hx]
  · intro hm hp hr ho
    subst hm hp
    exact placement_unique A B C K (A * M) hr ho

end LinearSystems

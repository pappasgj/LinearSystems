/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems
import LinearSystemsBook.Ch01

/-!
# Chapter 12 (Input–Output Stability)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label. The
definitions new with them were approved too and now live in the library (`Stability/BIBO`,
`Foundations/OperatorNorm`):
`ltvImpulseResponse`, `ltvZeroStateOutput`, `IsUniformBIBOGainBound`, `IsUniformlyBIBOStable`,
`IsBIBOGainBound`, `dtImpulseResponse`, `dtZeroStateOutput`, `IsUniformBIBOGainBoundDT`,
`IsUniformlyBIBOStableDT`, `IsISSWith`, `IsISS`, `IsBIBS`, `IsL2GainBound`,
`IsFiniteGainL2Stable` (module `Stability/BIBO`) and `matNormInf` (`Foundations/OperatorNorm`).

No standing assumption is recorded for the chapter. Conventions:
- the time-varying system `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` has coefficients `ℝ → Matrix`,
  piecewise continuous on `[0, ∞)` (approved `conv-ltv-coefficients`, `IsPiecewiseContinuousOn`),
  `Φ` the approved `stm`; solutions are the approved `IsLTVForcedSolutionOn (Set.Ici t₀)`; an LTI
  system is the case of constant coefficients `fun _ => A`;
- signals are piecewise continuous on `[t₀, ∞)` (l12:def:supnorm); "`‖u‖_∞ ≤ M`" is a bound `M`
  on `‖u(t)‖`, `t ≥ t₀`; "the gain" is `IsLeast` of the set of gain bounds, "gain at most `g`" is
  "`g` is a gain bound";
- norms: "norms are arbitrary unless a subscript says otherwise" (§12.1). The `∞`-norm of a vector
  is Mathlib's sup norm `‖v‖` (exactly `max_i |vᵢ|`, used on purpose here, as in the approved
  `IsBIBOStable`); the matrix `∞`-norm is `matNormInf` (largest absolute row sum,
  l02:pro:infnorm); the `2`-norm of a vector is `√(v ⬝ᵥ v)`, of a matrix the approved `matNorm2`;
  where the book leaves the norm free, the norm is an argument `N` with the approved `IsNorm N`;
- the LTI BIBO notion is the approved `IsBIBOStable` (`t₀ = 0`, `Admissible` inputs), its gain
  bounds the `IsBIBOGainBound`; the impulse response `h(t) = Ce^{At}B` is
  `C * expm A t * B`;
- "uniformly exponentially stable" (Ch. 11) is written as its transition-matrix
  bound `‖Φ(t, τ)‖ ≤ Me^{-μ(t - τ)}`, `t ≥ τ ≥ 0`, `μ > 0` — the form in which every Ch. 12 result
  states it;
- Lyapunov equations, `λ_min`/`λ_max` through eigenvalue lists: approved `conv-lyapunov-equation`;
  `Q ≤ 0` is `(-Q).PosSemidef` (approved `conv-negdef`); approximations: approved `conv-approx`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Real

namespace LinearSystemsBook.Ch12

open LinearSystems LinearSystemsBook.Ch01

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 12.1 Three notions of stability -/

/-- `l12:def:supnorm` A signal `u` on `[t₀, ∞)` is bounded if some `c` has `‖u(t)‖ ≤ c` for all
`t ≥ t₀`; the smallest such `c` is the supremum norm `‖u‖_∞ = sup_{t ≥ t₀} ‖u(t)‖`.
DECISION: `‖·‖` is any norm on a finite-dimensional real space `E` (the book: "any fixed norm on
`ℝ^m`"); "bounded" is the hypothesis `∃ c`, and the claim is that the supremum is the least
bound. -/
theorem supnorm_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (t₀ : ℝ) (u : ℝ → E) (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u)
    (hb : ∃ c : ℝ, ∀ t, t₀ ≤ t → ‖u t‖ ≤ c) :
    IsLeast {c : ℝ | ∀ t, t₀ ≤ t → ‖u t‖ ≤ c} (⨆ t : Set.Ici t₀, ‖u t‖) :=
  LinearSystems.matNormInf_spec t₀ u hu hb

/-! ### 12.2 Bounded-input, bounded-output stability -/

/-- `l12:def:kernel` The impulse response matrix `H(t, τ) = C(t)Φ(t, τ)B(τ)` (the
`ltvImpulseResponse`), so that the zero-state response is
`y(t) = ∫_{t₀}^t H(t, τ)u(τ) dτ + D(t)u(t)`:
for piecewise continuous coefficients and input on `[t₀, ∞)` and the solution with `x(t₀) = 0`,
`C(t)x(t) + D(t)u(t)` is that integral (the `ltvZeroStateOutput`) for every `t ≥ t₀`. -/
theorem kernel_zero_state (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A) (hB : IsPiecewiseContinuousOn (Set.Ici t₀) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici t₀) C) (hD : IsPiecewiseContinuousOn (Set.Ici t₀) D)
    (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (x : ℝ → Fin n → ℝ)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀) A B u x) (hx₀ : x t₀ = 0) :
    (∀ t τ, ltvImpulseResponse A B C t τ = C t * stm A t τ * B τ) ∧
    ∀ t, t₀ ≤ t → C t *ᵥ x t + D t *ᵥ u t =
      (∫ τ in t₀..t, ltvImpulseResponse A B C t τ *ᵥ u τ) + D t *ᵥ u t :=
  LinearSystems.ltvZeroStateOutput_eq A B C D t₀ hA hB hC hD u hu x hx hx₀

/-- `l12:def:bibo` Uniform BIBO stability (the `IsUniformlyBIBOStable`: some `η` has
`‖y‖_∞ ≤ η‖u‖_∞` for every `t₀ ≥ 0` and every bounded input, zero state); the smallest such `η`
(the gain) exists. -/
theorem bibo_gain_exists (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsUniformlyBIBOStable A B C D) :
    (IsUniformlyBIBOStable A B C D ↔ ∃ η : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ M : ℝ, (∀ t, t₀ ≤ t → ‖u t‖ ≤ M) →
        ∀ t, t₀ ≤ t → ‖ltvZeroStateOutput A B C D t₀ u t‖ ≤ η * M) ∧
    ∃ g : ℝ, IsLeast {η | IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) η} g :=
  LinearSystems.exists_isLeast_uniformBIBOGainBound A B C D h

/-- `l12:def:bibo` (part: general) For constant coefficients the time-varying notion agrees with the
LTI one: `ẋ = Ax + Bu`, `y = Cx + Du` is uniformly BIBO stable (piecewise continuous inputs, every
`t₀ ≥ 0`) iff it is BIBO stable in the approved sense (`Admissible` inputs from `t₀ = 0`).
Library lemma. -/
theorem uniformlyBIBOStable_const_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStable (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
      IsBIBOStable A B C D :=
  LinearSystems.uniformlyBIBOStable_const_iff A B C D

/-- `l12:thm:biboltv` With piecewise continuous coefficients, the system is uniformly BIBO stable
iff there are `β`, `d` with `∫_{t₀}^t ‖H(t, τ)‖_∞ dτ ≤ β` for all `t ≥ t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d`
for all `t ≥ 0`; in that case the gain is at most `β + d`.
DECISION: coefficients piecewise continuous on `[0, ∞)`; "in that case" is: for every such `β`,
`d`, `β + d` is a gain bound (`∞`-norms on inputs and outputs). -/
theorem bibo_ltv (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D) :
    (IsUniformlyBIBOStable A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) ∧
      ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) ∧
    ∀ β d : ℝ,
      (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
        (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) →
      (∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) →
      IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (β + d) :=
  LinearSystems.isUniformlyBIBOStable_iff_kernel_bound A B C D hA hB hC hD

namespace NotbiboEx



/-- Helper (l12:ex:notbibo): `‖M‖_∞ = |m₀₀|` for a `1 × 1` matrix. -/
theorem notbibo_matNormInf (M : Matrix (Fin 1) (Fin 1) ℝ) : matNormInf M = |M 0 0| := by
  simp [matNormInf]

/-- Helper (l12:ex:notbibo): `t ↦ [f(t)]` is continuous for continuous `f`. -/
theorem notbibo_continuous_mat1 {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun t => (!![f t] : Matrix (Fin 1) (Fin 1) ℝ) :=
  continuous_matrix fun i j => by
    fin_cases i; fin_cases j
    simpa using hf

/-- Helper (l12:ex:notbibo): `d/ds (c/(s² + 1)) = -(2s/(s² + 1))·(c/(s² + 1))`. -/
theorem notbibo_hasDerivAt_div (c t : ℝ) :
    HasDerivAt (fun s => c / (s ^ 2 + 1)) (-(2 * t / (t ^ 2 + 1)) * (c / (t ^ 2 + 1))) t := by
  have h1 : t ^ 2 + 1 ≠ 0 := by positivity
  have h := (hasDerivAt_const t c).div ((hasDerivAt_pow 2 t).add_const 1) h1
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Helper (l12:ex:notbibo): `Φ(t, τ) = (τ² + 1)/(t² + 1)` for `A(t) = -2t/(t² + 1)`. -/
theorem notbibo_stm (t τ : ℝ) :
    stm (fun t => !![-(2 * t / (t ^ 2 + 1))]) t τ = !![(τ ^ 2 + 1) / (t ^ 2 + 1)] := by
  have hden : Continuous fun s : ℝ => s ^ 2 + 1 := by fun_prop
  have hAc : Continuous fun t : ℝ => (!![-(2 * t / (t ^ 2 + 1))] : Matrix (Fin 1) (Fin 1) ℝ) :=
    notbibo_continuous_mat1 (((continuous_const.mul continuous_id).div hden
      fun s => (by positivity : s ^ 2 + 1 ≠ 0)).neg)
  have hA : IsPiecewiseContinuousOn Set.univ
      (fun t : ℝ => (!![-(2 * t / (t ^ 2 + 1))] : Matrix (Fin 1) (Fin 1) ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn hAc.continuousOn
  have hY : IsLTVMatSolutionOn Set.univ (fun t => !![-(2 * t / (t ^ 2 + 1))])
      (fun s => !![(τ ^ 2 + 1) / (s ^ 2 + 1)]) := by
    intro j
    refine ⟨Continuous.continuousOn ?_, ∅, fun _ _ => by simp, fun s _ _ => ?_⟩
    · refine continuous_pi fun i => ?_
      fin_cases i; fin_cases j
      simp only [Fin.zero_eta, Fin.isValue, of_apply, cons_val', cons_val_fin_one]
      exact continuous_const.div hden fun s => (by positivity : s ^ 2 + 1 ≠ 0)
    · refine (hasDerivAt_pi.2 fun i => ?_).hasDerivWithinAt
      fin_cases i; fin_cases j
      simpa [mulVec, dotProduct] using notbibo_hasDerivAt_div (τ ^ 2 + 1) s
  have key := ltvMatSolution_eq_stm_mul Set.ordConnected_univ hA (Set.mem_univ τ) hY
    (Set.mem_univ t)
  have h1 : (!![(τ ^ 2 + 1) / (τ ^ 2 + 1)] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [div_self (show τ ^ 2 + 1 ≠ 0 by positivity)]
  rw [key, h1, mul_one]

end NotbiboEx

open NotbiboEx in
/-- `l12:ex:notbibo` For `ẋ = -(2t/(t² + 1))x + u`, `y = x`: `Φ(t, τ) = (τ² + 1)/(t² + 1)`,
`H(t, τ) = Φ(t, τ)`, `∫_0^t |H(t, τ)| dτ = (1/(t² + 1))∫_0^t (τ² + 1) dτ = (t³/3 + t)/(t² + 1) =
t(t² + 3)/(3(t² + 1))`, which grows like `t/3`, so the integral condition fails; `u ≡ 1` from
`x(0) = 0` gives exactly `x(t) = t(t² + 3)/(3(t² + 1)) → ∞`, as `ẋ + (2t/(t² + 1))x = 1` checks; a
bounded input produces an unbounded output (not uniformly BIBO stable). For
`ẋ = -(2t/(t² + 1))(x - u)`: `B(τ) = 2τ/(τ² + 1)`, `H(t, τ) = 2τ/(t² + 1)`,
`∫_{t₀}^t |H(t, τ)| dτ = (t² - t₀²)/(t² + 1) ≤ 1` for `t ≥ t₀ ≥ 0`, uniformly BIBO stable with gain
at most `1`; under `u ≡ 1` from `x(t₀) = 0`, `x(t) = 1 - (t₀² + 1)/(t² + 1)`, rising toward `1` and
never exceeding it.
DECISION: "grows like `t/3`" is `f(t) - t/3 → 0` (approved `conv-approx`); "rises" is monotone on
`[t₀, ∞)`. The recalled stability properties of the zero-input part (l11:ex:asnotes) are not
restated here. -/
theorem notbibo_example :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![-(2 * t / (t ^ 2 + 1))]
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let B' : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun τ => !![2 * τ / (τ ^ 2 + 1)]
    let x : ℝ → Fin 1 → ℝ := fun t => ![t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1))]
    (∀ t τ : ℝ, stm A t τ = !![(τ ^ 2 + 1) / (t ^ 2 + 1)]) ∧
    (∀ t τ : ℝ, ltvImpulseResponse A B C t τ = stm A t τ) ∧
    (∀ t : ℝ, 0 ≤ t → (∫ τ in (0)..t, |ltvImpulseResponse A B C t τ 0 0|) =
      1 / (t ^ 2 + 1) * ∫ τ in (0)..t, (τ ^ 2 + 1)) ∧
    (∀ t : ℝ, 1 / (t ^ 2 + 1) * (∫ τ in (0)..t, (τ ^ 2 + 1)) = (t ^ 3 / 3 + t) / (t ^ 2 + 1)) ∧
    (∀ t : ℝ, (t ^ 3 / 3 + t) / (t ^ 2 + 1) = t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1))) ∧
    Tendsto (fun t : ℝ => t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1)) - t / 3) atTop (𝓝 0) ∧
    (¬ ∃ β : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β) ∧
    IsLTVForcedSolutionOn (Set.Ici 0) A B (fun _ => ![1]) x ∧ x 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → ltvZeroStateOutput A B C D 0 (fun _ => ![1]) t = x t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => x s 0) (1 - 2 * t / (t ^ 2 + 1) * x t 0) t) ∧
    Tendsto (fun t => x t 0) atTop atTop ∧
    ¬ IsUniformlyBIBOStable A B C D ∧
    (∀ t τ : ℝ, ltvImpulseResponse A B' C t τ = !![2 * τ / (t ^ 2 + 1)]) ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, |ltvImpulseResponse A B' C t τ 0 0|) = (t ^ 2 - t₀ ^ 2) / (t ^ 2 + 1)) ∧
    (∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (t ^ 2 - t₀ ^ 2) / (t ^ 2 + 1) ≤ 1) ∧
    IsUniformlyBIBOStable A B' C D ∧
    IsUniformBIBOGainBound A B' C D (fun v => ‖v‖) (fun v => ‖v‖) 1 ∧
    ∀ t₀ : ℝ, 0 ≤ t₀ →
      IsLTVForcedSolutionOn (Set.Ici t₀) A B' (fun _ => ![1])
        (fun t => ![1 - (t₀ ^ 2 + 1) / (t ^ 2 + 1)]) ∧
      MonotoneOn (fun t : ℝ => 1 - (t₀ ^ 2 + 1) / (t ^ 2 + 1)) (Set.Ici t₀) ∧
      Tendsto (fun t : ℝ => 1 - (t₀ ^ 2 + 1) / (t ^ 2 + 1)) atTop (𝓝 1) ∧
      ∀ t : ℝ, t₀ ≤ t → 1 - (t₀ ^ 2 + 1) / (t ^ 2 + 1) ≤ 1 := by
  intro A B C D B' x
  have hden : Continuous fun s : ℝ => s ^ 2 + 1 := by fun_prop
  have hΦ : ∀ t τ : ℝ, stm A t τ = !![(τ ^ 2 + 1) / (t ^ 2 + 1)] := fun t τ => notbibo_stm t τ
  have hH : ∀ t τ : ℝ, ltvImpulseResponse A B C t τ = stm A t τ := fun t τ => by
    simp only [ltvImpulseResponse, B, C, one_mul, mul_one]
  have hH00 : ∀ t τ : ℝ, ltvImpulseResponse A B C t τ 0 0 = (τ ^ 2 + 1) / (t ^ 2 + 1) :=
    fun t τ => by rw [hH, hΦ]; simp
  have hpoly : ∀ t : ℝ, (∫ τ in (0)..t, (τ ^ 2 + 1)) = t ^ 3 / 3 + t := fun t => by
    rw [intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable _ _)
      intervalIntegrable_const]
    norm_num [integral_pow]
  have h3 : ∀ t : ℝ, 0 ≤ t → (∫ τ in (0)..t, |ltvImpulseResponse A B C t τ 0 0|) =
      1 / (t ^ 2 + 1) * ∫ τ in (0)..t, (τ ^ 2 + 1) := fun t _ => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [hH00]
    rw [abs_of_pos (by positivity)]
    ring
  have h4 : ∀ t : ℝ, 1 / (t ^ 2 + 1) * (∫ τ in (0)..t, (τ ^ 2 + 1)) =
      (t ^ 3 / 3 + t) / (t ^ 2 + 1) := fun t => by
    rw [hpoly]; ring
  have h5 : ∀ t : ℝ, (t ^ 3 / 3 + t) / (t ^ 2 + 1) = t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1)) :=
    fun t => by field_simp
  have e6 : ∀ t : ℝ, t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1)) - t / 3 = 2 * t / (3 * (t ^ 2 + 1)) :=
    fun t => by field_simp; ring
  have h6 : Tendsto (fun t : ℝ => t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1)) - t / 3) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [e6]; positivity
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have htpos : 0 < t := by linarith
      rw [e6, div_le_iff₀ (by positivity)]
      have e : t⁻¹ * (3 * (t ^ 2 + 1)) = 3 * t + 3 * t⁻¹ := by field_simp
      rw [e]
      linarith [inv_pos.2 htpos]
  have hlow : ∀ t : ℝ, 0 ≤ t → t / 3 ≤ t * (t ^ 2 + 3) / (3 * (t ^ 2 + 1)) := fun t ht => by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h7 : ¬ ∃ β : ℝ, ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B C t τ)) ≤ β := by
    rintro ⟨β, hβ⟩
    have ht : (0 : ℝ) ≤ 3 * |β| + 3 := by positivity
    have h := hβ 0 (3 * |β| + 3) le_rfl ht
    simp only [notbibo_matNormInf] at h
    rw [h3 _ ht, h4, h5] at h
    have := hlow _ ht
    linarith [le_abs_self β]
  have h11 : ∀ t : ℝ, HasDerivAt (fun s => x s 0) (1 - 2 * t / (t ^ 2 + 1) * x t 0) t := by
    intro t
    have h := ((hasDerivAt_id t).mul ((hasDerivAt_pow 2 t).add_const 3)).div
      (((hasDerivAt_pow 2 t).add_const 1).const_mul 3) (by positivity : 3 * (t ^ 2 + 1) ≠ 0)
    convert h using 1
    · funext s; simp [x]
    · simp only [x, Matrix.cons_val_zero, Pi.mul_apply, id]
      field_simp
      ring
  have hxc : Continuous fun s => x s 0 :=
    continuous_iff_continuousAt.2 fun s => (h11 s).continuousAt
  have h8 : IsLTVForcedSolutionOn (Set.Ici 0) A B (fun _ => ![1]) x := by
    refine ⟨(continuous_pi fun i => ?_).continuousOn, ∅, fun _ _ => by simp,
      fun t _ _ => (hasDerivAt_pi.2 fun i => ?_).hasDerivWithinAt⟩
    · fin_cases i; exact hxc
    · have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      convert h11 t using 1
      change (!![-(2 * t / (t ^ 2 + 1))] *ᵥ x t + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![1]) 0 = _
      simp [dotProduct]
      ring
  have h9 : x 0 = 0 := by
    ext i; fin_cases i; simp [x]
  have h10 : ∀ t : ℝ, 0 ≤ t → ltvZeroStateOutput A B C D 0 (fun _ => ![1]) t = x t := by
    intro t _
    unfold ltvZeroStateOutput
    simp only [D, zero_mulVec, add_zero]
    have e : ∀ τ, ltvImpulseResponse A B C t τ *ᵥ ![1] =
        ((τ ^ 2 + 1) / (t ^ 2 + 1)) • (![1] : Fin 1 → ℝ) := by
      intro τ; ext i; fin_cases i; simp [mulVec, dotProduct, hH00]
    simp_rw [e]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, hpoly]
    ext i; fin_cases i
    simp only [x]
    simp
    field_simp
  have h12 : Tendsto (fun t => x t 0) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hlow t ht
  have hpA : IsPiecewiseContinuousOn (Set.Ici 0) A :=
    isPiecewiseContinuousOn_of_continuousOn (notbibo_continuous_mat1
      (((continuous_const.mul continuous_id).div hden
        fun s => (by positivity : s ^ 2 + 1 ≠ 0)).neg)).continuousOn
  have hpB' : IsPiecewiseContinuousOn (Set.Ici 0) B' :=
    isPiecewiseContinuousOn_of_continuousOn (notbibo_continuous_mat1
      ((continuous_const.mul continuous_id).div hden
        fun s => (by positivity : s ^ 2 + 1 ≠ 0))).continuousOn
  have hc : ∀ M : Matrix (Fin 1) (Fin 1) ℝ, IsPiecewiseContinuousOn (Set.Ici 0) fun _ : ℝ => M :=
    fun M => isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have h13 : ¬ IsUniformlyBIBOStable A B C D := by
    rw [(isUniformlyBIBOStable_iff_kernel_bound A B C D hpA (hc 1) (hc 1) (hc 0)).1]
    rintro ⟨β, d, hβ, -⟩
    exact h7 ⟨β, hβ⟩
  have h14 : ∀ t τ : ℝ, ltvImpulseResponse A B' C t τ = !![2 * τ / (t ^ 2 + 1)] := by
    intro t τ
    unfold ltvImpulseResponse
    rw [hΦ]
    have : τ ^ 2 + 1 ≠ 0 := by positivity
    ext i j; fin_cases i; fin_cases j
    simp [C, B']
    field_simp
  have h15 : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, |ltvImpulseResponse A B' C t τ 0 0|) = (t ^ 2 - t₀ ^ 2) / (t ^ 2 + 1) := by
    intro t₀ t h0 hle
    rw [intervalIntegral.integral_congr (g := fun τ => (t ^ 2 + 1)⁻¹ * (2 * τ)) fun τ hτ => ?_]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id]
      field_simp
    · rw [Set.uIcc_of_le hle] at hτ
      simp only [h14]
      simp only [of_apply, cons_val', cons_val_fin_one]
      rw [abs_of_nonneg (div_nonneg (by linarith [hτ.1]) (by positivity))]
      ring
  have h16 : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t → (t ^ 2 - t₀ ^ 2) / (t ^ 2 + 1) ≤ 1 :=
    fun t₀ t _ _ => by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg t₀]
  have hβ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A B' C t τ)) ≤ 1 := fun t₀ t h0 hle => by
    simp only [notbibo_matNormInf]
    rw [h15 t₀ t h0 hle]
    exact h16 t₀ t h0 hle
  have hd : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ 0 := fun t _ => by
    simp [D, notbibo_matNormInf]
  have hg := (isUniformlyBIBOStable_iff_kernel_bound A B' C D hpA hpB' (hc 1) (hc 0)).2 1 0 hβ hd
  rw [add_zero] at hg
  refine ⟨hΦ, hH, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ⟨1, hg⟩, hg,
    fun t₀ ht₀ => ?_⟩
  have hder : ∀ t : ℝ, HasDerivAt (fun s => 1 - (t₀ ^ 2 + 1) / (s ^ 2 + 1))
      (0 - -(2 * t / (t ^ 2 + 1)) * ((t₀ ^ 2 + 1) / (t ^ 2 + 1))) t := fun t =>
    (hasDerivAt_const t (1 : ℝ)).sub (notbibo_hasDerivAt_div (t₀ ^ 2 + 1) t)
  refine ⟨⟨(continuous_pi fun i => ?_).continuousOn, ∅, fun _ _ => by simp,
    fun t _ _ => (hasDerivAt_pi.2 fun i => ?_).hasDerivWithinAt⟩, ?_, ?_, ?_⟩
  · fin_cases i
    exact continuous_iff_continuousAt.2 fun s => (hder s).continuousAt
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    convert hder t using 1
    · rfl
    change ((!![-(2 * t / (t ^ 2 + 1))] *ᵥ ![1 - (t₀ ^ 2 + 1) / (t ^ 2 + 1)] +
      !![2 * t / (t ^ 2 + 1)] *ᵥ ![1] : Fin 1 → ℝ)) 0 = _
    simp
    field_simp
    ring
  · intro a ha b hb hab
    have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (ht₀.trans ha) hab 2
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith)) 1
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := t₀ ^ 2 + 1)).div_atTop
        (tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop two_ne_zero)))
    simpa using h
  · intro t _
    have : 0 ≤ (t₀ ^ 2 + 1) / (t ^ 2 + 1) := by positivity
    linarith

/-- `l12:pro:uesbibo` If `‖Φ(t, τ)‖_∞ ≤ Me^{-μ(t - τ)}` for `t ≥ τ ≥ 0` (uniform exponential
stability) and `‖B(t)‖_∞ ≤ b`, `‖C(t)‖_∞ ≤ c`, `‖D(t)‖_∞ ≤ d` for all `t`, the system is uniformly
BIBO stable with gain at most `cbM/μ + d`.
DECISION: UES as its transition-matrix bound with `μ > 0`; coefficients piecewise continuous on
`[0, ∞)`; the bounds on `B`, `C`, `D` for `t ≥ 0` (the only times that enter). -/
theorem ues_bibo (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (M μ b c d : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNormInf (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hb : ∀ t : ℝ, 0 ≤ t → matNormInf (B t) ≤ b) (hc : ∀ t : ℝ, 0 ≤ t → matNormInf (C t) ≤ c)
    (hd : ∀ t : ℝ, 0 ≤ t → matNormInf (D t) ≤ d) :
    IsUniformlyBIBOStable A B C D ∧
    IsUniformBIBOGainBound A B C D (fun v => ‖v‖) (fun v => ‖v‖) (c * b * M / μ + d) :=
  LinearSystems.isUniformlyBIBOStable_of_stm_exp_bound A B C D hA hB hC hD M μ b c d hμ hΦ hb hc hd

/-! ### 12.3 BIBO stability of LTI systems -/

/-- `l12:thm:bibo` `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable iff its impulse response is
absolutely integrable, `∫_0^∞ ‖Ce^{At}B‖ dt < ∞`, in any matrix norm; in that case
`‖y‖_∞ ≤ (∫_0^∞ ‖h(t)‖_∞ dt + ‖D‖_∞)‖u‖_∞` for every bounded input.
DECISION: "in any matrix norm" quantifies over every `N` with `IsNorm N`; "`< ∞`" is
integrability of `N(Ce^{At}B)` on `(0, ∞)`; the bound is the gain-bound form, for every input of
the approved `IsBIBOStable`. -/
theorem bibo_lti (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    (∀ N : Matrix (Fin p) (Fin m) ℝ → ℝ, IsNorm N →
      (IsBIBOStable A B C D ↔ IntegrableOn (fun t => N (C * expm A t * B)) (Set.Ioi 0))) ∧
    (IsBIBOStable A B C D →
      IsBIBOGainBound A B C D
        ((∫ t in Set.Ioi 0, matNormInf (C * expm A t * B)) + matNormInf D)) :=
  LinearSystems.isBIBOStable_iff_integrableOn_impulse A B C D

/-- `l12:pro:gain` For `m = p = 1`, `h(t) = Ce^{At}B`, `d = D`, the gain of a BIBO stable LTI system
is `η = ∫_0^∞ |h(t)| dt + |d|`. If `h` does not change sign and `d = 0`, the gain is
`|∫_0^∞ h|`, the absolute value of the limit of the unit step response.
DECISION: "does not change sign" is `h ≥ 0` on `[0, ∞)` or `h ≤ 0` there; the unit step response is
the zero-state output for `u ≡ 1`, and its limit is `∫_0^∞ h`. -/
theorem siso_gain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ) (hs : IsBIBOStable A B C D) :
    let h : ℝ → ℝ := fun t => (C * expm A t * B) 0 0
    IsLeast {η | IsBIBOGainBound A B C D η} ((∫ t in Set.Ioi 0, |h t|) + |D 0 0|) ∧
    (((∀ t : ℝ, 0 ≤ t → 0 ≤ h t) ∨ (∀ t : ℝ, 0 ≤ t → h t ≤ 0)) → D = 0 →
      IsLeast {η | IsBIBOGainBound A B C D η} |∫ t in Set.Ioi 0, h t| ∧
      Tendsto (fun t => forcedOutput A B C D 0 (fun _ => ![1]) t 0) atTop
        (𝓝 (∫ t in Set.Ioi 0, h t))) :=
  LinearSystems.isLeast_bibo_gain_siso A B C D hs

namespace MsdgainEx



/-- Helper (l12:ex:msdgain): `d/dt e^{kt} = ke^{kt}`. -/
theorem msd_hasDerivAt_exp (k t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * t)) t := by
  have := ((hasDerivAt_id' t).const_mul k).exp
  rw [mul_one, mul_comm] at this
  exact this

/-- Helper (l12:ex:msdgain): `e^{At}` for `A = [0 1; -2 -3]`. -/
theorem msd_expm (t : ℝ) :
    expm !![0, 1; -2, -3] t =
      !![2 * Real.exp (-1 * t) - Real.exp (-2 * t), Real.exp (-1 * t) - Real.exp (-2 * t);
        -2 * Real.exp (-1 * t) + 2 * Real.exp (-2 * t),
        -Real.exp (-1 * t) + 2 * Real.exp (-2 * t)] := by
  refine expm_eq_of_hasDerivAt_entries _ (fun t =>
    !![2 * Real.exp (-1 * t) - Real.exp (-2 * t), Real.exp (-1 * t) - Real.exp (-2 * t);
      -2 * Real.exp (-1 * t) + 2 * Real.exp (-2 * t),
      -Real.exp (-1 * t) + 2 * Real.exp (-2 * t)]) ?_ (fun i j s => ?_) t
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · have e1 := msd_hasDerivAt_exp (-1) s
    have e2 := msd_hasDerivAt_exp (-2) s
    fin_cases i <;> fin_cases j
    · convert (e1.const_mul 2).fun_sub e2 using 1
      · funext x; simp
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · convert e1.fun_sub e2 using 1
      · funext x; simp
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · convert (e1.const_mul (-2)).fun_add (e2.const_mul 2) using 1
      · funext x; simp
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · convert e1.fun_neg.fun_add (e2.const_mul 2) using 1
      · funext x; simp
      · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

end MsdgainEx

open MsdgainEx in
/-- `l12:ex:msdgain` The overdamped mass–spring–damper `A = [0 1; -2 -3]`, `B = (0, 1)ᵀ`,
`C = [1 0]`: `h(t) = e^{-t} - e^{-2t} ≥ 0` for `t ≥ 0`, `∫_0^∞ h = 1 - 1/2 = 1/2`; BIBO stable with
gain `1/2`; the constant force `u ≡ F` gives `(F/2)(1 - 2e^{-t} + e^{-2t})`, increasing to `F/2`
(for `F ≥ 0`); the gain is the static gain `1/k`, `k = 2` (`-CA⁻¹B = 1/2`). The velocity output
`C = [0 1]` has impulse response `-e^{-t} + 2e^{-2t}`, which changes sign at `t = ln 2`.
DECISION: `D = 0`; "increasing" is monotone on `[0, ∞)` for `F ≥ 0`; "changes sign at `ln 2`" is
positive on `[0, ln 2)`, zero at `ln 2`, negative after. -/
theorem msdgain_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Cv : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    (∀ t : ℝ, C * expm A t * B = !![Real.exp (-t) - Real.exp (-2 * t)]) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - Real.exp (-2 * t)) ∧
    (∫ t in Set.Ioi 0, (Real.exp (-t) - Real.exp (-2 * t))) = 1 - 1 / 2 ∧
    IsBIBOStable A B C D ∧ IsLeast {η | IsBIBOGainBound A B C D η} (1 / 2) ∧
    (∀ F t : ℝ, 0 ≤ t → forcedOutput A B C D 0 (fun _ => ![F]) t 0 =
      F / 2 * (1 - 2 * Real.exp (-t) + Real.exp (-2 * t))) ∧
    (∀ F : ℝ, 0 ≤ F →
      MonotoneOn (fun t => F / 2 * (1 - 2 * Real.exp (-t) + Real.exp (-2 * t))) (Set.Ici 0)) ∧
    (∀ F : ℝ, Tendsto (fun t => F / 2 * (1 - 2 * Real.exp (-t) + Real.exp (-2 * t))) atTop
      (𝓝 (F / 2))) ∧
    -(C * A⁻¹ * B) = !![1 / 2] ∧
    (∀ t : ℝ, Cv * expm A t * B = !![-Real.exp (-t) + 2 * Real.exp (-2 * t)]) ∧
    (∀ t : ℝ, 0 ≤ t → t < Real.log 2 → 0 < -Real.exp (-t) + 2 * Real.exp (-2 * t)) ∧
    -Real.exp (-Real.log 2) + 2 * Real.exp (-2 * Real.log 2) = 0 ∧
    (∀ t : ℝ, Real.log 2 < t → -Real.exp (-t) + 2 * Real.exp (-2 * t) < 0) := by
  intro A B C D Cv
  have hE : ∀ t, expm A t =
      !![2 * Real.exp (-t) - Real.exp (-2 * t), Real.exp (-t) - Real.exp (-2 * t);
        -2 * Real.exp (-t) + 2 * Real.exp (-2 * t), -Real.exp (-t) + 2 * Real.exp (-2 * t)] :=
    fun t => (msd_expm t).trans (by simp only [neg_one_mul])
  have hsq : ∀ t, Real.exp (-2 * t) = Real.exp (-t) ^ 2 := fun t => by
    rw [sq, ← Real.exp_add]; ring_nf
  have h1 : ∀ t, C * expm A t * B = !![Real.exp (-t) - Real.exp (-2 * t)] := by
    intro t; rw [hE]; ext i j; fin_cases i; fin_cases j
    simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - Real.exp (-2 * t) := fun t ht =>
    sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have hi1 : IntegrableOn (fun t => Real.exp (-t)) (Set.Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0
  have hi2 : IntegrableOn (fun t => Real.exp (-2 * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hint : (∫ t in Set.Ioi 0, (Real.exp (-t) - Real.exp (-2 * t))) = 1 - 1 / 2 := by
    rw [integral_sub hi1 hi2, integral_exp_neg_Ioi_zero,
      integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
    norm_num
  have hhabs : IntegrableOn (fun t => matNormInf (C * expm A t * B)) (Set.Ioi 0) := by
    have e : (fun t => matNormInf (C * expm A t * B)) =
        fun t => |Real.exp (-t) - Real.exp (-2 * t)| := funext fun t => by
      rw [h1]; simp [matNormInf]
    rw [e]
    exact (hi1.sub hi2).abs
  have hs : IsBIBOStable A B C D := (isBIBOStable_iff_integrableOn_matNormInf A B C D).2 hhabs
  have hh0 : ∀ t, (C * expm A t * B) 0 0 = Real.exp (-t) - Real.exp (-2 * t) := fun t => by
    rw [h1]; simp
  have hsiso := isLeast_bibo_gain_siso A B C D hs
  dsimp only at hsiso
  have hleast := (hsiso.2 (Or.inl fun t ht => by rw [hh0]; exact h0 t ht) rfl).1
  have hI : (∫ t in Set.Ioi 0, (C * expm A t * B) 0 0) = 1 / 2 := by
    simp only [hh0]; rw [hint]; norm_num
  rw [hI, abs_of_pos (by norm_num)] at hleast
  -- the step response
  have hfo : ∀ F t : ℝ, 0 ≤ t → forcedOutput A B C D 0 (fun _ => ![F]) t 0 =
      F / 2 * (1 - 2 * Real.exp (-t) + Real.exp (-2 * t)) := by
    intro F t ht
    have hc : Continuous fun τ => (expm A (t - τ) * B) *ᵥ ![F] :=
      (continuous_expm_shift_mul A B t).matrix_mulVec continuous_const
    have hc2 : Continuous fun τ => (C * expm A (t - τ) * B) *ᵥ ![F] :=
      ((continuous_impulse A B C).comp (continuous_const.sub continuous_id)).matrix_mulVec
        continuous_const
    rw [forcedOutput_zero_eq A B C D _ t (hc.intervalIntegrable _ _), Pi.add_apply,
      intervalIntegral_eval (f := fun τ => (C * expm A (t - τ) * B) *ᵥ ![F])
        (fun k => ((continuous_apply k).comp hc2).intervalIntegrable _ _) 0]
    have e : (fun τ => ((C * expm A (t - τ) * B) *ᵥ ![F]) 0) =
        fun τ => F * (Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))) := funext fun τ => by
      rw [h1]; simp [mulVec, dotProduct]; ring
    have hD : (D *ᵥ ![F]) 0 = 0 := by simp [D]
    rw [e, hD, add_zero, intervalIntegral.integral_comp_sub_left
      (fun s => F * (Real.exp (-s) - Real.exp (-2 * s))) t, sub_self, sub_zero]
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
        (fun s => F * (-Real.exp (-s) + Real.exp (-2 * s) / 2))
        (F * (Real.exp (-x) - Real.exp (-2 * x))) x := fun x _ => by
      have e1 := msd_hasDerivAt_exp (-1) x
      have e2 := msd_hasDerivAt_exp (-2) x
      simp only [neg_one_mul] at e1
      exact ((e1.neg.add (e2.div_const 2)).const_mul F).congr_deriv (by ring)
    rw [integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun s => F * (Real.exp (-s) - Real.exp (-2 * s)))
        |>.intervalIntegrable _ _)]
    simp only [neg_zero, mul_zero, Real.exp_zero]
    ring
  have hmono : ∀ F : ℝ, 0 ≤ F →
      MonotoneOn (fun t => F / 2 * (1 - 2 * Real.exp (-t) + Real.exp (-2 * t))) (Set.Ici 0) := by
    intro F hF a ha b _ hab
    simp only [hsq]
    have hx : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    have hx1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Set.mem_Ici.1 ha])
    have hy0 := Real.exp_pos (-b)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  have htend : ∀ F : ℝ, Tendsto (fun t => F / 2 * (1 - 2 * Real.exp (-t) + Real.exp (-2 * t)))
      atTop (𝓝 (F / 2)) := by
    intro F
    have t1 := Real.tendsto_exp_neg_atTop_nhds_zero
    simp only [hsq]
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (t1.const_mul 2)).add (t1.pow 2)
      |>.const_mul (F / 2)
    simpa using this
  have hinv : -(C * A⁻¹ * B) = !![1 / 2] := by
    ext i j; fin_cases i; fin_cases j
    simp [A, B, C, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  have hv : ∀ t, Cv * expm A t * B = !![-Real.exp (-t) + 2 * Real.exp (-2 * t)] := by
    intro t; rw [hE]; ext i j; fin_cases i; fin_cases j
    simp [Cv, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hl2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  refine ⟨h1, h0, hint, hs, hleast, hfo, hmono, htend, hinv, hv, fun t _ ht => ?_, ?_,
    fun t ht => ?_⟩
  · rw [hsq]
    have hx : 1 / 2 < Real.exp (-t) := hl2 ▸ Real.exp_lt_exp.2 (by linarith)
    nlinarith
  · rw [hsq, hl2]; norm_num
  · rw [hsq]
    have hx : Real.exp (-t) < 1 / 2 := hl2 ▸ Real.exp_lt_exp.2 (by linarith)
    have hx0 := Real.exp_pos (-t)
    nlinarith

/-- `l12:cor:hurwitz` If `A` is Hurwitz, that is, if the origin of `ẋ = Ax` is asymptotically
stable, then `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable for every `B`, `C` and `D`.
DECISION: both readings of the hypothesis are stated (`IsHurwitz A`, and asymptotic stability of
the origin of `ẋ = Ax`, approved Ch. 9 notion); every `B`, `C`, `D` of any sizes. -/
theorem hurwitz_bibo (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsHurwitz A → ∀ (m' p' : ℕ) (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) ∧
    (IsAsymptoticallyStable (fun x => A *ᵥ x) Set.univ → ∀ (m' p' : ℕ)
      (B : Matrix (Fin n) (Fin m') ℝ) (C : Matrix (Fin p') (Fin n) ℝ)
      (D : Matrix (Fin p') (Fin m') ℝ), IsBIBOStable A B C D) :=
  LinearSystems.isBIBOStable_of_isHurwitz A

namespace HiddenEx



/-- Helper (l12:ex:hidden): `e^{At}` for `A = [0 1; 2 -1]` is
`eᵗ[2/3 1/3; 2/3 1/3] + e^{-2t}[1/3 -1/3; -2/3 2/3]`. -/
theorem hidden_expm (t : ℝ) :
    expm !![0, 1; 2, -1] t = Real.exp t • !![2 / 3, 1 / 3; 2 / 3, 1 / 3] +
      Real.exp (-2 * t) • !![1 / 3, -1 / 3; -2 / 3, 2 / 3] := by
  set P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2 / 3, 1 / 3; 2 / 3, 1 / 3]
  set P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 3, -1 / 3; -2 / 3, 2 / 3]
  have hA1 : !![0, 1; 2, -1] * P₁ = P₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, Matrix.mul_apply] <;> norm_num
  have hA2 : !![0, 1; 2, -1] * P₂ = (-2 : ℝ) • P₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₂, Matrix.mul_apply] <;> norm_num
  refine expm_eq_of_hasDerivAt_entries _
    (fun s => Real.exp s • P₁ + Real.exp (-2 * s) • P₂) ?_ (fun i j s => ?_) t
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, P₂] <;> norm_num
  · have e2 : HasDerivAt (fun s => Real.exp (-2 * s)) (-2 * Real.exp (-2 * s)) s := by
      have := ((hasDerivAt_id' s).const_mul (-2)).exp
      rw [mul_one, mul_comm] at this
      exact this
    have key := ((Real.hasDerivAt_exp s).mul_const (P₁ i j)).add (e2.mul_const (P₂ i j))
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA1, hA2]
    convert key using 1
    · funext x; simp
    · simp; ring

end HiddenEx

open HiddenEx in
/-- `l12:ex:hidden` `ÿ + ẏ - 2y = u̇ - u` is realized by `A = [0 1; 2 -1]`, `B = (0, 1)ᵀ`,
`C = [-1 1]` (every solution with a differentiable input has `ÿ + ẏ - 2y = u̇ - u`);
`χ_A = λ² + λ - 2 = (λ - 1)(λ + 2)`, eigenvalues `1`, `-2`, `A` not Hurwitz, the origin of `ẋ = Ax`
unstable; eigenvectors `v₁ = (1, 1)ᵀ`, `v₂ = (1, -2)ᵀ`;
`e^{At} = eᵗ[2/3 1/3; 2/3 1/3] + e^{-2t}[1/3 -1/3; -2/3 2/3]`; the zero-input response from a
generic initial state grows like `eᵗ`: for every `x₀` with `w₁ᵀx₀ ≠ 0`,
`e^{-t}e^{At}x₀ → (w₁ᵀx₀)v₁ ≠ 0`; `h(t) = 0·eᵗ + e^{-2t}`;
`∫_0^∞ e^{-2t} dt = 1/2 < ∞`; BIBO stable with gain `1/2`; `w₁ᵀ = (2/3, 1/3)` is a left eigenvector
for `1`, `Cv₁w₁ᵀB = 0`, `Cv₁ = 0`, `w₁ᵀB = 1/3 ≠ 0`.
DECISION: the realization claim for every `C¹` input and every solution of `ẋ = Ax + Bu` on `ℝ`;
"unstable" is `¬ IsLyapunovStable` (approved Ch. 9); "generic" is `w₁ᵀx₀ ≠ 0`.
-/
theorem hidden_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, -1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    (∀ (u u' : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ), (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ ![u t]) t) →
      ∃ y' y'' : ℝ → ℝ, (∀ t, HasDerivAt (fun s => (C *ᵥ x s) 0) (y' t) t) ∧
        (∀ t, HasDerivAt y' (y'' t) t) ∧
        ∀ t, y'' t + y' t - 2 * (C *ᵥ x t) 0 = u' t - u t) ∧
    A.charpoly = Polynomial.X ^ 2 + Polynomial.X - 2 ∧
    A.charpoly = (Polynomial.X - 1) * (Polynomial.X + 2) ∧
    spectrum ℂ (toℂ A) = {1, -2} ∧ ¬ IsHurwitz A ∧
    ¬ IsLyapunovStable (fun x => A *ᵥ x) Set.univ ∧
    A *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] ∧ A *ᵥ ![1, -2] = (-2 : ℝ) • ![1, -2] ∧
    (∀ t : ℝ, expm A t = Real.exp t • !![2 / 3, 1 / 3; 2 / 3, 1 / 3] +
      Real.exp (-2 * t) • !![1 / 3, -1 / 3; -2 / 3, 2 / 3]) ∧
    (∀ x₀ : Fin 2 → ℝ, ![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀ ≠ 0 →
      Tendsto (fun t => Real.exp (-t) • (expm A t *ᵥ x₀)) atTop
        (𝓝 ((![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀) • ![1, 1])) ∧
      (![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀) • ![(1 : ℝ), 1] ≠ 0) ∧
    C * (!![2 / 3, 1 / 3; 2 / 3, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) * B = 0 ∧
    (∀ t : ℝ, C * expm A t * B = !![Real.exp (-2 * t)]) ∧
    (∫ t in Set.Ioi 0, Real.exp (-2 * t)) = 1 / 2 ∧
    IsBIBOStable A B C D ∧ IsLeast {η | IsBIBOGainBound A B C D η} (1 / 2) ∧
    ![(2 : ℝ) / 3, 1 / 3] ᵥ* A = (1 : ℝ) • ![(2 : ℝ) / 3, 1 / 3] ∧
    C * vecMulVec ![1, 1] ![(2 : ℝ) / 3, 1 / 3] * B = 0 ∧
    C *ᵥ ![1, 1] = 0 ∧ ![(2 : ℝ) / 3, 1 / 3] ᵥ* B = ![1 / 3] ∧ (1 / 3 : ℝ) ≠ 0 := by
  intro A B C D
  have hE : ∀ t, expm A t = Real.exp t • !![2 / 3, 1 / 3; 2 / 3, 1 / 3] +
      Real.exp (-2 * t) • !![1 / 3, -1 / 3; -2 / 3, 2 / 3] := hidden_expm
  -- realization
  have hreal : ∀ (u u' : ℝ → ℝ) (x : ℝ → Fin 2 → ℝ), (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ ![u t]) t) →
      ∃ y' y'' : ℝ → ℝ, (∀ t, HasDerivAt (fun s => (C *ᵥ x s) 0) (y' t) t) ∧
        (∀ t, HasDerivAt y' (y'' t) t) ∧
        ∀ t, y'' t + y' t - 2 * (C *ᵥ x t) 0 = u' t - u t := by
    intro u u' x hu hx
    have hx0 : ∀ t, HasDerivAt (fun s => x s 0) (x t 1) t := fun t =>
      (hasDerivAt_pi.1 (hx t) 0).congr_deriv (by simp [A, B, dotProduct])
    have hx1 : ∀ t, HasDerivAt (fun s => x s 1) (2 * x t 0 - x t 1 + u t) t := fun t =>
      (hasDerivAt_pi.1 (hx t) 1).congr_deriv (by simp [A, B, dotProduct]; ring)
    refine ⟨fun t => 2 * x t 0 - 2 * x t 1 + u t,
      fun t => -4 * x t 0 + 4 * x t 1 - 2 * u t + u' t, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · convert (hx0 t).fun_neg.fun_add (hx1 t) using 1
      · funext s; simp [C, mulVec, dotProduct]
      · ring
    · exact ((((hx0 t).const_mul 2).sub ((hx1 t).const_mul 2)).add (hu t)).congr_deriv
        (by ring)
    · simp [C, mulVec, dotProduct]; ring
  have hcp : A.charpoly = Polynomial.X ^ 2 + Polynomial.X - 2 := by
    rw [Matrix.charpoly_fin_two]
    simp [A, Matrix.trace_fin_two, Matrix.det_fin_two, map_ofNat]
    ring
  have hcp2 : A.charpoly = (Polynomial.X - 1) * (Polynomial.X + 2) := by rw [hcp]; ring
  have hspec : spectrum ℂ (toℂ A) = {1, -2} := by
    refine spectrum_eq_pair_of_charpoly ?_
    have hmap : (toℂ A).charpoly = A.charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map A Complex.ofRealHom
    rw [hmap, hcp2]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat, map_neg, map_one, map_ofNat]
    ring
  have hnh : ¬ IsHurwitz A := fun h => by
    have := h 1 (by rw [hspec]; simp)
    norm_num at this
  have hv1 : A *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
    norm_num
  have hv2 : A *ᵥ ![1, -2] = (-2 : ℝ) • ![1, -2] := by
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct]
    norm_num
  -- instability
  have hunst : ¬ IsLyapunovStable (fun x => A *ᵥ x) Set.univ := by
    intro h
    obtain ⟨δ, hδ, hst⟩ := h 1 one_pos
    set c := δ / 4 with hc
    have hc0 : 0 < c := by positivity
    set x : ℝ → Fin 2 → ℝ := fun s => (Real.exp s * c) • ![1, 1]
    have hxx : ∀ s, x s ⬝ᵥ x s = 2 * (Real.exp s * c) ^ 2 := fun s => by
      simp [x, dotProduct]; ring
    have hsol : IsODESolutionOn (fun x => A *ᵥ x) Set.univ (Set.Ici 0) x := fun s _ =>
      ⟨Set.mem_univ _, (((Real.hasDerivAt_exp s).mul_const c).smul_const
        (![1, 1] : Fin 2 → ℝ)).hasDerivWithinAt.congr_deriv
        (by simp only [x]; rw [mulVec_smul, hv1, one_smul])⟩
    have hx0 : √(x 0 ⬝ᵥ x 0) < δ := by
      rw [hxx, Real.exp_zero, one_mul, Real.sqrt_lt' hδ]
      have hcδ : δ = 4 * c := by rw [hc]; ring
      rw [hcδ]
      nlinarith
    have h1 := (hst (x 0) hx0).2 x hsol rfl (1 / c) (by positivity)
    rw [hxx, Real.sqrt_lt' one_pos] at h1
    have he : 1 / c + 1 ≤ Real.exp (1 / c) := Real.add_one_le_exp _
    have : 1 ≤ Real.exp (1 / c) * c := by
      have := mul_le_mul_of_nonneg_right he hc0.le
      rw [add_mul, one_div_mul_cancel hc0.ne'] at this
      linarith
    have := mul_self_le_mul_self zero_le_one this
    nlinarith
  -- asymptotics of the zero-input response
  have hasym : ∀ x₀ : Fin 2 → ℝ, ![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀ ≠ 0 →
      Tendsto (fun t => Real.exp (-t) • (expm A t *ᵥ x₀)) atTop
        (𝓝 ((![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀) • ![1, 1])) ∧
      (![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀) • ![(1 : ℝ), 1] ≠ 0 := by
    intro x₀ hx₀
    refine ⟨?_, smul_ne_zero hx₀ fun h => by simpa using congrFun h 0⟩
    have e : ∀ t, Real.exp (-t) • (expm A t *ᵥ x₀) =
        (![(2 : ℝ) / 3, 1 / 3] ⬝ᵥ x₀) • ![1, 1] +
          Real.exp (-t) ^ 3 • (!![1 / 3, -1 / 3; -2 / 3, 2 / 3] *ᵥ x₀) := fun t => by
      have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-t) * Real.exp (-2 * t) = Real.exp (-t) ^ 3 := by
        rw [pow_succ, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [hE, add_mulVec, smul_mulVec, smul_mulVec, smul_add, smul_smul, smul_smul, h1, h2,
        one_smul]
      congr 1
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
    simp only [e]
    have t3 := (Real.tendsto_exp_neg_atTop_nhds_zero.pow 3).smul_const
      (!![1 / 3, -1 / 3; -2 / 3, 2 / 3] *ᵥ x₀)
    simpa only [zero_pow three_ne_zero, zero_smul, add_zero] using tendsto_const_nhds.add t3
  have hCPB : C * (!![2 / 3, 1 / 3; 2 / 3, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) * B = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [C, B, Matrix.mul_apply]
  have h1 : ∀ t, C * expm A t * B = !![Real.exp (-2 * t)] := by
    intro t; rw [hE]; ext i j; fin_cases i; fin_cases j
    simp [C, B, Matrix.mul_apply]; ring
  have hi2 : IntegrableOn (fun t => Real.exp (-2 * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have hint : (∫ t in Set.Ioi 0, Real.exp (-2 * t)) = 1 / 2 := by
    rw [integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]; norm_num
  have hhabs : IntegrableOn (fun t => matNormInf (C * expm A t * B)) (Set.Ioi 0) := by
    have e : (fun t => matNormInf (C * expm A t * B)) = fun t => Real.exp (-2 * t) :=
      funext fun t => by rw [h1]; simp [matNormInf]
    rw [e]
    exact hi2
  have hs : IsBIBOStable A B C D := (isBIBOStable_iff_integrableOn_matNormInf A B C D).2 hhabs
  have hh0 : ∀ t, (C * expm A t * B) 0 0 = Real.exp (-2 * t) := fun t => by rw [h1]; simp
  have hsiso := isLeast_bibo_gain_siso A B C D hs
  dsimp only at hsiso
  have hleast := (hsiso.2 (Or.inl fun t _ => by rw [hh0]; exact (Real.exp_pos _).le) rfl).1
  have hI : (∫ t in Set.Ioi 0, (C * expm A t * B) 0 0) = 1 / 2 := by
    simp only [hh0]; exact hint
  rw [hI, abs_of_pos (by norm_num)] at hleast
  refine ⟨hreal, hcp, hcp2, hspec, hnh, hunst, hv1, hv2, hE, hasym, hCPB, h1, hint, hs, hleast,
    ?_, ?_, ?_, ?_, by norm_num⟩
  · ext i; fin_cases i <;> simp [A, vecMul, dotProduct] <;> norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [C, B, vecMulVec, Matrix.mul_apply, Fin.sum_univ_two, vecHead, vecTail]
  · ext i; fin_cases i; simp [C, mulVec, dotProduct]
  · ext i; fin_cases i; simp [B, vecMul, dotProduct]

/-- `l12:pro:converse` (part: (i)) With `B = I` and `C = I` (and no feedthrough), `ẋ = Ax + u`,
`y = x` is BIBO stable iff `A` is Hurwitz. -/
theorem converse_full (A : Matrix (Fin n) (Fin n) ℝ) :
    IsBIBOStable A (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 ↔
      IsHurwitz A :=
  LinearSystems.isHurwitz_of_isBIBOStable_minimal A

/-- `l12:pro:converse` (part: (ii)) If `A` has `n` distinct eigenvalues `λᵢ` with eigenvectors `vᵢ`
(the columns of `V`) and left eigenvectors `wᵢᵀ` (the rows of `V⁻¹`), the system is BIBO stable iff
`Re λᵢ < 0` for every `i` with `Cvᵢwᵢᵀ B ≠ 0`.
DECISION: `AV = V diag(λ)` with `V` invertible over `ℂ`, `λ` injective; `C`, `B` enter as
`toℂ C`, `toℂ B`.
The book derives the "only if" half from `l15:cor:bibo`; the Lean proof argues directly
from the modal expansion `h(t) = ∑ e^{λᵢt} Cvᵢwᵢᵀ B`. -/
theorem converse_distinct (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (V : Matrix (Fin n) (Fin n) ℂ) (hV : IsUnit V.det)
    (hAV : toℂ A * V = V * diagonal lam) :
    IsBIBOStable A B C D ↔ ∀ i : Fin n,
      toℂ C * vecMulVec (fun k => V k i) (fun k => V⁻¹ i k) * toℂ B ≠ 0 → (lam i).re < 0 :=
  LinearSystems.isHurwitz_of_isBIBOStable_distinct A B C D lam hlam V hV hAV

/-! ### 12.4 Discrete-time systems -/

/-- `l12:thm:dtbibo` (part: time-varying) The discrete-time system is uniformly BIBO stable iff
there are `β`, `d` with `∑_{τ=t₀}^{t-1} ‖H(t, τ)‖_∞ ≤ β` for all `t > t₀ ≥ 0` and `‖D(t)‖_∞ ≤ d`.
DECISION: integer times; the bound on `D(t)` for `t ≥ 0` (as l12:thm:biboltv). -/
theorem dt_bibo_ltv (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℤ → Matrix (Fin p) (Fin n) ℝ) (D : ℤ → Matrix (Fin p) (Fin m) ℝ) :
    IsUniformlyBIBOStableDT A B C D ↔ ∃ β d : ℝ,
      (∀ t₀ t : ℤ, 0 ≤ t₀ → t₀ < t →
        ∑ τ ∈ Finset.Ico t₀ t, matNormInf (dtImpulseResponse A B C t τ) ≤ β) ∧
      ∀ t : ℤ, 0 ≤ t → matNormInf (D t) ≤ d :=
  LinearSystems.isUniformlyBIBOStableDT_iff_kernel_bound A B C D

/-- `l12:thm:dtbibo` (part: LTI) For `x(t + 1) = Ax(t) + Bu(t)`, `y = Cx + Du` the criterion is
`∑_{k ≥ 0} ‖CA^kB‖ < ∞`, which holds in particular whenever every eigenvalue of `A` lies in
the open unit disk.
DECISION: `‖·‖` is any fixed norm on `p × m` matrices (`∀ N, IsNorm N`, as in `bibo_lti`). DECISION:
the LTI system is the time-varying one with constant
coefficients; "`< ∞`" is `Summable`; the unit-disk condition is `IsSchur A` (approved). -/
theorem dt_bibo_lti (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    ∀ N : Matrix (Fin p) (Fin m) ℝ → ℝ, IsNorm N →
      (IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => D) ↔
        Summable (fun k : ℕ => N (C * A ^ k * B))) ∧
      (IsSchur A → Summable (fun k : ℕ => N (C * A ^ k * B))) :=
  LinearSystems.isUniformlyBIBOStableDT_const_iff A B C D

namespace DtgainEx


/-- Helper (l12:ex:dtgain): the zero-state sum `z(t) = ∑_{τ=t₀}^{t-1} A^{t-τ-1}Bu(τ)` of a
constant system. -/
noncomputable def zsum {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (t : ℤ) : Fin n → ℝ :=
  ∑ τ ∈ Finset.Ico t₀ t, dtSTM (fun _ => A) t (τ + 1) *ᵥ (B *ᵥ u τ)

/-- Helper (l12:ex:dtgain): `z(t₀) = 0`. -/
lemma zsum_self {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t₀ : ℤ) (u : ℤ → Fin m → ℝ) : zsum A B t₀ u t₀ = 0 := by
  simp [zsum]

/-- Helper (l12:ex:dtgain): `z(t + 1) = Az(t) + Bu(t)`. -/
lemma zs_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℤ)
    (u : ℤ → Fin m → ℝ) (t : ℤ) (ht : t₀ ≤ t) :
    zsum A B t₀ u (t + 1) = A *ᵥ zsum A B t₀ u t + B *ᵥ u t := by
  unfold zsum
  have hI : Finset.Ico t₀ (t + 1) = insert t (Finset.Ico t₀ t) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp), dtSTM_self, one_mulVec, Matrix.mulVec_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have h : τ + 1 ≤ t := by simp only [Finset.mem_Ico] at hτ; omega
  simp only [dtSTM_succ _ h, ← mulVec_mulVec]

/-- Helper (l12:ex:dtgain): the zero-state output of a constant system with `D = 0`. -/
lemma zso_eq {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (t : ℤ) :
    dtZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) t₀ u t =
      C *ᵥ zsum A B t₀ u t := by
  unfold dtZeroStateOutput dtImpulseResponse zsum
  simp [Matrix.mulVec_sum, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (l12:ex:dtgain): `[a]^k = [a^k]`. -/
lemma pow_fin_one (a : ℝ) (k : ℕ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) ^ k = !![a ^ k] := by
  induction k with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, pow_succ]

/-- Helper (l12:ex:dtgain): the powers of the cascade matrix. -/
lemma pow_cascade (k : ℕ) :
    (!![1 / 2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ k =
      !![(1 / 2 : ℝ) ^ k, 2 * (k : ℝ) * (1 / 2) ^ k; 0, (1 / 2) ^ k] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    ring

/-- Helper (l12:ex:dtgain): `2^{-t} = (1/2)^t`. -/
lemma zpow_neg_nat (t : ℕ) : (2 : ℝ) ^ (-(t : ℤ)) = (1 / 2) ^ t := by
  rw [_root_.zpow_neg, zpow_natCast, _root_.one_div_pow, one_div]

/-- Helper (l12:ex:dtgain): `2^{1-k} = 2(1/2)^k`. -/
lemma zpow_one_sub_nat (k : ℕ) : (2 : ℝ) ^ (1 - (k : ℤ)) = 2 * (1 / 2) ^ k := by
  rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, _root_.one_div_pow]
  ring

/-- Helper (l12:ex:dtgain): a bound in the sup norm on `Fin 1`. -/
lemma norm_fin_one_le {v : Fin 1 → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : |v 0| ≤ r) : ‖v‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun i => by fin_cases i; simpa using h

/-- Helper (l12:ex:dtgain): one step of the first-order filter. -/
lemma rec1 (z u : Fin 1 → ℝ) :
    ((!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z + (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u) 0 =
      1 / 2 * z 0 + u 0 := by
  simp [dotProduct]

/-- Helper (l12:ex:dtgain): one step of the cascade, first entry. -/
lemma rec2a (z : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    ((!![1 / 2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z +
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ u) 0 = 1 / 2 * z 0 + z 1 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Helper (l12:ex:dtgain): one step of the cascade, second entry. -/
lemma rec2b (z : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    ((!![1 / 2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ z +
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ u) 1 = 1 / 2 * z 1 + u 0 := by
  simp [dotProduct, Fin.sum_univ_two]

/-- Helper (l12:ex:dtgain): the output entry of the cascade. -/
lemma out2 (z : Fin 2 → ℝ) : ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ z) 0 = z 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Helper (l12:ex:dtgain): `|u(t)₀| ≤ ‖u(t)‖`. -/
lemma abs_le_of_norm {u : Fin 1 → ℝ} {M : ℝ} (h : ‖u‖ ≤ M) : |u 0| ≤ M := by
  have := (norm_le_pi_norm u 0).trans h; rwa [Real.norm_eq_abs] at this

set_option linter.flexible false in
/-- Helper (l12:ex:dtgain): the gain of the first-order filter is `2`. -/
lemma gain_first :
    IsLeast {η | IsUniformBIBOGainBoundDT (fun _ => (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => 0) η} 2 := by
  constructor
  · intro t₀ _ u M hu t ht
    have hM : 0 ≤ M := (norm_nonneg _).trans (hu t₀ le_rfl)
    have hz : ∀ t, t₀ ≤ t → |zsum !![1 / 2] 1 t₀ u t 0| ≤ 2 * M := by
      refine int_induction_from (by rw [zsum_self]; simp; positivity) fun t ht ih => ?_
      rw [zs_succ _ _ _ _ _ ht, rec1]
      have hut := abs_le_of_norm (hu t ht)
      calc _ ≤ |1 / 2 * zsum !![1 / 2] 1 t₀ u t 0| + |u t 0| := abs_add_le _ _
        _ ≤ 2 * M := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    rw [zso_eq, one_mulVec]
    exact norm_fin_one_le (by positivity) (hz t ht)
  · intro η hη
    have hu : ∀ t : ℤ, 0 ≤ t → ‖(fun _ : ℤ => (![1] : Fin 1 → ℝ)) t‖ ≤ 1 := fun _ _ =>
      norm_fin_one_le zero_le_one (by simp)
    have hz : ∀ t : ℤ, 0 ≤ t → zsum !![1 / 2] 1 0 (fun _ => ![1]) t 0 =
        2 - 2 * (1 / 2) ^ t.toNat := by
      refine int_induction_from (by rw [zsum_self]; simp) fun t ht ih => ?_
      rw [zs_succ _ _ _ _ _ ht, rec1, ih, show (t + 1).toNat = t.toNat + 1 by omega]
      simp only [Matrix.cons_val_zero]
      ring
    have hle : ∀ N : ℕ, 2 - 2 * (1 / 2 : ℝ) ^ N ≤ η := fun N => by
      have h := hη 0 le_rfl _ 1 hu N (by positivity)
      rw [zso_eq, mul_one, one_mulVec] at h
      have h2 := abs_le_of_norm h
      rw [hz N (by positivity), Int.toNat_natCast] at h2
      exact (le_abs_self _).trans h2
    have hlim : Tendsto (fun N : ℕ => 2 - 2 * (1 / 2 : ℝ) ^ N) atTop (𝓝 2) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2).const_sub 2
    exact le_of_tendsto' hlim hle

/-- Helper (l12:ex:dtgain): the gain of the cascade is `4`. -/
lemma gain_cascade :
    IsLeast {η | IsUniformBIBOGainBoundDT
      (fun _ => (!![1 / 2, 1; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ))
      (fun _ => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) (fun _ => 0) η} (2 ^ 2) := by
  constructor
  · intro t₀ _ u M hu t ht
    have hM : 0 ≤ M := (norm_nonneg _).trans (hu t₀ le_rfl)
    have hz : ∀ t, t₀ ≤ t → |zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] t₀ u t 0| ≤ 4 * M ∧
        |zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] t₀ u t 1| ≤ 2 * M := by
      refine int_induction_from (by
          rw [zsum_self]; simp only [Pi.zero_apply, abs_zero]
          exact ⟨by positivity, by positivity⟩)
        fun t ht ih => ?_
      rw [zs_succ _ _ _ _ _ ht, rec2a, rec2b]
      have hut := abs_le_of_norm (hu t ht)
      obtain ⟨h0, h1⟩ := ih
      have hh : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
      constructor
      · calc _ ≤ |1 / 2 * zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] t₀ u t 0| +
              |zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] t₀ u t 1| := abs_add_le _ _
          _ ≤ 4 * M := by rw [abs_mul, hh]; linarith
      · calc _ ≤ |1 / 2 * zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] t₀ u t 1| + |u t 0| :=
              abs_add_le _ _
          _ ≤ 2 * M := by rw [abs_mul, hh]; linarith
    rw [zso_eq]
    refine norm_fin_one_le (by positivity) ?_
    rw [out2]
    have := (hz t ht).1
    norm_num
    exact this
  · intro η hη
    have hu : ∀ t : ℤ, 0 ≤ t → ‖(fun _ : ℤ => (![1] : Fin 1 → ℝ)) t‖ ≤ 1 := fun _ _ =>
      norm_fin_one_le zero_le_one (by simp)
    have hz : ∀ t : ℤ, 0 ≤ t →
        zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] 0 (fun _ => ![1]) t 0 =
          4 - 4 * ((t.toNat : ℝ) + 1) * (1 / 2) ^ t.toNat ∧
        zsum !![1 / 2, 1; 0, 1 / 2] !![0; 1] 0 (fun _ => ![1]) t 1 =
          2 - 2 * (1 / 2) ^ t.toNat := by
      refine int_induction_from (by rw [zsum_self]; norm_num) fun t ht ih => ?_
      rw [zs_succ _ _ _ _ _ ht, rec2a, rec2b, ih.1, ih.2,
        show (t + 1).toNat = t.toNat + 1 by omega]
      simp only [Matrix.cons_val_zero]
      push_cast
      constructor <;> ring
    have hle : ∀ N : ℕ, 4 - 4 * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N ≤ η := fun N => by
      have h := hη 0 le_rfl _ 1 hu N (by positivity)
      rw [zso_eq, mul_one] at h
      have h2 := abs_le_of_norm h
      rw [out2, (hz N (by positivity)).1, Int.toNat_natCast] at h2
      exact (le_abs_self _).trans h2
    have hlim : Tendsto (fun N : ℕ => 4 - 4 * ((N : ℝ) + 1) * (1 / 2 : ℝ) ^ N) atTop (𝓝 4) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
        (by norm_num : |(1 / 2 : ℝ)| < 1)
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      have := ((h1.add h0).const_mul 4).const_sub 4
      simp only [pow_one, add_zero, mul_zero, sub_zero] at this
      refine this.congr fun N => ?_
      ring
    have := le_of_tendsto' hlim hle
    norm_num
    exact this

end DtgainEx

open DtgainEx in
/-- `l12:ex:dtgain` `x(t + 1) = x(t)/2 + u(t)`, `y = x`: `h(k) = (1/2)^k ≥ 0`, `∑ (1/2)^k = 2`; BIBO
stable with gain `2`, attained by `u ≡ 1`, whose zero-state response `x(t) = 2(1 - 2^{-t})` rises
to `2`. The cascade `A = [1/2 1; 0 1/2]`, `B = (0, 1)ᵀ`, `C = [1 0]` has `h(k) = k2^{1-k} ≥ 0`,
`∑ k2^{1-k} = 4 = 2·2`; the double eigenvalue `1/2` is harmless (Schur, BIBO stable), and the gain
is `4`, the square of the single filter's.
DECISION: `D = 0`; gains are least uniform gain bounds of the constant-coefficient system; "rises"
is monotone. -/
theorem dtgain_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 0, 1 / 2]
    let B₂ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C₂ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    (∀ k : ℕ, C * A ^ k * B = !![(1 / 2 : ℝ) ^ k]) ∧ (∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ k) ∧
    HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k) 2 ∧
    IsUniformlyBIBOStableDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) ∧
    IsLeast {η | IsUniformBIBOGainBoundDT (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) η} 2 ∧
    (∀ t : ℕ, dtState A B 0 (fun _ => ![1]) t = ![2 * (1 - (2 : ℝ) ^ (-(t : ℤ)))]) ∧
    Monotone (fun t : ℕ => 2 * (1 - (2 : ℝ) ^ (-(t : ℤ)))) ∧
    Tendsto (fun t : ℕ => 2 * (1 - (2 : ℝ) ^ (-(t : ℤ)))) atTop (𝓝 2) ∧
    (∀ k : ℕ, C₂ * A₂ ^ k * B₂ = !![(k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))]) ∧
    (∀ k : ℕ, 0 ≤ (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) ∧
    HasSum (fun k : ℕ => (k : ℝ) * (2 : ℝ) ^ (1 - (k : ℤ))) 4 ∧ (4 : ℝ) = 2 * 2 ∧
    A₂.charpoly = (Polynomial.X - Polynomial.C (1 / 2 : ℝ)) ^ 2 ∧ IsSchur A₂ ∧
    IsUniformlyBIBOStableDT (fun _ => A₂) (fun _ => B₂) (fun _ => C₂) (fun _ => 0) ∧
    IsLeast {η | IsUniformBIBOGainBoundDT (fun _ => A₂) (fun _ => B₂) (fun _ => C₂) (fun _ => 0) η}
      (2 ^ 2) := by
  intro A B C A₂ B₂ C₂
  have hg1 := gain_first
  have hg2 := gain_cascade
  have hstate : ∀ t : ℕ,
      dtState (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      0 (fun _ => ![1]) t = ![2 * (1 - (2 : ℝ) ^ (-(t : ℤ)))] := by
    intro t
    induction t with
    | zero => ext i; fin_cases i; simp [dtState]
    | succ t ih =>
      rw [dtState, ih]
      ext i; fin_cases i
      simp only [zpow_neg_nat]
      simp [pow_succ]
      ring
  refine ⟨fun k => ?_, fun k => by positivity, ?_, ⟨2, hg1.1⟩, hg1, hstate, ?_, ?_, fun k => ?_,
    fun k => by positivity, ?_, by norm_num, ?_, ?_, ⟨_, hg2.1⟩, hg2⟩
  · change (1 : Matrix (Fin 1) (Fin 1) ℝ) * !![1 / 2] ^ k * 1 = _
    rw [pow_fin_one, Matrix.one_mul, Matrix.mul_one]
  · have := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at this ⊢
    exact this
  · simp only [zpow_neg_nat]
    intro a b hab
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hab
    simp only
    linarith
  · simp only [zpow_neg_nat]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_sub 1).const_mul 2
  · change (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * !![1 / 2, 1; 0, 1 / 2] ^ k * !![0; 1] = _
    rw [pow_cascade, zpow_one_sub_nat]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · have h := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have h2 := h.mul_left 2
    simp only [zpow_one_sub_nat]
    convert h2 using 1
    · funext k; ring
    · norm_num
  · rw [charpoly_fin_two_eq_mul A₂ (1 / 2) (1 / 2), sq]
    · rw [Matrix.trace_fin_two]; norm_num [A₂]
    · rw [Matrix.det_fin_two]; simp [A₂]
  · intro μ hμ
    rw [spectrum_toℂ_fin_two A₂ (1 / 2) (1 / 2) (fun μ => by simp [A₂])] at hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hμ
    rw [hμ]
    norm_num

/-! ### 12.5 Input-to-state stability -/

/-- `l12:def:iss` Input-to-state stability (the `IsISS`: constants `M ≥ 1`, `μ > 0`,
`γ ≥ 0` with `‖x(t)‖ ≤ Me^{-μ(t - t₀)}‖x(t₀)‖ + γ‖u‖_∞` for every solution, every `x(t₀)`, every
bounded input, `t ≥ t₀ ≥ 0`; `γ` an ISS gain) and bounded-input, bounded-state (the
`IsBIBS`: `‖x(t)‖ ≤ γ‖u‖_∞` along the zero-state response).
DECISION: Euclidean norms (the book leaves the norm free; the notions do not depend on it). -/
theorem iss_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ) :
    (IsISS A B ↔ ∃ M μ γ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 ≤ γ ∧ ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ U : ℝ, (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) →
        ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x →
          ∀ t, t₀ ≤ t → √(x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) + γ * U) ∧
    (IsBIBS A B ↔ ∃ γ : ℝ, ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ u : ℝ → Fin m → ℝ,
      IsPiecewiseContinuousOn (Set.Ici t₀) u → ∀ U : ℝ, (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) →
        ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = 0 →
          ∀ t, t₀ ≤ t → √(x t ⬝ᵥ x t) ≤ γ * U) :=
  LinearSystems.isISS_spec A B

/-- `l12:thm:iss` (part: (i)–(iii)) For `ẋ = A(t)x + B(t)u` with `‖B(t)‖₂ ≤ b` for `t ≥ 0`:
(i) if `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` (UES), the system is ISS in the `2`-norm with the same `M`, `μ`
and `γ = Mb/μ`; (ii) conversely, ISS implies UES; (iii) if it is ISS in the `2`-norm with gain `γ`
and `‖C(t)‖₂ ≤ c`, `‖D(t)‖₂ ≤ d`, then `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is uniformly BIBO
stable with gain at most `cγ + d`.
DECISION: coefficients piecewise continuous on `[0, ∞)`; UES as its transition-matrix bound with
`μ > 0` (in (ii), in the `2`-norm); "ISS in the `2`-norm with gain `γ`" is `IsISSWith` with
Euclidean norms and some `M ≥ 1`, `μ > 0`; the gain in (iii) is measured in the `2`-norm. -/
theorem iss_ltv (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (b : ℝ) (hb : ∀ t : ℝ, 0 ≤ t → matNorm2 (B t) ≤ b) :
    (∀ M μ : ℝ, 0 < μ →
      (∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) →
      IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ (M * b / μ)) ∧
    (IsISS A B → ∃ M μ : ℝ, 0 < μ ∧
      ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ))) ∧
    (∀ (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (M μ γ c d : ℝ),
      IsPiecewiseContinuousOn (Set.Ici 0) C → IsPiecewiseContinuousOn (Set.Ici 0) D →
      1 ≤ M → 0 < μ → IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ →
      (∀ t : ℝ, 0 ≤ t → matNorm2 (C t) ≤ c) → (∀ t : ℝ, 0 ≤ t → matNorm2 (D t) ≤ d) →
      IsUniformlyBIBOStable A B C D ∧
      IsUniformBIBOGainBound A B C D (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) (c * γ + d)) :=
  LinearSystems.isISSWith_of_stm_exp_bound A B hA hB b hb

/-- `l12:thm:iss` (part: LTI) In particular, for `ẋ = Ax + Bu`: `A` is Hurwitz iff the system is
input-to-state stable, and in that case it is bounded-input, bounded-state. -/
theorem iss_lti (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B)) ∧
    (IsHurwitz A → IsBIBS (fun _ => A) (fun _ => B)) :=
  LinearSystems.isISSWith_const_of_expm_bound A B

/-- `l12:cor:ltiiss` For `ẋ = Ax + Bu` the following are equivalent: `A` is Hurwitz; the system is
ISS; the system is ISS for every input matrix `B`. If `A` is Hurwitz with
`‖e^{At}‖₂ ≤ Me^{-μt}`, an ISS gain is `γ = M‖B‖₂/μ`.
DECISION: "every input matrix" ranges over every `B'` with any number of columns; `μ > 0`, the
bound for `t ≥ 0`; "an ISS gain" is: for some `M' ≥ 1`, `μ' > 0`, Euclidean norms. -/
theorem iss_lti_equiv (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsHurwitz A ↔ IsISS (fun _ => A) (fun _ => B)) ∧
    (IsISS (fun _ => A) (fun _ => B) ↔
      ∀ (m' : ℕ) (B' : Matrix (Fin n) (Fin m') ℝ), IsISS (fun _ => A) (fun _ => B')) ∧
    ∀ M μ : ℝ, 0 < μ → IsHurwitz A →
      (∀ t : ℝ, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t)) →
      ∃ M' μ' : ℝ, 1 ≤ M' ∧ 0 < μ' ∧ IsISSWith (fun _ => A) (fun _ => B)
        (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M' μ' (M * matNorm2 B / μ) :=
  LinearSystems.isISS_const_iff_isHurwitz A B

namespace ScalarissEx



/-- Helper (l12:ex:scalariss): the transition matrix of `ẋ = -ax`. -/
lemma scalariss_stm (a t τ : ℝ) :
    stm (fun _ : ℝ => (!![-a] : Matrix (Fin 1) (Fin 1) ℝ)) t τ = !![Real.exp (-a * (t - τ))] := by
  have h := stm_fin_one Set.univ Set.ordConnected_univ (f := fun _ => -a)
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) (Set.mem_univ t)
    (Set.mem_univ τ)
  rw [h, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Helper (l12:ex:scalariss): the Euclidean norm on `ℝ¹`. -/
lemma sqrt_fin_one (v : Fin 1 → ℝ) : √(v ⬝ᵥ v) = |v 0| := by
  simp [dotProduct, Real.sqrt_mul_self_eq_abs]

/-- Helper (l12:ex:scalariss): a vector in `ℝ¹`. -/
lemma vec_fin_one (v : Fin 1 → ℝ) : v = ![v 0] := by
  ext i; fin_cases i; rfl

/-- Helper (l12:ex:scalariss): a differentiable scalar function with `f' = -af + u` solves
`ẋ = -ax + u` on every set. -/
lemma forced_of_deriv {a : ℝ} {f f' : ℝ → ℝ} (u : ℝ → Fin 1 → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (heq : ∀ t, f' t = -a * f t + u t 0) (I : Set ℝ) :
    IsLTVForcedSolutionOn I (fun _ => (!![-a] : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) u (fun t => ![f t]) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  refine ⟨(continuous_pi fun i => by fin_cases i; simpa using hc).continuousOn, ∅, by simp,
    fun t _ _ => (hasDerivAt_pi.2 fun i => ?_).hasDerivWithinAt⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  convert hf t using 1
  all_goals first
    | rfl
    | (rw [heq]; simp only [Matrix.cons_mulVec, Matrix.one_mulVec]; simp)

/-- Helper (l12:ex:scalariss): `e^{-a(t - t₀)} → 0` for `a > 0`. -/
lemma tendsto_exp_neg (a t₀ : ℝ) (ha : 0 < a) :
    Tendsto (fun t => Real.exp (-a * (t - t₀))) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t - t₀) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  exact Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (by linarith))

end ScalarissEx

open ScalarissEx in
/-- `l12:ex:scalariss` For `ẋ = -ax + u`, `a > 0`: the solution from `x(t₀) = x₀` is
`x(t) = e^{-a(t - t₀)}x₀ + ∫_{t₀}^t e^{-a(t - τ)}u(τ) dτ`, so
`|x(t)| ≤ e^{-a(t - t₀)}|x₀| + ((1 - e^{-a(t - t₀)})/a)‖u‖_∞`, and the system is ISS with `M = 1`,
`μ = a`, `γ = 1/a`; the gain is exact: `u ≡ 1` from `x₀ = 0` gives `x(t) = (1 - e^{-a(t - t₀)})/a →
1/a`. For `a < 0` the solution from `0` under `u ≡ 1` is `(e^{|a|(t - t₀)} - 1)/|a|`, unbounded: no
gain exists.
DECISION: "the gain is exact" is: `1/a` is the least ISS gain (over all `M ≥ 1`, `μ > 0`); "no gain
exists" is `¬ IsISS`. -/
theorem scalariss_example (a : ℝ) :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![-a]
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    (0 < a →
      (∀ (t₀ x₀ : ℝ) (u x : ℝ → Fin 1 → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
        IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = ![x₀] → ∀ t, t₀ ≤ t →
          x t 0 = Real.exp (-a * (t - t₀)) * x₀ + ∫ τ in t₀..t, Real.exp (-a * (t - τ)) * u τ 0) ∧
      (∀ (t₀ x₀ U : ℝ) (u x : ℝ → Fin 1 → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
        IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = ![x₀] →
        (∀ t, t₀ ≤ t → |u t 0| ≤ U) → ∀ t, t₀ ≤ t →
          |x t 0| ≤ Real.exp (-a * (t - t₀)) * |x₀| + (1 - Real.exp (-a * (t - t₀))) / a * U) ∧
      IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) 1 a (1 / a) ∧
      (∀ t₀ : ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B (fun _ => ![1])
          (fun t => ![(1 - Real.exp (-a * (t - t₀))) / a]) ∧
        Tendsto (fun t => (1 - Real.exp (-a * (t - t₀))) / a) atTop (𝓝 (1 / a))) ∧
      IsLeast {γ | ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧
        IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ} (1 / a)) ∧
    (a < 0 →
      (∀ t₀ : ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B (fun _ => ![1])
          (fun t => ![(Real.exp (|a| * (t - t₀)) - 1) / |a|]) ∧
        Tendsto (fun t => (Real.exp (|a| * (t - t₀)) - 1) / |a|) atTop atTop) ∧
      ¬ IsISS A B) := by
  intro A B
  have part1 : 0 < a → ∀ (t₀ x₀ : ℝ) (u x : ℝ → Fin 1 → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = ![x₀] → ∀ t, t₀ ≤ t →
        x t 0 = Real.exp (-a * (t - t₀)) * x₀ + ∫ τ in t₀..t, Real.exp (-a * (t - τ)) * u τ 0 := by
    intro _ t₀ x₀ u x hu hx hx0 t ht
    have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici A B u
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) hu t₀ Set.self_mem_Ici ![x₀]
    dsimp only at hvc
    rw [hvc.2 x (by rwa [Set.inter_self]) hx0 t ht ht]
    have hint : ∀ τ, stm A t τ *ᵥ (B τ *ᵥ u τ) = ![Real.exp (-a * (t - τ)) * u τ 0] := fun τ => by
      rw [scalariss_stm, one_mulVec]; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    simp_rw [hint]
    have hg : IntervalIntegrable (fun τ => Real.exp (-a * (t - τ)) * u τ 0) volume t₀ t :=
      ((hu.comp (continuous_apply 0)).intervalIntegrable
        (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).continuousOn_mul
        (by fun_prop)
    rw [Pi.add_apply, intervalIntegral_eval (f := fun τ => ![Real.exp (-a * (t - τ)) * u τ 0])
      (fun i => by fin_cases i; simpa using hg) 0, scalariss_stm]
    simp [Matrix.mulVec, dotProduct]
  have part2 : 0 < a → ∀ (t₀ x₀ U : ℝ) (u x : ℝ → Fin 1 → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) A B u x → x t₀ = ![x₀] →
      (∀ t, t₀ ≤ t → |u t 0| ≤ U) → ∀ t, t₀ ≤ t →
        |x t 0| ≤ Real.exp (-a * (t - t₀)) * |x₀| + (1 - Real.exp (-a * (t - t₀))) / a * U := by
    intro ha t₀ x₀ U u x hu hx hx0 hU t ht
    rw [part1 ha t₀ x₀ u x hu hx hx0 t ht]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    · have hF : ∀ τ, HasDerivAt (fun τ => Real.exp (-a * (t - τ)) / a * U)
          (Real.exp (-a * (t - τ)) * U) τ := fun τ => by
        have h1 : HasDerivAt (fun τ => -a * (t - τ)) a τ := by
          simpa using ((hasDerivAt_id τ).const_sub t).const_mul (-a)
        convert (h1.exp.div_const a).mul_const U using 1
        field_simp
      have hcont : Continuous fun τ => Real.exp (-a * (t - τ)) * U := by fun_prop
      have h2 := intervalIntegral.norm_integral_le_of_norm_le ht
        (f := fun τ => Real.exp (-a * (t - τ)) * u τ 0)
        (Filter.Eventually.of_forall fun τ hτ => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hU τ hτ.1.le) (Real.exp_pos _).le)
        (hcont.intervalIntegrable (μ := volume) _ _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ)
        (hcont.intervalIntegrable _ _), Real.norm_eq_abs] at h2
      refine h2.trans (le_of_eq ?_)
      simp only [sub_self, mul_zero, Real.exp_zero]
      ring
  have part3 : 0 < a → IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) 1 a (1 / a) := by
    intro ha t₀ _ u hu U hU x hx t ht
    simp only [sqrt_fin_one] at hU ⊢
    have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU t₀ le_rfl)
    have h := part2 ha t₀ (x t₀ 0) U u x hu hx (vec_fin_one _) hU t ht
    have he : 0 ≤ Real.exp (-a * (t - t₀)) / a * U := by positivity
    have : (1 - Real.exp (-a * (t - t₀))) / a * U =
        1 / a * U - Real.exp (-a * (t - t₀)) / a * U := by ring
    rw [this] at h
    linarith
  have part4 : 0 < a → ∀ t₀ : ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B (fun _ => ![1])
        (fun t => ![(1 - Real.exp (-a * (t - t₀))) / a]) ∧
      Tendsto (fun t => (1 - Real.exp (-a * (t - t₀))) / a) atTop (𝓝 (1 / a)) := by
    intro ha t₀
    refine ⟨forced_of_deriv (f' := fun t => Real.exp (-a * (t - t₀))) _ (fun t => ?_)
      (fun t => ?_) _, ?_⟩
    · have h1 : HasDerivAt (fun t => -a * (t - t₀)) (-a) t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-a)
      convert (h1.exp.const_sub 1).div_const a using 1
      field_simp
    · have := ha.ne'
      simp only [Matrix.cons_val_zero]
      field_simp
      ring
    · simpa using ((tendsto_exp_neg a t₀ ha).const_sub 1).div_const a
  have part5 : 0 < a → IsLeast {γ | ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧
      IsISSWith A B (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v)) M μ γ} (1 / a) := by
    intro ha
    refine ⟨⟨1, a, le_rfl, ha, part3 ha⟩, ?_⟩
    rintro γ ⟨M, μ, _, _, hiss⟩
    have hb : ∀ t, 0 ≤ t → (1 - Real.exp (-a * (t - 0))) / a ≤ γ := by
      intro t ht
      have h := hiss 0 le_rfl (fun _ => ![1])
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1
        (fun _ _ => by simp) _ (part4 ha 0).1 t ht
      dsimp only at h
      have hz : √((![(1 - Real.exp (-a * (0 - 0))) / a] : Fin 1 → ℝ) ⬝ᵥ
          ![(1 - Real.exp (-a * (0 - 0))) / a]) = 0 := by simp
      rw [hz, mul_zero, zero_add, mul_one, sqrt_fin_one] at h
      exact (le_abs_self _).trans h
    exact le_of_tendsto (part4 ha 0).2 (eventually_atTop.2 ⟨0, hb⟩)
  have part6 : a < 0 → ∀ t₀ : ℝ, IsLTVForcedSolutionOn (Set.Ici t₀) A B (fun _ => ![1])
        (fun t => ![(Real.exp (|a| * (t - t₀)) - 1) / |a|]) ∧
      Tendsto (fun t => (Real.exp (|a| * (t - t₀)) - 1) / |a|) atTop atTop := by
    intro ha t₀
    have hab : |a| = -a := abs_of_neg ha
    have hpos : 0 < |a| := abs_pos.2 ha.ne
    refine ⟨forced_of_deriv (f' := fun t => Real.exp (|a| * (t - t₀))) _ (fun t => ?_)
      (fun t => ?_) _, ?_⟩
    · have h1 : HasDerivAt (fun t => |a| * (t - t₀)) |a| t := by
        simpa using ((hasDerivAt_id t).sub_const t₀).const_mul |a|
      convert (h1.exp.sub_const 1).div_const |a| using 1
      field_simp
    · have := ha.ne
      simp only [Matrix.cons_val_zero]
      rw [hab]
      field_simp
      ring
    · have h : Tendsto (fun t : ℝ => t - t₀) atTop atTop := tendsto_atTop_add_const_right _ _
        tendsto_id
      have h2 := Real.tendsto_exp_atTop.comp (h.const_mul_atTop hpos)
      exact ((tendsto_atTop_add_const_right _ (-1) h2).congr fun t => by
        simp only [Function.comp_apply]; ring).atTop_div_const hpos
  refine ⟨fun ha => ⟨part1 ha, part2 ha, part3 ha, part4 ha, part5 ha⟩, fun ha => ⟨part6 ha, ?_⟩⟩
  rintro ⟨M, μ, γ, _, _, _, hiss⟩
  have hb : ∀ t, 0 ≤ t → (Real.exp (|a| * (t - 0)) - 1) / |a| ≤ γ := by
    intro t ht
    have h := hiss 0 le_rfl (fun _ => ![1])
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1
      (fun _ _ => by simp) _ (part6 ha 0).1 t ht
    dsimp only at h
    have hz : √((![(Real.exp (|a| * (0 - 0)) - 1) / |a|] : Fin 1 → ℝ) ⬝ᵥ
        ![(Real.exp (|a| * (0 - 0)) - 1) / |a|]) = 0 := by simp
    rw [hz, mul_zero, zero_add, mul_one, sqrt_fin_one] at h
    exact (le_abs_self _).trans h
  obtain ⟨t, h1, h2⟩ := (((part6 ha 0).2.eventually_gt_atTop γ).and (eventually_ge_atTop 0)).exists
  linarith [hb t h2]

/-- `l12:thm:isslyap` Let `A` be Hurwitz, `Q = Qᵀ > 0`, `P > 0` with `AᵀP + PA = -Q`,
`λ_min`, `λ_max` the extreme eigenvalues of `P`, `q = λ_min(Q)`. Along every solution of
`ẋ = Ax + Bu`, `V(x) = xᵀPx` has `V̇ ≤ -q‖x‖₂² + 2‖PB‖₂‖x‖₂‖u‖₂`; with `‖u‖_∞` in the Euclidean
norm and `r = (4‖PB‖₂/q)‖u‖_∞`, `‖x(t)‖₂ ≤ √(λ_max/λ_min) max{e^{-(q/(4λ_max))(t - t₀)}‖x(t₀)‖₂, r}`
for all `t ≥ t₀`; in particular the system is ISS with `M = √(λ_max/λ_min)`, `μ = q/(4λ_max)`,
`γ = √(λ_max/λ_min)·4‖PB‖₂/q`.
DECISION: eigenvalue lists with repetition (approved `conv-lyapunov-equation`); `V̇` is the
derivative of `V(x(t))` within `[t₀, ∞)` at every `t` where `x` has derivative `Ax + Bu(t)`;
`‖u‖_∞` as a bound `U`. -/
theorem iss_lyapunov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (hQ : Q.PosDef) (hP : P.PosDef)
    (hlyap : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamQ i))) :
    let lmin := ⨅ i, lamP i
    let lmax := ⨆ i, lamP i
    let q := ⨅ i, lamQ i
    (∀ (t₀ : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → ∀ t, t₀ ≤ t →
      HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Ici t₀) t →
      ∃ V' : ℝ, HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) V' (Set.Ici t₀) t ∧
        V' ≤ -q * (x t ⬝ᵥ x t) + 2 * matNorm2 (P * B) * √(x t ⬝ᵥ x t) * √(u t ⬝ᵥ u t)) ∧
    (∀ (t₀ U : ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x →
      (∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) → ∀ t, t₀ ≤ t →
        √(x t ⬝ᵥ x t) ≤ √(lmax / lmin) *
          max (Real.exp (-(q / (4 * lmax)) * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀))
            (4 * matNorm2 (P * B) / q * U)) ∧
    IsISSWith (fun _ => A) (fun _ => B) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
      √(lmax / lmin) (q / (4 * lmax)) (√(lmax / lmin) * (4 * matNorm2 (P * B) / q)) :=
  LinearSystems.isISSWith_of_lyapunov_eq A B P Q hA hQ hP hlyap lamP lamQ hlamP hlamQ

namespace RobotissEx




section Copied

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

end Copied

/-- Helper (l11:ex:robust): `2.23606 < √5 < 2.23607`. -/
theorem robust_sqrt5_bounds : 2.23606 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Helper (l12:ex:robotiss): `e^{A_cs}B v = v₀ (h₁(s), h₂(s))`. -/
theorem riss_kernel (s : ℝ) (v : Fin 1 → ℝ) :
    expm !![0, 1; -2, -3] s *ᵥ ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ v) =
      v 0 • ![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] := by
  rw [robot_expm]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Helper (l12:ex:robotiss): a component of a vector interval integral is bounded by the
integral of a bound on that component. -/
theorem riss_abs_integral_apply_le {f : ℝ → Fin 2 → ℝ} {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (i : Fin 2) (hg : IntervalIntegrable g volume a b)
    (h : ∀ τ ∈ Set.Icc a b, |f τ i| ≤ g τ) :
    |(∫ τ in a..b, f τ) i| ≤ ∫ τ in a..b, g τ := by
  have hg0 : 0 ≤ ∫ τ in a..b, g τ :=
    intervalIntegral.integral_nonneg hab fun τ hτ => (abs_nonneg _).trans (h τ hτ)
  by_cases hf : IntervalIntegrable f volume a b
  · have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
      ).intervalIntegral_comp_comm hf
    simp only [ContinuousLinearMap.proj_apply] at e
    rw [← e, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall fun τ hτ => ?_) hg
    rw [Real.norm_eq_abs]
    exact h τ ⟨hτ.1.le, hτ.2⟩
  · rw [intervalIntegral.integral_undef hf]
    simpa using hg0

/-- Helper (l12:ex:robotiss): `h₁` and `h₂` are integrable on `(a, ∞)`. -/
theorem riss_integrableOn (a p q : ℝ) :
    IntegrableOn (fun s => p * Real.exp (-s) + q * Real.exp (-2 * s)) (Set.Ioi a) := by
  have h1 := (exp_neg_integrableOn_Ioi a (b := 1) one_pos).const_mul p
  have h2 := (exp_neg_integrableOn_Ioi a (b := 2) two_pos).const_mul q
  refine IntegrableOn.congr_fun (h1.add h2) (fun s _ => ?_) measurableSet_Ioi
  simp

/-- Helper (l12:ex:robotiss): `e^{-s} → 0` and `e^{-2s} → 0`. -/
theorem riss_tendsto (p q : ℝ) :
    Tendsto (fun s => p * Real.exp (-s) + q * Real.exp (-2 * s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 := (h1.const_mul p).add ((h1.pow 2).const_mul q)
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  refine h2.congr fun s => ?_
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- Helper (l12:ex:robotiss): derivative of `p e^{-s} + q e^{-2s}`. -/
theorem riss_hasDerivAt (p q s : ℝ) :
    HasDerivAt (fun s => p * Real.exp (-s) + q * Real.exp (-2 * s))
      (-p * Real.exp (-s) + -2 * q * Real.exp (-2 * s)) s := by
  have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := by
    simpa using (hasDerivAt_neg s).exp
  have h2 : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * s) * -2) s := by
    simpa using ((hasDerivAt_id s).const_mul (-2)).exp
  convert (h1.const_mul p).add (h2.const_mul q) using 1
  ring

/-- Helper (l12:ex:robotiss): `e^{-ln 2} = 1/2`, `e^{-2 ln 2} = 1/4`. -/
theorem riss_exp_log2 : Real.exp (-Real.log 2) = 1 / 2 ∧ Real.exp (-2 * Real.log 2) = 1 / 4 := by
  have e1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  refine ⟨e1, ?_⟩
  rw [show -2 * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add, e1]
  norm_num

/-- Helper (l12:ex:robotiss): `∫_0^∞ |h₁| = 1/2`. -/
theorem riss_int_h1 :
    (∫ s in Set.Ioi 0, |Real.exp (-s) - Real.exp (-2 * s)|) = 1 / 2 := by
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ), |Real.exp (-s) - Real.exp (-2 * s)| =
      - -1 * Real.exp (-s) + -2 * (1 / 2) * Real.exp (-2 * s) := by
    intro s hs
    have : Real.exp (-2 * s) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [hs.out])
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun s _ => riss_hasDerivAt (-1) (1 / 2) s)
    ((riss_integrableOn 0 1 (-1)).congr_fun (fun s _ => by ring) measurableSet_Ioi)
    (riss_tendsto (-1) (1 / 2))
  rw [this]
  norm_num

/-- Helper (l12:ex:robotiss): `h₂(s) = e^{-s}(2e^{-s} - 1)`. -/
theorem riss_h2_eq (s : ℝ) :
    -Real.exp (-s) + 2 * Real.exp (-2 * s) = Real.exp (-s) * (2 * Real.exp (-s) - 1) := by
  rw [show -2 * s = -s + -s by ring, Real.exp_add]
  ring

/-- Helper (l12:ex:robotiss): the sign of `h₂`. -/
theorem riss_h2_sign (s : ℝ) :
    (s < Real.log 2 → 0 < -Real.exp (-s) + 2 * Real.exp (-2 * s)) ∧
    (Real.log 2 < s → -Real.exp (-s) + 2 * Real.exp (-2 * s) < 0) ∧
    (s ≤ Real.log 2 → 0 ≤ -Real.exp (-s) + 2 * Real.exp (-2 * s)) ∧
    (Real.log 2 ≤ s → -Real.exp (-s) + 2 * Real.exp (-2 * s) ≤ 0) := by
  have e1 := riss_exp_log2.1
  have hp := Real.exp_pos (-s)
  rw [riss_h2_eq]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have : 1 / 2 < Real.exp (-s) := by rw [← e1]; exact Real.exp_lt_exp.2 (by linarith)
    nlinarith
  · have : Real.exp (-s) < 1 / 2 := by rw [← e1]; exact Real.exp_lt_exp.2 (by linarith)
    nlinarith
  · have : 1 / 2 ≤ Real.exp (-s) := by rw [← e1]; exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  · have : Real.exp (-s) ≤ 1 / 2 := by rw [← e1]; exact Real.exp_le_exp.2 (by linarith)
    nlinarith

/-- Helper (l12:ex:robotiss): `∫_0^{ln 2} h₂ = 1/4`. -/
theorem riss_int_h2_a :
    (∫ s in (0)..(Real.log 2), (-Real.exp (-s) + 2 * Real.exp (-2 * s))) = 1 / 4 := by
  have hd : ∀ s ∈ Set.uIcc 0 (Real.log 2), HasDerivAt
      (fun s => 1 * Real.exp (-s) + -1 * Real.exp (-2 * s))
      (-Real.exp (-s) + 2 * Real.exp (-2 * s)) s := fun s _ => by
    convert riss_hasDerivAt 1 (-1) s using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ =>
      -Real.exp (-s) + 2 * Real.exp (-2 * s)).intervalIntegrable _ _)]
  obtain ⟨e1, e2⟩ := riss_exp_log2
  simp only [e1, e2, neg_zero, mul_zero, Real.exp_zero]
  norm_num

/-- Helper (l12:ex:robotiss): `∫_{ln 2}^∞ h₂ = -1/4`. -/
theorem riss_int_h2_b :
    (∫ s in Set.Ioi (Real.log 2), (-Real.exp (-s) + 2 * Real.exp (-2 * s))) = -(1 / 4) := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := Real.log 2)
    (fun s _ => riss_hasDerivAt 1 (-1) s)
    ((riss_integrableOn (Real.log 2) (-1) 2).congr_fun (fun s _ => by ring) measurableSet_Ioi)
    (riss_tendsto 1 (-1))
  have e : (fun s => -1 * Real.exp (-s) + -2 * -1 * Real.exp (-2 * s)) =
      fun s => -Real.exp (-s) + 2 * Real.exp (-2 * s) := by funext s; ring
  rw [e] at this
  rw [this]
  obtain ⟨e1, e2⟩ := riss_exp_log2
  simp only [e1, e2]
  norm_num

/-- Helper (l12:ex:robotiss): `∫_0^∞ |h₂| = 1/4 + 1/4`. -/
theorem riss_int_h2 :
    (∫ s in Set.Ioi 0, |-Real.exp (-s) + 2 * Real.exp (-2 * s)|) = 1 / 4 + 1 / 4 := by
  have hl : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hi : IntegrableOn (fun s => |-Real.exp (-s) + 2 * Real.exp (-2 * s)|) (Set.Ioi 0) :=
    ((riss_integrableOn 0 (-1) 2).congr_fun (fun s _ => by ring) measurableSet_Ioi).abs
  rw [← Set.Ioc_union_Ioi_eq_Ioi hl, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
    (hi.mono_set (Set.Ioi_subset_Ioi hl))]
  congr 1
  · rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => abs_of_nonneg
      ((riss_h2_sign s).2.2.1 hs.2)), ← intervalIntegral.integral_of_le hl, riss_int_h2_a]
  · rw [setIntegral_congr_fun (measurableSet_Ioi (a := Real.log 2)) (fun s hs => abs_of_nonpos
      ((riss_h2_sign s).2.2.2 (le_of_lt hs))), MeasureTheory.integral_neg, riss_int_h2_b]
    norm_num

/-- Helper (l12:ex:robotiss): partial integrals of `|h|` stay below and tend to `1/2`. -/
theorem riss_partial {h : ℝ → ℝ} (_hc : Continuous h) (hi : IntegrableOn h (Set.Ioi 0))
    (hv : (∫ s in Set.Ioi 0, |h s|) = 1 / 2) :
    (∀ T : ℝ, 0 ≤ T → (∫ s in (0)..T, |h s|) ≤ 1 / 2) ∧
    Tendsto (fun T => ∫ s in (0)..T, |h s|) atTop (𝓝 (1 / 2)) := by
  refine ⟨fun T hT => ?_, ?_⟩
  · rw [intervalIntegral.integral_of_le hT, ← hv]
    exact setIntegral_mono_set hi.abs (Eventually.of_forall fun s => abs_nonneg _)
      (Eventually.of_forall fun s hs => Set.Ioc_subset_Ioi_self hs)
  · rw [← hv]
    exact intervalIntegral_tendsto_integral_Ioi 0 hi.abs tendsto_id

/-- Helper (l12:ex:robotiss): the column norm `‖(a, b)ᵀ‖₂ = √(a² + b²)`. -/
theorem riss_matNorm2_col (a b : ℝ) :
    matNorm2 (!![a; b] : Matrix (Fin 2) (Fin 1) ℝ) = √(a ^ 2 + b ^ 2) := by
  have key : ∀ x : Fin 1 → ℝ, √((!![a; b] *ᵥ x) ⬝ᵥ (!![a; b] *ᵥ x)) =
      √(a ^ 2 + b ^ 2) * √(x ⬝ᵥ x) := by
    intro x
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine le_antisymm (Real.iSup_le (fun x => ?_) (Real.sqrt_nonneg _)) ?_
  · rw [key, mul_div_assoc, div_self (sqrt_dotProduct_self_pos x.2).ne', mul_one]
  · have := sqrt_mulVec_le_matNorm2_rect (!![a; b] : Matrix (Fin 2) (Fin 1) ℝ) ![1]
    rw [key] at this
    simpa using this

/-- Helper (l12:ex:robotiss): the sup norm on `ℝ¹` is the absolute value. -/
theorem riss_norm_fin1 (w : Fin 1 → ℝ) : ‖w‖ = |w 0| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_) ?_
  · fin_cases i; simp
  · simpa using norm_le_pi_norm w 0

/-- Helper (l12:ex:robotiss): the zero-state output through the kernel `(h₁, h₂)`. -/
theorem riss_forcedOutput (C : Matrix (Fin 1) (Fin 2) ℝ) (u : ℝ → Fin 1 → ℝ) (t : ℝ) :
    forcedOutput !![0, 1; -2, -3] !![0; 1] C (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 u t =
      C *ᵥ ∫ τ in (0)..t, u τ 0 •
        ![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)),
          -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))] := by
  simp only [forcedOutput, finalState, Matrix.mulVec_zero, zero_add, Matrix.zero_mulVec, add_zero]
  simp_rw [riss_kernel]

set_option linter.flexible false in
/-- Helper (l12:ex:robotiss): components of the kernel integral for a continuous input. -/
theorem riss_eval_cont {u : ℝ → Fin 1 → ℝ} (hu : Continuous u) (i : Fin 2) (κ : ℝ → ℝ)
    (hκ : ∀ s, (![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] :
      Fin 2 → ℝ) i = κ s) (t a b : ℝ) :
    (∫ τ in a..b, u τ 0 •
        (![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)),
          -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))] : Fin 2 → ℝ)) i =
      ∫ τ in a..b, u τ 0 * κ (t - τ) := by
  have hc : Continuous fun τ => u τ 0 •
      (![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)),
        -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))] : Fin 2 → ℝ) := by
    have h0 : Continuous fun τ => u τ 0 := (continuous_apply 0).comp hu
    refine continuous_pi fun j => ?_
    fin_cases j
    · simp only [Pi.smul_apply, smul_eq_mul]; simp; fun_prop
    · simp only [Pi.smul_apply, smul_eq_mul]; simp; fun_prop
  have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
    ).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) a b)
  simp only [ContinuousLinearMap.proj_apply] at e
  rw [← e]
  simp only [Pi.smul_apply, smul_eq_mul, hκ]

/-- Helper (l12:ex:robotiss): the convolution of a bounded input with `|κ|`, `∫_0^∞|κ| ≤ 1/2`. -/
theorem riss_comp_bound (i : Fin 2) (κ : ℝ → ℝ)
    (hκ : ∀ s, (![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] :
      Fin 2 → ℝ) i = κ s) (hκc : Continuous κ)
    (hpart : ∀ T : ℝ, 0 ≤ T → (∫ s in (0)..T, |κ s|) ≤ 1 / 2) {a t : ℝ} (hat : a ≤ t) {U : ℝ}
    (hU0 : 0 ≤ U) (u : ℝ → Fin 1 → ℝ) (hu : ∀ τ ∈ Set.Icc a t, |u τ 0| ≤ U) :
    |(∫ τ in a..t, u τ 0 •
        (![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)),
          -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))] : Fin 2 → ℝ)) i| ≤ U / 2 := by
  have hgc : Continuous fun τ => U * |κ (t - τ)| :=
    continuous_const.mul ((hκc.comp (continuous_const.sub continuous_id)).abs)
  refine (riss_abs_integral_apply_le hat i (hgc.intervalIntegrable _ _) fun τ hτ => ?_).trans ?_
  · rw [Pi.smul_apply, hκ, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hu τ hτ) (abs_nonneg _)
  · rw [intervalIntegral.integral_const_mul]
    have e := intervalIntegral.integral_comp_sub_left (fun s => |κ s|) t (a := a) (b := t)
    simp only [sub_self] at e
    rw [e]
    have := hpart (t - a) (by linarith)
    nlinarith

/-- Helper (l12:ex:robotiss): every forced solution is the free motion plus a part with both
components at most `U/2`. -/
theorem riss_iss_decomp {t₀ : ℝ} (u : ℝ → Fin 1 → ℝ) (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u)
    {U : ℝ} (hU : ∀ t, t₀ ≤ t → √(u t ⬝ᵥ u t) ≤ U) (x : ℝ → Fin 2 → ℝ)
    (hx : IsLTVForcedSolutionOn (Set.Ici t₀)
      (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)) u x) {t : ℝ} (ht : t₀ ≤ t) :
    ∃ z : Fin 2 → ℝ, x t = expm !![0, 1; -2, -3] (t - t₀) *ᵥ x t₀ + z ∧
      |z 0| ≤ U / 2 ∧ |z 1| ≤ U / 2 := by
  have hvc := ltv_variation_of_constants (Set.Ici t₀) Set.ordConnected_Ici
    (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)) u
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) hu t₀ Set.self_mem_Ici (x t₀)
  dsimp only at hvc
  have hxt := hvc.2 x (by rwa [Set.inter_self]) rfl t ht ht
  have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
  have hub : ∀ τ ∈ Set.Icc t₀ t, |u τ 0| ≤ U := fun τ hτ =>
    (Real.abs_le_sqrt (by simp [dotProduct, sq])).trans (hU τ hτ.1)
  have hz : (∫ τ in t₀..t, stm (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ)) t τ *ᵥ
      ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ u τ)) = ∫ τ in t₀..t, u τ 0 •
        (![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)),
          -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))] : Fin 2 → ℝ) := by
    congr 1
    funext τ
    rw [stm_const_eq_expm, riss_kernel]
  have hp1 := (riss_partial (h := fun s => Real.exp (-s) - Real.exp (-2 * s)) (by fun_prop)
    ((riss_integrableOn 0 1 (-1)).congr_fun (fun s _ => by ring) measurableSet_Ioi)
    riss_int_h1).1
  have hp2 := (riss_partial (h := fun s => -Real.exp (-s) + 2 * Real.exp (-2 * s)) (by fun_prop)
    ((riss_integrableOn 0 (-1) 2).congr_fun (fun s _ => by ring) measurableSet_Ioi)
    (by rw [riss_int_h2]; norm_num)).1
  refine ⟨_, by rw [hxt, stm_const_eq_expm], ?_, ?_⟩
  · rw [hz]
    exact riss_comp_bound 0 _ (fun s => rfl) (by fun_prop) hp1 ht hU0 u hub
  · rw [hz]
    exact riss_comp_bound 1 _ (fun s => rfl) (by fun_prop) hp2 ht hU0 u hub

/-- Helper (l12:ex:robotiss): the partial integrals of `|h₁|` and `|h₂|`. -/
theorem riss_partials :
    ((∀ T : ℝ, 0 ≤ T → (∫ s in (0)..T, |Real.exp (-s) - Real.exp (-2 * s)|) ≤ 1 / 2) ∧
      Tendsto (fun T => ∫ s in (0)..T, |Real.exp (-s) - Real.exp (-2 * s)|) atTop (𝓝 (1 / 2))) ∧
    ((∀ T : ℝ, 0 ≤ T → (∫ s in (0)..T, |-Real.exp (-s) + 2 * Real.exp (-2 * s)|) ≤ 1 / 2) ∧
      Tendsto (fun T => ∫ s in (0)..T, |-Real.exp (-s) + 2 * Real.exp (-2 * s)|) atTop
        (𝓝 (1 / 2))) :=
  ⟨riss_partial (h := fun s => Real.exp (-s) - Real.exp (-2 * s)) (by fun_prop)
    ((riss_integrableOn 0 1 (-1)).congr_fun (fun s _ => by ring) measurableSet_Ioi) riss_int_h1,
   riss_partial (h := fun s => -Real.exp (-s) + 2 * Real.exp (-2 * s)) (by fun_prop)
    ((riss_integrableOn 0 (-1) 2).congr_fun (fun s _ => by ring) measurableSet_Ioi)
    (by rw [riss_int_h2]; norm_num)⟩

/-- Helper (l12:ex:robotiss): `1/2` is a BIBO gain bound of the output `y = xᵢ`. -/
theorem riss_bibo_upper (i : Fin 2) (Cm : Matrix (Fin 1) (Fin 2) ℝ)
    (hC : ∀ v : Fin 2 → ℝ, (Cm *ᵥ v) 0 = v i) (κ : ℝ → ℝ)
    (hκ : ∀ s, (![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] :
      Fin 2 → ℝ) i = κ s) (hκc : Continuous κ)
    (hpart : ∀ T : ℝ, 0 ≤ T → (∫ s in (0)..T, |κ s|) ≤ 1 / 2) :
    IsBIBOGainBound !![0, 1; -2, -3] !![0; 1] Cm (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 / 2) := by
  intro u _ M hM t ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  rw [riss_forcedOutput, riss_norm_fin1, hC]
  have := riss_comp_bound i κ hκ hκc hpart ht hM0 u fun τ hτ =>
    (by simpa using norm_le_pi_norm (u τ) 0 : |u τ 0| ≤ ‖u τ‖).trans (hM τ hτ.1)
  linarith

/-- Helper (l12:ex:robotiss): every BIBO gain bound of `y = xᵢ` is at least `∫_0^t|κ| - t/k`
(clamped sign input). -/
theorem riss_bibo_lower (i : Fin 2) (Cm : Matrix (Fin 1) (Fin 2) ℝ)
    (hC : ∀ v : Fin 2 → ℝ, (Cm *ᵥ v) 0 = v i) (κ : ℝ → ℝ)
    (hκ : ∀ s, (![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] :
      Fin 2 → ℝ) i = κ s) (hκc : Continuous κ) (η : ℝ)
    (hη : IsBIBOGainBound !![0, 1; -2, -3] !![0; 1] Cm (0 : Matrix (Fin 1) (Fin 1) ℝ) η)
    (t : ℝ) (ht : 0 ≤ t) (k : ℝ) (hk : 0 < k) :
    (∫ s in (0)..t, |κ s|) - t / k ≤ η := by
  set u : ℝ → Fin 1 → ℝ := fun τ => ![max (-1) (min 1 (k * κ (t - τ)))] with hu_def
  have huc : Continuous u := by
    refine continuous_pi fun j => ?_
    fin_cases j
    simp only [hu_def, Fin.zero_eta, Matrix.cons_val_zero]
    fun_prop
  have h := hη u (fun T => admissible_of_continuous huc T) 1
    (fun τ _ => by rw [riss_norm_fin1]; exact abs_clamp_le _) t ht
  rw [riss_forcedOutput, riss_norm_fin1, hC, mul_one, riss_eval_cont huc i κ hκ] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  have e := intervalIntegral.integral_comp_sub_left
    (fun s => κ s * max (-1) (min 1 (k * κ s))) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at e
  have e2 : (∫ τ in (0)..t, u τ 0 * κ (t - τ)) =
      ∫ τ in (0)..t, κ (t - τ) * max (-1) (min 1 (k * κ (t - τ))) := by
    congr 1; funext τ; simp only [hu_def, Matrix.cons_val_zero]; ring
  rw [e2, e]
  have hint1 : IntervalIntegrable (fun s => |κ s| - 1 / k) volume 0 t :=
    (by fun_prop : Continuous fun s => |κ s| - 1 / k).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s => κ s * max (-1) (min 1 (k * κ s))) volume 0 t :=
    (by fun_prop : Continuous fun s => κ s * max (-1) (min 1 (k * κ s))).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on ht hint1 hint2
    fun s _ => abs_sub_inv_le_mul_clamp hk (κ s)
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun s => |κ s|).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hm
  have : (t - 0) * (1 / k) = t / k := by ring
  linarith

/-- Helper (l12:ex:robotiss): the gain of `y = xᵢ` is `1/2`. -/
theorem riss_bibo_isLeast (i : Fin 2) (Cm : Matrix (Fin 1) (Fin 2) ℝ)
    (hC : ∀ v : Fin 2 → ℝ, (Cm *ᵥ v) 0 = v i) (κ : ℝ → ℝ)
    (hκ : ∀ s, (![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] :
      Fin 2 → ℝ) i = κ s) (hκc : Continuous κ)
    (hpart : (∀ T : ℝ, 0 ≤ T → (∫ s in (0)..T, |κ s|) ≤ 1 / 2) ∧
      Tendsto (fun T => ∫ s in (0)..T, |κ s|) atTop (𝓝 (1 / 2))) :
    IsLeast {η | IsBIBOGainBound !![0, 1; -2, -3] !![0; 1] Cm
      (0 : Matrix (Fin 1) (Fin 1) ℝ) η} (1 / 2) := by
  refine ⟨riss_bibo_upper i Cm hC κ hκ hκc hpart.1, fun η hη => ?_⟩
  have hb : ∀ t : ℝ, 0 ≤ t → (∫ s in (0)..t, |κ s|) ≤ η := by
    intro t ht
    by_contra hlt
    push Not at hlt
    set d := (∫ s in (0)..t, |κ s|) - η
    have hd : 0 < d := by simp only [d]; linarith
    have := riss_bibo_lower i Cm hC κ hκ hκc η hη t ht ((t + 1) * 2 / d) (by positivity)
    have e : t / ((t + 1) * 2 / d) = t * d / ((t + 1) * 2) := by field_simp
    have e2 : t * d / ((t + 1) * 2) < d := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  exact le_of_tendsto hpart.2 ((eventually_ge_atTop (0 : ℝ)).mono hb)

/-- Helper (l12:ex:robotiss): every ISS gain (state norm dominating `|x₀|`) is at least `1/2`. -/
theorem riss_iss_lower (Nx : (Fin 2 → ℝ) → ℝ) (hN0 : Nx 0 = 0) (hN : ∀ v, |v 0| ≤ Nx v) (γ : ℝ)
    (hγ : ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ IsISSWith
      (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)) Nx (fun v => √(v ⬝ᵥ v)) M μ γ) :
    1 / 2 ≤ γ := by
  obtain ⟨M, μ, -, -, h⟩ := hγ
  set u : ℝ → Fin 1 → ℝ := fun _ => ![1] with hu_def
  have huc : Continuous u := continuous_const
  have hvc := ltv_variation_of_constants (Set.Ici 0) Set.ordConnected_Ici
    (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))
    (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)) u
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 0 Set.self_mem_Ici 0
  dsimp only at hvc
  obtain ⟨⟨hsol, h0⟩, -⟩ := hvc
  rw [Set.inter_self] at hsol
  have hb : ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0)..t, |Real.exp (-s) - Real.exp (-2 * s)|) ≤ γ := by
    intro t ht
    have h1 := h 0 le_rfl u (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) 1
      (fun _ _ => by simp [hu_def, dotProduct]) _ hsol t ht
    rw [h0, hN0, mul_zero, zero_add, mul_one] at h1
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans ((hN _).trans h1))
    simp only [Matrix.mulVec_zero, zero_add]
    have hz : (∫ τ in (0)..t, stm (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ)) t τ *ᵥ
        ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ u τ)) = ∫ τ in (0)..t, u τ 0 •
          (![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)),
            -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))] : Fin 2 → ℝ) := by
      congr 1
      funext τ
      rw [stm_const_eq_expm, riss_kernel]
    rw [hz, riss_eval_cont huc 0 (fun s => Real.exp (-s) - Real.exp (-2 * s)) (fun s => rfl)]
    have e := intervalIntegral.integral_comp_sub_left
      (fun s => |Real.exp (-s) - Real.exp (-2 * s)|) t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at e
    rw [← e]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le ht] at hτ
    simp only [hu_def, Matrix.cons_val_zero, one_mul]
    have : Real.exp (-2 * (t - τ)) ≤ Real.exp (-(t - τ)) :=
      Real.exp_le_exp.2 (by linarith [hτ.2])
    rw [abs_of_nonneg (by linarith)]
  exact le_of_tendsto riss_partials.1.2 ((eventually_ge_atTop (0 : ℝ)).mono hb)

end RobotissEx

set_option maxHeartbeats 800000 in
-- The proof checks 32 conjuncts in one declaration; it needs more than the default heartbeats.
open RobotissEx in
/-- `l12:ex:robotiss` The robot's lateral error under curvature, `ẋ = A_cx + Bw`,
`A_c = [0 1; -2 -3]`, `B = (0, 1)ᵀ`. From the transition matrix: `‖e^{A_cs}‖₂ ≤ 2√10 e^{-s}`
(the true decay rate is `1`: no bound `Me^{-μs}` holds with `μ > 1`), `M = 2√10`, `μ = 1`,
`γ = 2√10 ≈ 6.32`. From the Lyapunov function (`Q = I`):
`P_c = [5/4 1/4; 1/4 1/4]`, eigenvalues `(3 ± √5)/4`, `√(λ_max/λ_min) = (3 + √5)/2 ≈ 2.618`,
`P_cB = (1/4, 1/4)ᵀ`, `‖P_cB‖₂ = √2/4`, `r = √2‖w‖_∞`, `γ = ((3 + √5)/2)√2 ≈ 3.70`,
`μ = 1/(4λ_max) = 1/(3 + √5) ≈ 0.19`. Exactly: `e^{A_cs}B = e^{-s}(1, -1)ᵀ + e^{-2s}(-1, 2)ᵀ`,
`h₁ = e^{-s} - e^{-2s}` with `∫|h₁| = 1/2`; `h₂ = -e^{-s} + 2e^{-2s}` changes sign at `ln 2` and
`∫|h₂| = ∫_0^{ln 2} h₂ - ∫_{ln 2}^∞ h₂ = 1/4 + 1/4 = 1/2`; each error component has gain `1/2`;
the exact ISS gain in the `∞`-norm on the state is `1/2`, and in the `2`-norm it lies between `1/2`
and `√2/2 ≈ 0.71`.
DECISION: ISS gains are over all `M ≥ 1`, `μ > 0`, with the Euclidean norm on the scalar input;
"exact ISS gain" is the least one; the per-component gains are LTI gains (`D = 0`); the bound on
`‖e^{A_cs}‖₂` is recalled from l11:ex:robot and restated; "the true decay rate is `1`" is: no
bound with a rate `μ > 1`. -/
theorem robotiss_example :
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Pc : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    let h₂ : ℝ → ℝ := fun s => -Real.exp (-s) + 2 * Real.exp (-2 * s)
    let gains : ((Fin 2 → ℝ) → ℝ) → Set ℝ := fun Nx => {γ | ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧
      IsISSWith (fun _ => Ac) (fun _ => B) Nx (fun v => √(v ⬝ᵥ v)) M μ γ}
    (∀ s : ℝ, 0 ≤ s → matNorm2 (expm Ac s) ≤ 2 * √10 * Real.exp (-s)) ∧
    (∀ M μ : ℝ, 1 < μ → ¬ ∀ s : ℝ, 0 ≤ s → matNorm2 (expm Ac s) ≤ M * Real.exp (-μ * s)) ∧
    matNorm2 B = 1 ∧
    2 * √10 * matNorm2 B / 1 = 2 * √10 ∧ 2 * √10 ∈ gains (fun v => √(v ⬝ᵥ v)) ∧
    |2 * √10 - 6.32| < 0.005 ∧
    Acᵀ * Pc + Pc * Ac = -1 ∧
    Pc.charpoly = (Polynomial.X - Polynomial.C ((3 + √5) / 4)) *
      (Polynomial.X - Polynomial.C ((3 - √5) / 4)) ∧
    √(((3 + √5) / 4) / ((3 - √5) / 4)) = (3 + √5) / 2 ∧ |(3 + √5) / 2 - 2.618| < 0.0005 ∧
    Pc * B = !![1 / 4; 1 / 4] ∧ matNorm2 (Pc * B) = √2 / 4 ∧ 4 * (√2 / 4) / 1 = √2 ∧
    |(3 + √5) / 2 * √2 - 3.70| < 0.005 ∧
    1 / (4 * ((3 + √5) / 4)) = 1 / (3 + √5) ∧ |1 / (3 + √5) - 0.19| < 0.005 ∧
    IsISSWith (fun _ => Ac) (fun _ => B) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
      ((3 + √5) / 2) (1 / (3 + √5)) ((3 + √5) / 2 * √2) ∧
    (∀ s : ℝ, expm Ac s * B = Real.exp (-s) • !![1; -1] + Real.exp (-2 * s) • !![-1; 2]) ∧
    (∫ s in Set.Ioi 0, |Real.exp (-s) - Real.exp (-2 * s)|) = 1 / 2 ∧
    (∀ s : ℝ, 0 ≤ s → s < Real.log 2 → 0 < h₂ s) ∧ h₂ (Real.log 2) = 0 ∧
    (∀ s : ℝ, Real.log 2 < s → h₂ s < 0) ∧
    (∫ s in (0)..(Real.log 2), h₂ s) = 1 / 4 ∧ (∫ s in Set.Ioi (Real.log 2), h₂ s) = -(1 / 4) ∧
    (∫ s in Set.Ioi 0, |h₂ s|) = 1 / 4 + 1 / 4 ∧ (1 / 4 + 1 / 4 : ℝ) = 1 / 2 ∧
    IsLeast {η | IsBIBOGainBound Ac B !![1, 0] (0 : Matrix (Fin 1) (Fin 1) ℝ) η} (1 / 2) ∧
    IsLeast {η | IsBIBOGainBound Ac B !![0, 1] (0 : Matrix (Fin 1) (Fin 1) ℝ) η} (1 / 2) ∧
    IsLeast (gains (fun v => ‖v‖)) (1 / 2) ∧
    (∀ γ ∈ gains (fun v => √(v ⬝ᵥ v)), 1 / 2 ≤ γ) ∧ √2 / 2 ∈ gains (fun v => √(v ⬝ᵥ v)) ∧
    |√2 / 2 - 0.71| < 0.005 := by
  intro Ac B Pc h₂ gains
  have hAc : Ac = !![0, 1; -2, -3] := rfl
  have hBd : B = !![0; 1] := rfl
  set s := √5 with hs
  have h5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨s1, s2⟩ := robust_sqrt5_bounds
  have r1 : (3.1622 : ℝ) < √10 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r2 : √10 < (3.1623 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have q1 : (1.41421 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have q2 : √2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- transition matrix bound
  have hnorm : ∀ σ : ℝ, 0 ≤ σ → matNorm2 (expm Ac σ) ≤ 2 * √10 * Real.exp (-σ) := by
    intro σ hσ
    refine (robot_norm_expm σ).trans ?_
    have : Real.exp (-2 * σ) ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.sqrt_nonneg 10]
  have hno : ∀ M μ : ℝ, 1 < μ →
      ¬ ∀ σ : ℝ, 0 ≤ σ → matNorm2 (expm Ac σ) ≤ M * Real.exp (-μ * σ) := by
    intro M μ hμ h
    have hlow : ∀ σ : ℝ, 0 ≤ σ → Real.exp (-σ) ≤ matNorm2 (expm Ac σ) := by
      intro σ hσ
      have hv := sqrt_mulVec_le_matNorm2 (expm Ac σ) ![1, 0]
      have e1 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by simp [dotProduct]
      rw [e1, Real.sqrt_one, mul_one] at hv
      refine le_trans ?_ hv
      have he : Real.exp (-2 * σ) ≤ Real.exp (-σ) := Real.exp_le_exp.2 (by linarith)
      have e0 : (expm Ac σ *ᵥ ![1, 0]) 0 = 2 * Real.exp (-σ) - Real.exp (-2 * σ) := by
        rw [hAc, robot_expm]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      refine le_trans ?_ (Real.abs_le_sqrt (x := (expm Ac σ *ᵥ ![1, 0]) 0) ?_)
      · rw [e0, abs_of_nonneg (by linarith [Real.exp_pos (-σ)])]; linarith
      · simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [sq_nonneg ((expm Ac σ *ᵥ ![1, 0]) 1)]
    have hμ1 : 0 < μ - 1 := by linarith
    set σ := (|M| + 1) / (μ - 1) with hσ_def
    have hσ : 0 ≤ σ := by positivity
    have h1 := (hlow σ hσ).trans (h σ hσ)
    have e : Real.exp (-σ) = Real.exp (|M| + 1) * Real.exp (-μ * σ) := by
      rw [← Real.exp_add]; congr 1; rw [hσ_def]; field_simp; ring
    rw [e] at h1
    have h2 := le_of_mul_le_mul_right h1 (Real.exp_pos _)
    have h3 := Real.add_one_le_exp (|M| + 1)
    linarith [le_abs_self M]
  have hB1 : matNorm2 B = 1 := by rw [hBd, riss_matNorm2_col]; norm_num
  have hpcA : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => Ac) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hpcB : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => B) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hstm : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t →
      matNorm2 (stm (fun _ => Ac) t τ) ≤ 2 * √10 * Real.exp (-1 * (t - τ)) := fun t τ _ h => by
    rw [stm_const_eq_expm, neg_one_mul]; exact hnorm _ (by linarith)
  have hiss1 := (isISSWith_of_stm_exp_bound (p := 0) (fun _ => Ac) (fun _ => B) hpcA hpcB 1
    (fun _ _ => hB1.le)).1 (2 * √10) 1 one_pos hstm
  rw [show 2 * √10 * 1 / 1 = 2 * √10 by ring] at hiss1
  have hM1 : (1 : ℝ) ≤ 2 * √10 := by linarith
  -- Lyapunov
  have hPQc : Acᵀ * Pc + Pc * Ac = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ac, Pc, Matrix.mul_apply, Fin.sum_univ_two]
  have h8 : Pc.charpoly = (Polynomial.X - Polynomial.C ((3 + s) / 4)) *
      (Polynomial.X - Polynomial.C ((3 - s) / 4)) := by
    refine charpoly_fin_two_eq_X_sub_C_mul_of_trace_det Pc _ _ ?_ ?_
    · norm_num [Pc, Matrix.trace_fin_two]; ring
    · norm_num [Pc, Matrix.det_fin_two]; linear_combination (-1 / 16 : ℝ) * h5
  have hne : (3 - s) / 4 ≠ 0 := by intro h; linarith
  have h9 : √(((3 + s) / 4) / ((3 - s) / 4)) = (3 + s) / 2 := by
    rw [show ((3 + s) / 4) / ((3 - s) / 4) = ((3 + s) / 2) ^ 2 by
      rw [div_eq_iff hne]
      linear_combination ((3 + s) / 16) * h5]
    exact Real.sqrt_sq (by positivity)
  have h11 : Pc * B = !![1 / 4; 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Pc, B, Matrix.mul_apply, Fin.sum_univ_two]
  have h12 : matNorm2 (Pc * B) = √2 / 4 := by
    rw [h11, riss_matNorm2_col,
      show (1 / 4 : ℝ) ^ 2 + (1 / 4) ^ 2 = (√2 / 4) ^ 2 by rw [div_pow √2 4 2, h2sq]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have h13 : 4 * (√2 / 4) / 1 = √2 := by ring
  have h15 : 1 / (4 * ((3 + s) / 4)) = 1 / (3 + s) := by congr 1; ring
  have hHc : IsHurwitz Ac :=
    fam_isHurwitz_of_trace_det Ac (by norm_num [hAc, Matrix.trace_fin_two])
      (by norm_num [hAc, Matrix.det_fin_two])
  have hpdx : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx =>
    Real.sqrt_pos.1 (sqrt_dotProduct_self_pos hx)
  have hPc : Pc.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Pc]
    · have hb := (robotlyap_bounds x).1
      simp only [star_trivial]
      have : 0 < (3 - s) / 4 * (x ⬝ᵥ x) := mul_pos (by linarith) (hpdx x hx)
      linarith
  have hcp : Pc.charpoly = ∏ i, (Polynomial.X -
      Polynomial.C ((![(3 + s) / 4, (3 - s) / 4] : Fin 2 → ℝ) i)) := by
    rw [Fin.prod_univ_two]; exact h8
  have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((![1, 1] : Fin 2 → ℝ) i)) := by
    rw [Fin.prod_univ_two]
    exact charpoly_fin_two_eq_X_sub_C_mul_of_trace_det _ _ _ (by norm_num [Matrix.trace_fin_two])
      (by norm_num [Matrix.det_fin_two])
  obtain ⟨hPs, hPi⟩ := robust_iSup_iInf_fin_two ((3 + s) / 4) ((3 - s) / 4) (by linarith)
  obtain ⟨hQs, hQi⟩ := robust_iSup_iInf_fin_two 1 1 le_rfl
  have h17 : IsISSWith (fun _ => Ac) (fun _ => B) (fun v => √(v ⬝ᵥ v)) (fun v => √(v ⬝ᵥ v))
      ((3 + s) / 2) (1 / (3 + s)) ((3 + s) / 2 * √2) := by
    obtain ⟨-, -, hL⟩ := isISSWith_of_lyapunov_eq Ac B Pc 1 hHc Matrix.PosDef.one hPc hPQc _ _
      hcp hone
    simp only [hPs, hPi, hQi, h9, h12, h13, h15] at hL
    exact hL
  -- kernel facts
  have hp := riss_partials
  have hC1 : ∀ v : Fin 2 → ℝ, ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ v) 0 = v 0 := fun v => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hC2 : ∀ v : Fin 2 → ℝ, ((!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ v) 0 = v 1 := fun v => by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsgn := riss_h2_sign
  obtain ⟨e1, e2⟩ := riss_exp_log2
  -- ISS in the two norms
  have hgainInf : 1 / 2 ∈ gains (fun v => ‖v‖) := by
    refine ⟨2 * √10 * √2, 1, by nlinarith, one_pos, fun t₀ ht₀ u hu U hU x hx t ht => ?_⟩
    obtain ⟨z, hxz, hz0, hz1⟩ := riss_iss_decomp u hu hU x hx ht
    have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
    rw [hxz]
    have hz : ‖z‖ ≤ U / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      fin_cases i
      · simpa [Real.norm_eq_abs] using hz0
      · simpa [Real.norm_eq_abs] using hz1
    have hh : ‖expm !![0, 1; -2, -3] (t - t₀) *ᵥ x t₀‖ ≤
        2 * √10 * √2 * Real.exp (-1 * (t - t₀)) * ‖x t₀‖ := by
      refine (norm_le_sqrt_dotProduct_self _).trans ((sqrt_mulVec_le_matNorm2 _ _).trans ?_)
      have hc := sqrt_dotProduct_self_le_sqrt_card_mul_norm (x t₀)
      simp only [Nat.cast_ofNat] at hc
      have hn := hnorm (t - t₀) (by linarith)
      rw [neg_one_mul]
      calc matNorm2 (expm !![0, 1; -2, -3] (t - t₀)) * √(x t₀ ⬝ᵥ x t₀)
          ≤ (2 * √10 * Real.exp (-(t - t₀))) * (√2 * ‖x t₀‖) :=
            mul_le_mul hn hc (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    calc ‖expm !![0, 1; -2, -3] (t - t₀) *ᵥ x t₀ + z‖
        ≤ ‖expm !![0, 1; -2, -3] (t - t₀) *ᵥ x t₀‖ + ‖z‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hgain2 : √2 / 2 ∈ gains (fun v => √(v ⬝ᵥ v)) := by
    refine ⟨2 * √10, 1, hM1, one_pos, fun t₀ ht₀ u hu U hU x hx t ht => ?_⟩
    obtain ⟨z, hxz, hz0, hz1⟩ := riss_iss_decomp u hu hU x hx ht
    have hU0 : 0 ≤ U := (Real.sqrt_nonneg _).trans (hU t₀ le_rfl)
    rw [hxz]
    have hz : √(z ⬝ᵥ z) ≤ √2 / 2 * U := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ √2 / 2 * U)]
      refine Real.sqrt_le_sqrt ?_
      have a0 : z 0 ^ 2 ≤ (U / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz0 2
      have a1 : z 1 ^ 2 ≤ (U / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
      have : (√2 / 2 * U) ^ 2 = 2 * (U / 2) ^ 2 := by rw [mul_pow, div_pow, h2sq]; ring
      rw [this]
      simp only [dotProduct, Fin.sum_univ_two]
      nlinarith
    have hh : √((expm !![0, 1; -2, -3] (t - t₀) *ᵥ x t₀) ⬝ᵥ
        (expm !![0, 1; -2, -3] (t - t₀) *ᵥ x t₀)) ≤
        2 * √10 * Real.exp (-1 * (t - t₀)) * √(x t₀ ⬝ᵥ x t₀) := by
      rw [neg_one_mul]
      exact (sqrt_mulVec_le_matNorm2 _ _).trans
        (mul_le_mul_of_nonneg_right (hnorm _ (by linarith)) (Real.sqrt_nonneg _))
    exact (sqrt_dotProduct_add_le _ _).trans (by linarith)
  have hbibo1 : IsLeast {η | IsBIBOGainBound Ac B !![1, 0] (0 : Matrix (Fin 1) (Fin 1) ℝ) η}
      (1 / 2) :=
    riss_bibo_isLeast 0 _ hC1 (fun s => Real.exp (-s) - Real.exp (-2 * s)) (fun _ => rfl)
      (by fun_prop) hp.1
  have hbibo2 : IsLeast {η | IsBIBOGainBound Ac B !![0, 1] (0 : Matrix (Fin 1) (Fin 1) ℝ) η}
      (1 / 2) :=
    riss_bibo_isLeast 1 _ hC2 (fun s => -Real.exp (-s) + 2 * Real.exp (-2 * s)) (fun _ => rfl)
      (by fun_prop) hp.2
  refine ⟨hnorm, hno, hB1, by rw [hB1]; ring, ⟨2 * √10, 1, hM1, one_pos, hiss1⟩,
    ?_, hPQc, h8, h9, ?_, h11, h12, h13, ?_, h15, ?_, h17, ?_, riss_int_h1, ?_, ?_, ?_,
    riss_int_h2_a, riss_int_h2_b, riss_int_h2, by norm_num,
    hbibo1, hbibo2,
    ⟨hgainInf, fun γ hγ => riss_iss_lower (fun v => ‖v‖) (by simp) (fun v => by
      simpa using norm_le_pi_norm v 0) γ hγ⟩,
    fun γ hγ => riss_iss_lower (fun v => √(v ⬝ᵥ v)) (by simp) (fun v => Real.abs_le_sqrt (by
      simp only [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (v 1)])) γ hγ,
    hgain2, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · have ha1 : (2.618 : ℝ) < (3 + s) / 2 := by linarith
    have ha2 : (3 + s) / 2 < (2.6181 : ℝ) := by linarith
    have l := mul_lt_mul'' ha1 q1 (by norm_num) (by norm_num)
    have u := mul_lt_mul'' ha2 q2 (by linarith) (Real.sqrt_nonneg _)
    rw [abs_lt]; constructor <;> norm_num at l u ⊢ <;> linarith
  · have h3 : 0 < 3 + s := by linarith
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ h3]; norm_num; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ h3]; norm_num; linarith
  · intro σ
    rw [hAc, hBd, robot_expm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro σ _ hσ; exact (hsgn σ).1 hσ
  · simp only [h₂, e1, e2]; norm_num
  · intro σ hσ; exact (hsgn σ).2.1 hσ
  · rw [abs_lt]; constructor <;> linarith

/-! ### 12.6 The `L₂` gain -/

/-- `l12:def:l2gain` The `L₂` norm `‖u‖_{L₂} = (∫_{t₀}^∞ ‖u(t)‖₂² dt)^{1/2}`; finite-gain `L₂`
stability (`IsFiniteGainL2Stable`: some `γ` has `‖y‖_{L₂} ≤ γ‖u‖_{L₂}` for every `t₀` and every
`L₂` input, zero state); the smallest such `γ` (the `L₂` gain) exists.
DECISION: "every `t₀`" is every `t₀ ≥ 0`, as in l12:def:bibo and l12:def:iss.
DECISION: the `L₂` gain is the least *nonnegative* bound (with no inputs, `m = 0`, every real `γ`,
negative ones included, is a bound, and the set has no least element). -/
theorem l2gain_exists (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (h : IsFiniteGainL2Stable A B C D) :
    ∃ g : ℝ, IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound A B C D γ} g :=
  LinearSystems.exists_isLeast_l2GainBound A B C D h

/-- `l12:thm:boundedreal` For `ẋ = Ax + Bu`, `y = Cx`, `γ > 0`, and `P = Pᵀ ≥ 0` with
`AᵀP + PA + CᵀC + γ⁻²PBBᵀP ≤ 0`: for every `x(t₀) = x₀`, every input and every `T ≥ t₀`,
`∫_{t₀}^T ‖y‖₂² ≤ γ²∫_{t₀}^T ‖u‖₂² + x₀ᵀPx₀`; in particular the zero-state response has
`‖y‖_{L₂} ≤ γ‖u‖_{L₂}`: the `L₂` gain is at most `γ`.
DECISION: inputs piecewise continuous on `[t₀, ∞)`, `x` any solution on `[t₀, ∞)`; `≤ 0` is
`(-·).PosSemidef` (approved `conv-negdef`). -/
theorem bounded_real (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (γ : ℝ) (hγ : 0 < γ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosSemidef)
    (hineq : (-(Aᵀ * P + P * A + Cᵀ * C + (γ ^ 2)⁻¹ • (P * B * Bᵀ * P))).PosSemidef) :
    (∀ (t₀ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) u →
      IsLTVForcedSolutionOn (Set.Ici t₀) (fun _ => A) (fun _ => B) u x → x t₀ = x₀ →
      ∀ T : ℝ, t₀ ≤ T →
        (∫ t in t₀..T, (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t)) ≤
          γ ^ 2 * (∫ t in t₀..T, u t ⬝ᵥ u t) + x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ :=
  LinearSystems.isL2GainBound_of_boundedReal A B C γ hγ P hP hineq

namespace L2ScalarEx



/-- Helper (l12:ex:l2gain): the unit step truncated at `T`. -/
noncomputable def ustep (T : ℝ) : ℝ → Fin 1 → ℝ := fun s => if s ≤ T then ![1] else 0

/-- Helper (l12:ex:l2gain): an `L₂` gain bound `γ` is nonnegative and bounds the output energy of
the truncated unit step on `[0, T]`. -/
lemma l2_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (γ : ℝ)
    (h : IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ) (g : ℝ → ℝ)
    (T : ℝ) (hT : 0 < T)
    (hy : ∀ t ∈ Set.Ioc 0 T,
      ltvZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) 0 (ustep T) t 0 =
        g t) :
    0 ≤ γ ∧ (∫ t in (0)..T, g t ^ 2) ≤ γ ^ 2 * T := by
  have hu : IsPiecewiseContinuousOn (Set.Ici 0) (ustep T) :=
    (isPiecewiseContinuousOn_of_continuousOn (f := fun _ : ℝ => (![1] : Fin 1 → ℝ))
      continuousOn_const).ite_le T 0
  have hind : ustep T = (Set.Iic T).indicator (fun _ => (![1] : Fin 1 → ℝ)) := by
    funext s; by_cases hs : s ≤ T <;> simp [ustep, hs]
  have hfin : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic T) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Iic]
    exact ((measure_mono fun x (hx : x ∈ Set.Iic T ∩ Set.Ioi 0) =>
      (⟨hx.2.le, hx.1⟩ : x ∈ Set.Icc 0 T)).trans_lt measure_Icc_lt_top).ne
  have hmem : MemLp (ustep T) 2 (volume.restrict (Set.Ioi 0)) := by
    rw [hind]; exact memLp_indicator_const 2 measurableSet_Iic.nullMeasurableSet _ (Or.inr hfin)
  obtain ⟨hy2, hineq⟩ := h 0 le_rfl _ hu hmem
  set y := ltvZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) 0 (ustep T)
  have huu : ∫ t in Set.Ioi 0, ustep T t ⬝ᵥ ustep T t = T := by
    have e : (fun t => ustep T t ⬝ᵥ ustep T t) = (Set.Iic T).indicator (fun _ => (1 : ℝ)) := by
      funext s; by_cases hs : s ≤ T <;> simp [ustep, hs, dotProduct]
    rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hT.le]
    simp
  have hyi : IntegrableOn (fun t => y t ⬝ᵥ y t) (Set.Ioi 0) := by
    refine ((memLp_pi_iff.1 hy2 0).integrable_sq).congr (Filter.Eventually.of_forall fun t => ?_)
    simp [dotProduct, sq]
  have hle : (∫ t in (0)..T, g t ^ 2) ≤ ∫ t in Set.Ioi 0, y t ⬝ᵥ y t := by
    rw [intervalIntegral.integral_of_le hT.le]
    calc (∫ t in Set.Ioc 0 T, g t ^ 2) = ∫ t in Set.Ioc 0 T, y t ⬝ᵥ y t :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [dotProduct, ← hy t ht, sq]
      _ ≤ _ := setIntegral_mono_set hyi (Filter.Eventually.of_forall fun t => by
          change (0 : ℝ) ≤ y t ⬝ᵥ y t
          simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
          exact mul_self_nonneg _)
        (Filter.Eventually.of_forall fun x hx => Set.Ioc_subset_Ioi_self hx)
  rw [huu] at hineq
  have hX0 : 0 ≤ ∫ t in (0)..T, g t ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have h1 : √(∫ t in (0)..T, g t ^ 2) ≤ γ * √T := (Real.sqrt_le_sqrt hle).trans hineq
  have hγ : 0 ≤ γ := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.sqrt_pos.2 hT)
    linarith [Real.sqrt_nonneg (∫ t in (0)..T, g t ^ 2)]
  refine ⟨hγ, ?_⟩
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rwa [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt hT.le] at h2

/-- Helper (l12:ex:l2gain): `(T + r(T))/T → 1` when `r` converges. -/
lemma tendsto_div_self_add {r : ℝ → ℝ} {L : ℝ} (hr : Tendsto r atTop (𝓝 L)) :
    Tendsto (fun T => (T + r T) / T) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hr.mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
  field_simp

/-- Helper (l12:ex:l2gain): the transition matrix of `ẋ = -ax`. -/
lemma stm_scalar (a t τ : ℝ) :
    stm (fun _ : ℝ => (!![-a] : Matrix (Fin 1) (Fin 1) ℝ)) t τ = !![Real.exp (-a * (t - τ))] := by
  have h := stm_fin_one Set.univ Set.ordConnected_univ (f := fun _ => -a)
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) (Set.mem_univ t)
    (Set.mem_univ τ)
  rw [h, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Helper (l12:ex:l2gain): `e^{[-a]s} = [e^{-as}]`. -/
lemma expm_scalar (a s : ℝ) :
    expm (!![-a] : Matrix (Fin 1) (Fin 1) ℝ) s = !![Real.exp (-a * s)] := by
  have h := stm_const_eq_expm (!![-a] : Matrix (Fin 1) (Fin 1) ℝ) s 0
  rw [stm_scalar, sub_zero] at h
  exact h.symm

/-- Helper (l12:ex:l2gain): `∫_0^t e^{-a(t - τ)} dτ = (1 - e^{-at})/a`. -/
lemma int_exp {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∫ τ in (0)..t, Real.exp (-a * (t - τ)) = (1 - Real.exp (-a * t)) / a := by
  have hF : ∀ τ, HasDerivAt (fun τ => Real.exp (-a * (t - τ)) / a) (Real.exp (-a * (t - τ))) τ :=
    fun τ => by
      have h1 : HasDerivAt (fun τ => -a * (t - τ)) a τ := by
        simpa using ((hasDerivAt_id τ).const_sub t).const_mul (-a)
      convert h1.exp.div_const a using 1
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ)
    ((by fun_prop : Continuous fun τ => Real.exp (-a * (t - τ))).intervalIntegrable _ _)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

/-- Helper (l12:ex:l2gain): the zero-state output of the truncated unit step on `(0, T]`. -/
lemma zso_scalar {a : ℝ} (ha : a ≠ 0) (T t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
    ltvZeroStateOutput (fun _ => (!![-a] : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => 0) 0 (ustep T) t 0 = (1 - Real.exp (-a * t)) / a := by
  have e : ∫ τ in (0)..t, ltvImpulseResponse (fun _ => (!![-a] : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) t τ *ᵥ
        ustep T τ = ∫ τ in (0)..t, ![Real.exp (-a * (t - τ))] :=
    intervalIntegral.integral_congr fun τ hτ => by
      rw [Set.uIcc_of_le ht.1.le] at hτ
      have hτT : τ ≤ T := hτ.2.trans ht.2
      simp only [ltvImpulseResponse, ustep, hτT, ↓reduceIte, Matrix.one_mul, Matrix.mul_one,
        stm_scalar]
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
  unfold ltvZeroStateOutput
  rw [e, Matrix.zero_mulVec, add_zero, intervalIntegral_eval (fun i => by
    fin_cases i
    exact (by fun_prop : Continuous fun τ => Real.exp (-a * (t - τ))).intervalIntegrable _ _) 0]
  simp only [Matrix.cons_val_zero]
  exact int_exp ha t

/-- Helper (l12:ex:l2gain): the output energy of the step response. -/
lemma int_sq (a : ℝ) (ha : a ≠ 0) (T : ℝ) :
    ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2 =
      (T + (2 * Real.exp (-a * T) / a - Real.exp (-a * T) ^ 2 / (2 * a) -
        (2 / a - 1 / (2 * a)))) * a⁻¹ ^ 2 := by
  have hF : ∀ t, HasDerivAt
      (fun t => (t + 2 * Real.exp (-a * t) / a - Real.exp (-a * t) ^ 2 / (2 * a)) * a⁻¹ ^ 2)
      ((1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2) t := fun t => by
    have hE : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * t) * (-a)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-a)).exp
    refine ((((hasDerivAt_id t).add ((hE.const_mul 2).div_const a)).sub
      ((hE.pow 2).div_const (2 * a))).mul_const (a⁻¹ ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous fun t => (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2).intervalIntegrable
      _ _)]
  simp only [mul_zero, Real.exp_zero]
  ring

end L2ScalarEx

set_option linter.flexible false in
open L2ScalarEx in
/-- `l12:ex:l2gain` (part: scalar) For `ẋ = -ax + u`, `y = x`, `a > 0`, the inequality reads
`-2ap + 1 + p²/γ² ≤ 0` for scalar `p ≥ 0`, a quadratic with real roots iff `4a² - 4/γ² ≥ 0`, i.e.
`γ ≥ 1/a`; at `γ = 1/a`, `p = aγ² = 1/a` gives `-2 + 1 + 1 = 0`; so the `L₂` gain is at most `1/a`.
It is exact: `u = 1` on `[0, T]` gives `y = (1 - e^{-at})/a` there, and
`∫_0^T y² / ∫_0^T u² = (1/T)∫_0^T (1 - e^{-at})²a^{-2} dt → a^{-2}`, so no `γ < 1/a` works.
DECISION: "the inequality reads" is the `1 × 1` matrix identity; the solvability claim is over
`p ≥ 0` for `γ > 0`; `y` on `[0, T]` is the zero-state response to `u ≡ 1`. -/
theorem l2gain_scalar_example (a : ℝ) (ha : 0 < a) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![-a]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    (∀ γ p' : ℝ, 0 < γ →
      Aᵀ * !![p'] + !![p'] * A + Cᵀ * C + (γ ^ 2)⁻¹ • (!![p'] * B * Bᵀ * !![p']) =
        !![-2 * a * p' + 1 + p' ^ 2 / γ ^ 2]) ∧
    (∀ γ : ℝ, 0 < γ → (0 ≤ 4 * a ^ 2 - 4 / γ ^ 2 ↔ 1 / a ≤ γ)) ∧
    (∀ γ : ℝ, 0 < γ → ((∃ p' : ℝ, 0 ≤ p' ∧ -2 * a * p' + 1 + p' ^ 2 / γ ^ 2 ≤ 0) ↔ 1 / a ≤ γ)) ∧
    a * (1 / a) ^ 2 = 1 / a ∧ -2 * a * (1 / a) + 1 + (1 / a) ^ 2 / (1 / a) ^ 2 = 0 ∧
    IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) (1 / a) ∧
    (∀ t : ℝ, 0 ≤ t → forcedOutput A B C 0 0 (fun _ => ![1]) t = ![(1 - Real.exp (-a * t)) / a]) ∧
    (∀ T : ℝ, 0 < T →
      (∫ t in (0)..T, ((1 - Real.exp (-a * t)) / a) ^ 2) / (∫ _ in (0)..T, (1 : ℝ)) =
      1 / T * ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2) ∧
    Tendsto (fun T => 1 / T * ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2) atTop
      (𝓝 (a⁻¹ ^ 2)) ∧
    IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ}
      (1 / a) := by
  intro A B C
  have ha0 : a ≠ 0 := ha.ne'
  have part1 : ∀ γ p' : ℝ, 0 < γ →
      Aᵀ * !![p'] + !![p'] * A + Cᵀ * C + (γ ^ 2)⁻¹ • (!![p'] * B * Bᵀ * !![p']) =
        !![-2 * a * p' + 1 + p' ^ 2 / γ ^ 2] := by
    intro γ p' _
    ext i j; fin_cases i; fin_cases j
    simp [A, B, C, Matrix.mul_apply]
    ring
  have part5 : -2 * a * (1 / a) + 1 + (1 / a) ^ 2 / (1 / a) ^ 2 = 0 := by
    field_simp
    ring
  have part6 : IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) (1 / a) := by
    have hP : (!![1 / a] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
      have e : (!![1 / a] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![1 / a] := by
        ext i j; fin_cases i; fin_cases j; simp
      rw [e]
      exact PosSemidef.diagonal fun i => by fin_cases i; simp; positivity
    refine (isL2GainBound_of_boundedReal A B C (1 / a) (by positivity) _ hP ?_).2
    rw [part1 (1 / a) (1 / a) (by positivity), part5]
    have e : -(!![(0 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [e]
    exact PosSemidef.zero
  have part7 : ∀ t : ℝ, 0 ≤ t →
      forcedOutput A B C 0 0 (fun _ => ![1]) t = ![(1 - Real.exp (-a * t)) / a] := by
    intro t _
    have e : ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ ![1]) =
        ∫ τ in (0)..t, ![Real.exp (-a * (t - τ))] :=
      intervalIntegral.integral_congr fun τ _ => by
        simp only [A, B, expm_scalar, Matrix.one_mulVec]
        ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    change C *ᵥ (expm A t *ᵥ 0 + ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ ![1])) + 0 *ᵥ ![1] = _
    rw [e, Matrix.mulVec_zero, zero_add, Matrix.zero_mulVec, add_zero]
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [C, Matrix.one_mulVec]
    rw [intervalIntegral_eval (f := fun τ => ![Real.exp (-a * (t - τ))]) (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (by fun_prop : Continuous fun τ => Real.exp (-a * (t - τ))).intervalIntegrable _ _) 0]
    simp only [Matrix.cons_val_zero]
    exact int_exp ha0 t
  have part8 : ∀ T : ℝ, 0 < T →
      (∫ t in (0)..T, ((1 - Real.exp (-a * t)) / a) ^ 2) / (∫ _ in (0)..T, (1 : ℝ)) =
      1 / T * ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2 := by
    intro T _
    have e : ∫ t in (0)..T, ((1 - Real.exp (-a * t)) / a) ^ 2 =
        ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2 :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  have part9 : Tendsto (fun T => 1 / T * ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2)
      atTop (𝓝 (a⁻¹ ^ 2)) := by
    have hE : Tendsto (fun T => Real.exp (-a * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hr : Tendsto (fun T => 2 * Real.exp (-a * T) / a - Real.exp (-a * T) ^ 2 / (2 * a) -
        (2 / a - 1 / (2 * a))) atTop (𝓝 (2 * 0 / a - 0 ^ 2 / (2 * a) - (2 / a - 1 / (2 * a)))) :=
      (((hE.const_mul 2).div_const a).sub ((hE.pow 2).div_const (2 * a))).sub tendsto_const_nhds
    have h := (tendsto_div_self_add hr).const_mul (a⁻¹ ^ 2)
    rw [mul_one] at h
    refine h.congr fun T => ?_
    rw [int_sq a ha0 T]
    ring
  refine ⟨part1, fun γ hγ => ?_, fun γ hγ => ?_, by field_simp, part5, part6, part7, part8, part9,
    ⟨by positivity, part6⟩, ?_⟩
  · rw [div_le_iff₀ ha, sub_nonneg, div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith [mul_pos ha hγ]
  · rw [div_le_iff₀ ha]
    constructor
    · rintro ⟨p', hp', hq⟩
      have e : p' ^ 2 / γ ^ 2 = (p' / γ) ^ 2 := by rw [div_pow]
      rw [e] at hq
      nlinarith [sq_nonneg (p' / γ - a * γ), mul_pos ha hγ,
        show p' / γ * γ = p' from div_mul_cancel₀ p' hγ.ne']
    · intro h
      refine ⟨a * γ ^ 2, by positivity, ?_⟩
      have e : (a * γ ^ 2) ^ 2 / γ ^ 2 = a ^ 2 * γ ^ 2 := by field_simp
      rw [e]
      nlinarith [mul_pos ha hγ]
  · rintro γ ⟨_, hγ⟩
    have hb : ∀ᶠ T in atTop,
        1 / T * ∫ t in (0)..T, (1 - Real.exp (-a * t)) ^ 2 * a⁻¹ ^ 2 ≤ γ ^ 2 := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      obtain ⟨_, h⟩ := l2_lower A B C γ hγ (fun t => (1 - Real.exp (-a * t)) / a) T hT
        (fun t ht => zso_scalar ha0 T t ht)
      rw [← part8 T hT, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        div_le_iff₀ hT]
      exact h
    have h := le_of_tendsto part9 hb
    obtain ⟨hγ0, -⟩ := l2_lower A B C γ hγ (fun t => (1 - Real.exp (-a * t)) / a) 1 one_pos
      (fun t ht => zso_scalar ha0 1 t ht)
    rw [one_div]
    nlinarith [inv_pos.2 ha]

namespace L2RobotEx



/-- Helper (l12:ex:l2gain): the unit step truncated at `T`. -/
noncomputable def ustep (T : ℝ) : ℝ → Fin 1 → ℝ := fun s => if s ≤ T then ![1] else 0

/-- Helper (l12:ex:l2gain): an `L₂` gain bound `γ` is nonnegative and bounds the output energy of
the truncated unit step on `[0, T]`. -/
lemma l2_lower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ) (γ : ℝ)
    (h : IsL2GainBound (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) γ) (g : ℝ → ℝ)
    (T : ℝ) (hT : 0 < T)
    (hy : ∀ t ∈ Set.Ioc 0 T,
      ltvZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) 0 (ustep T) t 0 =
        g t) :
    0 ≤ γ ∧ (∫ t in (0)..T, g t ^ 2) ≤ γ ^ 2 * T := by
  have hu : IsPiecewiseContinuousOn (Set.Ici 0) (ustep T) :=
    (isPiecewiseContinuousOn_of_continuousOn (f := fun _ : ℝ => (![1] : Fin 1 → ℝ))
      continuousOn_const).ite_le T 0
  have hind : ustep T = (Set.Iic T).indicator (fun _ => (![1] : Fin 1 → ℝ)) := by
    funext s; by_cases hs : s ≤ T <;> simp [ustep, hs]
  have hfin : (volume.restrict (Set.Ioi (0 : ℝ))) (Set.Iic T) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Iic]
    exact ((measure_mono fun x (hx : x ∈ Set.Iic T ∩ Set.Ioi 0) =>
      (⟨hx.2.le, hx.1⟩ : x ∈ Set.Icc 0 T)).trans_lt measure_Icc_lt_top).ne
  have hmem : MemLp (ustep T) 2 (volume.restrict (Set.Ioi 0)) := by
    rw [hind]; exact memLp_indicator_const 2 measurableSet_Iic.nullMeasurableSet _ (Or.inr hfin)
  obtain ⟨hy2, hineq⟩ := h 0 le_rfl _ hu hmem
  set y := ltvZeroStateOutput (fun _ => A) (fun _ => B) (fun _ => C) (fun _ => 0) 0 (ustep T)
  have huu : ∫ t in Set.Ioi 0, ustep T t ⬝ᵥ ustep T t = T := by
    have e : (fun t => ustep T t ⬝ᵥ ustep T t) = (Set.Iic T).indicator (fun _ => (1 : ℝ)) := by
      funext s; by_cases hs : s ≤ T <;> simp [ustep, hs, dotProduct]
    rw [e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hT.le]
    simp
  have hyi : IntegrableOn (fun t => y t ⬝ᵥ y t) (Set.Ioi 0) := by
    refine ((memLp_pi_iff.1 hy2 0).integrable_sq).congr (Filter.Eventually.of_forall fun t => ?_)
    simp [dotProduct, sq]
  have hle : (∫ t in (0)..T, g t ^ 2) ≤ ∫ t in Set.Ioi 0, y t ⬝ᵥ y t := by
    rw [intervalIntegral.integral_of_le hT.le]
    calc (∫ t in Set.Ioc 0 T, g t ^ 2) = ∫ t in Set.Ioc 0 T, y t ⬝ᵥ y t :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp [dotProduct, ← hy t ht, sq]
      _ ≤ _ := setIntegral_mono_set hyi (Filter.Eventually.of_forall fun t => by
          change (0 : ℝ) ≤ y t ⬝ᵥ y t
          simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
          exact mul_self_nonneg _)
        (Filter.Eventually.of_forall fun x hx => Set.Ioc_subset_Ioi_self hx)
  rw [huu] at hineq
  have hX0 : 0 ≤ ∫ t in (0)..T, g t ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _
  have h1 : √(∫ t in (0)..T, g t ^ 2) ≤ γ * √T := (Real.sqrt_le_sqrt hle).trans hineq
  have hγ : 0 ≤ γ := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.sqrt_pos.2 hT)
    linarith [Real.sqrt_nonneg (∫ t in (0)..T, g t ^ 2)]
  refine ⟨hγ, ?_⟩
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rwa [Real.sq_sqrt hX0, mul_pow, Real.sq_sqrt hT.le] at h2

/-- Helper (l12:ex:l2gain): `(T + r(T))/T → 1` when `r` converges. -/
lemma tendsto_div_self_add {r : ℝ → ℝ} {L : ℝ} (hr : Tendsto r atTop (𝓝 L)) :
    Tendsto (fun T => (T + r T) / T) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hr.mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun T hT => ?_)
  field_simp

/-- Helper (l12:ex:l2gain): a symmetric `2 × 2` matrix with nonnegative diagonal and nonnegative
determinant is positive semidefinite. -/
lemma psd2 (p b d : ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) (hdet : 0 ≤ p * d - b * b) :
    (!![p, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x => ?_⟩
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  rcases hp.lt_or_eq with hp | hp
  · refine (mul_nonneg_iff_of_pos_left hp).1 ?_
    have e : p * (x 0 * (p * x 0 + b * x 1) + x 1 * (b * x 0 + d * x 1)) =
        (p * x 0 + b * x 1) ^ 2 + (p * d - b * b) * x 1 ^ 2 := by ring
    rw [e]
    positivity
  · subst hp
    have hb : b = 0 := by nlinarith [mul_self_nonneg b]
    subst hb
    nlinarith [mul_nonneg hd (mul_self_nonneg (x 1))]

/-- Helper (l12:ex:l2gain): the `(1,1)` entry and the determinant of a positive semidefinite
`2 × 2` matrix. -/
lemma psd2_entries {p b d : ℝ} (h : (!![p, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) :
    0 ≤ p ∧ 0 ≤ d * (p * d - b * b) := by
  rw [posSemidef_iff_dotProduct_mulVec] at h
  have h1 := h.2 ![1, 0]
  have h2 := h.2 ![d, -b]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] at h1 h2
  simp at h1 h2
  constructor
  · linarith
  · nlinarith [h2]

/-- Helper (l12:ex:l2gain): the certificate matrix in coordinates. -/
lemma cert_eq (c k : ℝ) :
    c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![1, 0; 0, 0] - k • !![1, 1; 1, 1] =
      !![c - 1 - k, -k; -k, c - k] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Helper (l12:ex:l2gain): `e^{A_c s}B·1`. -/
lemma expm_B (s : ℝ) :
    expm !![0, 1; -2, -3] s *ᵥ ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ![1]) =
      ![Real.exp (-s) - Real.exp (-2 * s), -Real.exp (-s) + 2 * Real.exp (-2 * s)] := by
  rw [companion_expm]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Helper (l12:ex:l2gain): `e^{-2t} = (e^{-t})²`. -/
lemma exp_two (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
  rw [sq, ← Real.exp_add]; congr 1; ring

/-- Helper (l12:ex:l2gain): the step response integral. -/
lemma int_robot (t : ℝ) :
    ∫ τ in (0)..t, (Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))) =
      (1 - Real.exp (-t)) ^ 2 / 2 := by
  have hF : ∀ τ, HasDerivAt (fun τ => Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ)) / 2)
      (Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))) τ := fun τ => by
    have h1 : HasDerivAt (fun τ => -(t - τ)) 1 τ :=
      ((hasDerivAt_id τ).const_sub t).neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun τ => -2 * (t - τ)) 2 τ :=
      (((hasDerivAt_id τ).const_sub t).const_mul (-2)).congr_deriv (by norm_num)
    convert h1.exp.sub (h2.exp.div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hF τ)
    ((by fun_prop : Continuous fun τ =>
      Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))).intervalIntegrable _ _)]
  simp only [sub_self, neg_zero, mul_zero, Real.exp_zero, sub_zero]
  rw [exp_two]
  ring

/-- Helper (l12:ex:l2gain): `(C v)₀ = v₀` for `C = [1 0]`. -/
lemma out2 (v : Fin 2 → ℝ) : ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ v) 0 = v 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Helper (l12:ex:l2gain): the step response `y(t) = (1 - e^{-t})²/2`. -/
lemma y_eq (t : ℝ) :
    forcedOutput !![0, 1; -2, -3] (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) 0 0 (fun _ => ![1]) t 0 =
      (1 - Real.exp (-t)) ^ 2 / 2 := by
  change ((!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ (expm !![0, 1; -2, -3] t *ᵥ 0 +
      ∫ τ in (0)..t, expm !![0, 1; -2, -3] (t - τ) *ᵥ
        ((!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *ᵥ ![1])) +
      (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![1]) 0 = _
  simp only [expm_B, Matrix.mulVec_zero, zero_add, Matrix.zero_mulVec, add_zero]
  rw [out2, intervalIntegral_eval (fun i => by
    fin_cases i
    · exact (by fun_prop : Continuous fun τ =>
        Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun τ =>
        -Real.exp (-(t - τ)) + 2 * Real.exp (-2 * (t - τ))).intervalIntegrable _ _) 0]
  simp only [Matrix.cons_val_zero]
  exact int_robot t

/-- Helper (l12:ex:l2gain): the zero-state output of the truncated step on `(0, T]`. -/
lemma zso_robot (T t : ℝ) (ht : t ∈ Set.Ioc 0 T) :
    ltvZeroStateOutput (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ))
      (fun _ => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) (fun _ => 0) 0 (ustep T) t 0 =
      (1 - Real.exp (-t)) ^ 2 / 2 := by
  have e : ∫ τ in (0)..t, ltvImpulseResponse
      (fun _ => (!![0, 1; -2, -3] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ => (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ))
      (fun _ => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) t τ *ᵥ ustep T τ =
      ∫ τ in (0)..t, ![Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))] :=
    intervalIntegral.integral_congr fun τ hτ => by
      rw [Set.uIcc_of_le ht.1.le] at hτ
      have hτT : τ ≤ T := hτ.2.trans ht.2
      simp only [ltvImpulseResponse, ustep, hτT, ↓reduceIte, stm_const_eq_expm]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, expm_B]
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold ltvZeroStateOutput
  rw [e, Matrix.zero_mulVec, add_zero, intervalIntegral_eval (fun i => by
    fin_cases i
    exact (by fun_prop : Continuous fun τ =>
      Real.exp (-(t - τ)) - Real.exp (-2 * (t - τ))).intervalIntegrable _ _) 0]
  simp only [Matrix.cons_val_zero]
  exact int_robot t

/-- Helper (l12:ex:l2gain): the output energy of the step response. -/
lemma int_sq_robot (T : ℝ) :
    ∫ t in (0)..T, ((1 - Real.exp (-t)) ^ 2 / 2) ^ 2 =
      (T + (4 * Real.exp (-T) - 3 * Real.exp (-T) ^ 2 + 4 / 3 * Real.exp (-T) ^ 3 -
        Real.exp (-T) ^ 4 / 4 - 25 / 12)) / 4 := by
  have hF : ∀ t, HasDerivAt
      (fun t => (t + 4 * Real.exp (-t) - 3 * Real.exp (-t) ^ 2 + 4 / 3 * Real.exp (-t) ^ 3 -
        Real.exp (-t) ^ 4 / 4) / 4)
      (((1 - Real.exp (-t)) ^ 2 / 2) ^ 2) t := fun t => by
    have hE : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine ((((((hasDerivAt_id t).add (hE.const_mul 4)).sub ((hE.pow 2).const_mul 3)).add
      ((hE.pow 3).const_mul (4 / 3))).sub ((hE.pow 4).div_const 4)).div_const 4).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous fun t => ((1 - Real.exp (-t)) ^ 2 / 2) ^ 2).intervalIntegrable
      _ _)]
  simp only [neg_zero, Real.exp_zero]
  ring

end L2RobotEx

open L2RobotEx in
/-- `l12:ex:l2gain` (part: robot) For `A_c`, `B = (0, 1)ᵀ`, `C = [1 0]` and `P = cP_c`:
`A_cᵀP + PA_c = -cI`, `PB = (c/4)(1, 1)ᵀ`, and the inequality becomes
`cI - [1 0; 0 0] - (c²/(16γ²))[1 1; 1 1] ≥ 0`; with `c = 2`, `γ² = 3/8` the left side is
`[1/3 -2/3; -2/3 4/3]`, determinant `0`, positive trace, hence positive semidefinite; the `L₂` gain
is at most `√(3/8) = √6/4 ≈ 0.612`. Under `u = 1` the error tends to `1/2`, the energy ratio to
`1/4`, and the gain is at least `1/2`. Optimizing over `cP_c` gives only `γ ≈ 0.604` (at
`c = 1 + √2/2`). (The true value `1/2` is `l2gain_robot_exact`.)
DECISION: the certificate set is `{γ > 0 | ∃ c > 0, cI - E₁₁ - (c²/(16γ²))J ⪰ 0}`, its least element
the optimum; the energy ratio of `u = 1` on `[0, T]` is `(∫_0^T y²)/T`. -/
theorem l2gain_robot_example :
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Pc : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let y : ℝ → ℝ := fun t => forcedOutput Ac B C 0 0 (fun _ => ![1]) t 0
    (∀ c : ℝ, Acᵀ * (c • Pc) + (c • Pc) * Ac = -(c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (c • Pc) * B = !![c / 4; c / 4]) ∧
    (∀ c γ : ℝ, 0 < γ →
      -(Acᵀ * (c • Pc) + (c • Pc) * Ac + Cᵀ * C + (γ ^ 2)⁻¹ • ((c • Pc) * B * Bᵀ * (c • Pc))) =
        c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E - (c ^ 2 / (16 * γ ^ 2)) • J) ∧
    (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E - ((2 : ℝ) ^ 2 / (16 * (3 / 8))) • J =
      !![1 / 3, -2 / 3; -2 / 3, 4 / 3] ∧
    (!![1 / 3, -2 / 3; -2 / 3, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ).det = 4 / 9 - 4 / 9 ∧
    (4 / 9 - 4 / 9 : ℝ) = 0 ∧
    0 < (!![1 / 3, -2 / 3; -2 / 3, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ).trace ∧
    (!![1 / 3, -2 / 3; -2 / 3, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    IsL2GainBound (fun _ => Ac) (fun _ => B) (fun _ => C) (fun _ => 0) √(3 / 8) ∧
    √(3 / 8) = √6 / 4 ∧ |√6 / 4 - 0.612| < 0.0005 ∧
    Tendsto y atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun T => (∫ t in (0)..T, y t ^ 2) / T) atTop (𝓝 (1 / 4)) ∧
    (∀ γ : ℝ, IsL2GainBound (fun _ => Ac) (fun _ => B) (fun _ => C) (fun _ => 0) γ → 1 / 2 ≤ γ) ∧
    (∃ γs : ℝ, IsLeast {γ : ℝ | 0 < γ ∧ ∃ c : ℝ, 0 < c ∧
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E - (c ^ 2 / (16 * γ ^ 2)) • J).PosSemidef} γs ∧
      ((1 + √2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E -
        ((1 + √2 / 2) ^ 2 / (16 * γs ^ 2)) • J).PosSemidef ∧
      |γs - 0.604| < 0.0005) := by
  intro Ac B C Pc E J y
  have hy : y = fun t => (1 - Real.exp (-t)) ^ 2 / 2 := funext fun t => y_eq t
  have p2 : ∀ c γ : ℝ, 0 < γ →
      -(Acᵀ * (c • Pc) + (c • Pc) * Ac + Cᵀ * C + (γ ^ 2)⁻¹ • ((c • Pc) * B * Bᵀ * (c • Pc))) =
        c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E - (c ^ 2 / (16 * γ ^ 2)) • J := by
    intro c γ hγ
    have := hγ.ne'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ac, Pc, B, C, E, J, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecHead, Matrix.vecTail] <;>
      field_simp <;> ring
  have p3 : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E - ((2 : ℝ) ^ 2 / (16 * (3 / 8))) • J =
      !![1 / 3, -2 / 3; -2 / 3, 4 / 3] := by
    simp only [E, J]
    rw [cert_eq]; norm_num
  have p7 : (!![1 / 3, -2 / 3; -2 / 3, 4 / 3] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    psd2 _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs1 : (1.414 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : √2 < (1.418 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hratio : Tendsto (fun T => (∫ t in (0)..T, y t ^ 2) / T) atTop (𝓝 (1 / 4)) := by
    have hE0 : Tendsto (fun T : ℝ => Real.exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hr := ((((hE0.const_mul 4).sub ((hE0.pow 2).const_mul 3)).add
      ((hE0.pow 3).const_mul (4 / 3))).sub ((hE0.pow 4).div_const 4)).sub
      (tendsto_const_nhds (x := (25 / 12 : ℝ)))
    have h := (tendsto_div_self_add hr).div_const 4
    refine h.congr fun T => ?_
    rw [hy]
    simp only
    rw [int_sq_robot]
    ring
  refine ⟨fun c => ⟨?_, ?_⟩, p2, p3, ?_, by norm_num, ?_, p7, ?_, ?_, ?_, ?_, hratio, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ac, Pc, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pc, B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [Matrix.det_fin_two_of]; norm_num
  · rw [Matrix.trace_fin_two_of]; norm_num
  · have hP : ((2 : ℝ) • Pc).PosSemidef := by
      have e : (2 : ℝ) • Pc = !![5 / 2, 1 / 2; 1 / 2, 1 / 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [Pc]
      rw [e]
      exact psd2 _ _ _ (by norm_num) (by norm_num) (by norm_num)
    refine (isL2GainBound_of_boundedReal Ac B C √(3 / 8) (by positivity) _ hP ?_).2
    rw [p2 2 √(3 / 8) (by positivity), Real.sq_sqrt (by norm_num), p3]
    exact p7
  · rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have h6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
    nlinarith [h6]
  · have h1 : (2.446 : ℝ) < √6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h2 : √6 < (2.45 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [abs_sub_lt_iff]
    constructor <;> norm_num <;> linarith
  · rw [hy]
    have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1).pow 2).div_const 2
    norm_num at h
    norm_num
    exact h
  · intro γ hγ
    have hb : ∀ᶠ T in atTop, (∫ t in (0)..T, y t ^ 2) / T ≤ γ ^ 2 := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      obtain ⟨_, h⟩ := l2_lower Ac B C γ hγ (fun t => (1 - Real.exp (-t)) ^ 2 / 2) T hT
        (fun t ht => zso_robot T t ht)
      rw [hy, div_le_iff₀ hT]
      exact h
    have h := le_of_tendsto hratio hb
    obtain ⟨hγ0, -⟩ := l2_lower Ac B C γ hγ (fun t => (1 - Real.exp (-t)) ^ 2 / 2) 1 one_pos
      (fun t ht => zso_robot 1 t ht)
    nlinarith
  · have hk : (1 + √2 / 2) ^ 2 / (16 * ((1 + √2) / 4) ^ 2) = 1 / 2 := by
      rw [div_eq_iff (by positivity)]
      linear_combination (-1 / 4 : ℝ) * hs
    have hpsd : ((1 + √2 / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - E -
        ((1 + √2 / 2) ^ 2 / (16 * ((1 + √2) / 4) ^ 2)) • J).PosSemidef := by
      simp only [E, J]
      rw [cert_eq, hk]
      exact psd2 _ _ _ (by nlinarith) (by nlinarith) (by nlinarith)
    refine ⟨(1 + √2) / 4, ⟨⟨by positivity, 1 + √2 / 2, by positivity, hpsd⟩, ?_⟩, hpsd, ?_⟩
    · rintro γ ⟨hγ, c, hc, hM⟩
      simp only [E, J] at hM
      rw [cert_eq] at hM
      obtain ⟨hp, hdet⟩ := psd2_entries hM
      set k := c ^ 2 / (16 * γ ^ 2) with hkdef
      have hk16 : k * (16 * γ ^ 2) = c ^ 2 := div_mul_cancel₀ _ (by positivity)
      have hk0 : 0 < k := by positivity
      have hd : 0 < c - k := by linarith
      have hdet' : 0 ≤ (c - 1 - k) * (c - k) - -k * -k := (mul_nonneg_iff_of_pos_left hd).1 hdet
      have h1 : 0 ≤ c * (c - 1) - k * (2 * c - 1) := by nlinarith [hdet']
      have e : c * (16 * γ ^ 2 * (c - 1) - c * (2 * c - 1)) =
          (c * (c - 1) - k * (2 * c - 1)) * (16 * γ ^ 2) := by
        linear_combination (2 * c - 1) * hk16
      have h2 : 0 ≤ c * (16 * γ ^ 2 * (c - 1) - c * (2 * c - 1)) := by
        rw [e]; positivity
      have h3 : 0 ≤ 16 * γ ^ 2 * (c - 1) - c * (2 * c - 1) := (mul_nonneg_iff_of_pos_left hc).1 h2
      have h4 : c * (2 * c - 1) - (3 + 2 * √2) * (c - 1) = 2 * (c - 1 - √2 / 2) ^ 2 := by
        linear_combination (-1 / 2 : ℝ) * hs
      have hc1 : 0 < c - 1 := by linarith
      have h5 : 0 ≤ (16 * γ ^ 2 - (3 + 2 * √2)) * (c - 1) := by
        nlinarith [sq_nonneg (c - 1 - √2 / 2)]
      have h6 : 3 + 2 * √2 ≤ 16 * γ ^ 2 := by
        nlinarith [(mul_nonneg_iff_of_pos_right hc1).1 h5]
      nlinarith
    · rw [abs_sub_lt_iff]
      constructor <;> norm_num <;> linarith

set_option linter.flexible false in
/-- `l12:ex:l2gain` (part: robot, exact gain) The true `L₂` gain of the robot's lateral error under
a curvature disturbance (`A_c`, `B = (0, 1)ᵀ`, `C = [1 0]`) is `1/2`.
DECISION: the least nonnegative `L₂` gain bound.
The book states the value `1/2` and cites `H∞` theory (`sup_ω |G(iω)|`); here it is proved, not
just cited: the lower bound is the `u = 1` part of `l2gain_robot_example`, the
upper bound the bounded-real certificate `P = [3/2, 1/2; 1/2, (3 + √5)/4]`, which solves the
Riccati equation with `γ = 1/2` exactly. -/
theorem l2gain_robot_exact :
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    IsLeast {γ | 0 ≤ γ ∧ IsL2GainBound (fun _ => Ac) (fun _ => B) (fun _ => C) (fun _ => 0) γ}
      (1 / 2) := by
  intro Ac B C
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlow, -⟩ := l2gain_robot_example
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 ≤ √5 := Real.sqrt_nonneg 5
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 2, 1 / 2; 1 / 2, (3 + √5) / 4]
  have hP : P.PosSemidef :=
    L2RobotEx.psd2 _ _ _ (by norm_num) (by positivity) (by nlinarith)
  have hric : -(Acᵀ * P + P * Ac + Cᵀ * C + ((1 / 2 : ℝ) ^ 2)⁻¹ • (P * B * Bᵀ * P)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ac, B, C, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
    all_goals first | ring1 | linear_combination (-1 / 4 : ℝ) * h5
  have hub : IsL2GainBound (fun _ => Ac) (fun _ => B) (fun _ => C) (fun _ => 0) (1 / 2) :=
    (isL2GainBound_of_boundedReal Ac B C (1 / 2) (by norm_num) P hP
      (by rw [hric]; exact Matrix.PosSemidef.zero)).2
  exact ⟨⟨by norm_num, hub⟩, fun γ hγ => hlow γ hγ.2⟩

/-! ### 12.7 The small-gain theorem -/

/-- `l12:lem:causal` If a system is uniformly BIBO stable with gain `η`, then for any input `u` and
any `T ≥ t₀`, `sup_{t₀ ≤ t ≤ T} ‖y(t)‖ ≤ η sup_{t₀ ≤ t ≤ T} ‖u(t)‖` for the zero-state response.
DECISION: `η` is any gain bound in the norms `Nu`, `Ny` (the least one is one, and the claim is
monotone in `η`); `t₀ ≥ 0`, inputs piecewise continuous on `[t₀, ∞)`, coefficients on `[0, ∞)`; the
right-hand supremum as a bound `U`. -/
theorem causal_truncation (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hB : IsPiecewiseContinuousOn (Set.Ici 0) B)
    (hC : IsPiecewiseContinuousOn (Set.Ici 0) C) (hD : IsPiecewiseContinuousOn (Set.Ici 0) D)
    (Nu : (Fin m → ℝ) → ℝ) (Ny : (Fin p → ℝ) → ℝ) (hNu : IsNorm Nu) (hNy : IsNorm Ny) (η : ℝ)
    (hη : IsUniformBIBOGainBound A B C D Nu Ny η) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuousOn (Set.Ici t₀) u) (T : ℝ) (hT : t₀ ≤ T) (U : ℝ)
    (hU : ∀ t ∈ Set.Icc t₀ T, Nu (u t) ≤ U) :
    ∀ t ∈ Set.Icc t₀ T, Ny (ltvZeroStateOutput A B C D t₀ u t) ≤ η * U :=
  LinearSystems.ltvZeroStateOutput_truncation A B C D hA hB hC hD Nu Ny hNu hNy η hη t₀ ht₀ u hu T
    hT U hU

/-- `l12:thm:smallgain` Let `𝒢₁` (`D₁ = 0`) and `𝒢₂` be uniformly BIBO stable with gains `η₁`,
`η₂` measured consistently (one norm `N₁` for `r₁`, `e₁`, `y₂`, one norm `N₂` for `r₂`, `e₂`, `y₁`),
connected in feedback, `e₁ = r₁ + y₂`, `e₂ = r₂ + y₁`. If `η₁η₂ < 1`, the interconnection is
uniformly BIBO stable from `(r₁, r₂)` to `(e₁, e₂)`, and hence to `(y₁, y₂)`, with
`‖e₁‖_∞ ≤ (‖r₁‖_∞ + η₂‖r₂‖_∞)/(1 - η₁η₂)` and `‖e₂‖_∞ ≤ (‖r₂‖_∞ + η₁‖r₁‖_∞)/(1 - η₁η₂)`.
DECISION: the loop is the pair of zero-state relations `e₁ = r₁ + 𝒢₂e₂`, `e₂ = r₂ + 𝒢₁e₁` on
`[t₀, ∞)`, `t₀ ≥ 0`, for piecewise continuous loop signals (well-posedness is prose, §12.7); gains
as gain bounds; `‖r_i‖_∞` as bounds `R_i`; "hence to `(y₁, y₂)`" is `‖y₁‖ ≤ η₁·(bound on e₁)`,
`‖y₂‖ ≤ η₂·(bound on e₂)`.
DECISION: the loop is the state-space interconnection with `D₁ = 0`; the closed-loop signals are
assumed to exist (the implicit reading of the book). -/
theorem small_gain {n₁ n₂ m₁ m₂ : ℕ} (A₁ : ℝ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (B₁ : ℝ → Matrix (Fin n₁) (Fin m₁) ℝ) (C₁ : ℝ → Matrix (Fin m₂) (Fin n₁) ℝ)
    (A₂ : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (B₂ : ℝ → Matrix (Fin n₂) (Fin m₂) ℝ)
    (C₂ : ℝ → Matrix (Fin m₁) (Fin n₂) ℝ) (D₂ : ℝ → Matrix (Fin m₁) (Fin m₂) ℝ)
    (hA₁ : IsPiecewiseContinuousOn (Set.Ici 0) A₁) (hB₁ : IsPiecewiseContinuousOn (Set.Ici 0) B₁)
    (hC₁ : IsPiecewiseContinuousOn (Set.Ici 0) C₁) (hA₂ : IsPiecewiseContinuousOn (Set.Ici 0) A₂)
    (hB₂ : IsPiecewiseContinuousOn (Set.Ici 0) B₂) (hC₂ : IsPiecewiseContinuousOn (Set.Ici 0) C₂)
    (hD₂ : IsPiecewiseContinuousOn (Set.Ici 0) D₂)
    (N₁ : (Fin m₁ → ℝ) → ℝ) (N₂ : (Fin m₂ → ℝ) → ℝ) (hN₁ : IsNorm N₁) (hN₂ : IsNorm N₂)
    (η₁ η₂ : ℝ) (h₁ : IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) N₁ N₂ η₁)
    (h₂ : IsUniformBIBOGainBound A₂ B₂ C₂ D₂ N₂ N₁ η₂) (hsmall : η₁ * η₂ < 1) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ (r₁ e₁ : ℝ → Fin m₁ → ℝ) (r₂ e₂ : ℝ → Fin m₂ → ℝ),
      IsPiecewiseContinuousOn (Set.Ici t₀) r₁ → IsPiecewiseContinuousOn (Set.Ici t₀) r₂ →
      IsPiecewiseContinuousOn (Set.Ici t₀) e₁ → IsPiecewiseContinuousOn (Set.Ici t₀) e₂ →
      (∀ t, t₀ ≤ t → e₁ t = r₁ t + ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) →
      (∀ t, t₀ ≤ t → e₂ t = r₂ t + ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) →
      ∀ R₁ R₂ : ℝ, (∀ t, t₀ ≤ t → N₁ (r₁ t) ≤ R₁) → (∀ t, t₀ ≤ t → N₂ (r₂ t) ≤ R₂) →
      ∀ t, t₀ ≤ t →
        N₁ (e₁ t) ≤ (R₁ + η₂ * R₂) / (1 - η₁ * η₂) ∧
        N₂ (e₂ t) ≤ (R₂ + η₁ * R₁) / (1 - η₁ * η₂) ∧
        N₂ (ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) t₀ e₁ t) ≤
          η₁ * ((R₁ + η₂ * R₂) / (1 - η₁ * η₂)) ∧
        N₁ (ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ e₂ t) ≤ η₂ * ((R₂ + η₁ * R₁) / (1 - η₁ * η₂)) :=
  LinearSystems.small_gain A₁ B₁ C₁ A₂ B₂ C₂ D₂ hA₁ hB₁ hC₁ hA₂ hB₂ hC₂ hD₂ N₁ N₂ hN₁ hN₂ η₁ η₂ h₁
    h₂ hsmall

namespace SmallgainEx



/-- Helper (l12:ex:smallgain): `e^{[a]t} = [e^{at}]` for a `1 × 1` matrix. -/
theorem smallgain_expm (a t : ℝ) : expm !![a] t = !![Real.exp (a * t)] := by
  refine expm_eq_of_hasDerivAt_entries _ (fun s => !![Real.exp (a * s)]) ?_ ?_ t
  · ext i j
    fin_cases i; fin_cases j
    simp
  · intro i j s
    fin_cases i; fin_cases j
    have h := ((hasDerivAt_id s).const_mul a).exp
    simp only [id, mul_one] at h
    simpa [Matrix.mul_apply, mul_comm] using h

/-- Helper (l12:ex:smallgain): `‖M‖_∞ = |m₀₀|` for a `1 × 1` matrix. -/
theorem smallgain_matNormInf (M : Matrix (Fin 1) (Fin 1) ℝ) : matNormInf M = |M 0 0| := by
  simp [matNormInf]

/-- Helper (l12:ex:smallgain): `∫_0^c e^{-s} ds = 1 - e^{-c}`. -/
theorem smallgain_integral_exp (c : ℝ) :
    (∫ s in (0)..c, Real.exp (-1 * s)) = 1 - Real.exp (-c) := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun s => -Real.exp (-1 * s)) (fun x _ => ?_)
    ((by fun_prop : Continuous fun s : ℝ => Real.exp (-1 * s)).intervalIntegrable _ _)]
  · simp
    ring
  · have h := ((hasDerivAt_id' x).const_mul (-1)).exp.fun_neg
    convert h using 1
    ring

/-- Helper (l12:ex:smallgain): the sup norm of `![1]` is `1`. -/
theorem smallgain_norm_one : ‖(![1] : Fin 1 → ℝ)‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
  · fin_cases i; simp
  · have h := norm_le_pi_norm (![1] : Fin 1 → ℝ) 0
    simpa using h

end SmallgainEx

open SmallgainEx in
/-- `l12:ex:smallgain` `𝒢₁`: `ẋ = -x + e₁`, `y₁ = x`, gain `η₁ = 1`; `𝒢₂`: the static gain
`y₂ = ke₂`, `η₂ = |k|`. The loop is `ẋ = -x + r₁ + k(r₂ + x) = (k - 1)x + r₁ + kr₂`, BIBO stable iff
`k < 1`. The small-gain theorem certifies this for `|k| < 1`, and for `k ∈ [0, 1)` its condition is
exact; for `k ≤ -1` the loop is stable but the theorem does not see it.
DECISION: the static gain is a system with no state (`n = 0`) and `D₂ = [k]`; gains are least
uniform gain bounds (scalar signals, sup norm `= |·|`); the loop is the LTI system
`((k - 1), [1 k], 1, 0)` from `(r₁, r₂)` to `x`, BIBO in the approved sense. -/
theorem smallgain_example (k : ℝ) :
    let A₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![-1]
    let B₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let C₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    let A₂ : ℝ → Matrix (Fin 0) (Fin 0) ℝ := fun _ => 0
    let B₂ : ℝ → Matrix (Fin 0) (Fin 1) ℝ := fun _ => 0
    let C₂ : ℝ → Matrix (Fin 1) (Fin 0) ℝ := fun _ => 0
    let D₂ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![k]
    let Acl : Matrix (Fin 1) (Fin 1) ℝ := !![k - 1]
    let Bcl : Matrix (Fin 1) (Fin 2) ℝ := !![1, k]
    IsLeast {η | IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) (fun v => ‖v‖) (fun v => ‖v‖) η} 1 ∧
    IsLeast {η | IsUniformBIBOGainBound A₂ B₂ C₂ D₂ (fun v => ‖v‖) (fun v => ‖v‖) η} |k| ∧
    (∀ x r₁ r₂ : ℝ, -x + (r₁ + k * (r₂ + x)) = (k - 1) * x + r₁ + k * r₂) ∧
    (IsBIBOStable Acl Bcl (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ↔ k < 1) ∧
    (|k| < 1 → 1 * |k| < 1 ∧ k < 1) ∧
    (0 ≤ k → (1 * |k| < 1 ↔ k < 1)) ∧
    (k ≤ -1 → IsBIBOStable Acl Bcl (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ∧ ¬ (1 * |k| < 1)) := by
  intro A₁ B₁ C₁ A₂ B₂ C₂ D₂ Acl Bcl
  have hpwc : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ),
      IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => M) := fun M =>
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hpwc1 : IsPiecewiseContinuousOn (Set.Ici 0) (fun _ : ℝ => (![1] : Fin 1 → ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hH : ∀ t τ, ltvImpulseResponse A₁ B₁ C₁ t τ = !![Real.exp (-1 * (t - τ))] := by
    intro t τ
    simp only [ltvImpulseResponse, A₁, B₁, C₁, stm_const_eq_expm, smallgain_expm, one_mul,
      mul_one]
  have hint : ∀ t₀ t : ℝ, (∫ τ in t₀..t, Real.exp (-1 * (t - τ))) = 1 - Real.exp (-(t - t₀)) := by
    intro t₀ t
    rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-1 * s)) t, sub_self,
      smallgain_integral_exp]
  have hG1 : IsLeast
      {η | IsUniformBIBOGainBound A₁ B₁ C₁ (fun _ => 0) (fun v => ‖v‖) (fun v => ‖v‖) η} 1 := by
    constructor
    · have hβ : ∀ t₀ t : ℝ, 0 ≤ t₀ → t₀ ≤ t →
          (∫ τ in t₀..t, matNormInf (ltvImpulseResponse A₁ B₁ C₁ t τ)) ≤ 1 := by
        intro t₀ t _ _
        have e : ∀ τ, matNormInf (ltvImpulseResponse A₁ B₁ C₁ t τ) = Real.exp (-1 * (t - τ)) :=
          fun τ => by rw [hH, smallgain_matNormInf]; simp
        simp only [e]
        rw [hint]
        linarith [Real.exp_pos (-(t - t₀))]
      have h := (isUniformlyBIBOStable_iff_kernel_bound A₁ B₁ C₁ (fun _ => 0) (hpwc _) (hpwc _)
        (hpwc _) (hpwc _)).2 1 0 hβ (fun t _ => by simp [matNormInf])
      rw [add_zero] at h
      exact h
    · intro η hη
      have hy : ∀ t, 0 ≤ t → 1 - Real.exp (-t) ≤ η := by
        intro t ht
        have h := hη 0 le_rfl (fun _ => ![1]) hpwc1 1 (fun _ _ => smallgain_norm_one.le) t ht
        rw [mul_one] at h
        have hc := norm_le_pi_norm (ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) 0 (fun _ => ![1]) t) 0
        have hv : ltvZeroStateOutput A₁ B₁ C₁ (fun _ => 0) 0 (fun _ => ![1]) t 0 =
            1 - Real.exp (-t) := by
          simp only [ltvZeroStateOutput, zero_mulVec, add_zero, hH]
          have e : ∀ τ, (!![Real.exp (-1 * (t - τ))] *ᵥ (![1] : Fin 1 → ℝ)) =
              ![Real.exp (-1 * (t - τ))] := fun τ => by
            ext i; fin_cases i; simp [mulVec, dotProduct]
          simp only [e]
          rw [intervalIntegral_eval (fun i => ?_) 0]
          · simp only [Matrix.cons_val_zero]
            rw [hint, sub_zero]
          · fin_cases i
            simpa using (by fun_prop : Continuous fun τ : ℝ =>
              Real.exp (-1 * (t - τ))).intervalIntegrable 0 t
        rw [hv, Real.norm_eq_abs] at hc
        linarith [le_abs_self (1 - Real.exp (-t))]
      have hlim : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
        simpa using this
      exact le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 0] with t ht using hy t ht)
  have hout : ∀ (t₀ : ℝ) (u : ℝ → Fin 1 → ℝ) (t : ℝ),
      ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ u t = k • u t := by
    intro t₀ u t
    ext i; fin_cases i
    simp [ltvZeroStateOutput, ltvImpulseResponse, C₂, D₂, dotProduct]
  have hG2 : IsLeast
      {η | IsUniformBIBOGainBound A₂ B₂ C₂ D₂ (fun v => ‖v‖) (fun v => ‖v‖) η} |k| := by
    constructor
    · intro t₀ _ u _ M hM t ht
      change ‖ltvZeroStateOutput A₂ B₂ C₂ D₂ t₀ u t‖ ≤ |k| * M
      rw [hout, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM t ht) (abs_nonneg k)
    · intro η hη
      have h := hη 0 le_rfl (fun _ => ![1]) hpwc1 1 (fun _ _ => smallgain_norm_one.le) 0 le_rfl
      change ‖ltvZeroStateOutput A₂ B₂ C₂ D₂ 0 (fun _ => ![1]) 0‖ ≤ η * 1 at h
      rwa [hout, norm_smul, smallgain_norm_one, Real.norm_eq_abs, mul_one, mul_one] at h
  have hbibo : IsBIBOStable Acl Bcl (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 ↔ k < 1 := by
    rw [isBIBOStable_iff_integrableOn_matNormInf]
    have hm : (fun t => matNormInf ((1 : Matrix (Fin 1) (Fin 1) ℝ) * expm Acl t * Bcl)) =
        fun t => Real.exp ((k - 1) * t) * (1 + |k|) := by
      funext t
      simp only [Acl, Bcl, smallgain_expm, one_mul]
      simp [matNormInf, Fin.sum_univ_two, abs_mul]
      ring
    rw [hm]
    constructor
    · intro hf
      by_contra hk
      push Not at hk
      have hc : IntegrableOn (fun _ : ℝ => 1 + |k|) (Set.Ioi 0) :=
        hf.mono' aestronglyMeasurable_const
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 : 1 ≤ Real.exp ((k - 1) * t) := Real.one_le_exp (by nlinarith)
            nlinarith [abs_nonneg k])
      rw [integrableOn_const_iff] at hc
      simp at hc
      linarith [abs_nonneg k]
    · intro hk
      exact (integrableOn_exp_mul_Ioi (by linarith) 0).mul_const _
  refine ⟨hG1, hG2, fun x r₁ r₂ => by ring, hbibo,
    fun hk => ⟨by linarith, by linarith [le_abs_self k]⟩,
    fun hk => by rw [one_mul, abs_of_nonneg hk], fun hk => ⟨hbibo.2 (by linarith), ?_⟩⟩
  rw [one_mul, abs_of_neg (by linarith)]
  linarith

/-- `l12:cor:smallgainrobust` If `‖Φ(t, τ)‖₂ ≤ Me^{-μ(t - τ)}` (UES) and `‖F(t)‖₂ ≤ β` with
`β < μ/M`, then `ẋ = (A(t) + F(t))x + r` is uniformly BIBO stable from `r` to `x` with gain at most
`(M/μ)/(1 - βM/μ)`.
DECISION: UES as its transition-matrix bound, `μ > 0`; `A`, `F` piecewise continuous on `[0, ∞)`,
`‖F(t)‖₂ ≤ β` for `t ≥ 0`; the system from `r` to `x` is `B = C = I`, `D = 0`; the gain in the
`2`-norm. -/
theorem smallgain_robust (A F : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici 0) A) (hF : IsPiecewiseContinuousOn (Set.Ici 0) F)
    (M μ β : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ t τ : ℝ, 0 ≤ τ → τ ≤ t → matNorm2 (stm A t τ) ≤ M * Real.exp (-μ * (t - τ)))
    (hFβ : ∀ t : ℝ, 0 ≤ t → matNorm2 (F t) ≤ β) (hβ : β < μ / M) :
    IsUniformlyBIBOStable (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) ∧
    IsUniformBIBOGainBound (fun t => A t + F t) (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) (fun v => √(v ⬝ᵥ v))
      (fun v => √(v ⬝ᵥ v)) ((M / μ) / (1 - β * M / μ)) :=
  LinearSystems.isBIBOStable_feedback_of_small_gain A F hA hF M μ β hμ hΦ hFβ hβ

end LinearSystemsBook.Ch12

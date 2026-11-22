/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 10 (Stability of Linear Time-Invariant Systems)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label. The two definitions new with it
(`IsSchur`, `IsSemisimpleEigenvalue`) are in the library (module `Foundations/Spectrum`).

No standing assumption is recorded for the chapter. Conventions:
- `ẋ = Ax` is the Ch. 9 autonomous system with `f := fun x => A *ᵥ x` and `D := Set.univ`; its
  stability notions are the approved Ch. 9 ones (`IsLyapunovStable`, `IsAsymptoticallyStable`,
  `IsGloballyAsymptoticallyStable`, `IsExponentiallyStable`, `IsGloballyExponentiallyStable`),
  "unstable" is `¬ IsLyapunovStable`. "The solution `x(t)`" is any solution on `[0, ∞)`
  (`IsODESolutionOn f Set.univ (Set.Ici 0) x`, approved); where the book writes `e^{At}x₀` the
  statement does too (`expm A t *ᵥ x₀`);
- `x(t+1) = Ax(t)` is the Ch. 9 discrete-time system with the same `f`, solution `f^[t] x₀`, and
  the notions `IsLyapunovStableDT`, `IsAsymptoticallyStableDT`;
- `‖x‖₂` is `√(x ⬝ᵥ x)` (approved `conv-norms-Rn`), `‖M‖₂` the approved `matNorm2`; eigenvalues
  are `spectrum ℂ (toℂ A)` (approved `conv-eigenvalues`); `max_i Re λᵢ` is the `α` with
  `IsGreatest (re '' spectrum) α`; `λ_min(P)`, `λ_max(P)` of a symmetric `P` are `⨅ i, lam i`,
  `⨆ i, lam i` for an eigenvalue list with repetition `χ_P = ∏ (X - lam i)` (approved
  `conv-eigenvalue-lists`, as Ch. 9 `rayleigh_ritz`);
- the Lyapunov equation `AᵀP + PA = -Q` and the Stein equation `AᵀPA - P = -Q` are written out;
  "a unique `P = Pᵀ`" is uniqueness among symmetric solutions; `∫_0^∞ e^{Aᵀt}Qe^{At} dt` is the
  entrywise integral over `Set.Ioi 0` with integrability stated (as the approved `gramianInf`);
  `∑_k (Aᵀ)^kQA^k` is a `HasSum` (`conv-lyapunov-equation`);
- the nonlinear system of §10.8 follows the approved `conv-nonlinear-autonomous` with the
  smoothness the theorem states (`ContDiffOn ℝ 1 f D`), and its Jacobian is the approved `jacX`
  with no input (`Fin 0`);
- approximations `a ≈ 0.38` follow the approved `conv-approx`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Real
open Polynomial (X C)

namespace LinearSystemsBook.Ch10

open LinearSystems

variable {n : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 10.1 Stability and the matrix exponential -/

/-- `l10:pro:exponential` (part: (i)) The origin of `ẋ = Ax` is stable iff `‖e^{At}‖₂ ≤ M` for
some constant `M` and all `t ≥ 0`; in that case `‖x(t)‖₂ ≤ M‖x₀‖₂` for every `x₀`.
DECISION: "`x(t)`" is any solution on `[0, ∞)`; "in that case" is: for every such `M`. -/
theorem exponential_stable (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsLyapunovStable f Set.univ ↔ ∃ M : ℝ, ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M) ∧
    ∀ M : ℝ, (∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M) →
      ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.sqrt (x 0 ⬝ᵥ x 0) :=
  LinearSystems.isLyapunovStable_linear_iff_expm_bounded A

/-- `l10:pro:exponential` (part: (ii)) The origin is asymptotically stable iff
`‖e^{At}‖₂ → 0`; in that case every trajectory converges to the origin, so asymptotic stability
is global.
DECISION: "global" is `IsGloballyAsymptoticallyStable` on `D = ℝⁿ`. -/
theorem exponential_asymptotic (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔
      Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0)) ∧
    (IsAsymptoticallyStable f Set.univ →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
        Tendsto x atTop (𝓝 0)) ∧
      IsGloballyAsymptoticallyStable f Set.univ) :=
  LinearSystems.isAsymptoticallyStable_linear_iff_expm_tendsto A

/-- `l10:pro:exponential` (part: (iii)) If the origin is asymptotically stable it is globally
exponentially stable: there are `M ≥ 1`, `μ > 0` with `‖e^{At}‖₂ ≤ Me^{-μt}` for all `t ≥ 0`. -/
theorem exponential_exponential (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ ∧
    ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (-μ * t) :=
  LinearSystems.isGloballyExponentiallyStable_linear_of_asymptotic A h

/-- `l10:ex:familiar` For the harmonic oscillator `A = [0 1; -1 0]`, `e^{At}` is the rotation
`[cos t  sin t; -sin t  cos t]`, an orthogonal matrix, so `‖e^{At}‖₂ = 1` for every `t`: the
origin is stable with `M = 1` but not asymptotically stable, since `‖e^{At}‖₂ ↛ 0`. For
`A = [-1 0; 0 -2]`, `e^{At} = diag(e^{-t}, e^{-2t})`, whose induced norm is `e^{-t}`; it tends to
zero, the origin is asymptotically stable, and `‖e^{At}‖₂ ≤ e^{-t}` is the bound of
`l10:pro:exponential` (iii) with `M = 1`, `μ = 1`.
DECISION: "the larger diagonal entry `e^{-t}`" is stated for `t ≥ 0`. -/
theorem familiar_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    (∀ t, expm A₁ t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]) ∧
    (∀ t, (expm A₁ t)ᵀ * expm A₁ t = 1) ∧
    (∀ t, matNorm2 (expm A₁ t) = 1) ∧
    IsLyapunovStable (fun y => A₁ *ᵥ y) Set.univ ∧
    (∀ t, 0 ≤ t → matNorm2 (expm A₁ t) ≤ 1) ∧
    ¬ IsAsymptoticallyStable (fun y => A₁ *ᵥ y) Set.univ ∧
    ¬ Tendsto (fun t => matNorm2 (expm A₁ t)) atTop (𝓝 0) ∧
    (∀ t, expm A₂ t = Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)]) ∧
    (∀ t, 0 ≤ t → matNorm2 (expm A₂ t) = Real.exp (-t)) ∧
    Tendsto (fun t => matNorm2 (expm A₂ t)) atTop (𝓝 0) ∧
    IsAsymptoticallyStable (fun y => A₂ *ᵥ y) Set.univ ∧
    ∀ t, 0 ≤ t → matNorm2 (expm A₂ t) ≤ 1 * Real.exp (-1 * t) := by
  intro A₁ A₂
  have hA₁ : A₁ = !![0, -(-1); -1, 0] := by norm_num [A₁]
  have hE₁ : ∀ t, expm A₁ t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := fun t => by
    rw [hA₁, expm_rotation]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hN₁ : ∀ v : Fin 2 → ℝ, ∀ t, Real.sqrt ((expm A₁ t *ᵥ v) ⬝ᵥ (expm A₁ t *ᵥ v)) =
      Real.sqrt (v ⬝ᵥ v) := fun v t => by
    rw [hA₁, sqrt_expm_rotation_mulVec]; simp
  have he : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  have h1 : Real.sqrt ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0]) = 1 := by simp [dotProduct]
  have hM₁ : ∀ t, matNorm2 (expm A₁ t) = 1 := fun t =>
    matNorm2_eq_of_bound _ 1 (fun v => by rw [hN₁, one_mul]) ![1, 0] he (by rw [hN₁, one_mul])
  have hA₂ : A₂ = diagonal ![-1, -2] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hE₂ : ∀ t, expm A₂ t = Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)] := fun t => by
    rw [hA₂, expm_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  have hB₂ : ∀ t, 0 ≤ t → ∀ v : Fin 2 → ℝ,
      Real.sqrt ((expm A₂ t *ᵥ v) ⬝ᵥ (expm A₂ t *ᵥ v)) ≤ Real.exp (-t) * Real.sqrt (v ⬝ᵥ v) :=
    fun t ht v => by
      rw [hE₂]
      refine sqrt_diag_two_mulVec_le _ _ (Real.exp_pos _).le ?_ v
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith)
  have hM₂ : ∀ t, 0 ≤ t → matNorm2 (expm A₂ t) = Real.exp (-t) := fun t ht =>
    matNorm2_eq_of_bound _ _ (hB₂ t ht) ![1, 0] he (by
      rw [hE₂, h1, mul_one]
      simp [mulVec_diagonal, dotProduct, Real.sqrt_mul_self (Real.exp_pos _).le])
  have hlim : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine ⟨hE₁, fun t => ?_, hM₁, isLyapunovStable_linear_of_bound A₁ 1 fun v t _ => by
      rw [hN₁, one_mul], fun t _ => (hM₁ t).le, ?_, ?_, hE₂, hM₂, ?_, ?_, fun t ht => ?_⟩
  · have hT : A₁ᵀ = -A₁ := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [A₁]
    have hneg : expm (-A₁) t = expm A₁ (-t) := by
      unfold expm; rw [smul_neg, neg_smul]
    rw [expm_transpose, hT, hneg, ← expm_add, neg_add_cancel, expm_zero]
  · refine not_isAsymptoticallyStable_linear_of A₁ ![1, 0] fun h => ?_
    simp only [hN₁, h1] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · intro h
    simp only [hM₁] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hM₂ t ht]
  · exact isAsymptoticallyStable_linear_of_bound A₂ 1 1 one_pos fun v t ht => by
      rw [one_mul, neg_mul, one_mul]; exact hB₂ t ht v
  · rw [hM₂ t ht]; simp

/-! ### 10.2 Quadratic Lyapunov functions -/

/-- `l10:pro:qderivative` For `P = Pᵀ` and `V(x) = xᵀPx`, the derivative of `V` along the
trajectories of `ẋ = Ax` is `V̇(x) = xᵀ(AᵀP + PA)x`, and `AᵀP + PA` is symmetric. -/
theorem qderivative (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) :
    (∀ x : Fin n → ℝ, lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) (fun y => A *ᵥ y) x =
      x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x)) ∧
    (Aᵀ * P + P * A)ᵀ = Aᵀ * P + P * A :=
  LinearSystems.lieDeriv_quadForm_linear A P hP

/-- `l10:thm:quadratic` (part: (i)) Let `P = Pᵀ > 0` and `Q = -(AᵀP + PA)`. If `Q ≥ 0` the
origin of `ẋ = Ax` is stable, and `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) ‖x₀‖₂` for all `t ≥ 0` and all
`x₀`.
DECISION: `Q` is a variable with `AᵀP + PA = -Q`; `λ_min(P)`, `λ_max(P)` through an eigenvalue list
of `P` with repetition. -/
theorem quadratic_stable (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hQ : Q.PosSemidef) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) * Real.sqrt (x 0 ⬝ᵥ x 0) :=
  LinearSystems.isLyapunovStable_linear_of_lyapunov_eq A P Q hP hPQ lamP hlamP hQ

/-- `l10:thm:quadratic` (part: (ii)) If moreover `Q > 0` the origin is globally exponentially
stable, with `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-μt} ‖x₀‖₂`, `μ = λ_min(Q)/(2λ_max(P))`, for all
`t ≥ 0` and all `x₀`.
DECISION: as part (i); `λ_min(Q)` through an eigenvalue list of `Q`. -/
theorem quadratic_exponential (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i))) (hQ : Q.PosDef) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) :=
  LinearSystems.isGloballyExponentiallyStable_linear_of_lyapunov_eq A P Q hP hPQ lamP lamQ hlamP
    hlamQ hQ

/-- `l10:ex:identity` For `A = [-1 -2; 2 -1]` and `P = I`, `AᵀP + PA = -2I`, so `Q = 2I > 0`, and
`l10:thm:quadratic` (ii) (`λ_min(P) = λ_max(P) = 1`, `λ_min(Q) = 2`) gives
`‖x(t)‖₂ ≤ e^{-t}‖x₀‖₂`. The bound is exact: `A = -I + 2[0 -1; 1 0]`, a sum of commuting
matrices, `e^{At} = e^{-t}[cos 2t  -sin 2t; sin 2t  cos 2t]` and `‖x(t)‖₂ = e^{-t}‖x₀‖₂`. For
`A = [-2 1; 0 -3]`, `Aᵀ + A = [-4 1; 1 -6]` with `det = 23 > 0`, `tr = -10 < 0`, eigenvalues
`-5 ± √2`, so `Q = -(Aᵀ + A) > 0` with `λ_min(Q) = 5 - √2`; the origin is globally exponentially
stable with rate at least `μ = (5 - √2)/2 ≈ 1.79`. The eigenvalues of `A` are `-2`, `-3`, the true
decay rate is `2`, and the estimate is close but not sharp.
DECISION: "the true decay rate is `2`": a bound `Me^{-2t}` holds for some `M` and no bound with a
rate `μ > 2` does; "not sharp": `(5 - √2)/2 < 2`. -/
theorem identity_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -2; 2, -1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 0, -3]
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let f₁ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A₁ *ᵥ y
    let f₂ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A₂ *ᵥ y
    A₁ᵀ * 1 + 1 * A₁ = !![-2, 0; 0, -2] ∧ A₁ᵀ * 1 + 1 * A₁ = -((2 : ℝ) • 1) ∧
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C 1) * (X - C 1) ∧
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = (X - C 2) * (X - C 2) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f₁ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ Real.exp (-t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    A₁ = -1 + (2 : ℝ) • R ∧ (-1) * ((2 : ℝ) • R) = ((2 : ℝ) • R) * (-1) ∧
    (∀ t, expm A₁ t = Real.exp (-t) •
      !![Real.cos (2 * t), -Real.sin (2 * t); Real.sin (2 * t), Real.cos (2 * t)]) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f₁ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) = Real.exp (-t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    A₂ᵀ + A₂ = !![-4, 1; 1, -6] ∧ (A₂ᵀ + A₂).det = 23 ∧ (A₂ᵀ + A₂).trace = -10 ∧
    (A₂ᵀ + A₂).charpoly = (X - C (-5 + Real.sqrt 2)) * (X - C (-5 - Real.sqrt 2)) ∧
    (-(A₂ᵀ + A₂)).PosDef ∧
    (-(A₂ᵀ + A₂)).charpoly = (X - C (5 - Real.sqrt 2)) * (X - C (5 + Real.sqrt 2)) ∧
    IsGloballyExponentiallyStable f₂ Set.univ ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f₂ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.exp (-((5 - Real.sqrt 2) / 2) * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    |(5 - Real.sqrt 2) / 2 - 1.79| < 0.005 ∧
    spectrum ℂ (toℂ A₂) = {-2, -3} ∧
    (∃ M : ℝ, ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f₂ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-2 * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    (∀ μ : ℝ, 2 < μ → ¬ ∃ M : ℝ, ∀ x : ℝ → Fin 2 → ℝ,
      IsODESolutionOn f₂ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    (5 - Real.sqrt 2) / 2 < 2 := by
  intro A₁ A₂ R f₁ f₂
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2l : 1.41 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2u : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hA1T : A₁ᵀ = !![-1, 2; -2, -1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA2T : A₂ᵀ = !![-2, 0; 1, -3] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA1r : A₁ = !![-1, -2; 2, -1] := rfl
  have hN₁ : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f₁ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) = Real.exp (-t) * Real.sqrt (x 0 ⬝ᵥ x 0) := fun x hx t ht => by
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, hA1r, sqrt_expm_rotation_mulVec]
    simp
  have hS : A₂ᵀ + A₂ = !![-4, 1; 1, -6] := by
    rw [hA2T]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₂]
  have hSn : -(A₂ᵀ + A₂) = !![4, -1; -1, 6] := by
    rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hQpd : (-(A₂ᵀ + A₂)).PosDef := by
    rw [hSn]; exact posDef_fin_two_of _ _ _ (by norm_num) (by norm_num)
  have hQc : (-(A₂ᵀ + A₂)).charpoly = (X - C (5 - Real.sqrt 2)) * (X - C (5 + Real.sqrt 2)) := by
    refine charpoly_fin_two_eq_mul _ _ _ ?_ ?_
    · rw [hSn, trace_fin_two]; norm_num
    · rw [hSn, det_fin_two]; norm_num; nlinarith
  have h1c : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C 1) * (X - C 1) :=
    charpoly_fin_two_eq_mul _ _ _ (by simp; norm_num) (by simp)
  have hquad := isGloballyExponentiallyStable_linear_of_lyapunov_eq A₂ 1 (-(A₂ᵀ + A₂))
    PosDef.one (by simp) ![1, 1] ![5 - Real.sqrt 2, 5 + Real.sqrt 2]
    (by rw [h1c, Fin.prod_univ_two]; rfl) (by rw [hQc, Fin.prod_univ_two]; rfl) hQpd
  rw [ciSup_fin_two _ _ le_rfl, ciInf_fin_two _ _ le_rfl,
    ciInf_fin_two _ _ (by linarith)] at hquad
  have hE : ∀ t, expm A₂ t =
      !![Real.exp (-2 * t), Real.exp (-2 * t) - Real.exp (-3 * t); 0, Real.exp (-3 * t)] :=
    upperTri_expm
  refine ⟨?_, ?_, ?_, h1c, ?_, fun x hx t ht => (hN₁ x hx t ht).le, ?_, ?_, ?_, hN₁, hS, ?_, ?_,
    ?_, hQpd, hQc, hquad.1, fun x hx t ht => ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · rw [hA1T]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]
  · rw [hA1T]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]
  · rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact posDef_fin_two_of _ _ _ (by norm_num) (by norm_num)
  · exact charpoly_fin_two_eq_mul _ _ _ (by simp; norm_num)
      (by simp; norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁, R]
  · simp
  · intro t
    rw [hA1r, expm_rotation]; simp
  · rw [hS, det_fin_two]; norm_num
  · rw [hS, trace_fin_two]; norm_num
  · refine charpoly_fin_two_eq_mul _ _ _ ?_ ?_
    · rw [hS, trace_fin_two]; norm_num
    · rw [hS, det_fin_two]; norm_num; nlinarith
  · have := hquad.2 x hx t ht
    simpa using this
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · refine spectrum_toℂ_fin_two A₂ (-2) (-3) fun μ => ?_
    simp [A₂]
  · refine ⟨Real.sqrt 2 * 2, fun x hx t ht => ?_⟩
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
    have hb := sqrt_mulVec_le_of_abs_le (expm A₂ t) (Real.exp (-2 * t)) (fun i j => by
      have h23 : Real.exp (-(3 * t)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.2 (by linarith)
      have h3 := Real.exp_pos (-(3 * t))
      have h2 := Real.exp_pos (-(2 * t))
      rw [hE]
      fin_cases i <;> fin_cases j <;>
        simp only [neg_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one, of_apply, cons_val',
          cons_val_one, cons_val_fin_one, cons_val_zero, abs_zero, Real.abs_exp] <;>
        first | linarith | (rw [abs_le]; constructor <;> linarith)) (x 0)
    refine hb.trans (le_of_eq ?_)
    simp only [Nat.cast_ofNat]; ring
  · rintro μ hμ ⟨M, hM⟩
    refine false_of_exp_le_mul_exp 2 μ M hμ fun t ht => ?_
    have h := hM _ (isODESolutionOn_expm_mulVec A₂ ![1, 0]) t ht
    have hv : expm A₂ t *ᵥ ![1, 0] = Real.exp (-2 * t) • ![1, 0] := by
      rw [hE]; ext i; fin_cases i <;> simp [mulVec, dotProduct]
    simp only [expm_zero, one_mulVec, hv, sqrt_dotProduct_smul,
      abs_of_pos (Real.exp_pos _)] at h
    have h1 : Real.sqrt ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0]) = 1 := by simp [dotProduct]
    rw [h1] at h
    simpa using h

/-- `l10:ex:identityfails` For the companion matrix `A = [0 1; -2 -3]` of `ÿ + 3ẏ + 2y = 0` and
`P = I`, `AᵀP + PA = Aᵀ + A = [0 -1; -1 -6]` with `det = -1 < 0`: `Aᵀ + A` and `Q = -(Aᵀ + A)`
are indefinite. The derivative of `‖x‖₂²` along `ẋ = Ax` is `xᵀ(Aᵀ + A)x = -2x₁x₂ - 6x₂²`,
positive whenever `x₁x₂ < -3x₂²`, e.g. `2 > 0` at `x = (4, -1)`; so `‖x‖₂²` grows briefly along
the trajectory through `(4, -1)`, which first moves away from the origin and then turns toward it.
The system is nevertheless asymptotically stable, with eigenvalues `-1`, `-2`.
DECISION: "grows briefly" is: strictly increasing on some `[0, ε]`, `ε > 0`, for the solution
from `(4, -1)`; "then turns toward it" is its convergence to the origin. -/
theorem identityfails_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A *ᵥ y
    Aᵀ * 1 + 1 * A = !![0, -1; -1, -6] ∧ (Aᵀ + A).det = -1 ∧
    IsIndefinite (Aᵀ + A) ∧ IsIndefinite (-(Aᵀ + A)) ∧
    (∀ x, lieDeriv (fun y => y ⬝ᵥ y) f x = x ⬝ᵥ ((Aᵀ + A) *ᵥ x)) ∧
    (∀ x, lieDeriv (fun y => y ⬝ᵥ y) f x = -2 * x 0 * x 1 - 6 * x 1 ^ 2) ∧
    (∀ x : Fin 2 → ℝ, x 0 * x 1 < -3 * x 1 ^ 2 → 0 < lieDeriv (fun y => y ⬝ᵥ y) f x) ∧
    lieDeriv (fun y => y ⬝ᵥ y) f ![4, -1] = 2 ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 = ![4, -1] →
      (∃ ε : ℝ, 0 < ε ∧ StrictMonoOn (fun t => x t ⬝ᵥ x t) (Set.Icc 0 ε)) ∧
      Tendsto x atTop (𝓝 0)) ∧
    IsAsymptoticallyStable f Set.univ ∧ spectrum ℂ (toℂ A) = {-1, -2} := by
  intro A f
  have hV : (fun y : Fin 2 → ℝ => y ⬝ᵥ y) =
      fun y => y ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) := by
    funext y; rw [one_mulVec]
  have hL1 : ∀ x, lieDeriv (fun y => y ⬝ᵥ y) f x = x ⬝ᵥ ((Aᵀ + A) *ᵥ x) := fun x => by
    rw [hV, (lieDeriv_quadForm_linear A 1 transpose_one).1 x, mul_one, one_mul]
  have hL2 : ∀ x, lieDeriv (fun y => y ⬝ᵥ y) f x = -2 * x 0 * x 1 - 6 * x 1 ^ 2 := fun x => by
    rw [hL1]; simp [A, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hbd := companion_expm_bound
  have hAT : Aᵀ = !![0, -2; 1, -3] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, ?_, ?_, hL1, hL2, fun x hx => ?_, ?_, fun x hx h0 => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hAT]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [hAT]; simp [A, det_fin_two]; norm_num
  · refine ⟨⟨![4, -1], ?_⟩, ⟨![0, 1], ?_⟩⟩ <;>
      norm_num [hAT, A, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨⟨![0, 1], ?_⟩, ⟨![4, -1], ?_⟩⟩ <;>
      norm_num [hAT, A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hL2]; nlinarith [sq_nonneg (x 1)]
  · rw [hL2]; simp; norm_num
  · -- the solution from `(4, -1)` and the growth of `‖x‖²` near `t = 0`
    have hxe : ∀ t, 0 ≤ t → x t =
        ![7 * Real.exp (-t) - 3 * Real.exp (-t) ^ 2, -7 * Real.exp (-t) + 6 * Real.exp (-t) ^ 2] :=
      fun t ht => by
        have hb : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0, companion_expm, hb]
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s => (7 * Real.exp (-s) - 3 * Real.exp (-s) ^ 2) ^ 2 +
        (-7 * Real.exp (-s) + 6 * Real.exp (-s) ^ 2) ^ 2 := ⟨_, rfl⟩
    have hGc : Continuous G := by rw [hG]; fun_prop
    refine ⟨1 / 20, by norm_num, StrictMonoOn.congr (f₁ := G) ?_ (fun t ht => ?_)⟩
    · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 20)) hGc.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      have ha : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hGd : HasDerivAt G (2 * Real.exp (-t) ^ 2 * (7 - 6 * Real.exp (-t)) *
          (15 * Real.exp (-t) - 14)) t := by
        have := ((((ha.const_mul 7).sub ((ha.pow 2).const_mul 3)).pow 2).add
          (((ha.const_mul (-7)).add ((ha.pow 2).const_mul 6)).pow 2))
        rw [hG]
        convert this using 1
        simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
        ring
      rw [hGd.deriv]
      have hE : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hE1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith [ht.1])
      have hpos : 0 < Real.exp (-t) := Real.exp_pos _
      have h1 : 0 < 7 - 6 * Real.exp (-t) := by linarith
      have h2 : 0 < 15 * Real.exp (-t) - 14 := by linarith [ht.2]
      positivity
    · rw [hxe t ht.1, hG]
      simp [dotProduct, Fin.sum_univ_two]; ring
  · exact tendsto_zero_of_isODESolutionOn_of_bound A _ 1 one_pos hbd hx
  · exact isAsymptoticallyStable_linear_of_bound A _ 1 one_pos hbd
  · refine spectrum_toℂ_fin_two A (-1) (-2) fun μ => ?_
    simp [A]; ring

/-! ### 10.3 The Lyapunov equation -/

set_option maxHeartbeats 400000 in
-- the many concrete conjuncts (eigenvalue bounds, decay rates) exceed the default budget
/-- `l10:ex:solve` For `A = [0 1; -2 -3]` and `Q = I`, with `P = [p₁₁ p₁₂; p₁₂ p₂₂]`,
`AᵀP = [-2p₁₂  -2p₂₂; p₁₁ - 3p₁₂  p₁₂ - 3p₂₂]` and `PA = (AᵀP)ᵀ`; `AᵀP + PA = -I` reads
`-4p₁₂ = -1`, `-2p₂₂ + p₁₁ - 3p₁₂ = 0`, `2p₁₂ - 6p₂₂ = -1`, whose solution is
`P = [5/4 1/4; 1/4 1/4]`. This `P` is positive definite (`p₁₁ = 5/4 > 0`, `det P = 1/4 > 0`), its
eigenvalues solve `λ² - (3/2)λ + 1/4 = 0`, `λ_min(P) = (3 - √5)/4 ≈ 0.191`,
`λ_max(P) = (3 + √5)/4 ≈ 1.309`, and `l10:thm:quadratic` (ii) with `λ_min(Q) = 1` gives
`‖x(t)‖₂ ≤ ((3 + √5)/2) e^{-((3 - √5)/2)t} ‖x₀‖₂ ≈ 2.62 e^{-0.38t} ‖x₀‖₂`: the origin is globally
exponentially stable. Some overshoot constant `M > 1` is unavoidable (trajectories leave the ball
they start in); the rate `0.38` is well short of the true rate `1`.
DECISION: "`M > 1` is unavoidable": every bound `Me^{-μt}`, `μ > 0`, valid for all solutions has
`M > 1`, and some trajectory leaves its starting ball; "the true rate `1`": a bound `Me^{-t}` holds
for some `M` and none with a rate `μ > 1` does. -/
theorem solve_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A *ᵥ y
    (∀ p₁₁ p₁₂ p₂₂ : ℝ,
      Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] =
        !![-2 * p₁₂, -2 * p₂₂; p₁₁ - 3 * p₁₂, p₁₂ - 3 * p₂₂] ∧
      !![p₁₁, p₁₂; p₁₂, p₂₂] * A = (Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂])ᵀ ∧
      (Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] + !![p₁₁, p₁₂; p₁₂, p₂₂] * A = -1 ↔
        -4 * p₁₂ = -1 ∧ -2 * p₂₂ + p₁₁ - 3 * p₁₂ = 0 ∧ 2 * p₁₂ - 6 * p₂₂ = -1)) ∧
    (∀ P' : Matrix (Fin 2) (Fin 2) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -1 → P' = P) ∧
    Aᵀ * P + P * A = -1 ∧ P.PosDef ∧ 0 < P 0 0 ∧ P.det = 1 / 4 ∧
    P.charpoly = X ^ 2 - C (3 / 2) * X + C (1 / 4) ∧
    P.charpoly = (X - C ((3 - Real.sqrt 5) / 4)) * (X - C ((3 + Real.sqrt 5) / 4)) ∧
    |(3 - Real.sqrt 5) / 4 - 0.191| < 0.0005 ∧ |(3 + Real.sqrt 5) / 4 - 1.309| < 0.0005 ∧
    Real.sqrt (((3 + Real.sqrt 5) / 4) / ((3 - Real.sqrt 5) / 4)) = (3 + Real.sqrt 5) / 2 ∧
    1 / (2 * ((3 + Real.sqrt 5) / 4)) = (3 - Real.sqrt 5) / 2 ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ (3 + Real.sqrt 5) / 2 *
        Real.exp (-((3 - Real.sqrt 5) / 2) * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    |(3 + Real.sqrt 5) / 2 - 2.62| < 0.005 ∧ |(3 - Real.sqrt 5) / 2 - 0.38| < 0.005 ∧
    IsGloballyExponentiallyStable f Set.univ ∧
    (∀ M μ : ℝ, 0 < μ → (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) →
      1 < M) ∧
    (∃ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x ∧
      ∃ t, 0 < t ∧ x 0 ⬝ᵥ x 0 < x t ⬝ᵥ x t) ∧
    (∃ M : ℝ, ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-1 * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    (∀ μ : ℝ, 1 < μ → ¬ ∃ M : ℝ, ∀ x : ℝ → Fin 2 → ℝ,
      IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    (3 - Real.sqrt 5) / 2 < 1 := by
  intro A P f
  have hs5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs5l : 2.236 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5u : Real.sqrt 5 < 2.2361 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hAT : Aᵀ = !![0, -2; 1, -3] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hpart1 : ∀ p₁₁ p₁₂ p₂₂ : ℝ,
      Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] =
        !![-2 * p₁₂, -2 * p₂₂; p₁₁ - 3 * p₁₂, p₁₂ - 3 * p₂₂] ∧
      !![p₁₁, p₁₂; p₁₂, p₂₂] * A = (Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂])ᵀ ∧
      (Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] + !![p₁₁, p₁₂; p₁₂, p₂₂] * A = -1 ↔
        -4 * p₁₂ = -1 ∧ -2 * p₂₂ + p₁₁ - 3 * p₁₂ = 0 ∧ 2 * p₁₂ - 6 * p₂₂ = -1) := by
    intro p₁₁ p₁₂ p₂₂
    have h1 : Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] =
        !![-2 * p₁₂, -2 * p₂₂; p₁₁ - 3 * p₁₂, p₁₂ - 3 * p₂₂] := by
      rw [hAT]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    have h2 : !![p₁₁, p₁₂; p₁₂, p₂₂] * A =
        !![-2 * p₁₂, p₁₁ - 3 * p₁₂; -2 * p₂₂, p₁₂ - 3 * p₂₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
    refine ⟨h1, ?_, ?_⟩
    · rw [h1, h2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    · rw [h1, h2, ← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, neg_mul, Fin.isValue, Matrix.add_apply, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, Matrix.neg_apply, one_apply_eq, cons_val_one, ne_eq,
        zero_ne_one, not_false_eq_true, one_apply_ne, neg_zero, one_ne_zero, neg_inj]
      constructor
      · rintro ⟨⟨a, b⟩, c, d⟩; refine ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨a, b, c⟩; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hPeq : Aᵀ * P + P * A = -1 := ((hpart1 _ _ _).2.2).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have huniq : ∀ P' : Matrix (Fin 2) (Fin 2) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -1 → P' = P := by
    intro P' hs h
    have h10 : P' 1 0 = P' 0 1 := by
      have := congrFun (congrFun hs 0) 1; simpa using this
    have he : P' = !![P' 0 0, P' 0 1; P' 0 1, P' 1 1] := by
      conv_lhs => rw [eta_fin_two P']
      rw [h10]
    rw [he] at h ⊢
    obtain ⟨a, b, c⟩ := ((hpart1 _ _ _).2.2).1 h
    have e1 : P' 0 1 = 1 / 4 := by linarith
    have e2 : P' 1 1 = 1 / 4 := by linarith
    have e3 : P' 0 0 = 5 / 4 := by linarith
    rw [e1, e2, e3]
  have hPpd : P.PosDef := posDef_fin_two_of _ _ _ (by norm_num) (by norm_num)
  have hPc : P.charpoly = (X - C ((3 - Real.sqrt 5) / 4)) * (X - C ((3 + Real.sqrt 5) / 4)) := by
    refine charpoly_fin_two_eq_mul _ _ _ ?_ ?_
    · simp [P, trace_fin_two]; ring
    · simp [P, det_fin_two]; ring_nf; nlinarith
  have hratio : Real.sqrt (((3 + Real.sqrt 5) / 4) / ((3 - Real.sqrt 5) / 4)) =
      (3 + Real.sqrt 5) / 2 := by
    rw [show ((3 + Real.sqrt 5) / 4) / ((3 - Real.sqrt 5) / 4) = ((3 + Real.sqrt 5) / 2) ^ 2 by
      rw [div_eq_iff (by linarith)]; nlinarith]
    exact Real.sqrt_sq (by positivity)
  have hmu : 1 / (2 * ((3 + Real.sqrt 5) / 4)) = (3 - Real.sqrt 5) / 2 := by
    rw [div_eq_iff (by positivity)]; nlinarith
  have hquad := isGloballyExponentiallyStable_linear_of_lyapunov_eq A P 1 hPpd (by rw [hPeq])
    ![(3 - Real.sqrt 5) / 4, (3 + Real.sqrt 5) / 4] ![1, 1]
    (by rw [hPc, Fin.prod_univ_two]; rfl)
    (by rw [Fin.prod_univ_two]; exact charpoly_fin_two_eq_mul _ _ _ (by simp; norm_num) (by simp))
    PosDef.one
  rw [ciSup_fin_two _ _ (by linarith), ciInf_fin_two _ _ (by linarith),
    ciInf_fin_two _ _ le_rfl, hratio] at hquad
  have hif := identityfails_example.2.2.2.2.2.2.2.2.1
  have hgrow : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      x 0 = ![4, -1] → ∃ t, 0 < t ∧ x 0 ⬝ᵥ x 0 < x t ⬝ᵥ x t := fun x hx h0 => by
    obtain ⟨ε, hε, hmono⟩ := (hif x hx h0).1
    exact ⟨ε, hε, hmono ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε⟩
  have hv : ∀ t, expm A t *ᵥ ![1, -1] = Real.exp (-1 * t) • ![1, -1] := fun t => by
    rw [companion_expm]
    ext i; fin_cases i <;> simp [mulVec, dotProduct] <;> ring
  refine ⟨hpart1, huniq, hPeq, hPpd, by norm_num [P], by simp [P, det_fin_two]; norm_num, ?_, hPc,
    ?_, ?_, hratio, hmu, fun x hx t ht => ?_, ?_, ?_, hquad.1, ?_,
    ⟨_, isODESolutionOn_expm_mulVec A ![4, -1],
      hgrow _ (isODESolutionOn_expm_mulVec A ![4, -1]) (by simp [expm_zero])⟩,
    ⟨8 * Real.sqrt 2, fun x hx t ht => ?_⟩, ?_, by linarith⟩
  · rw [charpoly_fin_two, show P.trace = 3 / 2 by simp [P, trace_fin_two]; norm_num,
      show P.det = 1 / 4 by simp [P, det_fin_two]; norm_num]
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · have := hquad.2 x hx t ht
    rwa [hmu] at this
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · intro M μ hμ hM
    obtain ⟨t, ht, hlt⟩ := hgrow _ (isODESolutionOn_expm_mulVec A ![4, -1]) (by simp [expm_zero])
    have hb := hM _ (isODESolutionOn_expm_mulVec A ![4, -1]) t ht.le
    simp only [expm_zero, one_mulVec] at hb hlt
    have hs := Real.sqrt_lt_sqrt (dotProduct_self_nonneg_real _) hlt
    have h0 : 0 < Real.sqrt ((![4, -1] : Fin 2 → ℝ) ⬝ᵥ ![4, -1]) :=
      Real.sqrt_pos.2 (by norm_num [dotProduct])
    have hE : Real.exp (-μ * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    by_contra hM1
    push Not at hM1
    have : M * Real.exp (-μ * t) < 1 := by
      rcases le_or_gt M 0 with h | h
      · nlinarith [Real.exp_pos (-μ * t)]
      · nlinarith [Real.exp_pos (-μ * t)]
    nlinarith
  · rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
    exact companion_expm_bound _ t ht
  · rintro μ hμ ⟨M, hM⟩
    refine false_of_exp_le_mul_exp 1 μ M hμ fun t ht => ?_
    have h := hM _ (isODESolutionOn_expm_mulVec A ![1, -1]) t ht
    simp only [expm_zero, one_mulVec, hv, sqrt_dotProduct_smul,
      abs_of_pos (Real.exp_pos _)] at h
    have h0 : 0 < Real.sqrt ((![1, -1] : Fin 2 → ℝ) ⬝ᵥ ![1, -1]) :=
      Real.sqrt_pos.2 (by norm_num [dotProduct])
    exact le_of_mul_le_mul_right h h0

/-- `l10:thm:lyapunov` (part: equivalence) The origin of `ẋ = Ax` is asymptotically stable iff
for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with `AᵀP + PA = -Q`, and this `P` is positive
definite.
DECISION: `Q.PosDef` includes symmetry; uniqueness among symmetric solutions. -/
theorem lyapunov_lti (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ ↔
      ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
        ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P + P * A = -Q) ∧ P.PosDef ∧
          ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -Q → P' = P :=
  LinearSystems.isAsymptoticallyStable_linear_iff_lyapunov_eq A

/-- `l10:thm:lyapunov` (part: integral formula) When the origin is asymptotically stable, the
solution is `P = ∫_0^∞ e^{Aᵀt} Q e^{At} dt`.
DECISION: the integral is entrywise over `(0, ∞)`, with the integrability of every entry stated;
"the solution is given by" is: the integral is a symmetric solution and every symmetric solution
equals it. -/
theorem lyapunov_integral (A Q : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) (hQ : Q.PosDef) :
    (∀ i j, IntegrableOn (fun t => (expm Aᵀ t * Q * expm A t) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j)ᵀ =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) ∧
    Aᵀ * (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) +
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) * A = -Q ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P → Aᵀ * P + P * A = -Q →
      P = Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j :=
  LinearSystems.lyapunov_eq_solution_integral A Q h hQ

/-- `l10:ex:integral` For `A = diag(-1, -2)` and `Q = I` the integrand is
`e^{Aᵀt}e^{At} = diag(e^{-2t}, e^{-4t})`, `P = diag(1/2, 1/4)` and `AᵀP + PA = 2AP = -I`. For the
Jordan block `A = [-1 1; 0 -1]`, `e^{At} = e^{-t}[1 t; 0 1]`, the integrand is
`e^{-2t}[1 t; t 1 + t²]`, the integrals `∫_0^∞ e^{-2t} = 1/2`, `∫_0^∞ te^{-2t} = 1/4`,
`∫_0^∞ (1 + t²)e^{-2t} = 1/2 + 1/4 = 3/4` give `P = [1/2 1/4; 1/4 3/4]`,
`AᵀP + PA = [-1/2 -1/4; 1/4 -1/2] + [-1/2 1/4; -1/4 -1/2] = -I`, and `det P = 5/16 > 0`, `P > 0`.
DECISION: integrals over `(0, ∞)`, integrability of every integrand stated. -/
theorem integral_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 4]
    let PJ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 4; 1 / 4, 3 / 4]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ t, expm Aᵀ t * Q * expm A t = !![Real.exp (-2 * t), 0; 0, Real.exp (-4 * t)]) ∧
    (∀ i j : Fin 2, IntegrableOn (fun t : ℝ => (expm Aᵀ t * Q * expm A t) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi (0 : ℝ), (expm Aᵀ t * Q * expm A t) i j) = P ∧
    Aᵀ * P + P * A = 2 • (A * P) ∧ 2 • (A * P) = -1 ∧
    (∀ t, expm J t = Real.exp (-t) • !![1, t; 0, 1]) ∧
    (∀ t, expm Jᵀ t * Q * expm J t = Real.exp (-2 * t) • !![1, t; t, 1 + t ^ 2]) ∧
    IntegrableOn (fun t => Real.exp (-2 * t)) (Set.Ioi 0) ∧
    IntegrableOn (fun t => t * Real.exp (-2 * t)) (Set.Ioi 0) ∧
    IntegrableOn (fun t => (1 + t ^ 2) * Real.exp (-2 * t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, Real.exp (-2 * t)) = 1 / 2 ∧
    (∫ t in Set.Ioi 0, t * Real.exp (-2 * t)) = 1 / 4 ∧
    (∫ t in Set.Ioi 0, (1 + t ^ 2) * Real.exp (-2 * t)) = 1 / 2 + 1 / 4 ∧
    (1 / 2 + 1 / 4 : ℝ) = 3 / 4 ∧
    (∀ i j : Fin 2, IntegrableOn (fun t : ℝ => (expm Jᵀ t * Q * expm J t) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi (0 : ℝ), (expm Jᵀ t * Q * expm J t) i j) = PJ ∧
    Jᵀ * PJ = !![-1 / 2, -1 / 4; 1 / 4, -1 / 2] ∧ PJ * J = !![-1 / 2, 1 / 4; -1 / 4, -1 / 2] ∧
    Jᵀ * PJ + PJ * J = -1 ∧ PJ.det = 5 / 16 ∧ PJ.PosDef := by
  intro A J P PJ Q
  have hA : A = diagonal ![-1, -2] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hAT : Aᵀ = A := by rw [hA, diagonal_transpose]
  have hEA : ∀ t, expm A t = diagonal ![Real.exp (-t), Real.exp (-2 * t)] := fun t => by
    rw [hA, expm_diagonal]; congr 1; funext i; fin_cases i <;> simp
  have h1 : ∀ t, expm Aᵀ t * Q * expm A t = !![Real.exp (-2 * t), 0; 0, Real.exp (-4 * t)] :=
    fun t => by
      rw [hAT, hEA, Matrix.mul_one, diagonal_mul_diagonal, diagonal_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.exp_add]
      ring_nf
  -- integrals of the scalar functions
  have i2 := integral_poly_mul_exp_neg_two (1 / 2) 0 0 (fun t _ => by norm_num)
  have i2' : IntegrableOn (fun t : ℝ => Real.exp (-2 * t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-2 * t)) = 1 / 2 := by
    convert i2 using 3 <;> norm_num
  have it := integral_poly_mul_exp_neg_two (1 / 4) (1 / 2) 0 (fun t ht => by nlinarith)
  have it' : IntegrableOn (fun t : ℝ => t * Real.exp (-2 * t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-2 * t)) = 1 / 4 := by
    convert it using 3 <;> norm_num
  have iq := integral_poly_mul_exp_neg_two (3 / 4) (1 / 2) (1 / 2) (fun t ht => by nlinarith)
  have iq' : IntegrableOn (fun t : ℝ => (1 + t ^ 2) * Real.exp (-2 * t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2) * Real.exp (-2 * t)) = 1 / 2 + 1 / 4 := by
    convert iq using 3 <;> norm_num
  have i4 : IntegrableOn (fun t : ℝ => Real.exp (-4 * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have i4v : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-4 * t)) = 1 / 4 := by
    rw [integral_exp_mul_Ioi (by norm_num)]; norm_num
  clear i2 it iq
  have n2 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * t))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * t))) = 1 / 2 := by simpa only [neg_mul] using i2'
  have nt : IntegrableOn (fun t : ℝ => t * Real.exp (-(2 * t))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(2 * t))) = 1 / 4 := by simpa only [neg_mul] using it'
  have nq : IntegrableOn (fun t : ℝ => (1 + t ^ 2) * Real.exp (-(2 * t))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2) * Real.exp (-(2 * t))) = 3 / 4 := by
    have := iq'; norm_num only [neg_mul] at this; exact this
  have n4 : IntegrableOn (fun t : ℝ => Real.exp (-(4 * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using i4
  have n4v : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(4 * t))) = 1 / 4 := by
    simpa only [neg_mul] using i4v
  have hJT : Jᵀ = !![-1, 0; 1, -1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hEJ : ∀ t, expm J t = Real.exp (-t) • !![1, t; 0, 1] := by
    refine expm_eq_of_hasDerivAt_entries _ _ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j s
      have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := by
        simpa using hasDerivAt_exp_const_mul (-1) s
      fin_cases i <;> fin_cases j
      · exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
      · exact ((h1.mul (hasDerivAt_id s)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
      · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
      · exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
  have hJ : ∀ t, expm Jᵀ t * Q * expm J t = Real.exp (-2 * t) • !![1, t; t, 1 + t ^ 2] :=
    fun t => by
      have htr : (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; t, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [← expm_transpose, hEJ, Matrix.mul_one, transpose_smul, htr, smul_mul_smul_comm,
        ← Real.exp_add, show -t + -t = -2 * t by ring, mul_fin_two]
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  have hJent : ∀ t, (expm Jᵀ t * Q * expm J t) =
      !![Real.exp (-2 * t), t * Real.exp (-2 * t);
        t * Real.exp (-2 * t), (1 + t ^ 2) * Real.exp (-2 * t)] := fun t => by
    rw [hJ]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  refine ⟨h1, ?_, ?_, ?_, ?_, hEJ, hJ, i2'.1, it'.1, iq'.1, i2'.2, it'.2, iq'.2, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simp only [h1]
    fin_cases i <;> fin_cases j <;> simp [n2.1, n4]
  · ext i j; simp only [of_apply, h1]
    fin_cases i <;> fin_cases j <;> norm_num [n2.2, n4v, P]
  · rw [hAT, two_smul]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P]
  · intro i j; simp only [hJent]
    fin_cases i <;> fin_cases j <;> simp [n2.1, nt.1, nq.1]
  · ext i j; simp only [of_apply, hJent]
    fin_cases i <;> fin_cases j <;> norm_num [n2.2, nt.2, nq.2, PJ]
  · rw [hJT]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [PJ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, PJ]
  · rw [hJT]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, PJ]
  · simp [PJ, det_fin_two]; norm_num
  · exact posDef_fin_two_of _ _ _ (by norm_num) (by norm_num)

/-- `l10:pro:operator` Let `A ∈ ℝⁿˣⁿ` have eigenvalues `λ₁, …, λₙ` (with repetition) and
`ℒ(P) = AᵀP + PA` on `ℂⁿˣⁿ`. The eigenvalues of `ℒ`, with repetition, are the `n²` numbers
`λᵢ + λⱼ`. Consequently `ℒ` is invertible, so that `AᵀP + PA = -Q` has exactly one solution for
every `Q ∈ ℂⁿˣⁿ`, iff `λᵢ + λⱼ ≠ 0` for all `i, j`.
DECISION: `ℒ` is the `ℂ`-linear map `P ↦ (toℂ A)ᵀP + P(toℂ A)` (`LinearMap.mulLeft` +
`LinearMap.mulRight`); its eigenvalues with repetition are the roots of `LinearMap.charpoly ℒ`
(approved `conv-eigenvalue-lists`), indexed by `(i, j) ∈ Fin n × Fin n`; "invertible" is
`IsUnit ℒ`. -/
theorem lyapunov_operator (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : (toℂ A).charpoly = ∏ i, (X - C (lam i))) :
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.mulLeft ℂ (toℂ A)ᵀ + LinearMap.mulRight ℂ (toℂ A)
    (∀ P, L P = (toℂ A)ᵀ * P + P * toℂ A) ∧
    L.charpoly = ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) ∧
    (IsUnit L ↔ ∀ i j, lam i + lam j ≠ 0) ∧
    ((∀ Q : Matrix (Fin n) (Fin n) ℂ, ∃! P : Matrix (Fin n) (Fin n) ℂ,
      (toℂ A)ᵀ * P + P * toℂ A = -Q) ↔ ∀ i j, lam i + lam j ≠ 0) :=
  LinearSystems.charpoly_lyapunovOperator A lam hlam

/-- `l10:pro:instability` Suppose `P = Pᵀ` satisfies `AᵀP + PA = -Q` with `Q > 0`, and `P` has a
negative eigenvalue. Then the origin of `ẋ = Ax` is unstable; in fact there are initial states
arbitrarily close to the origin whose trajectories satisfy `‖x(t)‖₂ → ∞`.
DECISION: "a negative eigenvalue" is a real `μ < 0` in `spectrum ℂ (toℂ P)`; "arbitrarily close":
in every ball `‖x₀‖₂ < δ`, with a solution from `x₀` and every solution from it unbounded. -/
theorem lyapunov_instability (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (hQ : Q.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q)
    (hneg : ∃ μ : ℝ, μ < 0 ∧ (μ : ℂ) ∈ spectrum ℂ (toℂ P)) :
    ¬ IsLyapunovStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ δ : ℝ, 0 < δ → ∃ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ ∧
      (∃ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x → x 0 = x₀ →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop :=
  LinearSystems.not_isLyapunovStable_linear_of_lyapunov_eq A P Q hP hQ hPQ hneg

/-- `l10:ex:detect` For `A = diag(1, -2)` and `Q = I` the Lyapunov equation is diagonal,
`2λᵢpᵢᵢ = -1`, with solution `P = diag(-1/2, 1/4)`; the off-diagonal entries vanish since
`(λ₁ + λ₂)p₁₂ = 0`, `λ₁ + λ₂ = -1 ≠ 0`. The solution is unique, as `l10:pro:operator` predicts from
`λᵢ + λⱼ ∈ {2, -1, -4}`, and has the negative eigenvalue `-1/2`; the origin is unstable, and
`x(t) = (e^t x₀₁, e^{-2t} x₀₂)` grows without bound whenever `x₀₁ ≠ 0`.
DECISION: uniqueness among all real matrices. The general claims at the end of the example are
`detect_lyapunov_unique` and `detect_inertia`. -/
theorem detect_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -2]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 2, 0; 0, 1 / 4]
    let lam : Fin 2 → ℂ := ![1, -2]
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A *ᵥ y
    (∀ P' : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * P' + P' * A = -1 ↔
      2 * 1 * P' 0 0 = -1 ∧ 2 * (-2) * P' 1 1 = -1 ∧
      (1 + -2) * P' 0 1 = 0 ∧ (1 + -2) * P' 1 0 = 0) ∧
    Aᵀ * P + P * A = -1 ∧
    (∀ P' : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * P' + P' * A = -1 → P' = P) ∧
    (toℂ A).charpoly = ∏ i, (X - C (lam i)) ∧
    {s : ℂ | ∃ i j, s = lam i + lam j} = {2, -1, -4} ∧
    ((-1 / 2 : ℝ) : ℂ) ∈ spectrum ℂ (toℂ P) ∧
    ¬ IsLyapunovStable f Set.univ ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      x t = ![Real.exp t * x 0 0, Real.exp (-2 * t) * x 0 1]) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 0 ≠ 0 →
      Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop) := by
  intro A P lam f
  have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hiff : ∀ P' : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * P' + P' * A = -1 ↔
      2 * 1 * P' 0 0 = -1 ∧ 2 * (-2) * P' 1 1 = -1 ∧
      (1 + -2) * P' 0 1 = 0 ∧ (1 + -2) * P' 1 0 = 0 := fun P' => by
    have hs : Aᵀ * P' + P' * A = !![2 * 1 * P' 0 0, (1 + -2) * P' 0 1;
        (1 + -2) * P' 1 0, 2 * (-2) * P' 1 1] := by
      conv_lhs => rw [eta_fin_two P']
      rw [hAT]; ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> ring
    rw [hs, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Fin.isValue, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Matrix.neg_apply, one_apply_eq, cons_val_one, ne_eq, zero_ne_one,
      not_false_eq_true, one_apply_ne, neg_zero, one_ne_zero]
    tauto
  have hA : A = diagonal ![1, -2] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hE : ∀ t, expm A t = diagonal ![Real.exp t, Real.exp (-2 * t)] := fun t => by
    rw [hA, expm_diagonal]; congr 1; funext i; fin_cases i <;> simp
  have hx : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      x t = ![Real.exp t * x 0 0, Real.exp (-2 * t) * x 0 1] := fun x hx t ht => by
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, hE]
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  have hgrow : ∀ c : ℝ, c ≠ 0 → ∀ d : ℝ, Tendsto (fun t => Real.sqrt
      ((![Real.exp t * c, Real.exp (-2 * t) * d] : Fin 2 → ℝ) ⬝ᵥ
        ![Real.exp t * c, Real.exp (-2 * t) * d])) atTop atTop := fun c hc d => by
    have h1 : Tendsto (fun t => Real.exp t * |c|) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_mul_const (abs_pos.2 hc)
    refine tendsto_atTop_mono (fun t => ?_) h1
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp t * |c|)]
    refine Real.sqrt_le_sqrt ?_
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    rw [mul_pow, sq_abs]
    nlinarith [mul_self_nonneg (Real.exp (-2 * t) * d)]
  refine ⟨hiff, (hiff _).2 ⟨by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P]⟩,
    fun P' h => ?_, ?_, ?_, ?_, ?_, hx, fun x hx' h0 => ?_⟩
  · obtain ⟨a, b, c, d⟩ := (hiff P').1 h
    rw [eta_fin_two P']
    ext i j; fin_cases i <;> fin_cases j <;> simp [P] <;> linarith
  · rw [Fin.prod_univ_two]
    refine charpoly_fin_two_eq_mul _ _ _ ?_ ?_
    · simp [toℂ, A, trace_fin_two, lam]
    · simp [toℂ, A, det_fin_two, lam]
  · ext s
    simp only [Set.mem_ofPred_eq, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      lam, cons_val_zero, cons_val_one]
    constructor
    · rintro ((h | h) | (h | h)) <;> rw [h] <;> norm_num
    · rintro (h | h | h) <;> rw [h]
      · left; left; norm_num
      · left; right; norm_num
      · right; right; norm_num
  · rw [mem_spectrum_fin_two_iff]
    simp [toℂ, P]
  · refine not_isLyapunovStable_linear_of_unbounded A ![1, 0] fun B => ?_
    obtain ⟨t, ht⟩ := ((hgrow 1 one_ne_zero 0).eventually (eventually_gt_atTop B)).and
      (eventually_ge_atTop 0) |>.exists
    refine ⟨t, ht.2, ?_⟩
    have := hx _ (isODESolutionOn_expm_mulVec A ![1, 0]) t ht.2
    simp only [expm_zero, one_mulVec] at this
    rw [this]
    simpa using ht.1
  · refine (hgrow (x 0 0) h0 (x 0 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hx x hx' t ht]

/-- `l10:ex:detect` (part: (a) general uniqueness) More generally, for an `A` with
`λᵢ + λⱼ ≠ 0` for all `i, j`, the Lyapunov equation `AᵀP + PA = -I` has a unique solution.
DECISION: for every real `n × n` matrix with an eigenvalue list given by `charpoly` (approved
`conv-lyapunov-equation`); uniqueness among all real matrices. -/
theorem detect_lyapunov_unique (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) (hsum : ∀ i j, mu i + mu j ≠ 0) :
    ∃! P : Matrix (Fin n) (Fin n) ℝ, Aᵀ * P + P * A = -1 := by
  have hu := ((charpoly_lyapunovOperator A mu hmu).2.2.2).2 hsum
  let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mulLeft ℝ Aᵀ + LinearMap.mulRight ℝ A
  have hL : ∀ P, L P = Aᵀ * P + P * A := fun P => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hP
    rw [hL] at hP
    obtain ⟨P0, -, hP0⟩ := hu 0
    have h1 : toℂ P = P0 := hP0 _ (by
      change (toℂ A)ᵀ * toℂ P + toℂ P * toℂ A = -0
      rw [← toℂ_transpose, ← toℂ_mul, ← toℂ_mul, neg_zero]
      have : toℂ (Aᵀ * P) + toℂ (P * A) = toℂ (Aᵀ * P + P * A) := by
        ext i j; simp [toℂ]
      rw [this, hP]; ext i j; simp [toℂ])
    have h2 : toℂ (0 : Matrix (Fin n) (Fin n) ℝ) = P0 := hP0 _ (by
      change (toℂ A)ᵀ * toℂ 0 + toℂ 0 * toℂ A = -0
      ext i j; simp [toℂ])
    ext i j
    have := congrFun (congrFun (h1.trans h2.symm) i) j
    simpa [toℂ] using this
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨P, hP⟩ := hsurj (-1)
  exact ⟨P, hP, fun P' hP' => hinj (by rw [hP, hL, hP'])⟩

/-- `l10:ex:detect` (part: (b) inertia theorem) The inertia of the solution of the Lyapunov
equation decides stability: the inertia theorem (Ostrowski–Schneider), cited to the Notes and
References. For real `A` with eigenvalues `μ₁, …, μₙ` (with multiplicity): there is a symmetric
`P` with `AᵀP + PA < 0` if and only if no `μᵢ` lies on the imaginary axis; and whenever
`P = Pᵀ` satisfies `AᵀP + PA = -Q` with `Q > 0`, `P` is nonsingular, the number of eigenvalues of
`A` with positive real part equals the number of negative eigenvalues of `P`, and the number with
negative real part equals the number of positive eigenvalues of `P`.
DECISION: the precise Ostrowski–Schneider form, for every `Q > 0` (the book's `Q = I` is a
special case); eigenvalues counted with algebraic multiplicity, as lists given by `charpoly`
(approved `conv-lyapunov-equation`).
The book cites the Ostrowski–Schneider inertia theorem to the Notes and References without proof;
it is proved here, not just cited (`LinearSystems.inertia_theorem`). -/
theorem detect_inertia (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) :
    ((∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ (-(Aᵀ * P + P * A)).PosDef) ↔
      ∀ i, (mu i).re ≠ 0) ∧
    ∀ (P Q : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), Pᵀ = P → Q.PosDef →
      Aᵀ * P + P * A = -Q → P.charpoly = ∏ i, (X - C (lamP i)) →
        (∀ i, lamP i ≠ 0) ∧
        (Finset.univ.filter (fun i => 0 < (mu i).re)).card =
          (Finset.univ.filter (fun i => lamP i < 0)).card ∧
        (Finset.univ.filter (fun i => (mu i).re < 0)).card =
          (Finset.univ.filter (fun i => 0 < lamP i)).card :=
  LinearSystems.inertia_theorem A mu hmu

/-! ### 10.4 Eigenvalue conditions for asymptotic stability -/

/-- `l10:ex:modal` For `A = [-2 1; 0 -3]` the eigenvalues `-2`, `-3` have eigenvectors `(1, 0)`,
`(1, -1)`; `T = [1 1; 0 -1]` satisfies `T⁻¹ = T`, and the modal coordinates `z = T⁻¹x` obey
`ż = diag(-2, -3)z`, `z₁(t) = e^{-2t}z₁(0)`, `z₂(t) = e^{-3t}z₂(0)`. So `z(t) → 0` and
`x(t) = Tz(t) → 0` for every `x(0)`: the origin is asymptotically stable, with
`‖z(t)‖₂ ≤ e^{-2t}‖z(0)‖₂` and `‖x(t)‖₂ ≤ ‖T‖₂‖T⁻¹‖₂e^{-2t}‖x(0)‖₂`.
DECISION: "`x(t)`" is any solution on `[0, ∞)`, `z(t) = T⁻¹x(t)`. -/
theorem modal_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 0, -3]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1]
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A *ᵥ y
    spectrum ℂ (toℂ A) = {-2, -3} ∧
    A *ᵥ ![1, 0] = (-2 : ℝ) • ![1, 0] ∧ A *ᵥ ![1, -1] = (-3 : ℝ) • ![1, -1] ∧
    T⁻¹ = T ∧ T⁻¹ * A * T = !![-2, 0; 0, -3] ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      (∀ t, 0 ≤ t → (T⁻¹ *ᵥ x t) 0 = Real.exp (-2 * t) * (T⁻¹ *ᵥ x 0) 0 ∧
        (T⁻¹ *ᵥ x t) 1 = Real.exp (-3 * t) * (T⁻¹ *ᵥ x 0) 1) ∧
      Tendsto (fun t => T⁻¹ *ᵥ x t) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) ∧
      (∀ t, 0 ≤ t → Real.sqrt ((T⁻¹ *ᵥ x t) ⬝ᵥ (T⁻¹ *ᵥ x t)) ≤
        Real.exp (-2 * t) * Real.sqrt ((T⁻¹ *ᵥ x 0) ⬝ᵥ (T⁻¹ *ᵥ x 0))) ∧
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        matNorm2 T * matNorm2 T⁻¹ * Real.exp (-2 * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    IsAsymptoticallyStable f Set.univ := by
  intro A T f
  have hTT : T * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have hTi : T⁻¹ = T := inv_eq_left_inv hTT
  have hD : T⁻¹ * A * T = !![-2, 0; 0, -3] := by
    rw [hTi]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, A]
  have hdet : IsUnit T.det := by simp [T, det_fin_two]
  have hDd : (!![-2, 0; 0, -3] : Matrix (Fin 2) (Fin 2) ℝ) = diagonal ![-2, -3] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hE : ∀ t, T⁻¹ * expm A t = diagonal ![Real.exp (-2 * t), Real.exp (-3 * t)] * T⁻¹ :=
    fun t => by
      have h := expm_similarity A T hdet t
      rw [hD, hDd, expm_diagonal] at h
      have h2 : (diagonal fun i => Real.exp (![-2, -3] i * t)) =
          diagonal ![Real.exp (-2 * t), Real.exp (-3 * t)] := by
        congr 1; funext i; fin_cases i <;> simp
      rw [← h2, h, Matrix.mul_assoc, hTi, hTT, Matrix.mul_one]
  have hz : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      T⁻¹ *ᵥ x t = diagonal ![Real.exp (-2 * t), Real.exp (-3 * t)] *ᵥ (T⁻¹ *ᵥ x 0) :=
    fun x hx t ht => by
      rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, mulVec_mulVec, hE, mulVec_mulVec]
  have hxT : ∀ v : Fin 2 → ℝ, v = T *ᵥ (T⁻¹ *ᵥ v) := fun v => by
    rw [mulVec_mulVec, hTi, hTT, one_mulVec]
  have hmain : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      (∀ t, 0 ≤ t → (T⁻¹ *ᵥ x t) 0 = Real.exp (-2 * t) * (T⁻¹ *ᵥ x 0) 0 ∧
        (T⁻¹ *ᵥ x t) 1 = Real.exp (-3 * t) * (T⁻¹ *ᵥ x 0) 1) ∧
      Tendsto (fun t => T⁻¹ *ᵥ x t) atTop (𝓝 0) ∧ Tendsto x atTop (𝓝 0) ∧
      (∀ t, 0 ≤ t → Real.sqrt ((T⁻¹ *ᵥ x t) ⬝ᵥ (T⁻¹ *ᵥ x t)) ≤
        Real.exp (-2 * t) * Real.sqrt ((T⁻¹ *ᵥ x 0) ⬝ᵥ (T⁻¹ *ᵥ x 0))) ∧
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        matNorm2 T * matNorm2 T⁻¹ * Real.exp (-2 * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
    intro x hx
    have hc : ∀ t, 0 ≤ t → (T⁻¹ *ᵥ x t) 0 = Real.exp (-2 * t) * (T⁻¹ *ᵥ x 0) 0 ∧
        (T⁻¹ *ᵥ x t) 1 = Real.exp (-3 * t) * (T⁻¹ *ᵥ x 0) 1 := fun t ht => by
      rw [hz x hx t ht]; simp [mulVec_diagonal]
    have hzb : ∀ t, 0 ≤ t → Real.sqrt ((T⁻¹ *ᵥ x t) ⬝ᵥ (T⁻¹ *ᵥ x t)) ≤
        Real.exp (-2 * t) * Real.sqrt ((T⁻¹ *ᵥ x 0) ⬝ᵥ (T⁻¹ *ᵥ x 0)) := fun t ht => by
      rw [hz x hx t ht]
      refine sqrt_diag_two_mulVec_le _ _ (Real.exp_pos _).le ?_ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by linarith)
    have hzt : Tendsto (fun t => T⁻¹ *ᵥ x t) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      have h2 : ∀ c : ℝ, c < 0 → ∀ a : ℝ, Tendsto (fun t => Real.exp (c * t) * a) atTop (𝓝 0) :=
        fun c hc a => by
          simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg hc)).mul_const a
      fin_cases i
      · refine (h2 (-2) (by norm_num) ((T⁻¹ *ᵥ x 0) 0)).congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact ((hc t ht).1).symm
      · refine (h2 (-3) (by norm_num) ((T⁻¹ *ᵥ x 0) 1)).congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact ((hc t ht).2).symm
    refine ⟨hc, hzt, ?_, hzb, fun t ht => ?_⟩
    · have := ((Matrix.mulVecLin T).continuous_of_finiteDimensional.tendsto 0).comp hzt
      simp only [map_zero] at this
      refine this.congr fun t => ?_
      rw [Function.comp_apply, Matrix.mulVecLin_apply, ← hxT]
    · have hN := matNorm2_nonneg T
      have hNi := matNorm2_nonneg T⁻¹
      calc Real.sqrt (x t ⬝ᵥ x t)
          = Real.sqrt ((T *ᵥ (T⁻¹ *ᵥ x t)) ⬝ᵥ (T *ᵥ (T⁻¹ *ᵥ x t))) := by rw [← hxT]
        _ ≤ matNorm2 T * Real.sqrt ((T⁻¹ *ᵥ x t) ⬝ᵥ (T⁻¹ *ᵥ x t)) := sqrt_mulVec_le_matNorm2 _ _
        _ ≤ matNorm2 T * (Real.exp (-2 * t) * Real.sqrt ((T⁻¹ *ᵥ x 0) ⬝ᵥ (T⁻¹ *ᵥ x 0))) :=
          mul_le_mul_of_nonneg_left (hzb t ht) hN
        _ ≤ matNorm2 T * (Real.exp (-2 * t) * (matNorm2 T⁻¹ * Real.sqrt (x 0 ⬝ᵥ x 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqrt_mulVec_le_matNorm2 _ _)
            (Real.exp_pos _).le) hN
        _ = _ := by ring
  refine ⟨?_, ?_, ?_, hTi, hD, hmain, ?_⟩
  · refine spectrum_toℂ_fin_two A (-2) (-3) fun μ => ?_
    simp [A]
  · ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct]
  · ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct]
  · refine isAsymptoticallyStable_linear_of_bound A (matNorm2 T * matNorm2 T⁻¹) 2 two_pos
      fun x₀ t ht => ?_
    have := (hmain _ (isODESolutionOn_expm_mulVec A x₀)).2.2.2.2 t ht
    simpa [expm_zero] using this

/-- `l10:lem:growth` Let `A ∈ ℝⁿˣⁿ` and `α = maxᵢ Re λᵢ` over its distinct eigenvalues. There is a
polynomial `p` with nonnegative coefficients and degree less than `n` such that
`‖e^{At}‖₂ ≤ p(t)e^{αt}` for all `t ≥ 0`. In particular, for every `β > α` there is `M_β` with
`‖e^{At}‖₂ ≤ M_β e^{βt}` for all `t ≥ 0`.
DECISION: `α` is the greatest real part over `spectrum ℂ (toℂ A)` (`IsGreatest`; the book's `n ≥ 1`
makes it exist); "degree less than `n`" is `p.degree < n` (the zero polynomial allowed). -/
theorem growth_bound (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (toℂ A)) α) :
    (∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ p.eval t * Real.exp (α * t)) ∧
    ∀ β : ℝ, α < β → ∃ M : ℝ, ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (β * t) :=
  LinearSystems.matNorm2_expm_le_poly_mul_exp A α hα

/-- `l10:thm:eigen` The origin of `ẋ = Ax` is asymptotically stable iff every eigenvalue `λ` of `A`
has `Re λ < 0`. In that case, for every `μ` with `0 < μ < -maxᵢ Re λᵢ` there is `M` with
`‖x(t)‖₂ ≤ Me^{-μt}‖x₀‖₂` for all `t ≥ 0` and all `x₀`.
DECISION: `maxᵢ Re λᵢ` as in `l10:lem:growth`; `x(t)` any solution on `[0, ∞)`. -/
theorem eigenvalue_criterion (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔ ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    ((∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) →
      ∀ α : ℝ, IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (toℂ A)) α →
        ∀ μ : ℝ, 0 < μ → μ < -α → ∃ M : ℝ, ∀ x : ℝ → Fin n → ℝ,
          IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
            Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) :=
  LinearSystems.isAsymptoticallyStable_linear_iff_re_neg A

set_option linter.flexible false in
/-- `l10:ex:testmatrices` For `A = diag(-2, 3)` the eigenvalues are `-2`, `3`; the origin is
unstable, and from the eigenvector `x₀ = (0, 1)` of `λ = 3` the solution `x(t) = e^{3t}x₀` grows
without bound. For `A = [-1 -2; 2 -1]`, `χ_A(λ) = (λ + 1)² + 4`, the eigenvalues are `-1 ± 2i`,
`Re λ = -1 < 0`: asymptotically stable, with rate `μ` arbitrarily close to `1`. For
`A = [0 1; -2 -3]`, `χ_A(λ) = λ² + 3λ + 2 = (λ + 1)(λ + 2)`, eigenvalues `-1`, `-2`:
asymptotically stable.
DECISION: "rate arbitrarily close to `1`": a bound `Me^{-μt}` for every `μ ∈ (0, 1)`. -/
theorem testmatrices_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, 3]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -2; 2, -1]
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let f₁ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A₁ *ᵥ y
    let f₂ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y => A₂ *ᵥ y
    spectrum ℂ (toℂ A₁) = {-2, 3} ∧ ¬ IsLyapunovStable f₁ Set.univ ∧
    A₁ *ᵥ ![0, 1] = (3 : ℝ) • ![0, 1] ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f₁ Set.univ (Set.Ici 0) x → x 0 = ![0, 1] →
      (∀ t, 0 ≤ t → x t = Real.exp (3 * t) • ![0, 1]) ∧
      Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop) ∧
    A₂.charpoly = (X + C 1) ^ 2 + C 4 ∧
    spectrum ℂ (toℂ A₂) = {-1 + 2 * Complex.I, -1 - 2 * Complex.I} ∧
    (∀ lam ∈ spectrum ℂ (toℂ A₂), lam.re = -1) ∧
    IsAsymptoticallyStable f₂ Set.univ ∧
    (∀ μ : ℝ, 0 < μ → μ < 1 → ∃ M : ℝ, ∀ x : ℝ → Fin 2 → ℝ,
      IsODESolutionOn f₂ Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) ∧
    A₃.charpoly = X ^ 2 + C 3 * X + C 2 ∧ A₃.charpoly = (X + C 1) * (X + C 2) ∧
    spectrum ℂ (toℂ A₃) = {-1, -2} ∧ IsAsymptoticallyStable (fun y => A₃ *ᵥ y) Set.univ := by
  intro A₁ A₂ A₃ f₁ f₂
  have hA₁ : A₁ = diagonal ![-2, 3] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hE₁ : ∀ t, expm A₁ t *ᵥ ![0, 1] = Real.exp (3 * t) • ![0, 1] := fun t => by
    rw [hA₁, expm_diagonal]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hn₁ : ∀ t, Real.sqrt ((Real.exp (3 * t) • ![(0 : ℝ), 1]) ⬝ᵥ
      (Real.exp (3 * t) • ![(0 : ℝ), 1])) = Real.exp (3 * t) := fun t => by
    rw [sqrt_dotProduct_smul, abs_of_pos (Real.exp_pos _)]
    simp [dotProduct, Fin.sum_univ_two]
  have hrot : A₂ = !![-1, -2; 2, -1] := rfl
  have hB₂ : ∀ x₀ : Fin 2 → ℝ, ∀ t, Real.sqrt ((expm A₂ t *ᵥ x₀) ⬝ᵥ (expm A₂ t *ᵥ x₀)) =
      Real.exp (-1 * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := fun x₀ t => by
    have e2 : A₂ = !![-1, -(2 : ℝ); 2, -1] := by norm_num [A₂]
    rw [e2, sqrt_expm_rotation_mulVec]
  have hspec₂ : spectrum ℂ (toℂ A₂) = {-1 + 2 * Complex.I, -1 - 2 * Complex.I} := by
    refine spectrum_toℂ_fin_two A₂ _ _ fun μ => ?_
    simp [A₂]
    linear_combination 4 * Complex.I_sq
  refine ⟨?_, ?_, ?_, fun x hx h0 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine spectrum_toℂ_fin_two A₁ (-2) 3 fun μ => ?_
    simp [A₁]
  · refine not_isLyapunovStable_linear_of_unbounded A₁ ![0, 1] fun C => ?_
    refine ⟨|C|, abs_nonneg C, ?_⟩
    rw [hE₁, hn₁]
    calc C ≤ |C| := le_abs_self C
      _ < |C| + 1 := by linarith
      _ ≤ Real.exp (|C|) := Real.add_one_le_exp _
      _ ≤ Real.exp (3 * |C|) := Real.exp_le_exp.2 (by linarith [abs_nonneg C])
  · ext i; fin_cases i <;> simp [A₁, mulVec, dotProduct]
  · have hxe : ∀ t, 0 ≤ t → x t = Real.exp (3 * t) • ![0, 1] := fun t ht => by
      rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0, hE₁]
    refine ⟨hxe, ?_⟩
    have : Tendsto (fun t => Real.exp (3 * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hxe t ht, hn₁]
  · rw [charpoly_fin_two]
    simp [A₂, trace_fin_two, det_fin_two]
    have h4 : (C 2 * C 2 : Polynomial ℝ) = C 4 := by rw [← Polynomial.C_mul]; norm_num
    rw [h4]; ring
  · exact hspec₂
  · intro lam hlam
    rw [hspec₂] at hlam
    rcases hlam with rfl | rfl <;> simp
  · exact isAsymptoticallyStable_linear_of_bound A₂ 1 1 one_pos fun x₀ t _ => by
      rw [hB₂, one_mul]
  · intro μ hμ hμ1
    refine ⟨1, fun x hx t ht => ?_⟩
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, hB₂, one_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (Real.sqrt_nonneg _)
  · rw [charpoly_fin_two]
    simp [A₃, trace_fin_two, det_fin_two]
  · rw [charpoly_fin_two]
    simp [A₃, trace_fin_two, det_fin_two]
    have h3 : (C 3 : Polynomial ℝ) = C 2 + 1 := by
      rw [← Polynomial.C_1, ← Polynomial.C_add]; norm_num
    rw [h3]; ring
  · refine spectrum_toℂ_fin_two A₃ (-1) (-2) fun μ => ?_
    simp [A₃]; ring
  · exact isAsymptoticallyStable_linear_of_bound A₃ _ 1 one_pos companion_expm_bound

/-! ### 10.5 Eigenvalues on the imaginary axis -/

/-- `l10:ex:double` For `A = [-1 0 0; 0 0 1; 0 0 0]`,
`e^{At} = [e^{-t} 0 0; 0 1 t; 0 0 1] = diag(1, 0, 0)e^{-t} + [0 0 0; 0 1 t; 0 0 1]e^{0t}`; the
eigenvalue `0` has algebraic multiplicity `2` and geometric multiplicity `1`
(`𝒩(A) = span{e₂}`), it carries a Jordan block `J₂(0)`, from `x₀ = e₃` the solution
`x(t) = (0, t, 1)` grows without bound, and the origin is unstable. For `A = diag(-1, 0, 0)`,
`e^{At} = diag(1, 0, 0)e^{-t} + diag(0, 1, 1)e^{0t}`, the eigenvalue `0` has algebraic and
geometric multiplicity `2`, `A` is diagonalizable, every solution stays bounded,
`‖e^{At}‖₂ = 1` for `t ≥ 0`, the origin is stable but not asymptotically stable, since every
point of the plane `x₁ = 0` is an equilibrium. The eigenvalue `0` is defective in the first case
and semisimple in the second.
DECISION: "carries a Jordan block `J₂(0)`": `A` is the Jordan matrix `diag(J₁(-1), J₂(0))`;
"equilibrium" is the approved `IsEquilibriumFrom` of the autonomous system, for every `t₀`. -/
theorem double_example (t₀ : ℝ) :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 0, 1; 0, 0, 0]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 0, 0; 0, 0, 0]
    let E : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
    let f₁ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => A₁ *ᵥ y
    let f₂ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => A₂ *ᵥ y
    (∀ t, expm A₁ t = !![Real.exp (-t), 0, 0; 0, 1, t; 0, 0, 1]) ∧
    (∀ t, expm A₁ t = Real.exp (-t) • E + Real.exp (0 * t) • !![0, 0, 0; 0, 1, t; 0, 0, 1]) ∧
    algMult (toℂ A₁) 0 = 2 ∧ geoMult (toℂ A₁) 0 = 1 ∧
    LinearMap.ker A₁.mulVecLin = Submodule.span ℝ {![0, 1, 0]} ∧
    A₁ = jordanMatrix ![-1, 0] ![1, 2] (by decide) ∧
    (∀ x : ℝ → Fin 3 → ℝ, IsODESolutionOn f₁ Set.univ (Set.Ici 0) x → x 0 = ![0, 0, 1] →
      (∀ t, 0 ≤ t → x t = ![0, t, 1]) ∧
      Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop) ∧
    ¬ IsLyapunovStable f₁ Set.univ ∧
    (∀ t, expm A₂ t = Real.exp (-t) • E + Real.exp (0 * t) • !![0, 0, 0; 0, 1, 0; 0, 0, 1]) ∧
    algMult (toℂ A₂) 0 = 2 ∧ geoMult (toℂ A₂) 0 = 2 ∧ IsDiagonalizable A₂ ∧
    (∀ x : ℝ → Fin 3 → ℝ, IsODESolutionOn f₂ Set.univ (Set.Ici 0) x →
      ∃ c : ℝ, ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ c) ∧
    (∀ t, 0 ≤ t → matNorm2 (expm A₂ t) = 1) ∧
    IsLyapunovStable f₂ Set.univ ∧ ¬ IsAsymptoticallyStable f₂ Set.univ ∧
    (∀ y : Fin 3 → ℝ, y 0 = 0 → IsEquilibriumFrom (fun _ => f₂) t₀ y) ∧
    ¬ IsSemisimpleEigenvalue (toℂ A₁) 0 ∧ IsSemisimpleEigenvalue (toℂ A₂) 0 := by
  intro A₁ A₂ E f₁ f₂
  have he1 : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := fun s => by
    simpa using (hasDerivAt_neg s).exp
  have hE1 : ∀ t, expm A₁ t = !![Real.exp (-t), 0, 0; 0, 1, t; 0, 0, 1] := fun t => by
    refine expm_eq_of_hasDerivAt_entries _
      (fun s => !![Real.exp (-s), 0, 0; 0, 1, s; 0, 0, 1]) ?_ ?_ t
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j s
      fin_cases i <;> fin_cases j <;>
        simp [A₁, Matrix.mul_apply, Fin.sum_univ_three, he1, hasDerivAt_id', hasDerivAt_const]
  have hE2 : ∀ t, expm A₂ t = !![Real.exp (-t), 0, 0; 0, 1, 0; 0, 0, 1] := fun t => by
    have : A₂ = diagonal ![-1, 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [this, expm_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have htri : ∀ B : Matrix (Fin 3) (Fin 3) ℝ, B 1 0 = 0 → B 2 0 = 0 → B 2 1 = 0 →
      ∀ i j : Fin 3, j < i → toℂ B i j = 0 := fun B h10 h20 h21 i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [toℂ]
  have halg1 : algMult (toℂ A₁) 0 = 2 := by
    rw [(triangular_eigenvalues _ (Or.inl (htri A₁ rfl rfl rfl))).2.2.1]
    have : (Finset.univ.filter fun i : Fin 3 => toℂ A₁ i i = 0) = {1, 2} := by
      ext i; fin_cases i <;> simp [toℂ, A₁]
    rw [this]; rfl
  have halg2 : algMult (toℂ A₂) 0 = 2 := by
    rw [(triangular_eigenvalues _ (Or.inl (htri A₂ rfl rfl rfl))).2.2.1]
    have : (Finset.univ.filter fun i : Fin 3 => toℂ A₂ i i = 0) = {1, 2} := by
      ext i; fin_cases i <;> simp [toℂ, A₂]
    rw [this]; rfl
  have hgeo1 : geoMult (toℂ A₁) 0 = 1 := by
    have : LinearMap.ker (toℂ A₁ - (0 : ℂ) • 1).mulVecLin = Submodule.span ℂ {![0, 1, 0]} := by
      ext ξ
      rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · intro h
        have e0 := congrFun h 0
        have e1 := congrFun h 1
        simp [toℂ, A₁, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
        refine ⟨ξ 1, ?_⟩
        ext i; fin_cases i <;> simp [e0, e1]
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [toℂ, A₁, mulVec, dotProduct, Fin.sum_univ_three]
    rw [geoMult, this, finrank_span_singleton (by simp)]
  have hgeo2 : geoMult (toℂ A₂) 0 = 2 := by
    have hd : toℂ A₂ - (0 : ℂ) • 1 = diagonal ![-1, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ, A₂]
    have hr := geoMult_add_rank_sub_smul_one (toℂ A₂) 0
    rw [hd, rank_diagonal, Fintype.card_subtype] at hr
    have : (Finset.univ.filter fun i : Fin 3 => (![-1, 0, 0] : Fin 3 → ℂ) i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [this] at hr
    simp at hr
    omega
  have hsol1 : ∀ x : ℝ → Fin 3 → ℝ, IsODESolutionOn f₁ Set.univ (Set.Ici 0) x →
      x 0 = ![0, 0, 1] → ∀ t, 0 ≤ t → x t = ![0, t, 1] := fun x hx h0 t ht => by
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, h0, hE1]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hge : ∀ t : ℝ, |t| ≤ Real.sqrt ((![0, t, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, t, 1]) := fun t =>
    abs_le_sqrt_dotProduct_self (![0, t, 1] : Fin 3 → ℝ) 1
  have hnorm2 : ∀ t, 0 ≤ t → ∀ v : Fin 3 → ℝ,
      Real.sqrt ((expm A₂ t *ᵥ v) ⬝ᵥ (expm A₂ t *ᵥ v)) ≤ 1 * Real.sqrt (v ⬝ᵥ v) := by
    intro t ht v
    rw [one_mul, hE2]
    refine Real.sqrt_le_sqrt ?_
    have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h0 := (Real.exp_pos (-t)).le
    simp [mulVec, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (v 0), mul_le_mul h1 h1 h0 zero_le_one]
  have hmat2 : ∀ t, 0 ≤ t → matNorm2 (expm A₂ t) = 1 := fun t ht => by
    refine matNorm2_eq_of_bound _ 1 (hnorm2 t ht) ![0, 1, 0] (by simp) ?_
    rw [hE2, one_mul]
    congr 1
    simp [mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨hE1, fun t => ?_, halg1, hgeo1, ?_, ?_, fun x hx h0 => ⟨hsol1 x hx h0, ?_⟩, ?_,
    fun t => ?_, halg2, hgeo2, ?_, fun x hx => ?_, hmat2,
    isLyapunovStable_linear_of_bound A₂ 1 fun x₀ t ht => hnorm2 t ht x₀, ?_,
    fun y hy t _ => ?_, by rw [IsSemisimpleEigenvalue, hgeo1, halg1]; decide,
    by rw [IsSemisimpleEigenvalue, hgeo2, halg2]⟩
  · rw [hE1]; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  · ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp [A₁, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
      refine ⟨ξ 1, ?_⟩
      ext i; fin_cases i <;> simp [e0, e1]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [A₁, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, jordanMatrix, jordanBlock] <;> rfl
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hsol1 x hx h0 t ht]
    exact (le_abs_self t).trans (hge t)
  · refine not_isLyapunovStable_linear_of_unbounded A₁ ![0, 0, 1] fun C => ⟨|C| + 1,
      by positivity, ?_⟩
    have := hsol1 _ (isODESolutionOn_expm_mulVec A₁ ![0, 0, 1]) (by simp [expm_zero])
      (|C| + 1) (by positivity)
    rw [this]
    refine lt_of_lt_of_le ?_ (hge _)
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self C]
  · rw [hE2]; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  · refine ⟨1, ![-1, 0, 0], by simp, ?_⟩
    simp only [inv_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  · refine ⟨Real.sqrt (x 0 ⬝ᵥ x 0), fun t ht => ?_⟩
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht]
    simpa using hnorm2 t ht (x 0)
  · refine not_isAsymptoticallyStable_linear_of A₂ ![0, 1, 0] fun h => ?_
    have hc : ∀ t, 0 ≤ t →
        Real.sqrt ((expm A₂ t *ᵥ ![0, 1, 0]) ⬝ᵥ (expm A₂ t *ᵥ ![0, 1, 0])) = 1 := fun t _ => by
      rw [hE2]; simp [mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : Tendsto (fun t => Real.sqrt ((expm A₂ t *ᵥ ![0, 1, 0]) ⬝ᵥ
        (expm A₂ t *ᵥ ![0, 1, 0]))) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact (hc t ht).symm)
    exact one_ne_zero (tendsto_nhds_unique h1 h)
  · change A₂ *ᵥ y = 0
    ext i; fin_cases i <;> simp [A₂, mulVec, dotProduct, Fin.sum_univ_three, hy]

/-- `l10:def:semisimple` An eigenvalue of `A ∈ ℂⁿˣⁿ` is semisimple if its geometric multiplicity
equals its algebraic multiplicity, and defective otherwise.
DECISION: `IsSemisimpleEigenvalue`; "defective" is its negation. -/
theorem semisimple_spec (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (h : lam ∈ spectrum ℂ A) :
    (IsSemisimpleEigenvalue A lam ↔ geoMult A lam = algMult A lam) ∧
    (¬ IsSemisimpleEigenvalue A lam ↔ geoMult A lam ≠ algMult A lam) :=
  LinearSystems.isSemisimpleEigenvalue_iff A lam h

/-- `l10:thm:marginal` For `A ∈ ℝⁿˣⁿ` the origin of `ẋ = Ax` is (i) asymptotically stable iff
`Re λ < 0` for every eigenvalue; (ii) stable iff `Re λ ≤ 0` for every eigenvalue and every
eigenvalue with `Re λ = 0` is semisimple; (iii) unstable iff some eigenvalue has `Re λ > 0` or
some eigenvalue with `Re λ = 0` is not semisimple. -/
theorem eigenvalue_classification (A : Matrix (Fin n) (Fin n) ℝ) :
    let f : (Fin n → ℝ) → Fin n → ℝ := fun y => A *ᵥ y
    (IsAsymptoticallyStable f Set.univ ↔ ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    (IsLyapunovStable f Set.univ ↔ (∀ lam ∈ spectrum ℂ (toℂ A), lam.re ≤ 0) ∧
      ∀ lam ∈ spectrum ℂ (toℂ A), lam.re = 0 → IsSemisimpleEigenvalue (toℂ A) lam) ∧
    (¬ IsLyapunovStable f Set.univ ↔ (∃ lam ∈ spectrum ℂ (toℂ A), 0 < lam.re) ∨
      ∃ lam ∈ spectrum ℂ (toℂ A), lam.re = 0 ∧ ¬ IsSemisimpleEigenvalue (toℂ A) lam) :=
  LinearSystems.linear_stability_classification A

/-- `l10:ex:marginalex` The double integrator `A = [0 1; 0 0] = J₂(0)` has the single eigenvalue
`0` with geometric multiplicity `1 < 2`; it is unstable, and `e^{At} = [1 t; 0 1]` sends `(0, 1)`
to `(t, 1)`. `ẋ = 0` (`A = 0`) has the eigenvalue `0` with geometric multiplicity `n`; it is
stable (every solution is constant) but not asymptotically stable. The harmonic oscillator has
the simple eigenvalues `±i` and is stable. The `4 × 4` matrix `[B I; 0 B]`, `B = [0 1; -1 0]`, has
the eigenvalues `±i`, each with algebraic multiplicity `2` and geometric multiplicity `1`; its
solutions contain the growing modes `t cos t`, `t sin t`, and it is unstable.
DECISION: `A = 0` is stated in every dimension `k ≥ 1` (for `k = 0` it is not "not asymptotically
stable"); the `4 × 4` block matrix is written out and identified with `[B I; 0 B]` through
`Matrix.fromBlocks` and `finSumFinEquiv`; "contain the growing modes" is the solution from
`(0, 0, 1, 0)`, `x(t) = (t cos t, -t sin t, cos t, -sin t)`. -/
theorem marginalex_example (k : ℕ) (hk : 0 < k) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 1, 0; -1, 0, 0, 1; 0, 0, 0, 1; 0, 0, -1, 0]
    let Z : Matrix (Fin k) (Fin k) ℝ := 0
    J = jordanBlock 2 0 ∧ spectrum ℂ (toℂ J) = {0} ∧
    geoMult (toℂ J) 0 = 1 ∧ algMult (toℂ J) 0 = 2 ∧
    ¬ IsLyapunovStable (fun y => J *ᵥ y) Set.univ ∧
    (∀ t, expm J t = !![1, t; 0, 1]) ∧ (∀ t, expm J t *ᵥ ![0, 1] = ![t, 1]) ∧
    spectrum ℂ (toℂ Z) = {0} ∧ geoMult (toℂ Z) 0 = k ∧
    IsLyapunovStable (fun y => Z *ᵥ y) Set.univ ∧
    (∀ x : ℝ → Fin k → ℝ, IsODESolutionOn (fun y => Z *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → x t = x 0) ∧
    ¬ IsAsymptoticallyStable (fun y => Z *ᵥ y) Set.univ ∧
    spectrum ℂ (toℂ H) = {Complex.I, -Complex.I} ∧
    algMult (toℂ H) Complex.I = 1 ∧ algMult (toℂ H) (-Complex.I) = 1 ∧
    IsLyapunovStable (fun y => H *ᵥ y) Set.univ ∧
    M = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H 1 0 H) ∧
    spectrum ℂ (toℂ M) = {Complex.I, -Complex.I} ∧
    algMult (toℂ M) Complex.I = 2 ∧ geoMult (toℂ M) Complex.I = 1 ∧
    algMult (toℂ M) (-Complex.I) = 2 ∧ geoMult (toℂ M) (-Complex.I) = 1 ∧
    (∀ x : ℝ → Fin 4 → ℝ, IsODESolutionOn (fun y => M *ᵥ y) Set.univ (Set.Ici 0) x →
      x 0 = ![0, 0, 1, 0] → ∀ t, 0 ≤ t →
        x t = ![t * Real.cos t, -(t * Real.sin t), Real.cos t, -Real.sin t]) ∧
    ¬ IsLyapunovStable (fun y => M *ᵥ y) Set.univ := by
  intro J H M Z
  have hJtri : ∀ i j : Fin 2, j < i → toℂ J i j = 0 := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all [toℂ, J]
  have hJe : ∀ t, expm J t = !![1, t; 0, 1] := fun t => by
    refine expm_eq_of_hasDerivAt_entries _ (fun s => !![1, s; 0, 1]) ?_ ?_ t
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num
    · intro i j s
      fin_cases i <;> fin_cases j
      · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
      · exact ((hasDerivAt_id s).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
      · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
      · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun x => by simp)).congr_deriv
          (by simp [J, Matrix.mul_apply, Fin.sum_univ_two])
  have hJv : ∀ t, expm J t *ᵥ ![0, 1] = ![t, 1] := fun t => by
    rw [hJe]; ext i; fin_cases i <;> simp
  have hZ0 : toℂ Z = 0 := by ext i j; simp [toℂ, Z]
  have hZe : ∀ t, expm Z t = 1 := fun t => by simp [Z, expm]
  have hHc : (toℂ H).charpoly = (X - C Complex.I) * (X - C (-Complex.I)) :=
    charpoly_fin_two_eq_mul _ _ _ (by simp [toℂ, H, trace_fin_two])
      (by simp [toℂ, H, det_fin_two])
  have hR : M = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks H 1 0 H) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, H] <;> rfl
  have hMc : toℂ M = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (toℂ H) 1 0 (toℂ H)) := by
    rw [hR]
    ext i j
    simp only [toℂ, reindex_apply, submatrix_apply, map_apply]
    rcases (finSumFinEquiv (m := 2) (n := 2)).symm i with a | a <;>
      rcases (finSumFinEquiv (m := 2) (n := 2)).symm j with b | b <;>
      fin_cases a <;> fin_cases b <;> simp
  have hMch : (toℂ M).charpoly = ((X - C Complex.I) * (X - C (-Complex.I))) ^ 2 := by
    rw [hMc, charpoly_reindex, (block_triangular_charpoly _ _ _).1, hHc, sq]
  have hIne : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  have hmult : ∀ a b : ℂ, a ≠ b →
      ((X - C a) * (X - C b) : Polynomial ℂ).rootMultiplicity a = 1 := fun a b hab => by
    rw [Polynomial.rootMultiplicity_mul (by
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)),
      Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C]
    simp [hab]
  have hmult2 : ∀ a b : ℂ, a ≠ b →
      (((X - C a) * (X - C b)) ^ 2 : Polynomial ℂ).rootMultiplicity a = 2 := fun a b hab => by
    have hne : ((X - C a) * (X - C b) : Polynomial ℂ) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero b)
    rw [sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hne hne), hmult a b hab]
  have hspecM : ∀ μ : ℂ, μ ∈ spectrum ℂ (toℂ M) ↔ μ = Complex.I ∨ μ = -Complex.I := fun μ => by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hMch]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg]
  have hspecH : spectrum ℂ (toℂ H) = {Complex.I, -Complex.I} := by
    ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hHc]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg]
  -- kernel of `M - (±i)I`
  have hker : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I →
      LinearMap.ker (toℂ M - s • 1).mulVecLin = Submodule.span ℂ {![1, s, 0, 0]} := by
    intro s hs
    have hs2 : s * s = -1 := by rcases hs with rfl | rfl <;> simp
    ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have e0 : -(s * ξ 0) + ξ 1 + ξ 2 = 0 := by
        simpa [toℂ, M, mulVec, dotProduct, Fin.sum_univ_four] using congrFun h 0
      have e1 : -ξ 0 + -(s * ξ 1) + ξ 3 = 0 := by
        simpa [toℂ, M, mulVec, dotProduct, Fin.sum_univ_four] using congrFun h 1
      have e2 : -(s * ξ 2) + ξ 3 = 0 := by
        simpa [toℂ, M, mulVec, dotProduct, Fin.sum_univ_four] using congrFun h 2
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
      have h2s : 2 * s * ξ 2 = 0 := by linear_combination s * e0 + e1 - e2 + ξ 0 * hs2
      have h2 : ξ 2 = 0 := by
        rcases mul_eq_zero.1 h2s with h | h
        · exact absurd h (mul_ne_zero two_ne_zero hs0)
        · exact h
      refine ⟨ξ 0, ?_⟩
      ext i; fin_cases i <;> simp
      · linear_combination -e0 + h2
      · linear_combination -h2
      · linear_combination -e2 - s * h2
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [toℂ, M, mulVec, dotProduct, Fin.sum_univ_four]
      · ring
      · linear_combination -c * hs2
  have hgeoM : ∀ s : ℂ, s = Complex.I ∨ s = -Complex.I → geoMult (toℂ M) s = 1 := fun s hs => by
    rw [geoMult, hker s hs, finrank_span_singleton (by
      intro h; have := congrFun h 0; simp at this)]
  -- the growing solution
  obtain ⟨y, hy⟩ : ∃ y : ℝ → Fin 4 → ℝ,
      y = fun t => ![t * Real.cos t, -(t * Real.sin t), Real.cos t, -Real.sin t] := ⟨_, rfl⟩
  have hyd : ∀ t, HasDerivAt y (M *ᵥ y t) t := fun t => by
    rw [hy]
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).congr_deriv
        (by simp [M, mulVec, dotProduct, Fin.sum_univ_four]; ring)
    · exact ((hasDerivAt_id' t).mul (Real.hasDerivAt_sin t)).neg.congr_deriv
        (by simp [M, mulVec, dotProduct, Fin.sum_univ_four])
    · exact (Real.hasDerivAt_cos t).congr_deriv
        (by simp [M, mulVec, dotProduct, Fin.sum_univ_four])
    · exact (Real.hasDerivAt_sin t).neg.congr_deriv
        (by simp [M, mulVec, dotProduct, Fin.sum_univ_four])
  have hysol : IsODESolutionOn (fun v => M *ᵥ v) Set.univ (Set.Ici 0) y :=
    fun t _ => ⟨Set.mem_univ _, (hyd t).hasDerivWithinAt⟩
  have hy0 : y 0 = ![0, 0, 1, 0] := by rw [hy]; ext i; fin_cases i <;> simp
  have hMsol : ∀ x : ℝ → Fin 4 → ℝ, IsODESolutionOn (fun v => M *ᵥ v) Set.univ (Set.Ici 0) x →
      x 0 = ![0, 0, 1, 0] → ∀ t, 0 ≤ t → x t = y t := fun x hx h0 t ht => by
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, eq_expm_mulVec_of_isODESolutionOn hysol t ht,
      h0, hy0]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [J, jordanBlock], ?_, ?_, ?_, ?_,
    hJe, hJv, ?_, ?_, ?_, ?_, ?_, hspecH, ?_, ?_, ?_, hR, ?_, ?_, hgeoM _ (Or.inl rfl), ?_,
    hgeoM _ (Or.inr rfl), fun x hx h0 t ht => by rw [hMsol x hx h0 t ht, hy], ?_⟩
  · rw [(triangular_eigenvalues _ (Or.inl hJtri)).2.1]
    ext μ; simp [toℂ, J, Fin.exists_fin_two, eq_comm]
  · have : LinearMap.ker (toℂ J - (0 : ℂ) • 1).mulVecLin = Submodule.span ℂ {![1, 0]} := by
      ext ξ
      rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · intro h
        have e0 := congrFun h 0
        simp [toℂ, J, mulVec, dotProduct, Fin.sum_univ_two] at e0
        refine ⟨ξ 0, ?_⟩
        ext i; fin_cases i <;> simp [e0]
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [toℂ, J, mulVec, dotProduct, Fin.sum_univ_two]
    rw [geoMult, this, finrank_span_singleton (by simp)]
  · rw [(triangular_eigenvalues _ (Or.inl hJtri)).2.2.1]
    simp [toℂ, J, Finset.filter_true_of_mem]
  · refine not_isLyapunovStable_linear_of_unbounded J ![0, 1] fun B => ⟨|B| + 1, by positivity, ?_⟩
    rw [hJv]
    refine lt_of_lt_of_le ?_ (abs_le_sqrt_dotProduct_self (![|B| + 1, 1] : Fin 2 → ℝ) 0)
    simp only [cons_val_zero]
    rw [abs_of_pos (by positivity)]
    linarith [le_abs_self B]
  · have : NeZero k := ⟨hk.ne'⟩
    rw [hZ0, spectrum.zero_eq]
  · have : toℂ Z - (0 : ℂ) • 1 = 0 := by rw [hZ0]; simp
    have h0 : (0 : Matrix (Fin k) (Fin k) ℂ).mulVecLin = 0 := LinearMap.ext fun x => by simp
    rw [geoMult, this, h0, LinearMap.ker_zero, finrank_top]
    simp
  · exact isLyapunovStable_linear_of_bound Z 1 fun x₀ t _ => by simp [hZe]
  · intro x hx t ht
    rw [eq_expm_mulVec_of_isODESolutionOn hx t ht, hZe, one_mulVec]
  · have : NeZero k := ⟨hk.ne'⟩
    refine not_isAsymptoticallyStable_linear_of Z (Pi.single 0 1) fun h => ?_
    have h1 : Tendsto (fun t => Real.sqrt ((expm Z t *ᵥ Pi.single 0 1) ⬝ᵥ
        (expm Z t *ᵥ Pi.single 0 1))) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun t => by
        have h1 : (Pi.single (0 : Fin k) (1 : ℝ)) ⬝ᵥ Pi.single 0 1 = 1 := by
          simp [dotProduct, Pi.single_apply]
        rw [hZe, one_mulVec, h1, Real.sqrt_one]
    exact one_ne_zero (tendsto_nhds_unique h1 h)
  · rw [algMult, hHc]; exact hmult _ _ hIne
  · rw [algMult, hHc, mul_comm]; exact hmult _ _ hIne.symm
  · have hH : H = !![0, -(-1); -1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    refine isLyapunovStable_linear_of_bound H 1 fun x₀ t _ => ?_
    rw [hH, sqrt_expm_rotation_mulVec]
    simp
  · ext μ; rw [hspecM]; simp
  · rw [algMult, hMch]; exact hmult2 _ _ hIne
  · rw [algMult, hMch, mul_comm (X - C Complex.I)]; exact hmult2 _ _ hIne.symm
  · refine not_isLyapunovStable_linear_of_unbounded M ![0, 0, 1, 0] fun B => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (|B| / (2 * π))
    have hpos : 0 < 2 * π := by positivity
    refine ⟨m * (2 * π), by positivity, ?_⟩
    have hx := hMsol _ (isODESolutionOn_expm_mulVec M ![0, 0, 1, 0]) (by simp [expm_zero])
      (m * (2 * π)) (by positivity)
    rw [hx]
    refine lt_of_lt_of_le ?_ (abs_le_sqrt_dotProduct_self (y (m * (2 * π))) 0)
    have hc : Real.cos (m * (2 * π)) = 1 := by
      exact Real.cos_nat_mul_two_pi m
    have hy1 : y (m * (2 * π)) 0 = m * (2 * π) := by rw [hy]; simp [hc]
    rw [hy1]
    rw [div_lt_iff₀ hpos] at hm
    rw [abs_of_nonneg (by positivity)]
    linarith [le_abs_self B]

/-! ### 10.6 The stability theorem for LTI systems -/

/-- `l10:thm:main` For `A ∈ ℝⁿˣⁿ` the following are equivalent: (i) the origin of `ẋ = Ax` is
asymptotically stable; (ii) it is globally exponentially stable; (iii) `‖e^{At}‖₂ → 0`; (iv) every
eigenvalue has `Re λ < 0`; (v) for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with
`AᵀP + PA = -Q`, and `P > 0`; (vi) there exist `P = Pᵀ > 0`, `Q = Qᵀ > 0` with `AᵀP + PA = -Q`.
DECISION: `List.TFAE`; (v) as in `l10:thm:lyapunov`. -/
theorem lti_stability (A : Matrix (Fin n) (Fin n) ℝ) :
    List.TFAE
      [IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ,
        IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ,
        Tendsto (fun t => matNorm2 (expm A t)) atTop (𝓝 0),
        ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0,
        ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
          ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P + P * A = -Q) ∧ P.PosDef ∧
            ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -Q → P' = P,
        ∃ P Q : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ Q.PosDef ∧ Aᵀ * P + P * A = -Q] :=
  LinearSystems.tfae_isAsymptoticallyStable_linear A

/-- `l10:pro:cost` Let `A` be Hurwitz, `Q = Qᵀ` any symmetric matrix and `P` the unique solution of
`AᵀP + PA = -Q`. Then for every `x₀`, `x(t) = e^{At}x₀` satisfies
`∫_0^∞ x(t)ᵀQx(t) dt = x₀ᵀPx₀`; in particular, with `Q = I`, `∫_0^∞ ‖x(t)‖₂² dt = x₀ᵀPx₀`.
DECISION: "the unique solution" is the hypothesis that `P` solves the equation (uniqueness for a
Hurwitz `A` is part of `l10:thm:lyapunov`); the integral over `(0, ∞)`, integrability stated. -/
theorem lyapunov_cost (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (hQ : Qᵀ = Q)
    (hPQ : Aᵀ * P + P * A = -Q) :
    (∀ x₀ : Fin n → ℝ,
      IntegrableOn (fun t => (expm A t *ᵥ x₀) ⬝ᵥ (Q *ᵥ (expm A t *ᵥ x₀))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, (expm A t *ᵥ x₀) ⬝ᵥ (Q *ᵥ (expm A t *ᵥ x₀))) = x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    (Q = 1 → ∀ x₀ : Fin n → ℝ,
      IntegrableOn (fun t => (expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, (expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) = x₀ ⬝ᵥ (P *ᵥ x₀)) :=
  LinearSystems.integral_quadForm_expm_eq A P Q hA hQ hPQ

/-- `l10:ex:cost` For `A = diag(-1, -2)` and `P = diag(1/2, 1/4)` (`Q = I`), from `x₀ = (1, 1)`,
`x(t) = (e^{-t}, e^{-2t})` and `∫_0^∞ ‖x(t)‖₂² dt = ∫_0^∞ (e^{-2t} + e^{-4t}) dt = 1/2 + 1/4 = 3/4
= x₀ᵀPx₀`. For the companion matrix `[0 1; -2 -3]` and the `P` of `l10:ex:solve`, from
`x₀ = (1, 0)` the response of `ÿ + 3ẏ + 2y = 0` has `∫_0^∞ (y² + ẏ²) dt = p₁₁ = 5/4`.
DECISION: integrals over `(0, ∞)`, integrability stated; `y = x₁`, `ẏ = x₂` (the companion state,
the derivative relation stated). -/
theorem cost_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 4]
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let P₃ : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 1 / 4; 1 / 4, 1 / 4]
    (∀ t, expm A t *ᵥ ![1, 1] = ![Real.exp (-t), Real.exp (-2 * t)]) ∧
    IntegrableOn (fun t => (expm A t *ᵥ ![1, 1]) ⬝ᵥ (expm A t *ᵥ ![1, 1])) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, (expm A t *ᵥ ![1, 1]) ⬝ᵥ (expm A t *ᵥ ![1, 1])) =
      ∫ t in Set.Ioi 0, (Real.exp (-2 * t) + Real.exp (-4 * t)) ∧
    (∫ t in Set.Ioi 0, (Real.exp (-2 * t) + Real.exp (-4 * t))) = 1 / 2 + 1 / 4 ∧
    (1 / 2 + 1 / 4 : ℝ) = 3 / 4 ∧ ![1, 1] ⬝ᵥ (P *ᵥ ![1, 1]) = 3 / 4 ∧
    (∀ t, HasDerivAt (fun s => (expm A₃ s *ᵥ ![1, 0]) 0) ((expm A₃ t *ᵥ ![1, 0]) 1) t) ∧
    IntegrableOn (fun t => (expm A₃ t *ᵥ ![1, 0]) 0 ^ 2 + (expm A₃ t *ᵥ ![1, 0]) 1 ^ 2)
      (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, ((expm A₃ t *ᵥ ![1, 0]) 0 ^ 2 + (expm A₃ t *ᵥ ![1, 0]) 1 ^ 2)) =
      P₃ 0 0 ∧
    P₃ 0 0 = 5 / 4 := by
  intro A P A₃ P₃
  have hA : A = diagonal ![-1, -2] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hx : ∀ t, expm A t *ᵥ ![1, 1] = ![Real.exp (-t), Real.exp (-2 * t)] := fun t => by
    rw [hA, expm_diagonal]
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  have hsq : ∀ t, (expm A t *ᵥ ![1, 1]) ⬝ᵥ (expm A t *ᵥ ![1, 1]) =
      Real.exp (-2 * t) + Real.exp (-4 * t) := fun t => by
    rw [hx]
    simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  obtain ⟨i2, v2⟩ := integral_exp_neg_mul_Ioi 2 two_pos
  obtain ⟨i3, v3⟩ := integral_exp_neg_mul_Ioi 3 (by norm_num)
  obtain ⟨i4, v4⟩ := integral_exp_neg_mul_Ioi 4 (by norm_num)
  have h24 : (∫ t in Set.Ioi 0, (Real.exp (-2 * t) + Real.exp (-4 * t))) = 1 / 2 + 1 / 4 := by
    rw [integral_add i2 i4, v2, v4]
  have hy : ∀ s, expm A₃ s *ᵥ ![1, 0] =
      ![2 * Real.exp (-s) - Real.exp (-2 * s), -2 * Real.exp (-s) + 2 * Real.exp (-2 * s)] :=
    fun s => by
      rw [companion_expm]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hy2 : ∀ t, (expm A₃ t *ᵥ ![1, 0]) 0 ^ 2 + (expm A₃ t *ᵥ ![1, 0]) 1 ^ 2 =
      8 * Real.exp (-2 * t) - 12 * Real.exp (-3 * t) + 5 * Real.exp (-4 * t) := fun t => by
    rw [hy]
    simp only [cons_val_zero, cons_val_one]
    have e2 : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have e3 : Real.exp (-3 * t) = Real.exp (-t) ^ 3 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have e4 : Real.exp (-4 * t) = Real.exp (-t) ^ 4 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e2, e3, e4]; ring
  have hI : IntegrableOn (fun t => 8 * Real.exp (-2 * t) - 12 * Real.exp (-3 * t) +
      5 * Real.exp (-4 * t)) (Set.Ioi 0) :=
    ((i2.const_mul 8).sub (i3.const_mul 12)).add (i4.const_mul 5)
  refine ⟨hx, ?_, ?_, h24, by norm_num, ?_, fun t => ?_, ?_, ?_, by norm_num [P₃]⟩
  · simp only [hsq]; exact i2.add i4
  · simp only [hsq]
  · simp [P, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · simp only [hy, cons_val_zero, cons_val_one]
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using hasDerivAt_exp_const_mul (-1) t
    have h2 := hasDerivAt_exp_const_mul (-2) t
    convert (h1.const_mul 2).sub h2 using 1; ring
  · simp only [hy2]; exact hI
  · simp only [hy2]
    have j8 : IntegrableOn (fun t : ℝ => 8 * Real.exp (-2 * t)) (Set.Ioi 0) := i2.const_mul 8
    have j12 : IntegrableOn (fun t : ℝ => 12 * Real.exp (-3 * t)) (Set.Ioi 0) := i3.const_mul 12
    have j5 : IntegrableOn (fun t : ℝ => 5 * Real.exp (-4 * t)) (Set.Ioi 0) := i4.const_mul 5
    have j812 : IntegrableOn (fun t : ℝ => 8 * Real.exp (-2 * t) - 12 * Real.exp (-3 * t))
        (Set.Ioi 0) := j8.sub j12
    rw [integral_add j812 j5, integral_sub j8 j12, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, v2, v3, v4]
    norm_num [P₃]

/-- `l10:thm:lasalle` Let `P = Pᵀ > 0` and `Q = Qᵀ ≥ 0` satisfy `AᵀP + PA = -Q`. The origin of
`ẋ = Ax` is asymptotically stable iff the only solution with `Qx(t) = 0` for all `t ≥ 0` is
`x ≡ 0`.
DECISION: solutions on `[0, ∞)`; "`x ≡ 0`" is `x(t) = 0` for all `t ≥ 0`. -/
theorem lasalle_lti (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hPQ : Aᵀ * P + P * A = -Q) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ ↔
      ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
        (∀ t, 0 ≤ t → Q *ᵥ x t = 0) → ∀ t, 0 ≤ t → x t = 0 :=
  LinearSystems.isAsymptoticallyStable_linear_iff_lasalle A P Q hP hQ hPQ

/-! ### 10.7 Discrete-time systems -/

/-- `l10:thm:dtmain` (part: equivalences) For `A ∈ ℝⁿˣⁿ` the following are equivalent: (i) the
origin of `x(t+1) = Ax(t)` is asymptotically stable; (ii) `‖A^t‖₂ → 0`; (iii) every eigenvalue
has `|λ| < 1`; (iv) for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with `AᵀPA - P = -Q`, and
`P > 0`; it is `P = ∑_{k ≥ 0} (Aᵀ)^kQA^k`; (v) there exist `P = Pᵀ > 0`, `Q = Qᵀ > 0` with
`AᵀPA - P = -Q`. And when (ii) holds, `‖A^t‖₂ ≤ Mρ^t` for some `M ≥ 1`, `ρ ∈ (0, 1)`.
DECISION: `List.TFAE`; the series as a `HasSum` in (iv); "and then" of (ii) as a separate
conjunct. -/
theorem dt_lti_stability (A : Matrix (Fin n) (Fin n) ℝ) :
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
      ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t) :=
  LinearSystems.tfae_isAsymptoticallyStableDT_linear A

/-- `l10:thm:dtmain` (part: stability) The origin of `x(t+1) = Ax(t)` is stable iff `|λ| ≤ 1` for
every eigenvalue and every eigenvalue with `|λ| = 1` is semisimple. -/
theorem dt_lti_marginal (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovStableDT (fun y => A *ᵥ y) Set.univ ↔
      (∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ ≤ 1) ∧
      ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ = 1 → IsSemisimpleEigenvalue (toℂ A) lam :=
  LinearSystems.isLyapunovStableDT_linear_iff A

/-- `l10:def:hurwitzschur` A square matrix `A` is Hurwitz if every eigenvalue has `Re λ < 0`, and
Schur (Schur stable) if every eigenvalue has `|λ| < 1`.
DECISION: the `IsHurwitz` and the `IsSchur`, for real `A`. -/
theorem hurwitzschur_spec (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsHurwitz A ↔ ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    (IsSchur A ↔ ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ < 1) :=
  LinearSystems.isHurwitz_isSchur_iff A

/-- `l10:ex:dt` `A = [2 1; 1 1]` has `χ_A(λ) = λ² - 3λ + 1` and eigenvalues `(3 ± √5)/2`; the
larger is `φ² ≈ 2.618` (`φ` the golden ratio), and the origin is unstable. `A = [0 1; -1/4 0]` has
`χ_A(λ) = λ² + 1/4`, eigenvalues `±i/2` of modulus `1/2 < 1`: asymptotically stable. Since
`A² = -I/4`, `A^{2m} = (-1/4)^m I`, `A^{2m+1} = (-1/4)^m A`, and with `Q = I`,
`P = ∑_k (Aᵀ)^kA^k = ∑_m (1/16)^m (I + AᵀA) = (16/15)[17/16 0; 0 2] = [17/15 0; 0 32/15]`, using
`AᵀA = diag(1/16, 1)`; `AᵀPA = diag(2/15, 17/15)` and `AᵀPA - P = -I`. Sampling preserves
stability: `A_d = e^{AT}` has the eigenvalues `e^{λᵢT}`, `|e^{λT}| = e^{T Re λ} < 1` iff
`Re λ < 0`, so `A` is Hurwitz iff `e^{AT}` is Schur,
for every `T > 0`; `λ ↦ e^{λT}` carries the left half-plane onto the punctured unit disk and the
imaginary axis onto the unit circle.
DECISION: "for every `T > 0`" quantified over `T > 0` and every real square `A`; "onto" is
equality of images. -/
theorem dt_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1 / 4, 0]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![17 / 15, 0; 0, 32 / 15]
    A₁.charpoly = X ^ 2 - C 3 * X + C 1 ∧
    spectrum ℂ (toℂ A₁) =
      {(((3 + Real.sqrt 5) / 2 : ℝ) : ℂ), (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)} ∧
    (3 + Real.sqrt 5) / 2 = ((1 + Real.sqrt 5) / 2) ^ 2 ∧
    |(3 + Real.sqrt 5) / 2 - 2.618| < 0.0005 ∧
    ¬ IsLyapunovStableDT (fun y => A₁ *ᵥ y) Set.univ ∧
    A₂.charpoly = X ^ 2 + C (1 / 4) ∧
    spectrum ℂ (toℂ A₂) = {Complex.I / 2, -Complex.I / 2} ∧
    (∀ lam ∈ spectrum ℂ (toℂ A₂), ‖lam‖ = 1 / 2) ∧
    IsAsymptoticallyStableDT (fun y => A₂ *ᵥ y) Set.univ ∧
    A₂ ^ 2 = -((1 / 4 : ℝ) • 1) ∧
    (∀ m : ℕ, A₂ ^ (2 * m) = (-1 / 4 : ℝ) ^ m • 1 ∧
      A₂ ^ (2 * m + 1) = (-1 / 4 : ℝ) ^ m • A₂) ∧
    HasSum (fun k : ℕ => A₂ᵀ ^ k * 1 * A₂ ^ k) P ∧
    HasSum (fun m : ℕ => (1 / 16 : ℝ) ^ m • (1 + A₂ᵀ * A₂)) P ∧
    (16 / 15 : ℝ) • !![17 / 16, 0; 0, 2] = P ∧
    A₂ᵀ * A₂ = !![1 / 16, 0; 0, 1] ∧
    A₂ᵀ * P * A₂ = !![2 / 15, 0; 0, 17 / 15] ∧ A₂ᵀ * P * A₂ - P = -1 ∧
    (∀ (lam : ℂ) (T : ℝ), 0 < T →
      ‖Complex.exp (lam * T)‖ = Real.exp (T * lam.re) ∧
      (‖Complex.exp (lam * T)‖ < 1 ↔ lam.re < 0)) ∧
    (∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) (T : ℝ), 0 < T →
      spectrum ℂ (toℂ (expm A T)) =
        (fun lam : ℂ => Complex.exp (lam * T)) '' spectrum ℂ (toℂ A) ∧
      (IsHurwitz A ↔ IsSchur (expm A T))) ∧
    ∀ T : ℝ, 0 < T →
      (fun lam : ℂ => Complex.exp (lam * T)) '' {lam | lam.re < 0} = {z | ‖z‖ < 1 ∧ z ≠ 0} ∧
      (fun lam : ℂ => Complex.exp (lam * T)) '' {lam | lam.re = 0} = {z | ‖z‖ = 1} := by
  intro A₁ A₂ P
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5c : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast h5
  have hs1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 5 < 2.237 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  -- the first matrix
  have hspec1 : spectrum ℂ (toℂ A₁) =
      {(((3 + Real.sqrt 5) / 2 : ℝ) : ℂ), (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)} := by
    ext μ
    rw [mem_spectrum_fin_two_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have : (μ - toℂ A₁ 0 0) * (μ - toℂ A₁ 1 1) - toℂ A₁ 0 1 * toℂ A₁ 1 0 =
        (μ - (((3 + Real.sqrt 5) / 2 : ℝ) : ℂ)) * (μ - (((3 - Real.sqrt 5) / 2 : ℝ) : ℂ)) := by
      simp only [toℂ, A₁, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
        empty_val', cons_val_fin_one]
      push_cast
      linear_combination (1 / 4 : ℂ) * h5c
    rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hA₂sq : A₂ ^ 2 = -((1 / 4 : ℝ) • 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₂, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hpow : ∀ m : ℕ, A₂ ^ (2 * m) = (-1 / 4 : ℝ) ^ m • 1 ∧
      A₂ ^ (2 * m + 1) = (-1 / 4 : ℝ) ^ m • A₂ := by
    intro m
    have h : A₂ ^ (2 * m) = (-1 / 4 : ℝ) ^ m • 1 := by
      rw [pow_mul, hA₂sq, ← neg_smul, smul_pow, one_pow]; norm_num
    exact ⟨h, by rw [pow_succ, h, smul_mul_assoc, one_mul]⟩
  have hTA : A₂ᵀ * A₂ = !![1 / 16, 0; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hspec2 : spectrum ℂ (toℂ A₂) = {Complex.I / 2, -Complex.I / 2} := by
    ext μ
    rw [mem_spectrum_fin_two_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have : (μ - toℂ A₂ 0 0) * (μ - toℂ A₂ 1 1) - toℂ A₂ 0 1 * toℂ A₂ 1 0 =
        (μ - Complex.I / 2) * (μ - -Complex.I / 2) := by
      simp only [toℂ, A₂, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
        empty_val', cons_val_fin_one]
      push_cast
      linear_combination (1 / 4 : ℂ) * Complex.I_sq
    rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hnorm2 : ∀ lam ∈ spectrum ℂ (toℂ A₂), ‖lam‖ = 1 / 2 := by
    intro lam hlam
    rw [hspec2, Set.mem_insert_iff, Set.mem_singleton_iff] at hlam
    rcases hlam with rfl | rfl <;> simp [Complex.norm_I]
  have hgeom : HasSum (fun m : ℕ => (1 / 16 : ℝ) ^ m) (16 / 15) := by
    convert hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hP : (16 / 15 : ℝ) • (1 + A₂ᵀ * A₂) = P := by
    rw [hTA]; ext i j; fin_cases i <;> fin_cases j <;> simp [P] <;> norm_num
  have hsum2 : HasSum (fun m : ℕ => (1 / 16 : ℝ) ^ m • (1 + A₂ᵀ * A₂)) P := by
    rw [← hP]; exact hgeom.smul_const _
  have hexpn : ∀ (lam : ℂ) (T : ℝ), 0 < T →
      ‖Complex.exp (lam * T)‖ = Real.exp (T * lam.re) ∧
      (‖Complex.exp (lam * T)‖ < 1 ↔ lam.re < 0) := by
    intro lam T hT
    have h : ‖Complex.exp (lam * T)‖ = Real.exp (T * lam.re) := by
      rw [Complex.norm_exp, Complex.re_mul_ofReal, mul_comm]
    refine ⟨h, ?_⟩
    rw [h, Real.exp_lt_one_iff]
    constructor
    · intro h'; by_contra h''; nlinarith
    · intro h'; nlinarith
  refine ⟨?_, hspec1, ?_, ?_, ?_, ?_, hspec2, hnorm2, ?_, hA₂sq, hpow, ?_, hsum2, ?_, hTA, ?_,
    ?_, hexpn, ?_, ?_⟩
  · rw [charpoly_fin_two, show A₁.trace = 3 by simp [A₁, trace_fin_two]; norm_num,
      show A₁.det = 1 by simp [A₁, det_fin_two]; norm_num, map_one]
  · linear_combination (-1 / 4 : ℝ) * h5
  · rw [abs_lt]; constructor <;> linarith
  · intro h
    have := ((isLyapunovStableDT_linear_iff A₁).1 h).1 _
      (by rw [hspec1]; exact Set.mem_insert _ _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith
  · rw [charpoly_fin_two, show A₂.trace = 0 by simp [A₂, trace_fin_two],
      show A₂.det = 1 / 4 by simp [A₂, det_fin_two]; norm_num]
    simp
  · refine ((tfae_isAsymptoticallyStableDT_linear A₂).1.out 1 3).2 fun lam hlam => ?_
    rw [hnorm2 lam hlam]; norm_num
  · have he : HasSum (fun m : ℕ => A₂ᵀ ^ (2 * m) * 1 * A₂ ^ (2 * m)) ((16 / 15 : ℝ) • 1) := by
      convert hgeom.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ) using 1
      funext m
      rw [← transpose_pow, (hpow m).1, mul_one, transpose_smul, transpose_one, smul_mul_smul,
        one_mul, ← mul_pow]
      norm_num
    have ho : HasSum (fun m : ℕ => A₂ᵀ ^ (2 * m + 1) * 1 * A₂ ^ (2 * m + 1))
        ((16 / 15 : ℝ) • (A₂ᵀ * A₂)) := by
      convert hgeom.smul_const (A₂ᵀ * A₂) using 1
      funext m
      rw [← transpose_pow, (hpow m).2, mul_one, transpose_smul, smul_mul_smul, ← mul_pow]
      norm_num
    have := HasSum.even_add_odd (f := fun k => A₂ᵀ ^ k * 1 * A₂ ^ k) he ho
    rwa [← smul_add, hP] at this
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A₂, P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A₂, P, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k A T hT
    have hsp := spectrum_toℂ_expm A T
    refine ⟨hsp, ?_⟩
    simp only [IsHurwitz, IsSchur, hsp, Set.forall_mem_image]
    exact forall₂_congr fun lam _ => ((hexpn lam T hT).2).symm
  · intro T hT
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hlog : ∀ z : ℂ, z ≠ 0 → Complex.exp (Complex.log z / T * T) = z ∧
        (Complex.log z / T).re = Real.log ‖z‖ / T := by
      intro z hz
      refine ⟨by rw [div_mul_cancel₀ _ hT0, Complex.exp_log hz], ?_⟩
      rw [Complex.div_ofReal_re, Complex.log_re]
    constructor
    · ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨lam, hlam, rfl⟩
        exact ⟨(hexpn lam T hT).2.2 hlam, Complex.exp_ne_zero _⟩
      · rintro ⟨hz1, hz0⟩
        refine ⟨Complex.log z / T, ?_, (hlog z hz0).1⟩
        rw [(hlog z hz0).2]
        exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.2 hz0) hz1) hT
    · ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨lam, hlam, rfl⟩
        rw [(hexpn lam T hT).1, hlam, mul_zero, Real.exp_zero]
      · intro hz1
        have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
        refine ⟨Complex.log z / T, ?_, (hlog z hz0).1⟩
        rw [(hlog z hz0).2, hz1, Real.log_one, zero_div]

/-! ### 10.8 Lyapunov's indirect method -/

/-- `l10:thm:indirect` Let `f : D → ℝⁿ` be continuously differentiable on an open `D ∋ 0` with
`f(0) = 0`, and `A = ∂f/∂x(0)`. If every eigenvalue of `A` has negative real part, the origin of
`ẋ = f(x)` is exponentially stable. More precisely, if `P > 0` solves `AᵀP + PA = -I`, there is
`η > 0` such that `V(x) = xᵀPx` satisfies `V̇(x) ≤ -½‖x‖₂²` on the ball `B_η`, and
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-t/(4λ_max(P))} ‖x(0)‖₂` for every trajectory that starts
sufficiently close to the origin.
DECISION: approved `conv-nonlinear-autonomous` with `ContDiffOn ℝ 1 f D` (the theorem's
hypothesis) in place of local Lipschitz continuity; `A` the approved `jacX` with no input; the
ball `B_η` lies in `D` (the proof chooses it so); "sufficiently close" is a neighborhood `U ∈ 𝓝 0`
on which solutions exist and every solution obeys the bound (as Ch. 9 `lyapunov_exponential`).
Proved from `l09:thm:es`, a book theorem. -/
theorem indirect_method (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0)
    (hHur : ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) :
    IsExponentiallyStable f D ∧
    ∀ (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), P.PosDef → Aᵀ * P + P * A = -1 →
      P.charpoly = ∏ i, (X - C (lamP i)) →
      (∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
        x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x)) ∧
      ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(t / (4 * ⨆ i, lamP i))) * Real.sqrt (x₀ ⬝ᵥ x₀) :=
  LinearSystems.lyapunov_indirect_method D f A hD h0 hf hf0 hA hHur

/-- `l10:ex:planarlin` For `ẋ₁ = -x₁ + 4x₂`, `ẋ₂ = -x₁ - x₂³` the Jacobian at the origin is
`A = [-1 4; -1 0]`, `χ_A(λ) = λ² + λ + 4`, `λ = -1/2 ± (√15/2)i`, `Re λ = -1/2 < 0`, so the origin
is exponentially stable (`l10:thm:indirect`). For `P = [p₁₁ p₁₂; p₁₂ p₂₂]`, `AᵀP + PA = -I` reads
`-2p₁₁ - 2p₁₂ = -1`, `4p₁₁ - p₁₂ - p₂₂ = 0`, `8p₁₂ = -1`, so `P = [5/8 -1/8; -1/8 21/8]`,
`det P = 13/8 > 0`, `P > 0`, with eigenvalues `(13 ± √65)/8`; the guaranteed local rate is
`1/(4λ_max(P)) = 2/(13 + √65) ≈ 0.095`, a fraction of the linear rate `1/2`. Along the nonlinear
system `V̇ = -‖x‖₂² + 2xᵀPr(x)` with `r(x) = (0, -x₂³)`, i.e.
`V̇ = -x₁² - x₂² + ¼x₁x₂³ - (21/4)x₂⁴`, and the quartic terms are dominated by the quadratic ones
for small `x`.
DECISION: `D = ℝ²`; "dominated for small `x`": on a neighborhood of `0` the quartic terms are at
most `½‖x‖₂²` in absolute value (the margin of `l10:thm:indirect`).
Exponential stability is proved via the linearization (`l10:thm:indirect`), as the book says
(as `l09:ex:planarrate`). -/
theorem planarlin_example :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![-x 0 + 4 * x 1, -x 0 - x 1 ^ 3]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 4; -1, 0]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 8, -1 / 8; -1 / 8, 21 / 8]
    let r : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![0, -x 1 ^ 3]
    let V : (Fin 2 → ℝ) → ℝ := fun y => y ⬝ᵥ (P *ᵥ y)
    jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0 = A ∧
    A.charpoly = X ^ 2 + X + C 4 ∧
    spectrum ℂ (toℂ A) =
      {-1 / 2 + (Real.sqrt 15 / 2 : ℝ) * Complex.I, -1 / 2 - (Real.sqrt 15 / 2 : ℝ) * Complex.I} ∧
    (∀ lam ∈ spectrum ℂ (toℂ A), lam.re = -1 / 2) ∧
    IsExponentiallyStable f Set.univ ∧
    (∀ p₁₁ p₁₂ p₂₂ : ℝ,
      Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] + !![p₁₁, p₁₂; p₁₂, p₂₂] * A = -1 ↔
        -2 * p₁₁ - 2 * p₁₂ = -1 ∧ 4 * p₁₁ - p₁₂ - p₂₂ = 0 ∧ 8 * p₁₂ = -1) ∧
    Aᵀ * P + P * A = -1 ∧ P.det = 13 / 8 ∧ P.PosDef ∧
    P.charpoly = (X - C ((13 - Real.sqrt 65) / 8)) * (X - C ((13 + Real.sqrt 65) / 8)) ∧
    1 / (4 * ((13 + Real.sqrt 65) / 8)) = 2 / (13 + Real.sqrt 65) ∧
    |2 / (13 + Real.sqrt 65) - 0.095| < 0.0005 ∧ 2 / (13 + Real.sqrt 65) < 1 / 2 ∧
    (∀ x, f x = A *ᵥ x + r x) ∧
    (∀ x, lieDeriv V f x = -(x ⬝ᵥ x) + 2 * (x ⬝ᵥ (P *ᵥ r x))) ∧
    (∀ x, lieDeriv V f x =
      -x 0 ^ 2 - x 1 ^ 2 + 1 / 4 * x 0 * x 1 ^ 3 - 21 / 4 * x 1 ^ 4) ∧
    ∃ U ∈ 𝓝 (0 : Fin 2 → ℝ), ∀ x ∈ U,
      |1 / 4 * x 0 * x 1 ^ 3 - 21 / 4 * x 1 ^ 4| ≤ 1 / 2 * (x ⬝ᵥ x) := by
  intro f A P r V
  have hfc : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_one,
      cons_val_zero, f] <;> fun_prop
  have hh : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 0 → ℝ) => (fun x (_ : Fin 0 → ℝ) => f x)
      z.1 z.2) := hfc.comp contDiff_fst
  have hjac : jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0 = A := by
    ext i j
    rw [(jacX_jacU_apply_eq_deriv _ hh 0 0).1 i j]
    fin_cases i <;> fin_cases j <;> simp [f, A, Function.update]
  have hs15 : ((Real.sqrt 15 : ℝ) : ℂ) ^ 2 = 15 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hspec : spectrum ℂ (toℂ A) =
      {-1 / 2 + (Real.sqrt 15 / 2 : ℝ) * Complex.I,
        -1 / 2 - (Real.sqrt 15 / 2 : ℝ) * Complex.I} := by
    refine spectrum_toℂ_fin_two A _ _ fun μ => ?_
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_ofNat]
    push_cast
    linear_combination ((Real.sqrt 15 : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4 : ℂ) * hs15
  have hre : ∀ lam ∈ spectrum ℂ (toℂ A), lam.re = -1 / 2 := by
    rw [hspec]
    rintro lam (rfl | rfl) <;> simp
  have hHur : ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0 := fun lam h => by
    rw [hre lam h]; norm_num
  have hES := (lyapunov_indirect_method Set.univ f A isOpen_univ (Set.mem_univ _)
    hfc.contDiffOn (by ext i; fin_cases i <;> simp [f]) hjac.symm hHur).1
  have hlyap : ∀ p₁₁ p₁₂ p₂₂ : ℝ,
      Aᵀ * !![p₁₁, p₁₂; p₁₂, p₂₂] + !![p₁₁, p₁₂; p₁₂, p₂₂] * A = -1 ↔
        -2 * p₁₁ - 2 * p₁₂ = -1 ∧ 4 * p₁₁ - p₁₂ - p₂₂ = 0 ∧ 8 * p₁₂ = -1 := by
    intro p₁₁ p₁₂ p₂₂
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h10 := congrFun (congrFun h 1) 0
      have h11 := congrFun (congrFun h 1) 1
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10 h11
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  have hPA : Aᵀ * P + P * A = -1 := (hlyap _ _ _).2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hdet : P.det = 13 / 8 := by simp [P, det_fin_two]; norm_num
  have hPpos : P.PosDef := posDef_fin_two_of (5 / 8) (-1 / 8) (21 / 8) (by norm_num) (by norm_num)
  have hs65 : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hs65p : 0 ≤ Real.sqrt 65 := Real.sqrt_nonneg _
  have hchar : P.charpoly = (X - C ((13 - Real.sqrt 65) / 8)) * (X - C ((13 + Real.sqrt 65) / 8)) :=
    charpoly_fin_two_eq_mul P _ _ (by simp [P, trace_fin_two]; ring)
      (by rw [hdet]; linear_combination (1 / 64 : ℝ) * hs65)
  have hlo : (7.95 : ℝ) < Real.sqrt 65 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 65 < 8.1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < 13 + Real.sqrt 65 := by positivity
  have hrate : 1 / (4 * ((13 + Real.sqrt 65) / 8)) = 2 / (13 + Real.sqrt 65) := by
    field_simp; ring
  have happrox : |2 / (13 + Real.sqrt 65) - 0.095| < 0.0005 := by
    rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; nlinarith
    · rw [sub_lt_comm, lt_div_iff₀ hpos]; nlinarith
  have hhalf : 2 / (13 + Real.sqrt 65) < 1 / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith
  have hfr : ∀ x, f x = A *ᵥ x + r x := fun x => by
    ext i; fin_cases i <;> simp [f, A, r, dotProduct, Fin.sum_univ_two]
    ring
  have hV1 : ∀ x, lieDeriv V f x = -(x ⬝ᵥ x) + 2 * (x ⬝ᵥ (P *ᵥ r x)) := fun x => by
    simp only [V]
    rw [lieDeriv_quadForm]
    simp [f, P, r, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hV2 : ∀ x, lieDeriv V f x =
      -x 0 ^ 2 - x 1 ^ 2 + 1 / 4 * x 0 * x 1 ^ 3 - 21 / 4 * x 1 ^ 4 := fun x => by
    simp only [V]
    rw [lieDeriv_quadForm]
    simp [f, P, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨hjac, ?_, hspec, hre, hES, hlyap, hPA, hdet, hPpos, hchar, hrate, happrox, hhalf, hfr,
    hV1, hV2, Metric.ball 0 (1 / 4), Metric.ball_mem_nhds _ (by norm_num), fun x hx => ?_⟩
  · rw [charpoly_fin_two]
    simp [A, trace_fin_two, det_fin_two]
  · rw [mem_ball_zero_iff] at hx
    have ha : |x 0| ≤ 1 / 4 := (norm_le_pi_norm x 0).trans hx.le
    have hb : |x 1| ≤ 1 / 4 := (norm_le_pi_norm x 1).trans hx.le
    have hb2 : x 1 ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
    have hab : |x 0 * x 1| ≤ (x 0 ^ 2 + x 1 ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
    have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by simp [dotProduct, Fin.sum_univ_two]; ring
    rw [hxx]
    have h1 : |1 / 4 * x 0 * x 1 ^ 3| ≤ 1 / 4 * ((x 0 ^ 2 + x 1 ^ 2) / 2) * (1 / 16) := by
      rw [show 1 / 4 * x 0 * x 1 ^ 3 = 1 / 4 * (x 0 * x 1) * x 1 ^ 2 by ring, abs_mul, abs_mul,
        abs_of_nonneg (sq_nonneg (x 1)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      gcongr
    have h2 : |21 / 4 * x 1 ^ 4| ≤ 21 / 4 * (1 / 16) * x 1 ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (x 1)]
    have := abs_sub (1 / 4 * x 0 * x 1 ^ 3) (21 / 4 * x 1 ^ 4)
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `l10:ex:pendulum` (part: hanging and inverted Jacobians) For `ẋ₁ = x₂`,
`ẋ₂ = -sin x₁ - bx₂`, `b > 0`, the Jacobian is `[0 1; -cos x₁  -b]`. At `(0, 0)` it is
`A = [0 1; -1 -b]`, `χ_A(λ) = λ² + bλ + 1`, trace `-b < 0`, determinant `1 > 0`, so both
eigenvalues have negative real part for every `b > 0`: `-b/2 ± ½√(b² - 4)`, complex for `b < 2`,
real for `b ≥ 2`. The hanging position is exponentially stable for every `b > 0`. At `(π, 0)` the
Jacobian `[0 1; 1 -b]` has determinant `-1 < 0`, a saddle with the positive eigenvalue
`-b/2 + ½√(b² + 4)`, and `l10:thm:indirect` does not apply.
DECISION: `D = ℝ²`; for `b < 2` the complex eigenvalues are written `-b/2 ± (i/2)√(4 - b²)`; "does
not apply" is: the Jacobian at `(π, 0)` is not Hurwitz.
Exponential stability of the hanging position is proved via the linearization
(`l10:thm:indirect`; as `l09:ex:planarrate`). -/
theorem pendulum_example (b : ℝ) (hb : 0 < b) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, -Real.sin (x 0) - b * x 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -b]
    let Aπ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, -b]
    (∀ x : Fin 2 → ℝ,
      jacX (fun y (_ : Fin 0 → ℝ) => f y) x 0 = !![0, 1; -Real.cos (x 0), -b]) ∧
    jacX (fun y (_ : Fin 0 → ℝ) => f y) 0 0 = A ∧
    A.charpoly = X ^ 2 + C b * X + 1 ∧ A.trace = -b ∧ A.det = 1 ∧
    (∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    (b < 2 → spectrum ℂ (toℂ A) =
      {(-b / 2 : ℝ) + (Real.sqrt (4 - b ^ 2) / 2 : ℝ) * Complex.I,
        (-b / 2 : ℝ) - (Real.sqrt (4 - b ^ 2) / 2 : ℝ) * Complex.I}) ∧
    (2 ≤ b → spectrum ℂ (toℂ A) =
      {((-b / 2 + Real.sqrt (b ^ 2 - 4) / 2 : ℝ) : ℂ),
        ((-b / 2 - Real.sqrt (b ^ 2 - 4) / 2 : ℝ) : ℂ)}) ∧
    IsExponentiallyStable f Set.univ ∧
    jacX (fun y (_ : Fin 0 → ℝ) => f y) ![π, 0] 0 = Aπ ∧ Aπ.det = -1 ∧ IsSaddle Aπ ∧
    0 < -b / 2 + Real.sqrt (b ^ 2 + 4) / 2 ∧
    ((-b / 2 + Real.sqrt (b ^ 2 + 4) / 2 : ℝ) : ℂ) ∈ spectrum ℂ (toℂ Aπ) ∧
    ¬ IsHurwitz Aπ := by
  intro f A Aπ
  have hfc : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_one,
      cons_val_zero, f] <;> fun_prop
  have hh : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 0 → ℝ) => (fun x (_ : Fin 0 → ℝ) => f x)
      z.1 z.2) := hfc.comp contDiff_fst
  have hjac : ∀ x : Fin 2 → ℝ,
      jacX (fun y (_ : Fin 0 → ℝ) => f y) x 0 = !![0, 1; -Real.cos (x 0), -b] := by
    intro x
    ext i j
    rw [(jacX_jacU_apply_eq_deriv _ hh x 0).1 i j]
    fin_cases i <;> fin_cases j <;> simp [f, Function.update]
  have hjac0 : jacX (fun y (_ : Fin 0 → ℝ) => f y) 0 0 = A := by
    rw [hjac]; simp [A]
  have hjacπ : jacX (fun y (_ : Fin 0 → ℝ) => f y) ![π, 0] 0 = Aπ := by
    rw [hjac]; simp [Aπ]
  have htr : A.trace = -b := by simp [A, trace_fin_two]
  have hdet : A.det = 1 := by simp [A, det_fin_two]
  have hchar : A.charpoly = X ^ 2 + C b * X + 1 := by
    rw [charpoly_fin_two, htr, hdet]; simp
  have hHur : ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0 := by
    intro μ hμ
    rw [mem_spectrum_fin_two_iff] at hμ
    simp only [toℂ, Fin.isValue, map_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      Complex.ofReal_zero, sub_zero, cons_val_one, Complex.ofReal_neg, sub_neg_eq_add,
      Complex.ofReal_one, mul_neg, mul_one, A] at hμ
    have hre := congrArg Complex.re hμ
    have him := congrArg Complex.im hμ
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, Complex.one_re, Complex.zero_re, Complex.mul_im, Complex.one_im,
      Complex.zero_im] at hre him
    by_contra hc
    rw [not_lt] at hc
    rcases mul_eq_zero.1 (show μ.im * (2 * μ.re + b) = 0 by linarith) with h | h
    · rw [h] at hre; nlinarith
    · linarith
  have hlt2 : b < 2 → spectrum ℂ (toℂ A) =
      {(-b / 2 : ℝ) + (Real.sqrt (4 - b ^ 2) / 2 : ℝ) * Complex.I,
        (-b / 2 : ℝ) - (Real.sqrt (4 - b ^ 2) / 2 : ℝ) * Complex.I} := by
    intro h2
    have hs : ((Real.sqrt (4 - b ^ 2) : ℝ) : ℂ) ^ 2 = 4 - (b : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring
    refine spectrum_toℂ_fin_two A _ _ fun μ => ?_
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    push_cast
    linear_combination ((Real.sqrt (4 - b ^ 2) : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4 : ℂ) * hs
  have hge2 : 2 ≤ b → spectrum ℂ (toℂ A) =
      {((-b / 2 + Real.sqrt (b ^ 2 - 4) / 2 : ℝ) : ℂ),
        ((-b / 2 - Real.sqrt (b ^ 2 - 4) / 2 : ℝ) : ℂ)} := by
    intro h2
    have hs : ((Real.sqrt (b ^ 2 - 4) : ℝ) : ℂ) ^ 2 = (b : ℂ) ^ 2 - 4 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring
    refine spectrum_toℂ_fin_two A _ _ fun μ => ?_
    simp only [A, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    push_cast
    linear_combination (1 / 4 : ℂ) * hs
  have hES := (lyapunov_indirect_method Set.univ f A isOpen_univ (Set.mem_univ _)
    hfc.contDiffOn (by ext i; fin_cases i <;> simp [f]) hjac0.symm hHur).1
  have hdetπ : Aπ.det = -1 := by simp [Aπ, det_fin_two]
  have hsadd : IsSaddle Aπ := (trace_det Aπ).1 (by rw [hdetπ]; norm_num)
  have hsq : b < Real.sqrt (b ^ 2 + 4) := by
    rw [Real.lt_sqrt hb.le]; linarith
  have hposev : 0 < -b / 2 + Real.sqrt (b ^ 2 + 4) / 2 := by linarith
  have hmem : ((-b / 2 + Real.sqrt (b ^ 2 + 4) / 2 : ℝ) : ℂ) ∈ spectrum ℂ (toℂ Aπ) := by
    have hs : ((Real.sqrt (b ^ 2 + 4) : ℝ) : ℂ) ^ 2 = (b : ℂ) ^ 2 + 4 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    rw [mem_spectrum_fin_two_iff]
    simp only [toℂ, Aπ, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one]
    push_cast
    linear_combination (1 / 4 : ℂ) * hs
  refine ⟨hjac, hjac0, hchar, htr, hdet, hHur, hlt2, hge2, hES, hjacπ, hdetπ, hsadd, hposev,
    hmem, fun h => ?_⟩
  have := h _ hmem
  rw [Complex.ofReal_re] at this
  linarith

/-- `l10:ex:pendulum` (part: inverted pendulum unstable) The inverted equilibrium `(π, 0)` of the
damped pendulum (`b > 0`) is unstable.
DECISION: stability of `(π, 0)` is that of the origin of the shifted system `g(z) = f(z + (π, 0))`
(`l09:pro:shift`), `D = ℝ²`.
Proved by Chetaev's instability theorem (`not_isLyapunovStable_of_chetaev`, `Stability/Chetaev`),
which the book states without proof in `l10:rem:indirectunstable`, with `V(z) = (b/2)z₁² + z₁z₂`,
`V̇ = z₂² + z₁ sin z₁`. -/
theorem pendulum_inverted_unstable (b : ℝ) (hb : 0 < b) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, -Real.sin (x 0) - b * x 1]
    ¬ IsLyapunovStable (fun z => f (z + ![π, 0])) Set.univ := by
  intro f
  set g := fun z => f (z + ![π, 0])
  have hg : ∀ z : Fin 2 → ℝ, g z = ![z 1, Real.sin (z 0) - b * z 1] := fun z => by
    ext i; fin_cases i <;> simp [g, f, Real.sin_add_pi, Matrix.vecHead, Matrix.vecTail]
  set V : (Fin 2 → ℝ) → ℝ := fun z => b / 2 * z 0 ^ 2 + z 0 * z 1
  have hlie : ∀ z, lieDeriv V g z = z 1 ^ 2 + z 0 * Real.sin (z 0) := fun z => by
    refine (lieDeriv_of_hasFDerivAt ((((hasFDerivAt_coord 0 z).pow 2).const_mul (b / 2)).add
      ((hasFDerivAt_coord 0 z).mul (hasFDerivAt_coord 1 z)))).trans ?_
    simp [hg]; ring
  have hgc : ContinuousOn g Set.univ := by
    rw [show g = fun z => ![z 1, Real.sin (z 0) - b * z 1] from funext hg]
    exact Continuous.continuousOn (by fun_prop)
  have hVc : ContDiff ℝ 1 V := by simp only [V]; fun_prop
  refine not_isLyapunovStable_of_chetaev (V := V) isOpen_univ hgc hVc.contDiffOn one_pos
    (fun _ _ => trivial) (fun δ hδ => ⟨![δ / 2, 0], ?_, ?_⟩) (fun z hz hV => ?_)
  · simp only [dotProduct_cons, head_cons, tail_cons, mul_zero, dotProduct_of_isEmpty, add_zero]
    rw [Real.sqrt_mul_self (by positivity)]
    linarith
  · simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero]
    positivity
  · rw [hlie]
    have h0 : z 0 ≠ 0 := by
      rintro h; simp [V, h] at hV
    have habs : |z 0| ≤ 1 := (abs_apply_le_sqrt_dotProduct z 0).trans hz
    have hpi : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
    have hs : 0 < z 0 * Real.sin (z 0) := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact mul_pos_of_neg_of_neg h (Real.sin_neg_of_neg_of_neg_pi_lt h
          (by linarith [neg_abs_le (z 0)]))
      · exact mul_pos h (Real.sin_pos_of_pos_of_lt_pi h (by linarith [le_abs_self (z 0)]))
    nlinarith [sq_nonneg (z 1)]

/-- `l10:ex:epidemic` (part: Jacobian and direct argument) The SIR model without vaccination,
`Ṡ = -βSI/N`, `İ = βSI/N - γI`, has the Jacobian `[0 -β; 0 β - γ]` at `(N, 0)`, with eigenvalues
`0` and `β - γ`. When `β > γ` the eigenvalue `β - γ` is positive. When `β < γ` the eigenvalues are
`0` and `β - γ < 0`, the zero eigenvalue on the axis. Every state `(S̄, 0)` is an equilibrium, so
`(N, 0)` is not asymptotically stable. A solution from a physical initial state stays physical
(`S, I ≥ 0`, `S + I ≤ N` for all `t ≥ 0`). In every physical state,
`İ = (βS/N - γ)I ≤ (β - γ)I`, whence `I(t) ≤ e^{(β-γ)t}I(0) → 0` when `β < γ`; since `Ṡ ≤ 0`, `S`
decreases to a limit below `N` whenever `I(0) > 0`.
DECISION: `N, β, γ > 0` (as Ch. 5 `sir_example`); `D = ℝ²`; stability of `(N, 0)` is that of the
origin of the shifted system (`l09:pro:shift`); only the initial state is assumed physical
(`S(0), I(0) ≥ 0`, `S(0) + I(0) ≤ N`), and the invariance of the physical triangle for all
`t ≥ 0`, for every `β, γ > 0`, is a claim; "the zero
eigenvalue puts the linearization in the inconclusive case" is: `A` is not Hurwitz; "the decay
of the infection" and "decreases to a limit below `N`" are stated for `β < γ`, the case the book
discusses. -/
theorem epidemic_example (N β γ : ℝ) (hN : 0 < N) (hβ : 0 < β) (hγ : 0 < γ) (t₀ : ℝ) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun x => ![-β * (x 0 * x 1) / N, β * (x 0 * x 1) / N - γ * x 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -β; 0, β - γ]
    jacX (fun x (_ : Fin 0 → ℝ) => f x) ![N, 0] 0 = A ∧
    spectrum ℂ (toℂ A) = {0, ((β - γ : ℝ) : ℂ)} ∧
    (γ < β → 0 < β - γ) ∧
    (β < γ → β - γ < 0) ∧ ¬ IsHurwitz A ∧
    (∀ Sbar : ℝ, IsEquilibriumFrom (fun _ => f) t₀ ![Sbar, 0]) ∧
    ¬ IsAsymptoticallyStable (fun z => f (z + ![N, 0])) Set.univ ∧
    (∀ S I : ℝ, 0 ≤ S → 0 ≤ I → S + I ≤ N → (β * S / N - γ) * I ≤ (β - γ) * I) ∧
    ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      0 ≤ x 0 0 → 0 ≤ x 0 1 → x 0 0 + x 0 1 ≤ N →
      (∀ t, 0 ≤ t → 0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧ x t 0 + x t 1 ≤ N) ∧
      (β < γ →
        (∀ t, 0 ≤ t → x t 1 ≤ Real.exp ((β - γ) * t) * x 0 1) ∧
        Tendsto (fun t => x t 1) atTop (𝓝 0) ∧
        (∀ t, 0 ≤ t → f (x t) 0 ≤ 0) ∧
        (0 < x 0 1 → AntitoneOn (fun t => x t 0) (Set.Ici 0) ∧
          ∃ L : ℝ, L < N ∧ Tendsto (fun t => x t 0) atTop (𝓝 L))) := by
  intro f A
  have hh : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 0 → ℝ) => (fun x (_ : Fin 0 → ℝ) => f x)
      z.1 z.2) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_one,
      cons_val_zero, f] <;> fun_prop
  have hd2 : deriv (fun s => β * (N * s) / N - γ * s) 0 = β - γ :=
    (((((hasDerivAt_id (0 : ℝ)).const_mul N).const_mul β).div_const N).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul γ)).deriv.trans (by field_simp)
  have hjac : jacX (fun x (_ : Fin 0 → ℝ) => f x) ![N, 0] 0 = A := by
    ext i j
    rw [(jacX_jacU_apply_eq_deriv _ hh ![N, 0] 0).1 i j]
    fin_cases i <;> fin_cases j <;> simp [f, A, hd2]
    field_simp
  have hspec : spectrum ℂ (toℂ A) = {0, ((β - γ : ℝ) : ℂ)} := by
    ext μ
    rw [mem_spectrum_fin_two_iff]
    simp [toℂ, A, sub_eq_zero]
  have hineq : ∀ S I : ℝ, 0 ≤ S → 0 ≤ I → S + I ≤ N → (β * S / N - γ) * I ≤ (β - γ) * I := by
    intro S I hS hI hSI
    have : β * S / N ≤ β := by rw [div_le_iff₀ hN]; nlinarith
    nlinarith
  refine ⟨hjac, hspec, fun h => by linarith, fun h => by linarith, fun h => ?_,
    fun Sbar t _ => ?_, ?_, hineq, fun x hx hS0 hI0 hsum => ?_⟩
  · have := h 0 (by rw [hspec]; simp)
    simp at this
  · change f ![Sbar, 0] = 0
    ext i; fin_cases i <;> simp [f]
  · rintro ⟨-, δ, hδ, h⟩
    set z₀ : Fin 2 → ℝ := ![δ / 2, 0]
    have hz : Real.sqrt (z₀ ⬝ᵥ z₀) = δ / 2 := by
      have : z₀ ⬝ᵥ z₀ = (δ / 2) * (δ / 2) := by simp [z₀, dotProduct, Fin.sum_univ_two]
      rw [this, Real.sqrt_mul_self (by linarith)]
    have hf0 : f (z₀ + ![N, 0]) = 0 := by ext i; fin_cases i <;> simp [f, z₀]
    have := (h z₀ (by rw [hz]; linarith)).2 (fun _ => z₀)
      (fun t _ => ⟨Set.mem_univ _, by
        change HasDerivWithinAt _ (f (z₀ + ![N, 0])) _ _
        rw [hf0]; exact hasDerivWithinAt_const _ _ _⟩) rfl
    simp only [hz] at this
    have := tendsto_nhds_unique tendsto_const_nhds this
    linarith
  have hcont : ContinuousOn x (Set.Ici 0) := fun t ht => (hx t ht).2.continuousWithinAt
  have hcS : ContinuousOn (fun t => x t 0) (Set.Ici 0) := continuousOn_pi.1 hcont 0
  have hcI : ContinuousOn (fun t => x t 1) (Set.Ici 0) := continuousOn_pi.1 hcont 1
  have hdS : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => x t 0) (-β * (x t 0 * x t 1) / N)
      (Set.Ici 0) t := fun t ht => by
    simpa [f] using hasDerivWithinAt_pi.1 (hx t ht).2 0
  have hdI : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => x t 1)
      (β * (x t 0 * x t 1) / N - γ * x t 1) (Set.Ici 0) t := fun t ht => by
    simpa [f] using hasDerivWithinAt_pi.1 (hx t ht).2 1
  have hI : ∀ t, 0 ≤ t → 0 ≤ x t 1 :=
    nonneg_of_hasDerivWithinAt_mul_self (fun t => x t 1) (fun t => β * x t 0 / N - γ)
      (((hcS.const_smul β).div_const N).sub continuousOn_const)
      (fun t ht => (hdI t ht).congr_deriv (by ring)) hI0
  have hS : ∀ t, 0 ≤ t → 0 ≤ x t 0 :=
    nonneg_of_hasDerivWithinAt_mul_self (fun t => x t 0) (fun t => -β * x t 1 / N)
      ((hcI.const_smul (-β)).div_const N)
      (fun t ht => (hdS t ht).congr_deriv (by ring)) hS0
  have hSI : ∀ t, 0 ≤ t → x t 0 + x t 1 ≤ N := by
    intro t ht
    have := le_exp_mul_of_deriv_le_neg_mul (fun t => x t 0 + x t 1) (fun t => -γ * x t 1) 0
      (fun s hs => ((hdS s hs).add (hdI s hs)).congr_deriv (by ring))
      (fun s hs => by nlinarith [hI s hs]) t ht
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at this
    linarith
  refine ⟨fun t ht => ⟨hS t ht, hI t ht, hSI t ht⟩, fun hβγ => ?_⟩
  have hdec : ∀ t, 0 ≤ t → x t 1 ≤ Real.exp ((β - γ) * t) * x 0 1 := by
    intro t ht
    have := le_exp_mul_of_deriv_le_neg_mul (fun t => x t 1)
      (fun t => β * (x t 0 * x t 1) / N - γ * x t 1) (γ - β) hdI
      (fun s hs => by
        have := hineq _ _ (hS s hs) (hI s hs) (hSI s hs)
        have e : β * (x s 0 * x s 1) / N - γ * x s 1 = (β * x s 0 / N - γ) * x s 1 := by ring
        rw [e]; linarith) t ht
    rwa [neg_sub] at this
  have hSanti : AntitoneOn (fun t => x t 0) (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcS ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => ((hdS t (le_of_lt ht)).hasDerivAt
        (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [((hdS t (le_of_lt ht)).hasDerivAt (Ici_mem_nhds ht)).deriv]
      have : 0 ≤ β * (x t 0 * x t 1) / N :=
        div_nonneg (mul_nonneg hβ.le (mul_nonneg (hS t ht.le) (hI t ht.le))) hN.le
      have e : -β * (x t 0 * x t 1) / N = -(β * (x t 0 * x t 1) / N) := by ring
      rw [e]; linarith
  refine ⟨hdec, ?_, fun t ht => ?_, fun hI0' => ⟨hSanti, ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (g := fun _ => (0 : ℝ)) (h := fun t => Real.exp ((β - γ) * t) * x 0 1) ?_ ?_ ?_
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : β - γ < 0))).mul_const (x 0 1)
    · filter_upwards [eventually_ge_atTop 0] with t ht using hI t ht
    · filter_upwards [eventually_ge_atTop 0] with t ht using hdec t ht
  · change -β * (x t 0 * x t 1) / N ≤ 0
    have : 0 ≤ β * (x t 0 * x t 1) / N :=
      div_nonneg (mul_nonneg hβ.le (mul_nonneg (hS t ht) (hI t ht))) hN.le
    have e : -β * (x t 0 * x t 1) / N = -(β * (x t 0 * x t 1) / N) := by ring
    rw [e]; linarith
  · set g : ℝ → ℝ := fun t => x (max t 0) 0
    have hg : Antitone g := fun a b hab =>
      hSanti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hbdd : BddBelow (Set.range g) := ⟨0, by
      rintro _ ⟨t, rfl⟩; exact hS _ (le_max_right t 0)⟩
    refine ⟨⨅ t, g t, ?_, (tendsto_atTop_ciInf hg hbdd).congr' ?_⟩
    · have h1 : (⨅ t, g t) ≤ g 0 := ciInf_le hbdd 0
      have h2 : g 0 = x 0 0 := by simp [g]
      linarith
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simp [g, max_eq_left ht]

/-- `l10:ex:epidemic` (part: outbreak) When `β > γ` the disease-free state `(N, 0)` is unstable.
DECISION: as `epidemic_example`.
Proved by Chetaev's instability theorem (`not_isLyapunovStable_of_chetaev`, `Stability/Chetaev`),
which the book states without proof in `l10:rem:indirectunstable`, with `V(z) = I`,
`V̇ = I(β - γ + βz₀/N) > 0` for `I > 0` near the origin. -/
theorem epidemic_unstable (N β γ : ℝ) (hN : 0 < N) (hβ : 0 < β) (hγ : 0 < γ) (hR : γ < β) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun x => ![-β * (x 0 * x 1) / N, β * (x 0 * x 1) / N - γ * x 1]
    ¬ IsLyapunovStable (fun z => f (z + ![N, 0])) Set.univ := by
  intro f
  have _ := hγ
  set g := fun z => f (z + ![N, 0])
  have hg : ∀ z : Fin 2 → ℝ, g z = ![-β * ((z 0 + N) * z 1) / N,
      β * ((z 0 + N) * z 1) / N - γ * z 1] := fun z => by
    ext i; fin_cases i <;> simp [g, f, Matrix.vecHead, Matrix.vecTail]
  set V : (Fin 2 → ℝ) → ℝ := fun z => z 1
  have hlie : ∀ z, lieDeriv V g z = β * ((z 0 + N) * z 1) / N - γ * z 1 := fun z => by
    refine (lieDeriv_of_hasFDerivAt (hasFDerivAt_coord 1 z)).trans ?_
    simp [hg]
  have hgc : ContinuousOn g Set.univ := by
    rw [show g = fun z => ![-β * ((z 0 + N) * z 1) / N,
      β * ((z 0 + N) * z 1) / N - γ * z 1] from funext hg]
    exact Continuous.continuousOn (by fun_prop)
  have hr : 0 < N * (β - γ) / (2 * β) := by
    have : 0 < β - γ := by linarith
    positivity
  have hVc : ContDiff ℝ 1 V := by simp only [V]; fun_prop
  refine not_isLyapunovStable_of_chetaev (V := V) isOpen_univ hgc hVc.contDiffOn hr
    (fun _ _ => trivial) (fun δ hδ => ⟨![0, δ / 2], ?_, ?_⟩) (fun z hz hV => ?_)
  · simp only [dotProduct_cons, head_cons, mul_zero, tail_cons, dotProduct_of_isEmpty, add_zero,
      zero_add]
    rw [Real.sqrt_mul_self (by positivity)]
    linarith
  · change (0 : ℝ) < δ / 2
    positivity
  · rw [hlie]
    have habs := (abs_apply_le_sqrt_dotProduct z 0).trans hz
    have hz0 : -(N * (β - γ) / (2 * β)) ≤ z 0 := by linarith [neg_abs_le (z 0)]
    have hkey : 0 < β - γ + β * z 0 / N := by
      have : -(β - γ) / 2 ≤ β * z 0 / N := by
        rw [le_div_iff₀ hN]
        have := mul_le_mul_of_nonneg_left hz0 hβ.le
        rw [show β * -(N * (β - γ) / (2 * β)) = -(β - γ) / 2 * N by field_simp] at this
        linarith
      linarith
    have : β * ((z 0 + N) * z 1) / N - γ * z 1 = z 1 * (β - γ + β * z 0 / N) := by
      field_simp; ring
    rw [this]
    exact mul_pos hV hkey

end LinearSystemsBook.Ch10

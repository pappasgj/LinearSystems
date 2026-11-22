/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 9 (Lyapunov Stability)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with it are in the
library (modules `Model/Linearization` and `Stability/Lyapunov`).

Standing assumption.
- `l09:standing:169` (end of §9.1, scope: the rest of the chapter): the origin is the equilibrium
  under study, and `f` is locally Lipschitz on the domain of interest. For the autonomous system
  `ẋ = f(x)` on an open set `D ∋ 0` (§9.2) every statement carries the hypotheses
  `IsOpen D`, `0 ∈ D`, `LocallyLipschitzOn D f`, `f 0 = 0`; a worked example states them as
  claims about its own `f` (`LocallyLipschitzOn D f`, `f 0 = 0`). In discrete time (§9.7) the
  book drops the Lipschitz condition ("No Lipschitz condition is needed"): `f` is continuous on
  `D` (`ContinuousOn f D`).

Conventions (DICTIONARY.md):
- `f : (Fin n → ℝ) → Fin n → ℝ` total, with a domain `D : Set (Fin n → ℝ)`; values outside `D`
  play no role. A solution on a set of times `I` is `IsODESolutionOn f D I x` (stays in `D`,
  derivative within `I`). "The solution from `x₀`, for all `t ≥ 0`" is read as "a solution on
  `[0, ∞)` from `x₀` exists, and every solution on `[0, ∞)` from `x₀` has the property"
  (solutions are unique under the standing assumption);
- Euclidean norms are `√(x ⬝ᵥ x)` and their squares `x ⬝ᵥ x` (approved `conv-norms-Rn`,
  `conv-euclid-sq`; never Mathlib's sup norm `‖x‖` on `Fin n → ℝ`); "a neighborhood of the
  origin" is a set in `𝓝 0`; local Lipschitz continuity does not depend on the norm;
- scalar systems live on `Fin 1 → ℝ` (`x 0` is the scalar, `|x 0| = √(x ⬝ᵥ x)`);
- `V̇ = ∇V · f` is `lieDeriv V f x` (`fderiv ℝ V x (f x)`), with `V` continuously differentiable
  on the open `D` (`ContDiffOn ℝ 1 V D`);
- discrete time: the solution is the iterate `f^[t] x₀`, `t : ℕ`;
- "decays like `t^{-1/2}`" is `=Θ[atTop] t^{-1/2}`; "`f(x) = x - x³ + O(x⁵)`" is `=O[𝓝 0]`;
- as approved: eigenvalues `spectrum ℂ (toℂ A)`, lists with repetition through `charpoly`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Asymptotics
open scoped Matrix Real

namespace LinearSystemsBook.Ch09

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 9.1 Equilibria -/

/-- `l09:def:equilibrium` A state `x*` is an equilibrium of `ẋ = f(t, x)`, `t ≥ t₀`, if
`f(t, x*) = 0` for all `t ≥ t₀`; of `x(t+1) = f(t, x(t))` if `f(t, x*) = x*` for all `t ≥ t₀`.
DECISION: continuous time `ℝ`, discrete time `ℤ` (as Ch. 8); `f` is defined for all times and its
values before `t₀` play no role. -/
theorem equilibrium_spec (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (g : ℤ → (Fin n → ℝ) → Fin n → ℝ)
    (t₀ : ℝ) (k₀ : ℤ) (xstar : Fin n → ℝ) :
    (IsEquilibriumFrom f t₀ xstar ↔ ∀ t, t₀ ≤ t → f t xstar = 0) ∧
    (IsDTEquilibriumFrom g k₀ xstar ↔ ∀ t, k₀ ≤ t → g t xstar = xstar) :=
  LinearSystems.isEquilibriumFrom_iff f g t₀ k₀ xstar

/-- `l09:ex:lineareq` For `ẋ = Ax` the equilibria are the null space of `A`; if `A` is
invertible the origin is the only one; if `A` is singular they are never isolated. For
`A = [-1 1; 0 0]`, `N(A) = span{(1, 1)}`, the solution from `x₀` is `x₂(t) = x₂₀`,
`x₁(t) = x₂₀ + (x₁₀ - x₂₀)e^{-t}`, and it converges to the equilibrium `(x₂₀, x₂₀)`, not to the
origin. For `ẋ = A(t)x` the equilibria are `⋂_{t ≥ t₀} N(A(t))`; for `x(t+1) = Ax(t)` the
solutions of `(A - I)x = 0`. In every linear case the origin is an equilibrium.
DECISION: "never isolated": every neighborhood of an equilibrium contains another one; the
solution of the `2 × 2` example is any differentiable solution on `ℝ` (approved
`conv-zi-solution`); "not to the origin" is stated for `x₂₀ ≠ 0`. -/
theorem lineareq_example (A : Matrix (Fin n) (Fin n) ℝ) (Atv : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) (k₀ : ℤ) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, 0]
    (∀ x, IsEquilibriumFrom (fun _ y => A *ᵥ y) t₀ x ↔ x ∈ LinearMap.ker A.mulVecLin) ∧
    (IsUnit A.det → ∀ x, IsEquilibriumFrom (fun _ y => A *ᵥ y) t₀ x ↔ x = 0) ∧
    (¬ IsUnit A.det → ∀ x, IsEquilibriumFrom (fun _ y => A *ᵥ y) t₀ x →
      ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ≠ x ∧ IsEquilibriumFrom (fun _ y => A *ᵥ y) t₀ y) ∧
    LinearMap.ker A₀.mulVecLin = Submodule.span ℝ {![1, 1]} ∧
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A₀ *ᵥ x t) t) →
      (∀ t, x t 1 = x 0 1 ∧ x t 0 = x 0 1 + (x 0 0 - x 0 1) * Real.exp (-t)) ∧
      Tendsto x atTop (𝓝 ![x 0 1, x 0 1]) ∧
      IsEquilibriumFrom (fun _ y => A₀ *ᵥ y) t₀ ![x 0 1, x 0 1] ∧
      (x 0 1 ≠ 0 → ¬ Tendsto x atTop (𝓝 0))) ∧
    (∀ x, IsEquilibriumFrom (fun t y => Atv t *ᵥ y) t₀ x ↔
      x ∈ ⋂ t ∈ Set.Ici t₀, (LinearMap.ker (Atv t).mulVecLin : Set (Fin n → ℝ))) ∧
    (∀ x, IsDTEquilibriumFrom (fun _ y => A *ᵥ y) k₀ x ↔ (A - 1) *ᵥ x = 0) ∧
    IsEquilibriumFrom (fun _ y => A *ᵥ y) t₀ 0 ∧
    IsEquilibriumFrom (fun t y => Atv t *ᵥ y) t₀ 0 ∧
    IsDTEquilibriumFrom (fun _ y => A *ᵥ y) k₀ 0 := by
  intro A₀
  have hker : ∀ x, IsEquilibriumFrom (fun _ y => A *ᵥ y) t₀ x ↔ A *ᵥ x = 0 := fun x =>
    ⟨fun h => h t₀ le_rfl, fun h t _ => h⟩
  refine ⟨fun x => (hker x).trans (by simp), fun hA x => ?_, fun hA x hx U hU => ?_, ?_,
    fun x hx => ?_, fun x => ?_, fun x => ?_, fun t _ => mulVec_zero A,
    fun t _ => mulVec_zero (Atv t), fun t _ => mulVec_zero A⟩
  · rw [hker]
    refine ⟨fun h => ?_, fun h => h ▸ mulVec_zero A⟩
    have := (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 hA))
    exact this (h.trans (mulVec_zero A).symm)
  · obtain ⟨v, hv0, hv⟩ : ∃ v ≠ 0, A *ᵥ v = 0 := by
      rw [Matrix.exists_mulVec_eq_zero_iff]
      exact (isUnit_iff_ne_zero.not.1 hA) |> not_not.1
    have hc : Tendsto (fun c : ℝ => x + c • v) (𝓝[≠] 0) (𝓝 x) := by
      have : Continuous fun c : ℝ => x + c • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨c, hcU, hc0⟩ := ((hc.eventually hU).and self_mem_nhdsWithin).exists
    refine ⟨x + c • v, hcU, fun h => hc0 ?_, (hker _).2 ?_⟩
    · have : c • v = 0 := by simpa using h
      exact (smul_eq_zero.1 this).resolve_right hv0
    · rw [mulVec_add, mulVec_smul, hv, (hker x).1 hx, smul_zero, add_zero]
  · ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp [A₀, mulVec, dotProduct, Fin.sum_univ_two] at h0
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simp; linarith
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp [A₀, mulVec, dotProduct, Fin.sum_univ_two]
  · have hd : ∀ t, HasDerivAt (fun s => x s 0) (-x t 0 + x t 1) t ∧
        HasDerivAt (fun s => x s 1) 0 t := fun t => by
      have h0 := hasDerivAt_pi.1 (hx t) 0
      have h1 := hasDerivAt_pi.1 (hx t) 1
      simp only [A₀, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
        cons_val_fin_one] at h0 h1
      exact ⟨by convert h0 using 1; ring, by convert h1 using 1; ring⟩
    have h1 : ∀ t, x t 1 = x 0 1 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hd s).2.differentiableAt)
        (fun s => (hd s).2.deriv) t 0
    have h0 : ∀ t, x t 0 = x 0 1 + (x 0 0 - x 0 1) * Real.exp (-t) := fun t => by
      have hg : ∀ s, HasDerivAt (fun s => Real.exp s * (x s 0 - x 0 1)) 0 s := fun s => by
        have := (Real.hasDerivAt_exp s).mul ((hd s).1.sub_const (x 0 1))
        convert this using 1
        rw [h1 s]; ring
      have := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
        (fun s => (hg s).deriv) t 0
      simp only [Real.exp_zero, one_mul] at this
      have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc x t 0 = x 0 1 + Real.exp (-t) * (Real.exp t * (x t 0 - x 0 1)) := by
            rw [← mul_assoc, mul_comm (Real.exp (-t)), he]; ring
        _ = _ := by rw [this]; ring
    have hlim : Tendsto x atTop (𝓝 ![x 0 1, x 0 1]) := by
      rw [tendsto_pi_nhds]
      intro i; fin_cases i
      · have : Tendsto (fun t => x 0 1 + (x 0 0 - x 0 1) * Real.exp (-t)) atTop
            (𝓝 (x 0 1 + (x 0 0 - x 0 1) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
        simp only [mul_zero, add_zero] at this
        exact this.congr fun t => (h0 t).symm
      · exact tendsto_const_nhds.congr fun t => (h1 t).symm
    refine ⟨fun t => ⟨h1 t, h0 t⟩, hlim, fun t _ => ?_, fun hc h => ?_⟩
    · ext i; fin_cases i <;> simp [A₀, mulVec, dotProduct, Fin.sum_univ_two]
    · have := tendsto_nhds_unique hlim h
      exact hc (by simpa using congrFun this 0)
  · simp only [IsEquilibriumFrom, IsEquilibrium, Set.mem_iInter, Set.mem_Ici, SetLike.mem_coe,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
  · simp only [IsDTEquilibriumFrom, sub_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun h => h k₀ le_rfl, fun h t _ => h⟩

/-- `l09:ex:pendulumeq` The pendulum `θ̈ + bθ̇ + sin θ = 0` (`g/ℓ = 1`, `b ≥ 0`), state
`x = (θ, θ̇)`, `f(x) = (x₂, -sin x₁ - bx₂)`: the equilibria are `(kπ, 0)`, `k ∈ ℤ`. For `b = 0`
the linearization (l07:ex:pendulum) is a center at the hanging position and a saddle at the
upright one.
DECISION: an autonomous `f` is `fun _ => f` in `IsEquilibriumFrom`, for every initial time; the
linearization is the approved `jacX` of `f` with no input (`Fin 0`). -/
theorem pendulumeq_example (b : ℝ) (hb : 0 ≤ b) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, -Real.sin (x 0) - b * x 1]
    (∀ (t₀ : ℝ) (x : Fin 2 → ℝ), IsEquilibriumFrom (fun _ => f) t₀ x ↔
      ∃ k : ℤ, x = ![k * π, 0]) ∧
    (b = 0 → IsCenter (jacX (fun (x : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => f x) ![0, 0] 0) ∧
      IsSaddle (jacX (fun (x : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => f x) ![π, 0] 0)) := by
  intro f
  have _ := hb
  have hjac : ∀ xbar : Fin 2 → ℝ,
      jacX (fun (x : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => f x) xbar 0 =
        !![0, 1; -Real.cos (xbar 0), -b] := by
    intro xbar
    have hd : DifferentiableAt ℝ f xbar := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · change DifferentiableAt ℝ (fun x : Fin 2 → ℝ => x 1) xbar
        fun_prop
      · change DifferentiableAt ℝ (fun x : Fin 2 → ℝ => -Real.sin (x 0) - b * x 1) xbar
        fun_prop
    ext i j
    simp only [jacX, Matrix.of_apply]
    rw [fderiv_pi_single_apply_eq_deriv_update _ xbar hd i j]
    fin_cases i <;> fin_cases j <;> simp [f, Function.update]
  refine ⟨fun t₀ x => ⟨fun h => ?_, fun ⟨k, hk⟩ t _ => ?_⟩, fun hb0 => ⟨?_, ?_⟩⟩
  · have h := h t₀ le_rfl
    have h0 : x 1 = 0 := by simpa [f, IsEquilibrium] using congrFun h 0
    have h1 : -Real.sin (x 0) - b * x 1 = 0 := by simpa [f, IsEquilibrium] using congrFun h 1
    rw [h0, mul_zero, sub_zero, neg_eq_zero, Real.sin_eq_zero_iff] at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, by ext i; fin_cases i <;> simp [hk, h0]⟩
  · subst hk
    ext i; fin_cases i <;> simp [f, Real.sin_int_mul_pi]
  · rw [hjac, hb0]
    refine ⟨0, 1, one_ne_zero, charpoly_fin_two_eq_mul _ _ _ ?_ ?_, rfl⟩
    · simp [toℂ, trace_fin_two]
    · simp [toℂ, det_fin_two]
  · rw [hjac, hb0]
    refine ⟨-1, 1, by norm_num, charpoly_fin_two_eq_mul _ _ _ ?_ ?_, by norm_num, by norm_num⟩
    · simp [trace_fin_two]
    · simp [det_fin_two]

/-- `l09:ex:bistable` `ẋ = x - x³ = x(1 - x)(1 + x)` has the equilibria `-1, 0, 1`; `f > 0` on
`(0, 1)` and `(-∞, -1)`, `f < 0` on `(-1, 0)` and `(1, ∞)`. A solution from any `x₀ > 0` moves
toward `1`, from any `x₀ < 0` toward `-1`; only the solution from `0` stays at `0`.
DECISION: scalar state in `Fin 1 → ℝ`; "moves toward `1`" is convergence to `1`; solutions on
`[0, ∞)` (`IsODESolutionOn`, `D = ℝ`). -/
theorem bistable_example :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![x 0 - x 0 ^ 3]
    (∀ s : ℝ, s - s ^ 3 = s * (1 - s) * (1 + s)) ∧
    (∀ (t₀ : ℝ) (x : Fin 1 → ℝ), IsEquilibriumFrom (fun _ => f) t₀ x ↔
      x 0 = -1 ∨ x 0 = 0 ∨ x 0 = 1) ∧
    (∀ s : ℝ, (0 < s ∧ s < 1) ∨ s < -1 → 0 < s - s ^ 3) ∧
    (∀ s : ℝ, (-1 < s ∧ s < 0) ∨ 1 < s → s - s ^ 3 < 0) ∧
    ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      (0 < x 0 0 → Tendsto (fun t => x t 0) atTop (𝓝 1)) ∧
      (x 0 0 < 0 → Tendsto (fun t => x t 0) atTop (𝓝 (-1))) ∧
      ((∀ t, 0 ≤ t → x t 0 = 0) ↔ x 0 0 = 0) := by
  intro f
  have hfac : ∀ s : ℝ, s - s ^ 3 = s * (1 - s) * (1 + s) := fun s => by ring
  refine ⟨hfac, fun t₀ x => ⟨fun h => ?_, fun h t _ => ?_⟩, fun s hs => ?_, fun s hs => ?_,
    fun x hx => ⟨fun h => ?_, fun h => ?_, ⟨fun h => h 0 le_rfl, fun h t ht => ?_⟩⟩⟩
  · have h0 : x 0 * (1 - x 0) * (1 + x 0) = 0 := by
      rw [← hfac]; simpa [f, IsEquilibrium] using congrFun (h t₀ le_rfl) 0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (by linarith))
    · exact Or.inl (by linarith)
  · ext i; fin_cases i
    rcases h with h | h | h <;> norm_num [f, h]
  · rw [hfac]
    rcases hs with ⟨h1, h2⟩ | h1
    · exact mul_pos (mul_pos h1 (by linarith)) (by linarith)
    · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (by linarith)
  · rw [hfac]
    rcases hs with ⟨h1, h2⟩ | h1
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2 (by linarith)) (by linarith)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (by linarith)
  · have := tendsto_bistable_sol h.ne'
    rw [abs_of_pos h, div_self h.ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (eq_bistable_of_isODESolutionOn hx t ht).symm
  · have := tendsto_bistable_sol h.ne
    rw [abs_of_neg h, div_neg, div_self h.ne] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (eq_bistable_of_isODESolutionOn hx t ht).symm
  · rw [eq_bistable_of_isODESolutionOn hx t ht, h, zero_div]

/-- `l09:pro:shift` (part: continuous time) If `x*` is an equilibrium of `ẋ = f(t, x)` and
`z = x - x*`, then `ż = g(t, z)` with `g(t, z) = f(t, z + x*)`, and `z = 0` is an equilibrium of
the new system.
DECISION: "`z` satisfies `ż = g(t, z)`" is pointwise: wherever `x` has derivative `f(t, x(t))`
(within any set of times `S`), `z` has derivative `g(t, z(t))`. -/
theorem shift_equilibrium (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t₀ : ℝ) (xstar : Fin n → ℝ)
    (h : IsEquilibriumFrom f t₀ xstar) :
    let g : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t z => f t (z + xstar)
    IsEquilibriumFrom g t₀ 0 ∧
    ∀ (x : ℝ → Fin n → ℝ) (S : Set ℝ) (t : ℝ), HasDerivWithinAt x (f t (x t)) S t →
      HasDerivWithinAt (fun s => x s - xstar) (g t (x t - xstar)) S t :=
  LinearSystems.isEquilibriumFrom_shift f t₀ xstar h

/-- `l09:pro:shift` (part: discrete time) The same in discrete time with
`g(t, z) = f(t, z + x*) - x*`.
DECISION: integer times; pointwise in `t`. -/
theorem shift_equilibrium_dt (f : ℤ → (Fin n → ℝ) → Fin n → ℝ) (t₀ : ℤ) (xstar : Fin n → ℝ)
    (h : IsDTEquilibriumFrom f t₀ xstar) :
    let g : ℤ → (Fin n → ℝ) → Fin n → ℝ := fun t z => f t (z + xstar) - xstar
    IsDTEquilibriumFrom g t₀ 0 ∧
    ∀ (x : ℤ → Fin n → ℝ) (t : ℤ), x (t + 1) = f t (x t) →
      x (t + 1) - xstar = g t (x t - xstar) :=
  LinearSystems.isDTEquilibriumFrom_shift f t₀ xstar h

/-! ### 9.2 Stability in the sense of Lyapunov -/

/-- `l09:def:stable` The origin of `ẋ = f(x)` (`f(0) = 0`, `f` locally Lipschitz on the open
`D ∋ 0`) is stable if for every `ε > 0` there is `δ > 0` with `‖x(0)‖₂ < δ ⇒ ‖x(t)‖₂ < ε` for all
`t ≥ 0`; unstable if it is not stable.
DECISION: "`x(t)` for all `t ≥ 0`" requires a solution on `[0, ∞)` (inside `D`) to exist, and the
bound is claimed for every such solution; "unstable" is `¬ IsLyapunovStable f D`. -/
theorem stable_spec (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    IsLyapunovStable f D ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ →
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
          ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ε :=
  LinearSystems.isLyapunovStable_iff D f hD h0 hf hf0

/-- `l09:ex:oscstable` For `ẋ = [0 1; -1 0]x` the solution is the rotation
`x(t) = [cos t  sin t; -sin t  cos t]x₀`, so `‖x(t)‖₂ = ‖x₀‖₂`; `δ = ε` works and the origin is
stable. It is not attractive: no trajectory other than the equilibrium approaches the origin.
DECISION: `D = ℝ²`; solutions on `[0, ∞)`; the norm identity is stated squared. -/
theorem oscstable_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => A *ᵥ x
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      x t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ x 0 ∧
      x t ⬝ᵥ x t = x 0 ⬝ᵥ x 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      Real.sqrt (x 0 ⬝ᵥ x 0) < ε → ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ε) ∧
    IsLyapunovStable f Set.univ ∧
    ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 ≠ 0 →
      ¬ Tendsto x atTop (𝓝 0) := by
  intro A f
  have hnorm : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      x t ⬝ᵥ x t = x 0 ⬝ᵥ x 0 := fun x hx t ht => by
    rw [eq_rotation_of_isODESolutionOn hx t ht, rotation_dotProduct]
  refine ⟨locallyLipschitzOn_mulVec _ _, by simp [f], fun x hx t ht =>
    ⟨eq_rotation_of_isODESolutionOn hx t ht, hnorm x hx t ht⟩,
    fun ε _ x hx h t ht => by rw [hnorm x hx t ht]; exact h, isLyapunovStable_rotation,
    fun x hx hne hlim => ?_⟩
  have h1 := (continuous_sqrt_dotProduct.tendsto (0 : Fin 2 → ℝ)).comp hlim
  have h2 : Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 (Real.sqrt (x 0 ⬝ᵥ x 0))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hnorm x hx t ht])
  have := tendsto_nhds_unique h2 h1
  simp only [dotProduct_zero, Real.sqrt_zero] at this
  exact (sqrt_dotProduct_self_pos hne).ne' this

/-- `l09:def:as` The origin is asymptotically stable if it is stable and there is `δ₀ > 0` with
`‖x(0)‖₂ < δ₀ ⇒ lim_{t→∞} ‖x(t)‖₂ = 0`.
DECISION: solutions read as in `l09:def:stable`. -/
theorem as_spec (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    IsAsymptoticallyStable f D ↔
      IsLyapunovStable f D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
          Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0) :=
  LinearSystems.isAsymptoticallyStable_iff D f hD h0 hf hf0

/-- `l09:def:roa` If the origin is asymptotically stable, its region of attraction is the set of
initial states whose solutions are defined for all `t ≥ 0` and converge to the origin; the
origin is globally asymptotically stable if the region of attraction is `ℝⁿ`.
DECISION: `regionOfAttraction f D` is defined for every system; "defined for all `t ≥ 0`" is the
existence of a solution on `[0, ∞)`, and every such solution converges. -/
theorem roa_spec (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hAS : IsAsymptoticallyStable f D) :
    (∀ x₀ : Fin n → ℝ, x₀ ∈ regionOfAttraction f D ↔
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → Tendsto x atTop (𝓝 0)) ∧
    (IsGloballyAsymptoticallyStable f D ↔ regionOfAttraction f D = Set.univ) :=
  LinearSystems.mem_regionOfAttraction_iff D f hD h0 hf hf0 hAS

/-- `l09:def:es` The origin is exponentially stable if there are `M ≥ 1`, `μ > 0`, `δ₀ > 0` with
`‖x(0)‖₂ < δ₀ ⇒ ‖x(t)‖₂ ≤ Me^{-μt}‖x(0)‖₂` for all `t ≥ 0`; globally exponentially stable if the
bound holds for all `x(0) ∈ ℝⁿ`.
DECISION: solutions read as in `l09:def:stable`; "globally": the same `M`, `μ` for every
`x(0)`. -/
theorem es_spec (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    (IsExponentiallyStable f D ↔
      ∃ M μ δ₀ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
    (IsGloballyExponentiallyStable f D ↔
      ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ x₀ : Fin n → ℝ,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) :=
  LinearSystems.isExponentiallyStable_iff D f hD h0 hf hf0

/-- `l09:pro:hierarchy` (part: implications) Exponential stability implies asymptotic stability,
and asymptotic stability implies stability. -/
theorem hierarchy (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    (IsExponentiallyStable f D → IsAsymptoticallyStable f D) ∧
    (IsAsymptoticallyStable f D → IsLyapunovStable f D) :=
  LinearSystems.stability_hierarchy D f hD h0 hf hf0

/-- `l09:pro:hierarchy` (part: strictness) Neither implication can be reversed: some system
(satisfying the standing assumption) is stable but not asymptotically stable, and some is
asymptotically but not exponentially stable.
DECISION: "cannot be reversed" is the existence of such systems, in some dimension, on `D = ℝⁿ` (the
book's witnesses: the harmonic oscillator and `ẋ = -x³`). -/
theorem hierarchy_strict :
    (∃ (k : ℕ) (f : (Fin k → ℝ) → Fin k → ℝ), LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
      IsLyapunovStable f Set.univ ∧ ¬ IsAsymptoticallyStable f Set.univ) ∧
    (∃ (k : ℕ) (f : (Fin k → ℝ) → Fin k → ℝ), LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
      IsAsymptoticallyStable f Set.univ ∧ ¬ IsExponentiallyStable f Set.univ) :=
  LinearSystems.stability_hierarchy_strict

/-- `l09:ex:scalar` `ẋ = λx` has the solution `x(t) = e^{λt}x(0)`, `|x(t)| = e^{λt}|x(0)|`. If
`λ < 0` the origin is exponentially stable with `M = 1`, `μ = -λ`, and globally so. If `λ = 0`
every point is an equilibrium, `x(t) ≡ x(0)`, and the origin is stable (`δ = ε`) but not
asymptotically stable. If `λ > 0` it is unstable: with `ε = 1`, any `x(0) ≠ 0` gives
`|x(t)| > 1` for `t > λ⁻¹ ln(1/|x(0)|)`.
DECISION: scalar state in `Fin 1 → ℝ`, `D = ℝ`, solutions on `[0, ∞)`. -/
theorem scalar_example (lam : ℝ) :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![lam * x 0]
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
    (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      x t 0 = Real.exp (lam * t) * x 0 0 ∧ |x t 0| = Real.exp (lam * t) * |x 0 0|) ∧
    (lam < 0 →
      (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        |x t 0| ≤ 1 * Real.exp (-(-lam) * t) * |x 0 0|) ∧
      IsExponentiallyStable f Set.univ ∧ IsGloballyExponentiallyStable f Set.univ) ∧
    (lam = 0 →
      (∀ (t₀ : ℝ) (y : Fin 1 → ℝ), IsEquilibriumFrom (fun _ => f) t₀ y) ∧
      (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        x t = x 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
        |x 0 0| < ε → ∀ t, 0 ≤ t → |x t 0| < ε) ∧
      IsLyapunovStable f Set.univ ∧ ¬ IsAsymptoticallyStable f Set.univ) ∧
    (0 < lam →
      (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 0 ≠ 0 →
        ∀ t, 0 ≤ t → lam⁻¹ * Real.log (1 / |x 0 0|) < t → 1 < |x t 0|) ∧
      ¬ IsLyapunovStable f Set.univ) := by
  intro f
  have hsol := @eq_scalar_linear_of_isODESolutionOn lam
  have habs : ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
      |x t 0| = Real.exp (lam * t) * |x 0 0| := fun x hx t ht => by
    rw [hsol hx t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hex : ∀ x₀ : Fin 1 → ℝ, ∃ x, IsODESolutionOn f Set.univ (Set.Ici 0) x ∧ x 0 = x₀ :=
    fun x₀ => ⟨_, isODESolutionOn_scalar_linear lam (x₀ 0), by ext i; fin_cases i; simp⟩
  have hbound : lam < 0 → ∀ x₀ : Fin 1 → ℝ,
      (∃ x, IsODESolutionOn f Set.univ (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤ 1 * Real.exp (-(-lam) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) :=
    fun _ x₀ => ⟨hex x₀, fun x hx h0 t ht => by
      rw [sqrt_dotProduct_fin_one, sqrt_dotProduct_fin_one, habs x hx t ht, h0, neg_neg,
        one_mul]⟩
  -- a solution from `![c]`
  have hc : ∀ c : ℝ, (fun t => ![Real.exp (lam * t) * c]) 0 = ![c] := fun c => by
    ext i; fin_cases i; simp
  refine ⟨locallyLipschitzOn_fin_one (φ := fun s => lam * s) (by fun_prop),
    by ext i; fin_cases i; simp [f], fun x hx t ht => ⟨hsol hx t ht, habs x hx t ht⟩,
    fun hl => ⟨fun x hx t ht => by rw [habs x hx t ht, neg_neg, one_mul],
      ⟨1, -lam, 1, le_rfl, by linarith, one_pos, fun x₀ _ => hbound hl x₀⟩,
      ⟨1, -lam, le_rfl, by linarith, hbound hl⟩⟩, fun hl => ?_, fun hl => ?_⟩
  · subst hl
    have hconst : ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → ∀ t, 0 ≤ t →
        x t = x 0 := fun x hx t ht => by
      ext i; fin_cases i; simpa using hsol hx t ht
    refine ⟨fun t₀ y t _ => by ext i; fin_cases i; simp [f],
      hconst, fun ε _ x hx h t ht => by rw [hconst x hx t ht]; exact h, fun ε hε => ⟨ε, hε,
        fun x₀ hx₀ => ⟨hex x₀, fun x hx h0 t ht => by rw [hconst x hx t ht, h0]; exact hx₀⟩⟩, ?_⟩
    rintro ⟨_, δ, hδ, h⟩
    have hb := (h ![δ / 2] (by
      rw [sqrt_dotProduct_fin_one, Matrix.cons_val_zero, abs_of_pos (by linarith)]; linarith)).2 _
      (isODESolutionOn_scalar_linear 0 (δ / 2)) (hc _)
    simp only [zero_mul, Real.exp_zero, one_mul] at hb
    have := tendsto_nhds_unique hb tendsto_const_nhds
    simp only [sqrt_dotProduct_fin_one] at this
    simp only [Matrix.cons_val_zero] at this
    rw [abs_of_pos (by linarith)] at this
    linarith
  · have hgrow : ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 0 ≠ 0 →
        ∀ t, 0 ≤ t → lam⁻¹ * Real.log (1 / |x 0 0|) < t → 1 < |x t 0| := by
      intro x hx hne t ht hlt
      have ha := abs_pos.2 hne
      rw [habs x hx t ht]
      rw [inv_mul_lt_iff₀ hl] at hlt
      have h1 : 1 / |x 0 0| < Real.exp (lam * t) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / |x 0 0|)]
        exact Real.exp_lt_exp.2 hlt
      rw [div_lt_iff₀ ha] at h1
      linarith
    refine ⟨hgrow, fun hs => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hs 1 one_pos
    have hx₀ : Real.sqrt (![δ / 2] ⬝ᵥ ![δ / 2]) < δ := by
      rw [sqrt_dotProduct_fin_one, Matrix.cons_val_zero, abs_of_pos (by linarith)]; linarith
    have hsol' := isODESolutionOn_scalar_linear lam (δ / 2)
    set t := max 0 (lam⁻¹ * Real.log (1 / |δ / 2|)) + 1
    have ht : 0 ≤ t := by positivity
    have hlt : lam⁻¹ * Real.log (1 / |(fun t => ![Real.exp (lam * t) * (δ / 2)]) 0 0|) < t := by
      rw [hc]
      simp only [Matrix.cons_val_zero]
      linarith [le_max_right 0 (lam⁻¹ * Real.log (1 / |δ / 2|))]
    have h1 := hgrow _ hsol' (by simp; linarith) t ht hlt
    have h2 := (h _ hx₀).2 _ hsol' (hc _) t ht
    rw [sqrt_dotProduct_fin_one] at h2
    simp only [Matrix.cons_val_zero] at h1 h2
    linarith

/-- `l09:ex:cubic` `ẋ = -x³`: for `x₀ ≠ 0` the solution is `x(t) = x₀/√(1 + 2x₀²t)`; since
`|x(t)| ≤ |x₀|` the origin is stable with `δ = ε`, and since `x(t) → 0` for every `x₀` it is
globally asymptotically stable. It is not exponentially stable. Convergence is algebraic, of order
`t^{-1/2}`.
DECISION: scalar state in `Fin 1 → ℝ`, `D = ℝ`, solutions on `[0, ∞)`; "of order `t^{-1/2}`" is
`x(t) =Θ(t^{-1/2})` as `t → ∞` for `x₀ ≠ 0`. -/
theorem cubic_example :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![-x 0 ^ 3]
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
    (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 0 ≠ 0 →
      ∀ t, 0 ≤ t → x t 0 = x 0 0 / Real.sqrt (1 + 2 * x 0 0 ^ 2 * t)) ∧
    (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → |x t 0| ≤ |x 0 0|) ∧
    (∀ ε : ℝ, 0 < ε → ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      |x 0 0| < ε → ∀ t, 0 ≤ t → |x t 0| < ε) ∧
    IsLyapunovStable f Set.univ ∧
    (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      Tendsto x atTop (𝓝 0)) ∧
    IsGloballyAsymptoticallyStable f Set.univ ∧ ¬ IsExponentiallyStable f Set.univ ∧
    ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → x 0 0 ≠ 0 →
      (fun t => x t 0) =Θ[atTop] fun t => t ^ (-(1 / 2 : ℝ)) := by
  intro f
  have hle : ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → |x t 0| ≤ |x 0 0| := fun x hx t ht => by
    rw [eq_cubic_of_isODESolutionOn hx t ht]; exact abs_cubic_sol_le _ t ht
  refine ⟨locallyLipschitzOn_fin_one (φ := fun s => -s ^ 3) (by fun_prop),
    by ext i; fin_cases i; simp [f], fun x hx _ => eq_cubic_of_isODESolutionOn hx, hle,
    fun ε _ x hx h t ht => (hle x hx t ht).trans_lt h, isLyapunovStable_cubic,
    fun x hx => tendsto_zero_cubic hx, isGloballyAsymptoticallyStable_cubic,
    not_isExponentiallyStable_cubic, fun x hx hne => ?_⟩
  set c := x 0 0
  have hc : 0 < c ^ 2 := by positivity
  refine isTheta_rpow_neg_half_of_sq_bounds (c₁ := c ^ 2 / (1 + 2 * c ^ 2)) (c₂ := 1)
    (by positivity) one_pos ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hw : 0 < 1 + 2 * c ^ 2 * t := by positivity
  rw [eq_cubic_of_isODESolutionOn hx t ht0.le, div_pow, Real.sq_sqrt hw.le]
  refine ⟨ht0, ?_, ?_⟩
  · rw [div_div, div_le_div_iff₀ (by positivity) hw]
    nlinarith
  · rw [div_le_div_iff₀ hw ht0]
    nlinarith

/-- `l09:ex:bistableclass` For `ẋ = x - x³`: shifting `x* = 1` gives `ż = -2z - 3z² - z³`, and
`x* = -1` gives `ż = -2z + 3z² - z³`. For `x* = 1` and `0 < ε < 1`, `δ = ε`: from `|x₀ - 1| < δ`,
`|x(t) - 1|` is nonincreasing and stays below `ε`, and `x(t) → 1` monotonically. So `x* = 1` is
asymptotically stable with region of attraction `(0, ∞)`, and `x* = -1` with `(-∞, 0)`; neither is
globally asymptotically stable. For `x* = 0` and `ε = 1/2`: any `x₀ ∈ (0, δ)` moves monotonically
to `1` and eventually exceeds `1/2`; the origin is unstable. In fact `x* = ±1` are exponentially
stable.
DECISION: "`x*` is (asymptotically, exponentially) stable" is the property of the origin of the
shifted system `g(z) = f(z + x*)` (l09:pro:shift); its region of attraction `(0, ∞)` for `x` is
`{z | z + 1 > 0}`; "moves monotonically" is `MonotoneOn` or `AntitoneOn` on `[0, ∞)`; the monotone
motion to `1` is stated for every `x₀ ∈ (0, 1)`. -/
theorem bistableclass_example :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![x 0 - x 0 ^ 3]
    let g₁ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun z => f (z + ![1])
    let g₂ : (Fin 1 → ℝ) → Fin 1 → ℝ := fun z => f (z + ![-1])
    (∀ z, g₁ z = ![-2 * z 0 - 3 * z 0 ^ 2 - z 0 ^ 3]) ∧
    (∀ z, g₂ z = ![-2 * z 0 + 3 * z 0 ^ 2 - z 0 ^ 3]) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      |x 0 0 - 1| < ε →
        AntitoneOn (fun t => |x t 0 - 1|) (Set.Ici 0) ∧ (∀ t, 0 ≤ t → |x t 0 - 1| < ε) ∧
        Tendsto (fun t => x t 0) atTop (𝓝 1) ∧
        (MonotoneOn (fun t => x t 0) (Set.Ici 0) ∨ AntitoneOn (fun t => x t 0) (Set.Ici 0))) ∧
    IsAsymptoticallyStable g₁ Set.univ ∧
    regionOfAttraction g₁ Set.univ = {z | 0 < z 0 + 1} ∧
    IsAsymptoticallyStable g₂ Set.univ ∧
    regionOfAttraction g₂ Set.univ = {z | z 0 - 1 < 0} ∧
    ¬ IsGloballyAsymptoticallyStable g₁ Set.univ ∧ ¬ IsGloballyAsymptoticallyStable g₂ Set.univ ∧
    (∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → 0 < x 0 0 → x 0 0 < 1 →
      MonotoneOn (fun t => x t 0) (Set.Ici 0) ∧ Tendsto (fun t => x t 0) atTop (𝓝 1) ∧
      ∃ t, 0 ≤ t ∧ 1 / 2 < x t 0) ∧
    ¬ IsLyapunovStable f Set.univ ∧
    IsExponentiallyStable g₁ Set.univ ∧ IsExponentiallyStable g₂ Set.univ := by
  intro f g₁ g₂
  obtain ⟨hes₁, has₁, hroa₁, hgas₁⟩ := bistable_shift_stability (σ := 1) (Or.inl rfl)
  obtain ⟨hes₂, has₂, hroa₂, hgas₂⟩ := bistable_shift_stability (σ := -1) (Or.inr rfl)
  -- every solution from `x₀ > 0` tends to `1`
  have htend : ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x → 0 < x 0 0 →
      Tendsto (fun t => x t 0) atTop (𝓝 1) := fun x hx h => by
    have := tendsto_bistable_sol h.ne'
    rw [abs_of_pos h, div_self h.ne'] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (eq_bistable_of_isODESolutionOn hx t ht).symm
  have heq : ∀ x : ℝ → Fin 1 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      Set.EqOn (fun t => x 0 0 / Real.sqrt (x 0 0 ^ 2 + (1 - x 0 0 ^ 2) * Real.exp (-2 * t)))
        (fun t => x t 0) (Set.Ici 0) := fun x hx t ht =>
    (eq_bistable_of_isODESolutionOn hx t ht).symm
  refine ⟨fun z => ?_, fun z => ?_, fun ε hε hε1 x hx h0 => ?_, has₁, ?_, has₂, ?_, hgas₁, hgas₂,
    fun x hx h0 h1 => ?_, fun hst => ?_, hes₁, hes₂⟩
  · ext i; fin_cases i; simp [g₁, f, vecHead]; ring
  · ext i; fin_cases i; simp [g₂, f, vecHead]; ring
  · have hx0 : 0 < x 0 0 := by rw [abs_lt] at h0; linarith
    obtain ⟨hm1, hm2⟩ := bistable_sol_mono hx0
    have hanti : AntitoneOn (fun t => |x t 0 - 1|) (Set.Ici 0) := by
      rcases le_total (x 0 0) 1 with hle | hle
      · obtain ⟨hmono, hb⟩ := hm1 hle
        refine AntitoneOn.congr (f₁ := fun t => 1 - x t 0) ?_ fun t ht => ?_
        · intro s hs t ht hst
          have := (hmono.congr (heq x hx)) hs ht hst
          simp only at this ⊢; linarith
        · have := hb t ht
          have e : x 0 0 / Real.sqrt (x 0 0 ^ 2 + (1 - x 0 0 ^ 2) * Real.exp (-2 * t)) = x t 0 :=
            heq x hx ht
          rw [e] at this
          change 1 - x t 0 = |x t 0 - 1|
          rw [abs_of_nonpos (by linarith)]; ring
      · obtain ⟨hanti, hb⟩ := hm2 hle
        refine AntitoneOn.congr (f₁ := fun t => x t 0 - 1) ?_ fun t ht => ?_
        · intro s hs t ht hst
          have := (hanti.congr (heq x hx)) hs ht hst
          simp only at this ⊢; linarith
        · have := hb t ht
          have e : x 0 0 / Real.sqrt (x 0 0 ^ 2 + (1 - x 0 0 ^ 2) * Real.exp (-2 * t)) = x t 0 :=
            heq x hx ht
          rw [e] at this
          change x t 0 - 1 = |x t 0 - 1|
          rw [abs_of_nonneg (by linarith)]
    refine ⟨hanti, fun t ht => (hanti (Set.mem_Ici.2 le_rfl) ht ht).trans_lt h0, htend x hx hx0, ?_⟩
    rcases le_total (x 0 0) 1 with hle | hle
    · exact Or.inl ((hm1 hle).1.congr (heq x hx))
    · exact Or.inr ((hm2 hle).1.congr (heq x hx))
  · rw [hroa₁]; ext z; simp
  · rw [hroa₂]; ext z
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · have hmono := ((bistable_sol_mono h0).1 h1.le).1.congr (heq x hx)
    have hlim := htend x hx h0
    obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
      (eventually_ge_atTop 0)).exists
    exact ⟨hmono, hlim, t, ht0, ht⟩
  · obtain ⟨δ, hδ, h⟩ := hst (1 / 2) (by norm_num)
    set a : ℝ := min (δ / 2) (1 / 2)
    have ha : 0 < a := lt_min (by linarith) (by norm_num)
    have hx₀ : Real.sqrt (![a] ⬝ᵥ ![a]) < δ := by
      rw [sqrt_dotProduct_fin_one]
      simp only [Matrix.cons_val_zero, abs_of_pos ha]
      linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
    have hsol := isODESolutionOn_bistable a
    have h0 : (fun t => ![a / Real.sqrt (a ^ 2 + (1 - a ^ 2) * Real.exp (-2 * t))]) 0 = ![a] := by
      ext i; fin_cases i; simp
    have hb := (h ![a] hx₀).2 _ hsol h0
    have hlim := htend _ hsol (by simpa using ha)
    obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))).and
      (eventually_ge_atTop 0)).exists
    have := hb t ht0
    rw [sqrt_dotProduct_fin_one] at this
    have := (le_abs_self _).trans_lt this
    linarith

/-! ### 9.4 Lyapunov's direct method -/

/-- `l09:def:pdf` For `D ⊆ ℝⁿ` open with `0 ∈ D`, a continuous `V : D → ℝ` is positive definite
on `D` if `V(0) = 0` and `V(x) > 0` on `D \ {0}`; positive semidefinite if `V(0) = 0` and
`V ≥ 0` on `D`; negative (semi)definite if `-V` is positive (semi)definite; radially unbounded
if `D = ℝⁿ` and `V(x) → ∞` as `‖x‖₂ → ∞`.
DECISION: continuity is part of `IsPosDefFun` / `IsPosSemidefFun`; negative (semi)definite is
written `IsPosDefFun D (fun x => -V x)` (no separate name); `IsRadiallyUnbounded V` is about `V`
on `ℝⁿ`. -/
theorem pdf_spec (D : Set (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) :
    (IsPosDefFun D V ↔ ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
    (IsPosSemidefFun D V ↔ ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, 0 ≤ V x) ∧
    (IsPosDefFun D (fun x => -V x) ↔
      ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → V x < 0) ∧
    (IsPosSemidefFun D (fun x => -V x) ↔ ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, V x ≤ 0) ∧
    (IsRadiallyUnbounded V ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ x : Fin n → ℝ, R ≤ Real.sqrt (x ⬝ᵥ x) → M ≤ V x) :=
  LinearSystems.isPosDefFun_iff D V hD h0

/-- `l09:pro:quadratic` For `P = Pᵀ` with eigenvalues `λ_min(P) ≤ ⋯ ≤ λ_max(P)` and
`V(x) = xᵀPx`: `V` is positive definite on `ℝⁿ` iff `P > 0`, and then
`λ_min(P)‖x‖₂² ≤ V(x) ≤ λ_max(P)‖x‖₂²` for all `x`, so `V` is radially unbounded.
DECISION: eigenvalues with repetition through `χ_P = ∏ᵢ (X - λᵢ)` (approved
`conv-eigenvalue-lists`); `λ_min`, `λ_max` are `⨅ᵢ λᵢ`, `⨆ᵢ λᵢ`. -/
theorem rayleigh_ritz (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (lam : Fin n → ℝ)
    (hlam : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    (IsPosDefFun Set.univ (fun x => x ⬝ᵥ (P *ᵥ x)) ↔ P.PosDef) ∧
    (P.PosDef →
      (∀ x : Fin n → ℝ, (⨅ i, lam i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧
        x ⬝ᵥ (P *ᵥ x) ≤ (⨆ i, lam i) * (x ⬝ᵥ x)) ∧
      IsRadiallyUnbounded (fun x => x ⬝ᵥ (P *ᵥ x))) :=
  LinearSystems.isPosDefFun_quadForm_iff P hP lam hlam

/-- `l09:def:lie` For `V : D → ℝ` continuously differentiable and `f : D → ℝⁿ`, the derivative of
`V` along the trajectories of `ẋ = f(x)` is `V̇(x) = (∂V/∂x)(x) f(x) = ∑ᵢ (∂V/∂xᵢ)(x) fᵢ(x) =
∇V(x) · f(x)`; along any solution, `d/dt V(x(t)) = V̇(x(t))`.
DECISION: `V̇` is `lieDeriv V f` (`fderiv ℝ V x (f x)`); `∂V/∂xᵢ` is the derivative in the
direction of the `i`-th unit vector; `D` open (so derivatives are two-sided in space); the chain
rule is stated for every solution on any set of times `I`, with the derivative within `I`. -/
theorem lie_spec (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) :
    (∀ x ∈ D, lieDeriv V f x = fderiv ℝ V x (f x) ∧
      lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i ∧
      lieDeriv V f x = (fun i => fderiv ℝ V x (Pi.single i 1)) ⬝ᵥ f x) ∧
    ∀ (I : Set ℝ) (x : ℝ → Fin n → ℝ), IsODESolutionOn f D I x → ∀ t ∈ I,
      HasDerivWithinAt (fun s => V (x s)) (lieDeriv V f (x t)) I t :=
  LinearSystems.lieDeriv_eq D f V hD hf hV

/-- `l09:def:invariant` For `ẋ = f(x)`, `f` locally Lipschitz on the open `D`, a set `S ⊆ D` is
positively invariant if every solution starting in `S` remains in `S` for all `t ≥ 0`, and
invariant if in addition every solution starting in `S` is defined and remains in `S` for all
`t ≤ 0`.
DECISION: "remains in `S` for all `t ≥ 0`" includes that the solution is defined for all
`t ≥ 0`; solutions "for `t ≤ 0`" are solutions on `(-∞, 0]` with `x(0) ∈ S`. -/
theorem invariant_spec (D S : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) :
    (IsPosInvariantSet f D S ↔ S ⊆ D ∧ ∀ x₀ ∈ S,
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t → x t ∈ S) ∧
    (IsInvariantSet f D S ↔ IsPosInvariantSet f D S ∧ ∀ x₀ ∈ S,
      (∃ x, IsODESolutionOn f D (Set.Iic 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Iic 0) x → x 0 = x₀ → ∀ t, t ≤ 0 → x t ∈ S) :=
  LinearSystems.isInvariantSet_iff D S f hD hf

/-- `l09:thm:stable` Let `D ⊆ ℝⁿ` be open with `0 ∈ D`, `f : D → ℝⁿ` locally Lipschitz with
`f(0) = 0`, and `V : D → ℝ` continuously differentiable with `V(0) = 0`, `V(x) > 0` on `D \ {0}`
and `V̇(x) ≤ 0` on `D`. Then the origin is stable.
Proved from the continuation of solutions confined to a compact set
(`Foundations/ODEContinuation`), formerly deferred on foundations. -/
theorem lyapunov_stable (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) :
    IsLyapunovStable f D :=
  LinearSystems.isLyapunovStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot

/-- `l09:thm:as` Under the hypotheses of `l09:thm:stable`, if moreover `V̇(x) < 0` on `D \ {0}`,
the origin is asymptotically stable; if moreover `D = ℝⁿ` and `V` is radially unbounded, it is
globally asymptotically stable.
Proved from the continuation of solutions, as `l09:thm:stable` (formerly deferred on foundations).
-/
theorem lyapunov_asymptotic (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hVneg : ∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0) :
    IsAsymptoticallyStable f D ∧
    (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStable f D) :=
  LinearSystems.isAsymptoticallyStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot hVneg

/-- `l09:ex:scalarlyap` For `ẋ = λx` and `V(x) = x²` (`V(0) = 0`, `V > 0` off `0`, radially
unbounded): `V̇ = 2λx²`. If `λ < 0`, `V̇ < 0` off `0` and the origin is globally asymptotically
stable; if `λ = 0`, `V̇ ≡ 0` and the origin is stable; if `λ > 0`, `V̇ > 0` off `0` (the theorems
say nothing), and the origin is in fact unstable.
DECISION: scalar state in `Fin 1 → ℝ`, `D = ℝ`. -/
theorem scalarlyap_example (lam : ℝ) :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![lam * x 0]
    let V : (Fin 1 → ℝ) → ℝ := fun x => x 0 ^ 2
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧ ContDiff ℝ 1 V ∧
    V 0 = 0 ∧ (∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < V x) ∧ IsRadiallyUnbounded V ∧
    (∀ x, lieDeriv V f x = 2 * lam * x 0 ^ 2) ∧
    (lam < 0 → (∀ x : Fin 1 → ℝ, x ≠ 0 → lieDeriv V f x < 0) ∧
      IsGloballyAsymptoticallyStable f Set.univ) ∧
    (lam = 0 → (∀ x, lieDeriv V f x = 0) ∧ IsLyapunovStable f Set.univ) ∧
    (0 < lam → (∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < lieDeriv V f x) ∧
      ¬ IsLyapunovStable f Set.univ) := by
  intro f V
  have hne : ∀ x : Fin 1 → ℝ, x ≠ 0 → x 0 ≠ 0 := fun x hx h0 =>
    hx (by ext i; fin_cases i; simpa using h0)
  have hlie : ∀ x, lieDeriv V f x = 2 * lam * x 0 ^ 2 := fun x => by
    refine (lieDeriv_of_hasFDerivAt ((hasFDerivAt_coord 0 x).pow 2)).trans ?_
    simp [f]; ring
  have hf : LocallyLipschitzOn Set.univ f :=
    locallyLipschitzOn_fin_one (φ := fun s => lam * s) (by fun_prop)
  have hf0 : f 0 = 0 := by ext i; fin_cases i; simp [f]
  have hV : ContDiff ℝ 1 V := by fun_prop
  have hVpos : ∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < V x := fun x hx => by
    have := hne x hx; positivity
  have hrad : IsRadiallyUnbounded V := isRadiallyUnbounded_of_le one_pos fun x => by
    simp [V, dotProduct, sq]
  have hsc := scalar_example lam
  refine ⟨hf, hf0, hV, by simp [V], hVpos, hrad, hlie, fun hl => ?_, fun hl => ?_,
    fun hl => ⟨fun x hx => ?_, (hsc.2.2.2.2.2 hl).2⟩⟩
  · have hneg : ∀ x : Fin 1 → ℝ, x ≠ 0 → lieDeriv V f x < 0 := fun x hx => by
      rw [hlie]; have := hne x hx; have : 0 < x 0 ^ 2 := by positivity
      nlinarith
    refine ⟨hneg, (lyapunov_asymptotic Set.univ f V isOpen_univ trivial hf hf0 hV.contDiffOn
      (by simp [V]) (fun x _ hx => hVpos x hx) (fun x _ => ?_) (fun x _ hx => hneg x hx)).2
      rfl hrad⟩
    rw [hlie]; nlinarith [sq_nonneg (x 0)]
  · exact ⟨fun x => by rw [hlie, hl]; ring, (hsc.2.2.2.2.1 hl).2.2.2.1⟩
  · rw [hlie]; have := hne x hx; have : 0 < x 0 ^ 2 := by positivity
    positivity

/-- `l09:ex:cubiclyap` For `ẋ = λx³` and `V(x) = x²`: `V̇ = 2λx⁴`, negative off `0` when
`λ < 0`. So the origin of `ẋ = -x³` is globally asymptotically stable.
DECISION: scalar state in `Fin 1 → ℝ`, `D = ℝ`; the conclusion is stated for `λ = -1`, as in
the book. -/
theorem cubiclyap_example (lam : ℝ) :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![lam * x 0 ^ 3]
    let V : (Fin 1 → ℝ) → ℝ := fun x => x 0 ^ 2
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
    (∀ x, lieDeriv V f x = 2 * lam * x 0 ^ 4) ∧
    (lam < 0 → ∀ x : Fin 1 → ℝ, x ≠ 0 → lieDeriv V f x < 0) ∧
    IsGloballyAsymptoticallyStable (fun x : Fin 1 → ℝ => ![-x 0 ^ 3]) Set.univ := by
  intro f V
  have hlie : ∀ x, lieDeriv V f x = 2 * lam * x 0 ^ 4 := fun x => by
    refine (lieDeriv_of_hasFDerivAt ((hasFDerivAt_coord 0 x).pow 2)).trans ?_
    simp [f]; ring
  refine ⟨locallyLipschitzOn_fin_one (φ := fun s => lam * s ^ 3) (by fun_prop),
    by ext i; fin_cases i; simp [f], hlie, fun hl x hx => ?_,
    isGloballyAsymptoticallyStable_cubic⟩
  have h0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i; simpa using h0)
  rw [hlie]
  have : 0 < x 0 ^ 4 := by positivity
  nlinarith

/-- `l09:ex:planar` For `ẋ₁ = -x₁ + 4x₂`, `ẋ₂ = -x₁ - x₂³` the origin is the only equilibrium.
`V = x₁² + ax₂²` is positive definite and radially unbounded for every `a > 0`, with
`V̇ = -2x₁² + (8 - 2a)x₁x₂ - 2ax₂⁴`; for `a = 4`, `V̇ = -2x₁² - 8x₂⁴ < 0` off the origin, and the
origin is globally asymptotically stable.
DECISION: `D = ℝ²`; "continuously differentiable" of `V` is stated with positive definiteness. -/
theorem planar_example :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![-x 0 + 4 * x 1, -x 0 - x 1 ^ 3]
    let V : ℝ → (Fin 2 → ℝ) → ℝ := fun a x => x 0 ^ 2 + a * x 1 ^ 2
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧ (∀ x, f x = 0 → x = 0) ∧
    (∀ a : ℝ, 0 < a →
      ContDiff ℝ 1 (V a) ∧ IsPosDefFun Set.univ (V a) ∧ IsRadiallyUnbounded (V a)) ∧
    (∀ (a : ℝ) (x : Fin 2 → ℝ),
      lieDeriv (V a) f x = -2 * x 0 ^ 2 + (8 - 2 * a) * x 0 * x 1 - 2 * a * x 1 ^ 4) ∧
    (∀ x, lieDeriv (V 4) f x = -2 * x 0 ^ 2 - 8 * x 1 ^ 4) ∧
    (∀ x : Fin 2 → ℝ, x ≠ 0 → lieDeriv (V 4) f x < 0) ∧
    IsGloballyAsymptoticallyStable f Set.univ := by
  intro f V
  have hf : LocallyLipschitzOn Set.univ f := by
    rw [locallyLipschitzOn_univ]
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).neg).add
        ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).const_smul (4 : ℝ))
    · exact ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).neg).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 3)
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hlie : ∀ (a : ℝ) (x : Fin 2 → ℝ),
      lieDeriv (V a) f x = -2 * x 0 ^ 2 + (8 - 2 * a) * x 0 * x 1 - 2 * a * x 1 ^ 4 :=
    fun a x => by
      refine (lieDeriv_of_hasFDerivAt (((hasFDerivAt_coord 0 x).pow 2).add
        (((hasFDerivAt_coord 1 x).pow 2).const_mul a))).trans ?_
      simp [f]; ring
  have hpd : ∀ a : ℝ, 0 < a →
      ContDiff ℝ 1 (V a) ∧ IsPosDefFun Set.univ (V a) ∧ IsRadiallyUnbounded (V a) := by
    intro a ha
    have hc : ContDiff ℝ 1 (V a) := by simp only [V]; fun_prop
    refine ⟨hc, ⟨hc.continuous.continuousOn, by simp [V], fun x _ hx => ?_⟩,
      isRadiallyUnbounded_of_le (m := min 1 a) (lt_min one_pos ha) fun x => ?_⟩
    · rcases ne_zero_fin_two hx with h | h
      · have : 0 < x 0 ^ 2 := by positivity
        simp only [V]; nlinarith [sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := by positivity
        simp only [V]; nlinarith [sq_nonneg (x 0)]
    · simp only [V, dotProduct, Fin.sum_univ_two]
      have h1 := min_le_left 1 a
      have h2 := min_le_right 1 a
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  have hlie4 : ∀ x, lieDeriv (V 4) f x = -2 * x 0 ^ 2 - 8 * x 1 ^ 4 := fun x => by
    rw [hlie]; ring
  have hneg : ∀ x : Fin 2 → ℝ, x ≠ 0 → lieDeriv (V 4) f x < 0 := fun x hx => by
    rw [hlie4]
    rcases ne_zero_fin_two hx with h | h
    · have : 0 < x 0 ^ 2 := by positivity
      nlinarith [pow_two_nonneg (x 1 ^ 2)]
    · have : 0 < x 1 ^ 4 := by positivity
      nlinarith [sq_nonneg (x 0)]
  refine ⟨hf, hf0, fun x hx => ?_, hpd, hlie, hlie4, hneg, ?_⟩
  · have h0 : -x 0 + 4 * x 1 = 0 := by simpa [f] using congrFun hx 0
    have h1 : -x 0 - x 1 ^ 3 = 0 := by simpa [f] using congrFun hx 1
    have hx1 : x 1 = 0 := by
      have : x 1 * (4 + x 1 ^ 2) = 0 := by linear_combination h0 - h1
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · nlinarith [sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp <;> linarith
  · obtain ⟨hc, hpd4, hrad⟩ := hpd 4 (by norm_num)
    exact (lyapunov_asymptotic Set.univ f (V 4) isOpen_univ trivial hf hf0 hc.contDiffOn
      hpd4.2.1 hpd4.2.2 (fun x _ => by
        rw [hlie4]; nlinarith [sq_nonneg (x 0), pow_two_nonneg (x 1 ^ 2)])
      (fun x _ hx => hneg x hx)).2 rfl hrad

/-- `l09:ex:pendulumlyap` For `ẋ₁ = x₂`, `ẋ₂ = -sin x₁ - bx₂`, the energy
`V = ½x₂² + (1 - cos x₁)` is positive definite on `D = (-π, π) × ℝ` (`1 - cos x₁ > 0` for
`0 < |x₁| < π`), `V̇ = -bx₂² ≤ 0`, and the hanging position is stable for every `b ≥ 0`. `V̇`
vanishes on the `x₁`-axis, so the asymptotic stability theorem does not apply to `V`. For
`b > 0` a Lyapunov function with strictly negative derivative exists (the energy plus a cross term
`εx₁x₂`) and shows that the hanging position is asymptotically stable.
DECISION: stated for `b ≥ 0`, as the book concludes ("stable for every `b ≥ 0`"); the strict
function and asymptotic
stability for `b > 0`; the strict function `V + εx₁x₂` lives on some open `D' ∋ 0` inside `D` (the
exercise uses `|x₁| < π/2`); kept as conjuncts. -/
theorem pendulumlyap_example (b : ℝ) (hb : 0 ≤ b) :
    let D : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Ioo (-π) π}
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, -Real.sin (x 0) - b * x 1]
    let V : (Fin 2 → ℝ) → ℝ := fun x => x 1 ^ 2 / 2 + (1 - Real.cos (x 0))
    IsOpen D ∧ (0 : Fin 2 → ℝ) ∈ D ∧ LocallyLipschitzOn D f ∧ f 0 = 0 ∧
    ContDiffOn ℝ 1 V D ∧ IsPosDefFun D V ∧
    (∀ s : ℝ, 0 < |s| → |s| < π → 0 < 1 - Real.cos s) ∧
    (∀ x, lieDeriv V f x = -b * x 1 ^ 2) ∧ (∀ x ∈ D, lieDeriv V f x ≤ 0) ∧
    IsLyapunovStable f D ∧
    (∀ s : ℝ, lieDeriv V f ![s, 0] = 0) ∧
    ¬ (∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0) ∧
    (0 < b →
      (∃ (ε : ℝ) (D' : Set (Fin 2 → ℝ)), IsOpen D' ∧ (0 : Fin 2 → ℝ) ∈ D' ∧ D' ⊆ D ∧
        ContDiffOn ℝ 1 (fun x => V x + ε * x 0 * x 1) D' ∧
        IsPosDefFun D' (fun x => V x + ε * x 0 * x 1) ∧
        ∀ x ∈ D', x ≠ 0 → lieDeriv (fun x => V x + ε * x 0 * x 1) f x < 0) ∧
      IsAsymptoticallyStable f D) := by
  intro D f V
  have hDo : IsOpen D := isOpen_Ioo.preimage (continuous_apply 0)
  have hD0 : (0 : Fin 2 → ℝ) ∈ D := by
    simp only [D, Set.mem_ofPred_eq, Pi.zero_apply, Set.mem_Ioo]
    exact ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
  have hfC : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
    · change ContDiff ℝ 1 (fun x : Fin 2 → ℝ => -Real.sin (x 0) - b * x 1)
      fun_prop
  have hlipg : LocallyLipschitz f := hfC.locallyLipschitz
  have hf : LocallyLipschitzOn D f := hlipg.locallyLipschitzOn
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hVC : ContDiff ℝ 1 V := by simp only [V]; fun_prop
  have hcos : ∀ s : ℝ, 0 < |s| → |s| < π → 0 < 1 - Real.cos s := fun s hs hsπ => by
    have h1 := Real.cos_le_one s
    have h2 : Real.cos s ≠ 1 := fun h => by
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le s, Real.pi_pos])
        (by linarith [le_abs_self s, Real.pi_pos])] at h
      simp [h] at hs
    exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  have hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x := fun x hx hx0 => by
    simp only [D, Set.mem_ofPred_eq, Set.mem_Ioo] at hx
    have hc := Real.cos_le_one (x 0)
    rcases ne_zero_fin_two hx0 with h | h
    · have := hcos (x 0) (abs_pos.2 h) (abs_lt.2 hx)
      simp only [V]; nlinarith [sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := by positivity
      simp only [V]; nlinarith
  have hV0 : V 0 = 0 := by simp [V]
  have hpd : IsPosDefFun D V := ⟨hVC.continuous.continuousOn, hV0, hVpos⟩
  have hVd : ∀ x : Fin 2 → ℝ, ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt V L x ∧
      ∀ v, L v = x 1 * v 1 + Real.sin (x 0) * v 0 := fun x => by
    have h := (((hasFDerivAt_coord 1 x).pow 2).mul_const (1 / 2 : ℝ)).add
      ((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_coord 0 x).cos)
    refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_), fun v => ?_⟩
    · simp only [V, Pi.add_apply, Pi.sub_apply]; ring
    · simp; ring
  have hlie : ∀ x, lieDeriv V f x = -b * x 1 ^ 2 := fun x => by
    obtain ⟨L, hL, hLv⟩ := hVd x
    rw [lieDeriv_of_hasFDerivAt hL, hLv]
    simp [f]; ring
  have hlieW : ∀ (ε : ℝ) (x : Fin 2 → ℝ), lieDeriv (fun x => V x + ε * x 0 * x 1) f x =
      -b * x 1 ^ 2 + ε * (x 1 ^ 2 - x 0 * Real.sin (x 0) - b * x 0 * x 1) := fun ε x => by
    obtain ⟨L, hL, hLv⟩ := hVd x
    have h := hL.add (((hasFDerivAt_coord 0 x).const_mul ε).mul (hasFDerivAt_coord 1 x))
    rw [lieDeriv_of_hasFDerivAt (V := fun x => V x + ε * x 0 * x 1) h]
    simp [hLv, f]; ring
  have hle : ∀ x ∈ D, lieDeriv V f x ≤ 0 := fun x _ => by
    rw [hlie]; nlinarith [sq_nonneg (x 1)]
  refine ⟨hDo, hD0, hf, hf0, hVC.contDiffOn, hpd, hcos, hlie, hle,
    lyapunov_stable D f V hDo hD0 hf hf0 hVC.contDiffOn hV0 hVpos hle,
    fun s => by rw [hlie]; simp, fun h => ?_, fun hb0 => ?_⟩
  · have h1 : (![1, 0] : Fin 2 → ℝ) ∈ D := by
      simp only [D, Set.mem_ofPred_eq, Set.mem_Ioo, cons_val_zero]
      constructor <;> linarith [Real.pi_gt_three]
    have := h ![1, 0] h1 (fun h => by simpa using congrFun h 0)
    rw [hlie] at this
    simp at this
  · -- the strict function `W = V + εx₁x₂` on `D' = (-1, 1) × ℝ`, `ε = b/(4 + 2b²)`
    set ε : ℝ := b / (4 + 2 * b ^ 2) with hε
    have hε0 : 0 < ε := by positivity
    have hεb : ε * (4 + 2 * b ^ 2) = b := by rw [hε]; field_simp
    have hε4 : ε ≤ 1 / 4 := by
      rw [hε, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (b - 1)]
    set D' : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Ioo (-1) 1} with hD'
    have hD'o : IsOpen D' := isOpen_Ioo.preimage (continuous_apply 0)
    have hD'0 : (0 : Fin 2 → ℝ) ∈ D' := by
      simp only [hD', Set.mem_ofPred_eq, Pi.zero_apply, Set.mem_Ioo]; norm_num
    have hD'D : D' ⊆ D := fun x hx => by
      simp only [hD', D, Set.mem_ofPred_eq, Set.mem_Ioo] at hx ⊢
      constructor <;> linarith [Real.pi_gt_three]
    have hsin0 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ^ 2 / 2 ≤ s * Real.sin s := fun s hs hs1 => by
      have h := Real.mul_le_sin hs (by linarith [Real.pi_gt_three])
      have hπ : 1 / 2 ≤ 2 / π := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
      nlinarith [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_right hπ (sq_nonneg s)]
    have hsin : ∀ s : ℝ, |s| < 1 → s ^ 2 / 2 ≤ s * Real.sin s := fun s hs => by
      rcases le_total 0 s with h | h
      · exact hsin0 s h (by rw [abs_of_nonneg h] at hs; linarith)
      · have := hsin0 (-s) (by linarith) (by rw [abs_of_nonpos h] at hs; linarith)
        rw [Real.sin_neg] at this
        nlinarith
    have hcos' : ∀ s : ℝ, |s| < 1 → s ^ 2 / 4 ≤ 1 - Real.cos s := fun s hs => by
      have h := (abs_le.1 (Real.cos_bound hs.le)).2
      have h4 : |s| ^ 4 = (s ^ 2) ^ 2 := by rw [← sq_abs s]; ring
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_nonneg s, sq_abs s]
      rw [h4] at h
      nlinarith [mul_le_mul_of_nonneg_left hs2 (sq_nonneg s)]
    have hWC : ContDiff ℝ 1 (fun x => V x + ε * x 0 * x 1) := hVC.add (by fun_prop)
    have hW0 : (fun x => V x + ε * x 0 * x 1) (0 : Fin 2 → ℝ) = 0 := by simp [V]
    have hWpos : ∀ x ∈ D', x ≠ 0 → 0 < (fun x => V x + ε * x 0 * x 1) x := fun x hx hx0 => by
      simp only [hD', Set.mem_ofPred_eq, Set.mem_Ioo] at hx
      have hc := hcos' (x 0) (abs_lt.2 hx)
      simp only [V]
      rcases eq_or_ne (x 1) 0 with h | h
      · have h0 : x 0 ≠ 0 := fun h' => hx0 (by ext i; fin_cases i <;> simp [h, h'])
        have : 0 < x 0 ^ 2 := by positivity
        rw [h]; nlinarith
      · have : 0 < x 1 ^ 2 := by positivity
        nlinarith [sq_nonneg (x 0 + 2 * ε * x 1), mul_le_mul_of_nonneg_right hε4 hε0.le]
    have hWneg : ∀ x ∈ D', x ≠ 0 → lieDeriv (fun x => V x + ε * x 0 * x 1) f x < 0 :=
      fun x hx hx0 => by
        simp only [hD', Set.mem_ofPred_eq, Set.mem_Ioo] at hx
        have hs := hsin (x 0) (abs_lt.2 hx)
        rw [hlieW]
        rcases eq_or_ne (x 1) 0 with h | h
        · have h0 : x 0 ≠ 0 := fun h' => hx0 (by ext i; fin_cases i <;> simp [h, h'])
          have : 0 < x 0 ^ 2 := by positivity
          rw [h]; nlinarith [mul_le_mul_of_nonneg_left hs hε0.le]
        · have : 0 < x 1 ^ 2 := by positivity
          have key : -b * x 1 ^ 2 + ε * (x 1 ^ 2 - x 0 * Real.sin (x 0) - b * x 0 * x 1) ≤
              -(ε / 2) * (x 0 + b * x 1) ^ 2 - 3 * b / 4 * x 1 ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hs hε0.le,
              congrArg (fun t => t * x 1 ^ 2) hεb]
          nlinarith [sq_nonneg (x 0 + b * x 1)]
    have hWle : ∀ x ∈ D', lieDeriv (fun x => V x + ε * x 0 * x 1) f x ≤ 0 := fun x hx => by
      rcases eq_or_ne x 0 with h | h
      · rw [hlieW, h]; simp
      · exact (hWneg x hx h).le
    refine ⟨⟨ε, D', hD'o, hD'0, hD'D, hWC.contDiffOn,
      ⟨hWC.continuous.continuousOn, hW0, hWpos⟩, hWneg⟩, ?_⟩
    exact isAsymptoticallyStable_of_subset (lyapunov_asymptotic D' f _ hD'o hD'0
      hlipg.locallyLipschitzOn hf0 hWC.contDiffOn hW0 hWpos hWle hWneg).1 hD'D hf

/-! ### 9.5 Exponential stability from Lyapunov functions -/

/-- `l09:lem:gronwall` If `w : [0, ∞) → ℝ` is differentiable with `ẇ(t) ≤ -kw(t)` for all `t ≥ 0`
(`k ∈ ℝ`), then `w(t) ≤ e^{-kt}w(0)` for all `t ≥ 0`.
DECISION: "differentiable on `[0, ∞)`" is a derivative `w'(t)` within `[0, ∞)` at every `t ≥ 0`
(one-sided at `0`). -/
theorem differential_inequality (w w' : ℝ → ℝ) (k : ℝ)
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Set.Ici 0) t)
    (hk : ∀ t, 0 ≤ t → w' t ≤ -k * w t) :
    ∀ t, 0 ≤ t → w t ≤ Real.exp (-k * t) * w 0 :=
  LinearSystems.le_exp_mul_of_deriv_le_neg_mul w w' k hw hk

/-- `l09:thm:es` Let `D`, `f`, `V` be as in `l09:thm:stable`, with `c₁, c₂, c₃ > 0` such that
`c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and `V̇(x) ≤ -c₃‖x‖₂²` on `D`. Then the origin is exponentially
stable, with `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for every `x(0)` in a neighborhood of
the origin. If `D = ℝⁿ` the bound holds for every `x(0)` and the origin is globally exponentially
stable.
DECISION: "a neighborhood of the origin" is a set `U ∈ 𝓝 0`, on which every initial state has a
solution on `[0, ∞)`, and every such solution obeys the bound.
Proved from the continuation of solutions, as `l09:thm:stable` (formerly deferred on foundations).
-/
theorem lyapunov_exponential (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) :
    IsExponentiallyStable f D ∧
    (∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
    (D = Set.univ →
      (∀ x₀ : Fin n → ℝ, (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤
            Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
      IsGloballyExponentiallyStable f D) :=
  LinearSystems.isExponentiallyStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot c₁ c₂ c₃ hc₁
    hc₂ hc₃ hbounds hdecay

/-- `l09:ex:planarrate` For the system of `l09:ex:planar` with `V = x₁² + 4x₂²`, the quadratic
bounds hold with `c₁ = 1`, `c₂ = 4` (the eigenvalues of `P = diag(1, 4)`), but
`V̇ = -2x₁² - 8x₂⁴` is not bounded by `-c₃‖x‖₂²` near the origin (on the `x₂`-axis it equals
`-8x₂⁴`), so `l09:thm:es` does not apply to this `V`. The origin is nevertheless exponentially
stable: the linearization at the origin is `ẋ = [-1 4; -1 0]x`, with eigenvalues
`-1/2 ± i√15/2`. Along the linearization this `V` gives only `V̇ = -2x₁²`; the quadratic `V` that
certifies the rate is a different one, obtained from the linearization by solving a Lyapunov
equation.
DECISION: "near the origin" is "on no neighborhood `U ∈ 𝓝 0`"; the linearization is the approved
`jacX` with no input; the certifying quadratic is `xᵀPx` with `P > 0`, `P ≠ diag(1, 4)`,
`JᵀP + PJ = -Q` for some `Q > 0`, satisfying the hypotheses of `l09:thm:es` on some open
`D' ∋ 0`.
Exponential stability is proved via the linearization (`l10:thm:indirect`), as the book
says. The precise claims are kept as
conjuncts. -/
theorem planarrate_example :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![-x 0 + 4 * x 1, -x 0 - x 1 ^ 3]
    let V : (Fin 2 → ℝ) → ℝ := fun x => x 0 ^ 2 + 4 * x 1 ^ 2
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 4; -1, 0]
    (∀ x : Fin 2 → ℝ, V x = x ⬝ᵥ (Matrix.diagonal ![1, 4] *ᵥ x)) ∧
    (Matrix.diagonal ![(1 : ℝ), 4]).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 4) ∧
    (∀ x : Fin 2 → ℝ, 1 * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ 4 * (x ⬝ᵥ x)) ∧
    (∀ x, lieDeriv V f x = -2 * x 0 ^ 2 - 8 * x 1 ^ 4) ∧
    (∀ s : ℝ, lieDeriv V f ![0, s] = -8 * s ^ 4) ∧
    ¬ (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ U ∈ 𝓝 (0 : Fin 2 → ℝ), ∀ x ∈ U,
      lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) ∧
    IsExponentiallyStable f Set.univ ∧
    jacX (fun (x : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => f x) 0 0 = J ∧
    spectrum ℂ (toℂ J) =
      {(-1 / 2 : ℂ) + (Real.sqrt 15 / 2 : ℝ) * Complex.I,
        (-1 / 2 : ℂ) - (Real.sqrt 15 / 2 : ℝ) * Complex.I} ∧
    (∀ x, lieDeriv V (fun y => J *ᵥ y) x = -2 * x 0 ^ 2) ∧
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧ Jᵀ * P + P * J = -Q ∧
      P ≠ Matrix.diagonal ![1, 4] ∧
      ∃ (D' : Set (Fin 2 → ℝ)) (c₁ c₂ c₃ : ℝ), IsOpen D' ∧ (0 : Fin 2 → ℝ) ∈ D' ∧
        0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ ∀ x ∈ D',
          c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧ x ⬝ᵥ (P *ᵥ x) ≤ c₂ * (x ⬝ᵥ x) ∧
          lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -c₃ * (x ⬝ᵥ x) := by
  intro f V J
  have hfc : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_one,
      cons_val_zero, f] <;> fun_prop
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hh : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 0 → ℝ) => (fun x (_ : Fin 0 → ℝ) => f x)
      z.1 z.2) := hfc.comp contDiff_fst
  have hjac : jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0 = J := by
    ext i j
    rw [(jacX_jacU_apply_eq_deriv _ hh 0 0).1 i j]
    fin_cases i <;> fin_cases j <;> simp [f, J, Function.update]
  have hs15 : ((Real.sqrt 15 : ℝ) : ℂ) ^ 2 = 15 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hspec : spectrum ℂ (toℂ J) =
      {(-1 / 2 : ℂ) + (Real.sqrt 15 / 2 : ℝ) * Complex.I,
        (-1 / 2 : ℂ) - (Real.sqrt 15 / 2 : ℝ) * Complex.I} := by
    refine spectrum_toℂ_fin_two J _ _ fun μ => ?_
    simp only [J, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Complex.ofReal_div, Complex.ofReal_ofNat]
    push_cast
    linear_combination ((Real.sqrt 15 : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4 : ℂ) * hs15
  have hHur : ∀ lam ∈ spectrum ℂ (toℂ J), lam.re < 0 := by
    rw [hspec]
    rintro lam (rfl | rfl) <;> simp <;> norm_num
  have hES := (lyapunov_indirect_method Set.univ f J isOpen_univ (Set.mem_univ _)
    hfc.contDiffOn hf0 hjac.symm hHur).1
  have hVd : ∀ (g : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ),
      lieDeriv V g x = 2 * x 0 * g x 0 + 8 * x 1 * g x 1 := fun g x => by
    refine (lieDeriv_of_hasFDerivAt (((hasFDerivAt_coord 0 x).pow 2).add
      (((hasFDerivAt_coord 1 x).pow 2).const_mul 4))).trans ?_
    simp; ring
  have hlie : ∀ x, lieDeriv V f x = -2 * x 0 ^ 2 - 8 * x 1 ^ 4 := fun x => by
    rw [hVd]; simp [f]; ring
  have hlieJ : ∀ x, lieDeriv V (fun y => J *ᵥ y) x = -2 * x 0 ^ 2 := fun x => by
    rw [hVd]; simp [J, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hnot : ¬ (∃ c₃ : ℝ, 0 < c₃ ∧ ∃ U ∈ 𝓝 (0 : Fin 2 → ℝ), ∀ x ∈ U,
      lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) := by
    rintro ⟨c₃, hc₃, U, hU, hUb⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    set s := min (ε / 2) (min 1 (c₃ / 16))
    have hs0 : 0 < s := lt_min (by linarith) (lt_min one_pos (by linarith))
    have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
    have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hsc : s ≤ c₃ / 16 := (min_le_right _ _).trans (min_le_right _ _)
    have hmem : (![0, s] : Fin 2 → ℝ) ∈ U := hεU (by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> simp [abs_of_pos hs0, hε, hsε])
    have h := hUb _ hmem
    have hd : (![0, s] : Fin 2 → ℝ) ⬝ᵥ ![0, s] = s ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two]; ring
    have h' : -2 * (0 : ℝ) ^ 2 - 8 * s ^ 4 ≤ -c₃ * s ^ 2 := by
      have h0 := h; rw [hlie, hd] at h0; simpa using h0
    have hs2 : 0 < s ^ 2 := by positivity
    have h1 : c₃ * s ^ 2 ≤ 8 * s ^ 4 := by nlinarith [h']
    have h2 : c₃ ≤ 8 * s ^ 2 := by
      have : c₃ * s ^ 2 ≤ (8 * s ^ 2) * s ^ 2 := by nlinarith [h1]
      exact le_of_mul_le_mul_right this hs2
    have h3 : 8 * s ^ 2 ≤ c₃ / 2 := by
      have : s ^ 2 ≤ s * (c₃ / 16) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hsc hs0.le
      nlinarith [mul_le_mul_of_nonneg_right hs1 (by linarith : (0 : ℝ) ≤ c₃ / 16)]
    linarith
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 8, -1 / 8; -1 / 8, 21 / 8] with hPdef
  have hPA : Jᵀ * P + P * J = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, P, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hPpos : P.PosDef := posDef_fin_two_of (5 / 8) (-1 / 8) (21 / 8) (by norm_num) (by norm_num)
  have hPs : Pᵀ = P := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  obtain ⟨η, hη, hηP⟩ := exists_lieDeriv_quadForm_le_of_linearization isOpen_univ
    (Set.mem_univ _) hfc.contDiffOn hf0 hjac.symm hPs hPA
  have hPx : ∀ x : Fin 2 → ℝ, x ⬝ᵥ (P *ᵥ x) =
      5 / 8 * x 0 ^ 2 - 1 / 4 * x 0 * x 1 + 21 / 8 * x 1 ^ 2 := fun x => by
    simp [P, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hxx : ∀ x : Fin 2 → ℝ, x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := fun x => by
    simp [dotProduct, Fin.sum_univ_two]; ring
  refine ⟨fun x => ?_, ?_, fun x => ?_, hlie, fun s => ?_, hnot, hES, hjac, hspec, hlieJ,
    P, 1, hPpos, Matrix.PosDef.one, hPA, ?_, {x | Real.sqrt (x ⬝ᵥ x) < η}, 1 / 2, 3, 1 / 2,
    isOpen_lt continuous_sqrt_dotProduct continuous_const, by simp [hη], by norm_num,
    by norm_num, by norm_num, fun x hx => ?_⟩
  · simp [V, mulVec, dotProduct, Fin.sum_univ_two, diagonal]; ring
  · exact charpoly_fin_two_eq_mul _ 1 4 (by simp) (by simp)
  · simp only [V, dotProduct, Fin.sum_univ_two]
    constructor <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · rw [hlie]; simp
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [P] at this
    norm_num at this
  · refine ⟨by nlinarith [hPx x, hxx x, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)],
      by nlinarith [hPx x, hxx x, sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)],
      (hηP x hx).2⟩

/-! ### 9.6 LaSalle's invariance principle -/

/-- `l09:thm:lasalle` Let `D`, `f` be as in `l09:thm:stable` and `V : D → ℝ` continuously
differentiable and positive definite on `D` with `V̇ ≤ 0` on `D`, and suppose no solution other
than `x ≡ 0` remains for all `t ≥ 0` in `{x ∈ D : V̇(x) = 0}`. Then (i) the origin is
asymptotically stable; (ii) every solution starting in a compact positively invariant
`Ω ⊆ D` converges to the origin, so `Ω` lies in the region of attraction; (iii) if `D = ℝⁿ` and
`V` is radially unbounded, the origin is globally asymptotically stable.
DECISION: "remains for all `t ≥ 0` in the set" is a solution on `[0, ∞)` with `V̇(x(t)) = 0` for
all `t ≥ 0`; "other than `x ≡ 0`": it vanishes for all `t ≥ 0`.
The book states this result without proof (it cites LaSalle's invariance principle); proved in
the library from the invariance of ω-limit sets (`Stability/LaSalle`). -/
theorem lasalle (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hVpd : IsPosDefFun D V) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0) :
    IsAsymptoticallyStable f D ∧
    (∀ Ω : Set (Fin n → ℝ), IsCompact Ω → Ω ⊆ D → IsPosInvariantSet f D Ω →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0)) ∧
      Ω ⊆ regionOfAttraction f D) ∧
    (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStable f D) :=
  LinearSystems.lasalle_invariance D f V hD h0 hf hf0 hV hVpd hVdot hZ

/-- `l09:ex:msdlasalle` For `mq̈ + cq̇ + kq = 0` (`m, c, k > 0`), state `x = (q, q̇)`, the energy
`V = ½kx₁² + ½mx₂²` is positive definite and radially unbounded on `ℝ²` with `V̇ = -cx₂² ≤ 0`;
`{V̇ = 0}` is the `x₁`-axis; a solution staying there for all `t ≥ 0` is the origin, and the origin
is globally asymptotically stable (`l09:thm:lasalle` (iii)). For `m = 1`, `k = 2`, `c = 3` the
eigenvalues are `-1`, `-2`.
DECISION: the state equation is `ẋ = [0 1; -k/m -c/m]x` (§9.3); the eigenvalue check is the
complex spectrum of that matrix at `m = 1`, `k = 2`, `c = 3`. -/
theorem msdlasalle_example (m c k : ℝ) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, -(k / m) * x 0 - (c / m) * x 1]
    let V : (Fin 2 → ℝ) → ℝ := fun x => k / 2 * x 0 ^ 2 + m / 2 * x 1 ^ 2
    LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧ ContDiff ℝ 1 V ∧
    IsPosDefFun Set.univ V ∧ IsRadiallyUnbounded V ∧
    (∀ x, lieDeriv V f x = -c * x 1 ^ 2) ∧ (∀ x, lieDeriv V f x ≤ 0) ∧
    (∀ x, lieDeriv V f x = 0 ↔ x 1 = 0) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      (∀ t, 0 ≤ t → x t 1 = 0) → ∀ t, 0 ≤ t → x t = 0) ∧
    IsGloballyAsymptoticallyStable f Set.univ ∧
    spectrum ℂ (toℂ !![(0 : ℝ), 1; -2, -3]) = {-1, -2} := by
  intro f V
  have hf : LocallyLipschitzOn Set.univ f := by
    rw [locallyLipschitzOn_univ]
    apply ContDiff.locallyLipschitz (𝕂 := ℝ)
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
    · exact (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).const_smul (-(k / m))).sub
        ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).const_smul (c / m)))
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hV : ContDiff ℝ 1 V := by simp only [V]; fun_prop
  have hlie : ∀ x, lieDeriv V f x = -c * x 1 ^ 2 := fun x => by
    refine (lieDeriv_of_hasFDerivAt ((((hasFDerivAt_coord 0 x).pow 2).const_mul (k / 2)).add
      (((hasFDerivAt_coord 1 x).pow 2).const_mul (m / 2)))).trans ?_
    simp [f]; field_simp; ring
  have hle : ∀ x, lieDeriv V f x ≤ 0 := fun x => by
    rw [hlie]; nlinarith [sq_nonneg (x 1)]
  have hpd : IsPosDefFun Set.univ V := ⟨hV.continuous.continuousOn, by simp [V],
    fun x _ hx => by
      rcases ne_zero_fin_two hx with h | h
      · have : 0 < x 0 ^ 2 := by positivity
        simp only [V]; nlinarith [sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := by positivity
        simp only [V]; nlinarith [sq_nonneg (x 0)]⟩
  have hrad : IsRadiallyUnbounded V := isRadiallyUnbounded_of_le (m := min (k / 2) (m / 2))
    (lt_min (by positivity) (by positivity)) fun x => by
      simp only [V, dotProduct, Fin.sum_univ_two]
      have h1 := min_le_left (k / 2) (m / 2)
      have h2 := min_le_right (k / 2) (m / 2)
      nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
  have hzero : ∀ x, lieDeriv V f x = 0 ↔ x 1 = 0 := fun x => by
    rw [hlie]
    constructor
    · intro h
      have : x 1 ^ 2 = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · linarith
        · exact h
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    · intro h; rw [h]; ring
  have hZ : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f Set.univ (Set.Ici 0) x →
      (∀ t, 0 ≤ t → x t 1 = 0) → ∀ t, 0 ≤ t → x t = 0 := by
    intro x hx hz t ht
    have hd := (hasDerivWithinAt_pi.1 (hx t ht).2) 1
    have hd0 : HasDerivWithinAt (fun s => x s 1) 0 (Set.Ici 0) t :=
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)).congr (fun s hs => hz s hs) (hz t ht)
    have heq := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hd hd0
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, hz t ht, mul_zero, sub_zero] at heq
    have hx0 : x t 0 = 0 := by
      have : k / m * x t 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (by positivity)
      · exact h
    ext i; fin_cases i
    · simpa using hx0
    · simpa using hz t ht
  refine ⟨hf, hf0, hV, hpd, hrad, hlie, hle, hzero, hZ, ?_, ?_⟩
  · exact (lasalle Set.univ f V isOpen_univ trivial hf hf0 hV.contDiffOn hpd
      (fun x _ => hle x) fun x hx h => hZ x hx fun t ht => (hzero _).1 (h t ht)).2.2 rfl hrad
  · refine spectrum_toℂ_fin_two _ _ _ fun μ => ?_
    simp
    ring

/-- `l09:ex:pendulumlasalle` For `ẋ₁ = x₂`, `ẋ₂ = -sin x₁ - bx₂` (`b > 0`), `V = ½x₂² + 1 - cos x₁`
is positive definite on `D = (-π, π) × ℝ` with `V̇ = -bx₂²`; a solution staying on the `x₁`-axis
in `D` is `x ≡ 0`, so the hanging position is asymptotically stable (`l09:thm:lasalle` (i)). For
`β < 2`, `Ω_β = {x ∈ D : V(x) ≤ β}` is compact and positively invariant and every solution
starting in it converges to the origin; every initial state with `|x₁| < π` and `V < 2` lies in
the region of attraction. -/
theorem pendulumlasalle_example (b : ℝ) (hb : 0 < b) :
    let D : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Ioo (-π) π}
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 1, -Real.sin (x 0) - b * x 1]
    let V : (Fin 2 → ℝ) → ℝ := fun x => x 1 ^ 2 / 2 + 1 - Real.cos (x 0)
    IsOpen D ∧ (0 : Fin 2 → ℝ) ∈ D ∧ LocallyLipschitzOn D f ∧ f 0 = 0 ∧
    ContDiffOn ℝ 1 V D ∧ IsPosDefFun D V ∧
    (∀ x, lieDeriv V f x = -b * x 1 ^ 2) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → x t 1 = 0) → ∀ t, 0 ≤ t → x t = 0) ∧
    IsAsymptoticallyStable f D ∧
    (∀ β : ℝ, β < 2 →
      IsCompact {x | x ∈ D ∧ V x ≤ β} ∧ IsPosInvariantSet f D {x | x ∈ D ∧ V x ≤ β} ∧
      ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ {x | x ∈ D ∧ V x ≤ β} →
        Tendsto x atTop (𝓝 0)) ∧
    {x | x ∈ D ∧ V x < 2} ⊆ regionOfAttraction f D := by
  intro D f V
  have hDo : IsOpen D := isOpen_Ioo.preimage (continuous_apply 0)
  have hD0 : (0 : Fin 2 → ℝ) ∈ D := by
    simp only [D, Set.mem_ofPred_eq, Pi.zero_apply, Set.mem_Ioo]
    exact ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
  have hfC : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1
    · change ContDiff ℝ 1 (fun x : Fin 2 → ℝ => -Real.sin (x 0) - b * x 1)
      fun_prop
  have hf : LocallyLipschitzOn D f := hfC.locallyLipschitz.locallyLipschitzOn
  have hf0 : f 0 = 0 := by ext i; fin_cases i <;> simp [f]
  have hVC : ContDiff ℝ 1 V := by simp only [V]; fun_prop
  have hcos : ∀ s : ℝ, 0 < |s| → |s| < π → 0 < 1 - Real.cos s := fun s hs hsπ => by
    have h1 := Real.cos_le_one s
    have h2 : Real.cos s ≠ 1 := fun h => by
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le s, Real.pi_pos])
        (by linarith [le_abs_self s, Real.pi_pos])] at h
      simp [h] at hs
    exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  have hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x := fun x hx hx0 => by
    simp only [D, Set.mem_ofPred_eq, Set.mem_Ioo] at hx
    have hc := Real.cos_le_one (x 0)
    rcases ne_zero_fin_two hx0 with h | h
    · have := hcos (x 0) (abs_pos.2 h) (abs_lt.2 hx)
      simp only [V]; nlinarith [sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := by positivity
      simp only [V]; nlinarith
  have hV0 : V 0 = 0 := by simp [V]
  have hpd : IsPosDefFun D V := ⟨hVC.continuous.continuousOn, hV0, hVpos⟩
  have hlie : ∀ x, lieDeriv V f x = -b * x 1 ^ 2 := fun x => by
    have h := (((hasFDerivAt_coord 1 x).pow 2).mul_const (1 / 2 : ℝ)).add
      ((hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_coord 0 x).cos)
    have h' : HasFDerivAt V _ x := h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simp only [V, Pi.add_apply, Pi.sub_apply]; ring)
    rw [lieDeriv_of_hasFDerivAt h']
    simp [f]; ring
  have hle : ∀ x ∈ D, lieDeriv V f x ≤ 0 := fun x _ => by
    rw [hlie]; nlinarith [sq_nonneg (x 1)]
  have hZ1 : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → x t 1 = 0) → ∀ t, 0 ≤ t → x t = 0 := by
    intro x hx hz t ht
    have hd := (hasDerivWithinAt_pi.1 (hx t ht).2) 1
    have hd0 : HasDerivWithinAt (fun s => x s 1) 0 (Set.Ici 0) t :=
      (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) (0 : ℝ)).congr (fun s hs => hz s hs) (hz t ht)
    have heq := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hd hd0
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, hz t ht, mul_zero, sub_zero] at heq
    have hxD := (hx t ht).1
    simp only [D, Set.mem_ofPred_eq, Set.mem_Ioo] at hxD
    have hx0 : x t 0 = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt hxD.1 hxD.2).1 (by linarith)
    ext i; fin_cases i
    · simpa using hx0
    · simpa using hz t ht
  have hZ : ∀ x : ℝ → Fin 2 → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0 := fun x hx h =>
    hZ1 x hx fun t ht => by
      have h1 := h t ht
      rw [hlie] at h1
      have h2 : x t 1 ^ 2 = 0 := by
        rcases mul_eq_zero.1 h1 with h3 | h3
        · linarith
        · exact h3
      exact (pow_eq_zero_iff two_ne_zero).1 h2
  have hL := lasalle D f V hDo hD0 hf hf0 hVC.contDiffOn hpd hle hZ
  have hΩ : ∀ β : ℝ, β < 2 → IsCompact {x | x ∈ D ∧ V x ≤ β} := by
    intro β hβ
    have heq : {x | x ∈ D ∧ V x ≤ β} =
        {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (-π) π} ∩ {x | V x ≤ β} := by
      ext x
      simp only [D, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1.le, h2.le⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hend : Real.cos (x 0) ≠ -1 := fun h => by
          simp only [V, h] at h3
          nlinarith [sq_nonneg (x 1)]
        refine ⟨⟨lt_of_le_of_ne h1 fun h => hend ?_, lt_of_le_of_ne h2 fun h => hend ?_⟩, h3⟩
        · rw [← h, Real.cos_neg, Real.cos_pi]
        · rw [h, Real.cos_pi]
    rw [heq]
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage (continuous_apply 0)).inter
        (isClosed_le hVC.continuous continuous_const)) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨π + 1 + 2 * |β|, fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    have hc := Real.cos_le_one (x 0)
    rw [Real.norm_eq_abs]
    fin_cases i
    · change |x 0| ≤ _
      rw [abs_le]
      constructor <;> linarith [abs_nonneg β]
    · change |x 1| ≤ _
      have hsq : x 1 ^ 2 ≤ 2 * |β| := by
        change x 1 ^ 2 / 2 + 1 - Real.cos (x 0) ≤ β at h3
        nlinarith [le_abs_self β]
      have habs : |x 1| ≤ 1 + x 1 ^ 2 := by
        nlinarith [abs_nonneg (x 1), sq_abs (x 1), sq_nonneg (|x 1| - 1)]
      linarith [Real.pi_pos]
  have hinv : ∀ β : ℝ, β < 2 → IsPosInvariantSet f D {x | x ∈ D ∧ V x ≤ β} := fun β hβ =>
    LinearSystems.isPosInvariantSet_of_isCompact_sublevel hDo hf
      (hVC.differentiable one_ne_zero).differentiableOn hle (hΩ β hβ)
  have hsub : ∀ β : ℝ, {x | x ∈ D ∧ V x ≤ β} ⊆ D := fun _ _ h => h.1
  refine ⟨hDo, hD0, hf, hf0, hVC.contDiffOn, hpd, hlie, hZ1, hL.1, fun β hβ =>
    ⟨hΩ β hβ, hinv β hβ, (hL.2.1 _ (hΩ β hβ) (hsub β) (hinv β hβ)).1⟩, fun x₀ hx₀ => ?_⟩
  exact (hL.2.1 _ (hΩ _ hx₀.2) (hsub _) (hinv _ hx₀.2)).2 ⟨hx₀.1, le_rfl⟩

/-! ### 9.7 Discrete-time systems -/

/-- `l09:thm:dt` Let `D ⊆ ℝⁿ` be open with `0 ∈ D`, `f : D → ℝⁿ` continuous with `f(0) = 0`, and
`V : D → ℝ` continuous with `V(0) = 0`, `V > 0` on `D \ {0}` and `V(f(x)) ≤ V(x)` for `x ∈ D` with
`f(x) ∈ D`. Then the origin of `x(t+1) = f(x(t))` is stable. If moreover `V(f(x)) < V(x)` for
`x ∈ D \ {0}` with `f(x) ∈ D`, it is asymptotically stable; and if moreover `D = ℝⁿ` and `V` is
radially unbounded, globally asymptotically stable.
DECISION: the discrete-time notions are those of §9.2 with `t ∈ ℕ` and the solution
`x(t) = f^t(x(0))`, defined while it stays in `D` (`IsLyapunovStableDT` etc.); the standing
Lipschitz assumption is replaced, as the book says, by continuity of `f`. -/
theorem lyapunov_dt (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContinuousOn f D) (hf0 : f 0 = 0)
    (hV : ContinuousOn V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdec : ∀ x ∈ D, f x ∈ D → V (f x) ≤ V x) :
    IsLyapunovStableDT f D ∧
    ((∀ x ∈ D, x ≠ 0 → f x ∈ D → V (f x) < V x) →
      IsAsymptoticallyStableDT f D ∧
      (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStableDT f D)) :=
  LinearSystems.isLyapunovStableDT_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdec

/-- `l09:ex:dtscalar` For `x(t+1) = λx(t)`: `x(t) = λᵗx(0)`, `|x(t)| = |λ|ᵗ|x(0)| → 0` iff
`|λ| < 1`. With `V(x) = x²`, `V(λx) = λ²V(x)`, `ΔV(x) = (λ² - 1)x² < 0` for `x ≠ 0` exactly when
`λ² < 1`, i.e. `|λ| < 1`, and then the origin is globally asymptotically stable, with
`V(x(t)) = λ^{2t}V(x(0))`. For `x(t+1) = x(t)/(1 + x(t)²)`, `V(f(x)) = x²/(1 + x²)² < x²` for
`x ≠ 0` (as `(1 + x²)² > 1`): globally asymptotically stable, not exponentially stable;
`f(x) = x - x³ + O(x⁵)`, and `x(t)` decays like `t^{-1/2}`.
DECISION: scalar state in `Fin 1 → ℝ`, `D = ℝ`; "`|x(t)| → 0` iff `|λ| < 1`" is "`|x(t)| → 0`
for every `x(0)`" iff `|λ| < 1` (the implicit "for every `x(0)`"); "decays like
`t^{-1/2}`" is `=Θ[atTop]` for `x(0) ≠ 0`, read as a claim
about the map `x/(1 + x²)` and kept as a conjunct. -/
theorem dtscalar_example (lam : ℝ) :
    let f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![lam * x 0]
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![x 0 / (1 + x 0 ^ 2)]
    let V : (Fin 1 → ℝ) → ℝ := fun x => x 0 ^ 2
    (∀ (x₀ : Fin 1 → ℝ) (t : ℕ),
      (f^[t] x₀) 0 = lam ^ t * x₀ 0 ∧ |(f^[t] x₀) 0| = |lam| ^ t * |x₀ 0|) ∧
    ((∀ x₀ : Fin 1 → ℝ, Tendsto (fun t : ℕ => |(f^[t] x₀) 0|) atTop (𝓝 0)) ↔ |lam| < 1) ∧
    (∀ x, V (f x) = lam ^ 2 * V x) ∧
    (∀ x, V (f x) - V x = (lam ^ 2 - 1) * x 0 ^ 2) ∧
    ((∀ x : Fin 1 → ℝ, x ≠ 0 → V (f x) - V x < 0) ↔ lam ^ 2 < 1) ∧
    (lam ^ 2 < 1 ↔ |lam| < 1) ∧
    (|lam| < 1 → IsGloballyAsymptoticallyStableDT f Set.univ) ∧
    (∀ (x₀ : Fin 1 → ℝ) (t : ℕ), V (f^[t] x₀) = lam ^ (2 * t) * V x₀) ∧
    (∀ x : Fin 1 → ℝ, x ≠ 0 →
      V (g x) = x 0 ^ 2 / (1 + x 0 ^ 2) ^ 2 ∧ 1 < (1 + x 0 ^ 2) ^ 2 ∧ V (g x) < V x) ∧
    IsGloballyAsymptoticallyStableDT g Set.univ ∧ ¬ IsExponentiallyStableDT g Set.univ ∧
    ((fun s : ℝ => s / (1 + s ^ 2) - (s - s ^ 3)) =O[𝓝 0] fun s => s ^ 5) ∧
    ∀ x₀ : Fin 1 → ℝ, x₀ ≠ 0 →
      (fun t : ℕ => (g^[t] x₀) 0) =Θ[atTop] fun t : ℕ => (t : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro f g V
  have hne : ∀ x : Fin 1 → ℝ, x ≠ 0 → x 0 ≠ 0 := fun x hx h0 =>
    hx (by ext i; fin_cases i; simpa using h0)
  have hvec : ∀ x : Fin 1 → ℝ, x = ![x 0] := fun x => by ext i; fin_cases i; rfl
  have hit : ∀ (x₀ : Fin 1 → ℝ) (t : ℕ), (f^[t] x₀) 0 = lam ^ t * x₀ 0 := by
    intro x₀ t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply']; simp [f, ih]; ring
  have hcont1 : Continuous fun x : Fin 1 → ℝ => x 0 := continuous_apply 0
  have hVc : ContinuousOn V Set.univ := (by simp only [V]; fun_prop : Continuous V).continuousOn
  have hVpos : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), x ≠ 0 → 0 < V x := fun x _ hx => by
    have := hne x hx; simp only [V]; positivity
  have hrad : IsRadiallyUnbounded V := isRadiallyUnbounded_of_le one_pos fun x => by
    simp [V, dotProduct, sq]
  have hVg : ∀ x : Fin 1 → ℝ, V (g x) = x 0 ^ 2 / (1 + x 0 ^ 2) ^ 2 := fun x => by
    simp [V, g, div_pow]
  have hVgle : ∀ x : Fin 1 → ℝ, V (g x) ≤ V x := fun x => by
    rw [hVg]
    exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (x 0)])
  have hglt : ∀ x : Fin 1 → ℝ, x ≠ 0 →
      V (g x) = x 0 ^ 2 / (1 + x 0 ^ 2) ^ 2 ∧ 1 < (1 + x 0 ^ 2) ^ 2 ∧ V (g x) < V x := by
    intro x hx
    have h0 : 0 < x 0 ^ 2 := by have := hne x hx; positivity
    have h1 : 1 < (1 + x 0 ^ 2) ^ 2 := by nlinarith
    exact ⟨hVg x, h1, by rw [hVg]; exact div_lt_self h0 h1⟩
  have hgc : ContinuousOn g Set.univ := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    simp only [g]
    exact (hcont1.div (by fun_prop) fun x => by positivity)
  have hgGAS : IsGloballyAsymptoticallyStableDT g Set.univ :=
    ((lyapunov_dt Set.univ g V isOpen_univ trivial hgc (by ext i; fin_cases i; simp [g])
      hVc (by simp [V]) hVpos fun x _ _ => hVgle x).2 fun x _ hx _ => (hglt x hx).2.2).2 rfl
      hrad
  refine ⟨fun x₀ t => ⟨hit x₀ t, by rw [hit, abs_mul, abs_pow]⟩, ⟨fun h => ?_, fun h x₀ => ?_⟩,
    fun x => by simp [V, f]; ring, fun x => by simp [V, f]; ring, ⟨fun h => ?_, fun h x hx => ?_⟩,
    sq_lt_one_iff_abs_lt_one lam, fun h => ?_, fun x₀ t => ?_, hglt, hgGAS, ?_, ?_, ?_⟩
  · -- the trajectory from `1` decays only if `|λ| < 1`
    have h1 := h ![1]
    simp only [hit, Matrix.cons_val_zero, mul_one, abs_pow] at h1
    by_contra hc
    have hge : ∀ t : ℕ, 1 ≤ |lam| ^ t := fun t => one_le_pow₀ (not_lt.1 hc)
    have := ge_of_tendsto' h1 hge
    linarith
  · simp only [hit, abs_mul, abs_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg lam) h).mul_const |x₀ 0|
  · have := h ![1] (by intro h1; have := congrFun h1 0; simp at this)
    simp only [V, f, Matrix.cons_val_zero] at this
    nlinarith
  · have := hne x hx
    have : 0 < x 0 ^ 2 := by positivity
    simp only [V, f, Matrix.cons_val_zero]
    nlinarith
  · have hl : lam ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one lam).2 h
    have hfc : ContinuousOn f Set.univ := by
      refine Continuous.continuousOn (continuous_pi fun i => ?_)
      fin_cases i
      simp only [f]
      fun_prop
    refine ((lyapunov_dt Set.univ f V isOpen_univ trivial hfc (by ext i; fin_cases i; simp [f])
      hVc (by simp [V]) hVpos fun x _ _ => ?_).2 fun x _ hx _ => ?_).2 rfl hrad
    · simp only [V, f, Matrix.cons_val_zero]; nlinarith [sq_nonneg (x 0)]
    · have := hne x hx
      have : 0 < x 0 ^ 2 := by positivity
      simp only [V, f, Matrix.cons_val_zero]; nlinarith
  · simp only [V, hit]; ring
  · -- not exponentially stable: the decay is only polynomial
    rintro ⟨M, μ, δ₀, hM, hμ, hδ₀, h⟩
    set a := δ₀ / 2 with ha_def
    have ha : 0 < a := by positivity
    have hx₀ : Real.sqrt (![a] ⬝ᵥ ![a]) < δ₀ := by
      rw [sqrt_dotProduct_fin_one, Matrix.cons_val_zero, abs_of_pos ha]; linarith [ha_def]
    set c := 1 / a ^ 2 + (2 + a ^ 2)
    have hc : 0 < c := by positivity
    set r := Real.exp (-2 * μ)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hlim : Tendsto (fun t : ℕ => ((t : ℝ) + 1) * r ^ t) atTop (𝓝 0) := by
      have := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
      simpa [add_mul] using this
    have hM0 : 0 < M := by linarith
    have hK : 0 < c * M ^ 2 * a ^ 2 := by positivity
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < 1 / (c * M ^ 2 * a ^ 2)))).exists
    have hb := (h ![a] hx₀ t).2
    rw [sqrt_dotProduct_fin_one, sqrt_dotProduct_fin_one, Matrix.cons_val_zero, abs_of_pos ha]
      at hb
    obtain ⟨h0, -, -, h3⟩ := dt_rational_iterate a ha.ne' t
    have hy : 0 < (g^[t] ![a]) 0 ^ 2 := by positivity
    have hsq : (g^[t] ![a]) 0 ^ 2 ≤ M ^ 2 * r ^ t * a ^ 2 := by
      have h1 : (g^[t] ![a]) 0 ^ 2 ≤ (M * Real.exp (-μ * t) * a) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have h2 : Real.exp (-μ * t) ^ 2 = r ^ t := by
        rw [sq, ← Real.exp_add, show r ^ t = Real.exp (t * (-2 * μ)) from
          (Real.exp_nat_mul _ _).symm]
        congr 1; ring
      calc _ ≤ (M * Real.exp (-μ * t) * a) ^ 2 := h1
        _ = M ^ 2 * Real.exp (-μ * t) ^ 2 * a ^ 2 := by ring
        _ = M ^ 2 * r ^ t * a ^ 2 := by rw [h2]
    have h4 : 1 / (g^[t] ![a]) 0 ^ 2 ≤ c * ((t : ℝ) + 1) := by
      refine h3.trans ?_
      have : 0 < 1 / a ^ 2 := by positivity
      have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
      simp only [c]; nlinarith
    rw [div_le_iff₀ hy] at h4
    rw [lt_div_iff₀ hK] at ht
    nlinarith [pow_nonneg hr0 t]
  · refine IsBigO.of_bound 1 ?_
    filter_upwards with s
    have hw : 0 < 1 + s ^ 2 := by positivity
    have : s / (1 + s ^ 2) - (s - s ^ 3) = s ^ 5 / (1 + s ^ 2) := by field_simp; ring
    rw [this, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_div, abs_of_pos hw]
    exact div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg s])
  · intro x₀ hx₀
    have ha := hne x₀ hx₀
    have ha2 : 0 < x₀ 0 ^ 2 := by positivity
    rw [hvec x₀]
    refine isTheta_rpow_neg_half_of_sq_bounds (c₁ := 1 / (1 / x₀ 0 ^ 2 + (2 + x₀ 0 ^ 2)))
      (c₂ := 1 / 2) (by positivity) (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    obtain ⟨h0, -, h2, h3⟩ := dt_rational_iterate (x₀ 0) ha t
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hy : 0 < (g^[t] ![x₀ 0]) 0 ^ 2 := by positivity
    refine ⟨by linarith, ?_, ?_⟩
    · rw [div_div, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hy] at h3
      have : 1 / x₀ 0 ^ 2 + (2 + x₀ 0 ^ 2) * t ≤ (1 / x₀ 0 ^ 2 + (2 + x₀ 0 ^ 2)) * t := by
        have : 0 < 1 / x₀ 0 ^ 2 := by positivity
        nlinarith
      nlinarith
    · rw [div_div, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hy] at h2
      have : 0 < 1 / x₀ 0 ^ 2 := by positivity
      nlinarith

end LinearSystemsBook.Ch09

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 22 (Continuous-Time LQR)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with it are in the
library: `lqrValueCT`, `ihlqrCostCT`, `ihlqrValueCT`, `IsRiccatiDESolution` and `IsCARESolution`
(module `OptimalControl/LQRContinuous`).

Standing assumptions (§22.1, l22:def:infinite): `ẋ = Ax + Bu` with real
`A : Matrix (Fin n) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin m) ℝ`; weights `Q = Qᵀ ≥ 0`,
`Q_f = Q_fᵀ ≥ 0` (`PosSemidef`, which includes symmetry) and `R = Rᵀ > 0` (`PosDef`), assumed in
every result. Conventions:
- inputs are piecewise continuous (approved `IsPiecewiseContinuous t₀ u`, the book's class), and
  the trajectory from `x(t₀) = z` is the approved `IsCTSolutionOn A B t₀ u x` (a solution on
  `[t₀, ∞)`; a horizon `[t₀, T]` only uses its restriction);
- finite-horizon costs are interval integrals `∫ s in t..T`; the least cost-to-go is
  `lqrValueCT`; infinite-horizon costs and values are `ihlqrCostCT`, `ihlqrValueCT`
  in `EReal` (`⊤` = infinite), as Ch. 21;
- "the solution of the Riccati differential equation on `[t₁, T]`" is
  `IsRiccatiDESolution` with the stated terminal value; the CARE is `IsCARESolution`;
  the gain of `P` is `K = -R⁻¹BᵀP`, written out;
- `X ≤ Y` is `(Y - X).PosSemidef`; "stabilizable", "detectable", "Hurwitz" are the approved
  continuous-time `IsStabilizable`, `IsDetectable`, `IsHurwitz`; "controllable" / "observable"
  are the approved conventions `∀ T > 0, ControllableOn` / `ObservableOn`;
- "optimal input, unique up to its values at finitely many (isolated) points": the feedback is
  optimal, and every optimal input agrees with it on `[0, T]` outside a finite set (for every
  bounded `[0, T']` on the infinite horizon);
- quadratic forms are dot products; `≈` to half a unit in the last printed digit
  (approved `conv-approx`).
-/

open Matrix Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch22

open LinearSystems

variable {n m : ℕ}

/-- `l22:pro:euler` For symmetric `P`, let `P⁻` be one step of the Riccati recursion of
l20:thm:riccati with `A_h = I + hA`, `B_h = hB`, `Q_h = hQ`, `R_h = hR`. Then
`(P⁻ - P)/h = Q + AᵀP + PA - PBR⁻¹BᵀP + hE(h)` with `E(h)` bounded as `h → 0`.
DECISION: `P⁻` is the approved `riccatiStep (1 + hA) (hB) (hQ) (hR) P`; `E(h)` is defined by the
displayed identity, so the claim is its boundedness: entrywise `|E(h)ᵢⱼ| ≤ C` for all
`0 < h < δ`, some `C` and `δ > 0` (as `h → 0⁺`, the Euler step size). -/
theorem euler (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    let Pminus : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      h⁻¹ • (h⁻¹ • (Pminus h - P) - (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P))
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ →
      h⁻¹ • (Pminus h - P) = Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + h • E h ∧
      ∀ i j, |E h i j| ≤ C :=
  LinearSystems.riccatiStep_euler A B Q R _hQ _hR P _hP

/-- `l22:lem:square` Let `P : [t₁, T] → ℝ^{n×n}` be continuously differentiable, symmetric, and
solve the Riccati differential equation on `[t₁, T]` with `P(T) = Q_f`. Then for every piecewise
continuous `u` and the trajectory from `x(t₁) = z`,
`∫_{t₁}^T (xᵀQx + uᵀRu) dt + x(T)ᵀQ_f x(T) = zᵀP(t₁)z + ∫_{t₁}^T (u + R⁻¹BᵀPx)ᵀR(u + R⁻¹BᵀPx) dt`.
DECISION: `t₁ ≤ T`; "continuously differentiable and satisfies the equation" is the
`IsRiccatiDESolution` (continuity plus the derivative on `[t₁, T]`); symmetry on `[t₁, T]`. -/
theorem square (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (t₁ T : ℝ) (_hT : t₁ ≤ T)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (_hP : IsRiccatiDESolution A B Q R t₁ T P)
    (_hsym : ∀ t ∈ Set.Icc t₁ T, (P t)ᵀ = P t) (_hPT : P T = Qf)
    (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (_hu : IsPiecewiseContinuous t₁ u)
    (_hx : IsCTSolutionOn A B t₁ u x) (_hx₀ : x t₁ = z) :
    (∫ t in t₁..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t₁ *ᵥ z) + ∫ t in t₁..T,
        (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) :=
  LinearSystems.riccatiDE_completion_of_squares A B Q Qf R _hQ _hQf _hR t₁ T _hT P _hP _hsym _hPT z
    x u _hu _hx _hx₀

/-- `l22:thm:finite` The Riccati differential equation `-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP`,
`P(T) = Q_f`, has a unique solution on `[0, T]`, symmetric and positive semidefinite for every `t`.
The optimal input, unique up to its values at finitely many points, is `u(t) = K(t)x(t)`,
`K(t) = -R⁻¹BᵀP(t)`; `J⋆ = x₀ᵀP(0)x₀`, and the least cost-to-go from `z` at `t` is `zᵀP(t)z`.
DECISION: `T > 0` (the horizon of §22.1); uniqueness is equality on `[0, T]`; "the optimal input"
is the standing reading: an optimal trajectory from `x₀` with `u(t) = K(t)x(t)` on `[0, T]` exists,
and every optimal one agrees with `K(t)x(t)` on `[0, T]` outside a finite set; the minimum cost is
the `lqrValueCT`. -/
theorem finite (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (T : ℝ) (_hT : 0 < T)
    (x₀ : Fin n → ℝ) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P ∧ P T = Qf ∧
      (∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P' → P' T = Qf →
        ∀ t ∈ Set.Icc 0 T, P' t = P t) ∧
      (∀ t ∈ Set.Icc 0 T, (P t).PosSemidef) ∧
      (∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 T, u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀) ∧
      (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
        IsCTSolutionOn A B 0 u x → x 0 = x₀ →
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀ →
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ S → u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
      lqrValueCT A B Q Qf R T 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z, lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) :=
  LinearSystems.lqrValueCT_riccatiDE A B Q Qf R _hQ _hQf _hR T _hT x₀

/-- Helper (no book label, l22:ex:scalar, l22:ex:infscalar): `tanh s → 1` as `s → ∞`. -/
lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : ∀ x, Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    intro x
    rw [Real.tanh_eq]
    have e : Real.exp (-x) = Real.exp x * Real.exp (-2 * x) := by rw [← Real.exp_add]; ring_nf
    rw [e]
    have := Real.exp_pos x
    field_simp
  have hE : Tendsto (fun x : ℝ => Real.exp (-2 * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hE |>.div (tendsto_const_nhds.add hE)
    (show (1 : ℝ) + 0 ≠ 0 by norm_num)
  simp only [sub_zero, add_zero, div_one] at this
  exact this.congr fun x => (h x).symm

/-- Helper (no book label, l22:ex:infscalar): the inverse of a `1 × 1` matrix. -/
lemma inv_one_by_one {r : ℝ} (hr : r ≠ 0) : (!![r] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![r⁻¹] := by
  refine inv_eq_left_inv ?_
  ext i j; fin_cases i; fin_cases j; simp [inv_mul_cancel₀ hr]

section ScalarExample

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l22:ex:scalar): `tanh` is strictly increasing. -/
lemma tanh_strictMono : StrictMono Real.tanh := by
  intro x y hxy
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
  have h := Real.sinh_sub y x
  have : 0 < Real.sinh (y - x) := Real.sinh_pos_iff.2 (by linarith)
  linarith

/-- Helper (no book label, l22:ex:scalar): `tanh' = 1 - tanh²`. -/
lemma hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hf : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  rw [hf]
  refine h.congr_deriv ?_
  have hc := (Real.cosh_pos x).ne'
  field_simp

/-- `l22:ex:scalar` `ẋ = u`, `J = ∫_0^T (x² + u²) dt`, `Q_f = 0`: the Riccati equation is
`-ṗ = 1 - p²`, `p(T) = 0`, solved by `p(t) = tanh(T - t)` (by uniqueness the solution), positive
on `[0, T)` and increasing toward `1` as `T - t` grows. The optimal control is
`u(t) = -tanh(T - t)x(t)`, the closed loop has `x(t) = x₀cosh(T - t)/cosh T`, so
`u(t) = -x₀sinh(T - t)/cosh T` and `J⋆ = (x₀²/cosh²T)∫_0^T (cosh²(T - t) + sinh²(T - t)) dt
= (x₀²/cosh²T)∫_0^T cosh 2s ds = x₀² tanh T = x₀²p(0)`, with `∫_0^T cosh 2s ds = ½sinh 2T =
sinh T cosh T`; for `T = 1`, `J⋆ ≈ 0.762x₀²` and `x(T) = x₀/cosh 1 ≈ 0.648x₀`.
DECISION: `1 × 1` matrices, every `T > 0` and `x₀`; "increasing toward `1` as `T - t` grows" is:
`t ↦ p(t)` strictly decreasing on `[0, T]` with `p < 1`, and `tanh s → 1` as `s → ∞`; the closed
loop is any trajectory with `u = -p x` from `x₀`; "by uniqueness it is the solution" is
l22:thm:finite; the remark on the pattern far from the horizon end is not formalized. -/
theorem scalar_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    ∀ T : ℝ, 0 < T →
      let p : ℝ → ℝ := fun t => Real.tanh (T - t)
      (∀ t, HasDerivAt p (-(1 - p t ^ 2)) t) ∧ p T = 0 ∧
      IsRiccatiDESolution A B Q R 0 T (fun t => !![p t]) ∧
      (∀ t ∈ Set.Ico 0 T, 0 < p t) ∧ StrictAntiOn p (Set.Icc 0 T) ∧ (∀ t, p t < 1) ∧
      Tendsto Real.tanh atTop (𝓝 1) ∧
      ∀ x₀ : ℝ,
        (∀ (x : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ), IsPiecewiseContinuous 0 u →
          IsCTSolutionOn A B 0 u x → x 0 = ![x₀] → (∀ t ∈ Set.Icc 0 T, u t 0 = -p t * x t 0) →
          (∀ t ∈ Set.Icc 0 T, x t 0 = x₀ * Real.cosh (T - t) / Real.cosh T) ∧
          (∀ t ∈ Set.Icc 0 T, u t 0 = -(x₀ * Real.sinh (T - t) / Real.cosh T)) ∧
          (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
            lqrValueCT A B Q 0 R T 0 ![x₀]) ∧
        lqrValueCT A B Q 0 R T 0 ![x₀] = x₀ ^ 2 / Real.cosh T ^ 2 *
          ∫ t in (0 : ℝ)..T, (Real.cosh (T - t) ^ 2 + Real.sinh (T - t) ^ 2) ∧
        x₀ ^ 2 / Real.cosh T ^ 2 *
            (∫ t in (0 : ℝ)..T, (Real.cosh (T - t) ^ 2 + Real.sinh (T - t) ^ 2)) =
          x₀ ^ 2 / Real.cosh T ^ 2 * ∫ s in (0 : ℝ)..T, Real.cosh (2 * s) ∧
        (∫ s in (0 : ℝ)..T, Real.cosh (2 * s)) = Real.sinh (2 * T) / 2 ∧
        Real.sinh (2 * T) / 2 = Real.sinh T * Real.cosh T ∧
        lqrValueCT A B Q 0 R T 0 ![x₀] = x₀ ^ 2 * Real.tanh T ∧
        x₀ ^ 2 * Real.tanh T = x₀ ^ 2 * p 0 ∧
    |Real.tanh 1 - 0.762| < 0.0005 ∧ |1 / Real.cosh 1 - 0.648| < 0.0005 := by
  intro A B Q R T hT p
  have hp : ∀ t, p t = Real.tanh (T - t) := fun t => rfl
  have hder : ∀ t, HasDerivAt p (-(1 - p t ^ 2)) t := fun t => by
    have := (hasDerivAt_tanh (T - t)).comp t ((hasDerivAt_id t).const_sub T)
    exact this.congr_deriv (by rw [hp]; ring)
  have hpT : p T = 0 := by simp [hp]
  have hRic : IsRiccatiDESolution A B Q R 0 T (fun t => !![p t]) := by
    have hM : ∀ t, HasDerivAt (fun s => !![p s]) (-(Q + Aᵀ * !![p t] + !![p t] * A -
        !![p t] * B * R⁻¹ * Bᵀ * !![p t])) t := by
      intro t
      have e : (fun s => !![p s]) = fun s => p s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        funext s; ext i j; fin_cases i; fin_cases j; simp
      rw [e]
      refine ((hder t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).congr_deriv ?_
      ext i j; fin_cases i; fin_cases j
      simp [A, B, Q, R]
      ring
    exact ⟨fun t _ => (hM t).continuousAt.continuousWithinAt, fun t _ => (hM t).hasDerivWithinAt⟩
  have hpos : ∀ t ∈ Set.Ico 0 T, 0 < p t := fun t ht => by
    rw [hp, ← Real.tanh_zero]; exact tanh_strictMono (by linarith [ht.2])
  have hanti : StrictAntiOn p (Set.Icc 0 T) := fun x _ y _ hxy => by
    simp only [hp]; exact tanh_strictMono (by linarith)
  have hsym : ∀ t ∈ Set.Icc 0 T, (!![p t] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![p t] := fun t _ => by
    ext i j; fin_cases i; fin_cases j; rfl
  have hPT : (fun t => !![p t]) T = 0 := by ext i j; fin_cases i; fin_cases j; simp [hpT]
  have hQ : Q.PosSemidef := PosSemidef.one
  have hR : R.PosDef := PosDef.one
  have hval := fun z => lqrValueCT_eq_of_riccatiDE A B Q 0 R hQ PosSemidef.zero hR hT.le hRic
    hsym hPT (t := 0) ⟨le_rfl, hT.le⟩ z
  have hV : ∀ x₀ : ℝ, lqrValueCT A B Q 0 R T 0 ![x₀] = x₀ ^ 2 * Real.tanh T := fun x₀ => by
    rw [(hval ![x₀]).1]; simp [hp, mulVec, dotProduct]; ring
  have hI1 : (∫ t in (0 : ℝ)..T, (Real.cosh (T - t) ^ 2 + Real.sinh (T - t) ^ 2)) =
      ∫ s in (0 : ℝ)..T, Real.cosh (2 * s) := by
    simp_rw [← Real.cosh_two_mul]
    rw [intervalIntegral.integral_comp_sub_left (fun s => Real.cosh (2 * s)) T]
    simp
  have hI2 : (∫ s in (0 : ℝ)..T, Real.cosh (2 * s)) = Real.sinh (2 * T) / 2 := by
    have hd : ∀ s, HasDerivAt (fun s => Real.sinh (2 * s) / 2) (Real.cosh (2 * s)) s := fun s => by
      have := ((Real.hasDerivAt_sinh (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).div_const 2
      exact this.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp
  have hsh : Real.sinh (2 * T) / 2 = Real.sinh T * Real.cosh T := by
    rw [Real.sinh_two_mul]; ring
  have hch : 0 < Real.cosh T := Real.cosh_pos T
  -- numerics from `2.7182818283 < e < 2.7182818286`
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hen : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have ht1 : Real.tanh 1 = (Real.exp 1 ^ 2 - 1) / (Real.exp 1 ^ 2 + 1) := by
    rw [Real.tanh_eq, hen]; field_simp
  have hc1 : 1 / Real.cosh 1 = 2 * Real.exp 1 / (Real.exp 1 ^ 2 + 1) := by
    rw [Real.cosh_eq, hen]; field_simp
  have hnum1 : |Real.tanh 1 - 0.762| < 0.0005 := by
    rw [ht1, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; nlinarith
  have hnum2 : |1 / Real.cosh 1 - 0.648| < 0.0005 := by
    rw [hc1, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨hder, hpT, hRic, hpos, hanti, fun t => by rw [hp]; exact Real.tanh_lt_one _,
    tendsto_tanh_atTop, fun x₀ => ⟨fun x u hu hx hx0 hfb => ?_, ?_, by rw [hI1], hI2, hsh, hV x₀,
      by simp [hp], hnum1, hnum2⟩⟩
  · have hxc : ContinuousOn (fun t => x t 0) (Set.Ici 0) :=
      (continuous_apply 0).comp_continuousOn hx.1
    have hpc : Continuous p := continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
    have hxT : ∀ t ∈ Set.Icc 0 T, x t 0 = x₀ * Real.cosh (T - t) / Real.cosh T := by
      set f : ℝ → ℝ := fun t => x t 0 / Real.cosh (T - t) with hf
      have hcc : Continuous fun t => Real.cosh (T - t) :=
        Real.continuous_cosh.comp (continuous_const.sub continuous_id)
      have hfc : ContinuousOn f (Set.Icc 0 T) :=
        (hxc.mono Set.Icc_subset_Ici_self).div hcc.continuousOn fun t _ => (Real.cosh_pos _).ne'
      have hfd : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f 0 (Set.Ici t) t := by
        intro t ht
        have hg : ContinuousWithinAt (fun s => fun _ : Fin 1 => -p s * x s 0) (Set.Ici 0) t :=
          continuousWithinAt_pi.2 fun _ =>
            (hpc.neg.continuousAt.continuousWithinAt).mul (hxc t ht.1)
        have hug : u =ᶠ[𝓝[Set.Ici 0] t] fun s => fun _ : Fin 1 => -p s * x s 0 := by
          filter_upwards [inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds ht.2),
            self_mem_nhdsWithin] with s hs hs0
          funext i; fin_cases i; exact hfb s ⟨hs0, hs.2.le⟩
        have hut : u t = fun _ => -p t * x t 0 := by
          funext i; fin_cases i; exact hfb t ⟨ht.1, ht.2.le⟩
        have hd := hx.2 t ht.1 (hg.congr_of_eventuallyEq hug hut)
        have hd0 : HasDerivWithinAt (fun s => x s 0) (u t 0) (Set.Ici 0) t := by
          simpa [A, B] using hasDerivWithinAt_pi.1 hd 0
        rw [hfb t ⟨ht.1, ht.2.le⟩] at hd0
        have hcd : HasDerivAt (fun s => Real.cosh (T - s)) (Real.sinh (T - t) * -1) t :=
          (Real.hasDerivAt_cosh (T - t)).comp t ((hasDerivAt_id t).const_sub T)
        have := (hd0.div hcd.hasDerivWithinAt (Real.cosh_pos _).ne').mono
          (Set.Ici_subset_Ici.2 ht.1)
        refine this.congr_deriv ?_
        have := (Real.cosh_pos (T - t)).ne'
        rw [hp, Real.tanh_eq_sinh_div_cosh]
        field_simp
        ring
      intro t ht
      have h := constant_of_has_deriv_right_zero hfc hfd t ht
      simp only [hf, sub_zero, hx0] at h
      have h0 : (![x₀] : Fin 1 → ℝ) 0 = x₀ := rfl
      rw [h0, div_eq_div_iff (Real.cosh_pos _).ne' hch.ne'] at h
      rw [eq_div_iff hch.ne']
      linarith
    refine ⟨hxT, fun t ht => ?_, ?_⟩
    · rw [hfb t ht, hxT t ht, hp, Real.tanh_eq_sinh_div_cosh]
      have := (Real.cosh_pos (T - t)).ne'
      field_simp
    · have hsq := (hval ![x₀]).2.1 x u hu hx hx0
      have hres : (∫ s in (0 : ℝ)..T, (u s + (R⁻¹ * Bᵀ * !![p s]) *ᵥ x s) ⬝ᵥ
          (R *ᵥ (u s + (R⁻¹ * Bᵀ * !![p s]) *ᵥ x s))) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_]
        · simp
        · rw [Set.uIcc_of_le hT.le] at hs
          have hw : u s + (R⁻¹ * Bᵀ * !![p s]) *ᵥ x s = 0 := by
            funext i; fin_cases i
            simp [hfb s hs, R, B, dotProduct]
          rw [hw]; simp
      rw [hres, add_zero, zero_mulVec, dotProduct_zero, add_zero] at hsq
      rw [hsq, (hval ![x₀]).1]
  · rw [hV, hI1, hI2, hsh, Real.tanh_eq_sinh_div_cosh]
    field_simp

end ScalarExample

/-- `l22:def:infinite` For `ẋ = Ax + Bu`, `x(0) = x₀`, `Q ≥ 0`, `R > 0` and piecewise-continuous
`u` on `[0, ∞)`, `J(u) = ∫_0^∞ (xᵀQx + uᵀRu) dt`; `V(z) = inf_u J(u)` subject to `x(0) = z`; the
CARE is `AᵀP + PA - PBR⁻¹BᵀP + Q = 0` in `P = Pᵀ`, with gain `K = -R⁻¹BᵀP` and closed-loop matrix
`A + BK`.
DECISION: the `ihlqrCostCT` (stated: the supremum of `∫_0^T`, the integral's value when
`t ↦ xᵀQx + uᵀRu` is integrable on `[0, ∞)`, and `⊤` when it is not), `ihlqrValueCT` and
`IsCARESolution`, as their unfoldings; gain and closed-loop matrix are names. -/
theorem infinite_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), ihlqrCostCT Q R x u =
      ⨆ T : Set.Ici (0 : ℝ),
        (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x →
      (MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0) →
        ihlqrCostCT Q R x u =
          (((∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
      (¬ MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
          (Set.Ici 0) → ihlqrCostCT Q R x u = ⊤)) ∧
    (∀ z, ihlqrValueCT A B Q R z =
      sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧ c = ihlqrCostCT Q R x u}) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ,
      IsCARESolution A B Q R P ↔ Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 :=
  LinearSystems.ihlqrCT_problem_spec A B Q R _hQ _hR

/-- `l22:pro:finitecost` Let `A + BK` be Hurwitz and `P_K` solve
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`. Then `P_K = P_Kᵀ ≥ 0` and `u = Kx` has cost
`J = x₀ᵀP_Kx₀`.
DECISION: `P_K` is any solution (unique for Hurwitz `A + BK`, Ch. 12); the cost is that of every
trajectory of `u = Kx` from `x₀`; the consequence is `finitecost_stabilizable`. -/
theorem finitecost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (_hK : IsHurwitz (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (_hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) :
    PK.PosSemidef ∧
    ∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ), IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x →
      x 0 = x₀ → ihlqrCostCT Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) :=
  LinearSystems.ihlqrCostCT_stateFeedback A B Q R _hQ _hR K _hK PK _hPK

/-- `l22:pro:finitecost` (part: consequence) If `(A, B)` is stabilizable then `V(z) < ∞` for every
`z`. -/
theorem finitecost_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B) :
    ∀ z : Fin n → ℝ, ihlqrValueCT A B Q R z < ⊤ :=
  LinearSystems.ihlqrValueCT_lt_top_of_stabilizable A B Q R _hQ _hR _hAB

/-- `l22:lem:aresquare` Let `P = Pᵀ` solve the CARE and `K = -R⁻¹BᵀP`. For every `T > 0`, every
piecewise continuous `u` on `[0, T]` and the trajectory from `x(0) = z`,
`∫_0^T (xᵀQx + uᵀRu) dt = zᵀPz - x(T)ᵀPx(T) + ∫_0^T (u - Kx)ᵀR(u - Kx) dt`. -/
theorem aresquare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsCARESolution A B Q R P) :
    let K := -(R⁻¹ * Bᵀ * P)
    ∀ (T : ℝ), 0 < T → ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → x 0 = z →
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x T ⬝ᵥ (P *ᵥ x T) +
          ∫ t in (0 : ℝ)..T, (u t - K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t - K *ᵥ x t)) :=
  LinearSystems.care_completion_of_squares A B Q R _hQ _hR P _hP

/-- `l22:thm:care` Let `(A, B)` be stabilizable; for `T > 0` let `P(·; T)` solve the Riccati
differential equation on `[0, T]` with `P(T; T) = 0`, and `Π(T) = P(0; T)`, so that `zᵀΠ(T)z` is
the least cost over `[0, T]` from `z` with no terminal cost. (i) `0 ≤ Π(T₁) ≤ Π(T₂) ≤ P_K` for
`0 < T₁ ≤ T₂` and every `K` with `A + BK` Hurwitz, and `Π(T) → P = Pᵀ ≥ 0`; (ii) `P` solves the
CARE; (iii) `V(z) = zᵀPz`, and `u = Kx`, `K = -R⁻¹BᵀP`, is the unique optimal input (up to its
values at isolated points).
DECISION: the family `P(·; T)` is a hypothesis (it exists and is unique by l22:thm:finite);
"the least cost" is the `lqrValueCT` with `Q_f = 0` (a stated conjunct); `P_K` is any
solution of the Lyapunov equation of l22:pro:finitecost; the limit is `T → ∞` in the matrix
topology; uniqueness "up to isolated points" is: every optimal input agrees with `Kx` on each
`[0, T']` outside a finite set. -/
theorem care (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) :
    let PiT : ℝ → Matrix (Fin n) (Fin n) ℝ := fun T => Pf T 0
    (∀ T, 0 < T → ∀ z, lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (PiT T *ᵥ z)) ∧
    (∀ T, 0 < T → (PiT T).PosSemidef) ∧
    (∀ T₁ T₂, 0 < T₁ → T₁ ≤ T₂ → (PiT T₂ - PiT T₁).PosSemidef) ∧
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (PK : Matrix (Fin n) (Fin n) ℝ), IsHurwitz (A + B * K) →
      (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K) →
      ∀ T, 0 < T → (PK - PiT T).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto PiT atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsCARESolution A B Q R P ∧
      (∀ z, ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x →
          x 0 = z →
          ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ihlqrValueCT A B Q R z) ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
          IsCTSolutionOn A B 0 u x → x 0 = z → ihlqrCostCT Q R x u = ihlqrValueCT A B Q R z →
          ∀ T', ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t :=
  LinearSystems.riccatiDE_tendsto_care A B Q R _hQ _hR _hAB Pf _hPf

/-- `l22:thm:stability` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
limit of l22:thm:care and `K = -R⁻¹BᵀP`. (i) `A + BK` is Hurwitz; (ii) `P` is the only positive
semidefinite solution of the CARE and the only stabilizing one; (iii) `P > 0` iff `(A, C)` is
observable.
DECISION: "the limit of l22:thm:care" is the hypothesis `P(0; T) → P` for a family as there;
"stabilizing" is: the gain's closed-loop matrix is Hurwitz; "observable" is
`∀ T > 0, ObservableOn A C T`. -/
theorem stability {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) → P' = P) ∧
    (P.PosDef ↔ ∀ T, 0 < T → ObservableOn A C T) :=
  LinearSystems.ihlqrCT_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC Pf _hPf P _hP

/-- `l22:cor:anyterminal` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, and `P` the
stabilizing solution of the CARE. For `Q_f = Q_fᵀ ≥ 0` and `t < T` let `P(t; T, Q_f)` solve the
Riccati differential equation with `P(T; T, Q_f) = Q_f`. Then `P(t; T, Q_f) → P` as
`T - t → ∞`.
DECISION: the family `P(·; T, Q_f)` is a hypothesis (solution on `[t, T]` for every `t < T`);
"the stabilizing solution" is a CARE solution whose gain's closed loop is Hurwitz; the limit
`T - t → ∞` is uniform in `(t, T)`: for every `ε > 0` some `L` with entrywise error `< ε` whenever
`T - t ≥ L`. -/
theorem anyterminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef)
    (Pq : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPq : ∀ T t, t < T → IsRiccatiDESolution A B Q R t T (Pq T) ∧ Pq T T = Qf) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ T t, t < T → L ≤ T - t → ∀ i j, |Pq T t i j - P i j| < ε :=
  LinearSystems.riccatiDE_tendsto_of_terminal A B Q R C _hR _hQC _hAB _hAC P _hP _hPs Qf _hQf Pq
    _hPq

/-- `l22:ex:infscalar` `ẋ = ax + u`, cost `∫_0^∞ (qx² + ru²) dt`, `q, r > 0`. The CARE is
`2ap - p²/r + q = 0`, roots `p± = r(a ± √(a² + q/r))`; `√(a² + q/r) > |a|`, so `p₋ < 0 < p₊` and
`P = p₊` is the unique positive semidefinite solution (`(a, √q)` observable). `K = -p₊/r =
-a - √(a² + q/r)`, `a + K = -√(a² + q/r)`, stable for every `a`. For `a = 0`, `q = r = 1`: `p = 1`
and `ẋ = -x`, the limit of l22:ex:scalar's `tanh(T - t)` as `T - t → ∞`. As `r → ∞`,
`a + K → -|a|`; as `r → 0`, `a + K ≈ -√(q/r) → -∞`.
DECISION: `1 × 1` matrices; "observable" is `∀ T > 0, ObservableOn [a] [√q] T`; "`≈ -√(q/r)`" as
`r → 0⁺` is `(a + K)/(-√(q/r)) → 1`; "arbitrarily large gain" is `|K| → ∞`; the remarks on
reflection across the imaginary axis and on l17:ex:scalargramian are not formalized. -/
theorem infscalar_example (a q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![a]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let pp : ℝ → ℝ := fun r => r * (a + Real.sqrt (a ^ 2 + q / r))
    let pm : ℝ → ℝ := fun r => r * (a - Real.sqrt (a ^ 2 + q / r))
    let K : ℝ → ℝ := fun r => -(pp r / r)
    (∀ p : ℝ, IsCARESolution A B !![q] !![r] !![p] ↔ 2 * a * p - p ^ 2 / r + q = 0) ∧
    (∀ p : ℝ, 2 * a * p - p ^ 2 / r + q = 0 ↔ p = pp r ∨ p = pm r) ∧
    |a| < Real.sqrt (a ^ 2 + q / r) ∧ pm r < 0 ∧ 0 < pp r ∧
    (∀ p : ℝ, IsCARESolution A B !![q] !![r] !![p] ∧ (!![p] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ↔
      p = pp r) ∧
    (∀ T, 0 < T → ObservableOn A !![Real.sqrt q] T) ∧
    -(!![r]⁻¹ * Bᵀ * !![pp r]) = !![K r] ∧ K r = -a - Real.sqrt (a ^ 2 + q / r) ∧
    a + K r = -Real.sqrt (a ^ 2 + q / r) ∧ IsHurwitz (A + B * !![K r]) ∧
    ((a = 0 → q = 1 → r = 1 → pp r = 1 ∧ a + K r = -1) ∧
      Tendsto (fun s => Real.tanh s) atTop (𝓝 1)) ∧
    Tendsto (fun r => a + K r) atTop (𝓝 (-|a|)) ∧
    Tendsto (fun r => a + K r) (𝓝[>] 0) atBot ∧
    Tendsto (fun r => (a + K r) / -Real.sqrt (q / r)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun r => |K r|) (𝓝[>] 0) atTop := by
  intro A B pp pm K
  set D := Real.sqrt (a ^ 2 + q / r) with hD
  have hqr : 0 < q / r := div_pos hq hr
  have hD2 : D ^ 2 = a ^ 2 + q / r := Real.sq_sqrt (by positivity)
  have haD : |a| < D := by
    rw [hD, Real.lt_sqrt (abs_nonneg a), sq_abs]; linarith
  have hD0 : 0 < D := lt_of_le_of_lt (abs_nonneg a) haD
  have ha1 := le_abs_self a
  have ha2 := neg_abs_le a
  have hRi := inv_one_by_one hr.ne'
  have hAt : Aᵀ = A := by ext i j; fin_cases i; fin_cases j; rfl
  have hBt : Bᵀ = 1 := by ext i j; fin_cases i; fin_cases j; rfl
  have hpp' : pp r = r * (a + D) := rfl
  have hpm' : pm r = r * (a - D) := rfl
  have hcareq : ∀ p : ℝ, IsCARESolution A B !![q] !![r] !![p] ↔ 2 * a * p - p ^ 2 / r + q = 0 := by
    intro p
    unfold IsCARESolution
    rw [hRi, hAt, hBt]
    constructor
    · rintro ⟨-, h⟩
      have := congrFun (congrFun h 0) 0
      simp [A, B] at this
      linear_combination this
    · intro h
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_⟩
      ext i j; fin_cases i; fin_cases j
      simp [A, B]
      linear_combination h
  have hroots : ∀ p : ℝ, 2 * a * p - p ^ 2 / r + q = 0 ↔ p = pp r ∨ p = pm r := by
    intro p
    have e : 2 * a * p - p ^ 2 / r + q = -((p - pp r) * (p - pm r)) / r := by
      have hD2' : r * D ^ 2 = r * a ^ 2 + q := by rw [hD2]; field_simp
      rw [hpp', hpm']
      field_simp
      linear_combination (-r) * hD2'
    rw [e, div_eq_zero_iff, neg_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp [hr.ne']
  have hpm : pm r < 0 := mul_neg_of_pos_of_neg hr (by linarith)
  have hpp : 0 < pp r := mul_pos hr (by linarith)
  have hpsd1 : ∀ p : ℝ, (!![p] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ↔ 0 ≤ p := by
    intro p
    have : (!![p] : Matrix (Fin 1) (Fin 1) ℝ) = diagonal fun _ => p := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [this, posSemidef_diagonal_iff]
    exact ⟨fun h => h 0, fun h _ => h⟩
  have hK : K r = -a - D := by
    change -(pp r / r) = _
    rw [hpp']; field_simp; ring
  have hgain : -(!![r]⁻¹ * Bᵀ * !![pp r]) = !![K r] := by
    rw [hRi]; ext i j; fin_cases i; fin_cases j; simp [B, K]; ring
  have hcl : A + B * !![K r] = !![-D] := by
    ext i j; fin_cases i; fin_cases j; simp [A, B, hK]; ring
  have hHur : IsHurwitz (A + B * !![K r]) := by
    rw [hcl]
    intro μ hμ
    rw [mem_spectrum_iff_det] at hμ
    have : μ = -D := by
      have h : μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) - toℂ !![-D] = !![μ + D] := by
        ext i j; fin_cases i; fin_cases j; simp [toℂ]
      rw [h, det_unique] at hμ
      simp at hμ
      linear_combination hμ
    rw [this]; simp [hD0]
  -- the gain as a function of `r`
  have hKr : ∀ r' : ℝ, 0 < r' → a + K r' = -Real.sqrt (a ^ 2 + q / r') := fun r' hr' => by
    simp only [K, pp]; field_simp; ring
  refine ⟨hcareq, hroots, haD, hpm, hpp, fun p => ?_, fun T hT => ?_, hgain, hK,
    by rw [hK]; ring, hHur, ⟨fun ha hq1 hr1 => ?_, tendsto_tanh_atTop⟩, ?_, ?_, ?_, ?_⟩
  · rw [hcareq, hroots, hpsd1]
    constructor
    · rintro ⟨h | h, h0⟩
      · exact h
      · linarith
    · intro h; exact ⟨Or.inl h, h ▸ hpp.le⟩
  · rw [observableOn_iff_rank _ _ hT, rank_eq_iff_mulVec]
    intro x hx
    have h0 := congrFun ((obsMatrix_mulVec_eq_zero_iff _ _ x).1 hx 0) 0
    have h0' : Real.sqrt q = 0 ∨ x 0 = 0 := by simpa [mulVec, dotProduct] using h0
    ext i; fin_cases i
    rcases h0' with h | h
    · exact absurd h (Real.sqrt_ne_zero'.2 hq)
    · exact h
  · subst ha hq1 hr1
    have h1 : pp 1 = 1 := by simp [pp]
    exact ⟨h1, by rw [hK]; simp [hD]⟩
  · have hc : Tendsto (fun r' : ℝ => -Real.sqrt (a ^ 2 + q / r')) atTop (𝓝 (-|a|)) := by
      have h1 : Tendsto (fun r' : ℝ => a ^ 2 + q / r') atTop (𝓝 (a ^ 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have := (Real.continuous_sqrt.tendsto _).comp h1 |>.neg
      rwa [add_zero, Real.sqrt_sq_eq_abs] at this
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r' hr' using (hKr r' hr').symm
  · have h1 : Tendsto (fun r' : ℝ => a ^ 2 + q / r') (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_inv_nhdsGT_zero.const_mul_atTop hq).congr
        fun r' => by ring)
    refine (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r' hr' using (hKr r' hr').symm
  · have h1 : Tendsto (fun r' : ℝ => Real.sqrt (a ^ 2 * r' / q + 1)) (𝓝[>] 0) (𝓝 1) := by
      have : Tendsto (fun r' : ℝ => Real.sqrt (a ^ 2 * r' / q + 1)) (𝓝 0) (𝓝 1) := by
        have hc : Continuous fun r' : ℝ => Real.sqrt (a ^ 2 * r' / q + 1) := by fun_prop
        simpa using hc.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r' hr'
    have hr'' : (0 : ℝ) < r' := hr'
    rw [hKr r' hr'', neg_div_neg_eq, ← Real.sqrt_div' _ (div_pos hq hr'').le]
    congr 1
    field_simp
  · have h1 : Tendsto (fun r' : ℝ => a ^ 2 + q / r') (𝓝[>] 0) atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_inv_nhdsGT_zero.const_mul_atTop hq).congr
        fun r' => by ring)
    have h2 := tendsto_atTop_add_const_right _ (-|a|) (Real.tendsto_sqrt_atTop.comp h1)
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [self_mem_nhdsWithin] with r' hr'
    have hr'' : (0 : ℝ) < r' := hr'
    have e : K r' = -Real.sqrt (a ^ 2 + q / r') - a := by linarith [hKr r' hr'']
    have e2 : |K r'| = |Real.sqrt (a ^ 2 + q / r') + a| := by
      rw [e, show -Real.sqrt (a ^ 2 + q / r') - a = -(Real.sqrt (a ^ 2 + q / r') + a) by ring,
        abs_neg]
    change Real.sqrt (a ^ 2 + q / r') + -|a| ≤ |K r'|
    rw [e2]
    linarith [le_abs_self (Real.sqrt (a ^ 2 + q / r') + a), neg_abs_le a]

/-- `l22:ex:doubleint` `q̈ = u`: `A = [0, 1; 0, 0]`, `B = (0, 1)ᵀ`, `Q = CᵀC`, `C = [1, 0]`,
`R = 1`; `(A, B)` controllable, `(A, C)` observable. With `P = [p₁₁, p₁₂; p₁₂, p₂₂]`,
`AᵀP + PA = [0, p₁₁; p₁₁, 2p₁₂]`, `PBR⁻¹BᵀP = [p₁₂², p₁₂p₂₂; p₁₂p₂₂, p₂₂²]`, and the CARE is
`1 - p₁₂² = 0`, `p₁₁ - p₁₂p₂₂ = 0`, `2p₁₂ - p₂₂² = 0`; its real solutions have `p₁₂ = 1`,
`p₂₂ = ±√2`, `p₁₁ = p₂₂`; the unique positive semidefinite one is `P = [√2, 1; 1, √2]`,
`det P = 1 > 0`; the other (`p₁₁ = p₂₂ = -√2`) is not a cost. `K = -BᵀP = [-1, -√2]`,
`det(sI - A - BK) = s² + √2s + 1`, roots `(-1 ± i)/√2`, modulus `1`, damping ratio `ζ = 1/√2`.
DECISION: "is not a cost" is "not positive semidefinite"; the damping ratio of `λ` is
`-Re λ/|λ|`; the remarks on placement by weights and the exercises are not formalized. -/
theorem doubleint_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Cᵀ * C
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pst : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 2, 1; 1, Real.sqrt 2]
    let K : Matrix (Fin 1) (Fin 2) ℝ := -(R⁻¹ * Bᵀ * Pst)
    (∀ T, 0 < T → ControllableOn A B T) ∧ (∀ T, 0 < T → ObservableOn A C T) ∧
    (∀ p₁₁ p₁₂ p₂₂ : ℝ,
      let P : Matrix (Fin 2) (Fin 2) ℝ := !![p₁₁, p₁₂; p₁₂, p₂₂]
      Aᵀ * P + P * A = !![0, p₁₁; p₁₁, 2 * p₁₂] ∧
      P * B * R⁻¹ * Bᵀ * P = !![p₁₂ ^ 2, p₁₂ * p₂₂; p₁₂ * p₂₂, p₂₂ ^ 2] ∧
      (IsCARESolution A B Q R P ↔
        1 - p₁₂ ^ 2 = 0 ∧ p₁₁ - p₁₂ * p₂₂ = 0 ∧ 2 * p₁₂ - p₂₂ ^ 2 = 0) ∧
      (IsCARESolution A B Q R P ↔
        p₁₂ = 1 ∧ (p₂₂ = Real.sqrt 2 ∨ p₂₂ = -Real.sqrt 2) ∧ p₁₁ = p₂₂) ∧
      (IsCARESolution A B Q R P ∧ P.PosSemidef ↔ P = Pst)) ∧
    Pst.det = 1 ∧ Pst.PosDef ∧
    ¬ (!![-Real.sqrt 2, 1; 1, -Real.sqrt 2] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
    K = !![-1, -Real.sqrt 2] ∧
    (A + B * K).charpoly = Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 2) * Polynomial.X + 1 ∧
    spectrum ℂ (toℂ (A + B * K)) =
      {(-1 + Complex.I) / Real.sqrt 2, (-1 - Complex.I) / Real.sqrt 2} ∧
    (∀ μ ∈ spectrum ℂ (toℂ (A + B * K)), ‖μ‖ = 1 ∧ -μ.re / ‖μ‖ = 1 / Real.sqrt 2) := by
  intro A B C Q R Pst K
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hRinv : R⁻¹ = 1 := inv_one
  have hQ : Q = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, C, Matrix.mul_apply]
  have hctrb : ∀ T, 0 < T → ControllableOn A B T := by
    have hC : ctrbMatrix A B =
        Matrix.of fun (i : Fin 2) (p : Fin 2 × Fin 1) =>
          if (i : ℕ) + (p.1 : ℕ) = 1 then 1 else 0 := by
      ext i ⟨k, j⟩
      fin_cases i <;> fin_cases k <;> fin_cases j <;>
        simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hrank : (ctrbMatrix A B).rank = 2 := by
      rw [rank_eq_iff_vecMul]
      intro η hη
      have h0 := congrFun hη (0, 0)
      have h1 := congrFun hη (1, 0)
      simp [hC, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]
    exact fun T hT => (controllableOn_iff_rank_ctrb A B hT).mpr hrank
  have hobs : ∀ T, 0 < T → ObservableOn A C T := by
    intro T hT
    rw [observableOn_iff_rank A C hT, rank_eq_iff_mulVec]
    intro x hx
    have h := (obsMatrix_mulVec_eq_zero_iff A C x).1 hx
    have h0 := congrFun (h 0) 0
    have h1 := congrFun (h 1) 0
    simp [A, C, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  have hsym : ∀ a b c : ℝ, (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![a, b; b, c] :=
    fun a b c => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hcare : ∀ a b c : ℝ, (IsCARESolution A B Q R !![a, b; b, c] ↔
      1 - b ^ 2 = 0 ∧ a - b * c = 0 ∧ 2 * b - c ^ 2 = 0) := by
    intro a b c
    have hs : Aᵀ * !![a, b; b, c] + !![a, b; b, c] * A -
        !![a, b; b, c] * B * R⁻¹ * Bᵀ * !![a, b; b, c] + Q =
          !![1 - b ^ 2, a - b * c; a - b * c, 2 * b - c ^ 2] := by
      have hBt : Bᵀ = !![0, 1] := by ext i j; fin_cases i; fin_cases j <;> rfl
      have hAt : Aᵀ = !![0, 0; 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hRinv, hQ, hBt, hAt, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> ring
    unfold IsCARESolution
    rw [hs, hsym]
    simp only [true_and]
    constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h11 := congrFun (congrFun h 1) 1
      exact ⟨by simpa using h00, by simpa using h01, by simpa using h11⟩
    · rintro ⟨h1, h2, h3⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  have hsol : ∀ a b c : ℝ, (1 - b ^ 2 = 0 ∧ a - b * c = 0 ∧ 2 * b - c ^ 2 = 0 ↔
      b = 1 ∧ (c = Real.sqrt 2 ∨ c = -Real.sqrt 2) ∧ a = c) := by
    intro a b c
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hb : b = 1 := by
        have : (b - 1) * (b + 1) = 0 := by linear_combination -h1
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · nlinarith [sq_nonneg c]
      subst hb
      have hc : (c - Real.sqrt 2) * (c + Real.sqrt 2) = 0 := by linear_combination -h3 - hsq
      refine ⟨rfl, ?_, by linarith⟩
      rcases mul_eq_zero.1 hc with h | h
      · left; linarith
      · right; linarith
    · rintro ⟨rfl, hc, rfl⟩
      have : a ^ 2 = 2 := by rcases hc with rfl | rfl <;> simp [hsq]
      refine ⟨by norm_num, by ring, by linarith⟩
  have hPd : Pst.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hsym _ _ _) fun x hx => ?_
    simp only [star_trivial, Pst, dotProduct, mulVec, Fin.sum_univ_two]
    simp
    have hx' : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra h
      apply hx
      ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    nlinarith [sq_nonneg (x 0 + x 1), mul_pos (sub_pos.2 hs1) hx']
  have hnot : ∀ a b : ℝ, a < 0 → ¬ (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
    fun a b ha h => by
      have := h.diag_nonneg (i := 0)
      simp at this
      linarith
  have hBt : Bᵀ = !![0, 1] := by ext i j; fin_cases i; fin_cases j <;> rfl
  have hF : A + B * K = !![0, 1; -1, -Real.sqrt 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K, hRinv, hBt, Pst]
  have hspec : spectrum ℂ (toℂ (A + B * K)) =
      {(-1 + Complex.I) / Real.sqrt 2, (-1 - Complex.I) / Real.sqrt 2} := by
    set s : ℂ := (Real.sqrt 2 : ℂ) with hsdef
    have hs0C : s ≠ 0 := by simp [hsdef, hs0.ne']
    have hsC : s ^ 2 = 2 := by rw [hsdef, ← Complex.ofReal_pow, hsq]; norm_num
    have hsum : (-1 + Complex.I) / s + (-1 - Complex.I) / s = -s := by
      rw [← add_div, div_eq_iff hs0C]; linear_combination hsC
    have hprod : (-1 + Complex.I) / s * ((-1 - Complex.I) / s) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hs0C hs0C)]
      linear_combination (-1 : ℂ) * Complex.I_sq - hsC
    ext μ
    rw [mem_spectrum_iff_det, hF]
    have hm : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ !![0, 1; -1, -Real.sqrt 2] =
        !![μ, -1; 1, μ + s] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ, hsdef]
    rw [hm, det_fin_two_of, show μ * (μ + s) - -1 * 1 =
      (μ - (-1 + Complex.I) / s) * (μ - (-1 - Complex.I) / s) by
        linear_combination μ * hsum - hprod]
    simp [sub_eq_zero]
  refine ⟨hctrb, hobs, fun a b c => ?_, ?_, hPd, hnot _ _ (by linarith), ?_, ?_, hspec, ?_⟩
  · intro P
    refine ⟨?_, ?_, hcare a b c, (hcare a b c).trans (hsol a b c), ?_⟩
    · have hAt : Aᵀ = !![0, 0; 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hAt]; ext i j; fin_cases i <;> fin_cases j <;> simp [P, A]; ring
    · rw [hRinv, hBt, Matrix.mul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, B] <;> ring
    · constructor
      · rintro ⟨hc, hpsd⟩
        obtain ⟨rfl, hc2, rfl⟩ := ((hcare a b c).trans (hsol a b c)).1 hc
        rcases hc2 with rfl | rfl
        · rfl
        · exact absurd hpsd (hnot _ _ (by linarith))
      · intro h
        have hP : P = !![Real.sqrt 2, 1; 1, Real.sqrt 2] := h
        obtain ⟨rfl, rfl, rfl⟩ : a = Real.sqrt 2 ∧ b = 1 ∧ c = Real.sqrt 2 :=
          ⟨by simpa [P] using congrFun (congrFun hP 0) 0,
            by simpa [P] using congrFun (congrFun hP 0) 1,
            by simpa [P] using congrFun (congrFun hP 1) 1⟩
        exact ⟨((hcare _ _ _).trans (hsol _ _ _)).2 ⟨rfl, Or.inl rfl, rfl⟩, hPd.posSemidef⟩
  · rw [det_fin_two_of]; nlinarith [hsq]
  · ext i j; fin_cases i; fin_cases j <;> simp [K, hRinv, hBt, Pst]
  · rw [hF, charpoly_fin_two, trace_fin_two_of, det_fin_two_of]
    simp only [zero_add, zero_mul, mul_neg, mul_one, map_neg]
    rw [show (-0 : ℝ) - -1 = 1 by norm_num, Polynomial.C_1]
    ring
  · intro μ hμ
    rw [hspec] at hμ
    have hn2 : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    have hnI : ∀ e : ℝ, e ^ 2 = 1 → ‖(-1 + e * Complex.I : ℂ)‖ = Real.sqrt 2 := fun e he => by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; simp; nlinarith [he]
    rcases hμ with rfl | hμ
    · have h1 := hnI 1 (by norm_num)
      simp only [Complex.ofReal_one, one_mul] at h1
      rw [norm_div, h1, hn2, div_self hs0.ne']
      refine ⟨rfl, ?_⟩
      simp [Complex.div_ofReal_re, neg_div]
    · rw [Set.mem_singleton_iff] at hμ
      subst hμ
      have h1 := hnI (-1) (by norm_num)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at h1
      rw [norm_div, h1, hn2, div_self hs0.ne']
      refine ⟨rfl, ?_⟩
      simp [Complex.div_ofReal_re, neg_div]

/-- `l22:pro:margin` Under the hypotheses of l22:thm:stability with `R = diag(r₁, …, rₘ)` and
`K = -R⁻¹BᵀP`: if `Γ = diag(γ₁, …, γₘ)` with every `γᵢ > ½`, then `A + BΓK` is Hurwitz.
DECISION: `R = diagonal r` (positive definite, so every `rᵢ > 0`); `P` is the limit of
l22:thm:care, as in `stability`. -/
theorem margin {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin m → ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : (diagonal r).PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B)
    (_hAC : IsDetectable A C) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q (diagonal r) 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (γ : Fin m → ℝ) (_hγ : ∀ i, 1 / 2 < γ i) :
    IsHurwitz (A + B * diagonal γ * -((diagonal r)⁻¹ * Bᵀ * P)) :=
  LinearSystems.lqrCT_gain_margin A B Q r C _hR _hQC _hAB _hAC Pf _hPf P _hP γ _hγ

/-- `l22:thm:kleinman` Policy iteration: `(A, B)` stabilizable, `(A, C)` detectable, `Q = CᵀC`,
`P` the stabilizing CARE solution, `K₀` with `A + BK₀` Hurwitz; `P_j` solves
`(A + BK_j)ᵀP_j + P_j(A + BK_j) = -(Q + K_jᵀRK_j)` and `K_{j+1} = -R⁻¹BᵀP_j`. Then for every `j`:
(i) `A + BK_{j+1}` is Hurwitz, so the iteration is well defined; (ii) `P ≤ P_{j+1} ≤ P_j`;
(iii) `P_j → P`, `K_j → K = -R⁻¹BᵀP`.
DECISION: the sequences are hypotheses (`K₀ = K₀`, the Lyapunov equation for each `j`, the gain
update); "well defined" is stated: for every `j` the Lyapunov equation has exactly one solution. -/
theorem kleinman {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (_hK0 : IsHurwitz (A + B * Kj 0))
    (_hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (_hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    (∀ j, IsHurwitz (A + B * Kj (j + 1))) ∧
    (∀ j, ∃! X : Matrix (Fin n) (Fin n) ℝ,
      (A + B * Kj j)ᵀ * X + X * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j)) ∧
    (∀ j, (Pj (j + 1) - P).PosSemidef ∧ (Pj j - Pj (j + 1)).PosSemidef) ∧
    Tendsto Pj atTop (𝓝 P) ∧ Tendsto Kj atTop (𝓝 (-(R⁻¹ * Bᵀ * P))) :=
  LinearSystems.kleinman_policy_iteration A B Q R C _hR _hQC _hAB _hAC P _hP _hPs Kj Pj _hK0 _hPj
    _hKj

/-- `l22:ex:kleinman` `ẋ = x + u`, `q = r = 1`: `P = 1 + √2 ≈ 2.41421356`, `K = -1 - √2`. From
`K₀ = -3` (`A + BK₀ = -2`), the scalar Lyapunov equation `2(1 + K_j)P_j = -(1 + K_j²)` gives
`P_j = (1 + K_j²)/(2(-1 - K_j))`, `K_{j+1} = -P_j`: `P₀ = 5/2`, `P₁ = 29/12 ≈ 2.41667`,
`P₂ = 985/408 ≈ 2.4142157`, `P₃ = 1136689/470832 ≈ 2.41421356237`. The errors `P_j - P` are about
`8.6·10⁻²`, `2.5·10⁻³`, `2.1·10⁻⁶`, `1.6·10⁻¹²`: each step squares the previous error up to a
constant, and four steps give twelve digits. All `P_j` lie above `P` and decrease toward it.
DECISION: `P = 1 + √2` is the CARE solution of l22:ex:infscalar (`a = q = r = 1`), stated through
`IsCARESolution`; the iteration is the recursion `K₀ = -3`, `K_{j+1} = -P_j`; "about" to the
printed digits (`conv-approx`); "squares the error up to a constant" is
`∃ c, ∀ j, P_{j+1} - P ≤ c(P_j - P)²`; "four steps give twelve digits" is
`|P₃ - P| < 5·10⁻¹²`. -/
theorem kleinman_example :
    let Kj : ℕ → ℝ := fun j => Nat.rec (-3 : ℝ) (fun _ k => -((1 + k ^ 2) / (2 * (-1 - k)))) j
    let Pj : ℕ → ℝ := fun j => (1 + Kj j ^ 2) / (2 * (-1 - Kj j))
    let P : ℝ := 1 + Real.sqrt 2
    IsCARESolution (!![1] : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![P] ∧
    (0 : ℝ) ≤ P ∧ |P - 2.41421356| < 0.000000005 ∧
    -(1 : ℝ)⁻¹ * P = -1 - Real.sqrt 2 ∧
    Kj 0 = -3 ∧ 1 + Kj 0 = -2 ∧
    (∀ j, 2 * (1 + Kj j) * Pj j = -(1 + Kj j ^ 2) ∧ Kj (j + 1) = -Pj j) ∧
    Pj 0 = 5/2 ∧ Pj 1 = 29/12 ∧ Pj 2 = 985/408 ∧ Pj 3 = 1136689/470832 ∧
    |(29/12 : ℝ) - 2.41667| < 0.000005 ∧ |(985/408 : ℝ) - 2.4142157| < 0.00000005 ∧
    |(1136689/470832 : ℝ) - 2.41421356237| < 0.000000000005 ∧
    |Pj 0 - P - 8.6e-2| < 0.05e-2 ∧ |Pj 1 - P - 2.5e-3| < 0.05e-3 ∧
    |Pj 2 - P - 2.1e-6| < 0.05e-6 ∧ |Pj 3 - P - 1.6e-12| < 0.05e-12 ∧
    (∃ c : ℝ, ∀ j, Pj (j + 1) - P ≤ c * (Pj j - P) ^ 2) ∧ |Pj 3 - P| < 5e-12 ∧
    (∀ j, P < Pj j ∧ Pj (j + 1) < Pj j) := by
  intro Kj Pj P
  have hs2 : (1.414213562373095 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4142135623730951 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hK0 : Kj 0 = -3 := rfl
  have hKs : ∀ j, Kj (j + 1) = -Pj j := fun j => rfl
  have hP0 : Pj 0 = 5 / 2 := by simp only [Pj, hK0]; norm_num
  have hP1 : Pj 1 = 29 / 12 := by simp only [Pj, hKs 0, hP0]; norm_num
  have hP2 : Pj 2 = 985 / 408 := by simp only [Pj, hKs 1, hP1]; norm_num
  have hP3 : Pj 3 = 1136689 / 470832 := by simp only [Pj, hKs 2, hP2]; norm_num
  have hPs : ∀ j, Pj (j + 1) = (1 + Pj j ^ 2) / (2 * (Pj j - 1)) := fun j => by
    change (1 + Kj (j + 1) ^ 2) / (2 * (-1 - Kj (j + 1))) = _
    rw [hKs j]; ring_nf
  have key : ∀ x : ℝ, x - 1 ≠ 0 →
      (1 + x ^ 2) / (2 * (x - 1)) - P = (x - P) ^ 2 / (2 * (x - 1)) := by
    intro x hx
    rw [div_sub' (by positivity), div_left_inj₀ (by positivity)]
    simp only [P]
    linear_combination (-1 : ℝ) * hsq
  have hPgt2 : 2 < P := by simp only [P]; linarith [hs2.1]
  have hinv : ∀ j, P < Pj j ∧ Pj (j + 1) < Pj j := by
    have hgt : ∀ j, P < Pj j := by
      intro j
      induction j with
      | zero => rw [hP0]; simp only [P]; linarith [hs2.2]
      | succ j ih =>
        have h := key (Pj j) (by linarith)
        rw [← hPs] at h
        have : 0 < (Pj j - P) ^ 2 / (2 * (Pj j - 1)) :=
          div_pos (pow_pos (by linarith) 2) (by linarith)
        linarith
    refine fun j => ⟨hgt j, ?_⟩
    have h := key (Pj j) (by linarith [hgt j])
    rw [← hPs] at h
    have hx := hgt j
    have : (Pj j - P) ^ 2 / (2 * (Pj j - 1)) < Pj j - P := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hrec : ∀ j, Pj (j + 1) - P = (Pj j - P) ^ 2 / (2 * (Pj j - 1)) := fun j => by
    rw [hPs]; exact key _ (by linarith [(hinv j).1])
  have hK3 : |Pj 3 - P - 1.6e-12| < 0.05e-12 := by
    rw [hP3, abs_lt]; simp only [P]; constructor <;> norm_num <;> linarith [hs2.1, hs2.2]
  refine ⟨⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_⟩, by positivity, ?_, by simp [P]; ring,
    hK0, by rw [hK0]; norm_num, fun j => ⟨?_, hKs j⟩, hP0, hP1, hP2, hP3, by norm_num [abs_lt],
    by norm_num [abs_lt], by norm_num [abs_lt], ?_, ?_, ?_, hK3, ⟨1 / 2, fun j => ?_⟩, ?_, hinv⟩
  · ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, P]
    linear_combination (-1 : ℝ) * hsq
  · rw [abs_lt]; simp only [P]; constructor <;> norm_num <;> linarith [hs2.1, hs2.2]
  · have hd : -1 - Kj j ≠ 0 := by
      cases j with
      | zero => rw [hK0]; norm_num
      | succ j => rw [hKs j]; linarith [(hinv j).1]
    change 2 * (1 + Kj j) * ((1 + Kj j ^ 2) / (2 * (-1 - Kj j))) = _
    field_simp
    ring
  · rw [hP0, abs_lt]; simp only [P]; constructor <;> norm_num <;> linarith [hs2.1, hs2.2]
  · rw [hP1, abs_lt]; simp only [P]; constructor <;> norm_num <;> linarith [hs2.1, hs2.2]
  · rw [hP2, abs_lt]; simp only [P]; constructor <;> norm_num <;> linarith [hs2.1, hs2.2]
  · rw [hrec j]
    have hx := (hinv j).1
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg (Pj j - P)]
  · rw [abs_lt] at hK3 ⊢; constructor <;> linarith [hK3.1, hK3.2]

end LinearSystemsBook.Ch22

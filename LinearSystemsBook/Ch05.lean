/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 5 (Linear System Models)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. No standing assumptions.

Conventions (DICTIONARY.md):
- a continuous-time state-space model `ẋ = A(t)x + B(t)u` is `IsCTSolution A B u x`:
  signals are functions on all of `ℝ`, the equation holds at every `t` with a two-sided
  derivative; an LTI model has constant matrices `fun _ => A`; the output equation
  `y(t) = C(t)x(t) + D(t)u(t)` is written out (`conv-ss-model`);
- a discrete-time model is `IsDTSolution A B u x`, `t ∈ ℕ`; for constant matrices it is
  the approved `dtState`;
- an I/O model is `IsIOSolution α β₀ u y`: `y` is `n` times differentiable;
- a nonlinear model `ẋ = f(x, u)` has `f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)` (curried);
  "continuously differentiable" is `ContDiff ℝ 1` of the uncurried map on `ℝⁿ × ℝᵐ`
  (`conv-nonlinear-model`); equilibria, trajectories and the Jacobians `∂f/∂x`, `∂f/∂u` are
  `IsEquilibrium`, `IsTrajectory`, `jacX`, `jacU`;
- Euclidean norms are square roots of dot products, `√(v ⬝ᵥ v)` (approved `conv-euclid-sq`),
  never `‖·‖` on `Fin n → ℝ`;
- a scalar signal entering a vector slot is `fun t _ => u t` (`Fin 1`); a physical model with
  named state components is related to the vector model by an `↔` over all signals;
- numerical values with `≈` are stated with an explicit tolerance.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch05

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 5.1 State-space models -/

/-- `l05:def:ctss` A continuous-time linear state-space model: `x` solves
`ẋ(t) = A(t)x(t) + B(t)u(t)` and the output is `y(t) = C(t)x(t) + D(t)u(t)`; the model is LTI
when the four matrices do not depend on `t`, i.e. they are constant functions.
DECISION: signals are functions on all of `ℝ`; the state equation holds at every real `t` with a
two-sided derivative (`IsCTSolution`). DECISION: the order `n` and the dimensions `m`,
`p` are the index types `Fin n`, `Fin m`, `Fin p` (SISO is `m = p = 1`). -/
theorem ctss_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ) :
    ((IsCTSolution A B u x ∧ ∀ t, y t = C t *ᵥ x t + D t *ᵥ u t) ↔
      (∀ t, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t) ∧
        ∀ t, y t = C t *ᵥ x t + D t *ᵥ u t) ∧
    ((∀ s t, A s = A t ∧ B s = B t ∧ C s = C t ∧ D s = D t) ↔
      ∃ A₀ B₀ C₀ D₀, A = (fun _ => A₀) ∧ B = (fun _ => B₀) ∧ C = (fun _ => C₀) ∧
        D = (fun _ => D₀)) :=
  LinearSystems.ctss_spec A B C D u x y

/-- Helper (no book label, l05:ex:acc): a curve in `ℝ²` given by two scalar signals has a
derivative iff each component does. -/
lemma ch05b_hasDerivAt_vec2 {a b : ℝ → ℝ} {v : Fin 2 → ℝ} {t : ℝ} :
    HasDerivAt (fun s => ![a s, b s]) v t ↔ HasDerivAt a (v 0) t ∧ HasDerivAt b (v 1) t := by
  rw [hasDerivAt_pi]
  simp [Fin.forall_fin_two]

/-- Helper (no book label, l05:ex:acc): two scalar ODEs `ȧ = F`, `ḃ = G` are the vector ODE
`d/dt (a, b) = V` when `V` has components `F`, `G`. -/
lemma ch05b_ct2_iff {a b F G : ℝ → ℝ} {V : ℝ → Fin 2 → ℝ} (h0 : ∀ t, V t 0 = F t)
    (h1 : ∀ t, V t 1 = G t) :
    ((∀ t, HasDerivAt a (F t) t) ∧ ∀ t, HasDerivAt b (G t) t) ↔
      ∀ t, HasDerivAt (fun s => ![a s, b s]) (V t) t := by
  simp only [ch05b_hasDerivAt_vec2, h0, h1, forall_and]

/-- `l05:ex:acc` Adaptive cruise control: `ḋ = v_ℓ - v`, `Mv̇ = -cv + u` is the MIMO LTI model
`ẋ = [0 -1; 0 -c/M] x + [0 1; 1/M 0] (u, v_ℓ)ᵀ`, `y = I x`, `x = (d, v)ᵀ`, `n = m = p = 2`;
for `M = 1500`, `c = 150`, `c/M = 0.1`.
DECISION: `M > 0` (a mass); `Mv̇ = -cv + u` is `v̇ = (-cv + u)/M`. -/
theorem acc_example :
    ∀ M c : ℝ, 0 < M →
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 0, -c / M]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1 / M, 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    (∀ d v vl u : ℝ → ℝ,
      ((∀ t, HasDerivAt d (vl t - v t) t) ∧ ∀ t, HasDerivAt v ((-c * v t + u t) / M) t) ↔
        IsCTSolution (fun _ => A) (fun _ => B) (fun t => ![u t, vl t])
          (fun t => ![d t, v t])) ∧
    (∀ d v : ℝ, C *ᵥ ![d, v] = ![d, v]) ∧
    (M = 1500 → c = 150 → c / M = 0.1) := by
  intro M c hM A B C
  refine ⟨fun d v vl u => ch05b_ct2_iff (fun t => ?_) (fun t => ?_), fun d v => ?_,
    fun h1 h2 => ?_⟩
  · simp [A, B]; ring
  · simp [A, B]; field_simp
  · ext i; fin_cases i <;> simp [C]
  · subst h1 h2; norm_num

/-- Helper (no book label, l05:ex:battery): a solution of the scalar linear ODE `ẏ = a y` is
`y(t) = e^{at} y(0)`. -/
lemma ch05b_scalar_ode {y : ℝ → ℝ} {a : ℝ} (hy : ∀ t, HasDerivAt y (a * y t) t) (t : ℝ) :
    y t = Real.exp (a * t) * y 0 := by
  have hg : ∀ s, HasDerivAt (fun s => Real.exp (-a * s) * y s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).exp
    refine (h1.mul (hy s)).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Real.exp_add]
  simp

/-- `l05:ex:battery` Lithium-ion cell: `ṡ = -I/Q`, `v̇₁ = -v₁/(R₁C₁) + I/C₁` is
`ẋ = [0 0; 0 -1/(R₁C₁)] x + [-1/Q; 1/C₁] I`, `x = (s, v₁)ᵀ`; with `V_oc(s) = a₀ + a₁s` the output
`y = V_oc(s) - v₁ - R_s I` satisfies `y - a₀ = [a₁ -1] x - R_s I`, so `D = -R_s ≠ 0`. With no
current `s` stays where it is and `v₁` relaxes with time constant `R₁C₁`. For `Q = 3600`,
`R₁ = 0.02`, `C₁ = 1000`, `R_s = 0.01`, `a₁ = 0.7`: `A = [0 0; 0 -0.05]`, `B = [-1/3600; 0.001]`,
`C = [0.7 -1]`, `D = -0.01`, `R₁C₁ = 20`.
DECISION: the parameters are positive (physical capacity, resistances, capacitance).
DECISION: "`V_oc(s) ≈ a₀ + a₁s`" is taken as the exact hypothesis `V_oc(s) = a₀ + a₁s` at the
current `s`. DECISION: "relaxes with time constant `R₁C₁`" is `v₁(t) = e^{-t/(R₁C₁)} v₁(0)`
under zero current. -/
theorem battery_example :
    ∀ Q R₁ C₁ Rs a₀ a₁ : ℝ, 0 < Q → 0 < R₁ → 0 < C₁ → 0 < Rs →
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, -(1 / (R₁ * C₁))]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![-(1 / Q); 1 / C₁]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![a₁, -1]
    let D : Matrix (Fin 1) (Fin 1) ℝ := !![-Rs]
    (∀ s v₁ I : ℝ → ℝ,
      ((∀ t, HasDerivAt s (-(1 / Q) * I t) t) ∧
        ∀ t, HasDerivAt v₁ (-(1 / (R₁ * C₁)) * v₁ t + 1 / C₁ * I t) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => I t) (fun t => ![s t, v₁ t])) ∧
    (∀ (Voc : ℝ → ℝ) (s v₁ I : ℝ), Voc s = a₀ + a₁ * s →
      Voc s - v₁ - Rs * I - a₀ = (C *ᵥ ![s, v₁] + D *ᵥ ![I]) 0) ∧
    D 0 0 = -Rs ∧ D 0 0 ≠ 0 ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsCTSolution (fun _ => A) (fun _ => B) (fun _ _ => 0) x →
      ∀ t, x t 0 = x 0 0 ∧ x t 1 = Real.exp (-t / (R₁ * C₁)) * x 0 1) ∧
    (Q = 3600 → R₁ = 0.02 → C₁ = 1000 → Rs = 0.01 → a₁ = 0.7 →
      A = !![0, 0; 0, -0.05] ∧ B = !![-(1 / 3600); 0.001] ∧ C = !![0.7, -1] ∧
        D = !![-0.01] ∧ R₁ * C₁ = 20) := by
  intro Q R₁ C₁ Rs a₀ a₁ hQ hR hC hRs A B C D
  refine ⟨fun s v₁ I => ch05b_ct2_iff (fun t => ?_) (fun t => ?_), fun Voc s v₁ I hV => ?_,
    by simp [D], by simpa [D] using hRs.ne', fun x hx t => ?_, fun h1 h2 h3 h4 h5 => ?_⟩
  · simp [A, B, dotProduct]
  · simp [A, B, dotProduct]; ring
  · simp [C, D, hV]; ring
  · have hc : ∀ i, ∀ t, HasDerivAt (fun s => x s i) ((A *ᵥ x t + B *ᵥ fun _ => 0) i) t :=
      fun i t => hasDerivAt_pi.mp (hx t) i
    refine ⟨?_, ?_⟩
    · have h0 : ∀ t, HasDerivAt (fun s => x s 0) (0 * x t 0) t := fun t => by
        convert hc 0 t using 1; simp [A, mulVec, dotProduct]
      simpa using ch05b_scalar_ode h0 t
    · have h1 : ∀ t, HasDerivAt (fun s => x s 1) (-(1 / (R₁ * C₁)) * x t 1) t := fun t => by
        convert hc 1 t using 1; simp [A, mulVec, dotProduct]
      rw [ch05b_scalar_ode h1 t]
      congr 2
      ring
  · subst h1 h2 h3 h4 h5
    refine ⟨?_, ?_, rfl, rfl, by norm_num⟩
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B]

/-- `l05:ex:thermal` Two server racks: the energy balances
`C₁Ṫ₁ = P₁ - T₁/R₁ - (T₁ - T₂)/R₁₂`, `C₂Ṫ₂ = P₂ - T₂/R₂ - (T₂ - T₁)/R₁₂` are a linear model in
`x = (T₁, T₂)ᵀ`, `u = (P₁, P₂)ᵀ`; for `C₁ = C₂ = 2`, `R₁ = R₂ = 1`, `R₁₂ = 1/2` it is
`ẋ = [-3/2 1; 1 -3/2] x + [1/2 0; 0 1/2] u`, `A` is symmetric, and `y = T₁` is `C = [1 0]`.
DECISION: positive capacitances and resistances; `CᵢṪᵢ = …` is `Ṫᵢ = (…)/Cᵢ`. DECISION: "is a
linear model" is: there are constant `A`, `B` with the same solutions. -/
theorem thermal_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3 / 2, 1; 1, -3 / 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    (∀ C₁ C₂ R₁ R₂ R₁₂ : ℝ, 0 < C₁ → 0 < C₂ → 0 < R₁ → 0 < R₂ → 0 < R₁₂ →
      ∃ A' B' : Matrix (Fin 2) (Fin 2) ℝ, ∀ T₁ T₂ P₁ P₂ : ℝ → ℝ,
        ((∀ t, HasDerivAt T₁ ((P₁ t - T₁ t / R₁ - (T₁ t - T₂ t) / R₁₂) / C₁) t) ∧
          ∀ t, HasDerivAt T₂ ((P₂ t - T₂ t / R₂ - (T₂ t - T₁ t) / R₁₂) / C₂) t) ↔
        IsCTSolution (fun _ => A') (fun _ => B') (fun t => ![P₁ t, P₂ t])
          (fun t => ![T₁ t, T₂ t])) ∧
    (∀ T₁ T₂ P₁ P₂ : ℝ → ℝ,
      ((∀ t, HasDerivAt T₁ ((P₁ t - T₁ t / 1 - (T₁ t - T₂ t) / (1 / 2)) / 2) t) ∧
        ∀ t, HasDerivAt T₂ ((P₂ t - T₂ t / 1 - (T₂ t - T₁ t) / (1 / 2)) / 2) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => ![P₁ t, P₂ t])
        (fun t => ![T₁ t, T₂ t])) ∧
    Aᵀ = A ∧ (∀ T₁ T₂ : ℝ, (C *ᵥ ![T₁, T₂]) 0 = T₁) := by
  intro A B C
  refine ⟨fun C₁ C₂ R₁ R₂ R₁₂ h1 h2 h3 h4 h5 =>
      ⟨!![-(1 / R₁ + 1 / R₁₂) / C₁, 1 / (R₁₂ * C₁); 1 / (R₁₂ * C₂), -(1 / R₂ + 1 / R₁₂) / C₂],
        !![1 / C₁, 0; 0, 1 / C₂],
        fun T₁ T₂ P₁ P₂ => ch05b_ct2_iff (fun t => ?_) (fun t => ?_)⟩,
    fun T₁ T₂ P₁ P₂ => ch05b_ct2_iff (fun t => ?_) (fun t => ?_), ?_, fun T₁ T₂ => ?_⟩
  · simp; field_simp; ring
  · simp; field_simp; ring
  · simp [A, B]; ring
  · simp [A, B]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · simp [C]

/-- `l05:ex:pk` Two-compartment pharmacokinetics: `ẋ₁ = -(k₁₀ + k₁₂)x₁ + k₂₁x₂ + u`,
`ẋ₂ = k₁₂x₁ - k₂₁x₂`, `y = x₁/V₁` is SISO LTI with `A = [-(k₁₀+k₁₂) k₂₁; k₁₂ -k₂₁]`,
`B = [1; 0]`, `C = [1/V₁ 0]`, `D = 0`; the columns of `A` sum to `-k₁₀` and `0`; for
`k₁₀ = 0.1`, `k₁₂ = 0.3`, `k₂₁ = 0.2`, `A = [-0.4 0.2; 0.3 -0.2]`.
DECISION: `V₁ > 0` (a volume); the rates are arbitrary reals. -/
theorem pk_example :
    ∀ k₁₀ k₁₂ k₂₁ V₁ : ℝ, 0 < V₁ →
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-(k₁₀ + k₁₂), k₂₁; k₁₂, -k₂₁]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1 / V₁, 0]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    (∀ x₁ x₂ u : ℝ → ℝ,
      ((∀ t, HasDerivAt x₁ (-(k₁₀ + k₁₂) * x₁ t + k₂₁ * x₂ t + u t) t) ∧
        ∀ t, HasDerivAt x₂ (k₁₂ * x₁ t - k₂₁ * x₂ t) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => u t) (fun t => ![x₁ t, x₂ t])) ∧
    (∀ x₁ x₂ u : ℝ, x₁ / V₁ = (C *ᵥ ![x₁, x₂] + D *ᵥ ![u]) 0) ∧
    ∑ i, A i 0 = -k₁₀ ∧ ∑ i, A i 1 = 0 ∧
    (k₁₀ = 0.1 → k₁₂ = 0.3 → k₂₁ = 0.2 → A = !![-0.4, 0.2; 0.3, -0.2]) := by
  intro k₁₀ k₁₂ k₂₁ V₁ hV A B C D
  refine ⟨fun x₁ x₂ u => ch05b_ct2_iff (fun t => ?_) (fun t => ?_), fun x₁ x₂ u => ?_, ?_, ?_,
    fun h1 h2 h3 => ?_⟩
  · simp [A, B, dotProduct]; ring
  · simp [A, B, dotProduct]; ring
  · simp [C, D]; ring
  · simp [A, Fin.sum_univ_two]
  · simp [A, Fin.sum_univ_two]
  · subst h1 h2 h3
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]

/-- `l05:ex:consensus` Three drones: the neighbor-averaging rule is `ẋ = -Lx + Bu` with the
Laplacian `L = [1 -1 0; -1 2 -1; 0 -1 1]`, `B = (1, 0, 0)ᵀ`. The rows of `L` sum to zero, so
`L𝟏 = 0` and every common position `c𝟏` is an equilibrium of the zero-input dynamics; the columns
sum to zero, so `𝟏ᵀẋ = -𝟏ᵀLx = 0` when `u = 0`: the sum of the positions is conserved, and a
rendezvous `x(t) = c𝟏` can only happen at the average `c = 𝟏ᵀx(0)/3`.
DECISION: "equilibrium of the zero-input dynamics" is `IsEquilibrium` of `f(x, u) = -Lx + Bu`
at `(c𝟏, 0)`. -/
theorem consensus_example :
    let L : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; -1, 2, -1; 0, -1, 1]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    let one : Fin 3 → ℝ := fun _ => 1
    (∀ (x : ℝ → Fin 3 → ℝ) (u : ℝ → ℝ),
      ((∀ t, HasDerivAt (fun s => x s 0) ((x t 1 - x t 0) + u t) t) ∧
        (∀ t, HasDerivAt (fun s => x s 1) ((x t 0 - x t 1) + (x t 2 - x t 1)) t) ∧
        ∀ t, HasDerivAt (fun s => x s 2) (x t 1 - x t 2) t) ↔
      IsCTSolution (fun _ => -L) (fun _ => B) (fun t _ => u t) x) ∧
    (∀ i, ∑ j, L i j = 0) ∧ L *ᵥ one = 0 ∧
    (∀ c : ℝ, IsEquilibrium (fun (x : Fin 3 → ℝ) (v : Fin 1 → ℝ) => -L *ᵥ x + B *ᵥ v)
      (fun _ => c) 0) ∧
    (∀ j, ∑ i, L i j = 0) ∧
    ∀ x : ℝ → Fin 3 → ℝ, IsCTSolution (fun _ => -L) (fun _ => B) (fun _ _ => 0) x →
      (∀ t, one ⬝ᵥ (-L *ᵥ x t) = 0) ∧ (∀ t, HasDerivAt (fun s => one ⬝ᵥ x s) 0 t) ∧
      (∀ t, one ⬝ᵥ x t = one ⬝ᵥ x 0) ∧
      ∀ (t c : ℝ), x t = (fun _ => c) → c = one ⬝ᵥ x 0 / 3 := by
  intro L B one
  have hL : ∀ z : Fin 3 → ℝ, -L *ᵥ z = ![z 1 - z 0, (z 0 - z 1) + (z 2 - z 1), z 1 - z 2] := by
    intro z; ext i; fin_cases i <;> simp [L, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hB : ∀ w : Fin 1 → ℝ, B *ᵥ w = ![w 0, 0, 0] := by
    intro w; ext i; fin_cases i <;> simp [B, mulVec, dotProduct]
  have hsum : ∀ z : Fin 3 → ℝ, one ⬝ᵥ z = z 0 + z 1 + z 2 := by
    intro z; simp [one, dotProduct, Fin.sum_univ_three]
  refine ⟨fun x u => ?_, fun i => ?_, ?_, fun c => ?_, fun j => ?_, fun x hx => ?_⟩
  · simp only [IsCTSolution, hasDerivAt_pi (φ := x), Fin.forall_fin_succ, IsEmpty.forall_iff,
      and_true, hL, hB, forall_and]
    simp
  · fin_cases i <;> simp [L, Fin.sum_univ_three]
    norm_num
  · ext i; fin_cases i <;> simp [L, one, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · change -L *ᵥ (fun _ => c) + B *ᵥ 0 = 0
    rw [hL]; ext i; fin_cases i <;> simp
  · fin_cases j <;> simp [L, Fin.sum_univ_three]
    norm_num
  · have hzero : ∀ t, one ⬝ᵥ (-L *ᵥ x t) = 0 := fun t => by rw [hL, hsum]; simp; ring
    have hd : ∀ t, HasDerivAt (fun s => one ⬝ᵥ x s) 0 t := by
      intro t
      have hc : ∀ i, HasDerivAt (fun s => x s i) ((-L *ᵥ x t + B *ᵥ fun _ => 0) i) t :=
        fun i => hasDerivAt_pi.mp (hx t) i
      have hfun : (fun s => one ⬝ᵥ x s) = fun s => x s 0 + x s 1 + x s 2 :=
        funext fun s => hsum _
      rw [hfun]
      refine (((hc 0).add (hc 1)).add (hc 2)).congr_deriv ?_
      rw [← hsum, hB, dotProduct_add, hzero]
      simp [hsum]
    have hconst : ∀ t, one ⬝ᵥ x t = one ⬝ᵥ x 0 := fun t =>
      is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    refine ⟨hzero, hd, hconst, fun t c hc => ?_⟩
    have := hconst t
    rw [hc, hsum] at this
    linarith

/-- Helper (no book label, l05:ex:execution): three scalar recursions `a(t+1) = F t`,
`b(t+1) = G t`, `c(t+1) = H t` are the vector recursion `(a, b, c)(t+1) = V t` when `V` has
components `F`, `G`, `H`. -/
lemma ch05b_dt3_iff {a b c F G H : ℕ → ℝ} {V : ℕ → Fin 3 → ℝ} (h0 : ∀ t, V t 0 = F t)
    (h1 : ∀ t, V t 1 = G t) (h2 : ∀ t, V t 2 = H t) :
    ((∀ t, a (t + 1) = F t) ∧ (∀ t, b (t + 1) = G t) ∧ ∀ t, c (t + 1) = H t) ↔
      ∀ t, ![a (t + 1), b (t + 1), c (t + 1)] = V t := by
  constructor
  · rintro ⟨ha, hb, hc⟩ t
    ext i; fin_cases i
    · simp [h0, ha]
    · simp [h1, hb]
    · simp [h2, hc]
  · intro h
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · simpa [h0] using congrFun (h t) 0
    · simpa [h1] using congrFun (h t) 1
    · simpa [h2] using congrFun (h t) 2

/-- `l05:ex:execution` Optimal execution: `q(t+1) = q(t) - v(t)`, `p(t+1) = p(t) - γv(t)`,
`h(t+1) = ρh(t) - κv(t)`, `y(t) = p(t) + h(t) - ηv(t)` is the discrete-time SISO LTI model
`A = diag(1, 1, ρ)`, `B = (-1, -γ, -κ)ᵀ`, `C = [0 1 1]`, `D = -η ≠ 0`.
DECISION: `η > 0` (a spread cost) is assumed, so that `D = -η ≠ 0`: the
parameters satisfy `0 < ρ < 1` and `γ, κ, η > 0`. -/
theorem execution_example :
    ∀ ρ γ κ η : ℝ, 0 < ρ → ρ < 1 → 0 < γ → 0 < κ → 0 < η →
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, ρ]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![-1; -γ; -κ]
    let C : Matrix (Fin 1) (Fin 3) ℝ := !![0, 1, 1]
    let D : Matrix (Fin 1) (Fin 1) ℝ := !![-η]
    (∀ q p h v : ℕ → ℝ,
      ((∀ t, q (t + 1) = q t - v t) ∧ (∀ t, p (t + 1) = p t - γ * v t) ∧
          ∀ t, h (t + 1) = ρ * h t - κ * v t) ↔
        IsDTSolution (fun _ => A) (fun _ => B) (fun t _ => v t) (fun t => ![q t, p t, h t])) ∧
    (∀ q p h v : ℝ, p + h - η * v = (C *ᵥ ![q, p, h] + D *ᵥ ![v]) 0) ∧
    D 0 0 = -η ∧ D 0 0 ≠ 0 := by
  intro ρ γ κ η hρ hρ1 hγ hκ hη A B C D
  refine ⟨fun q p h v => ?_, fun q p h v => ?_, by simp [D], by simpa [D] using hη.ne'⟩
  · refine ch05b_dt3_iff (fun t => ?_) (fun t => ?_) (fun t => ?_)
    · simp [A, B, dotProduct]; ring
    · simp [A, B, dotProduct]; ring
    · simp [A, B, dotProduct]; ring
  · simp [C, D]; ring

/-! ### 5.2 Input–output models -/

/-- `l05:def:io` An I/O model of order `n`:
`y⁽ⁿ⁾ + α_{n-1}y⁽ⁿ⁻¹⁾ + ⋯ + α₁ẏ + α₀y = β₀u` with constant real coefficients.
DECISION: `y` is `n` times differentiable on `ℝ` and the equation holds at every real `t`
(`IsIOSolution`); `α = (α₀, …, α_{n-1})` is `Fin n → ℝ`. -/
theorem io_spec (α : Fin n → ℝ) (β₀ : ℝ) (u y : ℝ → ℝ) :
    IsIOSolution α β₀ u y ↔
      (∀ k < n, Differentiable ℝ (iteratedDeriv k y)) ∧
        ∀ t, iteratedDeriv n y t + ∑ i : Fin n, α i * iteratedDeriv i y t = β₀ * u t :=
  LinearSystems.io_spec α β₀ u y

/-- `l05:thm:companion` If `y` satisfies the I/O model, then `xₖ = y⁽ᵏ⁻¹⁾` (`k = 1, …, n`)
satisfies `ẋ = A_c x + B_c u`, `y = C_c x` (`D_c = 0`) with the companion matrix `A_c`,
`B_c = (0, …, 0, β₀)ᵀ`, `C_c = (1, 0, …, 0)`. Conversely, if `x` satisfies this state-space model
then `y = x₁` satisfies the I/O model.
DECISION: `n ≥ 1` (so that `x₁` exists; implicit in `x₁ = y, …, xₙ = y⁽ⁿ⁻¹⁾`). DECISION: `A_c`,
`B_c` are the approved `ccfA α`,
`ccfB β₀`; `C_c = (1, 0, …, 0)` is the approved `ocfC` (same matrix). Indices are 0-based:
`x k = y⁽ᵏ⁾` for `k : Fin n`. -/
theorem companion (hn : 0 < n) (α : Fin n → ℝ) (β₀ : ℝ) (u : ℝ → ℝ) :
    (∀ y : ℝ → ℝ, IsIOSolution α β₀ u y →
      IsCTSolution (fun _ => ccfA α) (fun _ => ccfB β₀) (fun t _ => u t)
        (fun t (k : Fin n) => iteratedDeriv k y t) ∧
      ∀ t, (fun _ : Fin 1 => y t) =
        ocfC *ᵥ (fun k : Fin n => iteratedDeriv k y t) +
          (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ => u t)) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolution (fun _ => ccfA α) (fun _ => ccfB β₀) (fun t _ => u t) x →
      IsIOSolution α β₀ u (fun t => x t ⟨0, hn⟩) :=
  LinearSystems.companion hn α β₀ u

/-- `l05:ex:thermalio` The racks of `l05:ex:thermal` with `P₁ = 0`, `u = P₂`, `y = T₁`: every
solution has `T₂ = Ṫ₁ + (3/2)T₁`, `T̈₁ + (3/2)Ṫ₁ = Ṫ₂ = T₁ - (3/2)T₂ + u/2
= T₁ - (3/2)(Ṫ₁ + (3/2)T₁) + u/2`, i.e. `T̈₁ + 3Ṫ₁ + (5/4)T₁ = u/2` (`α₁ = 3`, `α₀ = 5/4`,
`β₀ = 1/2`), realized by `A_c = [0 1; -5/4 -3]`, `B_c = (0, 1/2)ᵀ`, `C_c = [1 0]`; `A_c ≠ A`;
`x_c = (T₁, Ṫ₁)ᵀ = (T₁, -(3/2)T₁ + T₂)ᵀ = Sx` with `S = [1 0; -3/2 1]`, and `SAS⁻¹ = A_c`,
`SB = B_c`, `CS⁻¹ = C_c` (with `S⁻¹ = [1 0; 3/2 1]`).
DECISION: `B` here is the column of the `l05:ex:thermal` input matrix for `u = P₂`. -/
theorem thermalio_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3 / 2, 1; 1, -3 / 2]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1 / 2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1 / 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -5 / 4, -3]
    let Bc : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1 / 2]
    let Cc : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -3 / 2, 1]
    (∀ T₁ T₂ u : ℝ → ℝ,
      IsCTSolution (fun _ => A) (fun _ => B₀) (fun t => ![0, u t]) (fun t => ![T₁ t, T₂ t]) →
      (∀ t, T₂ t = deriv T₁ t + 3 / 2 * T₁ t) ∧
      (∀ t, iteratedDeriv 2 T₁ t + 3 / 2 * deriv T₁ t = deriv T₂ t ∧
        deriv T₂ t = T₁ t - 3 / 2 * T₂ t + 1 / 2 * u t ∧
        T₁ t - 3 / 2 * T₂ t + 1 / 2 * u t =
          T₁ t - 3 / 2 * (deriv T₁ t + 3 / 2 * T₁ t) + 1 / 2 * u t) ∧
      IsIOSolution (![5 / 4, 3] : Fin 2 → ℝ) (1 / 2) u T₁ ∧
      ∀ t, ![T₁ t, deriv T₁ t] = ![T₁ t, -3 / 2 * T₁ t + T₂ t] ∧
        ![T₁ t, -3 / 2 * T₁ t + T₂ t] = S *ᵥ ![T₁ t, T₂ t]) ∧
    ccfA (![5 / 4, 3] : Fin 2 → ℝ) = Ac ∧ ccfB (1 / 2) = Bc ∧ ocfC = Cc ∧ Ac ≠ A ∧
    IsUnit S.det ∧ S⁻¹ = !![1, 0; 3 / 2, 1] ∧
    S * A * S⁻¹ = Ac ∧ S * B = Bc ∧ C * S⁻¹ = Cc := by
  intro A B₀ B C Ac Bc Cc S
  have hSi : S⁻¹ = !![1, 0; 3 / 2, 1] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S]
  refine ⟨fun T₁ T₂ u hx => ?_, ?_, ?_, ?_, ?_, ?_, hSi, ?_, ?_, ?_⟩
  · have hx' := fun t => ch05b_hasDerivAt_vec2.mp (hx t)
    have h1 : ∀ t, HasDerivAt T₁ (-3 / 2 * T₁ t + T₂ t) t := fun t => by
      convert (hx' t).1 using 1; simp [A, B₀]; ring
    have h2 : ∀ t, HasDerivAt T₂ (T₁ t - 3 / 2 * T₂ t + 1 / 2 * u t) t := fun t => by
      convert (hx' t).2 using 1; simp [A, B₀]; ring
    have d1 : deriv T₁ = fun t => -3 / 2 * T₁ t + T₂ t := funext fun t => (h1 t).deriv
    have d2 : ∀ t, deriv T₂ t = T₁ t - 3 / 2 * T₂ t + 1 / 2 * u t := fun t => (h2 t).deriv
    have dd : ∀ t, iteratedDeriv 2 T₁ t =
        -3 / 2 * (-3 / 2 * T₁ t + T₂ t) + (T₁ t - 3 / 2 * T₂ t + 1 / 2 * u t) := by
      intro t
      rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
      exact (((h1 t).const_mul (-3 / 2)).add (h2 t)).deriv
    refine ⟨fun t => ?_, fun t => ⟨?_, d2 t, by rw [d1]; ring⟩, ⟨?_, fun t => ?_⟩,
      fun t => ⟨?_, ?_⟩⟩
    · rw [d1]; ring
    · rw [dd, d1, d2]; ring
    · intro k hk
      interval_cases k
      · rw [iteratedDeriv_zero]; exact fun t => (h1 t).differentiableAt
      · rw [iteratedDeriv_one, d1]
        exact fun t =>
          (((h1 t).const_mul (-3 / 2)).add (hasDerivAt_pi.mp (hx t) 1)).differentiableAt
    · rw [dd]
      simp [Fin.sum_univ_two, d1]
      ring
    · rw [d1]
    · ext i; fin_cases i <;> simp [S]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [ccfA, Ac]
  · ext i j; fin_cases i <;> simp [ccfB, Bc]
  · ext i j; fin_cases j <;> simp [ocfC, Cc]
  · intro h
    have := congrFun (congrFun h 0) 0
    norm_num [Ac, A] at this
  · simp [S, Matrix.det_fin_two_of]
  · rw [hSi]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, A, Ac]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, B, Bc]
  · rw [hSi]; ext i j; fin_cases j <;> norm_num [C, Cc]

/-- `l05:ex:thermalio` (part: change of state) Any invertible change of variables `x ↦ Sx`
gives another state of the same LTI model, with matrices `(SAS⁻¹, SB, CS⁻¹, D)`: `Sx` solves
`ż = SAS⁻¹z + SBu` and the output is `y = CS⁻¹(Sx) + Du`.
DECISION: stated for the LTI model `(A, B, C, D)` of `l05:def:ctss`, `S` with `det S ≠ 0`. -/
theorem change_of_state (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S.det) (u : ℝ → Fin m → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsCTSolution (fun _ => A) (fun _ => B) u x) :
    IsCTSolution (fun _ => S * A * S⁻¹) (fun _ => S * B) u (fun t => S *ᵥ x t) ∧
    ∀ t, C *ᵥ x t + D *ᵥ u t = (C * S⁻¹) *ᵥ (S *ᵥ x t) + D *ᵥ u t :=
  LinearSystems.change_of_state A B C D S hS u x hx

/-! ### 5.3 Discrete-time and time-varying models -/

/-- `l05:def:dtss` A discrete-time linear state-space model: `x(t+1) = A(t)x(t) + B(t)u(t)`,
`y(t) = C(t)x(t) + D(t)u(t)` for `t ∈ {0, 1, 2, …}`; LTI when the matrices are constant, and then
`x(t)` is the approved `dtState A B x(0) u t`.
DECISION: `t ∈ ℕ` (`IsDTSolution`); dimensions as in `l05:def:ctss`. -/
theorem dtss_spec (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℕ → Matrix (Fin p) (Fin n) ℝ) (D : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (y : ℕ → Fin p → ℝ) :
    ((IsDTSolution A B u x ∧ ∀ t, y t = C t *ᵥ x t + D t *ᵥ u t) ↔
      (∀ t, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) ∧ ∀ t, y t = C t *ᵥ x t + D t *ᵥ u t) ∧
    ((∀ s t, A s = A t ∧ B s = B t ∧ C s = C t ∧ D s = D t) ↔
      ∃ A₀ B₀ C₀ D₀, A = (fun _ => A₀) ∧ B = (fun _ => B₀) ∧ C = (fun _ => C₀) ∧
        D = (fun _ => D₀)) ∧
    ∀ (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ),
      IsDTSolution (fun _ => A₀) (fun _ => B₀) u x ↔ ∀ t, x t = dtState A₀ B₀ (x 0) u t :=
  LinearSystems.dtss_spec A B C D u x y

/-- `l05:ex:booster` A descending booster with mass `m₀ - μt`: `ḣ = v`, `v̇ = -g + F/(m₀ - μt)`
with `u = F - (m₀ - μt)g` is `ẋ = [0 1; 0 0]x + [0; 1/(m₀ - μt)]u`, an LTV model: `A` is
constant, `B(t)` grows as the booster gets lighter, and `B` is not constant.
DECISION: `m₀, μ > 0`; the model is stated pointwise at each `t` with positive mass
`m₀ - μt > 0` (positive mass); "grows" is strict monotonicity of
`1/(m₀ - μt)` on that time set. -/
theorem booster_example :
    ∀ m₀ μ g : ℝ, 0 < m₀ → 0 < μ →
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t => !![0; 1 / (m₀ - μ * t)]
    (∀ (h v F : ℝ → ℝ) (t : ℝ), 0 < m₀ - μ * t →
      ((HasDerivAt h (v t) t ∧ HasDerivAt v (-g + F t / (m₀ - μ * t)) t) ↔
        HasDerivAt (fun s => ![h s, v s])
          (A *ᵥ ![h t, v t] + B t *ᵥ ![F t - (m₀ - μ * t) * g]) t)) ∧
    StrictMonoOn (fun t => B t 1 0) {t | 0 < m₀ - μ * t} ∧
    ∃ s t, 0 < m₀ - μ * s ∧ 0 < m₀ - μ * t ∧ B s ≠ B t := by
  intro m₀ μ g hm hμ A B
  refine ⟨fun h v F t ht => ?_, ?_, ⟨0, m₀ / (2 * μ), ?_, ?_, ?_⟩⟩
  · rw [ch05b_hasDerivAt_vec2]
    have e0 : (A *ᵥ ![h t, v t] + B t *ᵥ ![F t - (m₀ - μ * t) * g]) 0 = v t := by simp [A, B]
    have e1 : (A *ᵥ ![h t, v t] + B t *ᵥ ![F t - (m₀ - μ * t) * g]) 1 =
        -g + F t / (m₀ - μ * t) := by
      simp [A, B]; field_simp; ring
    rw [e0, e1]
  · intro s hs t ht hst
    simp only [Set.mem_ofPred_eq] at hs ht
    simp only [B, of_apply, cons_val', cons_val_one, empty_val',
      cons_val_fin_one]
    apply one_div_lt_one_div_of_lt ht
    nlinarith
  · simpa using hm
  · field_simp; linarith
  · intro hB
    have := congrFun (congrFun hB 1) 0
    simp only [B, of_apply, cons_val', cons_val_one, empty_val',
      cons_val_fin_one, mul_zero, sub_zero] at this
    field_simp at this
    linarith

/-- Helper (no book label, l05:ex:gd): a symmetric matrix moves across the dot product. -/
theorem dotProduct_mulVec_symm_of_transpose_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQt : Qᵀ = Q) (x v :
    Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ x) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQt]

/-- Helper (no book label, l05:ex:gd): a real positive definite matrix is symmetric. -/
theorem transpose_eq_self_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) : Qᵀ = Q := by
  have h := hQ.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

/-- Helper (no book label, l05:ex:gd): a real positive definite quadratic form is nonnegative,
and zero only at `0`. -/
theorem quad_nonneg_and_eq_zero_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (z : Fin n
    → ℝ) :
    0 ≤ z ⬝ᵥ (Q *ᵥ z) ∧ (z ⬝ᵥ (Q *ᵥ z) ≤ 0 → z = 0) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have h := hQ.dotProduct_mulVec_pos hz
    rw [star_trivial] at h
    exact ⟨h.le, fun h' => absurd h' (not_le.2 h)⟩

/-- `l05:ex:gd` Gradient descent on `f(x) = ½xᵀQx - bᵀx`, `Q = Qᵀ > 0`: `∇f(x) = Qx - b`, the
unique minimizer is `x⋆ = Q⁻¹b`; `x(k+1) = x(k) - α∇f(x(k))` is `x(k+1) = (I - αQ)x(k) + αb`
(DT LTI, `A = I - αQ`, `B = αI`, `u ≡ b`); `x⋆ = (I - αQ)x⋆ + αb` exactly when `αQx⋆ = αb`;
the error `e = x - x⋆` obeys `e(k+1) = (I - αQ)e(k)`, `e(k) = (I - αQ)ᵏe(0)`; the algorithm
converges from every starting point iff `(I - αQ)ᵏ → 0`.
DECISION: `∇f(x) = Qx - b` is `fderiv f x v = (Qx - b) ⬝ v` for every `v`. DECISION: "the
equilibrium equation holds exactly when `αQx = αb`" is stated for every `z`. DECISION:
convergence is `Tendsto … atTop (𝓝 x⋆)` in the product topology (all norms agree). -/
theorem gd_quadratic (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (b : Fin n → ℝ) (α : ℝ)
    (hα : 0 < α) :
    let f : (Fin n → ℝ) → ℝ := fun x => 1 / 2 * (x ⬝ᵥ (Q *ᵥ x)) - b ⬝ᵥ x
    let xs : Fin n → ℝ := Q⁻¹ *ᵥ b
    let Agd : Matrix (Fin n) (Fin n) ℝ := 1 - α • Q
    let Bgd : Matrix (Fin n) (Fin n) ℝ := α • 1
    (Differentiable ℝ f ∧ ∀ x v, fderiv ℝ f x v = (Q *ᵥ x - b) ⬝ᵥ v) ∧
    IsUnit Q.det ∧ (∀ x, f xs ≤ f x) ∧ (∀ x, (∀ y, f x ≤ f y) → x = xs) ∧
    (∀ x : ℕ → Fin n → ℝ, (∀ k, x (k + 1) = x k - α • (Q *ᵥ x k - b)) ↔
      IsDTSolution (fun _ => Agd) (fun _ => Bgd) (fun _ => b) x) ∧
    (∀ z : Fin n → ℝ, z = Agd *ᵥ z + α • b ↔ α • (Q *ᵥ z) = α • b) ∧
    xs = Agd *ᵥ xs + α • b ∧
    (∀ x : ℕ → Fin n → ℝ, IsDTSolution (fun _ => Agd) (fun _ => Bgd) (fun _ => b) x →
      (∀ k, x (k + 1) - xs = Agd *ᵥ (x k - xs)) ∧ ∀ k, x k - xs = (Agd ^ k) *ᵥ (x 0 - xs)) ∧
    ((∀ x₀ : Fin n → ℝ, Tendsto (fun k => dtState Agd Bgd x₀ (fun _ => b) k) atTop (𝓝 xs)) ↔
      Tendsto (fun k : ℕ => Agd ^ k) atTop (𝓝 0)) := by
  intro f xs Agd Bgd
  -- `0 < α` is the book's step-size assumption; no part of the statement needs it.
  have _ := hα
  have hQt := transpose_eq_self_of_posDef hQ
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hQxs : Q *ᵥ xs = b := by
    simp only [xs, mulVec_mulVec, mul_nonsing_inv Q hdet, one_mulVec]
  have hdiff : Differentiable ℝ f := by
    simp only [f, dotProduct, mulVec]
    fun_prop
  -- `f x - f xs` is half the quadratic form of `x - xs`
  have hgap : ∀ x, f x - f xs = 1 / 2 * ((x - xs) ⬝ᵥ (Q *ᵥ (x - xs))) := by
    intro x
    have s1 : xs ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ xs) := by
      rw [dotProduct_mulVec_symm_of_transpose_eq hQt, dotProduct_comm]
    have s2 : (Q *ᵥ x) ⬝ᵥ xs = x ⬝ᵥ (Q *ᵥ xs) := (dotProduct_mulVec_symm_of_transpose_eq hQt x
        xs).symm
    have s3 : (Q *ᵥ xs) ⬝ᵥ x = x ⬝ᵥ (Q *ᵥ xs) := dotProduct_comm _ _
    have s4 : (Q *ᵥ xs) ⬝ᵥ xs = xs ⬝ᵥ (Q *ᵥ xs) := dotProduct_comm _ _
    simp only [f, ← hQxs, mulVec_sub, dotProduct_sub, sub_dotProduct]
    linarith
  have hstep : ∀ z, Agd *ᵥ z + Bgd *ᵥ b = z - α • (Q *ᵥ z - b) := by
    intro z
    simp only [Agd, Bgd, sub_mulVec, one_mulVec, smul_mulVec, smul_sub]
    abel
  have hBgd : Bgd *ᵥ b = α • b := by simp [Bgd, smul_mulVec]
  have hfixiff : ∀ z : Fin n → ℝ, z = Agd *ᵥ z + α • b ↔ α • (Q *ᵥ z) = α • b := by
    intro z
    conv_lhs => rw [← hBgd, hstep]
    rw [eq_comm, sub_eq_self, smul_sub, sub_eq_zero]
  have hfix : xs = Agd *ᵥ xs + α • b := (hfixiff xs).2 (by rw [hQxs])
  have herr : ∀ x : ℕ → Fin n → ℝ, IsDTSolution (fun _ => Agd) (fun _ => Bgd) (fun _ => b) x →
      (∀ k, x (k + 1) - xs = Agd *ᵥ (x k - xs)) ∧ ∀ k, x k - xs = (Agd ^ k) *ᵥ (x 0 - xs) := by
    intro x hx
    have h1 : ∀ k, x (k + 1) - xs = Agd *ᵥ (x k - xs) := by
      intro k
      rw [hx k, hBgd, mulVec_sub]
      nth_rw 1 [hfix]
      abel
    refine ⟨h1, fun k => ?_⟩
    induction k with
    | zero => simp
    | succ k ih => rw [h1 k, ih, mulVec_mulVec, pow_succ']
  refine ⟨⟨hdiff, fun x v => ?_⟩, hdet, fun x => ?_, fun x hx => ?_,
    fun x => forall_congr' fun k => ?_, hfixiff, hfix, herr, ?_⟩
  · -- the derivative along the line `s ↦ x + s • v`
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h1 := (hdiff x).hasFDerivAt.comp_hasDerivAt_of_eq _ hl (by simp)
    have hpoly : (f ∘ fun s : ℝ => x + s • v) = fun s =>
        f x + s * ((Q *ᵥ x - b) ⬝ᵥ v) + s ^ 2 * (1 / 2 * (v ⬝ᵥ (Q *ᵥ v))) := by
      funext s
      simp only [Function.comp_apply, f, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, sub_dotProduct,
        dotProduct_mulVec_symm_of_transpose_eq hQt x v, dotProduct_mulVec_symm_of_transpose_eq hQt v
            x]
      have t1 : (Q *ᵥ v) ⬝ᵥ x = (Q *ᵥ x) ⬝ᵥ v := by
        rw [← dotProduct_mulVec_symm_of_transpose_eq hQt, dotProduct_comm]
      rw [t1]
      ring
    have h2 := ((hasDerivAt_mul_const ((Q *ᵥ x - b) ⬝ᵥ v)).const_add (f x)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (1 / 2 * (v ⬝ᵥ (Q *ᵥ v))))
    rw [hpoly] at h1
    simpa using h1.unique h2
  · have := hgap x
    have := (quad_nonneg_and_eq_zero_of_posDef hQ (x - xs)).1
    linarith
  · have h1 := hgap x
    have h2 := hx xs
    have h3 := (quad_nonneg_and_eq_zero_of_posDef hQ (x - xs)).2 (by linarith)
    exact sub_eq_zero.1 h3
  · change _ ↔ x (k + 1) = Agd *ᵥ x k + Bgd *ᵥ b
    rw [hstep]
  · have hsol : ∀ x₀ k, dtState Agd Bgd x₀ (fun _ => b) k = xs + (Agd ^ k) *ᵥ (x₀ - xs) := by
      intro x₀ k
      have := (herr (dtState Agd Bgd x₀ (fun _ => b)) (fun _ => rfl)).2 k
      exact eq_add_of_sub_eq' this
    simp only [hsol]
    constructor
    · intro h
      have hcol : ∀ w, Tendsto (fun k : ℕ => (Agd ^ k) *ᵥ w) atTop (𝓝 0) := by
        intro w
        have := (h (xs + w)).sub_const xs
        simpa using this
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      have := tendsto_pi_nhds.1 (hcol (Pi.single j 1)) i
      simpa [mulVec_single_one] using this
    · intro h x₀
      have : Tendsto (fun k : ℕ => (Agd ^ k) *ᵥ (x₀ - xs)) atTop (𝓝 ((0 : Matrix _ _ ℝ) *ᵥ
          (x₀ - xs))) :=
        ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
      rw [zero_mulVec] at this
      simpa using this.const_add xs

/-- `l05:ex:gd` (part: numbers) For `Q = [3 1; 1 3]`, `b = (4, 8)ᵀ`, `α = 1/4`:
`Q⁻¹ = (1/8)[3 -1; -1 3]`, `x⋆ = (1/2, 5/2)ᵀ`, `I - αQ = [1/4 -1/4; -1/4 1/4]`; from `x(0) = 0`,
`x(1) = (1, 2)`, `x(2) = (3/4, 9/4)`, `x(3) = (5/8, 19/8)`, errors `e(0) = (-1/2, -5/2)`,
`e(1) = (1/2, -1/2)`, `e(2) = (1/4, -1/4)`, `e(3) = (1/8, -1/8)`; after the first step the error
lies along `(1, -1)ᵀ` and halves at every step. -/
theorem gd_example :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 3]
    let b : Fin 2 → ℝ := ![4, 8]
    let α : ℝ := 1 / 4
    let xs : Fin 2 → ℝ := ![1 / 2, 5 / 2]
    let x : ℕ → Fin 2 → ℝ := dtState (1 - α • Q) (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0
      (fun _ => b)
    let e : ℕ → Fin 2 → ℝ := fun k => x k - xs
    Q.PosDef ∧ Q⁻¹ = (1 / 8 : ℝ) • !![3, -1; -1, 3] ∧ Q⁻¹ *ᵥ b = xs ∧
    1 - α • Q = !![1 / 4, -1 / 4; -1 / 4, 1 / 4] ∧
    x 1 = ![1, 2] ∧ x 2 = ![3 / 4, 9 / 4] ∧ x 3 = ![5 / 8, 19 / 8] ∧
    e 0 = ![-1 / 2, -5 / 2] ∧ e 1 = ![1 / 2, -1 / 2] ∧ e 2 = ![1 / 4, -1 / 4] ∧
    e 3 = ![1 / 8, -1 / 8] ∧
    ∀ k, 1 ≤ k → e k = (1 / 2 : ℝ) ^ k • ![1, -1] ∧ e (k + 1) = (1 / 2 : ℝ) • e k := by
  intro Q b α xs x e
  have hA : 1 - α • Q = !![1 / 4, -1 / 4; -1 / 4, 1 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, α]
  have hQi : Q⁻¹ = (1 / 8 : ℝ) • !![3, -1; -1, 3] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q]
  have hstep : ∀ k, x (k + 1) = ![(x k 0 - x k 1) / 4 + 1, (x k 1 - x k 0) / 4 + 2] := by
    intro k
    change (1 - α • Q) *ᵥ x k + (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ b = _
    rw [hA]
    ext i; fin_cases i <;> simp [b, α, dotProduct] <;> ring
  have hclosed : ∀ k, 1 ≤ k → x k = xs + (1 / 2 : ℝ) ^ k • ![1, -1] := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hstep]
      ext i; fin_cases i <;> simp [x, xs, dtState] <;> norm_num
    | succ k hk ih =>
      rw [hstep, ih]
      ext i; fin_cases i <;> simp [xs, pow_succ] <;> ring
  have he : ∀ k, 1 ≤ k → e k = (1 / 2 : ℝ) ^ k • ![1, -1] := by
    intro k hk; simp only [e, hclosed k hk, add_sub_cancel_left]
  refine ⟨?_, hQi, ?_, hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk => ⟨he k hk, ?_⟩⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · have hv' : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        simp only [not_or, not_not] at h
        exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
      have hq : star v ⬝ᵥ (Q *ᵥ v) = 3 * v 0 ^ 2 + 2 * v 0 * v 1 + 3 * v 1 ^ 2 := by
        simp [Q, mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hq]
      rcases hv' with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v 0), sq_nonneg (v 0 + v 1)]
  · rw [hQi]; ext i; fin_cases i <;> norm_num [b, xs]
  · rw [hclosed 1 le_rfl]; ext i; fin_cases i <;> norm_num [xs]
  · rw [hclosed 2 (by norm_num)]; ext i; fin_cases i <;> norm_num [xs]
  · rw [hclosed 3 (by norm_num)]; ext i; fin_cases i <;> norm_num [xs]
  · ext i; fin_cases i <;> simp [e, x, xs, dtState] <;> norm_num
  · rw [he 1 le_rfl]; ext i; fin_cases i <;> norm_num
  · rw [he 2 (by norm_num)]; ext i; fin_cases i <;> norm_num
  · rw [he 3 (by norm_num)]; ext i; fin_cases i <;> norm_num
  · rw [he k hk, he (k + 1) (by omega), smul_smul, pow_succ, mul_comm]

/-- `l05:ex:heavyball` Heavy-ball method `x(k+1) = x(k) - α∇f(x(k)) + β(x(k) - x(k-1))` for the
quadratic `f` of `l05:ex:gd`: with `ξ(k) = (x(k), x(k-1)) ∈ ℝ²ⁿ` it is
`ξ(k+1) = A_hb ξ(k) + [αI; 0] b`, `A_hb = [(1+β)I - αQ  -βI; I  0]`, and the equilibrium is
`(x⋆, x⋆)`.
DECISION: `ℝ²ⁿ` is `Fin n ⊕ Fin n → ℝ` with block matrices `fromBlocks`/`fromRows`; the
recursion uses `x(k-1)`, so it is stated for `k ≥ 1`. DECISION: "the equilibrium" means the
unique fixed point of the affine map (stated as an `↔`); `α > 0`, `β` any real. -/
theorem heavyball (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (b : Fin n → ℝ) (α β : ℝ)
    (hα : 0 < α) :
    let Ahb : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks ((1 + β) • 1 - α • Q) (-β • 1) 1 0
    let Bhb : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.fromRows (α • 1) 0
    let ξ : (ℕ → Fin n → ℝ) → ℕ → Fin n ⊕ Fin n → ℝ := fun x k => Sum.elim (x k) (x (k - 1))
    let xs : Fin n → ℝ := Q⁻¹ *ᵥ b
    (∀ x : ℕ → Fin n → ℝ,
      (∀ k, 1 ≤ k → x (k + 1) = x k - α • (Q *ᵥ x k - b) + β • (x k - x (k - 1))) ↔
        ∀ k, 1 ≤ k → ξ x (k + 1) = Ahb *ᵥ ξ x k + Bhb *ᵥ b) ∧
    ∀ z : Fin n ⊕ Fin n → ℝ, z = Ahb *ᵥ z + Bhb *ᵥ b ↔ z = Sum.elim xs xs := by
  intro Ahb Bhb ξ xs
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have hmap : ∀ z w : Fin n → ℝ, Ahb *ᵥ Sum.elim z w + Bhb *ᵥ b =
      Sum.elim (z - α • (Q *ᵥ z - b) + β • (z - w)) z := by
    intro z w
    simp only [Ahb, Bhb, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, ← Sum.elim_add_add]
    congr 1
    · module
    · simp
  refine ⟨fun x => forall₂_congr fun k hk => ?_, fun z => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [ξ, hmap, Nat.add_sub_cancel, Sum.elim_eq_iff, and_true]
  · rw [← Sum.elim_comp_inl_inr z, hmap, Sum.elim_eq_iff, Sum.elim_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2, sub_self, smul_zero, add_zero, eq_comm, sub_eq_self, smul_eq_zero,
        sub_eq_zero] at h1
      have h3 : Q *ᵥ (z ∘ Sum.inl) = b := h1.resolve_left hα.ne'
      have h4 : z ∘ Sum.inl = xs := by
        simp only [xs, ← h3, mulVec_mulVec, nonsing_inv_mul Q hdet, one_mulVec]
      exact ⟨h4, h2.trans h4⟩
    · rintro ⟨h1, h2⟩
      have h3 : Q *ᵥ xs = b := by
        simp only [xs, mulVec_mulVec, mul_nonsing_inv Q hdet, one_mulVec]
      rw [h1, h2, h3]
      simp

/-- `l05:ex:pagerank` Three-page PageRank: `π(k+1) = Pπ(k)`, `P = [0 0 1; 1/2 0 0; 1/2 1 0]`,
a DT LTI system with `A = P`, `m = 0`. Its columns sum to one, `𝟏ᵀP = 𝟏ᵀ`, the total
probability `𝟏ᵀπ(k)` is conserved, and `1` is an eigenvalue of `Pᵀ`, hence of `P`. `π = Pπ`
gives `π₁ = π₃`, `π₂ = π₁/2`, the third equation `π₃ = π₁/2 + π₂` is then automatic, and with
`𝟏ᵀπ = 1` the stationary distribution is `π⋆ = (0.4, 0.2, 0.4)`; pages 1 and 3 have twice the
weight of page 2.
DECISION: `m = 0` is an input space `Fin 0`. -/
theorem pagerank_example :
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1 / 2, 0, 0; 1 / 2, 1, 0]
    let one : Fin 3 → ℝ := fun _ => 1
    let πs : Fin 3 → ℝ := ![0.4, 0.2, 0.4]
    (∀ j, ∑ i, P i j = 1) ∧ one ᵥ* P = one ∧
    (∀ π : ℕ → Fin 3 → ℝ,
      IsDTSolution (fun _ => P) (fun _ => (0 : Matrix (Fin 3) (Fin 0) ℝ)) (fun _ => 0) π →
        ∀ k, one ⬝ᵥ π k = one ⬝ᵥ π 0) ∧
    Pᵀ *ᵥ one = one ∧ (1 : ℂ) ∈ spectrum ℂ (toℂ Pᵀ) ∧ (1 : ℂ) ∈ spectrum ℂ (toℂ P) ∧
    (∀ π : Fin 3 → ℝ, P *ᵥ π = π ↔ π 0 = π 2 ∧ π 1 = 1 / 2 * π 0) ∧
    (∀ π : Fin 3 → ℝ, π 0 = π 2 → π 1 = 1 / 2 * π 0 → π 2 = 1 / 2 * π 0 + π 1) ∧
    (∀ π : Fin 3 → ℝ, (P *ᵥ π = π ∧ one ⬝ᵥ π = 1) ↔ π = πs) ∧
    πs 0 = 2 * πs 1 ∧ πs 2 = 2 * πs 1 := by
  intro P one πs
  have hP : ∀ v : Fin 3 → ℝ, P *ᵥ v = ![v 2, 1 / 2 * v 0, 1 / 2 * v 0 + v 1] := by
    intro v; ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_three]
  have hsum : ∀ z : Fin 3 → ℝ, one ⬝ᵥ z = z 0 + z 1 + z 2 := by
    intro z; simp [one, dotProduct, Fin.sum_univ_three]
  have key : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (1 - M).det = 0 → (1 : ℂ) ∈ spectrum ℂ M := by
    intro M h
    rw [spectrum.mem_iff, map_one, Matrix.isUnit_iff_isUnit_det, h]
    exact not_isUnit_zero
  have hfix : ∀ π : Fin 3 → ℝ, P *ᵥ π = π ↔ π 0 = π 2 ∧ π 1 = 1 / 2 * π 0 := by
    intro π
    rw [hP, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
    simp only [Fin.isValue, cons_val_zero, Fin.succ_zero_eq_one, cons_val_one,
      Fin.succ_one_eq_two, cons_val_two, tail_cons, head_cons, IsEmpty.forall_iff, and_true]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨h0, h1⟩; refine ⟨h0.symm, h1.symm, ?_⟩; linarith
  refine ⟨fun j => ?_, ?_, fun π hπ k => ?_, ?_, key _ ?_, key _ ?_, hfix, fun π h0 h1 => ?_,
    fun π => ?_, ?_, ?_⟩
  · fin_cases j <;> simp [P, Fin.sum_univ_three]
    norm_num
  · ext j; fin_cases j <;> simp [P, one, vecMul, dotProduct, Fin.sum_univ_three]
    norm_num
  · induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, hπ k]
      simp only [zero_mulVec, add_zero, hP, hsum]
      simp
      ring
  · ext i; fin_cases i <;> simp [P, one, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · rw [Matrix.det_fin_three]; simp [P, toℂ]; norm_num
  · rw [Matrix.det_fin_three]; simp [P, toℂ]; norm_num
  · linarith
  · rw [hfix, hsum]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      have a0 : π 0 = 0.4 := by linarith
      ext i; fin_cases i <;> simp [πs] <;> linarith
    · rintro rfl
      simp [πs]
      norm_num
  · simp [πs]
    norm_num
  · simp [πs]
    norm_num

/-! ### 5.4 Linearization -/

/-- `l05:def:equilibrium` `(x̄, ū)` is an equilibrium (operating point) of `ẋ = f(x, u)` if
`f(x̄, ū) = 0`; equivalently the constant input `u ≡ ū` keeps the state at `x ≡ x̄` for all time.
DECISION: "keeps the state at `x̄`" is "the constant pair `(x̄, ū)` is a trajectory"
(`IsTrajectory`); no uniqueness of solutions is claimed. "A solution" is the right reading of
"Equivalently". -/
theorem equilibrium_spec (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (xbar : Fin n → ℝ)
    (ubar : Fin m → ℝ) :
    (IsEquilibrium f xbar ubar ↔ f xbar ubar = 0) ∧
    (IsEquilibrium f xbar ubar ↔ IsTrajectory f (fun _ => xbar) (fun _ => ubar)) :=
  LinearSystems.equilibrium_spec f xbar ubar

/-- `l05:thm:linearization` Let `f` be continuously differentiable and `(x̄, ū)` an equilibrium;
`A = ∂f/∂x(x̄, ū)`, `B = ∂f/∂u(x̄, ū)` with `Aᵢⱼ = ∂fᵢ/∂xⱼ`, `Bᵢⱼ = ∂fᵢ/∂uⱼ`. Then the
deviations `x̂ = x - x̄`, `û = u - ū` of every solution satisfy `dx̂/dt = Ax̂ + Bû + r(x̂, û)`, and
`‖r(x̂, û)‖₂ / (‖x̂‖₂ + ‖û‖₂) → 0` as `(x̂, û) → 0`.
DECISION: `f` is curried; "continuously differentiable" is `ContDiff ℝ 1` of the uncurried map.
DECISION: the remainder is defined as `r(x̂, û) = f(x̄ + x̂, ū + û) - Ax̂ - Bû`; the Euclidean norm
is `√(v ⬝ᵥ v)`; the limit is over `(x̂, û) ≠ 0` (`𝓝[≠] 0`). DECISION: the partial derivatives
`∂fᵢ/∂xⱼ` are one-variable derivatives along `Function.update`. -/
theorem linearization (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (hf : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => f z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (heq : IsEquilibrium f xbar ubar) :
    let A := jacX f xbar ubar
    let B := jacU f xbar ubar
    let r : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ :=
      fun xh uh => f (xbar + xh) (ubar + uh) - A *ᵥ xh - B *ᵥ uh
    (∀ i j, A i j = deriv (fun s => f (Function.update xbar j s) ubar i) (xbar j)) ∧
    (∀ i j, B i j = deriv (fun s => f xbar (Function.update ubar j s) i) (ubar j)) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsTrajectory f x u →
      ∀ t, HasDerivAt (fun s => x s - xbar)
        (A *ᵥ (x t - xbar) + B *ᵥ (u t - ubar) + r (x t - xbar) (u t - ubar)) t) ∧
    Tendsto (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
        Real.sqrt (r z.1 z.2 ⬝ᵥ r z.1 z.2) /
          (Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2)))
      (𝓝[≠] 0) (𝓝 0) :=
  LinearSystems.linearization f hf xbar ubar heq

/-- `l05:thm:linearization` (part: output) If `y = h(x, u)` with `h` continuously
differentiable, the output deviation `ŷ = y - h(x̄, ū)` is approximated by `Cx̂ + Dû` with
`C = ∂h/∂x`, `D = ∂h/∂u` at `(x̄, ū)`, in the same sense as the state equation: the remainder
`h(x̄ + x̂, ū + û) - h(x̄, ū) - Cx̂ - Dû` is `o(‖x̂‖₂ + ‖û‖₂)`.
DECISION: "likewise approximated" is the same little-o limit as for `r`; the equilibrium
hypothesis is not needed for this part and is omitted. -/
theorem linearization_output (h : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hh : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) :
    let C := jacX h xbar ubar
    let D := jacU h xbar ubar
    let rh : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ :=
      fun xh uh => h (xbar + xh) (ubar + uh) - h xbar ubar - C *ᵥ xh - D *ᵥ uh
    (∀ i j, C i j = deriv (fun s => h (Function.update xbar j s) ubar i) (xbar j)) ∧
    (∀ i j, D i j = deriv (fun s => h xbar (Function.update ubar j s) i) (ubar j)) ∧
    Tendsto (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
        Real.sqrt (rh z.1 z.2 ⬝ᵥ rh z.1 z.2) /
          (Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2)))
      (𝓝[≠] 0) (𝓝 0) :=
  LinearSystems.linearization_output h hh xbar ubar

/-- Helper (no book label, l05:ex:quadrotor): for a `C¹` model the entries of `jacX` are the
one-variable partial derivatives (from `l05:thm:linearization (part: output)`). -/
lemma ch05b_jacX_apply (h : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hh : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (i : Fin p) (j : Fin n) :
    jacX h xbar ubar i j = deriv (fun s => h (Function.update xbar j s) ubar i) (xbar j) :=
  (LinearSystemsBook.Ch05.linearization_output h hh xbar ubar).1 i j

/-- Helper (no book label, l05:ex:quadrotor): for a `C¹` model the entries of `jacU` are the
one-variable partial derivatives (from `l05:thm:linearization (part: output)`). -/
lemma ch05b_jacU_apply (h : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hh : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (i : Fin p) (j : Fin m) :
    jacU h xbar ubar i j = deriv (fun s => h xbar (Function.update ubar j s) i) (ubar j) :=
  (LinearSystemsBook.Ch05.linearization_output h hh xbar ubar).2.1 i j

/-- `l05:ex:quadrotor` Planar quadrotor: `mq̈ = -F sin φ`, `mz̈ = F cos φ - mg`, `Jφ̈ = τ` is
`ẋ = f(x, u)`, `x = (q, z, φ, q̇, ż, φ̇)`, `u = (F, τ)`; hover (`φ̄ = 0`, zero velocities,
`τ̄ = 0`, `F̄ = mg`, any `(q̄, z̄)`) is an equilibrium with nonzero input, and the Jacobians there
are the displayed `A` (only nonzero lower entry `-g`) and `B` (`1/m`, `1/J`); the entries come
from `∂(-(F/m) sin φ)/∂φ = -(F/m) cos φ = -g`, `∂((F/m) cos φ)/∂φ = -(F/m) sin φ = 0`,
`∂((F/m) cos φ)/∂F = cos φ / m = 1/m` at hover.
DECISION: `m, J, g > 0`; `mq̈ = …` is `q̈ = …/m` with the velocities as separate signals. -/
theorem quadrotor_example :
    ∀ m J g : ℝ, 0 < m → 0 < J → 0 < g →
    let f : (Fin 6 → ℝ) → (Fin 2 → ℝ) → Fin 6 → ℝ := fun x u =>
      ![x 3, x 4, x 5, -(u 0 / m) * Real.sin (x 2), u 0 / m * Real.cos (x 2) - g, u 1 / J]
    let A : Matrix (Fin 6) (Fin 6) ℝ :=
      !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1;
        0, 0, -g, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0]
    let B : Matrix (Fin 6) (Fin 2) ℝ := !![0, 0; 0, 0; 0, 0; 0, 0; 1 / m, 0; 0, 1 / J]
    let ubar : Fin 2 → ℝ := ![m * g, 0]
    (∀ q z φ q' z' φ' F τ : ℝ → ℝ,
      ((∀ t, HasDerivAt q (q' t) t) ∧ (∀ t, HasDerivAt z (z' t) t) ∧
        (∀ t, HasDerivAt φ (φ' t) t) ∧
        (∀ t, HasDerivAt q' (-(F t) * Real.sin (φ t) / m) t) ∧
        (∀ t, HasDerivAt z' ((F t * Real.cos (φ t) - m * g) / m) t) ∧
        ∀ t, HasDerivAt φ' (τ t / J) t) ↔
      IsTrajectory f (fun t => ![q t, z t, φ t, q' t, z' t, φ' t]) (fun t => ![F t, τ t])) ∧
    (∀ qbar zbar : ℝ,
      IsEquilibrium f ![qbar, zbar, 0, 0, 0, 0] ubar ∧
      jacX f ![qbar, zbar, 0, 0, 0, 0] ubar = A ∧ jacU f ![qbar, zbar, 0, 0, 0, 0] ubar = B) ∧
    ubar ≠ 0 ∧
    (∀ F φ : ℝ, HasDerivAt (fun ψ => -(F / m) * Real.sin ψ) (-(F / m) * Real.cos φ) φ ∧
      HasDerivAt (fun ψ => F / m * Real.cos ψ) (-(F / m) * Real.sin φ) φ ∧
      HasDerivAt (fun G => G / m * Real.cos φ) (Real.cos φ / m) F) ∧
    -(m * g / m) * Real.cos 0 = -g ∧ -(m * g / m) * Real.sin 0 = 0 ∧
    Real.cos 0 / m = 1 / m := by
  intro m J g hm hJ hg f A B ubar
  have hf : ContDiff ℝ 1 (fun z : (Fin 6 → ℝ) × (Fin 2 → ℝ) => f z.1 z.2) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;>
      simp only [Fin.isValue, neg_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val,
        cons_val_one, cons_val_zero, f] <;> fun_prop
  refine ⟨fun q z φ q' z' φ' F τ => ?_, fun qbar zbar => ⟨?_, ?_, ?_⟩, ?_,
    fun F φ => ⟨?_, ?_, ?_⟩, by rw [Real.cos_zero]; field_simp, by simp, by simp⟩
  · simp only [IsTrajectory, hasDerivAt_pi, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      forall_and]
    have e1 : ∀ t, -(F t * Real.sin (φ t)) / m = -(F t / m * Real.sin (φ t)) := fun t => by
      ring
    have e2 : ∀ t, (F t * Real.cos (φ t) - m * g) / m = F t / m * Real.cos (φ t) - g :=
      fun t => by field_simp
    simp [f, e1, e2]
  · ext i; fin_cases i <;> simp [f, ubar]
    field_simp; ring
  · ext i j
    rw [ch05b_jacX_apply f hf]
    fin_cases i <;> fin_cases j <;> simp [f, A, ubar]
    field_simp
  · ext i j
    rw [ch05b_jacU_apply f hf]
    fin_cases i <;> fin_cases j <;> simp [f, B, ubar]
  · intro h
    exact (mul_pos hm hg).ne' (congrFun h 0)
  · simpa using ((Real.hasDerivAt_sin φ).const_mul (-(F / m)))
  · simpa using ((Real.hasDerivAt_cos φ).const_mul (F / m))
  · exact (((hasDerivAt_id F).div_const m).mul_const (Real.cos φ)).congr_deriv (by simp; ring)

/-- `l05:ex:sir` SIR with vaccination: `Ṡ = -βSI/N - u`, `İ = βSI/N - γI`, `y = I`. The
disease-free state `(N, 0)` with `ū = 0` is an equilibrium (as is every `(S̄, 0)`), with
Jacobians `A = [-βĪ/N  -βS̄/N; βĪ/N  βS̄/N - γ]` = `[0 -β; 0 β-γ]` at `(N, 0)`, `B = (-1, 0)ᵀ`,
`C = [0 1]`; the first column of `A` is zero. `dÎ/dt = (β - γ)Î` has solution
`Î(t) = e^{(β-γ)t}Î(0)`, which grows if `β > γ` and decays if `β < γ`; `R₀ = β/γ` and `R₀ = 1`
is the sign change of `β - γ`. For `β = 0.3`, `γ = 0.1`: `R₀ = 3`, `β - γ = 0.2`, and the case
count doubles every `ln 2/0.2 ≈ 3.47` days.
DECISION: `N, β, γ > 0`; "grows" is `|Î(t)| → ∞` when `Î(0) ≠ 0`, "decays" is `Î(t) → 0`;
"doubles every `T`" is `e^{0.2(t+T)} = 2e^{0.2t}` for all `t`; `≈ 3.47` is `|T - 3.47| < 0.005`. -/
theorem sir_example :
    ∀ N β γ : ℝ, 0 < N → 0 < β → 0 < γ →
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x u =>
      ![-β * (x 0 * x 1) / N - u 0, β * (x 0 * x 1) / N - γ * x 1]
    let h : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun x _ => ![x 1]
    (∀ S I v : ℝ → ℝ,
      ((∀ t, HasDerivAt S (-β * (S t * I t) / N - v t) t) ∧
        ∀ t, HasDerivAt I (β * (S t * I t) / N - γ * I t) t) ↔
      IsTrajectory f (fun t => ![S t, I t]) (fun t => ![v t])) ∧
    IsEquilibrium f ![N, 0] ![0] ∧ (∀ Sbar : ℝ, IsEquilibrium f ![Sbar, 0] ![0]) ∧
    (∀ Sbar Ibar : ℝ, ∀ ubar : Fin 1 → ℝ,
      jacX f ![Sbar, Ibar] ubar =
        !![-β * Ibar / N, -β * Sbar / N; β * Ibar / N, β * Sbar / N - γ]) ∧
    jacX f ![N, 0] ![0] = !![0, -β; 0, β - γ] ∧ jacU f ![N, 0] ![0] = !![-1; 0] ∧
    jacX h ![N, 0] ![0] = !![0, 1] ∧ (∀ i, jacX f ![N, 0] ![0] i 0 = 0) ∧
    (∀ Ih : ℝ → ℝ, (∀ t, HasDerivAt Ih ((β - γ) * Ih t) t) →
      (∀ t, Ih t = Real.exp ((β - γ) * t) * Ih 0) ∧
      (γ < β → Ih 0 ≠ 0 → Tendsto (fun t => |Ih t|) atTop atTop) ∧
      (β < γ → Tendsto Ih atTop (𝓝 0))) ∧
    (1 < β / γ ↔ 0 < β - γ) ∧ (β / γ < 1 ↔ β - γ < 0) ∧
    (β = 0.3 → γ = 0.1 →
      β / γ = 3 ∧ β - γ = 0.2 ∧
      (∀ t, Real.exp ((β - γ) * (t + Real.log 2 / 0.2)) = 2 * Real.exp ((β - γ) * t)) ∧
      |Real.log 2 / 0.2 - 3.47| < 0.005) := by
  intro N β γ hN hβ hγ f h
  have hf : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) => f z.1 z.2) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_one, cons_val_zero, f] <;>
      fun_prop
  have hh : ContDiff ℝ 1 (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) => h z.1 z.2) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    simp only [Fin.isValue, Fin.zero_eta, cons_val_zero, h]
    fun_prop
  have hJ : ∀ (Sbar Ibar : ℝ) (ubar : Fin 1 → ℝ), jacX f ![Sbar, Ibar] ubar =
      !![-β * Ibar / N, -β * Sbar / N; β * Ibar / N, β * Sbar / N - γ] := by
    intro Sbar Ibar ubar
    have hd : deriv (fun s => β * (Sbar * s) / N - γ * s) Ibar = β * Sbar / N - γ :=
      (((((hasDerivAt_id Ibar).const_mul Sbar).const_mul β).div_const N).sub
        ((hasDerivAt_id Ibar).const_mul γ)).deriv.trans (by simp)
    ext i j
    rw [ch05b_jacX_apply f hf]
    fin_cases i <;> fin_cases j <;> simp [f, hd]
  refine ⟨fun S I v => ch05b_ct2_iff (fun t => ?_) (fun t => ?_), ?_, fun Sbar => ?_, hJ, ?_, ?_,
    ?_, ?_, fun Ih hIh => ?_, ?_, ?_, fun h1 h2 => ?_⟩
  · simp [f]
  · simp [f]
  · ext i; fin_cases i <;> simp [f]
  · ext i; fin_cases i <;> simp [f]
  · rw [hJ]; ext i j; fin_cases i <;> fin_cases j <;> simp
    all_goals field_simp
  · ext i j
    rw [ch05b_jacU_apply f hf]
    fin_cases i <;> fin_cases j <;> simp [f]
  · ext i j
    rw [ch05b_jacX_apply h hh]
    fin_cases j <;> simp [h]
  · intro i; rw [hJ]; fin_cases i <;> simp
  · have hsol := ch05b_scalar_ode hIh
    refine ⟨hsol, fun hlt h0 => ?_, fun hlt => ?_⟩
    · have : (fun t => |Ih t|) = fun t => Real.exp ((β - γ) * t) * |Ih 0| := by
        funext t; rw [hsol, abs_mul, Real.abs_exp]
      rw [this]
      exact (Real.tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hlt))).atTop_mul_const (abs_pos.mpr h0)
    · have : Ih = fun t => Real.exp ((β - γ) * t) * Ih 0 := funext hsol
      rw [this]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hlt))).mul_const (Ih 0)
  · rw [one_lt_div hγ, sub_pos]
  · rw [div_lt_one hγ, sub_neg]
  · subst h1 h2
    refine ⟨by norm_num, by norm_num, fun t => ?_, ?_⟩
    · have e : (0.3 - 0.1 : ℝ) * (t + Real.log 2 / 0.2) = (0.3 - 0.1) * t + Real.log 2 := by
        ring
      rw [e, Real.exp_add, Real.exp_log two_pos]
      ring
    · have := Real.log_two_gt_d9
      have := Real.log_two_lt_d9
      rw [abs_sub_lt_iff]
      constructor <;> norm_num <;> linarith

/-- `l05:def:trajlin` Let `(x̄(t), ū(t))` be a solution of `ẋ = f(x, u)`. The linearization along
the trajectory is the LTV model `dx̂/dt = A(t)x̂ + B(t)û` with `A(t) = ∂f/∂x(x̄(t), ū(t))`,
`B(t) = ∂f/∂u(x̄(t), ū(t))`.
DECISION: the LTV model is `IsCTSolution` with `A(t) = jacX f (x̄ t) (ū t)`,
`B(t) = jacU f (x̄ t) (ū t)`; no differentiability of `f` is assumed by the definition (the
Jacobians are junk `0` where `f` is not differentiable); `∂f` presupposes differentiability, and
`C¹` is assumed in the preceding theorem. -/
theorem trajlin_spec (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (xbar : ℝ → Fin n → ℝ)
    (ubar : ℝ → Fin m → ℝ) (htraj : IsTrajectory f xbar ubar) :
    (∀ t, HasDerivAt xbar (f (xbar t) (ubar t)) t) ∧
    ∀ (xh : ℝ → Fin n → ℝ) (uh : ℝ → Fin m → ℝ),
      IsCTSolution (fun t => jacX f (xbar t) (ubar t)) (fun t => jacU f (xbar t) (ubar t)) uh xh ↔
        ∀ t, HasDerivAt xh
          (jacX f (xbar t) (ubar t) *ᵥ xh t + jacU f (xbar t) (ubar t) *ᵥ uh t) t :=
  LinearSystems.trajlin_spec f xbar ubar htraj

/-- Helper (no book label, l05:ex:quadrotor): the `ℝ³` analogue of `ch05b_hasDerivAt_vec2`. -/
lemma ch05b_hasDerivAt_vec3 {a b c : ℝ → ℝ} {v : Fin 3 → ℝ} {t : ℝ} :
    HasDerivAt (fun s => ![a s, b s, c s]) v t ↔
      HasDerivAt a (v 0) t ∧ HasDerivAt b (v 1) t ∧ HasDerivAt c (v 2) t := by
  rw [hasDerivAt_pi]
  simp [Fin.forall_fin_succ]

/-- `l05:ex:unicycle` Unicycle `ṗ₁ = v cos θ`, `ṗ₂ = v sin θ`, `θ̇ = ω`: no equilibrium has
`v ≠ 0`. For `v₀ > 0`, `ω₀ ≠ 0` the constant input `(v₀, ω₀)` gives the trajectory
`θ̄ = ω₀t`, `p̄₁ = (v₀/ω₀) sin ω₀t`, `p̄₂ = (v₀/ω₀)(1 - cos ω₀t)`, a circle of radius `v₀/|ω₀|`,
along which `A(t) = [0 0 -v₀ sin ω₀t; 0 0 v₀ cos ω₀t; 0 0 0]`,
`B(t) = [cos ω₀t 0; sin ω₀t 0; 0 1]`, genuinely time-varying. For the straight line
`θ̄ ≡ 0`, `p̄₁ = v₀t`, `p̄₂ ≡ 0` (`ω₀ = 0`) the Jacobians are the constant
`A = [0 0 0; 0 0 v₀; 0 0 0]`, `B = [1 0; 0 0; 0 1]`.
DECISION: the circle is centered at `(0, v₀/ω₀)`; "genuinely time-varying" is `A(s) ≠ A(t)` for
some `s, t`; the straight line is stated for `v₀ > 0`. -/
theorem unicycle_example :
    let f : (Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 3 → ℝ := fun x u =>
      ![u 0 * Real.cos (x 2), u 0 * Real.sin (x 2), u 1]
    (∀ (xbar : Fin 3 → ℝ) (ubar : Fin 2 → ℝ), ubar 0 ≠ 0 → ¬ IsEquilibrium f xbar ubar) ∧
    (∀ v₀ ω₀ : ℝ, 0 < v₀ → ω₀ ≠ 0 →
      let xbar : ℝ → Fin 3 → ℝ := fun t =>
        ![v₀ / ω₀ * Real.sin (ω₀ * t), v₀ / ω₀ * (1 - Real.cos (ω₀ * t)), ω₀ * t]
      let ubar : ℝ → Fin 2 → ℝ := fun _ => ![v₀, ω₀]
      IsTrajectory f xbar ubar ∧
      (∀ t, xbar t 0 ^ 2 + (xbar t 1 - v₀ / ω₀) ^ 2 = (v₀ / |ω₀|) ^ 2) ∧
      (∀ t, jacX f (xbar t) (ubar t) =
          !![0, 0, -v₀ * Real.sin (ω₀ * t); 0, 0, v₀ * Real.cos (ω₀ * t); 0, 0, 0] ∧
        jacU f (xbar t) (ubar t) = !![Real.cos (ω₀ * t), 0; Real.sin (ω₀ * t), 0; 0, 1]) ∧
      ∃ s t, jacX f (xbar s) (ubar s) ≠ jacX f (xbar t) (ubar t)) ∧
    ∀ v₀ : ℝ, 0 < v₀ →
      let xbar : ℝ → Fin 3 → ℝ := fun t => ![v₀ * t, 0, 0]
      let ubar : ℝ → Fin 2 → ℝ := fun _ => ![v₀, 0]
      IsTrajectory f xbar ubar ∧
      ∀ t, jacX f (xbar t) (ubar t) = !![0, 0, 0; 0, 0, v₀; 0, 0, 0] ∧
        jacU f (xbar t) (ubar t) = !![1, 0; 0, 0; 0, 1] := by
  intro f
  have hf : ContDiff ℝ 1 (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => f z.1 z.2) := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val, cons_val_one,
        cons_val_zero, f] <;>
      fun_prop
  have hJX : ∀ (a b c u₁ u₂ : ℝ), jacX f ![a, b, c] ![u₁, u₂] =
      !![0, 0, -u₁ * Real.sin c; 0, 0, u₁ * Real.cos c; 0, 0, 0] := by
    intro a b c u₁ u₂
    ext i j
    rw [ch05b_jacX_apply f hf]
    fin_cases i <;> fin_cases j <;> simp [f]
  have hJU : ∀ (a b c u₁ u₂ : ℝ), jacU f ![a, b, c] ![u₁, u₂] =
      !![Real.cos c, 0; Real.sin c, 0; 0, 1] := by
    intro a b c u₁ u₂
    ext i j
    rw [ch05b_jacU_apply f hf]
    fin_cases i <;> fin_cases j <;> simp [f]
  refine ⟨fun xbar ubar hne heq => ?_, fun v₀ ω₀ hv hω => ?_, fun v₀ hv => ?_⟩
  · have c0 : ubar 0 * Real.cos (xbar 2) = 0 := congrFun heq 0
    have c1 : ubar 0 * Real.sin (xbar 2) = 0 := congrFun heq 1
    have hc := (mul_eq_zero.mp c0).resolve_left hne
    have hs := (mul_eq_zero.mp c1).resolve_left hne
    have := Real.sin_sq_add_cos_sq (xbar 2)
    rw [hc, hs] at this
    norm_num at this
  · intro xbar ubar
    refine ⟨fun t => ch05b_hasDerivAt_vec3.mpr ⟨?_, ?_, ?_⟩, fun t => ?_, fun t => ⟨?_, ?_⟩, ?_⟩
    · exact ((((hasDerivAt_id t).const_mul ω₀).sin).const_mul (v₀ / ω₀)).congr_deriv
        (by simp [f, xbar, ubar]; field_simp)
    · exact (((((hasDerivAt_id t).const_mul ω₀).cos).const_sub 1).const_mul (v₀ / ω₀)).congr_deriv
        (by simp [f, xbar, ubar]; field_simp)
    · exact ((hasDerivAt_id t).const_mul ω₀).congr_deriv (by simp [f, ubar])
    · change (v₀ / ω₀ * Real.sin (ω₀ * t)) ^ 2 +
          (v₀ / ω₀ * (1 - Real.cos (ω₀ * t)) - v₀ / ω₀) ^ 2 = (v₀ / |ω₀|) ^ 2
      rw [div_pow v₀ |ω₀|, sq_abs, ← div_pow]
      linear_combination (v₀ / ω₀) ^ 2 * Real.sin_sq_add_cos_sq (ω₀ * t)
    · exact hJX _ _ _ _ _
    · exact hJU _ _ _ _ _
    · refine ⟨0, Real.pi / ω₀, fun h => ?_⟩
      have := congrFun (congrFun h 1) 2
      simp only [xbar, ubar, hJX] at this
      simp [mul_div_cancel₀ _ hω] at this
      linarith
  · intro xbar ubar
    refine ⟨fun t => ch05b_hasDerivAt_vec3.mpr ⟨?_, ?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
    · exact ((hasDerivAt_id t).const_mul v₀).congr_deriv (by simp [f, xbar, ubar])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [f, xbar, ubar])
    · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [f, xbar, ubar])
    · rw [hJX]; simp
    · rw [hJU]; simp

/-- `l05:def:dtlin` Let `f` be continuously differentiable and `(x̄, ū)` a fixed point of
`x(k+1) = f(x(k), u(k))`, `f(x̄, ū) = x̄`. The linearization at `(x̄, ū)` is the DT LTI model
`x̂(k+1) = Ax̂(k) + Bû(k)`, `A = ∂f/∂x(x̄, ū)`, `B = ∂f/∂u(x̄, ū)`, in the deviations
`x̂(k) = x(k) - x̄`, `û(k) = u(k) - ū`.
DECISION: the linear model is `IsDTSolution` with the constant `jacX`, `jacU`; stated for
deviation sequences of arbitrary `x`, `u`. -/
theorem dtlin_spec (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (hf : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => f z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (hfix : f xbar ubar = xbar) :
    ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      IsDTSolution (fun _ => jacX f xbar ubar) (fun _ => jacU f xbar ubar)
          (fun k => u k - ubar) (fun k => x k - xbar) ↔
        ∀ k, x (k + 1) - xbar =
          jacX f xbar ubar *ᵥ (x k - xbar) + jacU f xbar ubar *ᵥ (u k - ubar) :=
  LinearSystems.dtlin_spec f hf xbar ubar hfix

/-- `l05:ex:newton` Newton's method `x(k+1) = f(x(k))`, `f(x) = x - ψ(x)/ψ'(x)`, `ψ` twice
continuously differentiable: a root `x̄` with `ψ'(x̄) ≠ 0` is a fixed point (`f(x̄) = x̄ - 0`);
`f'(x) = 1 - (ψ'(x)² - ψ(x)ψ''(x))/ψ'(x)² = ψ(x)ψ''(x)/ψ'(x)²` where `ψ'(x) ≠ 0`; it vanishes at
the root, so the linearization is `x̂(k+1) = 0·x̂(k)`; the error `f(x) - x̄` (the remainder) is
`o(x̂)` and in fact `O(x̂²)`.
DECISION: `ψ'` is `deriv ψ`, `ψ''` is `deriv (deriv ψ)`; the linearization is `jacX` of
`f` as a map `ℝ¹ × ℝ⁰ → ℝ¹`; `O(x̂²)` is `|f(x) - x̄| ≤ K(x - x̄)²` on a neighborhood. DECISION: the
formulas are stated where `ψ'(x) ≠ 0` (a "simple root", local). -/
theorem newton_example (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) :
    let f : ℝ → ℝ := fun x => x - ψ x / deriv ψ x
    (∀ x, deriv ψ x ≠ 0 →
      HasDerivAt f (1 - (deriv ψ x ^ 2 - ψ x * deriv (deriv ψ) x) / deriv ψ x ^ 2) x ∧
      1 - (deriv ψ x ^ 2 - ψ x * deriv (deriv ψ) x) / deriv ψ x ^ 2 =
        ψ x * deriv (deriv ψ) x / deriv ψ x ^ 2) ∧
    ∀ xbar, ψ xbar = 0 → deriv ψ xbar ≠ 0 →
      ψ xbar / deriv ψ xbar = 0 ∧ f xbar = xbar ∧ deriv f xbar = 0 ∧
      jacX (fun (x : Fin 1 → ℝ) (_ : Fin 0 → ℝ) (_ : Fin 1) => f (x 0)) (fun _ => xbar) 0 = 0 ∧
      Tendsto (fun x => |f x - xbar| / |x - xbar|) (𝓝[≠] xbar) (𝓝 0) ∧
      ∃ K δ : ℝ, 0 < δ ∧ ∀ x, |x - xbar| < δ → |f x - xbar| ≤ K * (x - xbar) ^ 2 := by
  intro f
  have h11 : ContDiff ℝ (1 + 1) ψ := by
    convert hψ using 1
    exact one_add_one_eq_two
  obtain ⟨hdψ, -, hc1⟩ := contDiff_succ_iff_deriv.mp h11
  have hdd : Differentiable ℝ (deriv ψ) := hc1.differentiable one_ne_zero
  have hcont2 : Continuous (deriv (deriv ψ)) := hc1.continuous_deriv le_rfl
  have hcont1 : Continuous (deriv ψ) := hdd.continuous
  have hD : ∀ x, deriv ψ x ≠ 0 →
      HasDerivAt f (1 - (deriv ψ x ^ 2 - ψ x * deriv (deriv ψ) x) / deriv ψ x ^ 2) x := by
    intro x hx
    exact ((hasDerivAt_id x).sub ((hdψ x).hasDerivAt.div (hdd x).hasDerivAt hx)).congr_deriv
      (by simp; ring)
  have hId : ∀ x, deriv ψ x ≠ 0 →
      1 - (deriv ψ x ^ 2 - ψ x * deriv (deriv ψ) x) / deriv ψ x ^ 2 =
        ψ x * deriv (deriv ψ) x / deriv ψ x ^ 2 := by
    intro x hx
    field_simp
    ring
  refine ⟨fun x hx => ⟨hD x hx, hId x hx⟩, fun xbar h0 h1 => ?_⟩
  have hf0 : f xbar = xbar := by simp [f, h0]
  have hD0 : HasDerivAt f 0 xbar :=
    (hD xbar h1).congr_deriv (by rw [hId xbar h1, h0]; simp)
  refine ⟨by simp [h0], hf0, hD0.deriv, ?_, ?_, ?_⟩
  · have hg : HasFDerivAt (fun x : Fin 1 → ℝ => fun _ : Fin 1 => f (x 0))
        (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) (fun _ => xbar) := by
      refine hasFDerivAt_pi'.mpr fun i => ?_
      have h1 : HasFDerivAt f (0 : ℝ →L[ℝ] ℝ) xbar := by simpa using hD0.hasFDerivAt
      have h2 := h1.comp (fun _ : Fin 1 => xbar)
        (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) (fun _ : Fin 1 => xbar))
      rw [ContinuousLinearMap.comp_zero]
      rw [ContinuousLinearMap.zero_comp] at h2
      exact h2
    ext i j
    simp [jacX, hg.fderiv]
  · have := hD0.tendsto_slope.abs
    rw [abs_zero] at this
    refine this.congr fun x => ?_
    rw [slope_def_field, hf0, abs_div]
  · -- bounds near `xbar`
    set c := |deriv ψ xbar| / 2 with hc
    have hcpos : 0 < c := by positivity
    obtain ⟨δ1, hδ1, H1⟩ := Metric.continuous_iff.mp hcont1 xbar c hcpos
    obtain ⟨δ2, hδ2, H2⟩ := Metric.continuous_iff.mp hcont2 xbar 1 one_pos
    set δ := min δ1 δ2 with hδ
    have hδpos : 0 < δ := lt_min hδ1 hδ2
    set M1 := |deriv ψ xbar| + c
    set M2 := |deriv (deriv ψ) xbar| + 1
    have hb1 : ∀ y, |y - xbar| < δ → c ≤ |deriv ψ y| ∧ |deriv ψ y| ≤ M1 := by
      intro y hy
      have := H1 y (by rw [Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_left _ _))
      rw [Real.dist_eq] at this
      constructor
      · have := abs_sub_abs_le_abs_sub (deriv ψ xbar) (deriv ψ y)
        rw [abs_sub_comm] at this
        linarith
      · have := abs_sub_abs_le_abs_sub (deriv ψ y) (deriv ψ xbar)
        linarith
    have hb2 : ∀ y, |y - xbar| < δ → |deriv (deriv ψ) y| ≤ M2 := by
      intro y hy
      have := H2 y (by rw [Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_right _ _))
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (deriv (deriv ψ) y) (deriv (deriv ψ) xbar)
      linarith
    have hne : ∀ y, |y - xbar| < δ → deriv ψ y ≠ 0 := fun y hy h => by
      have := (hb1 y hy).1
      rw [h, abs_zero] at this
      linarith
    have hψb : ∀ y, |y - xbar| < δ → |ψ y| ≤ M1 * |y - xbar| := by
      intro y hy
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (f' := deriv ψ)
        (s := Metric.ball xbar δ) (x := xbar) (y := y) (C := M1)
        (fun z _ => (hdψ z).hasDerivAt.hasDerivWithinAt)
        (fun z hz => by
          rw [Real.norm_eq_abs]
          exact (hb1 z (by rwa [Metric.mem_ball, Real.dist_eq] at hz)).2)
        (convex_ball xbar δ) (Metric.mem_ball_self hδpos)
        (by rwa [Metric.mem_ball, Real.dist_eq])
      rwa [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have hM1 : 0 ≤ M1 := by positivity
    have hM2 : 0 ≤ M2 := by positivity
    have hf'b : ∀ y, |y - xbar| < δ →
        |ψ y * deriv (deriv ψ) y / deriv ψ y ^ 2| ≤ M1 * M2 / c ^ 2 * |y - xbar| := by
      intro y hy
      have hc2 : c ^ 2 ≤ deriv ψ y ^ 2 := by
        have := (hb1 y hy).1
        rw [← sq_abs (deriv ψ y)]
        exact pow_le_pow_left₀ hcpos.le this 2
      rw [abs_div, abs_mul, abs_pow, sq_abs, div_le_iff₀ (lt_of_lt_of_le (by positivity) hc2)]
      calc |ψ y| * |deriv (deriv ψ) y| ≤ (M1 * |y - xbar|) * M2 :=
            mul_le_mul (hψb y hy) (hb2 y hy) (abs_nonneg _) (by positivity)
        _ = M1 * M2 / c ^ 2 * |y - xbar| * c ^ 2 := by field_simp
        _ ≤ M1 * M2 / c ^ 2 * |y - xbar| * deriv ψ y ^ 2 :=
            mul_le_mul_of_nonneg_left hc2 (by positivity)
    refine ⟨M1 * M2 / c ^ 2, δ, hδpos, fun x hx => ?_⟩
    set r := |x - xbar|
    have hsub : ∀ z ∈ Metric.closedBall xbar r, |z - xbar| < δ := fun z hz => by
      rw [Metric.mem_closedBall, Real.dist_eq] at hz
      linarith
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (f' := fun z => 1 - (deriv ψ z ^ 2 - ψ z * deriv (deriv ψ) z) / deriv ψ z ^ 2)
      (s := Metric.closedBall xbar r) (x := xbar) (y := x) (C := M1 * M2 / c ^ 2 * r)
      (fun z hz => (hD z (hne z (hsub z hz))).hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs, hId z (hne z (hsub z hz))]
        refine (hf'b z (hsub z hz)).trans ?_
        have : |z - xbar| ≤ r := by rwa [Metric.mem_closedBall, Real.dist_eq] at hz
        gcongr)
      (convex_closedBall xbar r) (Metric.mem_closedBall_self (abs_nonneg _))
      (by rw [Metric.mem_closedBall, Real.dist_eq])
    rw [hf0, Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |f x - xbar| ≤ M1 * M2 / c ^ 2 * r * r := this
      _ = M1 * M2 / c ^ 2 * (x - xbar) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- `l05:ex:newton` (part: `√2`) For `ψ(x) = x² - 2` the Newton map is `f(x) = x/2 + 1/x`, its
fixed point is `√2`, and `f'(x) = 1/2 - 1/x²` vanishes at `x = √2`.
DECISION: `f(x) = x/2 + 1/x` and `f'(x)` are stated for `x ≠ 0` (where `ψ'(x) ≠ 0`). -/
theorem newton_sqrt2_example :
    let ψ : ℝ → ℝ := fun x => x ^ 2 - 2
    let f : ℝ → ℝ := fun x => x - ψ x / deriv ψ x
    (∀ x, x ≠ 0 → f x = x / 2 + 1 / x) ∧ ψ (Real.sqrt 2) = 0 ∧
    f (Real.sqrt 2) = Real.sqrt 2 ∧
    (∀ x, x ≠ 0 → HasDerivAt f (1 / 2 - 1 / x ^ 2) x) ∧ 1 / 2 - 1 / Real.sqrt 2 ^ 2 = 0 := by
  intro ψ f
  have hdψ : deriv ψ = fun x => 2 * x := by
    funext x
    exact ((hasDerivAt_pow 2 x).sub_const 2).deriv.trans (by simp)
  have hf : f = fun x => x / 2 + x⁻¹ := by
    funext x
    simp only [f, ψ, hdψ]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
      ring
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨fun x hx => by rw [hf, one_div], by simp [ψ, h2], ?_, fun x hx => ?_, ?_⟩
  · rw [hf]
    field_simp
    linarith
  · rw [hf]
    exact (((hasDerivAt_id x).div_const 2).add (hasDerivAt_inv hx)).congr_deriv
      (by simp; ring)
  · rw [h2]; norm_num

/-- `l05:ex:dmd` System identification from four steps: the data matrices
`Z = [X₋; U]`, `X₊` are as displayed, `Z` has rank 3 (its first three columns are independent),
`ZZᵀ = diag(4, 4, 10)`, `X₊Zᵀ = [0 4 0; 2 2 10]`,
`Θ̂ = X₊Zᵀ(ZZᵀ)⁻¹ = [0 1 0; 1/2 1/2 1]`, i.e. `Â = [0 1; 1/2 1/2]`, `B̂ = (0, 1)ᵀ`; the check
`Âx(3) + B̂u(3) = (1, 1/2 + 1/2 + 2) = (1, 3) = x(4)`; the identified model is the recurrence
`x₁(t+2) = x₁(t+1)/2 + x₁(t)/2 + u(t)`, and `Â` is its companion matrix (`B̂` its `B_c`).
DECISION: the data are `x : Fin 5 → ℝ²`, `u : Fin 4 → ℝ`; "`Â` is the companion matrix of
`x₁(t+2) - x₁(t+1)/2 - x₁(t)/2 = u(t)`" is `Â = ccfA (-1/2, -1/2)`, `B̂ = ccfB 1`. -/
theorem dmd_example :
    let x : Fin 5 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, 1], ![1, 1], ![1, 3]]
    let u : Fin 4 → ℝ := ![-2, 1, 1, 2]
    let Z : Matrix (Fin 3) (Fin 4) ℝ := !![1, 1, -1, 1; 1, -1, 1, 1; -2, 1, 1, 2]
    let Xp : Matrix (Fin 2) (Fin 4) ℝ := !![1, -1, 1, 1; -1, 1, 1, 3]
    let Θ : Matrix (Fin 2) (Fin 3) ℝ := !![0, 1, 0; 1 / 2, 1 / 2, 1]
    let Ah : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1 / 2, 1 / 2]
    let Bh : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    (∀ j : Fin 4, (∀ i : Fin 2, Z i.castSucc j = x j.castSucc i) ∧ Z 2 j = u j) ∧
    (∀ (i : Fin 2) (j : Fin 4), Xp i j = x j.succ i) ∧
    Z.rank = 3 ∧ LinearIndependent ℝ (fun j : Fin 3 => fun i => Z i j.castSucc) ∧
    Z * Zᵀ = !![4, 0, 0; 0, 4, 0; 0, 0, 10] ∧ Xp * Zᵀ = !![0, 4, 0; 2, 2, 10] ∧
    IsUnit (Z * Zᵀ).det ∧ (Z * Zᵀ)⁻¹ = !![1 / 4, 0, 0; 0, 1 / 4, 0; 0, 0, 1 / 10] ∧
    Xp * Zᵀ * (Z * Zᵀ)⁻¹ = Θ ∧
    (∀ (i : Fin 2) (j : Fin 2), Θ i j.castSucc = Ah i j) ∧ (∀ i : Fin 2, Θ i 2 = Bh i 0) ∧
    Ah *ᵥ x 3 + Bh *ᵥ ![u 3] = ![1, 1 / 2 + 1 / 2 + 2] ∧ ![(1 : ℝ), 1 / 2 + 1 / 2 + 2] = ![1, 3] ∧
    Ah *ᵥ x 3 + Bh *ᵥ ![u 3] = x 4 ∧
    (∀ (ξ : ℕ → Fin 2 → ℝ) (v : ℕ → ℝ),
      IsDTSolution (fun _ => Ah) (fun _ => Bh) (fun t _ => v t) ξ →
        ∀ t, ξ (t + 2) 0 = 1 / 2 * ξ (t + 1) 0 + 1 / 2 * ξ t 0 + v t) ∧
    Ah = ccfA (![-1 / 2, -1 / 2] : Fin 2 → ℝ) ∧ Bh = ccfB 1 := by
  intro x u Z Xp Θ Ah Bh
  have hZZ : Z * Zᵀ = !![4, 0, 0; 0, 4, 0; 0, 0, 10] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
  have hXZ : Xp * Zᵀ = !![0, 4, 0; 2, 2, 10] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Xp, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
  have hdet : IsUnit (Z * Zᵀ).det := by
    rw [hZZ, Matrix.det_fin_three]; simp
  have hinv : (Z * Zᵀ)⁻¹ = !![1 / 4, 0, 0; 0, 1 / 4, 0; 0, 0, 1 / 10] := by
    rw [hZZ]; apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨fun j => ?_, fun i j => ?_, ?_, ?_, hZZ, hXZ, hdet, hinv, ?_, fun i j => ?_,
    fun i => ?_, ?_, by norm_num, ?_, fun ξ v hξ t => ?_, ?_, ?_⟩
  · fin_cases j <;> refine ⟨fun i => ?_, ?_⟩ <;> (try fin_cases i) <;> simp [Z, x, u]
  · fin_cases i <;> fin_cases j <;> simp [Xp, x]
  · rw [← rank_self_mul_transpose, rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)]
    simp
  · have h := Matrix.linearIndependent_cols_of_det_ne_zero
      (A := Z.submatrix id Fin.castSucc) (by
        rw [Matrix.det_fin_three]; simp [Z]; norm_num)
    exact h
  · rw [hXZ, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Θ, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals norm_num
  · fin_cases i <;> fin_cases j <;> simp [Θ, Ah]
  · fin_cases i <;> simp [Θ, Bh]
  · ext i; fin_cases i <;> simp [Ah, Bh, x, u]
  · ext i; fin_cases i <;> simp [Ah, Bh, x, u]
    norm_num
  · have e1 : ξ (t + 1 + 1) 0 = ξ (t + 1) 1 := by
      simpa [Ah, Bh, dotProduct] using congrFun (hξ (t + 1)) 0
    have e00 : ξ (t + 1) 0 = ξ t 1 := by
      simpa [Ah, Bh, dotProduct] using congrFun (hξ t) 0
    have e0 : ξ (t + 1) 1 = 1 / 2 * ξ t 0 + 1 / 2 * ξ t 1 + v t := by
      have := congrFun (hξ t) 1
      simp [Ah, Bh, dotProduct] at this
      linarith
    change ξ (t + 1 + 1) 0 = _
    rw [e1, e00, e0]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ccfA, Ah]
    all_goals norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ccfB, Bh]

/-- `l05:ex:dmd` (part: general) With noise-free data and a well-designed experiment the fit is
exact: if `X₊ = ΘZ` then `Θ̂ = X₊Zᵀ(ZZᵀ)⁻¹ = Θ`; with noise `Θ̂` explains the most of the data:
its residual `X₊ - Θ̂Z` is smallest in the Frobenius norm among all `Θ`.
DECISION: "well-designed experiment" is `ZZᵀ` invertible (`Z` full row rank); "explains the
most of the data" is least squares in the approved `frobNorm`; `Θ` acts on
`ℝ^{n+m}` = `Fin (n + m)`. -/
theorem dmd_least_squares {N : ℕ} (Z : Matrix (Fin (n + m)) (Fin N) ℝ)
    (Xp : Matrix (Fin n) (Fin N) ℝ) (hZ : IsUnit (Z * Zᵀ).det) :
    (∀ Θ : Matrix (Fin n) (Fin (n + m)) ℝ, Xp = Θ * Z → Xp * Zᵀ * (Z * Zᵀ)⁻¹ = Θ) ∧
    ∀ Θ : Matrix (Fin n) (Fin (n + m)) ℝ,
      frobNorm (Xp - Xp * Zᵀ * (Z * Zᵀ)⁻¹ * Z) ≤ frobNorm (Xp - Θ * Z) := by
  have hG : Z * Zᵀ * (Z * Zᵀ)⁻¹ = 1 := mul_nonsing_inv _ hZ
  refine ⟨fun Θ hX => ?_, fun Θ => ?_⟩
  · rw [hX, Matrix.mul_assoc Θ Z Zᵀ, Matrix.mul_assoc, hG, Matrix.mul_one]
  · set R := Xp - Xp * Zᵀ * (Z * Zᵀ)⁻¹ * Z with hR
    set M := Xp * Zᵀ * (Z * Zᵀ)⁻¹ - Θ
    have hRZ : R * Zᵀ = 0 := by
      have h1 : Xp * Zᵀ * (Z * Zᵀ)⁻¹ * Z * Zᵀ = Xp * Zᵀ := by
        rw [Matrix.mul_assoc (Xp * Zᵀ * (Z * Zᵀ)⁻¹) Z Zᵀ, Matrix.mul_assoc (Xp * Zᵀ),
          nonsing_inv_mul _ hZ, Matrix.mul_one]
      rw [hR, Matrix.sub_mul, h1, sub_self]
    have hsplit : Xp - Θ * Z = R + M * Z := by
      simp only [R, M, Matrix.sub_mul]
      abel
    have hcross : ∑ i, ∑ j, R i j * (M * Z) i j = 0 := by
      have hRZ' : ∀ i k, ∑ j, R i j * Z k j = 0 := fun i k => by
        simpa [Matrix.mul_apply] using congrFun (congrFun hRZ i) k
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := hRZ' i k
      calc ∑ j, R i j * (M i k * Z k j) = M i k * ∑ j, R i j * Z k j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hexp : ∑ i, ∑ j, (R + M * Z) i j ^ 2 =
        ∑ i, ∑ j, R i j ^ 2 + 2 * ∑ i, ∑ j, R i j * (M * Z) i j +
          ∑ i, ∑ j, (M * Z) i j ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    unfold frobNorm
    rw [hsplit]
    apply Real.sqrt_le_sqrt
    rw [hexp, hcross]
    have : 0 ≤ ∑ i, ∑ j, (M * Z) i j ^ 2 := by positivity
    linarith

end LinearSystemsBook.Ch05

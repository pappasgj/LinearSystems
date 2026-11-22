/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 19 (Output Regulation)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with them are in the library: `regMatrix`,
`SolvesOutputRegulation`
and `exoClass` (module `Feedback/OutputRegulation`).

Standing assumption (l19:standing:25): `ẋ = Ax + Bu + Ed`, `y = Cx`, `x ∈ ℝⁿ`, `u ∈ ℝᵐ`, `y ∈ ℝᵖ`,
`d ∈ ℝ^q`; real matrices `A : Matrix (Fin n) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin m) ℝ`,
`C : Matrix (Fin p) (Fin n) ℝ`, `E : Matrix (Fin n) (Fin q) ℝ`. Conventions (Ch. 17–18's,
approved):
- "controllable", "observable" without a horizon are `∀ T, 0 < T → ControllableOn A B T` and
  `∀ T, 0 < T → ObservableOn A C T`; discrete-time "reachable" is `rank 𝒞(A, B) = n` (Ch. 17);
- eigenvalues over `ℂ` (`spectrum ℂ (toℂ M)`); "the eigenvalues can be placed arbitrarily" is
  Ch. 17's: every conjugate-closed list `μ` (approved `IsConjClosed`) is achieved as
  `(toℂ M).charpoly = ∏ i, (X - C (μ i))`; "the eigenvalues of `M` are those of `M₁` together with
  those of `M₂`" is the identity `M.charpoly = M₁.charpoly * M₂.charpoly` and the spectrum union;
- signals start at `0` and solutions are the approved `IsCTSolutionOn` (Ch. 7); the plant's input
  `(u, d)` is `Sum.elim u d` with input matrix `Matrix.fromCols B E`; constant `r`, `d` are vectors;
  every solution stands for every initial condition;
- "`f(t) → f_ss` exponentially" is `∃ c α, 0 < α ∧ ∀ t ≥ 0, ‖f(t) - f_ss‖₂ ≤ c e^{-αt}`, with the
  Euclidean norm written `√(v ⬝ᵥ v)`;
- augmented matrices are built with `Matrix.fromBlocks`, `fromRows`, `fromCols` and re-indexed to
  `Fin (n + p)` by `finSumFinEquiv` (as Ch. 18's closed loops); an augmented state `(x, σ)` is
  `Fin.append x σ`;
- "`Π` invertible" is `IsUnit (regMatrix A B C).det` (square when `p = m`); the blocks `Γᵢⱼ` of
`Π⁻¹`
  are `toBlocks₁₁`, …, `toBlocks₂₂`;
- approximations `≈` to half a unit in the last printed digit (approved `conv-approx`).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Asymptotics
open scoped Matrix Polynomial
open Polynomial (X)

namespace LinearSystemsBook.Ch19

open LinearSystems

variable {n m p q : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l19:def:problem` The output regulation problem: a controller solves it when (R1) the closed
loop with `r = 0`, `d = 0` is asymptotically stable and (R2) for every `r ∈ S_r`, `d ∈ S_d` and
every
initial condition the tracking error `e = y - r` tends to `0`.
DECISION: stated as the unfolding of the approved `SolvesOutputRegulation` (a linear time-invariant
controller of any order `k`, driven by `w = Mx` and `r`; `M = C` measures the output, `M = 1` the
state; "asymptotically stable" read as "every closed-loop solution tends to `0`"; (R2) over
piecewise-continuous `r`, `d`). -/
theorem problem_spec {k l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (M : Matrix (Fin l) (Fin n) ℝ)
    (F : Matrix (Fin k) (Fin k) ℝ) (G : Matrix (Fin k) (Fin l ⊕ Fin p) ℝ)
    (H : Matrix (Fin m) (Fin k) ℝ) (J : Matrix (Fin m) (Fin l ⊕ Fin p) ℝ)
    (Sr : Set (ℝ → Fin p → ℝ)) (Sd : Set (ℝ → Fin q → ℝ)) :
    SolvesOutputRegulation A B C E M F G H J Sr Sd ↔
      (∀ (x : ℝ → Fin n → ℝ) (z : ℝ → Fin k → ℝ),
        IsCTSolutionOn A (Matrix.fromCols B E) 0
          (fun t => Sum.elim (H *ᵥ z t + J *ᵥ Sum.elim (M *ᵥ x t) 0) 0) x →
        IsCTSolutionOn F G 0 (fun t => Sum.elim (M *ᵥ x t) 0) z →
        Tendsto x atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 0)) ∧
      ∀ r ∈ Sr, ∀ d ∈ Sd, IsPiecewiseContinuous 0 r → IsPiecewiseContinuous 0 d →
        ∀ (x : ℝ → Fin n → ℝ) (z : ℝ → Fin k → ℝ),
        IsCTSolutionOn A (Matrix.fromCols B E) 0
          (fun t => Sum.elim (H *ᵥ z t + J *ᵥ Sum.elim (M *ᵥ x t) (r t)) (d t)) x →
        IsCTSolutionOn F G 0 (fun t => Sum.elim (M *ᵥ x t) (r t)) z →
        Tendsto (fun t => C *ᵥ x t - r t) atTop (𝓝 0) :=
  LinearSystems.solvesOutputRegulation_iff A B C E M F G H J Sr Sd

/-- `l19:def:regeq` The regulator equations `Ax_ss + Bu_ss = 0`, `Cx_ss = r` are, in block form,
`Π(x_ss, u_ss) = (0, r)` with the regulator matrix `Π = [A B; C 0]`.
DECISION: `Π` is the approved `regMatrix A B C` (rows `Fin n ⊕ Fin p`, columns `Fin n ⊕ Fin m`);
"the regulator equations" and "the regulator matrix" are names; the claim is the block form. -/
theorem regeq_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r : Fin p → ℝ) (xss : Fin n → ℝ) (uss : Fin m → ℝ) :
    regMatrix A B C = Matrix.fromBlocks A B C 0 ∧
    ((A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = r) ↔
      regMatrix A B C *ᵥ Sum.elim xss uss = Sum.elim (0 : Fin n → ℝ) r) :=
  LinearSystems.regMatrix_mulVec_eq_iff A B C r xss uss

/-- `l19:pro:regmatrix` For `p = m` and any `K` with `A + BK` invertible:
`[A + BK, B; C, 0] = Π[I, 0; K, I]`; `Π` is invertible iff `C(A + BK)⁻¹B` is; then the regulator
equations have, for every `r`, the unique solution `(x_ss, u_ss) = Π⁻¹(0, r)`, and the feedforward
gain is `N = -(C(A + BK)⁻¹B)⁻¹`.
DECISION: "the feedforward gain is `N`" is read through its definition in §19.2,
`Nr = u_ss - Kx_ss` for every `r`; invertibility is `IsUnit det`, guarding every `⁻¹`. -/
theorem regmatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsUnit (A + B * K).det) :
    Matrix.fromBlocks (A + B * K) B C 0 =
      regMatrix A B C * (Matrix.fromBlocks 1 0 K 1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) ∧
    (IsUnit (regMatrix A B C).det ↔ IsUnit (C * (A + B * K)⁻¹ * B).det) ∧
    (IsUnit (regMatrix A B C).det → ∀ (r : Fin m → ℝ) (xss : Fin n → ℝ) (uss : Fin m → ℝ),
      (A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = r) ↔
        Sum.elim xss uss = (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r) ∧
    (IsUnit (regMatrix A B C).det → ∀ r : Fin m → ℝ,
      let xu := (regMatrix A B C)⁻¹ *ᵥ Sum.elim 0 r
      (-(C * (A + B * K)⁻¹ * B)⁻¹) *ᵥ r =
        (fun i => xu (Sum.inr i)) - K *ᵥ (fun i => xu (Sum.inl i))) :=
  LinearSystems.regMatrix_feedforward_gain A B C K hK

/-- `l19:thm:feedforward` Setpoint tracking by feedforward: for `p = m`, `(A, B)` stabilizable and
`Π` invertible, every `K` with `A + BK` Hurwitz and `N = -(C(A + BK)⁻¹B)⁻¹` give, for every constant
`r` and every initial state, `x(t) → x_ss = -(A + BK)⁻¹BNr` and `y(t) → r` exponentially.
Conversely, if `Π` is singular, some `r` cannot be held: no constants `(x̄, ū)` satisfy `Ax̄ + Bū =
0`,
`Cx̄ = r`, and no input brings the state and the input to rest with output `r`.
DECISION: the closed loop is `IsCTSolutionOn (A + BK) B 0 (const (Nr))`; "no controller of any kind
brings the state and the input to rest with output `r`": no solution of `ẋ = Ax + Bu` (any
piecewise-continuous input `u`, Ch. 7) has `x(t) → x̄`, `u(t) → ū` with `Cx̄ = r`; the converse
keeps the theorem's standing hypotheses `p = m` and `(A, B)` stabilizable (without them it is false:
`A = 0`, `B = 0`). -/
theorem feedforward (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (hs : IsStabilizable A B) :
    (IsUnit (regMatrix A B C).det → ∀ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz (A + B * K) →
      let N := -(C * (A + B * K)⁻¹ * B)⁻¹
      ∀ (r : Fin m → ℝ) (x : ℝ → Fin n → ℝ), IsCTSolutionOn (A + B * K) B 0 (fun _ => N *ᵥ r) x →
        let xss := -((A + B * K)⁻¹ * B * N) *ᵥ r
        (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          Real.sqrt ((x t - xss) ⬝ᵥ (x t - xss)) ≤ c * Real.exp (-α * t)) ∧
        ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          Real.sqrt ((C *ᵥ x t - r) ⬝ᵥ (C *ᵥ x t - r)) ≤ c * Real.exp (-α * t)) ∧
    (¬ IsUnit (regMatrix A B C).det → ∃ r : Fin m → ℝ,
      (¬ ∃ (xb : Fin n → ℝ) (ub : Fin m → ℝ), A *ᵥ xb + B *ᵥ ub = 0 ∧ C *ᵥ xb = r) ∧
      ¬ ∃ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (xb : Fin n → ℝ) (ub : Fin m → ℝ),
        IsPiecewiseContinuous 0 u ∧ IsCTSolutionOn A B 0 u x ∧ Tendsto x atTop (𝓝 xb) ∧
          Tendsto u atTop (𝓝 ub) ∧
          C *ᵥ xb = r) :=
  LinearSystems.feedforward_regulation A B C hs

/-- `l19:ex:msd` Setpoint tracking for the oscillator `ÿ + 0.2ẏ + y = u`: `Π`, `det Π = 1`, `Π⁻¹`,
`(x_ss, u_ss) = (r, 0, r)`; with `K = [-3, -1.8]`: `A + BK`, its characteristic polynomial and
eigenvalues `-1 ± √3 i`, `(A + BK)⁻¹`, `C(A + BK)⁻¹B = -1/4`, `N = 4`, `Nr = u_ss - Kx_ss = 4r`, the
control law `u = -3y - 1.8ẏ + 4r = -3(y - r) - 1.8ẏ + r`, and `x_ss = (r, 0)`.
DECISION: `Π` is shown re-indexed to `Fin 3` (`finSumFinEquiv`). -/
theorem msd_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -0.2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-3, -1.8]
    let P3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (regMatrix A B C)
    P3 = !![0, 1, 0; -1, -0.2, 1; 1, 0, 0] ∧ P3.det = 1 ∧
    P3⁻¹ = !![0, 0, 1; 1, 0, 0; 0.2, 1, 1] ∧
    (∀ r : ℝ, P3⁻¹ *ᵥ ![0, 0, r] = ![r, 0, r]) ∧
    (∀ r : ℝ, A *ᵥ ![r, 0] + B *ᵥ ![r] = 0 ∧ C *ᵥ ![r, 0] = ![r]) ∧
    A + B * K = !![0, 1; -4, -2] ∧ (A + B * K).charpoly = X ^ 2 + 2 * X + 4 ∧
    spectrum ℂ (toℂ (A + B * K)) =
      {-1 + Real.sqrt 3 * Complex.I, -1 - Real.sqrt 3 * Complex.I} ∧
    (A + B * K)⁻¹ = (1 / 4 : ℝ) • !![-2, -1; 4, 0] ∧
    C * (A + B * K)⁻¹ * B = !![-1 / 4] ∧ -(C * (A + B * K)⁻¹ * B)⁻¹ = !![4] ∧
    (∀ r : ℝ, (!![4] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![r] = ![r] - K *ᵥ ![r, 0] ∧
      ![r] - K *ᵥ ![r, 0] = ![r + 3 * r] ∧ ![r + 3 * r] = ![4 * r]) ∧
    (∀ (r : ℝ) (x : Fin 2 → ℝ), (K *ᵥ x + (!![4] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![r]) 0 =
      -3 * x 0 - 1.8 * x 1 + 4 * r ∧ -3 * x 0 - 1.8 * x 1 + 4 * r = -3 * (x 0 - r) - 1.8 * x 1 + r)
          ∧
    ∀ r : ℝ, -((A + B * K)⁻¹ * B * (!![4] : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![r] = ![r, 0] := by
  intro A B C K P3
  have hP3 : P3 = !![0, 1, 0; -1, -0.2, 1; 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P3, A, B, C, regMatrix, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  have hdet : P3.det = 1 := by rw [hP3, det_fin_three]; norm_num
  have hinv : P3⁻¹ = !![0, 0, 1; 1, 0, 0; 0.2, 1, 1] := by
    rw [hP3]; refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hABK : A + B * K = !![0, 1; -4, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K] <;> norm_num
  have hinv2 : (A + B * K)⁻¹ = (1 / 4 : ℝ) • !![-2, -1; 4, 0] := by
    rw [hABK]; refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨hP3, hdet, hinv, ?_, ?_, hABK, ?_, ?_, hinv2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; rw [hinv]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · intro r; constructor <;> ext i <;> fin_cases i <;> simp [A, B, C, mulVec, dotProduct]
  · rw [hABK, charpoly_fin_two]
    simp only [trace_fin_two_of, zero_add, map_neg, neg_mul, sub_neg_eq_add, det_fin_two_of,
      mul_neg, zero_mul, neg_zero, one_mul]
    rw [show (Polynomial.C (2:ℝ)) = 2 from map_ofNat _ 2,
      show (Polynomial.C (4:ℝ)) = 4 from map_ofNat _ 4]
  · rw [hABK]; refine spectrum_toℂ_fin_two _ _ _ fun μ => ?_
    simp
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ring_nf; rw [Complex.I_sq, h3]; ring
  · rw [hinv2]; ext i j; fin_cases i; fin_cases j; simp [C, B, Matrix.mul_apply]; norm_num
  · rw [hinv2]
    have : C * ((1 / 4 : ℝ) • !![(-2 : ℝ), -1; 4, 0]) * B = !![-1 / 4] := by
      ext i j; fin_cases i; fin_cases j; simp [C, B, Matrix.mul_apply]; norm_num
    have hi : (!![-1 / 4] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![-4] :=
      Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp; norm_num)
    rw [this, hi]; ext i j; fin_cases i; fin_cases j; simp
  · intro r; refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [K, mulVec, dotProduct] <;> ring
  · intro r x; constructor <;> simp [K, dotProduct, Fin.sum_univ_two] <;> ring
  · intro r; rw [hinv2]; ext i; fin_cases i <;> simp [B, mulVec, dotProduct]

/-- `l19:ex:velocity` Regulating the velocity, `C = [0, 1]`: `Π` has equal first and third rows,
`det Π = 0`; the regulator equations are solvable iff `r = 0`; a constant velocity `r ≠ 0` held from
some time on makes the position and the input unbounded; the velocity can equal `r` on any interval;
and `C(A + BK)⁻¹B = ((A + BK)⁻¹B)₂ = 0` for every `K` with `A + BK` invertible.
DECISION: "can be made equal to `r` at an instant and even on an interval" is: for every `r` and
every interval `[t₁, t₂]` with `0 < t₁`, some piecewise-continuous input gives `ẏ = r` on it (from
any `x(0)`; `0 < t₁` leaves time to steer);
"the position grows without bound, … the input grows without bound": for `r ≠ 0`, every
piecewise-continuous `u` and solution with `x₂(t) = r` for all `t ≥ t₁` has `|x₁|`, `|u|` unbounded
on `[t₁, ∞)`; "the first row of `(A + BK)v = B` is `v₂ = 0`" is stated as `v₂ = 0`. -/
theorem velocity_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -0.2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let P3 : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (regMatrix A B C)
    P3 = !![0, 1, 0; -1, -0.2, 1; 0, 1, 0] ∧ P3 0 = P3 2 ∧ P3.det = 0 ∧
    (∀ r : ℝ, (∃ (xss : Fin 2 → ℝ) (uss : Fin 1 → ℝ),
      A *ᵥ xss + B *ᵥ uss = 0 ∧ C *ᵥ xss = ![r]) ↔ r = 0) ∧
    (∀ (r : ℝ) (xss : Fin 2 → ℝ) (uss : Fin 1 → ℝ), A *ᵥ xss + B *ᵥ uss = 0 → C *ᵥ xss = ![r] →
      xss 1 = 0 ∧ xss 1 = r) ∧
    (∀ (r t₁ : ℝ) (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin 2 → ℝ), r ≠ 0 → 0 ≤ t₁ →
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → (∀ t, t₁ ≤ t → x t 1 = r) →
      ¬ BddAbove ((fun t => |x t 0|) '' Set.Ici t₁) ∧ ¬ BddAbove ((fun t => |u t 0|) '' Set.Ici t₁))
          ∧
    (∀ (r t₁ t₂ : ℝ) (x₀ : Fin 2 → ℝ), 0 < t₁ → t₁ ≤ t₂ → ∃ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin 2 → ℝ),
      IsPiecewiseContinuous 0 u ∧ IsCTSolutionOn A B 0 u x ∧ x 0 = x₀ ∧
        ∀ t ∈ Set.Icc t₁ t₂, x t 1 = r) ∧
    ∀ K : Matrix (Fin 1) (Fin 2) ℝ, IsUnit (A + B * K).det →
      C * (A + B * K)⁻¹ * B = !![((A + B * K)⁻¹ * B) 1 0] ∧ ((A + B * K)⁻¹ * B) 1 0 = 0 ∧
        C * (A + B * K)⁻¹ * B = 0 := by
  intro A B C P3
  have hP3 : P3 = !![0, 1, 0; -1, -0.2, 1; 0, 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P3, A, B, C, regMatrix, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  have hAx : ∀ (v : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      (A *ᵥ v + B *ᵥ w) 0 = v 1 ∧ (A *ᵥ v + B *ᵥ w) 1 = -v 0 - 0.2 * v 1 + w 0 := by
    intro v w; simp [A, B, dotProduct, Fin.sum_univ_two]; ring
  have hCx : ∀ v : Fin 2 → ℝ, C *ᵥ v = ![v 1] := by
    intro v; ext i; fin_cases i; simp [C, mulVec, dotProduct]
  have hreg : ∀ (r : ℝ) (xss : Fin 2 → ℝ) (uss : Fin 1 → ℝ), A *ᵥ xss + B *ᵥ uss = 0 →
      C *ᵥ xss = ![r] → xss 1 = 0 ∧ xss 1 = r := by
    intro r xss uss h1 h2
    have h0 := congrFun h1 0
    rw [(hAx xss uss).1] at h0
    refine ⟨by simpa using h0, ?_⟩
    simpa [hCx] using congrFun h2 0
  refine ⟨hP3, by rw [hP3]; ext j; fin_cases j <;> rfl, by rw [hP3, det_fin_three]; norm_num,
    fun r => ⟨fun ⟨xss, uss, h1, h2⟩ => (hreg r xss uss h1 h2).1 ▸ (hreg r xss uss h1 h2).2 |>.symm,
      fun hr => ⟨0, 0, by simp, by rw [hCx]; ext i; fin_cases i; simp [hr]⟩⟩, hreg, ?_, ?_, ?_⟩
  · intro r t₁ u x hr ht₁ hu hx hconst
    -- x₀ grows linearly at continuity points
    have hd : ∀ s, t₁ < s → ContinuousWithinAt u (Set.Ici 0) s →
        HasDerivAt (fun τ => x τ 0) r s ∧ u s 0 = x s 0 + 0.2 * r := by
      intro s hs hc
      have hs0 : 0 < s := lt_of_le_of_lt ht₁ hs
      have h := (hx.2 s hs0.le hc).hasDerivAt (Ici_mem_nhds hs0)
      have h0 := hasDerivAt_pi.1 h 0
      have h1 := hasDerivAt_pi.1 h 1
      rw [(hAx _ _).1, hconst s hs.le] at h0
      rw [(hAx _ _).2, hconst s hs.le] at h1
      have hc1 : HasDerivAt (fun τ => x τ 1) 0 s :=
        (hasDerivAt_const s r).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioi_mem_nhds hs) fun τ hτ => hconst τ (le_of_lt hτ))
      have := h1.unique hc1
      exact ⟨h0, by linarith⟩
    have hlin : ∀ T, t₁ ≤ T → x T 0 = x t₁ 0 + r * (T - t₁) := by
      intro T hT
      obtain ⟨S, hc, -⟩ := hu T
      have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (fun τ => x τ 0) (fun _ => r)
        hT S.countable_toSet
        ((continuous_apply 0).comp_continuousOn (hx.1.mono fun τ hτ => le_trans ht₁ hτ.1))
        (fun s hs => (hd s hs.1.1 (hc s ⟨le_trans ht₁ hs.1.1.le, hs.1.2.le⟩ hs.2)).1)
        intervalIntegrable_const
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hFTC
      linarith
    have hbig : ∀ M : ℝ, ∃ T₀, t₁ ≤ T₀ ∧ ∀ T, T₀ ≤ T → M < |x T 0| := by
      intro M
      have hr' : 0 < |r| := abs_pos.2 hr
      have hq : 0 ≤ (|M| + |x t₁ 0| + 1) / |r| := by positivity
      refine ⟨t₁ + (|M| + |x t₁ 0| + 1) / |r|, by linarith, fun T hT => ?_⟩
      rw [hlin T (by linarith)]
      have h1 : |M| + |x t₁ 0| + 1 ≤ |r| * (T - t₁) := by
        exact (div_le_iff₀' hr').1 (by linarith)
      have h2 : |r| * (T - t₁) = |r * (T - t₁)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ T - t₁)]
      have h3 := abs_sub_abs_le_abs_sub (r * (T - t₁)) (-x t₁ 0)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h3
      linarith [le_abs_self M]
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨T₀, hT₀, h⟩ := hbig M
      exact absurd (hM ⟨T₀, hT₀, rfl⟩) (not_le.2 (h T₀ le_rfl))
    · rintro ⟨M, hM⟩
      obtain ⟨T₀, hT₀, h⟩ := hbig (M + |0.2 * r|)
      obtain ⟨S, hc, -⟩ := hu (T₀ + 2)
      obtain ⟨s, hs, hsS⟩ := ((Set.Ioo_infinite (by linarith : T₀ + 1 < T₀ + 2)).sdiff
        S.finite_toSet).nonempty
      have hs1 : t₁ < s := by linarith [hs.1]
      have hus := (hd s hs1 (hc s ⟨by linarith [hs.1], hs.2.le⟩ hsS)).2
      have := hM ⟨s, hs1.le, rfl⟩
      have h3 := h s (by linarith [hs.1])
      simp only at this
      rw [hus] at this
      have h4 : |x s 0| ≤ |x s 0 + 0.2 * r| + |0.2 * r| := by
        simpa using abs_add_le (x s 0 + 0.2 * r) (-(0.2 * r))
      linarith
  · intro r t₁ t₂ x₀ ht₁ _ht₂
    set c := (r - x₀ 1) / t₁ with hc
    set X₁ : ℝ → ℝ := fun t => x₀ 0 + x₀ 1 * t + c * (min t t₁ * t - min t t₁ ^ 2 / 2) with hX₁
    set X₂ : ℝ → ℝ := fun t => x₀ 1 + c * min t t₁ with hX₂
    set U : ℝ → ℝ := fun t => if t < t₁ then c + X₁ t + 0.2 * X₂ t
      else if t = t₁ then X₁ t + 0.2 * X₂ t + |c| + 1 else X₁ t + 0.2 * X₂ t with hU
    have hX₁c : Continuous X₁ := by fun_prop
    have hX₂c : Continuous X₂ := by fun_prop
    have hg₁ : Continuous fun τ => c + X₁ τ + 0.2 * X₂ τ := by fun_prop
    have hg₂ : Continuous fun τ => X₁ τ + 0.2 * X₂ τ := by fun_prop
    have hlo : ∀ t, t < t₁ →
        (X₁ =ᶠ[𝓝 t] fun τ => x₀ 0 + x₀ 1 * τ + c * (τ * τ - τ ^ 2 / 2)) ∧
        (X₂ =ᶠ[𝓝 t] fun τ => x₀ 1 + c * τ) ∧ (U =ᶠ[𝓝 t] fun τ => c + X₁ τ + 0.2 * X₂ τ) := by
      intro t ht
      have hm : ∀ᶠ τ in 𝓝 t, τ < t₁ := Iio_mem_nhds ht
      refine ⟨hm.mono fun τ hτ => ?_, hm.mono fun τ hτ => ?_, hm.mono fun τ hτ => ?_⟩
      · simp only [hX₁, min_eq_left hτ.le]
      · simp only [hX₂, min_eq_left hτ.le]
      · simp only [hU, hτ, ↓reduceIte]
    have hhi : ∀ t, t₁ < t →
        (X₁ =ᶠ[𝓝 t] fun τ => x₀ 0 + x₀ 1 * τ + c * (t₁ * τ - t₁ ^ 2 / 2)) ∧
        (X₂ =ᶠ[𝓝 t] fun _ => x₀ 1 + c * t₁) ∧ (U =ᶠ[𝓝 t] fun τ => X₁ τ + 0.2 * X₂ τ) := by
      intro t ht
      have hm : ∀ᶠ τ in 𝓝 t, t₁ < τ := Ioi_mem_nhds ht
      refine ⟨hm.mono fun τ hτ => ?_, hm.mono fun τ hτ => ?_, hm.mono fun τ hτ => ?_⟩
      · simp only [hX₁, min_eq_right hτ.le]
      · simp only [hX₂, min_eq_right hτ.le]
      · simp only [hU, not_lt.2 hτ.le, hτ.ne', ↓reduceIte]
    -- continuity of U away from t₁
    have hUc : ∀ t, t ≠ t₁ → ContinuousAt U t := by
      intro t ht
      rcases lt_or_gt_of_ne ht with h | h
      · exact hg₁.continuousAt.congr (hlo t h).2.2.symm
      · exact hg₂.continuousAt.congr (hhi t h).2.2.symm
    -- U is not right-continuous at t₁
    have hUt₁ : ¬ Tendsto U (𝓝[>] t₁) (𝓝 (U t₁)) := by
      intro h
      have h2 : Tendsto U (𝓝[>] t₁) (𝓝 (X₁ t₁ + 0.2 * X₂ t₁)) :=
        ((hg₂.tendsto t₁).mono_left nhdsWithin_le_nhds).congr'
          (eventually_nhdsWithin_of_forall fun τ (hτ : t₁ < τ) => by
            simp only [hU, not_lt.2 hτ.le, hτ.ne', ↓reduceIte])
      have := tendsto_nhds_unique h h2
      simp [hU] at this
      linarith [abs_nonneg c]
    -- derivatives away from t₁
    have hder : ∀ t, t ≠ t₁ → HasDerivAt X₁ (X₂ t) t ∧
        HasDerivAt X₂ (-X₁ t - 0.2 * X₂ t + U t) t := by
      intro t ht
      rcases lt_or_gt_of_ne ht with h | h
      · obtain ⟨e1, e2, e3⟩ := hlo t h
        have d1 : HasDerivAt (fun τ => x₀ 0 + x₀ 1 * τ + c * (τ * τ - τ ^ 2 / 2))
            (x₀ 1 + c * t) t := by
          have := (((hasDerivAt_id t).mul (hasDerivAt_id t)).sub
            ((hasDerivAt_pow 2 t).div_const 2)).const_mul c
          have h' := ((hasDerivAt_id t).const_mul (x₀ 1)).const_add (x₀ 0) |>.add this
          convert h' using 1
          · ext τ; simp
          · simp
        have d2 : HasDerivAt (fun τ => x₀ 1 + c * τ) c t := by
          simpa using ((hasDerivAt_id t).const_mul c).const_add (x₀ 1)
        refine ⟨d1.congr_of_eventuallyEq e1 |>.congr_deriv ?_,
          d2.congr_of_eventuallyEq e2 |>.congr_deriv ?_⟩
        · simp only [hX₂, min_eq_left h.le]
        · rw [e3.eq_of_nhds]; ring
      · obtain ⟨e1, e2, e3⟩ := hhi t h
        have d1 : HasDerivAt (fun τ => x₀ 0 + x₀ 1 * τ + c * (t₁ * τ - t₁ ^ 2 / 2))
            (x₀ 1 + c * t₁) t := by
          have h' := (((hasDerivAt_id t).const_mul (x₀ 1)).const_add (x₀ 0)).add
            ((((hasDerivAt_id t).const_mul t₁).sub_const (t₁ ^ 2 / 2)).const_mul c)
          convert h' using 1
          · ext τ; simp
          · simp
        refine ⟨d1.congr_of_eventuallyEq e1 |>.congr_deriv ?_,
          (hasDerivAt_const t _).congr_of_eventuallyEq e2 |>.congr_deriv ?_⟩
        · simp only [hX₂, min_eq_right h.le]
        · rw [e3.eq_of_nhds]; ring
    refine ⟨fun t _ => U t, fun t => ![X₁ t, X₂ t], ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro T
      refine ⟨{t₁}, fun t _ htS => ?_, fun s hs _ => ?_⟩
      · exact (continuousAt_pi.2 fun _ => hUc t (by simpa using htS)).continuousWithinAt
      · rw [Finset.mem_singleton] at hs; subst hs
        refine ⟨fun _ => ⟨fun _ => c + X₁ s + 0.2 * X₂ s, tendsto_pi_nhds.2 fun _ =>
          ((hg₁.tendsto s).mono_left nhdsWithin_le_nhds).congr'
            (eventually_nhdsWithin_of_forall fun τ (hτ : τ < s) => by
              simp only [hU, hτ, ↓reduceIte])⟩,
          ⟨fun _ => X₁ s + 0.2 * X₂ s, tendsto_pi_nhds.2 fun _ =>
          ((hg₂.tendsto s).mono_left nhdsWithin_le_nhds).congr'
            (eventually_nhdsWithin_of_forall fun τ (hτ : s < τ) => by
              simp only [hU, not_lt.2 hτ.le, hτ.ne', ↓reduceIte])⟩⟩
    · exact (continuous_pi fun i => by fin_cases i <;> simpa).continuousOn
    · intro t _ hcw
      have ht : t ≠ t₁ := by
        rintro rfl
        apply hUt₁
        exact (tendsto_pi_nhds.1 hcw.tendsto 0).mono_left
          (nhdsWithin_mono _ fun τ hτ => by simp only [Set.mem_Ici, Set.mem_Ioi] at *; linarith)
      obtain ⟨d1, d2⟩ := hder t ht
      have h0 : HasDerivAt (fun τ => ![X₁ τ, X₂ τ] 0)
          ((A *ᵥ ![X₁ t, X₂ t] + B *ᵥ fun _ => U t) 0) t := by
        rw [(hAx _ _).1]; simpa using d1
      have h1 : HasDerivAt (fun τ => ![X₁ τ, X₂ τ] 1)
          ((A *ᵥ ![X₁ t, X₂ t] + B *ᵥ fun _ => U t) 1) t := by
        rw [(hAx _ _).2]; simpa using d2
      exact (hasDerivAt_pi.2 fun i => by fin_cases i; exacts [h0, h1]).hasDerivWithinAt
    · ext i; fin_cases i <;> simp [hX₁, hX₂, min_eq_left ht₁.le]
    · intro t ht
      have : x₀ 1 + c * t₁ = r := by rw [hc]; field_simp; ring
      simpa [hX₂, min_eq_right ht.1] using this
  · intro K hK
    set M := A + B * K
    have hv : M * (M⁻¹ * B) = B := by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hK, Matrix.one_mul]
    have hrow := congrFun (congrFun hv 0) 0
    have hM0 : M 0 0 = 0 ∧ M 0 1 = 1 := by
      have h0v : (![0] : Fin 1 → ℝ) = 0 := by ext i; fin_cases i; rfl
      simp [M, A, B, h0v]
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM0.1, hM0.2, zero_mul, one_mul, zero_add] at hrow
    have hv1 : (M⁻¹ * B) 1 0 = 0 := by rw [hrow]; simp [B]
    have hC : C * M⁻¹ * B = !![(M⁻¹ * B) 1 0] := by
      rw [Matrix.mul_assoc]; ext i j; fin_cases i; fin_cases j; simp [C, Matrix.mul_apply]
    refine ⟨hC, hv1, ?_⟩
    rw [hC, hv1]; ext i j; fin_cases i; fin_cases j; rfl

/-- `l19:pro:offset` Steady-state offset: with `u = Kx + Nr`, `N = -(C(A + BK)⁻¹B)⁻¹` from the
nominal `(A, B, C)`, applied to `ẋ = A'x + B'u + Ed`, `y = C'x` with `A' + B'K` Hurwitz and constant
`r`, `d`: `y(t) → y_ss = -C'(A' + B'K)⁻¹B'Nr - C'(A' + B'K)⁻¹Ed`, and `y_ss = r` for every `r`, `d`
iff `C'(A' + B'K)⁻¹B'N = -I` and `C'(A' + B'K)⁻¹E = 0`.
DECISION: `p = m`; the nominal `C(A + BK)⁻¹B` is assumed invertible (`IsUnit det`), the case in
which Theorem l19:thm:feedforward defines `N`; `y_ss` is written as a function of `(r, d)`. -/
theorem offset (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : IsUnit (C * (A + B * K)⁻¹ * B).det)
    (hH : IsHurwitz (A' + B' * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C' * (A' + B' * K)⁻¹ * B' * N) *ᵥ r - (C' * (A' + B' * K)⁻¹ * E) *ᵥ d
    (∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolutionOn A' (Matrix.fromCols B' E) 0 (fun t => Sum.elim (K *ᵥ x t + N *ᵥ r) d) x →
      Tendsto (fun t => C' *ᵥ x t) atTop (𝓝 (yss r d))) ∧
    ((∀ r d, yss r d = r) ↔ C' * (A' + B' * K)⁻¹ * B' * N = -1 ∧ C' * (A' + B' * K)⁻¹ * E = 0) :=
  LinearSystems.feedforward_offset A A' B B' C C' E K hN hH

/-- `l19:pro:offset` (part: nominal) For the nominal plant (`A' = A`, `B' = B`, `C' = C`) the
offset is `y_ss - r = -C(A + BK)⁻¹Ed`, nonzero for some `d` unless `C(A + BK)⁻¹E = 0`.
DECISION: as `offset`; the nominal loop is assumed Hurwitz (the hypothesis of the main part). -/
theorem offset_nominal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : IsUnit (C * (A + B * K)⁻¹ * B).det)
    (hH : IsHurwitz (A + B * K)) :
    let N := -(C * (A + B * K)⁻¹ * B)⁻¹
    let yss : (Fin m → ℝ) → (Fin q → ℝ) → Fin m → ℝ := fun r d =>
      -(C * (A + B * K)⁻¹ * B * N) *ᵥ r - (C * (A + B * K)⁻¹ * E) *ᵥ d
    (∀ r d, yss r d - r = -(C * (A + B * K)⁻¹ * E) *ᵥ d) ∧
    ((∃ d, ∀ r, yss r d - r ≠ 0) ↔ C * (A + B * K)⁻¹ * E ≠ 0) :=
  LinearSystems.feedforward_offset_nominal A B C E K hN hH

/-- `l19:ex:msdoffset` Offset of the oscillator loop: with the stiffer spring `1.1`,
`A' + BK = [0, 1; -4.1, -2]`, `-C(A' + BK)⁻¹B = 1/4.1`, `y_ss = (4/4.1)r = (40/41)r ≈ 0.976r`, a
`2.4%`
shortfall; with the exact model and a constant force (`E = B`), `y_ss = r - C(A + BK)⁻¹Bd = r +
d/4`.
Raising the proportional gain reduces both offsets but never makes either zero.
DECISION: "raising the proportional gain" is the family `K = [k₁, k₂]` with `A + BK` Hurwitz
(`k₁ < 1`, `k₂ < 0.2`) and `N = -(C(A + BK)⁻¹B)⁻¹`, with the proportional gain `-k₁`: the stiffness
offset `|y_ss/r - 1|` and the force offset `|y_ss - r|/|d|` are strictly decreasing in `-k₁` and
never `0` (for `r ≠ 0`, `d ≠ 0`); the comments on natural frequency and control size are remarks. -/
theorem msdoffset_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -0.2]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1.1, -0.2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-3, -1.8]
    let N : Matrix (Fin 1) (Fin 1) ℝ := !![4]
    A' + B * K = !![0, 1; -4.1, -2] ∧ -(C * (A' + B * K)⁻¹ * B) = !![1 / 4.1] ∧
    (∀ r : ℝ, -(C * (A' + B * K)⁻¹ * B * N) *ᵥ ![r] = ![4 / 4.1 * r]) ∧
    (4 / 4.1 : ℝ) = 40 / 41 ∧ |(40 / 41 : ℝ) - 0.976| < 0.0005 ∧
    |(1 - 40 / 41 : ℝ) - 0.024| < 0.0005 ∧
    (∀ r d : ℝ, ![r] - (C * (A + B * K)⁻¹ * B) *ᵥ ![d] = ![r + d / 4]) ∧
    ∀ k₁ k₁' k₂ k₂' : ℝ, k₁ < 1 → k₂ < 0.2 → k₁' < 1 → k₂' < 0.2 →
      let Kf : ℝ → ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun a b => !![a, b]
      let Nf : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun a b =>
        -(C * (A + B * Kf a b)⁻¹ * B)⁻¹
      let stiff : ℝ → ℝ → ℝ := fun a b => (-(C * (A' + B * Kf a b)⁻¹ * B * Nf a b)) 0 0
      let force : ℝ → ℝ → ℝ := fun a b => (-(C * (A + B * Kf a b)⁻¹ * B)) 0 0
      stiff k₁ k₂ ≠ 1 ∧ force k₁ k₂ ≠ 0 ∧
      (k₁' < k₁ → |stiff k₁' k₂' - 1| < |stiff k₁ k₂ - 1| ∧ |force k₁' k₂'| < |force k₁ k₂|) := by
  intro A A' B C K N
  -- inverse of a companion-like 2×2 matrix
  have hinv : ∀ c d : ℝ, c ≠ 0 → (!![0, 1; c, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![-d / c, 1 / c; 1, 0] := by
    intro c d hc
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp; ring
  have hfam : ∀ a b e : ℝ, a - e ≠ 0 →
      (!![0, 1; -e, -0.2] : Matrix (Fin 2) (Fin 2) ℝ) + B * !![a, b] = !![0, 1; a - e, b - 0.2] ∧
      C * (!![0, 1; a - e, b - 0.2] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * B = !![1 / (a - e)] := by
    intro a b e hae
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [B] <;> ring
    · rw [hinv _ _ hae]; ext i j; fin_cases i; fin_cases j; simp [C, B, Matrix.mul_apply]
  have h1x1 : ∀ c : ℝ, c ≠ 0 → (!![c] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![1 / c] := by
    intro c hc
    exact Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp [hc])
  have hA : A = !![0, 1; -1, -0.2] := rfl
  have hA' : A' = !![0, 1; -1.1, -0.2] := rfl
  have hK : K = !![-3, -1.8] := rfl
  obtain ⟨hA'K, hCA'⟩ := hfam (-3) (-1.8) 1.1 (by norm_num)
  obtain ⟨hAK, hCA⟩ := hfam (-3) (-1.8) 1 (by norm_num)
  have e1 : (-3 : ℝ) - 1.1 = -4.1 := by norm_num
  have e2 : (-1.8 : ℝ) - 0.2 = -2 := by norm_num
  have e3 : (-3 : ℝ) - 1 = -4 := by norm_num
  rw [e1, e2] at hA'K hCA'
  rw [e3, e2] at hAK hCA
  rw [← hA', ← hK] at hA'K
  rw [show (!![0, 1; -1, -0.2] : Matrix (Fin 2) (Fin 2) ℝ) = A from rfl, ← hK] at hAK
  refine ⟨hA'K, ?_, ?_, by norm_num, by norm_num [abs_lt], by norm_num [abs_lt], ?_, ?_⟩
  · rw [hA'K, hCA']; ext i j; fin_cases i; fin_cases j; simp
  · intro r; rw [hA'K, hCA']; ext i; fin_cases i; simp [N, mulVec, dotProduct]; ring_nf; simp
  · intro r d; rw [hAK, hCA]; ext i; fin_cases i; simp; ring
  · intro k₁ k₁' k₂ k₂' hk₁ hk₂ hk₁' hk₂' Kf Nf stiff force
    have hst : ∀ a b, a < 1 → stiff a b = (a - 1) / (a - 1.1) := by
      intro a b ha
      obtain ⟨h1, h2⟩ := hfam a b 1.1 (by linarith)
      obtain ⟨h3, h4⟩ := hfam a b 1 (by linarith)
      simp only [stiff, Nf, Kf]
      rw [show (!![0, 1; -1.1, -0.2] : Matrix (Fin 2) (Fin 2) ℝ) = A' from rfl] at h1
      rw [show (!![0, 1; -1, -0.2] : Matrix (Fin 2) (Fin 2) ℝ) = A from rfl] at h3
      rw [h1, h2, h3, h4]
      have hne : 1 / (a - 1) ≠ 0 := one_div_ne_zero (by linarith)
      rw [h1x1 _ hne]
      simp; field_simp; ring
    have hfo : ∀ a b, a < 1 → force a b = 1 / (1 - a) := by
      intro a b ha
      obtain ⟨h3, h4⟩ := hfam a b 1 (by linarith)
      simp only [force, Kf]
      rw [show (!![0, 1; -1, -0.2] : Matrix (Fin 2) (Fin 2) ℝ) = A from rfl] at h3
      have h1' : 1 - a ≠ 0 := (by linarith : (0:ℝ) < 1 - a).ne'
      have h2' : -1 + a ≠ 0 := (by linarith : -1 + a < 0).ne
      rw [h3, h4]
      change -(1 / (a - 1)) = 1 / (1 - a)
      rw [← neg_sub, one_div_neg_eq_neg_one_div, neg_neg]
    rw [hst _ _ hk₁, hfo _ _ hk₁, hst _ _ hk₁', hfo _ _ hk₁']
    have p1 : 0 < 1 - k₁ := by linarith
    have p2 : 0 < 1.1 - k₁ := by linarith
    have p1' : 0 < 1 - k₁' := by linarith
    have p2' : 0 < 1.1 - k₁' := by linarith
    have s1 : ∀ a : ℝ, a < 1 → (a - 1) / (a - 1.1) - 1 = -(0.1 / (1.1 - a)) := by
      intro a ha
      have h1' : a - 1.1 ≠ 0 := (by linarith : a - 1.1 < 0).ne
      have h2' : 1.1 - a ≠ 0 := (by linarith : (0:ℝ) < 1.1 - a).ne'
      field_simp; ring
    refine ⟨?_, by positivity, fun hlt => ?_⟩
    · intro h; have := s1 k₁ hk₁; rw [h, sub_self] at this
      have : (0 : ℝ) < 0.1 / (1.1 - k₁) := by positivity
      linarith
    · rw [s1 _ hk₁, s1 _ hk₁', abs_neg, abs_neg, abs_of_pos (by positivity),
        abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos (by positivity)]
      constructor
      · exact div_lt_div_of_pos_left (by norm_num) p2 (by linarith)
      · exact one_div_lt_one_div_of_lt p1 (by linarith)

/-- `l19:def:integral` Integrator-augmented plant: state `x̄ = (x, σ) ∈ ℝ^{n+p}`, dynamics
`x̄' = Āx̄ + B̄u + Ēd + R̄r` with `Ā = [A, 0; C, 0]`, `B̄ = [B; 0]`, `Ē = [E; 0]`, `R̄ = [0; -I]`,
i.e.
`ẋ = Ax + Bu + Ed`, `σ̇ = Cx - r`; integral state feedback `u = Kx + K_σσ = K̄x̄`, `K̄ = [K, K_σ]`;
the
closed loop `x̄' = (Ā + B̄K̄)x̄ + Ēd + R̄r`.
DECISION: named objects; the content is the block identities (augmented matrices re-indexed to
`Fin (n + p)`, `x̄ = Fin.append x σ`). -/
theorem integral_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Kσ : Matrix (Fin m) (Fin p) ℝ) (x : Fin n → ℝ) (σ : Fin p → ℝ) (u : Fin m → ℝ)
    (d : Fin q → ℝ) (r : Fin p → ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    Ab *ᵥ Fin.append x σ + Bb *ᵥ u + Eb *ᵥ d + Rb *ᵥ r =
      Fin.append (A *ᵥ x + B *ᵥ u + E *ᵥ d) (C *ᵥ x - r) ∧
    Kb *ᵥ Fin.append x σ = K *ᵥ x + Kσ *ᵥ σ ∧
    (Ab + Bb * Kb) *ᵥ Fin.append x σ + Eb *ᵥ d + Rb *ᵥ r =
      Ab *ᵥ Fin.append x σ + Bb *ᵥ (Kb *ᵥ Fin.append x σ) + Eb *ᵥ d + Rb *ᵥ r :=
  LinearSystems.integral_controller_closed_loop A B C E K Kσ x σ u d r

/-- `l19:thm:augctrb` Controllability of the augmented pair: (i) `(Ā, B̄)` is controllable iff
`(A, B)` is controllable and `rank Π = n + p`; (ii) `(Ā, B̄)` is stabilizable iff `(A, B)` is
stabilizable and `rank Π = n + p`. In either case `m ≥ p` is necessary.
DECISION: `Ā`, `B̄` re-indexed to `Fin (n + p)`; "necessary" is an implication from (i)'s and (ii)'s
left-hand sides. -/
theorem augctrb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    ((∀ T, 0 < T → ControllableOn Ab Bb T) ↔
      (∀ T, 0 < T → ControllableOn A B T) ∧ (regMatrix A B C).rank = n + p) ∧
    (IsStabilizable Ab Bb ↔ IsStabilizable A B ∧ (regMatrix A B C).rank = n + p) ∧
    ((∀ T, 0 < T → ControllableOn Ab Bb T) → p ≤ m) ∧ (IsStabilizable Ab Bb → p ≤ m) :=
  LinearSystems.integral_augmented_controllable_iff A B C

/-- `l19:thm:integral` Integral action: if `Ā + B̄K̄` is Hurwitz then for every constant `r`, `d`
and
every initial condition `x → x_ss`, `σ → σ_ss`, `u → u_ss`, `y → r` exponentially, `(x_ss, σ_ss)`
the
unique closed-loop equilibrium; the same holds for every plant `(A', B', C', E')` with `Ā' + B̄'K̄`
Hurwitz. Such a gain exists iff `(A, B)` is stabilizable and `rank Π = n + p`; the eigenvalues of
`Ā + B̄K̄` can be placed arbitrarily iff `(A, B)` is controllable and `rank Π = n + p`.
DECISION: the closed loop is Definition l19:def:integral's, `x̄' = (Ā + B̄K̄)x̄ + Ēd + R̄r`, as an
`IsCTSolutionOn` with input `(d, r)`; `u = K̄x̄`; the convergence part is stated for an arbitrary
plant
`(A', B', C', E')` (the nominal plant is the case `A' = A`, …); placement is Ch. 17's
(`IsConjClosed` lists of length `n + p`). -/
theorem integral_action (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin p) (Fin n) ℝ) (E' : Matrix (Fin n) (Fin q) ℝ) :
    let Abar : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℝ →
        Matrix (Fin (n + p)) (Fin (n + p)) ℝ := fun A C =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bbar : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin (n + p)) (Fin m) ℝ := fun B =>
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E' 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    (∀ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsHurwitz (Abar A' C' + Bbar B' * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ),
        (∃! xbss : Fin (n + p) → ℝ, (Abar A' C' + Bbar B' * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0) ∧
        ∀ xbss : Fin (n + p) → ℝ, (Abar A' C' + Bbar B' * Kb) *ᵥ xbss + Eb *ᵥ d + Rb *ᵥ r = 0 →
        ∀ xb : ℝ → Fin (n + p) → ℝ,
          IsCTSolutionOn (Abar A' C' + Bbar B' * Kb) (Matrix.fromCols Eb Rb) 0
            (fun _ => Sum.elim d r) xb →
          (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            Real.sqrt ((xb t - xbss) ⬝ᵥ (xb t - xbss)) ≤ c * Real.exp (-α * t)) ∧
          (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            Real.sqrt ((Kb *ᵥ xb t - Kb *ᵥ xbss) ⬝ᵥ (Kb *ᵥ xb t - Kb *ᵥ xbss)) ≤
              c * Real.exp (-α * t)) ∧
          ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
            Real.sqrt ((C' *ᵥ (fun i => xb t (Fin.castAdd p i)) - r) ⬝ᵥ
              (C' *ᵥ (fun i => xb t (Fin.castAdd p i)) - r)) ≤ c * Real.exp (-α * t)) ∧
    ((∃ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsHurwitz (Abar A C + Bbar B * Kb)) ↔
      IsStabilizable A B ∧ (regMatrix A B C).rank = n + p) ∧
    ((∀ μ : Fin (n + p) → ℂ, IsConjClosed μ → ∃ Kb : Matrix (Fin m) (Fin (n + p)) ℝ,
        (toℂ (Abar A C + Bbar B * Kb)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ↔
      (∀ T, 0 < T → ControllableOn A B T) ∧ (regMatrix A B C).rank = n + p) :=
  LinearSystems.integral_action_regulation A A' B B' C C' E'

/-- Helper (no book label, l19:ex:msdintegral): the eigenvalues of the perturbed closed loop
`[0 1 0; -12.1 -6 -8; 1 0 0]` are `≈ -1.47, -2.26 ± 0.56i`, real and imaginary parts within `0.005`.
The real root lies in `[-1.4725, -1.4715]` (intermediate value theorem); the other two are the roots
of the quadratic cofactor. -/
lemma msdintegral_eigenvalues :
    ∃ μ : Fin 3 → ℂ,
      (toℂ (!![0, 1, 0; -12.1, -6, -8; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)).charpoly =
        ∏ i, (X - Polynomial.C (μ i)) ∧
      |(μ 0).re - (-1.47)| < 0.005 ∧ |(μ 0).im| < 0.005 ∧
      |(μ 1).re - (-2.26)| < 0.005 ∧ |(μ 1).im - 0.56| < 0.005 ∧
      |(μ 2).re - (-2.26)| < 0.005 ∧ |(μ 2).im - (-0.56)| < 0.005 := by
  set Mp : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -12.1, -6, -8; 1, 0, 0]
  have hcp : Mp.charpoly = X ^ 3 + Polynomial.C 6 * X ^ 2 + Polynomial.C 12.1 * X +
      Polynomial.C 8 := by
    rw [charpoly_fin_three_eq]
    simp [Mp, det_fin_three]
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Set.Icc (-1.4725 : ℝ) (-1.4715),
      a ^ 3 + 6 * a ^ 2 + 12.1 * a + 8 = 0 := by
    have hc : ContinuousOn (fun x : ℝ => x ^ 3 + 6 * x ^ 2 + 12.1 * x + 8)
        (Set.Icc (-1.4725) (-1.4715)) := by fun_prop
    exact intermediate_value_Icc (by norm_num) hc ⟨by norm_num, by norm_num⟩
  obtain ⟨ha1, ha2⟩ := ha
  set b : ℝ := 6 + a with hb
  set c₀ : ℝ := 12.1 + a * b with hc₀
  have hpos : 0.3086 < c₀ - b ^ 2 / 4 ∧ c₀ - b ^ 2 / 4 < 0.3095 := by
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 ha2)]
  set s : ℝ := Real.sqrt (c₀ - b ^ 2 / 4) with hs
  have hs2 : s ^ 2 = c₀ - b ^ 2 / 4 := Real.sq_sqrt (by linarith [hpos.1])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsb : 0.555 < s ∧ s < 0.565 := by constructor <;> nlinarith [hpos.1, hpos.2]
  set p : ℂ := (-(b / 2) : ℝ) + (s : ℂ) * Complex.I with hp
  set q : ℂ := (-(b / 2) : ℝ) - (s : ℂ) * Complex.I with hq
  have e1 : (a : ℂ) + p + q = -6 := by
    simp only [hp, hq, hb]; push_cast; ring
  have e2 : (a : ℂ) * p + a * q + p * q = ((12.1 : ℝ) : ℂ) := by
    have hI : (s : ℂ) * Complex.I * ((s : ℂ) * Complex.I) = -((s : ℂ) ^ 2) := by
      rw [show (s : ℂ) * Complex.I * ((s : ℂ) * Complex.I) = (s : ℂ) ^ 2 * (Complex.I * Complex.I)
        by ring, Complex.I_mul_I]; ring
    have : (a : ℂ) * p + a * q + p * q = ((-(a * b) + b ^ 2 / 4 + s ^ 2 : ℝ) : ℂ) := by
      simp only [hp, hq]; push_cast
      linear_combination (-1 : ℂ) * hI
    rw [this, hs2, hc₀]; push_cast; ring
  have e3 : (a : ℂ) * p * q = -8 := by
    have : (a : ℂ) * p * q = ((a * (b ^ 2 / 4 + s ^ 2)) : ℝ) := by
      simp only [hp, hq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [this, hs2, hc₀, hb]
    rw [show a * ((6 + a) ^ 2 / 4 + (12.1 + a * (6 + a) - (6 + a) ^ 2 / 4)) = -8 by
      linear_combination hfa]
    push_cast; ring
  refine ⟨![(a : ℂ), p, q], ?_, ?_⟩
  · rw [charpoly_toℂ_eq_map_ofRealHom, hcp, Fin.prod_univ_three]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Complex.ofRealHom_eq_coe, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have key : (X - Polynomial.C (a : ℂ)) * (X - Polynomial.C p) * (X - Polynomial.C q) =
        X ^ 3 - Polynomial.C ((a : ℂ) + p + q) * X ^ 2 +
          Polynomial.C ((a : ℂ) * p + a * q + p * q) * X - Polynomial.C ((a : ℂ) * p * q) := by
      simp only [map_add, map_mul]; ring
    rw [key, e1, e2, e3]
    simp only [map_neg]
    push_cast
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hp, hq, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> norm_num <;>
      nlinarith [hsb.1, hsb.2, ha1, ha2]

/-- `l19:ex:msdintegral` Integral control of the oscillator: `Ā`, `B̄`, `Ē`, `R̄`; `𝒞(Ā, B̄)` and
`det 𝒞 = -1`; the closed-loop matrix and characteristic polynomial for `K̄ = [k₁, k₂, k₃]`;
placement
at `-2` gives `K̄ = [-11, -5.8, -8]` (also Ackermann's gain); the PID law with `σ = ∫₀ᵗ(y - r)`; the
nominal step response from rest, `ẏ ≥ 0`, no overshoot, `y(1) ≈ 0.32r`, `y(2) ≈ 0.76r`,
`y(3) ≈ 0.94r`, `σ_ss = -3r/2`, `u_ss = r`; for the stiffer spring with a force `d`, eigenvalues
`≈ -1.47, -2.26 ± 0.56i` and the equilibrium `y = r`, `ẏ = 0`, `σ = -121r/80 + d/8`, `u = 1.1r - d`.
DECISION: matrices on `Fin 3` (`x̄ = (y, ẏ, σ)`); "rises monotonically … without overshoot" for
`r > 0` (`ẏ ≥ 0`, `y ≤ r`); the approximate eigenvalues are a list `μ` with
`(toℂ M).charpoly = ∏ (X - μᵢ)` and the real part and the imaginary part of each `μᵢ` within `0.005`
of the printed value (two-decimal rounding); the perturbed
equilibrium is the limit of every closed-loop solution; the remarks on PID and sensitivity are not
formalized. -/
theorem msdintegral_example :
    let Ab : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, -0.2, 0; 1, 0, 0]
    let Bb : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
    let Rb : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; -1]
    let Kb : Matrix (Fin 1) (Fin 3) ℝ := !![-11, -5.8, -8]
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -12, -6, -8; 1, 0, 0]
    let Mp : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -12.1, -6, -8; 1, 0, 0]
    let 𝒞 : Matrix (Fin 3) (Fin 3) ℝ := (ctrbMatrix Ab Bb).submatrix id (fun j => (j, (0 : Fin 1)))
    let y : ℝ → ℝ → ℝ := fun r t => r * (1 - Real.exp (-2 * t) * (1 + 2 * t + 2 * t ^ 2))
    Ab = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (!![0, 1; -1, -0.2] : Matrix (Fin 2) (Fin 2) ℝ) 0
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    Rb = Matrix.reindex finSumFinEquiv (Equiv.refl _)
      (Matrix.fromRows (0 : Matrix (Fin 2) (Fin 1) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    𝒞 = !![0, 1, -0.2; 1, -0.2, -0.96; 0, 0, 1] ∧ 𝒞.det = -1 ∧
    (∀ T, 0 < T → ControllableOn Ab Bb T) ∧
    (∀ k₁ k₂ k₃ : ℝ, Ab + Bb * !![k₁, k₂, k₃] = !![0, 1, 0; k₁ - 1, k₂ - 0.2, k₃; 1, 0, 0] ∧
      (Ab + Bb * !![k₁, k₂, k₃]).charpoly =
        X ^ 3 - Polynomial.C (k₂ - 0.2) * X ^ 2 - Polynomial.C (k₁ - 1) * X - Polynomial.C k₃) ∧
    (X + 2 : ℝ[X]) ^ 3 = X ^ 3 + 6 * X ^ 2 + 12 * X + 8 ∧
    (∀ k₁ k₂ k₃ : ℝ, (Ab + Bb * !![k₁, k₂, k₃]).charpoly = (X + 2) ^ 3 ↔
      k₁ = -11 ∧ k₂ = -5.8 ∧ k₃ = -8) ∧
    Ab + Bb * Kb = M ∧
    Kb = -((ccfB 1 : Matrix (Fin 3) (Fin 1) ℝ).transpose * 𝒞⁻¹ * Polynomial.aeval Ab ((X + 2 : ℝ[X])
        ^ 3)) ∧
    (∀ (r : ℝ) (xb : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn M Rb 0 (fun _ => ![r]) xb → xb 0 2 = 0 → ∀ t, 0 ≤ t →
        (Kb *ᵥ xb t) 0 = -11 * xb t 0 - 5.8 * xb t 1 - 8 * ∫ τ in (0)..t, (xb τ 0 - r)) ∧
    (∀ (r : ℝ) (xb : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn M Rb 0 (fun _ => ![r]) xb → xb 0 = 0 → ∀ t, 0 ≤ t →
        xb t 0 = y r t ∧ xb t 1 = 4 * r * t ^ 2 * Real.exp (-2 * t) ∧
        xb t 2 = -(3 / 2) * r + (1 / 2) * r * Real.exp (-2 * t) * (3 + 4 * t + 2 * t ^ 2)) ∧
    (∀ r t : ℝ, 0 < r → 0 ≤ t → 0 ≤ 4 * r * t ^ 2 * Real.exp (-2 * t) ∧ y r t ≤ r) ∧
    (∀ r : ℝ, 0 < r → |y r 1 / r - 0.32| < 0.005 ∧ |y r 2 / r - 0.76| < 0.005 ∧
      |y r 3 / r - 0.94| < 0.005) ∧
    (∀ r : ℝ, Tendsto (fun t => -(3 / 2) * r + (1 / 2) * r * Real.exp (-2 * t) *
        (3 + 4 * t + 2 * t ^ 2)) atTop (𝓝 (-(3 / 2) * r)) ∧
      Kb *ᵥ ![r, 0, -(3 / 2) * r] = ![r] ∧ -11 * r - 8 * (-(3 / 2) * r) = r ∧
      -8 * (-(3 / 2) * r) = 12 * r) ∧
    (∃ μ : Fin 3 → ℂ, (toℂ Mp).charpoly = ∏ i, (X - Polynomial.C (μ i)) ∧
      |(μ 0).re - (-1.47)| < 0.005 ∧ |(μ 0).im| < 0.005 ∧
      |(μ 1).re - (-2.26)| < 0.005 ∧ |(μ 1).im - 0.56| < 0.005 ∧
      |(μ 2).re - (-2.26)| < 0.005 ∧ |(μ 2).im - (-0.56)| < 0.005) ∧ IsHurwitz Mp ∧
    ∀ (r d : ℝ) (xb : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn Mp (Matrix.fromCols Bb Rb) 0 (fun _ => Sum.elim ![d] ![r]) xb →
      Tendsto xb atTop (𝓝 ![r, 0, -(121 / 80) * r + (1 / 8) * d]) ∧
      Kb *ᵥ ![r, 0, -(121 / 80) * r + (1 / 8) * d] = ![1.1 * r - d] ∧
      -(121 / 80) * r + (1 / 8) * d = -1.5125 * r + 0.125 * d := by
  intro Ab Bb Rb Kb M Mp 𝒞 y
  have h𝒞 : 𝒞 = !![0, 1, -0.2; 1, -0.2, -0.96; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [𝒞, ctrbMatrix, Ab, Bb, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have h𝒞det : 𝒞.det = -1 := by rw [h𝒞, det_fin_three]; norm_num
  have h𝒞inv : 𝒞⁻¹ = !![0.2, 1, 1; 1, 0, 0.2; 0, 0, 1] := by
    rw [h𝒞]; refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  have hfam : ∀ k₁ k₂ k₃ : ℝ,
      Ab + Bb * !![k₁, k₂, k₃] = !![0, 1, 0; k₁ - 1, k₂ - 0.2, k₃; 1, 0, 0] := by
    intro k₁ k₂ k₃
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ab, Bb] <;> ring
  have hcp : ∀ k₁ k₂ k₃ : ℝ, (Ab + Bb * !![k₁, k₂, k₃]).charpoly =
      X ^ 3 - Polynomial.C (k₂ - 0.2) * X ^ 2 - Polynomial.C (k₁ - 1) * X - Polynomial.C k₃ := by
    intro k₁ k₂ k₃
    rw [hfam, charpoly_fin_three_eq]
    simp [det_fin_three]
    ring
  have hX3 : (X + 2 : ℝ[X]) ^ 3 = X ^ 3 + 6 * X ^ 2 + 12 * X + 8 := by ring
  have hMpH : IsHurwitz Mp := by
    have hcp : Mp.charpoly = X ^ 3 + Polynomial.C 6 * X ^ 2 + Polynomial.C 12.1 * X +
        Polynomial.C 8 := by
      rw [charpoly_fin_three_eq]
      simp [Mp, det_fin_three]
    exact isHurwitz_of_charpoly_cubic Mp 6 12.1 8 hcp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨?_, ?_, h𝒞, h𝒞det, ?_, fun k₁ k₂ k₃ => ⟨hfam k₁ k₂ k₃, hcp k₁ k₂ k₃⟩, hX3, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Ab, finSumFinEquiv] <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Rb, finSumFinEquiv] <;> rfl
  · intro T hT
    rw [controllableOn_iff_rank_ctrb _ _ hT]
    have hrk : 𝒞.rank = 3 := by
      rw [Matrix.rank_of_isUnit]; · simp
      rw [Matrix.isUnit_iff_isUnit_det, h𝒞det]; norm_num
    rw [← Matrix.rank_submatrix (ctrbMatrix Ab Bb) (Equiv.refl _)
      (Equiv.prodUnique (Fin 3) (Fin 1)).symm]
    exact hrk
  · intro k₁ k₂ k₃
    have hX3' : (X + 2 : ℝ[X]) ^ 3 = X ^ 3 + Polynomial.C 6 * X ^ 2 + Polynomial.C 12 * X +
        Polynomial.C 8 := by simp only [map_ofNat]; ring
    rw [hcp]
    constructor
    · rw [hX3']
      intro h
      have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
      have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
      have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) h
      simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, -map_sub,
        Polynomial.coeff_C_mul] at h0 h1 h2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rw [hX3]
      rintro ⟨rfl, rfl, rfl⟩
      rw [show (-5.8 : ℝ) - 0.2 = -6 by norm_num, show (-11 : ℝ) - 1 = -12 by norm_num]
      simp only [map_neg, map_ofNat]
      ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Ab, Bb, Kb, M] <;> norm_num
  · rw [h𝒞inv]
    have hA : Polynomial.aeval Ab ((X + 2 : ℝ[X]) ^ 3) =
        !![2.2, 9.84, 0; -9.84, 0.232, 0; 11, 5.8, 8] := by
      simp only [map_pow, map_add, Polynomial.aeval_X, map_ofNat]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ab, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.ofNat_apply] <;> norm_num
    rw [hA]
    ext i j; fin_cases i; fin_cases j <;>
      simp [Kb, ccfB, Matrix.mul_apply, Fin.sum_univ_three]
  · intro r xb hx h0 t ht
    have hder : ∀ s, 0 < s → HasDerivAt (fun τ => xb τ 2) (xb s 0 - r) s := by
      intro s hs
      have h := hasDerivAt_pi.1 ((hx.2 s hs.le continuousWithinAt_const).hasDerivAt
        (Ici_mem_nhds hs)) 2
      convert h using 1
      simp [M, Rb, dotProduct, Fin.sum_univ_three]; ring
    have hc : ContinuousOn (fun τ => xb τ 0 - r) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact ((continuous_apply 0).comp_continuousOn
        (hx.1.mono Set.Icc_subset_Ici_self)).sub continuousOn_const
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((continuous_apply 2).comp_continuousOn (hx.1.mono Set.Icc_subset_Ici_self))
      (fun s hs => (hder s hs.1).hasDerivWithinAt) (hc.intervalIntegrable)
    simp only [Function.comp_def, h0, sub_zero] at hFTC
    rw [hFTC]
    simp [Kb, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · intro r xb hx h0
    have hE : ∀ s : ℝ, HasDerivAt (fun t => Real.exp (-2 * t)) (-2 * Real.exp (-2 * s)) s := by
      intro s
      have := ((hasDerivAt_id' s).const_mul (-2)).exp
      convert this using 1; ring
    have hpoly : ∀ (a b c s : ℝ),
        HasDerivAt (fun t => a + b * t + c * t ^ 2) (b + 2 * c * s) s := by
      intro a b c s
      refine ((((hasDerivAt_id' s).const_mul b).const_add a).add
        ((hasDerivAt_pow 2 s).const_mul c)).congr_deriv ?_
      simp; ring
    set z : ℝ → Fin 3 → ℝ := fun t => ![y r t, 4 * r * t ^ 2 * Real.exp (-2 * t),
      -(3 / 2) * r + (1 / 2) * r * Real.exp (-2 * t) * (3 + 4 * t + 2 * t ^ 2)] with hzdef
    have hzd : ∀ s : ℝ, HasDerivAt z (M *ᵥ z s + Rb *ᵥ ![r]) s := by
      intro s
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have := ((hE s).mul (hpoly 1 2 2 s)).const_mul r |>.const_sub r
        convert this using 1
        · funext t; simp [z, y]; ring
        · simp [z, y, M, Rb]; ring
      · have := ((hE s).mul (hpoly 0 0 (4 * r) s))
        convert this using 1
        · funext t; simp [z]; ring
        · simp [z, y, M, Rb]; ring
      · have := (((hE s).mul (hpoly 3 4 2 s)).const_mul ((1 / 2) * r)).const_add (-(3 / 2) * r)
        convert this using 1
        · funext t; simp [z]; ring
        · simp [z, y, M, Rb]; ring
    have hz : IsCTSolutionOn M Rb 0 (fun _ => ![r]) z :=
      ⟨fun s _ => (hzd s).continuousAt.continuousWithinAt,
        fun s _ _ => (hzd s).hasDerivWithinAt⟩
    have heq := eq_of_isCTSolutionOn_of_eq_at (isPiecewiseContinuous_const' 0 ![r]) hx hz
      (by rw [h0]; ext i; fin_cases i <;> simp [z, y]; ring)
    intro t ht
    rw [heq t ht]
    simp [z]
  · intro r t hr ht
    refine ⟨by positivity, ?_⟩
    have : 0 ≤ r * (Real.exp (-2 * t) * (1 + 2 * t + 2 * t ^ 2)) := by positivity
    simp only [y]; nlinarith
  · intro r hr
    have he1 := Real.exp_one_gt_d9
    have he2 := Real.exp_one_lt_d9
    obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (-2) := ⟨_, rfl⟩
    have hEpos : 0 < E := hEdef ▸ Real.exp_pos _
    have hEe : E * Real.exp 1 ^ 2 = 1 := by
      rw [hEdef, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hsq1 : 7.38905 < Real.exp 1 ^ 2 := by nlinarith
    have hsq2 : Real.exp 1 ^ 2 < 7.38906 := by nlinarith
    have hE1 : E < 0.135336 := by nlinarith
    have hE2 : 0.135334 < E := by nlinarith
    have hy : ∀ t : ℝ, y r t / r = 1 - Real.exp (-2 * t) * (1 + 2 * t + 2 * t ^ 2) := by
      intro t; simp only [y]; field_simp
    have h1 : Real.exp (-2 * 1) = E := by rw [hEdef]; norm_num
    have h2 : Real.exp (-2 * 2) = E ^ 2 := by
      rw [hEdef, ← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp (-2 * 3) = E ^ 3 := by
      rw [hEdef, ← Real.exp_nat_mul]; norm_num
    rw [hy, hy, hy, h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> nlinarith
  · intro r
    have hk : ∀ k : ℕ, Tendsto (fun t : ℝ => t ^ k * Real.exp (-2 * t)) atTop (𝓝 0) := by
      intro k
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul ((1 / 2) ^ k)
      rw [mul_zero] at h
      refine h.congr fun t => ?_
      simp only [Function.comp_apply, id]
      have h2k : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [mul_pow, neg_mul]
      linear_combination (t ^ k * Real.exp (-(2 * t))) * h2k
    refine ⟨?_, ?_, by ring, by ring⟩
    · have := ((((hk 0).const_mul 3).add ((hk 1).const_mul 4)).add ((hk 2).const_mul 2)).const_mul
        ((1 / 2) * r) |>.const_add (-(3 / 2) * r)
      simp only [mul_zero, add_zero] at this
      refine this.congr fun t => ?_
      ring
    · ext i; fin_cases i; simp [Kb, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · exact msdintegral_eigenvalues
  · exact hMpH
  · intro r d xb hx
    set xe : Fin 3 → ℝ := ![r, 0, -(121 / 80) * r + (1 / 8) * d]
    have hlim := tendsto_isCTSolutionOn_const Mp hMpH (Matrix.fromCols Bb Rb)
      (Sum.elim ![d] ![r]) xb hx
    have heq : Mp *ᵥ xe + Matrix.fromCols Bb Rb *ᵥ Sum.elim ![d] ![r] = 0 := by
      ext i; fin_cases i <;>
        simp [xe, Mp, Bb, Rb, mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type]
      ring
    have hval : -(Mp⁻¹ *ᵥ (Matrix.fromCols Bb Rb *ᵥ Sum.elim ![d] ![r])) = xe := by
      rw [eq_neg_of_add_eq_zero_right heq, mulVec_neg, neg_neg, mulVec_mulVec,
        nonsing_inv_mul _ (isUnit_det_of_isHurwitz hMpH), one_mulVec]
    refine ⟨hval ▸ hlim, ?_, by ring⟩
    ext i; fin_cases i; simp [Kb, xe, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- `l19:def:obsintegral` Observer-based integral controller: `x̂' = Ax̂ + Bu + L(y - Cx̂)`,
`σ̇ = y - r`, `u = Kx̂ + K_σσ`, a linear system of order `n + p` with state `(x̂, σ)`, input `(y,
r)` and
output `u`.
DECISION: a name; the content is the eliminated form: state matrix
`[A + BK - LC, BK_σ; 0, 0]`, input matrix `[L, 0; I, -I]`, output matrix `[K, K_σ]` (on
`Fin n ⊕ Fin p`, input `Fin p ⊕ Fin p`). -/
theorem obsintegral_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (xh : Fin n → ℝ) (σ : Fin p → ℝ) (y r : Fin p → ℝ) :
    let u := K *ᵥ xh + Kσ *ᵥ σ
    Matrix.fromBlocks (A + B * K - L * C) (B * Kσ) 0 0 *ᵥ Sum.elim xh σ +
        Matrix.fromBlocks L 0 1 (-1) *ᵥ Sum.elim y r =
      Sum.elim (A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh)) (y - r) ∧
    Matrix.fromCols K Kσ *ᵥ Sum.elim xh σ = u :=
  LinearSystems.observer_integral_controller_closed_loop A B C K Kσ L xh σ y r

/-- `l19:pro:obsseparation` Separation with integral action: in the coordinates
`(x̄, x̃) = (x, σ, x̂ - x)` the closed loop is
`[x̄; x̃]' = [Ā + B̄K̄, B̄K; 0, A - LC][x̄; x̃] + [Ē; -E]d + [R̄; 0]r`; its eigenvalues are those of
`Ā + B̄K̄` together with those of `A - LC`; if both are Hurwitz then for every constant `r`, `d` and
every initial condition `y → r` and `x̃ → x̃_ss = (A - LC)⁻¹Ed`; `y → r` holds for every plant
`(A', B', C', E')` for which the closed loop remains Hurwitz.
DECISION: the closed loop is the plant (input `u = Kx̂ + K_σσ`, `d`), the observer
`IsCTSolutionOn (A - LC) [B, L] (u, y)` and the integrator `σ̇ = y - r`, all from `0`; the
coordinate claim is the derivative of `(x̄, x̃)` for `t ≥ 0`; the perturbed closed-loop matrix is
written in the coordinates `(x, x̂, σ)`; "nonzero in general" is a remark. -/
theorem obsseparation (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin p) (Fin n) ℝ) (E E' : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Kσ : Matrix (Fin m) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let Ab : Matrix (Fin (n + p)) (Fin (n + p)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 0)
    let Bb : Matrix (Fin (n + p)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    let Kb : Matrix (Fin m) (Fin (n + p)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ)
    let Mcl := Matrix.fromBlocks (Ab + Bb * Kb) (Bb * K) 0 (A - L * C)
    let e : Fin n ⊕ (Fin n ⊕ Fin p) ≃ Fin (n + (n + p)) :=
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
    let Mpert : Matrix (Fin (n + (n + p))) (Fin (n + (n + p))) ℝ := Matrix.reindex e e
      (Matrix.fromBlocks A' (Matrix.fromCols (B' * K) (B' * Kσ)) (Matrix.fromRows (L * C') C')
        (Matrix.fromBlocks (A + B * K - L * C) (B * Kσ) 0 0))
    (∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
      IsCTSolutionOn A (Matrix.fromCols B E) 0
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x →
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C *ᵥ x t)) xh →
      IsCTSolutionOn 0 (1 : Matrix (Fin p) (Fin p) ℝ) 0 (fun t => C *ᵥ x t - r) σ →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (Fin.append (x s) (σ s)) (xh s - x s))
        (Mcl *ᵥ Sum.elim (Fin.append (x t) (σ t)) (xh t - x t) +
          Sum.elim (Eb *ᵥ d) (-(E *ᵥ d)) + Sum.elim (Rb *ᵥ r) 0) (Set.Ici 0) t) ∧
    Mcl.charpoly = (Ab + Bb * Kb).charpoly * (A - L * C).charpoly ∧
    spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv Mcl)) =
      spectrum ℂ (toℂ (Ab + Bb * Kb)) ∪ spectrum ℂ (toℂ (A - L * C)) ∧
    (IsHurwitz (Ab + Bb * Kb) → IsHurwitz (A - L * C) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        IsCTSolutionOn A (Matrix.fromCols B E) 0
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x →
        IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C *ᵥ x t)) xh →
        IsCTSolutionOn 0 (1 : Matrix (Fin p) (Fin p) ℝ) 0 (fun t => C *ᵥ x t - r) σ →
        Tendsto (fun t => C *ᵥ x t) atTop (𝓝 r) ∧
          Tendsto (fun t => xh t - x t) atTop (𝓝 ((A - L * C)⁻¹ *ᵥ (E *ᵥ d)))) ∧
    (IsHurwitz Mpert →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (x xh : ℝ → Fin n → ℝ) (σ : ℝ → Fin p → ℝ),
        IsCTSolutionOn A' (Matrix.fromCols B' E') 0
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) d) x →
        IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
          (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C' *ᵥ x t)) xh →
        IsCTSolutionOn 0 (1 : Matrix (Fin p) (Fin p) ℝ) 0 (fun t => C' *ᵥ x t - r) σ →
        Tendsto (fun t => C' *ᵥ x t) atTop (𝓝 r)) :=
  LinearSystems.observer_integral_separation A A' B B' C C' E E' K Kσ L

/-- `l19:ex:msdobserver` Output feedback for the oscillator: `A - LC` and its characteristic
polynomial for `L = (ℓ₁, ℓ₂)`; observer eigenvalues at `-4` give `ℓ₁ = 7.8`, `ℓ₂ = 13.44`; the
third-order controller; the five closed-loop eigenvalues `-2, -2, -2, -4, -4`; with the force `d`
(`E = B`) the estimation error settles at `(A - LC)⁻¹Bd = (-d/16, -39d/80)`, the velocity
underestimated by `≈ 0.49d`, and `y → r`.
DECISION: the controller is checked through its equations (as l19:def:obsintegral); the
eigenvalues as the characteristic polynomial of l19:pro:obsseparation's closed-loop matrix;
`y → r` for every closed-loop solution; the PID remark is not formalized. -/
theorem msdobserver_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -0.2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-11, -5.8]
    let Kσ : Matrix (Fin 1) (Fin 1) ℝ := !![-8]
    let L : Matrix (Fin 2) (Fin 1) ℝ := !![7.8; 13.44]
    let Ab : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, -0.2, 0; 1, 0, 0]
    let Bb : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
    let Kb : Matrix (Fin 1) (Fin 3) ℝ := !![-11, -5.8, -8]
    (∀ l₁ l₂ : ℝ, A - !![l₁; l₂] * C = !![-l₁, 1; -l₂ - 1, -0.2] ∧
      (A - !![l₁; l₂] * C).charpoly =
        X ^ 2 + Polynomial.C (0.2 + l₁) * X + Polynomial.C (1 + l₂ + 0.2 * l₁)) ∧
    (X + 4 : ℝ[X]) ^ 2 = X ^ 2 + 8 * X + 16 ∧
    (∀ l₁ l₂ : ℝ, (A - !![l₁; l₂] * C).charpoly = (X + 4) ^ 2 ↔ l₁ = 7.8 ∧ l₂ = 13.44) ∧
    (∀ (xh : Fin 2 → ℝ) (u y : ℝ), A *ᵥ xh + B *ᵥ ![u] + L *ᵥ (![y] - C *ᵥ xh) =
      ![xh 1, -xh 0 - 0.2 * xh 1 + u] + ![7.8 * (y - xh 0), 13.44 * (y - xh 0)]) ∧
    (∀ (xh : Fin 2 → ℝ) (σ : ℝ), (K *ᵥ xh + Kσ *ᵥ ![σ]) 0 = -11 * xh 0 - 5.8 * xh 1 - 8 * σ) ∧
    (Matrix.fromBlocks (Ab + Bb * Kb) (Bb * K) 0 (A - L * C)).charpoly =
      (X + 2) ^ 3 * (X + 4) ^ 2 ∧
    (∀ d : ℝ, (A - L * C)⁻¹ *ᵥ (B *ᵥ ![d]) = ![-(1 / 16) * d, -(39 / 80) * d]) ∧
    |(39 / 80 : ℝ) - 0.49| < 0.005 ∧
    ∀ (r d : ℝ) (x xh : ℝ → Fin 2 → ℝ) (σ : ℝ → Fin 1 → ℝ),
      IsCTSolutionOn A (Matrix.fromCols B B) 0
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) ![d]) x →
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
        (fun t => Sum.elim (K *ᵥ xh t + Kσ *ᵥ σ t) (C *ᵥ x t)) xh →
      IsCTSolutionOn 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (fun t => C *ᵥ x t - ![r]) σ →
      Tendsto (fun t => x t 0) atTop (𝓝 r) ∧
        Tendsto (fun t => xh t - x t) atTop (𝓝 ![-(1 / 16) * d, -(39 / 80) * d]) := by
  intro A B C K Kσ L Ab Bb Kb
  have hfam : ∀ l₁ l₂ : ℝ, A - !![l₁; l₂] * C = !![-l₁, 1; -l₂ - 1, -0.2] := by
    intro l₁ l₂; ext i j; fin_cases i <;> fin_cases j <;> simp [A, C]; ring
  have hcp : ∀ l₁ l₂ : ℝ, (A - !![l₁; l₂] * C).charpoly =
      X ^ 2 + Polynomial.C (0.2 + l₁) * X + Polynomial.C (1 + l₂ + 0.2 * l₁) := by
    intro l₁ l₂
    rw [hfam, charpoly_fin_two, trace_fin_two_of, det_fin_two_of]
    rw [show -l₁ + -0.2 = -(0.2 + l₁) by ring, show -l₁ * -0.2 - 1 * (-l₂ - 1) =
      1 + l₂ + 0.2 * l₁ by ring, map_neg]
    ring
  have hX2 : (X + 4 : ℝ[X]) ^ 2 = X ^ 2 + 8 * X + 16 := by ring
  have hLC : A - L * C = A - !![(7.8 : ℝ); 13.44] * C := rfl
  have hcpL : (A - L * C).charpoly = (X + 4) ^ 2 := by
    rw [hLC, hcp, hX2, show (0.2 : ℝ) + 7.8 = 8 by norm_num,
      show (1 : ℝ) + 13.44 + 0.2 * 7.8 = 16 by norm_num, map_ofNat, map_ofNat]
  have hABK : Ab + Bb * Kb = !![0, 1, 0; -12, -6, -8; 1, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ab, Bb, Kb]
  have hcpA : (Ab + Bb * Kb).charpoly = (X + 2) ^ 3 := by
    rw [hABK, charpoly_fin_three_eq, det_fin_three]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      zero_add, cons_val, add_zero, map_neg, neg_mul, sub_neg_eq_add, mul_neg, zero_mul, neg_zero,
      one_mul, mul_zero, mul_one, sub_zero]
    rw [show (Polynomial.C (12 : ℝ)) = 12 from map_ofNat _ 12,
      show (Polynomial.C (6 : ℝ)) = 6 from map_ofNat _ 6,
      show (Polynomial.C (8 : ℝ)) = 8 from map_ofNat _ 8]
    ring
  have hH1 : IsHurwitz (Ab + Bb * Kb) :=
    isHurwitz_of_charpoly_eq_pow _ (-2) (j := 3) (by norm_num)
      (by rw [hcpA, map_neg, sub_neg_eq_add, map_ofNat]) (by norm_num)
  have hH2 : IsHurwitz (A - L * C) :=
    isHurwitz_of_charpoly_eq_pow _ (-4) (j := 2) (by norm_num)
      (by rw [hcpL, map_neg, sub_neg_eq_add, map_ofNat]) (by norm_num)
  have herr : ∀ d : ℝ, (A - L * C)⁻¹ *ᵥ (B *ᵥ ![d]) = ![-(1 / 16) * d, -(39 / 80) * d] := by
    intro d
    have hM : A - L * C = !![-7.8, 1; -14.44, -0.2] := by
      rw [hLC, hfam]; norm_num
    rw [hM, Matrix.inv_eq_left_inv (B := !![-1 / 80, -1 / 16; 361 / 400, -39 / 80])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply])]
    ext i; fin_cases i <;> simp [B, mulVec, dotProduct] <;> ring
  refine ⟨fun l₁ l₂ => ⟨hfam l₁ l₂, hcp l₁ l₂⟩, hX2, ?_, ?_, ?_, ?_, herr, ?_, ?_⟩
  · intro l₁ l₂
    have hX2' : (X + 4 : ℝ[X]) ^ 2 = X ^ 2 + Polynomial.C 8 * X + Polynomial.C 16 := by
      simp only [map_ofNat]; ring
    rw [hcp]
    constructor
    · rw [hX2']
      intro h
      have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
      have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
      simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, -map_add] at h0 h1
      refine ⟨by linarith, by linarith⟩
    · rw [hX2]
      rintro ⟨rfl, rfl⟩
      rw [show (0.2 : ℝ) + 7.8 = 8 by norm_num,
        show (1 : ℝ) + 13.44 + 0.2 * 7.8 = 16 by norm_num, map_ofNat, map_ofNat]
  · intro xh u y
    ext i; fin_cases i <;> simp [A, B, L, C, dotProduct, vecHead, vecTail] <;> ring
  · intro xh σ
    simp [K, Kσ, dotProduct]; ring
  · rw [Matrix.charpoly_fromBlocks_zero₂₁, hcpA, hcpL]
  · rw [abs_lt]; constructor <;> norm_num
  · intro r d x xh σ hx hxh hσ
    have hsep := observer_integral_separation A A B B C C B B K Kσ L
    dsimp only at hsep
    have hR1 : Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 1) ℝ) C 0) = Ab := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, C, Ab, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
    have hR2 : Matrix.reindex finSumFinEquiv (Equiv.refl _)
        (Matrix.fromRows B (0 : Matrix (Fin 1) (Fin 1) ℝ)) = Bb := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Bb, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
    have hR3 : Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kσ) = Kb := by
      ext i j; fin_cases i; fin_cases j <;>
        simp [K, Kσ, Kb, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
    rw [hR1, hR2, hR3] at hsep
    have h4 := hsep.2.2.2.1 hH1 hH2 ![r] ![d] x xh σ hx hxh hσ
    rw [herr] at h4
    refine ⟨?_, h4.2⟩
    have := ((continuous_apply (0 : Fin 1)).tendsto _).comp h4.1
    simpa [C, mulVec, dotProduct, Function.comp_def] using this

/-- `l19:def:distobs` Disturbance-augmented plant: for constant `d`, the state `x_e = (x, d)` obeys
`x_e' = A_e x_e + B_e u`, `y = C_e x_e` with `A_e = [A, E; 0, 0]`, `B_e = [B; 0]`, `C_e = [C, 0]`; a
disturbance observer is a Luenberger observer `x̂_e' = A_e x̂_e + B_e u + L_e(y - C_e x̂_e)` with
`A_e - L_e C_e` Hurwitz.
DECISION: names; the content is the block identities (re-indexed to `Fin (n + q)`,
`x_e = Fin.append x d`). -/
theorem distobs_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ)
    (Le : Matrix (Fin (n + q)) (Fin p) ℝ) (x : Fin n → ℝ) (d : Fin q → ℝ) (u : Fin m → ℝ)
    (xe : Fin (n + q) → ℝ) (y : Fin p → ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    Ae *ᵥ Fin.append x d + Be *ᵥ u = Fin.append (A *ᵥ x + B *ᵥ u + E *ᵥ d) 0 ∧
    Ce *ᵥ Fin.append x d = C *ᵥ x ∧
    Ae *ᵥ xe + Be *ᵥ u + Le *ᵥ (y - Ce *ᵥ xe) = (Ae - Le * Ce) *ᵥ xe + Be *ᵥ u + Le *ᵥ y :=
  LinearSystems.disturbance_observer_closed_loop A B C E Le x d u xe y

/-- `l19:thm:distobsv` Observability of the augmented pair: (i) `(A_e, C_e)` is observable iff
`(A, C)` is observable and `rank [A, E; C, 0] = n + q`; (ii) detectable iff `(A, C)` is detectable
and
the same rank condition holds. In either case `q ≤ p` is necessary.
DECISION: as l19:thm:augctrb (re-indexed to `Fin (n + q)`). -/
theorem distobsv (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Ce : Matrix (Fin p) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    ((∀ T, 0 < T → ObservableOn Ae Ce T) ↔
      (∀ T, 0 < T → ObservableOn A C T) ∧ (Matrix.fromBlocks A E C 0).rank = n + q) ∧
    (IsDetectable Ae Ce ↔ IsDetectable A C ∧ (Matrix.fromBlocks A E C 0).rank = n + q) ∧
    ((∀ T, 0 < T → ObservableOn Ae Ce T) → q ≤ p) ∧ (IsDetectable Ae Ce → q ≤ p) :=
  LinearSystems.disturbance_augmented_observable_iff A C E

/-- `l19:thm:distrejection` Disturbance rejection by observer: for `p = m`, `Π` invertible, `A + BK`
and `A_e - L_eC_e` Hurwitz, the controller `x̂_e' = A_e x̂_e + B_e u + L_e(y - C_e x̂_e)`,
`u = Kx̂ + K_d d̂ + Nr`, with `K_d = -(Γ₂₁ - KΓ₁₁)E`, `N = Γ₂₂ - KΓ₁₂` (`Π⁻¹ = [Γᵢⱼ]`), has as
closed-loop eigenvalues those of `A + BK` and of `A_e - L_eC_e`, and for every constant `r`, `d` and
every initial condition `x̂_e(t) - (x(t), d) → 0` and `y → r`. If `q = p`, `y → r` holds for every
plant
`(A', B', C', E')` for which the closed loop remains Hurwitz.
DECISION: `K_d`, `N` from the §19.5 prose ("as above"); the closed loop on `(x, x̂_e)` is
`[A, BK_e; L_eC, A_e + B_eK_e - L_eC_e]` with `K_e = [K, K_d]`, forcing `BNr + Ed` and `B_eNr`. -/
theorem distrejection (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin m) (Fin n) ℝ) (E E' : Matrix (Fin n) (Fin q) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (Le : Matrix (Fin (n + q)) (Fin m) ℝ)
    (hPi : IsUnit (regMatrix A B C).det) (hK : IsHurwitz (A + B * K)) :
    let Ae : Matrix (Fin (n + q)) (Fin (n + q)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A E 0 0)
    let Be : Matrix (Fin (n + q)) (Fin m) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Ce : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols C 0)
    let Γ := (regMatrix A B C)⁻¹
    let Kd : Matrix (Fin m) (Fin q) ℝ := -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * E)
    let N : Matrix (Fin m) (Fin m) ℝ := Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂
    let Ke : Matrix (Fin m) (Fin (n + q)) ℝ :=
      Matrix.reindex (Equiv.refl _) finSumFinEquiv (Matrix.fromCols K Kd)
    let Mcl : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin m) (Fin n) ℝ →
        Matrix (Fin n ⊕ Fin (n + q)) (Fin n ⊕ Fin (n + q)) ℝ := fun A B C =>
      Matrix.fromBlocks A (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce)
    IsHurwitz (Ae - Le * Ce) →
    (Mcl A B C).charpoly = (A + B * K).charpoly * (Ae - Le * Ce).charpoly ∧
    spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv (Mcl A B C))) =
      spectrum ℂ (toℂ (A + B * K)) ∪ spectrum ℂ (toℂ (Ae - Le * Ce)) ∧
    (∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
      IsCTSolutionOn A (Matrix.fromCols B E) 0 (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x →
      IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (C *ᵥ x t)) xe →
      Tendsto (fun t => xe t - Fin.append (x t) d) atTop (𝓝 0) ∧
        Tendsto (fun t => C *ᵥ x t) atTop (𝓝 r)) ∧
    (q = m → IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv (Mcl A' B' C')) →
      ∀ (r : Fin m → ℝ) (d : Fin q → ℝ) (x : ℝ → Fin n → ℝ) (xe : ℝ → Fin (n + q) → ℝ),
        IsCTSolutionOn A' (Matrix.fromCols B' E') 0
          (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) d) x →
        IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
          (fun t => Sum.elim (Ke *ᵥ xe t + N *ᵥ r) (C' *ᵥ x t)) xe →
        Tendsto (fun t => C' *ᵥ x t) atTop (𝓝 r)) :=
  LinearSystems.disturbance_rejection A A' B B' C C' E E' K Le hPi hK

/-- Helper (no book label, l19:ex:msddist): a real matrix with an `LDLᵀ` factorization
`S = Uᵀ diag(d) U`, `U` unit upper triangular and every `dᵢ > 0`, is positive definite. -/
lemma posDef_of_unit_upper_ldl {k : ℕ} (S U : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hU : U.IsUpperTriangular) (hUd : ∀ i, U i i = 1) (hd : ∀ i, 0 < d i)
    (hS : S = Uᵀ * diagonal d * U) : S.PosDef := by
  have hdet : U.det = 1 := by rw [det_of_isUpperTriangular hU]; simp [hUd]
  have hinj : Function.Injective U.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det U).2 (by rw [hdet]; exact isUnit_one))
  have := (posDef_diagonal_iff.2 hd).conjTranspose_mul_mul_same hinj
  rw [hS]; simpa [conjTranspose_eq_transpose_of_trivial] using this

set_option maxHeartbeats 1000000 in
-- the exact rational checks of three 5 × 5 matrix identities exceed the default budget
/-- Helper (no book label, l19:ex:msddist): the closed loop of the disturbance observer with the
stiffer spring, written out, is Hurwitz. Certificate (l10:thm:main (vi)): a rational `P > 0` with
`MᵀP + PM = -Q`, `Q > 0`, both positive definite by an explicit `LDLᵀ` factorization. -/
lemma msddist_closedLoop_isHurwitz :
    IsHurwitz (!![0, 1, 0, 0, 0;
        -11/10, -1/5, -3, -9/5, -1;
        59/5, 0, -59/5, 1, 0;
        1116/25, 0, -1216/25, -2, 0;
        64, 0, -64, 0, 0] :
      Matrix (Fin 5) (Fin 5) ℝ) := by
  set M : Matrix (Fin 5) (Fin 5) ℝ := !![0, 1, 0, 0, 0;
      -11/10, -1/5, -3, -9/5, -1;
      59/5, 0, -59/5, 1, 0;
      1116/25, 0, -1216/25, -2, 0;
      64, 0, -64, 0, 0] with hMdef
  set P : Matrix (Fin 5) (Fin 5) ℝ := !![1177/100, -3/20, -228/25, -6/25, 46/25;
      -3/20, 87/50, 83/100, -29/25, 1/2;
      -228/25, 83/100, 947/100, -1/5, -81/50;
      -6/25, -29/25, -1/5, 119/100, -17/25;
      46/25, 1/2, -81/50, -17/25, 39/50] with hPdef
  set Q : Matrix (Fin 5) (Fin 5) ℝ := !![2023/2500, 64/625, -1023/5000, -369/2500, -61/1250;
      64/625, 249/250, -153/1250, -1/100, 0;
      -1023/5000, -153/1250, 207/125, 91/625, 147/2500;
      -369/2500, -1/100, 91/625, 123/125, 0;
      -61/1250, 0, 147/2500, 0, 1] with hQdef
  have hP : P.PosDef := by
    refine posDef_of_unit_upper_ldl P (!![1, -15/1177, -912/1177, -24/1177, 184/1177;
        0, 1, 84011/204573, -136892/204573, 61610/204573;
        0, 0, 1, 937592/21584851, -4185932/21584851;
        0, 0, 0, 1, -592360484/869551461;
        0, 0, 0, 0, 1]) (![
            1177/100, 204573/117700, 21584851/10228650, 869551461/2158485100,
            2973673129/43477573050]) ?_ ?_ ?_ ?_
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [P, Matrix.mul_apply, Fin.sum_univ_five, diagonal]
  have hQ : Q.PosDef := by
    refine posDef_of_unit_upper_ldl Q (!![1, 256/2023, -1023/4046, -369/2023, -122/2023;
        0, 1, -244047/2485867, 43889/4971734, 15616/2485867;
        0, 0, 1, 542577398/7928890623, 78002456/2642963541;
        0, 0, 0, 1, -96546956172/7528741904329;
        0, 0, 0, 0, 1]) (![
            2023/2500, 2485867/2528750, 7928890623/4971734000, 7528741904329/7928890623000,
            187366479210472/188218547608225]) ?_ ?_ ?_ ?_
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> rfl
    · intro i; fin_cases i <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Q, Matrix.mul_apply, Fin.sum_univ_five, diagonal]
  have hL : Mᵀ * P + P * M = -Q := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M, P, Q, Matrix.mul_apply, Fin.sum_univ_five]
  have h64 := (tfae_isAsymptoticallyStable_linear M).out 6 4
  exact h64.1 ⟨P, Q, hP, hQ, hL⟩

section MsddistEigenvalues

open Polynomial

/-- Helper (no book label, l19:ex:msddist): if `‖∏ᵢ (w - νᵢ)‖ ≤ ρ⁵` for five complex numbers `νᵢ`,
then some `νᵢ` lies within `ρ` of `w`. -/
lemma exists_near_of_norm_prod_le (ν : Fin 5 → ℂ) (w : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (h : ‖∏ i, (w - ν i)‖ ≤ ρ ^ 5) : ∃ i, ‖w - ν i‖ ≤ ρ := by
  by_contra hc
  push Not at hc
  rw [norm_prod, Fin.prod_univ_five] at h
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have : ρ ^ 5 < ‖w - ν 0‖ * ‖w - ν 1‖ * ‖w - ν 2‖ * ‖w - ν 3‖ * ‖w - ν 4‖ := by
    calc ρ ^ 5 = ρ * ρ * ρ * ρ * ρ := by ring
      _ < _ := by gcongr
  linarith

/-- Helper (no book label, l19:ex:msddist): the characteristic polynomial of the closed loop of the
disturbance observer with the stiffer spring. -/
lemma msddist_closedLoop_charpoly :
    (!![0, 1, 0, 0, 0;
        -11/10, -1/5, -3, -9/5, -1;
        59/5, 0, -59/5, 1, 0;
        1116/25, 0, -1216/25, -2, 0;
        64, 0, -64, 0, 0] : Matrix (Fin 5) (Fin 5) ℝ).charpoly =
      X ^ 5 + C 14 * X ^ 4 + C (761 / 10) * X ^ 3 + C (10469 / 50) * X ^ 2 +
        C (40903 / 125) * X + C 256 := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix_apply, charmatrix_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.empty_val', Matrix.cons_val_fin_one, Fin.succAbove_zero, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Matrix.diagonal_apply, Fin.sum_univ_zero, Matrix.det_fin_zero]
  simp
  ring_nf
  simp only [mul_assoc, ← C_mul]
  ext n
  simp only [coeff_add, coeff_sub, coeff_X_pow_mul', coeff_C, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | n <;> norm_num

/-- Helper (no book label, l19:ex:msddist): the value of the closed-loop characteristic
polynomial at `w`, bounded through its real and imaginary parts. -/
lemma msddist_quintic_norm_le (a b ρ : ℝ) (hρ : 0 ≤ ρ)
    (h : (a ^ 5 - 10 * a ^ 3 * b ^ 2 + 5 * a * b ^ 4 + 14 * (a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4) +
        761 / 10 * (a ^ 3 - 3 * a * b ^ 2) + 10469 / 50 * (a ^ 2 - b ^ 2) + 40903 / 125 * a +
          256) ^ 2 +
      (5 * a ^ 4 * b - 10 * a ^ 2 * b ^ 3 + b ^ 5 + 14 * (4 * a ^ 3 * b - 4 * a * b ^ 3) +
        761 / 10 * (3 * a ^ 2 * b - b ^ 3) + 10469 / 50 * (2 * a * b) + 40903 / 125 * b) ^ 2 ≤
        (ρ ^ 5) ^ 2) :
    ‖((X ^ 5 + C 14 * X ^ 4 + C (761 / 10) * X ^ 3 + C (10469 / 50) * X ^ 2 +
        C (40903 / 125) * X + C 256 : ℝ[X]).map (algebraMap ℝ ℂ)).eval ⟨a, b⟩‖ ≤ ρ ^ 5 := by
  rw [← abs_norm, ← abs_of_nonneg (pow_nonneg hρ 5), ← sq_le_sq, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  convert h using 2 <;>
    simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

/-- Helper (no book label, l19:ex:msddist): a complex number whose squared real and imaginary parts
sum to less than `r²` has norm less than `r`. -/
lemma norm_lt_of_re_sq_add_im_sq_lt (z : ℂ) (r : ℝ) (hr : 0 < r) (h : z.re ^ 2 + z.im ^ 2 < r ^ 2) :
    ‖z‖ < r := by
  rw [← abs_of_pos hr, ← abs_norm, ← sq_lt_sq, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [h]

/-- Helper (no book label, l19:ex:msddist): two points of the list of approximate eigenvalues are
more than `14/10000` apart, through the real or the imaginary part. -/
lemma lt_norm_sub_of_re_or_im (z : ℂ) (h : 14 / 10000 < |z.re| ∨ 14 / 10000 < |z.im|) :
    14 / 10000 < ‖z‖ := by
  rcases h with h | h
  · exact h.trans_le (Complex.abs_re_le_norm z)
  · exact h.trans_le (Complex.abs_im_le_norm z)

set_option maxHeartbeats 4000000 in
-- five exact evaluations of a quintic at 20-digit rational points
/-- Helper (no book label, l19:ex:msddist): the eigenvalues of the closed loop of the disturbance
observer with the stiffer spring are `≈ -2.76, -4.56 ± 0.77i, -1.06 ± 1.79i` (complex distance
below `0.005`). Proof: at a 20-digit rational approximation `w` of each eigenvalue,
`‖χ(w)‖ = ∏ᵢ ‖w - νᵢ‖ ≤ ρ⁵` with `ρ = 7/10000`, so some eigenvalue is within `ρ` of `w`; the five
`w` are more than `2ρ` apart, so these eigenvalues are distinct and exhaust the list. -/
lemma msddist_closedLoop_eigenvalues :
    ∃ μ : Fin 5 → ℂ, (toℂ (!![0, 1, 0, 0, 0;
        -11/10, -1/5, -3, -9/5, -1;
        59/5, 0, -59/5, 1, 0;
        1116/25, 0, -1216/25, -2, 0;
        64, 0, -64, 0, 0] : Matrix (Fin 5) (Fin 5) ℝ)).charpoly = ∏ i, (X - C (μ i)) ∧
      ‖μ 0 - (-2.76)‖ < 0.005 ∧ ‖μ 1 - (-4.56 + 0.77 * Complex.I)‖ < 0.005 ∧
      ‖μ 2 - (-4.56 - 0.77 * Complex.I)‖ < 0.005 ∧ ‖μ 3 - (-1.06 + 1.79 * Complex.I)‖ < 0.005 ∧
      ‖μ 4 - (-1.06 - 1.79 * Complex.I)‖ < 0.005 := by
  obtain ⟨ν, hν⟩ := exists_charpoly_eq_prod_X_sub_C (toℂ (!![0, 1, 0, 0, 0;
        -11/10, -1/5, -3, -9/5, -1;
        59/5, 0, -59/5, 1, 0;
        1116/25, 0, -1216/25, -2, 0;
        64, 0, -64, 0, 0] : Matrix (Fin 5) (Fin 5) ℝ))
  have heval : ∀ w : ℂ, ∏ i, (w - ν i) = ((X ^ 5 + C 14 * X ^ 4 + C (761 / 10) * X ^ 3 +
      C (10469 / 50) * X ^ 2 + C (40903 / 125) * X + C 256 : ℝ[X]).map
        (algebraMap ℝ ℂ)).eval w := by
    intro w
    rw [← msddist_closedLoop_charpoly, ← charpoly_toℂ_eq_map, hν, eval_prod]
    simp
  let w : Fin 5 → ℂ := ![⟨-2.76418653544615832797, 0⟩,
    ⟨-4.55584424918165645978, 0.77081510258891061952⟩,
    ⟨-4.55584424918165645978, -0.77081510258891061952⟩,
    ⟨-1.06206248309526437624, 1.79161971963690301349⟩,
    ⟨-1.06206248309526437624, -1.79161971963690301349⟩]
  have hnear : ∀ k, ∃ i, ‖w k - ν i‖ ≤ 7 / 10000 := by
    intro k
    apply exists_near_of_norm_prod_le ν (w k) _ (by norm_num)
    rw [heval]
    fin_cases k <;> apply msddist_quintic_norm_le _ _ _ (by norm_num) <;> norm_num
  choose f hf using hnear
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hle : ‖w j - w k‖ ≤ 14 / 10000 := by
      calc ‖w j - w k‖ = ‖(w j - ν (f j)) - (w k - ν (f k))‖ := by rw [hjk]; ring_nf
        _ ≤ ‖w j - ν (f j)‖ + ‖w k - ν (f k)‖ := norm_sub_le _ _
        _ ≤ 14 / 10000 := by linarith [hf j, hf k]
    refine absurd hle (not_le.2 (lt_norm_sub_of_re_or_im _ ?_))
    fin_cases j <;> fin_cases k <;> simp at hne <;>
      simp only [w, Complex.sub_re, Complex.sub_im] <;>
      norm_num [abs_of_neg, abs_of_pos]
  have hbij := (Finite.injective_iff_bijective).1 hinj
  refine ⟨fun k => ν (f k), ?_, ?_⟩
  · rw [hν]
    exact (Equiv.prod_comp (Equiv.ofBijective f hbij) (fun i => X - C (ν i))).symm
  have hd : ∀ (k : Fin 5) (t : ℂ), ‖w k - t‖ < 43 / 10000 → ‖ν (f k) - t‖ < 0.005 := by
    intro k t ht
    calc ‖ν (f k) - t‖ = ‖(w k - t) - (w k - ν (f k))‖ := by ring_nf
      _ ≤ ‖w k - t‖ + ‖w k - ν (f k)‖ := norm_sub_le _ _
      _ < 0.005 := by linarith [hf k]
  refine ⟨hd 0 _ ?_, hd 1 _ ?_, hd 2 _ ?_, hd 3 _ ?_, hd 4 _ ?_⟩ <;>
    apply norm_lt_of_re_sq_add_im_sq_lt _ _ (by norm_num) <;>
    simp [w] <;> norm_num

end MsddistEigenvalues

set_option maxHeartbeats 1000000 in
-- the many concrete conjuncts (closed-loop blocks, limits) exceed the default budget
/-- `l19:ex:msddist` A disturbance observer for the oscillator (`E = B`, `q = p = m = 1`): `A_e`,
`C_e`, `𝒪(A_e, C_e)` with `det 𝒪 = 1` (observable); the characteristic polynomial of
`A_e - L_eC_e`; placement at `-4` gives `L_e = (11.8, 44.64, 64)`; the observer equations, with
`d̂ = d̂(0) + 64∫(y - x̂₁)`; `Γ₁₁`, `Γ₁₂`, `Γ₂₁`, `Γ₂₂`, `K_d = -1`, `N = 4`,
`u = -3x̂₁ - 1.8x̂₂ - d̂ + 4r`; closed-loop eigenvalues `-1 ± √3 i`, `-4, -4, -4`; the nominal
equilibrium `x = (r, 0)`, `x̂ = x`, `d̂ = d`, `u_ss = r - d`; for the stiffer spring, eigenvalues
`≈ -2.76, -4.56 ± 0.77i, -1.06 ± 1.79i` (Hurwitz) and the equilibrium `y = r`, `x̂ = x = (r, 0)`,
`d̂ = d - 0.1r`; without the observer, `(4r + d)/4.1 ≈ 0.976r + 0.244d`.
DECISION: matrices on `Fin 3` and `Fin 5` (`(x, x̂_e)`); equilibria as limits of every closed-loop
solution; approximate eigenvalues as in `msdintegral_example`; the interpretive remarks are not
formalized. -/
theorem msddist_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, -0.2]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1.1, -0.2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-3, -1.8]
    let Ae : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, -0.2, 1; 0, 0, 0]
    let Be : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
    let Ce : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]
    let Le : Matrix (Fin 3) (Fin 1) ℝ := !![11.8; 44.64; 64]
    let Ke : Matrix (Fin 1) (Fin 3) ℝ := !![-3, -1.8, -1]
    let Γ := (regMatrix A B C)⁻¹
    let 𝒪 : Matrix (Fin 3) (Fin 3) ℝ := (obsMatrix Ae Ce).submatrix (fun i => (i, (0 : Fin 1))) id
    let Mcl : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 5) (Fin 5) ℝ := fun A =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks A (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce))
    Ae = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B (0 : Matrix (Fin 1)
        (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    𝒪 = !![1, 0, 0; 0, 1, 0; -1, -0.2, 1] ∧ 𝒪.det = 1 ∧ (∀ T, 0 < T → ObservableOn Ae Ce T) ∧
    (∀ l₁ l₂ l₃ : ℝ, (Ae - !![l₁; l₂; l₃] * Ce).charpoly = X ^ 3 + Polynomial.C (0.2 + l₁) * X ^ 2 +
      Polynomial.C (1 + l₂ + 0.2 * l₁) * X + Polynomial.C l₃) ∧
    (X + 4 : ℝ[X]) ^ 3 = X ^ 3 + 12 * X ^ 2 + 48 * X + 64 ∧
    (∀ l₁ l₂ l₃ : ℝ, (Ae - !![l₁; l₂; l₃] * Ce).charpoly = (X + 4) ^ 3 ↔
      l₁ = 11.8 ∧ l₂ = 44.64 ∧ l₃ = 64) ∧
    (∀ (xe : Fin 3 → ℝ) (u y : ℝ), Ae *ᵥ xe + Be *ᵥ ![u] + Le *ᵥ (![y] - Ce *ᵥ xe) =
      ![xe 1 + 11.8 * (y - xe 0), -xe 0 - 0.2 * xe 1 + u + xe 2 + 44.64 * (y - xe 0),
        64 * (y - xe 0)]) ∧
    (∀ (u y : ℝ → ℝ) (xe : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
        (fun t => Sum.elim ![u t] ![y t]) xe → Continuous u → Continuous y → ∀ t, 0 ≤ t →
        xe t 2 = xe 0 2 + 64 * ∫ τ in (0)..t, (y τ - xe τ 0)) ∧
    Γ.toBlocks₁₁ = !![0, 0; 1, 0] ∧ Γ.toBlocks₁₂ = !![1; 0] ∧ Γ.toBlocks₂₁ = !![0.2, 1] ∧
    Γ.toBlocks₂₂ = !![1] ∧
    -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * B) = !![-1] ∧
    Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂ = !![4] ∧
    (∀ (xe : Fin 3 → ℝ) (r : ℝ), (Ke *ᵥ xe + (!![4] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![r]) 0 =
      -3 * xe 0 - 1.8 * xe 1 - xe 2 + 4 * r) ∧
    (Mcl A).charpoly = (X ^ 2 + 2 * X + 4) * (X + 4) ^ 3 ∧
    spectrum ℂ (toℂ (Mcl A)) = {-1 + Real.sqrt 3 * Complex.I, -1 - Real.sqrt 3 * Complex.I, -4} ∧
    (∀ (r d : ℝ) (x : ℝ → Fin 2 → ℝ) (xe : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn A (Matrix.fromCols B B) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) ![d]) x →
      IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) (C *ᵥ x t)) xe →
      Tendsto x atTop (𝓝 ![r, 0]) ∧ Tendsto xe atTop (𝓝 ![r, 0, d]) ∧
        Tendsto (fun t => (Ke *ᵥ xe t + ![4 * r]) 0) atTop (𝓝 (r - d)) ∧
        -3 * r - d + 4 * r = r - d) ∧
    (∃ μ : Fin 5 → ℂ, (toℂ (Mcl A')).charpoly = ∏ i, (X - Polynomial.C (μ i)) ∧
      ‖μ 0 - (-2.76)‖ < 0.005 ∧ ‖μ 1 - (-4.56 + 0.77 * Complex.I)‖ < 0.005 ∧
      ‖μ 2 - (-4.56 - 0.77 * Complex.I)‖ < 0.005 ∧ ‖μ 3 - (-1.06 + 1.79 * Complex.I)‖ < 0.005 ∧
      ‖μ 4 - (-1.06 - 1.79 * Complex.I)‖ < 0.005) ∧ IsHurwitz (Mcl A') ∧
    (∀ (r d : ℝ) (x : ℝ → Fin 2 → ℝ) (xe : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn A' (Matrix.fromCols B B) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) ![d]) x →
      IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) (C *ᵥ x t)) xe →
      Tendsto x atTop (𝓝 ![r, 0]) ∧ Tendsto xe atTop (𝓝 ![r, 0, d - 0.1 * r])) ∧
    (∀ r d : ℝ, ∀ x : ℝ → Fin 2 → ℝ,
      IsCTSolutionOn A' (Matrix.fromCols B B) 0 (fun t => Sum.elim (K *ᵥ x t + ![4 * r]) ![d]) x →
      Tendsto (fun t => x t 0) atTop (𝓝 ((4 * r + d) / 4.1))) ∧
    |(4 / 4.1 : ℝ) - 0.976| < 0.0005 ∧ |(1 / 4.1 : ℝ) - 0.244| < 0.0005 := by
  intro A A' B C K Ae Be Ce Le Ke Γ 𝒪 Mcl
  -- the re-indexed blocks
  have hAeL : Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B
      (0 : Matrix (Fin 1) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) = Ae := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Ae, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  have hBeL : Matrix.reindex finSumFinEquiv (Equiv.refl _)
      (Matrix.fromRows B (0 : Matrix (Fin 1) (Fin 1) ℝ)) = Be := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Be, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  have hCeL : Matrix.reindex (Equiv.refl _) finSumFinEquiv
      (Matrix.fromCols C (0 : Matrix (Fin 1) (Fin 1) ℝ)) = Ce := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [C, Ce, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  have hKeL : Matrix.reindex (Equiv.refl _) finSumFinEquiv
      (Matrix.fromCols K (!![-1] : Matrix (Fin 1) (Fin 1) ℝ)) = Ke := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [K, Ke, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  -- `Π⁻¹`
  have hleft : Matrix.fromBlocks (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1; 0] !![0.2, 1]
      !![1] * regMatrix A B C = 1 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [regMatrix, A, B, C, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hΓ : Γ = Matrix.fromBlocks !![0, 0; 1, 0] !![1; 0] !![0.2, 1] !![1] :=
    Matrix.inv_eq_left_inv hleft
  have hPi : IsUnit (regMatrix A B C).det := Matrix.isUnit_det_of_left_inverse hleft
  have hΓ11 : Γ.toBlocks₁₁ = !![0, 0; 1, 0] := by rw [hΓ, Matrix.toBlocks_fromBlocks₁₁]
  have hΓ12 : Γ.toBlocks₁₂ = !![1; 0] := by rw [hΓ, Matrix.toBlocks_fromBlocks₁₂]
  have hΓ21 : Γ.toBlocks₂₁ = !![0.2, 1] := by rw [hΓ, Matrix.toBlocks_fromBlocks₂₁]
  have hΓ22 : Γ.toBlocks₂₂ = !![1] := by rw [hΓ, Matrix.toBlocks_fromBlocks₂₂]
  have hKd : -((Γ.toBlocks₂₁ - K * Γ.toBlocks₁₁) * B) = !![-1] := by
    rw [hΓ21, hΓ11]; ext i j; fin_cases i; fin_cases j
    simp [K, B]
  have hN : Γ.toBlocks₂₂ - K * Γ.toBlocks₁₂ = !![4] := by
    rw [hΓ22, hΓ12]; ext i j; fin_cases i; fin_cases j
    simp [K]; norm_num
  -- `A + BK`
  have hABK : A + B * K = !![0, 1; -4, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K] <;> norm_num
  have hcpK : (A + B * K).charpoly = X ^ 2 + 2 * X + 4 := by
    rw [hABK, charpoly_fin_two]
    simp only [trace_fin_two_of, zero_add, map_neg, neg_mul, sub_neg_eq_add, det_fin_two_of,
      mul_neg, zero_mul, neg_zero, one_mul]
    rw [show (Polynomial.C (2:ℝ)) = 2 from map_ofNat _ 2,
      show (Polynomial.C (4:ℝ)) = 4 from map_ofNat _ 4]
  have hspK : spectrum ℂ (toℂ (A + B * K)) =
      {-1 + Real.sqrt 3 * Complex.I, -1 - Real.sqrt 3 * Complex.I} := by
    rw [hABK]; refine spectrum_toℂ_fin_two _ _ _ fun μ => ?_
    simp
    have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    ring_nf; rw [Complex.I_sq, h3]; ring
  have hHK : IsHurwitz (A + B * K) := by
    intro μ hμ; rw [hspK] at hμ; rcases hμ with rfl | rfl <;> simp
  -- the observer
  have hfamE : ∀ l₁ l₂ l₃ : ℝ,
      Ae - !![l₁; l₂; l₃] * Ce = !![-l₁, 1, 0; -1 - l₂, -0.2, 1; -l₃, 0, 0] := by
    intro l₁ l₂ l₃; ext i j; fin_cases i <;> fin_cases j <;> simp [Ae, Ce]
  have hcpE : ∀ l₁ l₂ l₃ : ℝ, (Ae - !![l₁; l₂; l₃] * Ce).charpoly = X ^ 3 +
      Polynomial.C (0.2 + l₁) * X ^ 2 + Polynomial.C (1 + l₂ + 0.2 * l₁) * X +
        Polynomial.C l₃ := by
    intro l₁ l₂ l₃
    rw [hfamE, charpoly_fin_three_eq]
    simp [det_fin_three]
    ring
  have hX3 : (X + 4 : ℝ[X]) ^ 3 = X ^ 3 + 12 * X ^ 2 + 48 * X + 64 := by ring
  have hX3' : (X + 4 : ℝ[X]) ^ 3 = X ^ 3 + Polynomial.C 12 * X ^ 2 + Polynomial.C 48 * X +
      Polynomial.C 64 := by simp only [map_ofNat]; ring
  have hcpLe : (Ae - Le * Ce).charpoly = (X + 4) ^ 3 := by
    rw [show Le = !![(11.8 : ℝ); 44.64; 64] from rfl, hcpE, hX3',
      show (0.2 : ℝ) + 11.8 = 12 by norm_num, show (1 : ℝ) + 44.64 + 0.2 * 11.8 = 48 by norm_num]
  have hHLe : IsHurwitz (Ae - Le * Ce) :=
    isHurwitz_of_charpoly_eq_pow _ (-4) (j := 3) (by norm_num)
      (by rw [hcpLe, map_neg, sub_neg_eq_add, map_ofNat]) (by norm_num)
  have hspLe : spectrum ℂ (toℂ (Ae - Le * Ce)) = {-4} := by
    rw [spectrum_toℂ_of_charpoly_eq_pow _ (-4) (j := 3) (by norm_num)
      (by rw [hcpLe, map_neg, sub_neg_eq_add, map_ofNat])]
    push_cast; rfl
  -- the closed loop (l19:thm:distrejection)
  have hdr := disturbance_rejection A A' B B C C B B K Le hPi hHK
  have hKd' : -(((regMatrix A B C)⁻¹.toBlocks₂₁ - K * (regMatrix A B C)⁻¹.toBlocks₁₁) * B) =
      !![-1] := hKd
  dsimp only at hdr
  rw [hAeL, hBeL, hCeL, hKd', hKeL] at hdr
  have hcpMcl : (Mcl A).charpoly = (A + B * K).charpoly * (Ae - Le * Ce).charpoly := by
    simp only [Mcl]; rw [Matrix.charpoly_reindex]; exact (hdr hHLe).1
  have hspMcl := spectrum_toℂ_of_charpoly_eq_mul (Mcl A) _ _ hcpMcl
  -- closed-loop derivative
  have hcw : ∀ (f g : ℝ → Fin 1 → ℝ) (t : ℝ), ContinuousWithinAt f (Set.Ici 0) t →
      ContinuousWithinAt g (Set.Ici 0) t →
      ContinuousWithinAt (fun s => Sum.elim (f s) (g s)) (Set.Ici 0) t := by
    intro f g t hf hg
    rw [continuousWithinAt_pi]
    rintro (i | i)
    exacts [continuousWithinAt_pi.1 hf i, continuousWithinAt_pi.1 hg i]
  have hS : ∀ (P : Matrix (Fin 2) (Fin 2) ℝ) (r d : ℝ) (x : ℝ → Fin 2 → ℝ)
      (xe : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn P (Matrix.fromCols B B) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) ![d]) x →
      IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) (C *ᵥ x t)) xe →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xe s))
        (Matrix.fromBlocks P (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce) *ᵥ
          Sum.elim (x t) (xe t) + Sum.elim (B *ᵥ ![4 * r] + B *ᵥ ![d]) (Be *ᵥ ![4 * r]))
        (Set.Ici 0) t := by
    intro P r d x xe hx hxe t ht
    have hu : ContinuousWithinAt (fun s => Ke *ᵥ xe s + ![4 * r]) (Set.Ici 0) t :=
      (continuousWithinAt_mulVec' Ke (hxe.1 t ht)).add continuousWithinAt_const
    have h1 := hx.2 t ht (hcw _ _ t hu continuousWithinAt_const)
    have h2 := hxe.2 t ht (hcw _ _ t hu (continuousWithinAt_mulVec' C (hx.1 t ht)))
    refine (hasDerivWithinAt_sum_elim h1 h2).congr_deriv ?_
    ext (i | i) <;>
      simp only [fromCols_mulVec_sumElim, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_add, add_mulVec, sub_mulVec,
        ← mulVec_mulVec, Pi.add_apply, Pi.sub_apply] <;> ring
  have hM : Mcl A' = (!![0, 1, 0, 0, 0;
      -11/10, -1/5, -3, -9/5, -1;
      59/5, 0, -59/5, 1, 0;
      1116/25, 0, -1216/25, -2, 0;
      64, 0, -64, 0, 0] : Matrix (Fin 5) (Fin 5) ℝ) := by
    have e : ∀ i : Fin (2 + 3), (finSumFinEquiv.symm i : Fin 2 ⊕ Fin 3) =
        (![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1, Sum.inr 2] : Fin 5 → Fin 2 ⊕ Fin 3) i := by
      intro i; fin_cases i <;> rfl
    ext i j
    simp only [Mcl, Matrix.reindex_apply, Matrix.submatrix_apply, e]
    fin_cases i <;> fin_cases j <;> simp [A', B, Ke, Le, C, Ae, Be, Ce] <;> norm_num
  have hHA' : IsHurwitz (Mcl A') := by
    rw [hM]; exact msddist_closedLoop_isHurwitz
  have h𝒪 : 𝒪 = !![1, 0, 0; 0, 1, 0; -1, -0.2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [𝒪, obsMatrix, Ae, Ce, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have h𝒪det : 𝒪.det = 1 := by rw [h𝒪, det_fin_three]; norm_num
  -- the closed-loop limit
  have hlim : ∀ (P : Matrix (Fin 2) (Fin 2) ℝ), IsHurwitz (Mcl P) → ∀ (r d : ℝ)
      (x : ℝ → Fin 2 → ℝ) (xe : ℝ → Fin 3 → ℝ),
      IsCTSolutionOn P (Matrix.fromCols B B) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) ![d]) x →
      IsCTSolutionOn (Ae - Le * Ce) (Matrix.fromCols Be Le) 0
        (fun t => Sum.elim (Ke *ᵥ xe t + ![4 * r]) (C *ᵥ x t)) xe →
      ∃ s : Fin 2 ⊕ Fin 3 → ℝ,
        Matrix.fromBlocks P (B * Ke) (Le * C) (Ae + Be * Ke - Le * Ce) *ᵥ s +
          Sum.elim (B *ᵥ ![4 * r] + B *ᵥ ![d]) (Be *ᵥ ![4 * r]) = 0 ∧
        Tendsto (fun t => Sum.elim (x t) (xe t)) atTop (𝓝 s) := by
    intro P hP r d x xe hx hxe
    exact tendsto_of_hasDerivWithinAt_of_isHurwitz finSumFinEquiv _ hP _ _
      (hS P r d x xe hx hxe)
  refine ⟨hAeL.symm, h𝒪, h𝒪det, ?_, hcpE, hX3, ?_, ?_, ?_, hΓ11, hΓ12, hΓ21, hΓ22, hKd, hN,
    ?_, ?_, ?_, ?_, ?_, hHA', ?_, ?_, ?_, ?_⟩
  · intro T hT
    rw [observableOn_iff_rank _ _ hT]
    have hrk : 𝒪.rank = 3 := by
      rw [Matrix.rank_of_isUnit]; · simp
      rw [Matrix.isUnit_iff_isUnit_det, h𝒪det]; exact isUnit_one
    rw [← Matrix.rank_submatrix (obsMatrix Ae Ce) (Equiv.prodUnique (Fin 3) (Fin 1)).symm
      (Equiv.refl _)]
    exact hrk
  · intro l₁ l₂ l₃
    rw [hcpE]
    constructor
    · rw [hX3']
      intro h
      have h0 := congrArg (fun p : ℝ[X] => p.coeff 0) h
      have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) h
      have h2 := congrArg (fun p : ℝ[X] => p.coeff 2) h
      simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, -map_add] at h0 h1 h2
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rw [hX3', show (0.2 : ℝ) + 11.8 = 12 by norm_num,
        show (1 : ℝ) + 44.64 + 0.2 * 11.8 = 48 by norm_num]
  · intro xe u y
    ext i; fin_cases i <;>
      simp [Ae, Be, Le, Ce, dotProduct, Fin.sum_univ_three, vecHead, vecTail] <;> ring
  · intro u y xe hxe hu hy t ht
    have hin : Continuous fun τ => Sum.elim ![u τ] ![y τ] := by
      refine continuous_pi fun i => ?_
      rcases i with i | i <;> fin_cases i
      exacts [hu, hy]
    have hder : ∀ s, 0 < s → HasDerivAt (fun τ => xe τ 2) (64 * (y s - xe s 0)) s := by
      intro s hs
      have h := hasDerivAt_pi.1 ((hxe.2 s hs.le hin.continuousAt.continuousWithinAt).hasDerivAt
        (Ici_mem_nhds hs)) 2
      convert h using 1
      simp [Ae, Le, Ce, Be, mulVec, dotProduct, Fin.sum_univ_three, Matrix.fromCols]; ring
    have hc : ContinuousOn (fun τ => 64 * (y τ - xe τ 0)) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact continuousOn_const.mul (hy.continuousOn.sub ((continuous_apply 0).comp_continuousOn
        (hxe.1.mono Set.Icc_subset_Ici_self)))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      ((continuous_apply 2).comp_continuousOn (hxe.1.mono Set.Icc_subset_Ici_self))
      (fun s hs => (hder s hs.1).hasDerivWithinAt) hc.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hFTC
    simp only [Function.comp_def] at hFTC
    linarith
  · intro xe r
    simp [Ke, dotProduct, Fin.sum_univ_three]; ring
  · rw [hcpMcl, hcpK, hcpLe]
  · rw [hspMcl, hspK, hspLe, Set.insert_union, Set.singleton_union]
  · have hH : IsHurwitz (Mcl A) := isHurwitz_of_spectrum_eq_union hspMcl hHK hHLe
    intro r d x xe hx hxe
    obtain ⟨s, hs, hT⟩ := hlim A hH r d x xe hx hxe
    obtain ⟨hx0, hx1, hh0, hh1, hh2⟩ : s (Sum.inl 0) = r ∧ s (Sum.inl 1) = 0 ∧
        s (Sum.inr 0) = r ∧ s (Sum.inr 1) = 0 ∧ s (Sum.inr 2) = d := by
      have e1 := congrFun hs (Sum.inl 0)
      have e2 := congrFun hs (Sum.inl 1)
      have e3 := congrFun hs (Sum.inr 0)
      have e4 := congrFun hs (Sum.inr 1)
      have e5 := congrFun hs (Sum.inr 2)
      simp only [fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
        Pi.sub_apply, add_mulVec, sub_mulVec, ← mulVec_mulVec] at e1 e2 e3 e4 e5
      simp [A, B, C, Ke, Le, Ae, Be, Ce, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three] at e1 e2 e3 e4 e5
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hxT : Tendsto x atTop (𝓝 ![r, 0]) := by
      rw [tendsto_pi_nhds]; intro i
      have := tendsto_pi_nhds.1 hT (Sum.inl i)
      fin_cases i
      · simpa [hx0] using this
      · simpa [hx1] using this
    have hxeT : Tendsto xe atTop (𝓝 ![r, 0, d]) := by
      rw [tendsto_pi_nhds]; intro i
      have := tendsto_pi_nhds.1 hT (Sum.inr i)
      fin_cases i
      · simpa [hh0] using this
      · simpa [hh1] using this
      · simpa [hh2] using this
    refine ⟨hxT, hxeT, ?_, by ring⟩
    have hc : Continuous fun v : Fin 3 → ℝ => (Ke *ᵥ v + ![4 * r]) 0 :=
      (continuous_apply 0).comp ((continuous_const.matrix_mulVec continuous_id).add
        continuous_const)
    have hval : (Ke *ᵥ ![r, 0, d] + ![4 * r]) 0 = r - d := by
      simp [Ke]; ring
    have := (hc.tendsto _).comp hxeT
    rw [hval] at this
    exact this
  · rw [hM]; exact msddist_closedLoop_eigenvalues
  · intro r d x xe hx hxe
    obtain ⟨s, hs, hT⟩ := hlim A' hHA' r d x xe hx hxe
    obtain ⟨hx0, hx1, hh0, hh1, hh2⟩ : s (Sum.inl 0) = r ∧ s (Sum.inl 1) = 0 ∧
        s (Sum.inr 0) = r ∧ s (Sum.inr 1) = 0 ∧ s (Sum.inr 2) = d - 0.1 * r := by
      have e1 := congrFun hs (Sum.inl 0)
      have e2 := congrFun hs (Sum.inl 1)
      have e3 := congrFun hs (Sum.inr 0)
      have e4 := congrFun hs (Sum.inr 1)
      have e5 := congrFun hs (Sum.inr 2)
      simp only [fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
        Pi.sub_apply, add_mulVec, sub_mulVec, ← mulVec_mulVec] at e1 e2 e3 e4 e5
      simp [A', B, C, Ke, Le, Ae, Be, Ce, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_three] at e1 e2 e3 e4 e5
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    constructor
    · rw [tendsto_pi_nhds]; intro i
      have := tendsto_pi_nhds.1 hT (Sum.inl i)
      fin_cases i
      · simpa [hx0] using this
      · simpa [hx1] using this
    · rw [tendsto_pi_nhds]; intro i
      have := tendsto_pi_nhds.1 hT (Sum.inr i)
      fin_cases i
      · simpa [hh0] using this
      · simpa [hh1] using this
      · simpa [hh2] using this
  · intro r d x hx
    have hABK' : A' + B * K = !![0, 1; -4.1, -2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A', B, K] <;> norm_num
    have hH : IsHurwitz (Matrix.reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2))
        (A' + B * K)) := by
      rw [Matrix.reindex_refl_refl]
      refine isHurwitz_of_charpoly_quadratic _ 2 4.1 ?_ (by norm_num) (by norm_num)
      rw [hABK', charpoly_fin_two]
      simp only [trace_fin_two_of, det_fin_two_of]
      rw [show (0 : ℝ) + -2 = -2 by norm_num, show (0 : ℝ) * -2 - 1 * -4.1 = 4.1 by norm_num,
        map_neg]
      ring
    have hSx : ∀ t, 0 ≤ t → HasDerivWithinAt x ((A' + B * K) *ᵥ x t + B *ᵥ ![4 * r + d])
        (Set.Ici 0) t := by
      intro t ht
      have hu : ContinuousWithinAt (fun s => K *ᵥ x s + ![4 * r]) (Set.Ici 0) t :=
        (continuousWithinAt_mulVec' K (hx.1 t ht)).add continuousWithinAt_const
      refine (hx.2 t ht (hcw _ _ t hu continuousWithinAt_const)).congr_deriv ?_
      ext i; fin_cases i <;>
        simp [A', B, K, mulVec, dotProduct, Fin.sum_univ_two, Matrix.fromCols]; ring
    obtain ⟨s, hs, hT⟩ := tendsto_of_hasDerivWithinAt_of_isHurwitz (Equiv.refl (Fin 2)) _ hH _ _
      hSx
    have hs0 : s 0 = (4 * r + d) / 4.1 := by
      have e1 := congrFun hs 0
      have e2 := congrFun hs 1
      rw [hABK'] at e1 e2
      simp [B, dotProduct, Fin.sum_univ_two] at e1 e2
      rw [eq_div_iff (by norm_num)]; linarith
    rw [← hs0]
    exact tendsto_pi_nhds.1 hT 0
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-- `l19:thm:dt` Discrete-time integral action, `Ā_d = [A, 0; C, I]`, `B̄ = [B; 0]`: (i) `(Ā_d, B̄)`
is
reachable iff `(A, B)` is reachable and `rank [A - I, B; C, 0] = n + p`; (ii) if `Ā_d + B̄K̄` is
Schur
then for every constant `r`, `d` and every initial condition `y(k) → r`, and the same holds for
every
plant `(A', B', C', E')` for which the closed loop remains Schur.
DECISION: reachable is `rank 𝒞 = n` (Ch. 17); the closed loop is
`x̄(k + 1) = (Ā_d + B̄K̄)x̄(k) + Ēd + R̄r` from §19.6, stated for an arbitrary plant `(A', B', C',
E')`
(the nominal plant is the case `A' = A`, …). -/
theorem dt_integral (A A' : Matrix (Fin n) (Fin n) ℝ) (B B' : Matrix (Fin n) (Fin m) ℝ)
    (C C' : Matrix (Fin p) (Fin n) ℝ) (E' : Matrix (Fin n) (Fin q) ℝ) :
    let Abd : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin p) (Fin n) ℝ →
        Matrix (Fin (n + p)) (Fin (n + p)) ℝ := fun A C =>
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 C 1)
    let Bbar : Matrix (Fin n) (Fin m) ℝ → Matrix (Fin (n + p)) (Fin m) ℝ := fun B =>
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows B 0)
    let Eb : Matrix (Fin (n + p)) (Fin q) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows E' 0)
    let Rb : Matrix (Fin (n + p)) (Fin p) ℝ :=
      Matrix.reindex finSumFinEquiv (Equiv.refl _) (Matrix.fromRows 0 (-1))
    ((ctrbMatrix (Abd A C) (Bbar B)).rank = n + p ↔
      (ctrbMatrix A B).rank = n ∧ (Matrix.fromBlocks (A - 1) B C 0).rank = n + p) ∧
    ∀ Kb : Matrix (Fin m) (Fin (n + p)) ℝ, IsSchur (Abd A' C' + Bbar B' * Kb) →
      ∀ (r : Fin p → ℝ) (d : Fin q → ℝ) (xb : ℕ → Fin (n + p) → ℝ),
        (∀ k, xb (k + 1) = (Abd A' C' + Bbar B' * Kb) *ᵥ xb k + Eb *ᵥ d + Rb *ᵥ r) →
        Tendsto (fun k => C' *ᵥ (fun i => xb k (Fin.castAdd p i))) atTop (𝓝 r) :=
  LinearSystems.dt_integral_action_regulation A A' B B' C C' E'

/-- `l19:ex:dtscalar` Deadbeat integral control of `x(k + 1) = 2x(k) + u(k)`, `y = x`: `Ā_d`, `B̄`,
`𝒞(Ā_d, B̄)` with `det 𝒞 = 1` (reachable), `[A - I, B; C, 0]` with determinant `-1`; the closed-loop
characteristic polynomial for `K̄ = [k₁, k₂]`; the deadbeat gain `K̄ = [-3, -1]` with
`(Ā_d + B̄K̄)² = 0`; from `x̄(0) = 0`: `x̄(1) = (0, -r)`, `x̄(k) = (r, -2r)` for `k ≥ 2`, `σ_ss
= -2r`,
`u_ss = -r` (and `r = 2r + u_ss`); `u(0) = 0`, `u(1) = r`.
DECISION: `x̄ = (x, σ)` on `Fin 2`; "reaches `r` at the second step and stays there" is
`x̄(k) = (r, -2r)` for every `k ≥ 2` with `x̄(1)₁ = 0 ≠ r` when `r ≠ 0`; the input is `u(k) =
K̄x̄(k)`. -/
theorem dtscalar_example :
    let Abd : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 1]
    let Bb : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let Kb : Matrix (Fin 1) (Fin 2) ℝ := !![-3, -1]
    let 𝒞 : Matrix (Fin 2) (Fin 2) ℝ := (ctrbMatrix Abd Bb).submatrix id (fun j => (j, (0 : Fin 1)))
    Abd = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (!![2] : Matrix (Fin 1) (Fin 1) ℝ) 0 !![1] (1 : Matrix (Fin 1) (Fin 1) ℝ))
          ∧
    𝒞 = !![1, 2; 0, 1] ∧ 𝒞.det = 1 ∧ (ctrbMatrix Abd Bb).rank = 2 ∧
    (!![2 - 1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 ∧
    (∀ k₁ k₂ : ℝ, Abd + Bb * !![k₁, k₂] = !![2 + k₁, k₂; 1, 1] ∧
      (Abd + Bb * !![k₁, k₂]).charpoly =
        X ^ 2 - Polynomial.C (3 + k₁) * X + Polynomial.C (2 + k₁ - k₂)) ∧
    (∀ k₁ k₂ : ℝ, (Abd + Bb * !![k₁, k₂]).charpoly = X ^ 2 ↔ k₁ = -3 ∧ k₂ = -1) ∧
    Abd + Bb * Kb = !![-1, -1; 1, 1] ∧ (Abd + Bb * Kb) ^ 2 = 0 ∧
    ∀ (r : ℝ) (xb : ℕ → Fin 2 → ℝ), xb 0 = 0 →
      (∀ k, xb (k + 1) = (Abd + Bb * Kb) *ᵥ xb k + ![0, -r]) →
      xb 1 = ![0, -r] ∧ xb 2 = ![r, -2 * r] ∧ xb 3 = xb 2 ∧ (∀ k, 2 ≤ k → xb k = ![r, -2 * r]) ∧
      (Kb *ᵥ ![r, -2 * r]) 0 = -r ∧ -3 * r + 2 * r = -r ∧ r = 2 * r + -r ∧
      (Kb *ᵥ xb 0) 0 = 0 ∧ (Kb *ᵥ xb 1) 0 = r := by
  intro Abd Bb Kb 𝒞
  have hC : 𝒞 = !![1, 2; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [𝒞, ctrbMatrix, Abd, Bb, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  have hCdet : 𝒞.det = 1 := by rw [hC]; simp [det_fin_two]
  have hM : Abd + Bb * Kb = !![-1, -1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Abd, Bb, Kb]
  have hrec : ∀ (r : ℝ) (v : Fin 2 → ℝ), (Abd + Bb * Kb) *ᵥ v + ![0, -r] =
      ![-v 0 - v 1, v 0 + v 1 - r] := by
    intro r v
    rw [hM]
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> ring
  refine ⟨?_, hC, hCdet, ?_, ?_, ?_, ?_, hM, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · refine le_antisymm (by simpa using rank_le_card_height (ctrbMatrix Abd Bb)) ?_
    have h2 : 𝒞.rank = 2 := by
      rw [rank_of_isUnit 𝒞 (by rw [isUnit_iff_isUnit_det, hCdet]; exact isUnit_one)]
      simp
    have h3 := rank_submatrix_le (ctrbMatrix Abd Bb) id (fun j : Fin 2 => (j, (0 : Fin 1)))
    change 𝒞.rank ≤ _ at h3
    rwa [h2] at h3
  · simp [det_fin_two]
  · intro k₁ k₂
    have hK : Abd + Bb * !![k₁, k₂] = !![2 + k₁, k₂; 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Abd, Bb]
    refine ⟨hK, ?_⟩
    have ht : (!![2 + k₁, k₂; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 + k₁ := by
      simp [trace_fin_two]; ring
    have hd : (!![2 + k₁, k₂; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 2 + k₁ - k₂ := by
      simp [det_fin_two]
    rw [hK, charpoly_fin_two, ht, hd]
  · intro k₁ k₂
    have hK : (Abd + Bb * !![k₁, k₂]).charpoly =
        X ^ 2 - Polynomial.C (3 + k₁) * X + Polynomial.C (2 + k₁ - k₂) := by
      have : Abd + Bb * !![k₁, k₂] = !![2 + k₁, k₂; 1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Abd, Bb]
      have ht : (!![2 + k₁, k₂; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 + k₁ := by
        simp [trace_fin_two]; ring
      have hd : (!![2 + k₁, k₂; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 2 + k₁ - k₂ := by
        simp [det_fin_two]
      rw [this, charpoly_fin_two, ht, hd]
    rw [hK]
    constructor
    · intro h
      have h1 := congrArg (fun P : Polynomial ℝ => P.coeff 1) h
      have h0 := congrArg (fun P : Polynomial ℝ => P.coeff 0) h
      simp [Polynomial.coeff_X, Polynomial.coeff_C] at h1 h0
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [hM, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro r xb h0 hstep
    have h1 : xb 1 = ![0, -r] := by
      rw [hstep, hrec, h0]
      simp
    have h2 : xb 2 = ![r, -2 * r] := by
      rw [hstep, hrec, h1]
      ext i
      fin_cases i <;> simp
      ring
    have hk : ∀ k, 2 ≤ k → xb k = ![r, -2 * r] := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact h2
      | succ k _ ih =>
        rw [hstep, hrec, ih]
        ext i
        fin_cases i <;> simp
        ring
    refine ⟨h1, h2, by rw [hk 3 (by norm_num), h2], hk, ?_, by ring, by ring, ?_, ?_⟩
    · simp [Kb, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [h0]
    · simp [h1, Kb, mulVec, dotProduct, Fin.sum_univ_two]

/-- `l19:def:exosystem` Exosystem `ẇ = Sw`, `r = Qw`, `d = Fw`; the classes `S_r`, `S_d` are all
such
`r`, `d` as `w(0)` ranges over `ℝˢ`. Constant signals are the case `S = 0`; sinusoids of frequency
`ω`
the case `S = [0, ω; -ω, 0]`; polynomials of degree less than `s` the case of a single nilpotent
Jordan block.
DECISION: the classes are the approved `exoClass S Q`, `exoClass S F`; the three cases are read with
the output reading the exosystem state directly: `S = 0` with `s = p`, `Q = I` gives exactly the
constant signals; `S = [0, ω; -ω, 0]` with `Q = [1, 0]` gives exactly `a cos ωt + b sin ωt`;
the `s × s` block with ones on the superdiagonal and `Q = e₁ᵀ` gives exactly the polynomials of
degree `< s`. -/
theorem exosystem_spec {s : ℕ} (S : Matrix (Fin s) (Fin s) ℝ) (Q : Matrix (Fin p) (Fin s) ℝ)
    (F : Matrix (Fin q) (Fin s) ℝ) (ω : ℝ) :
    exoClass S Q = {r | ∃ w₀ : Fin s → ℝ, ∀ t, r t = Q *ᵥ (expm S t *ᵥ w₀)} ∧
    exoClass S F = {d | ∃ w₀ : Fin s → ℝ, ∀ t, d t = F *ᵥ (expm S t *ᵥ w₀)} ∧
    exoClass (0 : Matrix (Fin p) (Fin p) ℝ) 1 = {r | ∃ c : Fin p → ℝ, ∀ t, r t = c} ∧
    exoClass (!![0, ω; -ω, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![1, 0] =
      {r | ∃ a b : ℝ, ∀ t, r t = ![a * Real.cos (ω * t) + b * Real.sin (ω * t)]} ∧
    exoClass (Matrix.of fun i j : Fin s => if (j : ℕ) = i + 1 then (1 : ℝ) else 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin s) => if (j : ℕ) = 0 then (1 : ℝ) else 0) =
      {r | ∃ c : Fin s → ℝ, ∀ t, r t = ![∑ i, c i * t ^ (i : ℕ)]} :=
  LinearSystems.exoClass_examples S Q F ω

/-- `l19:def:francis` The Francis equations `XS = AX + BU + EF`, `CX = Q`; for `S = 0`, `s = p`,
`Q = I`, `F = 0` they are the regulator equations, with `x_ss = Xr`, `u_ss = Ur`.
DECISION: "they are the regulator equations" is: `(X, U)` solves them iff `(Xr, Ur)` solves the
regulator equations for every `r`. -/
theorem francis_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (E : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (U : Matrix (Fin m) (Fin p) ℝ) :
    (X * (0 : Matrix (Fin p) (Fin p) ℝ) = A * X + B * U + E * (0 : Matrix (Fin q) (Fin p) ℝ) ∧ C * X
        = 1) ↔
      ∀ r : Fin p → ℝ, A *ᵥ (X *ᵥ r) + B *ᵥ (U *ᵥ r) = 0 ∧ C *ᵥ (X *ᵥ r) = r :=
  LinearSystems.francis_equations_iff A B C E X U

/-- `l19:thm:francis` Regulation with an exosystem: (i) if `(X, U)` solves the Francis equations and
`A + BK` is Hurwitz, `u = K(x - Xw) + Uw` gives `x(t) - Xw(t) → 0` and `e(t) = y(t) - r(t) → 0`
exponentially, for every `x(0)`, `w(0)`; (ii) for `p = m` the Francis equations have a unique
solution
for every `Q` and `F` iff `Π(λ) = [A - λI, B; C, 0]` is invertible for every eigenvalue `λ` of `S`.
DECISION: `w(t) = e^{St}w(0)`, `r = Qw`, `d = Fw`; the plant solution is `IsCTSolutionOn` with input
`(u, d)`; `Π(λ)` over `ℂ`; "unique solution for every `Q` and `F`" is `∃!` for each `(Q, F)`. -/
theorem francis {s : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (E : Matrix (Fin n) (Fin q) ℝ) (S : Matrix (Fin s) (Fin s) ℝ) :
    (∀ (C : Matrix (Fin p) (Fin n) ℝ) (Q : Matrix (Fin p) (Fin s) ℝ)
        (F : Matrix (Fin q) (Fin s) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
        (U : Matrix (Fin m) (Fin s) ℝ) (K : Matrix (Fin m) (Fin n) ℝ),
      X * S = A * X + B * U + E * F → C * X = Q → IsHurwitz (A + B * K) →
      ∀ (w₀ : Fin s → ℝ) (x : ℝ → Fin n → ℝ),
        let w : ℝ → Fin s → ℝ := fun t => expm S t *ᵥ w₀
        IsCTSolutionOn A (Matrix.fromCols B E) 0
          (fun t => Sum.elim (K *ᵥ (x t - X *ᵥ w t) + U *ᵥ w t) (F *ᵥ w t)) x →
        (∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          Real.sqrt ((x t - X *ᵥ w t) ⬝ᵥ (x t - X *ᵥ w t)) ≤ c * Real.exp (-α * t)) ∧
        ∃ c α : ℝ, 0 < α ∧ ∀ t, 0 ≤ t →
          Real.sqrt ((C *ᵥ x t - Q *ᵥ w t) ⬝ᵥ (C *ᵥ x t - Q *ᵥ w t)) ≤ c * Real.exp (-α * t)) ∧
    ∀ C : Matrix (Fin m) (Fin n) ℝ,
      (∀ (Q : Matrix (Fin m) (Fin s) ℝ) (F : Matrix (Fin q) (Fin s) ℝ),
        ∃! XU : Matrix (Fin n) (Fin s) ℝ × Matrix (Fin m) (Fin s) ℝ,
          XU.1 * S = A * XU.1 + B * XU.2 + E * F ∧ C * XU.1 = Q) ↔
      ∀ μ ∈ spectrum ℂ (toℂ S),
        IsUnit (Matrix.fromBlocks (toℂ A - μ • 1) (toℂ B) (toℂ C) 0).det :=
  LinearSystems.francis_regulation A B E S

end LinearSystemsBook.Ch19

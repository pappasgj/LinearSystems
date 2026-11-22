import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability

/-!
# Getting started with LinearSystems

LinearSystems is a Lean 4 library for linear systems theory, built on Mathlib. It follows
*Linear Systems Theory: From Linear Algebra to the Kalman Filter*: every definition and theorem
names the result of the book it formalizes.

This page works through one small system, the cart on a line, from its model to its
controllability, the cheapest input that moves it, and what one sensor can see.
Every line below is checked by Lean.
-/

open Matrix LinearSystems

namespace LinearSystemsTutorial

/-! ## 1. A system is a pair of matrices

The cart has position `x₁` and velocity `x₂`, and we push it with a force `u`:
`ẋ₁ = x₂`, `ẋ₂ = u`. In state-space form `ẋ = Ax + Bu`. In Lean, matrices are indexed by
`Fin n`, the numbers `0, …, n − 1`, and `!![…]` writes a matrix row by row. -/

/-- The cart's state matrix. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The cart's input matrix: the force acts on the velocity. -/
def B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-! ## 2. Is the cart controllable?

`ControllableOn A B T` says that from every state the system can be steered to every other state
in time `T`, with an input of finite energy (Definition 13.1). Checking it from the definition
means solving a control problem. The Kalman rank test (Theorem 13.6) turns it into a matrix
computation: build the controllability matrix `[B  AB  ⋯  Aⁿ⁻¹B]` and check its rank. -/

/-- The general test, for any number of inputs. -/
example {T : ℝ} (hT : 0 < T) : ControllableOn A B T ↔ (ctrbMatrix A B).rank = 2 :=
  controllableOn_iff_rank_ctrb A B hT

/-- With one input the controllability matrix is square, and the test is a determinant.
For the cart it is `[B  AB] = !![0, 1; 1, 0]`, with determinant `−1 ≠ 0`. -/
theorem cart_controllable {T : ℝ} (hT : 0 < T) : ControllableOn A B T := by
  rw [controllableOn_iff_det_ctrb A B hT]
  simp [ctrbMatrix, A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 3. The cheapest input

Among all the inputs that move the system from `x₀` to `x₁` in time `T`, one uses the least
energy `∫₀ᵀ ‖u(t)‖² dt`. It is built from the controllability Gramian, `minEnergyInput`
(Theorem 13.3). For the cart, going from rest at 0 to rest at 1 in one second, it works out to
`u(t) = 6 − 12t` (Example 13.1, `LinearSystemsBook.cart_example`). -/

/-- The minimum-energy input is admissible and reaches the target. -/
example (x₀ x₁ : Fin 2 → ℝ) :
    let u := minEnergyInput A B 1 (x₁ - expm A 1 *ᵥ x₀)
    Admissible 1 u ∧ finalState A B 1 x₀ u = x₁ :=
  let h := minEnergy A B one_pos (cart_controllable one_pos) x₀ x₁
  ⟨h.1, h.2.1⟩

/-! ## 4. What can one sensor see?

Suppose we measure only the position, `y = Cx` with `C = [1 0]`. The system is observable if the
output over `[0, T]` determines the initial state (Definition 14.1). By duality (Theorem 14.3),
`(A, C)` is observable exactly when `(Aᵀ, Cᵀ)` is controllable, so the test from §2 applies. -/

/-- The position sensor. -/
def C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

theorem cart_observable {T : ℝ} (hT : 0 < T) : ObservableOn A C T := by
  rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_det_ctrb _ _ hT]
  simp [ctrbMatrix, A, C, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 5. Where to go next

* Stability: `IsHurwitz`, the Lyapunov equation, and Lyapunov's theorems (Stability/LTI,
  Stability/Lyapunov).
* Structure: the Kalman decomposition (Structure/Kalman), realization and minimality
  (Structure/Realization), and balanced truncation (Structure/BalancedTruncation).
* Every definition and theorem links back to its result in the book, at
  georgejpappas.org/book. -/

end LinearSystemsTutorial

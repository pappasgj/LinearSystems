/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 6 (Linear Systems and Functions of a Matrix)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. No standing assumptions.

Conventions (DICTIONARY.md):
- an abstract system is its response map `S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ`
  (initial state, input signal ↦ output signal), signals on all of a time set `𝕋` and compared
  only at `t ≥ t₀`; time-invariance needs the initial time, `S t₀ x₀ u t`
  (`conv-system-signals`); discrete time is `ℤ` (or `ℕ` with the approved `dtState` when the
  book starts at `0`), continuous time is `ℝ`; scalar signals live in `Fin 1`; a system without
  state has `n = 0`;
- state, memoryless, linear and time-invariant are `IsStateResponse`,
  `IsMemoryless`, `IsLinearResponse` (input space a `Submodule`), `IsTimeInvariant`; the delay
  operator is `delay`;
- a function of a matrix is given by its coefficient sequence `c : ℕ → 𝕂` (`𝕂 = ℝ` or `ℂ`,
  `RCLike`): `f(A)` is `matFun c A`, "`f(A)` is defined" is `IsMatFunDefined c A` (always
  stated before `matFun` is used), the radius is `powRadius c`, the scalar function is
  `powSeriesFun c`, `f^{(j)}(λ)` is `iteratedDeriv j (powSeriesFun c) λ`, `|λ| < r` is
  `(‖λ‖₊ : ENNReal) < powRadius c`; a real `A` with complex eigenvalues enters as `toℂ A`, and
  `matFun_real_complex` links `f(toℂ A)` to the real `f(A)`;
- `p(A)` is `Polynomial.aeval A p`; `e^{At}` for real `A` is the approved `expm A t`, for a
  general `𝕂` it is `NormedSpace.exp ((t : 𝕂) • A)`; `sin A`, `cos A` are `matSin`, `matCos`;
- `‖A‖₂` is the approved `matNorm2` (real) or the operator norm of `Matrix.toEuclideanCLM A`
  (complex); eigenvalues are `spectrum ℂ (toℂ A)`, lists with repetition `χ_A = ∏ (X - μᵢ)`
  (approved `conv-eigenvalue-lists`); `diag(A₁, …, A_q)` is `Matrix.blockDiagonal'`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch06

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 6.1 System responses -/

/-- `l06:def:response` `x(t₀)` is the state of the system with response map `𝒮` if the output on
`[t₀, ∞)` is `𝒮(x(t₀), u)`, depending on the input only through `u` on `[t₀, ∞)`; the system is
memoryless if `y(t) = g(t, u(t))` for its inputs `u ∈ 𝒰`.
DECISION: the response map is a function on all signals over a time set `𝕋` (`ℤ` or `ℝ`), the
input class is a set `U`. "Minimal information" and "if the output depends on the input alone,
the system has no state" are informal. -/
theorem response_spec {𝕋 : Type*} [LE 𝕋] (U : Set (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsStateResponse U t₀ S ↔
      ∀ x₀, ∀ u ∈ U, ∀ u' ∈ U, (∀ t, t₀ ≤ t → u t = u' t) →
        ∀ t, t₀ ≤ t → S x₀ u t = S x₀ u' t) ∧
    (IsMemoryless U t₀ S ↔
      ∃ g : 𝕋 → (Fin m → ℝ) → Fin p → ℝ, ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = g t (u t)) :=
  LinearSystems.response_spec U t₀ S

/-- `l06:ex:accumulator` For `x(t+1) = x(t) + u(t)`, `y = x` (scalar, `t ≥ t₀`):
`x(t₀+1) = x(t₀) + u(t₀)`, `x(t₀+2) = x(t₀) + u(t₀) + u(t₀+1)` and
`y(t) = 𝒮(x(t₀), u)(t) = x(t₀) + ∑_{k=t₀}^{t-1} u(k)`; the running total is a state;
with `x(0) = 3`, `u = 1, -2, 4` the outputs are `3, 4, 2, 6`.
DECISION: time `ℤ`; scalars are `Fin 1` vectors. -/
theorem accumulator_example :
    let S : ℤ → (Fin 1 → ℝ) → (ℤ → Fin 1 → ℝ) → ℤ → Fin 1 → ℝ :=
      fun t₀ x₀ u t => x₀ + ∑ k ∈ Finset.Ico t₀ t, u k
    (∀ (t₀ : ℤ) (x u : ℤ → Fin 1 → ℝ), (∀ t, t₀ ≤ t → x (t + 1) = x t + u t) →
      x (t₀ + 1) = x t₀ + u t₀ ∧ x (t₀ + 2) = x t₀ + u t₀ + u (t₀ + 1) ∧
      ∀ t, t₀ ≤ t → x t = S t₀ (x t₀) u t) ∧
    (∀ t₀ : ℤ, IsStateResponse Set.univ t₀ (S t₀)) ∧
    ∀ u : ℤ → Fin 1 → ℝ, u 0 = ![1] → u 1 = ![-2] → u 2 = ![4] →
      S 0 ![3] u 0 = ![3] ∧ S 0 ![3] u 1 = ![4] ∧ S 0 ![3] u 2 = ![2] ∧
        S 0 ![3] u 3 = ![6] := by
  intro S
  refine ⟨fun t₀ x u hx => ⟨hx t₀ le_rfl, ?_, ?_⟩, fun t₀ x₀ u _ u' _ hu t _ => ?_, ?_⟩
  · rw [show t₀ + 2 = t₀ + 1 + 1 by ring, hx (t₀ + 1) (by lia), hx t₀ le_rfl]
  · intro t ht
    induction t, ht using Int.leInduction with
    | base => simp [S]
    | succ t ht ih =>
      rw [hx t ht, ih]
      simp only [S, ← Finset.insert_Ico_right_eq_Ico_add_one ht,
        Finset.sum_insert Finset.right_notMem_Ico]
      abel
  · simp only [S]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hu k (Finset.mem_Ico.1 hk).1
  · intro u h0 h1 h2
    have e1 : Finset.Ico (0 : ℤ) 1 = {0} := by decide
    have e2 : Finset.Ico (0 : ℤ) 2 = {0, 1} := by decide
    have e3 : Finset.Ico (0 : ℤ) 3 = {0, 1, 2} := by decide
    simp only [S, e1, e2, e3, Finset.Ico_self, Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_insert (show (0 : ℤ) ∉ ({1} : Finset ℤ) by decide),
      Finset.sum_insert (show (0 : ℤ) ∉ ({1, 2} : Finset ℤ) by decide),
      Finset.sum_insert (show (1 : ℤ) ∉ ({2} : Finset ℤ) by decide), h0, h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> norm_num

/-- `l06:pro:dtresponse` For `x(t+1) = Ax(t) + Bu(t)`, `y = Cx`, `x(0) = x₀`: for every `t ≥ 0`,
`x(t) = Aᵗx₀ + ∑_{k<t} A^{t-1-k}Bu(k)` and `y(t) = 𝒮(x₀, u)(t) = CAᵗx₀ + ∑_{k<t} CA^{t-1-k}Bu(k)`
(empty sum zero); `x₀` and `u(0), …, u(t-1)` determine `y(t)`.
DECISION: `x` is any solution (`IsDTSolution`) with `x 0 = x₀`; it equals the approved
`dtState`. -/
theorem dt_response (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ)
    (hx : IsDTSolution (fun _ => A) (fun _ => B) u x) (h0 : x 0 = x₀) :
    (∀ t, x t = A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B) *ᵥ u k) ∧
    (∀ t, C *ᵥ x t =
      (C * A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k) ∧
    (∀ t, x t = dtState A B x₀ u t) ∧
    ∀ (t : ℕ) (u' : ℕ → Fin m → ℝ) (x' : ℕ → Fin n → ℝ),
      IsDTSolution (fun _ => A) (fun _ => B) u' x' → x' 0 = x₀ → (∀ k < t, u' k = u k) →
        C *ᵥ x' t = C *ᵥ x t :=
  LinearSystems.dt_response A B C x₀ u x hx h0

/-- Helper (no book label, l06:ex:dtnumeric): `[1 1; 0 1]ᵏ = [1 k; 0 1]`. -/
lemma ch06d_pow_shear (k : ℕ) :
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k = !![1, (k : ℝ); 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- `l06:ex:dtnumeric` `A = [1 1; 0 1]`, `B = (0, 1)ᵀ`, `C = [1 0]`, `x₀ = (1, 0)ᵀ`,
`u = 1, -1, 2`: `x(1) = (1, 1)`, `x(2) = (2, 0)`, `x(3) = (2, 2)`, `y = 1, 1, 2, 2`;
`Aᵏ = [1 k; 0 1]`, `CA³x₀ = 1`, `CA²Bu(0) = 2`, `CABu(1) = -1`, `CBu(2) = 0`, sum `2 = y(3)`;
`CB = 0`. -/
theorem dtnumeric_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    ∀ u : ℕ → Fin 1 → ℝ, u 0 = ![1] → u 1 = ![-1] → u 2 = ![2] →
    let x := dtState A B x₀ u
    x 1 = A *ᵥ x₀ + B *ᵥ u 0 ∧ A *ᵥ x₀ = ![1, 0] ∧ B *ᵥ u 0 = ![0, 1] ∧ x 1 = ![1, 1] ∧
    x 2 = A *ᵥ x 1 + B *ᵥ u 1 ∧ A *ᵥ x 1 = ![2, 1] ∧ B *ᵥ u 1 = ![0, -1] ∧ x 2 = ![2, 0] ∧
    x 3 = A *ᵥ x 2 + B *ᵥ u 2 ∧ A *ᵥ x 2 = ![2, 0] ∧ B *ᵥ u 2 = ![0, 2] ∧ x 3 = ![2, 2] ∧
    C *ᵥ x 0 = ![1] ∧ C *ᵥ x 1 = ![1] ∧ C *ᵥ x 2 = ![2] ∧ C *ᵥ x 3 = ![2] ∧
    (∀ k : ℕ, A ^ k = !![1, (k : ℝ); 0, 1]) ∧
    (C * A ^ 3) *ᵥ x₀ = ![1] ∧ (C * A ^ 2 * B) *ᵥ u 0 = ![2] ∧
    (C * A * B) *ᵥ u 1 = ![-1] ∧ (C * B) *ᵥ u 2 = ![0] ∧
    (C * A ^ 3) *ᵥ x₀ + (C * A ^ 2 * B) *ᵥ u 0 + (C * A * B) *ᵥ u 1 + (C * B) *ᵥ u 2 =
      C *ᵥ x 3 ∧
    C * B = 0 := by
  intro A B C x₀ u h0 h1 h2 x
  have hP : ∀ k : ℕ, A ^ k = !![1, (k : ℝ); 0, 1] := ch06d_pow_shear
  have hx1 : x 1 = A *ᵥ x₀ + B *ᵥ u 0 := rfl
  have hx2 : x 2 = A *ᵥ x 1 + B *ᵥ u 1 := rfl
  have hx3 : x 3 = A *ᵥ x 2 + B *ᵥ u 2 := rfl
  have v1 : A *ᵥ x₀ = ![1, 0] := by
    ext i; fin_cases i <;> simp [A, x₀, mulVec, dotProduct, Fin.sum_univ_two]
  have v2 : B *ᵥ u 0 = ![0, 1] := by
    ext i; fin_cases i <;> simp [B, h0, mulVec, dotProduct]
  have e1 : x 1 = ![1, 1] := by
    rw [hx1, v1, v2]; ext i; fin_cases i <;> simp
  have v3 : A *ᵥ x 1 = ![2, 1] := by
    rw [e1]; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have v4 : B *ᵥ u 1 = ![0, -1] := by
    ext i; fin_cases i <;> simp [B, h1, mulVec, dotProduct]
  have e2 : x 2 = ![2, 0] := by
    rw [hx2, v3, v4]; ext i; fin_cases i <;> simp
  have v5 : A *ᵥ x 2 = ![2, 0] := by
    rw [e2]; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have v6 : B *ᵥ u 2 = ![0, 2] := by
    ext i; fin_cases i <;> simp [B, h2, mulVec, dotProduct]
  have e3 : x 3 = ![2, 2] := by
    rw [hx3, v5, v6]; ext i; fin_cases i <;> simp
  have y3 : C *ᵥ x 3 = ![2] := by
    rw [e3]; ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  have w1 : (C * A ^ 3) *ᵥ x₀ = ![1] := by
    rw [hP]; ext i; fin_cases i; simp [C, x₀, mulVec, dotProduct, Fin.sum_univ_two]
  have w2 : (C * A ^ 2 * B) *ᵥ u 0 = ![2] := by
    rw [hP, h0]; ext i; fin_cases i
    simp [C, B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have w3 : (C * A * B) *ᵥ u 1 = ![-1] := by
    rw [h1]; ext i; fin_cases i
    simp [A, C, B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have w4 : (C * B) *ᵥ u 2 = ![0] := by
    rw [h2]; ext i; fin_cases i
    simp [C, B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  refine ⟨hx1, v1, v2, e1, hx2, v3, v4, e2, hx3, v5, v6, e3, ?_, ?_, ?_, y3, hP, w1, w2, w3, w4,
    ?_, ?_⟩
  · ext i; fin_cases i; simp [x, C, x₀, dtState, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [e1]; ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [e2]; ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [w1, w2, w3, w4, y3]; ext i; fin_cases i; norm_num
  · ext i j; fin_cases i; fin_cases j; simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- `l06:ex:fir` The filter `y(t) = u(t-1) + 2u(t-2)` with state `x(t) = (u(t-1), u(t-2))ᵀ` is
`x(t+1) = [0 0; 1 0]x(t) + (1, 0)ᵀu(t)`, `y = [1 2]x`; the output from `t₀` depends on the
inputs at `t₀ - 1`, `t₀ - 2`; `A² = 0`, so `CAᵗx₀ = 0` for `t ≥ 2` (the output is then a
function of the input alone); the state is needed at `t₀` and `t₀ + 1`.
DECISION: the filter on time `ℤ`; the state-space response from `t₀ = 0` via `dtState` on `ℕ`;
"the system has a state, because the two stored inputs are needed" is: the outputs at `0` and `1`
(with the input) determine `x₀`, plus their formulas. -/
theorem fir_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
    let S : (Fin 2 → ℝ) → (ℕ → Fin 1 → ℝ) → ℕ → Fin 1 → ℝ :=
      fun x₀ u t => C *ᵥ dtState A B x₀ u t
    (∀ (u : ℤ → ℝ) (t : ℤ),
      ![u (t + 1 - 1), u (t + 1 - 2)] = A *ᵥ ![u (t - 1), u (t - 2)] + B *ᵥ ![u t] ∧
      (C *ᵥ ![u (t - 1), u (t - 2)]) 0 = u (t - 1) + 2 * u (t - 2)) ∧
    (∀ t₀ : ℤ, ∃ u u' : ℤ → ℝ, (∀ t, t₀ ≤ t → u t = u' t) ∧
      u (t₀ - 1) + 2 * u (t₀ - 2) ≠ u' (t₀ - 1) + 2 * u' (t₀ - 2)) ∧
    A ^ 2 = 0 ∧ (∀ t : ℕ, 2 ≤ t → ∀ x₀, (C * A ^ t) *ᵥ x₀ = 0) ∧
    (∀ x₀ u t, 2 ≤ t → S x₀ u t = S 0 u t) ∧
    (∀ x₀ x₀' u, S x₀ u 0 = S x₀' u 0 → S x₀ u 1 = S x₀' u 1 → x₀ = x₀') ∧
    ∀ x₀ u, S x₀ u 0 = ![x₀ 0 + 2 * x₀ 1] ∧ S x₀ u 1 = ![u 0 0 + 2 * x₀ 0] := by
  intro A B C S
  have hA2 : A ^ 2 = 0 := by
    rw [sq, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAt : ∀ t : ℕ, 2 ≤ t → A ^ t = 0 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, hA2, zero_mul]
  have hform : ∀ x₀ u, S x₀ u 0 = ![x₀ 0 + 2 * x₀ 1] ∧ S x₀ u 1 = ![u 0 0 + 2 * x₀ 0] := by
    intro x₀ u
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [S, A, B, C, dtState, dotProduct, Fin.sum_univ_two]
  refine ⟨fun u t => ⟨?_, ?_⟩, fun t₀ => ?_, hA2, fun t ht x₀ => ?_, fun x₀ u t ht => ?_,
    fun x₀ x₀' u h0 h1 => ?_, hform⟩
  · rw [show t + 1 - 2 = t - 1 by ring, add_sub_cancel_right]
    ext i; fin_cases i <;> simp [A, B]
  · simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨0, fun t => if t < t₀ then 1 else 0, fun t ht => by simp [not_lt.2 ht], ?_⟩
    simp only [show t₀ - 1 < t₀ by lia, show t₀ - 2 < t₀ by lia, ite_true, Pi.zero_apply]
    norm_num
  · rw [hAt t ht, Matrix.mul_zero, zero_mulVec]
  · have hS : ∀ x₀, S x₀ u t = (C * A ^ t) *ᵥ x₀ +
        ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k := fun x₀ =>
      (LinearSystemsBook.Ch06.dt_response A B C x₀ u (dtState A B x₀ u) (fun _ => rfl) rfl).2.1 t
    rw [hS, hS, hAt t ht, Matrix.mul_zero, zero_mulVec, zero_mulVec]
  · rw [(hform x₀ u).1, (hform x₀' u).1] at h0
    rw [(hform x₀ u).2, (hform x₀' u).2] at h1
    have e0 := congrFun h0 0
    have e1 := congrFun h1 0
    simp only [Matrix.cons_val_zero] at e0 e1
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith

/-- `l06:ex:ctscalar` For `ẋ = ax + bu`, `y = x`, `x(0) = x₀`, the function
`x(t) = e^{at}x₀ + ∫₀ᵗ e^{a(t-τ)}bu(τ) dτ` has `ẋ = ae^{at}x₀ + bu(t) + a∫₀ᵗ … = ax + bu`,
`x(0) = x₀`, and is the unique solution (for `t ≥ 0`); for `a = -1`, `b = 1`, `u ≡ 1` the
response is `e^{-t}x₀ + (1 - e^{-t})`, which tends to `1` for every `x₀`.
DECISION: `u` continuous (so the derivative exists at every `t`; the input class is set in Ch. 7);
the equation holds at every real
`t` (Ch. 5 convention); uniqueness is among solutions on all of `ℝ`. -/
theorem ctscalar_example :
    (∀ (a b x₀ : ℝ) (u : ℝ → ℝ), Continuous u →
      let x : ℝ → ℝ := fun t =>
        Real.exp (a * t) * x₀ + ∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * u τ
      (∀ t, HasDerivAt x
        (a * Real.exp (a * t) * x₀ + b * u t +
          a * (∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * u τ)) t) ∧
      (∀ t, HasDerivAt x (a * x t + b * u t) t) ∧ x 0 = x₀ ∧
      ∀ z : ℝ → ℝ, (∀ t, HasDerivAt z (a * z t + b * u t) t) → z 0 = x₀ →
        ∀ t, 0 ≤ t → z t = x t) ∧
    ∀ x₀ : ℝ,
      let y : ℝ → ℝ := fun t =>
        Real.exp (-1 * t) * x₀ + ∫ τ in (0)..t, Real.exp (-1 * (t - τ)) * 1 * 1
      (∀ t, 0 ≤ t → y t = Real.exp (-t) * x₀ + (1 - Real.exp (-t))) ∧
        Tendsto y atTop (𝓝 1) := by
  have hE : ∀ c t : ℝ, HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t :=
    fun c t => by simpa using ((hasDerivAt_id t).const_mul c).exp
  refine ⟨fun a b x₀ u hu => ?_, fun x₀ => ?_⟩
  · intro x
    set J : ℝ → ℝ := fun t => ∫ τ in (0)..t, Real.exp (-a * τ) * b * u τ with hJdef
    have hI : ∀ t, (∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * u τ) = Real.exp (a * t) * J t := by
      intro t
      rw [hJdef, ← intervalIntegral.integral_const_mul]
      congr 1
      funext τ
      rw [show a * (t - τ) = a * t + -a * τ by ring, Real.exp_add]
      ring
    have hJ : ∀ t, HasDerivAt J (Real.exp (-a * t) * b * u t) t := fun t =>
      ((by fun_prop : Continuous fun τ => Real.exp (-a * τ) * b * u τ).integral_hasStrictDerivAt
        0 t).hasDerivAt
    have hd : ∀ t, HasDerivAt x
        (a * Real.exp (a * t) * x₀ + b * u t + a * (Real.exp (a * t) * J t)) t := by
      intro t
      have hxeq : x = fun t => Real.exp (a * t) * x₀ + Real.exp (a * t) * J t := by
        funext s
        simp only [x, hI]
      rw [hxeq]
      have hee : Real.exp (a * t) * Real.exp (-a * t) = 1 := by
        rw [← Real.exp_add]; simp
      refine (((hE a t).mul_const x₀).add ((hE a t).mul (hJ t))).congr_deriv ?_
      linear_combination (b * u t) * hee
    have hx0 : x 0 = x₀ := by simp [x]
    have hd2 : ∀ t, HasDerivAt x (a * x t + b * u t) t := fun t =>
      (hd t).congr_deriv (by simp only [x, hI]; ring)
    refine ⟨fun t => by rw [hI t]; exact hd t, hd2, hx0, fun z hz hz0 t _ => ?_⟩
    -- uniqueness: `w = z - x` solves `w' = a w`, `w 0 = 0`
    have hw : ∀ s, HasDerivAt (fun s => z s - x s) (a * (z s - x s)) s := fun s =>
      ((hz s).sub (hd2 s)).congr_deriv (by ring)
    have hg : ∀ s, HasDerivAt (fun s => Real.exp (-a * s) * (z s - x s)) 0 s := fun s =>
      ((hE (-a) s).mul (hw s)).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
      (fun s => (hg s).deriv) t 0
    simp only [mul_zero, Real.exp_zero, hz0, hx0, sub_self] at hconst
    have := (mul_eq_zero.1 hconst).resolve_left (Real.exp_pos _).ne'
    linarith
  · intro y
    have hy : ∀ t, y t = Real.exp (-t) * x₀ + (1 - Real.exp (-t)) := by
      intro t
      have hint : (∫ τ in (0)..t, Real.exp (-1 * (t - τ)) * 1 * 1) = 1 - Real.exp (-t) := by
        have hder : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
            HasDerivAt (fun τ => Real.exp (-1 * (t - τ))) (Real.exp (-1 * (t - τ)) * 1 * 1) τ :=
          fun τ _ => by
            simpa using (((hasDerivAt_id τ).const_sub t).const_mul (-1)).exp
        rw [integral_eq_sub_of_hasDerivAt hder
          ((by fun_prop : Continuous fun τ => Real.exp (-1 * (t - τ)) * 1 * 1).intervalIntegrable
            0 t)]
        simp
      simp only [y]
      rw [hint, neg_one_mul]
    refine ⟨fun t _ => hy t, ?_⟩
    rw [show y = fun t => Real.exp (-t) * x₀ + (1 - Real.exp (-t)) from funext hy]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const x₀).add
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        Real.tendsto_exp_neg_atTop_nhds_zero)

/-- `l06:ex:memoryless` `y(t) = Ku(t)` (`K ∈ ℝ^{p×m}`) and `y(t) = u(t)²` (scalar) are memoryless,
`𝒮(u)(t) = Ku(t)` and `u(t)²`, with state space `ℝ⁰ = {0}` (`n = 0`); the first is linear and the
second is not.
DECISION: any time set `𝕋`, input space all signals. -/
theorem memoryless_example {𝕋 : Type*} [Preorder 𝕋] (t₀ : 𝕋) (K : Matrix (Fin p) (Fin m) ℝ) :
    let S₁ : (Fin 0 → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ := fun _ u t => K *ᵥ u t
    let S₂ : (Fin 0 → ℝ) → (𝕋 → Fin 1 → ℝ) → 𝕋 → Fin 1 → ℝ := fun _ u t i => u t i ^ 2
    IsMemoryless Set.univ t₀ S₁ ∧ IsMemoryless Set.univ t₀ S₂ ∧ (∀ x : Fin 0 → ℝ, x = 0) ∧
    IsLinearResponse ⊤ t₀ S₁ ∧ ¬ IsLinearResponse ⊤ t₀ S₂ := by
  intro S₁ S₂
  refine ⟨⟨fun _ v => K *ᵥ v, fun _ _ _ _ _ => rfl⟩, ⟨fun _ v i => v i ^ 2, fun _ _ _ _ _ => rfl⟩,
    fun x => Subsingleton.elim _ _, fun α₁ α₂ x₁ x₂ u₁ _ u₂ _ t _ => ?_, fun h => ?_⟩
  · simp [S₁, mulVec_add, mulVec_smul]
  · have := congrFun (h 2 0 0 0 (fun _ _ => 1) trivial 0 trivial t₀ le_rfl) 0
    norm_num [S₂] at this

/-! ### 6.2 Linear systems -/

/-- `l06:def:linear` The system is linear if the superposition principle holds for all scalars,
initial states and inputs in `𝒰`, as an identity between output signals on `[t₀, ∞)`. -/
theorem linear_spec {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    IsLinearResponse U t₀ S ↔
      ∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ), ∀ u₁ ∈ U, ∀ u₂ ∈ U,
        (fun t : Set.Ici t₀ => S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t) =
          fun t : Set.Ici t₀ => α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t :=
  LinearSystems.linear_spec U t₀ S

/-- `l06:pro:linearity` Linear iff additive and homogeneous (all states, inputs, scalars); then
`𝒮(0, 0) = 0`. -/
theorem linearity {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsLinearResponse U t₀ S ↔
      (∀ x₁ x₂, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ t, t₀ ≤ t →
        S (x₁ + x₂) (u₁ + u₂) t = S x₁ u₁ t + S x₂ u₂ t) ∧
      ∀ (α : ℝ) x, ∀ u ∈ U, ∀ t, t₀ ≤ t → S (α • x) (α • u) t = α • S x u t) ∧
    (IsLinearResponse U t₀ S → ∀ t, t₀ ≤ t → S 0 0 t = 0) :=
  LinearSystems.linearity U t₀ S

/-- `l06:thm:decomposition` If the system is linear, `𝒮_zi(x₀) = 𝒮(x₀, 0)` and `𝒮_zs(u) = 𝒮(0, u)`
are linear maps `ℝⁿ → 𝒴`, `𝒰 → 𝒴` and `𝒮(x₀, u) = 𝒮_zi(x₀) + 𝒮_zs(u)`; conversely a response
`L₁x₀ + L₂u` with `L₁`, `L₂` linear is linear.
DECISION: `𝒴` is the space of signals on `[t₀, ∞)`, `Set.Ici t₀ → Fin p → ℝ`. -/
theorem decomposition {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsLinearResponse U t₀ S →
      (∃ L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
        ∀ x₀ (t : Set.Ici t₀), L₁ x₀ t = S x₀ 0 t) ∧
      (∃ L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
        ∀ (u : U) (t : Set.Ici t₀), L₂ u t = S 0 (u : 𝕋 → Fin m → ℝ) t) ∧
      ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = S x₀ 0 t + S 0 u t) ∧
    ∀ (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)) (L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)),
      (∀ x₀ (u : U) (t : Set.Ici t₀), S x₀ (u : 𝕋 → Fin m → ℝ) t = L₁ x₀ t + L₂ u t) →
        IsLinearResponse U t₀ S :=
  LinearSystems.decomposition U t₀ S

/-- `l06:ex:dtlinear` The response of `x(t+1) = Ax + Bu`, `y = Cx` is
`CAᵗx₀ + ∑_{k<t} CA^{t-1-k}Bu(k)`; the system is linear, `𝒮_zi(x₀)(t) = CAᵗx₀`,
`𝒮_zs(u)(t) = ∑_{k<t} CA^{t-1-k}Bu(k) = CA^{t-1}Bu(0) + ⋯ + CBu(t-1)`.
DECISION: time `ℕ`, `t₀ = 0`, input space all signals. -/
theorem dtlinear_example (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let S : (Fin n → ℝ) → (ℕ → Fin m → ℝ) → ℕ → Fin p → ℝ :=
      fun x₀ u t => C *ᵥ dtState A B x₀ u t
    (∀ x₀ u t, S x₀ u t =
      (C * A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k) ∧
    IsLinearResponse ⊤ 0 S ∧
    (∀ x₀ t, S x₀ 0 t = (C * A ^ t) *ᵥ x₀) ∧
    (∀ u t, S 0 u t = ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k) ∧
    ∀ u t, S 0 u t = ∑ j ∈ Finset.range t, (C * A ^ j * B) *ᵥ u (t - 1 - j) := by
  intro S
  have hS : ∀ x₀ u t, S x₀ u t =
      (C * A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k :=
    fun x₀ u t =>
      (LinearSystemsBook.Ch06.dt_response A B C x₀ u (dtState A B x₀ u) (fun _ => rfl) rfl).2.1 t
  have hzs : ∀ u t, S 0 u t = ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k := by
    intro u t
    simp [hS]
  refine ⟨hS, fun α₁ α₂ x₁ x₂ u₁ _ u₂ _ t _ => ?_, fun x₀ t => by simp [hS], hzs,
    fun u t => ?_⟩
  · simp only [hS, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, smul_add]
    abel
  · rw [hzs, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Nat.sub_sub_self (by have := Finset.mem_range.1 hj; lia)]

/-- `l06:ex:dtdecomp` For the data of `l06:ex:dtnumeric`: `y_zi(t) = CAᵗx₀ = [1 t](1, 0)ᵀ = 1`,
`x₀ = e₁` is an eigenvector of `A` for `1` and never moves; `CAᵏB = k`; `y_zs = 0, 0, 1, 1`
(with the displayed sums); `y = y_zi + y_zs = (1, 1, 2, 2)`. -/
theorem dtdecomp_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    (∀ t : ℕ, C * A ^ t = !![1, (t : ℝ)] ∧ (C * A ^ t) *ᵥ x₀ = ![1]) ∧
    x₀ = Pi.single 0 1 ∧ A *ᵥ x₀ = x₀ ∧ (∀ t : ℕ, A ^ t *ᵥ x₀ = x₀) ∧
    (∀ k : ℕ, C * A ^ k * B = !![(k : ℝ)]) ∧
    ∀ u : ℕ → Fin 1 → ℝ, u 0 = ![1] → u 1 = ![-1] → u 2 = ![2] →
      let yzs : ℕ → Fin 1 → ℝ :=
        fun t => ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k
      yzs 0 = ![0] ∧ yzs 1 = (C * B) *ᵥ u 0 ∧ yzs 1 = ![0] ∧
      yzs 2 = (C * A * B) *ᵥ u 0 + (C * B) *ᵥ u 1 ∧ yzs 2 = ![1] ∧
      yzs 3 = (C * A ^ 2 * B) *ᵥ u 0 + (C * A * B) *ᵥ u 1 + (C * B) *ᵥ u 2 ∧ yzs 3 = ![1] ∧
      (∀ t, C *ᵥ dtState A B x₀ u t = (C * A ^ t) *ᵥ x₀ + yzs t) ∧
      C *ᵥ dtState A B x₀ u 0 = ![1] ∧ C *ᵥ dtState A B x₀ u 1 = ![1] ∧
      C *ᵥ dtState A B x₀ u 2 = ![2] ∧ C *ᵥ dtState A B x₀ u 3 = ![2] := by
  intro A B C x₀
  have hP : ∀ k : ℕ, A ^ k = !![1, (k : ℝ); 0, 1] := ch06d_pow_shear
  have hCA : ∀ t : ℕ, C * A ^ t = !![1, (t : ℝ)] := by
    intro t
    rw [hP]; ext i j; fin_cases i; fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  have hCAx : ∀ t : ℕ, (C * A ^ t) *ᵥ x₀ = ![1] := by
    intro t
    rw [hCA]; ext i; fin_cases i; simp [x₀, mulVec, dotProduct, Fin.sum_univ_two]
  have hCAB : ∀ k : ℕ, C * A ^ k * B = !![(k : ℝ)] := by
    intro k
    rw [hCA]; ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hCB : C * B = !![(0 : ℝ)] := by simpa using hCAB 0
  have hCAB1 : C * A * B = !![(1 : ℝ)] := by simpa using hCAB 1
  have hCAB2 : C * A ^ 2 * B = !![(2 : ℝ)] := by simpa using hCAB 2
  refine ⟨fun t => ⟨hCA t, hCAx t⟩, ?_, ?_, fun t => ?_, hCAB, fun u h0 h1 h2 => ?_⟩
  · ext i; fin_cases i <;> simp [x₀]
  · ext i; fin_cases i <;> simp [A, x₀, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hP]; ext i; fin_cases i <;> simp [x₀, mulVec, dotProduct, Fin.sum_univ_two]
  intro yzs
  have y0 : yzs 0 = ![0] := by ext i; fin_cases i; simp [yzs]
  have y1 : yzs 1 = (C * B) *ᵥ u 0 := by simp [yzs]
  have y2 : yzs 2 = (C * A * B) *ᵥ u 0 + (C * B) *ᵥ u 1 := by
    simp [yzs, Finset.sum_range_succ]
  have y3 : yzs 3 = (C * A ^ 2 * B) *ᵥ u 0 + (C * A * B) *ᵥ u 1 + (C * B) *ᵥ u 2 := by
    simp [yzs, Finset.sum_range_succ]
  have y1v : yzs 1 = ![0] := by
    rw [y1, hCB, h0]; ext i; fin_cases i; simp
  have y2v : yzs 2 = ![1] := by
    rw [y2, hCB, hCAB1, h0, h1]; ext i; fin_cases i; simp
  have y3v : yzs 3 = ![1] := by
    rw [y3, hCB, hCAB1, hCAB2, h0, h1, h2]; ext i; fin_cases i; norm_num
  have hout : ∀ t, C *ᵥ dtState A B x₀ u t = (C * A ^ t) *ᵥ x₀ + yzs t := fun t =>
    (LinearSystemsBook.Ch06.dt_response A B C x₀ u (dtState A B x₀ u) (fun _ => rfl) rfl).2.1 t
  refine ⟨y0, y1, y1v, y2, y2v, y3, y3v, hout, ?_, ?_, ?_, ?_⟩ <;>
    rw [hout, hCAx] <;> [rw [y0]; rw [y1v]; rw [y2v]; rw [y3v]] <;>
    ext i <;> fin_cases i <;> norm_num

/-- `l06:ex:nonlinear` (part: (a)) `y(t) = u(t)²` fails homogeneity,
`𝒮(αu)(t) = α²u(t)² ≠ αu(t)²` unless `α ∈ {0, 1}` or `u(t) = 0`, and fails additivity; it is
not linear.
DECISION: any time set `𝕋`, `n = 0`, scalar signals in `Fin 1`. -/
theorem nonlinear_square {𝕋 : Type*} [Preorder 𝕋] (t₀ : 𝕋) :
    let S : (Fin 0 → ℝ) → (𝕋 → Fin 1 → ℝ) → 𝕋 → Fin 1 → ℝ := fun _ u t i => u t i ^ 2
    (∀ (α : ℝ) u t, S 0 (α • u) t = α ^ 2 • S 0 u t) ∧
    (∀ (α : ℝ) u t, α ≠ 0 → α ≠ 1 → u t ≠ 0 → S 0 (α • u) t ≠ α • S 0 u t) ∧
    ¬ (∀ (α : ℝ) u t, t₀ ≤ t → S 0 (α • u) t = α • S 0 u t) ∧
    ¬ (∀ u₁ u₂ t, t₀ ≤ t → S 0 (u₁ + u₂) t = S 0 u₁ t + S 0 u₂ t) ∧
    ¬ IsLinearResponse ⊤ t₀ S := by
  intro S
  refine ⟨fun α u t => ?_, fun α u t h0 h1 hu h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · ext i
    simp [S]
    ring
  · apply hu
    ext i
    fin_cases i
    have := congrFun h 0
    simp only [S, Pi.smul_apply, smul_eq_mul] at this
    have h2 : α * (α - 1) * u t 0 ^ 2 = 0 := by linear_combination this
    simpa [sub_eq_zero, h0, h1] using h2
  · have := congrFun (h 2 (fun _ _ => 1) t₀ le_rfl) 0
    norm_num [S] at this
  · have := congrFun (h (fun _ _ => 1) (fun _ _ => 1) t₀ le_rfl) 0
    norm_num [S] at this
  · have := congrFun (h 2 0 0 0 (fun _ _ => 1) trivial 0 trivial t₀ le_rfl) 0
    norm_num [S] at this

/-- `l06:ex:nonlinear` (part: (b)) The affine system `x(t+1) = ax(t) + bu(t) + c`, `y = x`, `c ≠ 0`:
from `x(0) = 0`, `u ≡ 0`, `y(t) = c(1 + a + ⋯ + a^{t-1})`, `y(1) = c ≠ 0`, so `𝒮(0, 0) ≠ 0` and
the system is not linear.
DECISION: time `ℕ`, `t₀ = 0`; `S` is any response map obeying the recursion. -/
theorem nonlinear_affine (a b c : ℝ) (hc : c ≠ 0) :
    (∀ x : ℕ → ℝ, x 0 = 0 → (∀ t, x (t + 1) = a * x t + b * 0 + c) →
      (∀ t, x t = c * ∑ i ∈ Finset.range t, a ^ i) ∧ x 1 = c ∧ x 1 ≠ 0) ∧
    ∀ S : (Fin 1 → ℝ) → (ℕ → Fin 1 → ℝ) → ℕ → Fin 1 → ℝ,
      (∀ x₀ u, S x₀ u 0 = x₀ ∧ ∀ t, S x₀ u (t + 1) = a • S x₀ u t + b • u t + fun _ => c) →
        S 0 0 1 ≠ 0 ∧ ¬ IsLinearResponse ⊤ 0 S := by
  refine ⟨fun x h0 hx => ?_, fun S hS => ?_⟩
  · have key : ∀ t, x t = c * ∑ i ∈ Finset.range t, a ^ i := by
      intro t
      induction t with
      | zero => simp [h0]
      | succ t ih =>
        rw [hx, ih, Finset.sum_range_succ']
        simp only [pow_succ', ← Finset.mul_sum]
        ring
    refine ⟨key, by simp [key], by simpa [key] using hc⟩
  · have h1 : S 0 0 1 = fun _ => c := by
      rw [(hS 0 0).2 0, (hS 0 0).1]
      simp
    have hne : S 0 0 1 ≠ 0 := fun h => hc (by simpa [h1] using congrFun h 0)
    refine ⟨hne, fun h => hne ?_⟩
    have := h 0 0 0 0 0 trivial 0 trivial 1 (Nat.zero_le _)
    simpa using this

/-- `l06:ex:nonlinear` (part: (c)) `y(t) = u(t) + 1` has `𝒮(0) = 1 ≠ 0` and is not linear.
DECISION: any time set `𝕋`, `n = 0`. -/
theorem nonlinear_offset {𝕋 : Type*} [Preorder 𝕋] (t₀ : 𝕋) :
    let S : (Fin 0 → ℝ) → (𝕋 → Fin 1 → ℝ) → 𝕋 → Fin 1 → ℝ := fun _ u t i => u t i + 1
    (∀ t, S 0 0 t = 1) ∧ (∀ t, S 0 0 t ≠ 0) ∧ ¬ IsLinearResponse ⊤ t₀ S := by
  intro S
  have h1 : ∀ t, S 0 0 t = 1 := fun t => by ext i; simp [S]
  refine ⟨h1, fun t h => ?_, fun h => ?_⟩
  · have := congrFun (h1 t) 0
    rw [h] at this
    norm_num at this
  · have := congrFun (h 0 0 0 0 0 trivial 0 trivial t₀ le_rfl) 0
    norm_num [S] at this

/-- `l06:ex:ctlinear` The response `e^{at}x₀ + ∫₀ᵗ e^{a(t-τ)}bu(τ) dτ` of `ẋ = ax + bu` is linear,
`𝒮_zi(x₀)(t) = e^{at}x₀`, `𝒮_zs(u)(t) = ∫₀ᵗ e^{a(t-τ)}bu(τ) dτ`, a convolution with the impulse
response `h(t) = e^{at}b`.
DECISION: inputs are the continuous signals (as in `l06:ex:ctscalar`),
`t₀ = 0`. -/
theorem ctlinear_example (a b : ℝ) :
    let U : Submodule ℝ (ℝ → Fin 1 → ℝ) :=
      LinearMap.range (ContinuousMap.coeFnLinearMap (α := ℝ) (M := Fin 1 → ℝ) ℝ)
    let S : (Fin 1 → ℝ) → (ℝ → Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun x₀ u t i =>
      Real.exp (a * t) * x₀ i + ∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * u τ i
    let h : ℝ → ℝ := fun s => Real.exp (a * s) * b
    IsLinearResponse U 0 S ∧
    (∀ x₀ t, 0 ≤ t → S x₀ 0 t = Real.exp (a * t) • x₀) ∧
    (∀ u t, 0 ≤ t → S 0 u t = fun i => ∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * u τ i) ∧
    ∀ u t, 0 ≤ t → S 0 u t = fun i => ∫ τ in (0)..t, h (t - τ) * u τ i := by
  intro U S h
  refine ⟨fun α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t _ => ?_, fun x₀ t _ => by ext i; simp [S],
    fun u t _ => by ext i; simp [S], fun u t _ => by ext i; simp [S, h]⟩
  obtain ⟨f₁, rfl⟩ := hu₁
  obtain ⟨f₂, rfl⟩ := hu₂
  have e : ∀ f : C(ℝ, Fin 1 → ℝ),
      ContinuousMap.coeFnLinearMap (α := ℝ) (M := Fin 1 → ℝ) ℝ f = ⇑f := fun _ => rfl
  simp only [e]
  ext i
  have hint : ∫ τ in (0)..t, Real.exp (a * (t - τ)) * b *
      (α₁ * f₁ τ i + α₂ * f₂ τ i) =
      α₁ * (∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * f₁ τ i) +
        α₂ * ∫ τ in (0)..t, Real.exp (a * (t - τ)) * b * f₂ τ i := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add
        ((by fun_prop : Continuous fun τ => α₁ * (Real.exp (a * (t - τ)) * b * f₁ τ i)
          ).intervalIntegrable 0 t)
        ((by fun_prop : Continuous fun τ => α₂ * (Real.exp (a * (t - τ)) * b * f₂ τ i)
          ).intervalIntegrable 0 t)]
    congr 1
    funext τ
    ring
  simp only [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hint]
  ring

/-! ### 6.3 Time-invariant systems -/

/-- `l06:def:delay` The delayed signal `(𝒟_T u)(t) = u(t - T)`; `𝒟_T` is the delay operator.
DECISION: any time set with subtraction (`ℤ` or `ℝ`). -/
theorem delay_spec {𝕋 X : Type*} [Sub 𝕋] (T : 𝕋) (u : 𝕋 → X) (t : 𝕋) :
    delay T u t = u (t - T) :=
  LinearSystems.delay_spec T u t

/-- `l06:def:ti` Time-invariant: `𝒮(t₀ + T, x₀, 𝒟_T u) = 𝒟_T 𝒮(t₀, x₀, u)` (on `[t₀ + T, ∞)`),
i.e. `𝒮(t₀ + T, x₀, 𝒟_T u)(t + T) = 𝒮(t₀, x₀, u)(t)` for `t ≥ t₀`, for every `t₀`, `T`, `x₀`,
`u`; otherwise time-varying; the zero-state response is time-invariant if this holds for
`x₀ = 0`, the zero-input response if it holds for `u ≡ 0`.
DECISION: time set an ordered additive group (`ℤ` or `ℝ`). -/
theorem ti_spec {𝕋 : Type*} [AddCommGroup 𝕋] [PartialOrder 𝕋] [IsOrderedAddMonoid 𝕋]
    (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsTimeInvariant Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u t, t₀ ≤ t → S (t₀ + T) x₀ (delay T u) (t + T) = S t₀ x₀ u t) ∧
    (IsTimeInvariant Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u s, t₀ + T ≤ s → S (t₀ + T) x₀ (delay T u) s = delay T (S t₀ x₀ u) s) ∧
    (IsTimeInvariant {0} Set.univ S ↔
      ∀ t₀ T u t, t₀ ≤ t → S (t₀ + T) 0 (delay T u) (t + T) = S t₀ 0 u t) ∧
    (IsTimeInvariant Set.univ {0} S ↔
      ∀ t₀ T x₀ t, t₀ ≤ t → S (t₀ + T) x₀ 0 (t + T) = S t₀ x₀ 0 t) :=
  LinearSystems.ti_spec S

/-- `l06:ex:dtti` For constant `A, B, C` started at `t₀` from `x₀`, the response is
`𝒮(t₀, x₀, u)(t) = CA^{t-t₀}x₀ + ∑_{k=t₀}^{t-1} CA^{t-1-k}Bu(k)`; with the delayed input,
`𝒮(t₀ + T, x₀, 𝒟_T u)(t + T) = CA^{t-t₀}x₀ + ∑_{k=t₀+T}^{t+T-1} CA^{t+T-1-k}Bu(k-T)
= CA^{t-t₀}x₀ + ∑_{j=t₀}^{t-1} CA^{t-1-j}Bu(j)`, so the system is time-invariant.
DECISION: time `ℤ`; exponents `(·).toNat` of nonnegative integers. -/
theorem dtti_example (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let S : ℤ → (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun t₀ x₀ u t =>
      (C * A ^ (t - t₀).toNat) *ᵥ x₀ +
        ∑ k ∈ Finset.Ico t₀ t, (C * A ^ (t - 1 - k).toNat * B) *ᵥ u k
    (∀ (t₀ : ℤ) x₀ (u : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ), x t₀ = x₀ →
      (∀ t, t₀ ≤ t → x (t + 1) = A *ᵥ x t + B *ᵥ u t) → ∀ t, t₀ ≤ t → C *ᵥ x t = S t₀ x₀ u t) ∧
    (∀ (t₀ T : ℤ) x₀ u t, t₀ ≤ t →
      S (t₀ + T) x₀ (delay T u) (t + T) = (C * A ^ (t - t₀).toNat) *ᵥ x₀ +
        ∑ k ∈ Finset.Ico (t₀ + T) (t + T), (C * A ^ (t + T - 1 - k).toNat * B) *ᵥ u (k - T) ∧
      S (t₀ + T) x₀ (delay T u) (t + T) = (C * A ^ (t - t₀).toNat) *ᵥ x₀ +
        ∑ j ∈ Finset.Ico t₀ t, (C * A ^ (t - 1 - j).toNat * B) *ᵥ u j) ∧
    IsTimeInvariant Set.univ Set.univ S := by
  intro S
  have h2 : ∀ (t₀ T : ℤ) x₀ u t,
      S (t₀ + T) x₀ (delay T u) (t + T) = (C * A ^ (t - t₀).toNat) *ᵥ x₀ +
        ∑ k ∈ Finset.Ico (t₀ + T) (t + T), (C * A ^ (t + T - 1 - k).toNat * B) *ᵥ u (k - T) ∧
      S (t₀ + T) x₀ (delay T u) (t + T) = (C * A ^ (t - t₀).toNat) *ᵥ x₀ +
        ∑ j ∈ Finset.Ico t₀ t, (C * A ^ (t - 1 - j).toNat * B) *ᵥ u j := by
    intro t₀ T x₀ u t
    have e1 : S (t₀ + T) x₀ (delay T u) (t + T) = (C * A ^ (t - t₀).toNat) *ᵥ x₀ +
        ∑ k ∈ Finset.Ico (t₀ + T) (t + T), (C * A ^ (t + T - 1 - k).toNat * B) *ᵥ u (k - T) := by
      simp only [S, delay, show t + T - (t₀ + T) = t - t₀ by ring]
    refine ⟨e1, ?_⟩
    rw [e1, ← Finset.sum_Ico_add']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + T - 1 - (j + T) = t - 1 - j by ring, add_sub_cancel_right]
  refine ⟨fun t₀ x₀ u x h0 hx t ht => ?_, fun t₀ T x₀ u t _ => h2 t₀ T x₀ u t,
    fun t₀ T x₀ _ u _ t _ => (h2 t₀ T x₀ u t).2⟩
  have key : ∀ t, t₀ ≤ t → x t = A ^ (t - t₀).toNat *ᵥ x₀ +
      ∑ k ∈ Finset.Ico t₀ t, (A ^ (t - 1 - k).toNat * B) *ᵥ u k := by
    intro t ht
    induction t, ht using Int.leInduction with
    | base => simp [h0]
    | succ t ht ih =>
      have hsum : ∑ k ∈ Finset.Ico t₀ t, (A ^ (t + 1 - 1 - k).toNat * B) *ᵥ u k =
          A *ᵥ ∑ k ∈ Finset.Ico t₀ t, (A ^ (t - 1 - k).toNat * B) *ᵥ u k := by
        rw [mulVec_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have := (Finset.mem_Ico.1 hk).2
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show (t + 1 - 1 - k).toNat = (t - 1 - k).toNat + 1 by lia]
      rw [hx t ht, ih, ← Finset.insert_Ico_right_eq_Ico_add_one ht,
        Finset.sum_insert Finset.right_notMem_Ico, hsum,
        show (t + 1 - t₀).toNat = (t - t₀).toNat + 1 by lia,
        show (t + 1 - 1 - t).toNat = 0 by lia, pow_zero, Matrix.one_mul, mulVec_add, mulVec_mulVec,
        ← pow_succ']
      abel
  rw [key t ht]
  simp only [S, mulVec_add, mulVec_sum, mulVec_mulVec, Matrix.mul_assoc]

/-- `l06:ex:timevarying` (part: (a)) `x(t+1) = (t+1)x(t)`, `y = x`, no input:
`𝒮(t₀, x₀, 0)(t) = (t₀+1)⋯t x₀ = t!/t₀! x₀`; from `t₀ = 0`, `x(2) = 2x₀`; from `t₀ = 1`,
`x(3) = 6x₀`; `2x₀ ≠ 6x₀` for `x₀ ≠ 0`, so the zero-input response is not time-invariant; the
system is linear, `𝒮(t₀, ·, 0)` is multiplication by a scalar.
DECISION: time `ℤ`, no input is `m = 0`; the factorial form for `0 ≤ t₀ ≤ t` (`t₀ ≥ 0` is
implicit). -/
theorem timevarying_a :
    let S : ℤ → (Fin 1 → ℝ) → (ℤ → Fin 0 → ℝ) → ℤ → Fin 1 → ℝ :=
      fun t₀ x₀ _ t => (∏ k ∈ Finset.Ioc t₀ t, (k : ℝ)) • x₀
    (∀ (t₀ : ℤ) x₀ (x : ℤ → Fin 1 → ℝ), x t₀ = x₀ →
      (∀ t, t₀ ≤ t → x (t + 1) = ((t : ℝ) + 1) • x t) → ∀ t, t₀ ≤ t → x t = S t₀ x₀ 0 t) ∧
    (∀ t₀ t : ℕ, t₀ ≤ t → ∀ x₀,
      S (t₀ : ℤ) x₀ 0 (t : ℤ) = ((t.factorial : ℝ) / t₀.factorial) • x₀) ∧
    (∀ x₀, S 0 x₀ 0 2 = (2 : ℝ) • x₀ ∧ S 1 x₀ 0 3 = (6 : ℝ) • x₀) ∧
    (∀ x₀ : Fin 1 → ℝ, x₀ ≠ 0 → (2 : ℝ) • x₀ ≠ (6 : ℝ) • x₀) ∧
    ¬ IsTimeInvariant Set.univ {0} S ∧
    (∀ t₀ t : ℤ, ∃ s : ℝ, ∀ x₀, S t₀ x₀ 0 t = s • x₀) ∧
    ∀ t₀ : ℤ, IsLinearResponse ⊤ t₀ (S t₀) := by
  intro S
  have h3 : ∀ x₀, S 0 x₀ 0 2 = (2 : ℝ) • x₀ ∧ S 1 x₀ 0 3 = (6 : ℝ) • x₀ := by
    intro x₀
    have e1 : Finset.Ioc (0 : ℤ) 2 = {1, 2} := by decide
    have e2 : Finset.Ioc (1 : ℤ) 3 = {2, 3} := by decide
    simp only [S, e1, e2, Finset.prod_insert (show (1 : ℤ) ∉ ({2} : Finset ℤ) by decide),
      Finset.prod_insert (show (2 : ℤ) ∉ ({3} : Finset ℤ) by decide), Finset.prod_singleton]
    norm_num
  refine ⟨fun t₀ x₀ x h0 hx t ht => ?_, fun t₀ t h x₀ => ?_, h3, fun x₀ hx h => ?_, fun h => ?_,
    fun t₀ t => ⟨_, fun _ => rfl⟩, fun t₀ α₁ α₂ x₁ x₂ _ _ _ _ t _ => ?_⟩
  · induction t, ht using Int.leInduction with
    | base => simp [S, h0]
    | succ t ht ih =>
      rw [hx t ht, ih]
      simp only [S, ← Finset.insert_Ioc_right_eq_Ioc_add_one ht,
        Finset.prod_insert (show t + 1 ∉ Finset.Ioc t₀ t by simp), smul_smul]
      push_cast
      ring_nf
  · simp only [S]
    congr 1
    induction t, h using Nat.le_induction with
    | base => simp [Nat.factorial_ne_zero]
    | succ t ht ih =>
      push_cast
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by exact_mod_cast ht),
        Finset.prod_insert (show (t : ℤ) + 1 ∉ Finset.Ioc (t₀ : ℤ) t by simp), ih,
        Nat.factorial_succ]
      push_cast
      ring
  · apply hx
    have h4 : (4 : ℝ) • x₀ = 0 := by
      rw [show (4 : ℝ) = 6 - 2 by norm_num, sub_smul, ← h, sub_self]
    exact (smul_eq_zero.1 h4).resolve_left (by norm_num)
  · have := h 0 1 ![1] trivial 0 rfl 2 (by norm_num)
    have e : S (0 + 1) ![1] (delay 1 0) (2 + 1) = S 1 ![1] 0 3 := rfl
    rw [e, (h3 _).1, (h3 _).2] at this
    have := congrFun this 0
    norm_num at this
  · simp only [S, smul_add]
    rw [smul_comm _ α₁, smul_comm _ α₂]

/-- `l06:ex:timevarying` (part: (b)) `y(t) = tu(t)` is linear but time-varying: the response to
`𝒟_T u` at `t + T` is `(t + T)u(t)`, the delayed response is `tu(t)`.
DECISION: time `ℝ`, `n = 0`, scalar signals. -/
theorem timevarying_b :
    let S : ℝ → (Fin 0 → ℝ) → (ℝ → Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ u t => t • u t
    (∀ t₀, IsLinearResponse ⊤ t₀ (S t₀)) ∧
    (∀ t₀ T u t, S (t₀ + T) 0 (delay T u) (t + T) = (t + T) • u t ∧ S t₀ 0 u t = t • u t) ∧
    ¬ IsTimeInvariant Set.univ Set.univ S := by
  intro S
  refine ⟨fun t₀ α₁ α₂ x₁ x₂ u₁ _ u₂ _ t _ => ?_, fun t₀ T u t => ?_, fun h => ?_⟩
  · simp only [S, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm t α₁, smul_comm t α₂]
  · simp [S, delay]
  · have := congrFun (h 0 1 0 trivial (fun _ _ => 1) trivial 0 le_rfl) 0
    norm_num [S, delay] at this

/-- `l06:ex:timevarying` (part: (c)) `y(t) = u(t)²` is time-invariant,
`𝒮(𝒟_T u)(t + T) = u(t)² = 𝒮(u)(t)`, but not linear.
DECISION: time `ℝ`, `n = 0`, scalar signals. -/
theorem timevarying_c :
    let S : ℝ → (Fin 0 → ℝ) → (ℝ → Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ u t i => u t i ^ 2
    (∀ t₀ T u t, S (t₀ + T) 0 (delay T u) (t + T) = (fun i => u t i ^ 2) ∧
      S t₀ 0 u t = fun i => u t i ^ 2) ∧
    IsTimeInvariant Set.univ Set.univ S ∧ ∀ t₀, ¬ IsLinearResponse ⊤ t₀ (S t₀) := by
  intro S
  refine ⟨fun t₀ T u t => ⟨by simp [S, delay], rfl⟩, fun t₀ T x₀ _ u _ t _ => by simp [S, delay],
    fun t₀ h => ?_⟩
  have := congrFun (h 2 0 0 0 (fun _ _ => 1) trivial 0 trivial t₀ le_rfl) 0
  norm_num [S] at this

/-! ### 6.4 Functions of a matrix -/

/-- `l06:def:polymatrix` `p(A) = c₀I + c₁A + ⋯ + c_dA^d ∈ ℂ^{n×n}` for a real `A` and complex
coefficients; it is real when the coefficients are real.
DECISION: `p(A)` is `Polynomial.aeval`; "real" is: the complex evaluation is `toℂ` of the real
one. -/
theorem polymatrix_spec (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ q : Polynomial ℂ, Polynomial.aeval (toℂ A) q =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • toℂ A ^ i) ∧
    ∀ q : Polynomial ℝ,
      Polynomial.aeval A q = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • A ^ i ∧
      Polynomial.aeval (toℂ A) (q.map (algebraMap ℝ ℂ)) = toℂ (Polynomial.aeval A q) :=
  LinearSystems.polymatrix_spec A

/-- `l06:ex:poly2` `p(x) = x³ + 2x + 1`. (a) `A = [1 1; 0 1]`: `A² = [1 2; 0 1]`, `A³ = [1 3; 0 1]`,
`p(A) = [4 5; 0 4]`. (b) `A = [0 1; 1 0]`: `A² = I`, `A³ = A`, `p(A) = 3A + I = [1 3; 3 1]`. -/
theorem poly2_example :
    let q : Polynomial ℝ := Polynomial.X ^ 3 + 2 * Polynomial.X + 1
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    A₁ ^ 2 = !![1, 2; 0, 1] ∧ A₁ ^ 3 = !![1, 3; 0, 1] ∧
    Polynomial.aeval A₁ q = A₁ ^ 3 + (2 : ℝ) • A₁ + 1 ∧ (2 : ℝ) • A₁ = !![2, 2; 0, 2] ∧
    Polynomial.aeval A₁ q = !![4, 5; 0, 4] ∧
    A₂ ^ 2 = 1 ∧ A₂ ^ 3 = A₂ ∧ Polynomial.aeval A₂ q = A₂ + (2 : ℝ) • A₂ + 1 ∧
    Polynomial.aeval A₂ q = (3 : ℝ) • A₂ + 1 ∧ Polynomial.aeval A₂ q = !![1, 3; 3, 1] := by
  intro q A₁ A₂
  have hq : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, Polynomial.aeval B q = B ^ 3 + (2 : ℝ) • B + 1 := by
    intro B; simp [q, two_smul, two_mul]
  have h1 : A₁ ^ 2 = !![1, 2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁, sq]
  have h2 : A₁ ^ 3 = !![1, 3; 0, 1] := by
    rw [pow_succ, h1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]
  have h3 : A₂ ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, sq]
  have h4 : A₂ ^ 3 = A₂ := by rw [pow_succ, h3, one_mul]
  refine ⟨h1, h2, hq A₁, ?_, ?_, h3, h4, by rw [hq, h4], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  · rw [hq, h2]; ext i j; fin_cases i <;> fin_cases j <;> simp [A₁] <;> norm_num
  · rw [hq, h4]; module
  · rw [hq, h4]; ext i j; fin_cases i <;> fin_cases j <;> simp [A₂] <;> norm_num

/-- `l06:pro:polyalgebra` `(p + q)(A) = p(A) + q(A)`, `(pq)(A) = p(A)q(A) = q(A)p(A)`; `p(A)`
commutes with `A` and `q(A)`; `p(Aᵀ) = p(A)ᵀ`; for upper triangular `A`, `p(A)` is upper
triangular with diagonal `p(aᵢᵢ)`.
DECISION: real coefficients (the book's `A` is real). -/
theorem poly_algebra (A : Matrix (Fin n) (Fin n) ℝ) (q r : Polynomial ℝ) :
    Polynomial.aeval A (q + r) = Polynomial.aeval A q + Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A q * Polynomial.aeval A r ∧
    Polynomial.aeval A (q * r) = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval A q * A = A * Polynomial.aeval A q ∧
    Polynomial.aeval A q * Polynomial.aeval A r = Polynomial.aeval A r * Polynomial.aeval A q ∧
    Polynomial.aeval Aᵀ q = (Polynomial.aeval A q)ᵀ ∧
    ((∀ i j : Fin n, j < i → A i j = 0) →
      (∀ i j : Fin n, j < i → (Polynomial.aeval A q) i j = 0) ∧
      ∀ i, (Polynomial.aeval A q) i i = q.eval (A i i)) :=
  LinearSystems.poly_algebra A q r

/-- `l06:def:function` For `f(x) = ∑ cₖxᵏ` with radius `r > 0` and `A` real or complex, `f(A)` is
defined if the partial sums `p_N(A) = ∑_{k≤N} cₖAᵏ` converge entrywise, and then
`f(A) = lim p_N(A)`; the coefficients are `cₖ = f^{(k)}(0)/k!`.
DECISION: scalars `𝕂 = ℝ` or `ℂ` (`RCLike`); `f` is its coefficient sequence. -/
theorem function_spec {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (hr : 0 < powRadius c)
    (A : Matrix (Fin n) (Fin n) 𝕂) :
    (∀ N, matPartialSum c A N = ∑ k ∈ Finset.range (N + 1), c k • A ^ k) ∧
    (IsMatFunDefined c A ↔ ∃ F : Matrix (Fin n) (Fin n) 𝕂,
      ∀ i j, Tendsto (fun N => matPartialSum c A N i j) atTop (𝓝 (F i j))) ∧
    (IsMatFunDefined c A → Tendsto (matPartialSum c A) atTop (𝓝 (matFun c A))) ∧
    ∀ k, c k = iteratedDeriv k (powSeriesFun c) 0 / (k.factorial : 𝕂) :=
  LinearSystems.function_spec c hr A

/-- `l06:def:function` (part: real and complex) For a real `A` and real coefficients `cₖ`, `f(A)` is
defined iff the same series is defined for `A` viewed as a complex matrix, and then the two agree:
`toℂ (f(A)) = f(toℂ A)`. So the statements for complex `A` cover real `A`. -/
theorem matFun_real_complex (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsMatFunDefined c A ↔ IsMatFunDefined (fun k => (c k : ℂ)) (toℂ A)) ∧
    (IsMatFunDefined c A → toℂ (matFun c A) = matFun (fun k => (c k : ℂ)) (toℂ A)) :=
  LinearSystems.matFun_real_complex c A

/-- `l06:pro:convergence` (part: real) If `‖A‖₂ < r`, every entry of `∑ cₖAᵏ` converges
absolutely, so `f(A)` is defined.
DECISION: real `A` and coefficients, `‖A‖₂` the approved `matNorm2`. -/
theorem convergence (c : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ENNReal.ofReal (matNorm2 A) < powRadius c) :
    (∀ i j, Summable fun k => |(c k • A ^ k) i j|) ∧ IsMatFunDefined c A :=
  LinearSystems.convergence c A hA

/-- `l06:pro:convergence` (part: complex) The same for a complex `A`, with `‖A‖₂` the operator norm
on `ℂⁿ` with the Euclidean norm (a real `A` with complex coefficients is `toℂ A`).
DECISION: `‖A‖₂` is `‖Matrix.toEuclideanCLM A‖`. -/
theorem convergence_complex (c : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖₊ : ENNReal) < powRadius c) :
    (∀ i j, Summable fun k => ‖(c k • A ^ k) i j‖) ∧ IsMatFunDefined c A :=
  LinearSystems.convergence_complex c A hA

/-- `l06:pro:convergence` (part: r = ∞) If `r = ∞`, as for `eˣ`, `sin x`, `cos x`, `f(A)` is defined
for every square `A`. -/
theorem convergence_entire {𝕂 : Type*} [RCLike 𝕂] :
    (∀ c : ℕ → 𝕂, powRadius c = ⊤ → ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) 𝕂),
      IsMatFunDefined c A) ∧
    powRadius (fun k : ℕ => ((k.factorial : 𝕂))⁻¹) = ⊤ ∧
    powRadius (fun k : ℕ => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) = ⊤ ∧
    powRadius (fun k : ℕ => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) = ⊤ :=
  LinearSystems.convergence_entire

/-- `l06:def:expm` `e^A = ∑ Aᵏ/k!`, `sin A = ∑ (-1)ᵏA^{2k+1}/(2k+1)!`, `cos A = ∑ (-1)ᵏA^{2k}/(2k)!`
for real or complex `A`; all three series converge, and they are `f(A)` for `f = exp, sin, cos`.
DECISION: `e^A` is Mathlib's `NormedSpace.exp A` (the approved `expm A t` is `exp (t • A)`). -/
theorem expm_spec {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    HasSum (fun k => ((k.factorial : 𝕂))⁻¹ • A ^ k) (NormedSpace.exp A) ∧
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k + 1).factorial : 𝕂)) • A ^ (2 * k + 1))
      (matSin A) ∧
    HasSum (fun k => ((-1 : 𝕂) ^ k / ((2 * k).factorial : 𝕂)) • A ^ (2 * k)) (matCos A) ∧
    IsMatFunDefined (fun k => ((k.factorial : 𝕂))⁻¹) A ∧
    matFun (fun k => ((k.factorial : 𝕂))⁻¹) A = NormedSpace.exp A ∧
    IsMatFunDefined (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A ∧
    matFun (fun k => if Even k then 0 else (-1 : 𝕂) ^ (k / 2) / k.factorial) A = matSin A ∧
    IsMatFunDefined (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A ∧
    matFun (fun k => if Even k then (-1 : 𝕂) ^ (k / 2) / k.factorial else 0) A = matCos A :=
  LinearSystems.expm_spec A

/-- `l06:def:expm` (part: e^{At}) For real `A`, `e^{At} = ∑ Aᵏtᵏ/k!` is the approved `expm A t`. -/
theorem expm_series (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expm A t = NormedSpace.exp (t • A) ∧
    HasSum (fun k => (t ^ k / k.factorial) • A ^ k) (expm A t) :=
  LinearSystems.expm_series A t

/-- `l06:pro:expderivative` `t ↦ e^{At}` is differentiable on `ℝ`,
`d/dt e^{At} = Ae^{At} = e^{At}A`, `e^{A·0} = I`; so `x(t) = e^{At}x₀` satisfies `ẋ = Ax`,
`x(0) = x₀`. -/
theorem expm_deriv (A : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (expm A) ∧ (∀ t, HasDerivAt (expm A) (A * expm A t) t) ∧
    (∀ t, A * expm A t = expm A t * A) ∧ expm A 0 = 1 ∧
    ∀ x₀ : Fin n → ℝ, (∀ t, HasDerivAt (fun s => expm A s *ᵥ x₀) (A *ᵥ (expm A t *ᵥ x₀)) t) ∧
      expm A 0 *ᵥ x₀ = x₀ :=
  LinearSystems.expm_deriv A

/-- Helper (no book label, l06:ex:expdiag): inside the radius of convergence the scalar series
`∑ cₖxᵏ` sums to `f(x) = powSeriesFun c x`. -/
lemma ch06e_hasSum_powSeriesFun {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (x : 𝕂)
    (hx : (‖x‖₊ : ENNReal) < powRadius c) :
    HasSum (fun k => c k * x ^ k) (powSeriesFun c x) := by
  have hmem : x ∈ Metric.eball (0 : 𝕂) (FormalMultilinearSeries.ofScalars 𝕂 c).radius := by
    rw [Metric.mem_eball, edist_zero_right]; exact hx
  have h := (FormalMultilinearSeries.ofScalars 𝕂 c).hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  exact h.summable.hasSum

/-- `l06:ex:expdiag` For `Λ = diag(λ₁, …, λₙ)`: `Λᵏ = diag(λᵢᵏ)`, `e^{Λt} = diag(e^{λᵢt})`; if each
`|λᵢ| < r`, the `i`th diagonal entry of `p_N(Λ)` is the scalar `p_N(λᵢ)` and
`f(Λ) = diag(f(λᵢ))`.
DECISION: `λᵢ ∈ 𝕂` (real or complex); `e^{Λt}` is `NormedSpace.exp ((t : 𝕂) • Λ)`. -/
theorem expdiag_example {𝕂 : Type*} [RCLike 𝕂] (d : Fin n → 𝕂) :
    (∀ k : ℕ, diagonal d ^ k = diagonal fun i => d i ^ k) ∧
    (∀ t : ℝ, NormedSpace.exp ((t : 𝕂) • diagonal d) =
      diagonal fun i => NormedSpace.exp ((t : 𝕂) * d i)) ∧
    ∀ c : ℕ → 𝕂, (∀ i, (‖d i‖₊ : ENNReal) < powRadius c) →
      (∀ N, matPartialSum c (diagonal d) N =
        diagonal fun i => ∑ k ∈ Finset.range (N + 1), c k * d i ^ k) ∧
      IsMatFunDefined c (diagonal d) ∧
      matFun c (diagonal d) = diagonal fun i => powSeriesFun c (d i) := by
  refine ⟨fun k => diagonal_pow d k, fun t => ?_, fun c hc => ?_⟩
  · rw [← diagonal_smul, Matrix.exp_diagonal]
    congr 1; ext i
    simp [RCLike.real_smul_eq_coe_mul]
  · have hps : ∀ N, matPartialSum c (diagonal d) N =
        diagonal fun i => ∑ k ∈ Finset.range (N + 1), c k * d i ^ k := by
      intro N
      ext i j
      by_cases hij : i = j
      · subst hij; simp [matPartialSum, Matrix.sum_apply, diagonal_pow]
      · simp [matPartialSum, Matrix.sum_apply, diagonal_pow, hij]
    have hT : Tendsto (matPartialSum c (diagonal d)) atTop
        (𝓝 (diagonal fun i => powSeriesFun c (d i))) := by
      rw [funext hps]
      have hcont : Continuous (fun v : Fin n → 𝕂 => diagonal v) := continuous_id.matrix_diagonal
      refine (hcont.tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
      exact ((ch06e_hasSum_powSeriesFun c (d i) (hc i)).tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)
    exact ⟨hps, ⟨_, hT⟩, hT.limUnder_eq⟩

/-- Helper (no book label, l06 examples): for nilpotent `A` (`Aᵏ = 0`) the exponential series
is the finite sum `e^{At} = ∑_{j<k} tʲ/j! Aʲ`. -/
lemma ch06e_expm_of_pow_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hA : A ^ k = 0)
    (t : ℝ) : expm A t = ∑ j ∈ Finset.range k, (t ^ j / j.factorial) • A ^ j := by
  have hzero : ∀ j ∉ Finset.range k, ((j.factorial : ℝ)⁻¹) • (t • A) ^ j = 0 := by
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [smul_pow, pow_add A, hA, zero_mul, smul_zero, smul_zero]
  unfold expm
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, smul_smul, div_eq_inv_mul]

/-- `l06:ex:expnilpotent` `N = [0 1; 0 0]`: `N² = 0`, `Nᵏ = 0` for `k ≥ 2`,
`e^{Nt} = I + Nt = [1 t; 0 1]`; the shift `S` (3×3): `S² = [0 0 1; 0 0 0; 0 0 0]`, `S³ = 0`,
`e^{St} = I + St + t²S²/2 = [1 t t²/2; 0 1 t; 0 0 1]`; these are the Jordan blocks `J_k(0)`. -/
theorem expnilpotent_example :
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let S : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    N ^ 2 = 0 ∧ (∀ k : ℕ, 2 ≤ k → N ^ k = 0) ∧
    (∀ t : ℝ, expm N t = 1 + t • N ∧ expm N t = !![1, t; 0, 1]) ∧
    S ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] ∧ S ^ 3 = 0 ∧
    (∀ t : ℝ, expm S t = 1 + t • S + (t ^ 2 / 2) • S ^ 2 ∧
      expm S t = !![1, t, t ^ 2 / 2; 0, 1, t; 0, 0, 1]) ∧
    N = jordanBlock 2 0 ∧ S = jordanBlock 3 0 := by
  intro N S
  have hN : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq]
  have hS2 : S ^ 2 = !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hS3 : S ^ 3 = 0 := by
    rw [pow_succ, hS2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
  have hNe : ∀ t : ℝ, expm N t = 1 + t • N := fun t => by
    rw [ch06e_expm_of_pow_eq_zero N 2 hN]; simp [Finset.sum_range_succ]
  have hSe : ∀ t : ℝ, expm S t = 1 + t • S + (t ^ 2 / 2) • S ^ 2 := fun t => by
    rw [ch06e_expm_of_pow_eq_zero S 3 hS3]; simp [Finset.sum_range_succ]
  refine ⟨hN, fun k hk => ?_, fun t => ⟨hNe t, ?_⟩, hS2, hS3, fun t => ⟨hSe t, ?_⟩, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hN, zero_mul]
  · rw [hNe]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  · rw [hSe, hS2]; ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N, jordanBlock]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [S, jordanBlock]

/-- Helper (no book label, l06 examples): the spectrum of a 2×2 matrix whose characteristic
quadratic `(μ - m₀₀)(μ - m₁₁) - m₀₁m₁₀` factors as `(μ - a)(μ - b)` is `{a, b}`. -/
lemma ch06e_spectrum_fin_two {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (h : ∀ μ, (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - a) * (μ - b)) :
    spectrum K M = {a, b} := by
  ext μ
  have hd : (algebraMap K (Matrix (Fin 2) (Fin 2) K) μ - M).det =
      (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 := by
    rw [Algebra.algebraMap_eq_smul_one, det_fin_two]; simp
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hd, h,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Helper (no book label, l06:ex:exprotation): for `A = [0 1; -1 0]`, `A^{2k} = (-1)ᵏ I`. -/
lemma ch06e_rot_pow_even (k : ℕ) :
    (!![(0 : ℝ), 1; -1, 0]) ^ (2 * k) = ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h2 : (!![(0 : ℝ), 1; -1, 0]) ^ 2 = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq]
  rw [pow_mul, h2, smul_pow, one_pow]

/-- Helper (no book label, l06:ex:exprotation): the even part of the series of `e^{At}`,
`A = [0 1; -1 0]`, sums to `(cos t) I`. -/
lemma ch06e_rot_hasSum_cos (t : ℝ) :
    HasSum (fun k : ℕ => (t ^ (2 * k) / (2 * k).factorial) • (!![(0 : ℝ), 1; -1, 0]) ^ (2 * k))
      (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h := (Real.hasSum_cos t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  convert h using 2 with k
  rw [ch06e_rot_pow_even, smul_smul]; congr 1; ring

/-- Helper (no book label, l06:ex:exprotation): the odd part of the series of `e^{At}`,
`A = [0 1; -1 0]`, sums to `(sin t) A`. -/
lemma ch06e_rot_hasSum_sin (t : ℝ) :
    HasSum (fun k : ℕ => (t ^ (2 * k + 1) / (2 * k + 1).factorial) •
      (!![(0 : ℝ), 1; -1, 0]) ^ (2 * k + 1)) (Real.sin t • !![(0 : ℝ), 1; -1, 0]) := by
  have h := (Real.hasSum_sin t).smul_const !![(0 : ℝ), 1; -1, 0]
  convert h using 2 with k
  rw [pow_succ (M := Matrix (Fin 2) (Fin 2) ℝ), ch06e_rot_pow_even, smul_one_mul, smul_smul]
  congr 1; ring

/-- Helper (no book label, l06:ex:exprotation): `e^{At} = (cos t)I + (sin t)A` for
`A = [0 1; -1 0]`. -/
lemma ch06e_expm_rot (t : ℝ) :
    expm !![(0 : ℝ), 1; -1, 0] t =
      Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • !![(0 : ℝ), 1; -1, 0] := by
  have h := HasSum.even_add_odd
    (f := fun k : ℕ => (t ^ k / k.factorial) • (!![(0 : ℝ), 1; -1, 0]) ^ k)
    (ch06e_rot_hasSum_cos t) (ch06e_rot_hasSum_sin t)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • !![(0 : ℝ), 1; -1, 0])
  have e : (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (t • !![(0 : ℝ), 1; -1, 0]) ^ k) =
      fun k => (t ^ k / k.factorial) • (!![(0 : ℝ), 1; -1, 0]) ^ k :=
    funext fun k => by rw [smul_pow, smul_smul, div_eq_inv_mul]
  rw [e] at h2
  exact h2.unique h

/-- Helper (no book label, l06:ex:exprotation): `e^{At} = [cos t sin t; -sin t cos t]` for
`A = [0 1; -1 0]`. -/
lemma ch06e_expm_rot' (t : ℝ) :
    expm !![(0 : ℝ), 1; -1, 0] t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  rw [ch06e_expm_rot]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Helper (no book label, l06:ex:exprotation): `σ([0 1; -1 0]) = {i, -i}`. -/
lemma ch06e_spectrum_rot :
    spectrum ℂ (toℂ !![(0 : ℝ), 1; -1, 0]) = {Complex.I, -Complex.I} :=
  ch06e_spectrum_fin_two _ _ _ fun μ => by
    simp [toℂ]; linear_combination Complex.I_sq

/-- `l06:ex:exprotation` `A = [0 1; -1 0]`: `A² = -I`, `A³ = -A`, `A⁴ = I`, period four; the even
part of the series is `(cos t)I`, the odd part `(sin t)A`, so
`e^{At} = (cos t)I + (sin t)A = [cos t sin t; -sin t cos t]`, a rotation (orthogonal, determinant
`1`, `e^{At}x₀` stays on a circle); the eigenvalues of `A` are `±i`. -/
theorem exprotation_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    A ^ 2 = -1 ∧ A ^ 3 = -A ∧ A ^ 4 = 1 ∧ (∀ k : ℕ, A ^ (k + 4) = A ^ k) ∧
    spectrum ℂ (toℂ A) = {Complex.I, -Complex.I} ∧
    ∀ t : ℝ,
      HasSum (fun k : ℕ => (t ^ (2 * k) / (2 * k).factorial) • A ^ (2 * k)) (Real.cos t • 1) ∧
      HasSum (fun k : ℕ => (t ^ (2 * k + 1) / (2 * k + 1).factorial) • A ^ (2 * k + 1))
        (Real.sin t • A) ∧
      expm A t = Real.cos t • 1 + Real.sin t • A ∧
      expm A t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] ∧
      (expm A t)ᵀ * expm A t = 1 ∧ (expm A t).det = 1 ∧
      ∀ x₀ : Fin 2 → ℝ, (expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀) = x₀ ⬝ᵥ x₀ := by
  intro A
  have h2 : A ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq]
  have h4 : A ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, h2]; simp
  refine ⟨h2, by rw [pow_succ', h2]; simp, h4, fun k => by rw [pow_add, h4, mul_one],
    ch06e_spectrum_rot, fun t => ⟨ch06e_rot_hasSum_cos t, ch06e_rot_hasSum_sin t,
    ch06e_expm_rot t, ch06e_expm_rot' t, ?_, ?_, fun x₀ => ?_⟩⟩
  · rw [ch06e_expm_rot']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [ch06e_expm_rot', det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [ch06e_expm_rot']
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (x₀ 0 ^ 2 + x₀ 1 ^ 2) * Real.sin_sq_add_cos_sq t

/-- Helper (no book label, l06 examples): `e^{diag(d) t} = diag(e^{d_i t})`. -/
lemma ch06e_expm_diagonal (d : Fin n → ℝ) (t : ℝ) :
    expm (diagonal d) t = diagonal fun i => Real.exp (t * d i) := by
  unfold expm
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i
  simp [Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul]

/-- Helper (no book label, l06 examples): `e^{(cI)t} = e^{ct} I`. -/
lemma ch06e_expm_smul_one (c t : ℝ) :
    expm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) t = Real.exp (c * t) • 1 := by
  rw [smul_one_eq_diagonal, ch06e_expm_diagonal, ← smul_one_eq_diagonal, mul_comm]

/-- Helper (no book label, l06 examples): `e^{(A+B)t} = e^{At}e^{Bt}` for commuting `A`, `B`. -/
lemma ch06e_expm_add_of_commute (A B : Matrix (Fin n) (Fin n) ℝ) (h : Commute A B) (t : ℝ) :
    expm (A + B) t = expm A t * expm B t := by
  unfold expm
  rw [smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left t).smul_right t)

/-- Helper (no book label, l06 examples): `e^{(cI + B)t} = e^{ct} e^{Bt}`. -/
lemma ch06e_expm_smul_one_add (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expm (c • 1 + B) t = Real.exp (c * t) • expm B t := by
  rw [ch06e_expm_add_of_commute _ _ ((Commute.one_left B).smul_left c), ch06e_expm_smul_one,
    smul_one_mul]

/-- Helper (no book label, l06:ex:jordan2exp): `e^{J₂(μ)t} = e^{μt}[1 t; 0 1]`. -/
lemma ch06e_expm_jordan2 (μ t : ℝ) :
    expm !![μ, 1; 0, μ] t = Real.exp (μ * t) • !![1, t; 0, 1] := by
  have hN : (!![(0 : ℝ), 1; 0, 0]) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq]
  rw [show !![μ, 1; 0, μ] = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + !![0, 1; 0, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp,
    ch06e_expm_smul_one_add, ch06e_expm_of_pow_eq_zero _ 2 hN]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Finset.sum_range_succ]

/-- `l06:ex:exptriangular` `A = [1 1; 0 1]`: `Aᵏ = [1 k; 0 1]`, `∑ 1/k! = e`,
`∑_{k≥1} k/k! = ∑_{k≥1} 1/(k-1)! = e`, so `e^A = [e e; 0 e]`. -/
theorem exptriangular_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    (∀ k : ℕ, A ^ k = !![1, (k : ℝ); 0, 1]) ∧
    HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹) (Real.exp 1) ∧
    HasSum (fun k : ℕ => (k : ℝ) / k.factorial) (Real.exp 1) ∧
    (∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (k + 1).factorial = 1 / k.factorial) ∧
    expm A 1 = !![Real.exp 1, Real.exp 1; 0, Real.exp 1] := by
  intro A
  have hfac : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / (k + 1).factorial = 1 / k.factorial := by
    intro k
    rw [Nat.factorial_succ, Nat.cast_mul]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have he : HasSum (fun k : ℕ => ((k.factorial : ℝ))⁻¹) (Real.exp 1) := by
    have := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ)
    simpa [Real.exp_eq_exp_ℝ] using this
  refine ⟨fun k => ?_, he, ?_, hfac, ?_⟩
  · induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]; ring
  · have hf : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) =
        fun k => ((k.factorial : ℝ))⁻¹ := funext fun k => by rw [hfac, one_div]
    rw [← hasSum_nat_add_iff' 1]
    change HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) _
    rw [hf, Finset.sum_range_one]
    simpa using he
  · rw [ch06e_expm_jordan2]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `l06:pro:fprops` If `f(A)` is defined: (i) `f(A)` commutes with `A` and with every defined
`g(A)`; (ii) `f(Aᵀ) = f(A)ᵀ`; (iii) `Ax = λx`, `x ≠ 0`, `|λ| < r` give `f(A)x = f(λ)x`;
(iv) for upper triangular `A` with each `|aᵢᵢ| < r`, `f(A)` is upper triangular with diagonal
`f(aᵢᵢ)`.
DECISION: `𝕂 = ℝ` or `ℂ` (complex eigenvalues of a real `A` via `toℂ A`); (ii) includes that
`f(Aᵀ)` is defined. -/
theorem fprops {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin n) (Fin n) 𝕂)
    (hA : IsMatFunDefined c A) :
    matFun c A * A = A * matFun c A ∧
    (∀ d : ℕ → 𝕂, IsMatFunDefined d A → matFun c A * matFun d A = matFun d A * matFun c A) ∧
    IsMatFunDefined c Aᵀ ∧ matFun c Aᵀ = (matFun c A)ᵀ ∧
    (∀ (x : Fin n → 𝕂) (μ : 𝕂), x ≠ 0 → A *ᵥ x = μ • x → (‖μ‖₊ : ENNReal) < powRadius c →
      matFun c A *ᵥ x = powSeriesFun c μ • x) ∧
    ((∀ i j : Fin n, j < i → A i j = 0) → (∀ i, (‖A i i‖₊ : ENNReal) < powRadius c) →
      (∀ i j : Fin n, j < i → matFun c A i j = 0) ∧
      ∀ i, matFun c A i i = powSeriesFun c (A i i)) :=
  LinearSystems.fprops c A hA

/-! ### 6.5 Functions of similar, diagonal and Jordan matrices -/

/-- `l06:thm:similar` If `A₂ = MA₁M⁻¹` with `M` invertible, `f(A₂)` is defined iff `f(A₁)` is, and
then `f(A₂) = Mf(A₁)M⁻¹`. -/
theorem fun_similar {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A₁ A₂ M : Matrix (Fin n) (Fin n) 𝕂)
    (hM : IsUnit M.det) (hA : A₂ = M * A₁ * M⁻¹) :
    (IsMatFunDefined c A₂ ↔ IsMatFunDefined c A₁) ∧
    (IsMatFunDefined c A₁ → matFun c A₂ = M * matFun c A₁ * M⁻¹) :=
  LinearSystems.fun_similar c A₁ A₂ M hM hA

/-- `l06:lem:blockdiag` For `A = diag(A₁, …, A_q)` with square blocks, `f(A)` is defined iff each
`f(Aᵢ)` is, and then `f(A) = diag(f(A₁), …, f(A_q))`.
DECISION: the block-diagonal matrix is `Matrix.blockDiagonal'`, indexed by `Σ b, Fin (k b)`. -/
theorem fun_blockdiag {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) {q : ℕ} {k : Fin q → ℕ}
    (A : (b : Fin q) → Matrix (Fin (k b)) (Fin (k b)) 𝕂) :
    (IsMatFunDefined c (blockDiagonal' A) ↔ ∀ b, IsMatFunDefined c (A b)) ∧
    ((∀ b, IsMatFunDefined c (A b)) →
      matFun c (blockDiagonal' A) = blockDiagonal' fun b => matFun c (A b)) :=
  LinearSystems.fun_blockdiag c A

/-- `l06:thm:diag` If `A = MΛM⁻¹`, `Λ = diag(λᵢ)`, and `|λᵢ| < r` for all `i`, then `f(A)` is
defined and `f(A) = Mf(Λ)M⁻¹ = M diag(f(λᵢ)) M⁻¹`.
DECISION: `M` invertible (the book writes `M⁻¹`). -/
theorem fun_diag {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A M : Matrix (Fin n) (Fin n) 𝕂)
    (d : Fin n → 𝕂) (hM : IsUnit M.det) (hA : A = M * diagonal d * M⁻¹)
    (hr : ∀ i, (‖d i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧ matFun c A = M * matFun c (diagonal d) * M⁻¹ ∧
    matFun c A = M * diagonal (fun i => powSeriesFun c (d i)) * M⁻¹ :=
  LinearSystems.fun_diag c A M d hM hA hr

/-- `l06:thm:diag` (part: e^{At}) In particular `e^{At} = M diag(e^{λᵢt}) M⁻¹` for every `t`. -/
theorem exp_diag {𝕂 : Type*} [RCLike 𝕂] (A M : Matrix (Fin n) (Fin n) 𝕂) (d : Fin n → 𝕂)
    (hM : IsUnit M.det) (hA : A = M * diagonal d * M⁻¹) (t : ℝ) :
    NormedSpace.exp ((t : 𝕂) • A) =
      M * diagonal (fun i => NormedSpace.exp ((t : 𝕂) * d i)) * M⁻¹ :=
  LinearSystems.exp_diag A M d hM hA t

/-- `l06:thm:jordanblock` If `|λ| < r`, `f(J_k(λ))` is defined and
`f(J_k(λ)) = ∑_{j<k} f^{(j)}(λ)/j! Sʲ` (`S = J_k(0)`), the upper triangular Toeplitz matrix whose
`j`th superdiagonal is `f^{(j)}(λ)/j!`. -/
theorem fun_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (k : ℕ) (μ : 𝕂)
    (hμ : (‖μ‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c (jordanBlock k μ) ∧
    matFun c (jordanBlock k μ) = ∑ j ∈ Finset.range k,
      (iteratedDeriv j (powSeriesFun c) μ / (j.factorial : 𝕂)) • jordanBlock k (0 : 𝕂) ^ j ∧
    ∀ i j : Fin k, matFun c (jordanBlock k μ) i j =
      if i ≤ j then iteratedDeriv ((j : ℕ) - i) (powSeriesFun c) μ /
        (((j : ℕ) - i).factorial : 𝕂) else 0 :=
  LinearSystems.fun_jordanBlock c k μ hμ

/-- `l06:thm:jordanblock` (part: e^{J_k(λ)t}) `e^{J_k(λ)t} = e^{λt}[t^{j-i}/(j-i)!]_{i ≤ j}`. -/
theorem exp_jordanBlock {𝕂 : Type*} [RCLike 𝕂] (k : ℕ) (μ : 𝕂) (t : ℝ) :
    NormedSpace.exp ((t : 𝕂) • jordanBlock k μ) = NormedSpace.exp ((t : 𝕂) * μ) •
      Matrix.of fun i j : Fin k =>
        if i ≤ j then (t : 𝕂) ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : 𝕂) else 0 :=
  LinearSystems.exp_jordanBlock k μ t

/-- `l06:thm:jordanfunction` For the Jordan decomposition `A = MJM⁻¹` (`l04:thm:jordan`) with
`|λᵢ| < r` for every eigenvalue, `f(A)` is defined, `f(A) = Mf(J)M⁻¹`, `f(J)` is the block
diagonal of the `f(J_{k}(λ))`, each given by `l06:thm:jordanblock`.
DECISION: the blocks are listed flat (`jordanMatrix μ k h`, sizes `k b ≥ 1`); the book's
two-level `diag(f(J^{(i)}))`, `f(J^{(i)}) = diag(f(J_{k_{i,j}}(λᵢ)))` is this flat block
diagonal, reindexed to `Fin n` as in `jordanMatrix`. -/
theorem fun_jordan (c : ℕ → ℂ) (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hA : A = M * jordanMatrix μ k h * M⁻¹)
    (hr : ∀ z ∈ spectrum ℂ A, (‖z‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧ matFun c A = M * matFun c (jordanMatrix μ k h) * M⁻¹ ∧
    IsMatFunDefined c (jordanMatrix μ k h) ∧
    matFun c (jordanMatrix μ k h) =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h))
        (finSigmaFinEquiv.trans (finCongr h))
        (blockDiagonal' fun b => matFun c (jordanBlock (k b) (μ b))) ∧
    ∀ b, matFun c (jordanBlock (k b) (μ b)) = ∑ j ∈ Finset.range (k b),
      (iteratedDeriv j (powSeriesFun c) (μ b) / (j.factorial : ℂ)) •
        jordanBlock (k b) (0 : ℂ) ^ j :=
  LinearSystems.fun_jordan c A M μ k h hk hM hA hr

/-- `l06:thm:jordanfunction` (part: r = ∞) If `r = ∞`, `f(A)` is defined for every `A` and depends
only on the values of `f` and its first `k - 1` derivatives at each eigenvalue (`k` the largest
block size for it).
DECISION: "depends only on" is: a second `g` with `r = ∞` agreeing in these values gives
`g(A) = f(A)`; per-block conditions `j < k b` (equivalent to the largest block). -/
theorem fun_jordan_entire (c : ℕ → ℂ) (hc : powRadius c = ⊤) :
    (∀ A : Matrix (Fin n) (Fin n) ℂ, IsMatFunDefined c A) ∧
    ∀ (c' : ℕ → ℂ), powRadius c' = ⊤ → ∀ (A M : Matrix (Fin n) (Fin n) ℂ) {q : ℕ}
      (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n), IsUnit M.det →
      A = M * jordanMatrix μ k h * M⁻¹ →
      (∀ b, ∀ j < k b, iteratedDeriv j (powSeriesFun c) (μ b) =
        iteratedDeriv j (powSeriesFun c') (μ b)) →
      matFun c A = matFun c' A :=
  LinearSystems.fun_jordan_entire c hc

/-! ### 6.6 Computing `f(A)` by decomposition -/

/-- Helper (no book label, l06 examples): if `MM' = I` and `A = MΛM'`, then
`e^{At} = Me^{Λt}M'`. -/
lemma ch06e_expm_conj (A M M' Λ : Matrix (Fin n) (Fin n) ℝ) (hM : M * M' = 1)
    (hA : A = M * Λ * M') (t : ℝ) : expm A t = M * expm Λ t * M' := by
  have hinv : M'⁻¹ = M := inv_eq_left_inv hM
  rw [hA, ← hinv, expm_similarity Λ M' (isUnit_det_of_left_inverse hM) t]

/-- Helper (no book label, l06 examples): `e^{diag(a, b)t} = diag(e^{at}, e^{bt})`. -/
lemma ch06e_expm_diag2 (a b t : ℝ) :
    expm !![a, 0; 0, b] t = !![Real.exp (a * t), 0; 0, Real.exp (b * t)] := by
  rw [show !![a, 0; 0, b] = diagonal ![a, b] by
    ext i j; fin_cases i <;> fin_cases j <;> rfl, ch06e_expm_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Helper (no book label, l06:ex:diag2exp): for `A = [-3 1; 0 -2]`,
`e^{At} = [e^{-3t} e^{-2t} - e^{-3t}; 0 e^{-2t}]`. -/
lemma ch06e_expm_diag2exp (t : ℝ) :
    expm !![(-3 : ℝ), 1; 0, -2] t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
      0, Real.exp (-2 * t)] := by
  rw [ch06e_expm_conj _ !![1, 1; 0, 1] !![1, -1; 0, 1] !![-3, 0; 0, -2]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num) t, ch06e_expm_diag2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring

set_option linter.flexible false in
/-- `l06:ex:diag2exp` `A = [-3 1; 0 -2]`: eigenvalues `-3`, `-2`; `A + 3I = [0 1; 0 1]` with null
space spanned by `(1, 0)`, `A + 2I = [-1 1; 0 0]` with null space spanned by `(1, 1)`;
`M = [1 1; 0 1]`, `M⁻¹ = [1 -1; 0 1]`, `Λ = diag(-3, -2)`, `AM = MΛ = [-3 -2; 0 -2]`;
`e^{At} = M diag(e^{-3t}, e^{-2t}) M⁻¹ = [e^{-3t} e^{-2t} - e^{-3t}; 0 e^{-2t}]`, `I` at `t = 0`;
both modes decay.
DECISION: "both decay" is `e^{At} → 0` as `t → ∞`. -/
theorem diag2exp_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Mi : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 0; 0, -2]
    spectrum ℂ (toℂ A) = {-3, -2} ∧
    A + (3 : ℝ) • 1 = !![0, 1; 0, 1] ∧
    LinearMap.ker (A + (3 : ℝ) • 1).mulVecLin = Submodule.span ℝ {![1, 0]} ∧
    A + (2 : ℝ) • 1 = !![-1, 1; 0, 0] ∧
    LinearMap.ker (A + (2 : ℝ) • 1).mulVecLin = Submodule.span ℝ {![1, 1]} ∧
    M⁻¹ = Mi ∧ A * M = M * Λ ∧ A * M = !![-3, -2; 0, -2] ∧ M * Λ = !![-3, -2; 0, -2] ∧
    (∀ t : ℝ, expm A t = M * !![Real.exp (-3 * t), 0; 0, Real.exp (-2 * t)] * Mi ∧
      expm A t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
        0, Real.exp (-2 * t)]) ∧
    expm A 0 = 1 ∧ Tendsto (expm A) atTop (𝓝 0) := by
  intro A M Mi Λ
  have h3 : A + (3 : ℝ) • 1 = !![0, 1; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have h2 : A + (2 : ℝ) • 1 = !![-1, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hMMi : M * Mi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi]
  have hdec : ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
    intro c hc
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).congr
      fun t => ?_
    simp [neg_mul]
  refine ⟨ch06e_spectrum_fin_two _ _ _ fun μ => by simp [A, toℂ], h3, ?_, h2, ?_,
    inv_eq_right_inv hMMi, ?_, ?_, ?_, fun t => ⟨?_, ch06e_expm_diag2exp t⟩, expm_zero A, ?_⟩
  · rw [h3]
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 := congrFun h 0
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1
      exact ⟨x 0, by ext i; fin_cases i <;> simp [h1]⟩
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h2]
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 := congrFun h 0
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1
      exact ⟨x 0, by ext i; fin_cases i <;> simp; linarith⟩
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, M, Λ]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, M]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Λ]
  · exact ch06e_expm_conj A M Mi Λ hMMi (by ext i j; fin_cases i <;> fin_cases j <;> norm_num
      [A, M, Mi, Λ]) t |>.trans (by rw [ch06e_expm_diag2])
  · have h := funext ch06e_expm_diag2exp
    change Tendsto (fun t => expm !![(-3 : ℝ), 1; 0, -2] t) atTop (𝓝 0)
    rw [h]
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have e3 := hdec 3 (by norm_num)
    have e2 := hdec 2 (by norm_num)
    fin_cases i <;> fin_cases j <;> simp
    · exact tendsto_id.const_mul_atTop (by norm_num)
    · simpa using e2.sub e3
    · exact tendsto_id.const_mul_atTop (by norm_num)

/-- `l06:ex:jordan2exp` `A = [-1 1; 0 -1] = J₂(-1)`: `e^{At} = e^{-t}[1 t; 0 1]
= [e^{-t} te^{-t}; 0 e^{-t}]`; check: `A = -I + N`, `-I` commutes with `N`,
`e^{At} = e^{-It}e^{Nt} = e^{-t}(I + Nt)`. -/
theorem jordan2exp_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    A = jordanBlock 2 (-1) ∧ A = -1 + N ∧ (-1) * N = N * (-1) ∧
    ∀ t : ℝ, expm A t = Real.exp (-t) • !![1, t; 0, 1] ∧
      expm A t = !![Real.exp (-t), t * Real.exp (-t); 0, Real.exp (-t)] ∧
      expm A t = expm (-1) t * expm N t ∧ expm (-1 : Matrix (Fin 2) (Fin 2) ℝ) t =
        Real.exp (-t) • 1 ∧
      expm N t = 1 + t • N ∧ expm A t = Real.exp (-t) • (1 + t • N) := by
  intro A N
  have hN : N ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq]
  have hNe : ∀ t : ℝ, expm N t = 1 + t • N := fun t => by
    rw [ch06e_expm_of_pow_eq_zero N 2 hN]; simp [Finset.sum_range_succ]
  have hA : A = -1 + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, N]
  have hI : ∀ t : ℝ, expm (-1 : Matrix (Fin 2) (Fin 2) ℝ) t = Real.exp (-t) • 1 := fun t => by
    rw [show (-1 : Matrix (Fin 2) (Fin 2) ℝ) = (-1 : ℝ) • 1 by simp, ch06e_expm_smul_one,
      neg_one_mul]
  have hc : Commute (-1 : Matrix (Fin 2) (Fin 2) ℝ) N := (Commute.one_left N).neg_left
  have hAe : ∀ t : ℝ, expm A t = Real.exp (-t) • (1 + t • N) := fun t => by
    rw [hA, ch06e_expm_add_of_commute _ _ hc, hI, hNe, smul_one_mul]
  refine ⟨?_, hA, hc.eq, fun t => ⟨?_, ?_, ?_, hI t, hNe t, hAe t⟩⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, jordanBlock]
  · rw [hAe]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  · rw [hAe]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]; ring
  · rw [hA, ch06e_expm_add_of_commute _ _ hc]

/-- Helper (no book label, l06:ex:complexexp): Euler, `e^{it} = cos t + i sin t`. -/
lemma ch06e_exp_I_mul (t : ℝ) :
    Complex.exp (Complex.I * t) = Real.cos t + Complex.I * Real.sin t := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- Helper (no book label, l06:ex:complexexp): Euler, `e^{-it} = cos t - i sin t`. -/
lemma ch06e_exp_neg_I_mul (t : ℝ) :
    Complex.exp (-Complex.I * t) = Real.cos t - Complex.I * Real.sin t := by
  rw [show -Complex.I * t = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- `l06:ex:complexexp` `A = [0 1; -1 0]`: `χ_A = λ² + 1`, eigenvalues `±i`, eigenvectors
`(1, i)`, `(1, -i)`; `M = [1 1; i -i]`, `M⁻¹ = ½[1 -i; 1 i]`;
`e^{At} = M diag(e^{it}, e^{-it}) M⁻¹ = ½[e^{it}+e^{-it}  -ie^{it}+ie^{-it}; ie^{it}-ie^{-it}
e^{it}+e^{-it}]`; Euler gives `e^{±it} = cos t ± i sin t`, `e^{it} + e^{-it} = 2cos t`,
`-i(e^{it} - e^{-it}) = 2sin t`, so `e^{At} = [cos t sin t; -sin t cos t]`. -/
theorem complexexp_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]
    let Mi : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • !![1, -Complex.I; 1, Complex.I]
    (toℂ A).charpoly = Polynomial.X ^ 2 + 1 ∧ spectrum ℂ (toℂ A) = {Complex.I, -Complex.I} ∧
    toℂ A *ᵥ ![1, Complex.I] = Complex.I • ![1, Complex.I] ∧
    toℂ A *ᵥ ![1, -Complex.I] = (-Complex.I) • ![1, -Complex.I] ∧ M⁻¹ = Mi ∧
    ∀ t : ℝ,
      let ep := Complex.exp (Complex.I * t)
      let em := Complex.exp (-Complex.I * t)
      toℂ (expm A t) = M * !![ep, 0; 0, em] * Mi ∧
      M * !![ep, 0; 0, em] * Mi = (1 / 2 : ℂ) • !![ep + em, -Complex.I * ep + Complex.I * em;
        Complex.I * ep - Complex.I * em, ep + em] ∧
      ep = Real.cos t + Complex.I * Real.sin t ∧ em = Real.cos t - Complex.I * Real.sin t ∧
      ep + em = 2 * Real.cos t ∧ -Complex.I * (ep - em) = 2 * Real.sin t ∧
      expm A t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  intro A M Mi
  have hP : ∀ ep em : ℂ, M * !![ep, 0; 0, em] * Mi = (1 / 2 : ℂ) • !![ep + em,
      -Complex.I * ep + Complex.I * em; Complex.I * ep - Complex.I * em, ep + em] := by
    intro ep em
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    simp [Complex.I_sq]
    ring
  refine ⟨?_, ch06e_spectrum_rot, ?_, ?_, ?_, fun t => ?_⟩
  · rw [charpoly_fin_two]; simp [A, toℂ, trace_fin_two, det_fin_two]
  · ext i; fin_cases i <;> simp [A, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [A, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring_nf
    simp [Complex.I_sq]
  · intro ep em
    have hep : ep = Real.cos t + Complex.I * Real.sin t := ch06e_exp_I_mul t
    have hem : em = Real.cos t - Complex.I * Real.sin t := ch06e_exp_neg_I_mul t
    refine ⟨?_, hP ep em, hep, hem, by rw [hep, hem]; ring, ?_, ch06e_expm_rot' t⟩
    · rw [hP, ch06e_expm_rot', hep, hem]
      ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]
      all_goals ring_nf
      all_goals simp [Complex.I_sq]
    · rw [hep, hem]; linear_combination (-2 * (Real.sin t : ℂ)) * Complex.I_sq

set_option linter.flexible false in
/-- `l06:ex:jordan3exp` `A = [0 1 1; -3 3 2; -2 1 3]` (`l04:ex:jordan3`): `χ_A = (λ - 2)³`,
`A = MJM⁻¹`, `J = J₃(2)`; `e^{Jt} = e^{2t}[1 t t²/2; 0 1 t; 0 0 1]`; `e^{At} = Me^{Jt}M⁻¹` is the
displayed matrix; with `N = A - 2I`, `N³ = 0`, `2I` commutes with `N`,
`e^{At} = e^{2t}(I + tN + t²N²/2)` with the displayed `N`, `N²`. -/
theorem jordan3exp_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; -3, 3, 2; -2, 1, 3]
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, -1; 1, 3, 0; 1, 2, 0]
    let Mi : Matrix (Fin 3) (Fin 3) ℝ := !![0, -2, 3; 0, 1, -1; -1, 0, 1]
    let J : Matrix (Fin 3) (Fin 3) ℝ := jordanBlock 3 2
    let N : Matrix (Fin 3) (Fin 3) ℝ := A - (2 : ℝ) • 1
    A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 3 ∧ M⁻¹ = Mi ∧ A = M * J * Mi ∧
    J = !![2, 1, 0; 0, 2, 1; 0, 0, 2] ∧
    N = !![-2, 1, 1; -3, 1, 2; -2, 1, 1] ∧ N ^ 2 = !![-1, 0, 1; -1, 0, 1; -1, 0, 1] ∧
    N ^ 3 = 0 ∧ ((2 : ℝ) • 1) * N = N * ((2 : ℝ) • 1) ∧
    ∀ t : ℝ,
      expm J t = Real.exp (2 * t) • !![1, t, t ^ 2 / 2; 0, 1, t; 0, 0, 1] ∧
      expm A t = M * expm J t * Mi ∧
      expm A t = Real.exp (2 * t) • !![1 - 2 * t - t ^ 2 / 2, t, t + t ^ 2 / 2;
        -3 * t - t ^ 2 / 2, 1 + t, 2 * t + t ^ 2 / 2;
        -2 * t - t ^ 2 / 2, t, 1 + t + t ^ 2 / 2] ∧
      expm A t = expm ((2 : ℝ) • 1) t * expm N t ∧
      expm A t = Real.exp (2 * t) • (1 + t • N + (t ^ 2 / 2) • N ^ 2) := by
  intro A M Mi J N
  have hJ : J = !![2, 1, 0; 0, 2, 1; 0, 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, jordanBlock]
  have hMMi : M * Mi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals norm_num
  have hA : A = M * J * Mi := by
    rw [hJ]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, Mi, Matrix.mul_apply,
      Fin.sum_univ_three] <;> norm_num
  have hN : N = !![-2, 1, 1; -3, 1, 2; -2, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, A] <;> norm_num
  have hN2 : N ^ 2 = !![-1, 0, 1; -1, 0, 1; -1, 0, 1] := by
    rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply,
        Fin.sum_univ_three]
      <;> norm_num
  have hN3 : N ^ 3 = 0 := by
    rw [pow_succ, hN2, hN]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hc : Commute ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) N :=
    (Commute.one_left N).smul_left 2
  have hAN : A = (2 : ℝ) • 1 + N := by simp [N]
  have hNe : ∀ t : ℝ, expm A t = Real.exp (2 * t) • (1 + t • N + (t ^ 2 / 2) • N ^ 2) := by
    intro t
    rw [hAN, ch06e_expm_smul_one_add, ch06e_expm_of_pow_eq_zero N 3 hN3]
    simp [Finset.sum_range_succ]
  have hS3 : (!![(0 : ℝ), 1, 0; 0, 0, 1; 0, 0, 0]) ^ 3 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  have hJe : ∀ t : ℝ, expm J t = Real.exp (2 * t) • !![1, t, t ^ 2 / 2; 0, 1, t; 0, 0, 1] := by
    intro t
    rw [hJ, show !![(2 : ℝ), 1, 0; 0, 2, 1; 0, 0, 2] =
        (2 : ℝ) • 1 + !![(0 : ℝ), 1, 0; 0, 0, 1; 0, 0, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp, ch06e_expm_smul_one_add,
      ch06e_expm_of_pow_eq_zero _ 3 hS3]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Finset.sum_range_succ, sq]
  have hAe : ∀ t : ℝ, expm A t = M * expm J t * Mi := fun t =>
    ch06e_expm_conj A M Mi J hMMi hA t
  refine ⟨?_, inv_eq_right_inv hMMi, hA, hJ, hN, hN2, hN3, hc.eq, fun t => ⟨hJe t, hAe t, ?_,
    by rw [hAN, ch06e_expm_add_of_commute _ _ hc], hNe t⟩⟩
  · simp [A, charpoly, det_fin_three, Polynomial.C_ofNat]; ring
  · rw [hNe, hN2, hN]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Helper (no book label, l06:ex:sqrt): `σ(½[1+√3 √3-1; √3-1 1+√3]) = {1, √3}`. -/
lemma ch06e_spectrum_sqrt :
    spectrum ℂ (toℂ ((1 / 2 : ℝ) • !![1 + √3, √3 - 1; √3 - 1, 1 + √3])) = {1, (√3 : ℂ)} :=
  ch06e_spectrum_fin_two _ _ _ fun μ => by simp [toℂ]; ring

set_option linter.flexible false in
/-- `l06:ex:sqrt` `A = [2 1; 1 2]`: symmetric, `χ_A = (λ - 2)² - 1 = (λ - 1)(λ - 3)`,
`σ(A) = {1, 3}`, positive definite; orthonormal eigenvectors `x₁ = (1, -1)/√2`, `x₂ = (1, 1)/√2`,
`M = [x₁ x₂]`, `M⁻¹ = Mᵀ`; `A^{1/2} = M diag(1, √3) Mᵀ = ½[1 1; -1 1][1 -1; √3 √3]
= ½[1+√3 √3-1; √3-1 1+√3]`; `(A^{1/2})² = A` (diagonal `¼((1+√3)² + (√3-1)²) = 2`, off-diagonal
`¼·2(1+√3)(√3-1) = 1`); `A^{1/2}` is symmetric positive definite with eigenvalues `1`, `√3`;
`xᵀAx = ‖A^{1/2}x‖²`.
DECISION: `A^{1/2}` is the displayed matrix `M diag(1, √3) Mᵀ`, obtained
from `l06:thm:diag` with `f(x) = √x`, which is smooth near the eigenvalues `1` and `3` (it has no
power series at `0`), by the same formula. -/
theorem sqrt_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let x₁ : Fin 2 → ℝ := (1 / √2) • ![1, -1]
    let x₂ : Fin 2 → ℝ := (1 / √2) • ![1, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / √2) • !![1, 1; -1, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := M * diagonal ![1, √3] * Mᵀ
    Aᵀ = A ∧
    A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 - 1 ∧
    A.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ∧
    spectrum ℂ (toℂ A) = {1, 3} ∧ A.PosDef ∧
    A *ᵥ x₁ = x₁ ∧ A *ᵥ x₂ = (3 : ℝ) • x₂ ∧ x₁ ⬝ᵥ x₁ = 1 ∧ x₂ ⬝ᵥ x₂ = 1 ∧ x₁ ⬝ᵥ x₂ = 0 ∧
    M = Matrix.of (fun r j => ![x₁, x₂] j r) ∧ Mᵀ * M = 1 ∧ M⁻¹ = Mᵀ ∧
    A = M * diagonal ![1, 3] * Mᵀ ∧
    R = (1 / 2 : ℝ) • (!![1, 1; -1, 1] * !![1, -1; √3, √3]) ∧
    R = (1 / 2 : ℝ) • !![1 + √3, √3 - 1; √3 - 1, 1 + √3] ∧
    (1 / 4 : ℝ) * ((1 + √3) ^ 2 + (√3 - 1) ^ 2) = 2 ∧
    (1 / 4 : ℝ) * (2 * (1 + √3) * (√3 - 1)) = 1 ∧
    R * R = A ∧ Rᵀ = R ∧ R.PosDef ∧ spectrum ℂ (toℂ R) = {1, (√3 : ℂ)} ∧
    ∀ x : Fin 2 → ℝ, x ⬝ᵥ (A *ᵥ x) = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by
  intro A x₁ x₂ M R
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2' : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by rw [← mul_inv, h2, one_div]
  have hs1 : 1 ≤ √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hk : (1 / √2) * (1 / √2) = (1 / 2 : ℝ) := by rw [div_mul_div_comm, one_mul, h2]
  have hMs : ∀ D : Matrix (Fin 2) (Fin 2) ℝ,
      M * D * Mᵀ = (1 / 2 : ℝ) • (!![1, 1; -1, 1] * D * (!![1, 1; -1, 1])ᵀ) := by
    intro D
    simp only [M, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk]
  have hR' : R = (1 / 2 : ℝ) • (!![1, 1; -1, 1] * !![1, -1; √3, √3]) := by
    change M * diagonal ![1, √3] * Mᵀ = _
    rw [hMs]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, diagonal_apply]
  have hR : R = (1 / 2 : ℝ) • !![1 + √3, √3 - 1; √3 - 1, 1 + √3] := by
    rw [hR']; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  have hRR : R * R = A := by
    rw [hR]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
        <;>
      linear_combination (1 / 2 : ℝ) * h3
  have hRT : Rᵀ = R := by
    rw [hR]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMM : Mᵀ * M = 1 := by
    simp only [M, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hk]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hnz : ∀ x : Fin 2 → ℝ, x ≠ 0 → x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    intro x hx
    by_contra h
    simp only [not_or, not_not] at h
    exact hx (by ext i; fin_cases i <;> simp [h])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hMM, inv_eq_left_inv hMM, ?_, hR', hR,
    ?_, ?_, hRR, hRT, ?_, hR ▸ ch06e_spectrum_sqrt, fun x => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [charpoly_fin_two]; simp [A, Polynomial.C_ofNat]; ring
  · rw [charpoly_fin_two]; simp [A, Polynomial.C_ofNat]; ring
  · exact ch06e_spectrum_fin_two _ _ _ fun μ => by simp [A, toℂ]; ring
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      rcases hnz x hx with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1)]
  · ext i; fin_cases i <;> simp [A, x₁, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [A, x₂, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [x₁, dotProduct, Fin.sum_univ_two]; linear_combination 2 * h2'
  · simp [x₂, dotProduct, Fin.sum_univ_two]; linear_combination 2 * h2'
  · simp [x₁, x₂, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M, x₁, x₂]
  · rw [hMs]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, diagonal_apply]
  · linear_combination (1 / 2 : ℝ) * h3
  · linear_combination (1 / 2 : ℝ) * h3
  · rw [hR]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      have hq := mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg (x 0 + x 1))
      rcases hnz x hx with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0)]
  · rw [← hRR, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hRT]

/-! ### 6.7 The Cayley–Hamilton theorem -/

/-- `l06:thm:cayley` For `A` real or complex with `χ_A(λ) = det(λI - A)
= λⁿ + a_{n-1}λ^{n-1} + ⋯ + a₀`: `χ_A(A) = 0`, i.e. `Aⁿ + a_{n-1}A^{n-1} + ⋯ + a₀I = 0`. -/
theorem cayley_hamilton {𝕂 : Type*} [RCLike 𝕂] (A : Matrix (Fin n) (Fin n) 𝕂) :
    (∀ z : 𝕂, A.charpoly.eval z = (z • (1 : Matrix (Fin n) (Fin n) 𝕂) - A).det) ∧
    A.charpoly = Polynomial.X ^ n +
      ∑ i ∈ Finset.range n, Polynomial.C (A.charpoly.coeff i) * Polynomial.X ^ i ∧
    Polynomial.aeval A A.charpoly = 0 ∧
    A ^ n + ∑ i ∈ Finset.range n, A.charpoly.coeff i • A ^ i = 0 :=
  LinearSystems.cayley_hamilton A

/-- `l06:ex:cayleycheck` (a) `A = [1 1; 0 1]`: `χ_A = (λ - 1)² = λ² - 2λ + 1`,
`A² - 2A + I = 0`. (b) The companion matrix `[0 1 0; 0 0 1; 6 -11 6]`:
`χ_A = λ³ - 6λ² + 11λ - 6 = (λ - 1)(λ - 2)(λ - 3)`, `A³ = 6A² - 11A + 6I`, with the displayed
`A²`, `A³`; the first row of `6A² - 11A + 6I` is `(6, -11, 6)`, the first row of `A³`. -/
theorem cayleycheck_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 6, -11, 6]
    A₁.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 ∧
    A₁.charpoly = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1 ∧
    A₁ ^ 2 = !![1, 2; 0, 1] ∧ (2 : ℝ) • A₁ = !![2, 2; 0, 2] ∧ A₁ ^ 2 - (2 : ℝ) • A₁ + 1 = 0 ∧
    A₂.charpoly = Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 +
      Polynomial.C 11 * Polynomial.X - Polynomial.C 6 ∧
    A₂.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) *
      (Polynomial.X - Polynomial.C 3) ∧
    A₂ ^ 3 = (6 : ℝ) • A₂ ^ 2 - (11 : ℝ) • A₂ + (6 : ℝ) • 1 ∧
    A₂ ^ 2 = !![0, 0, 1; 6, -11, 6; 36, -60, 25] ∧
    A₂ ^ 3 = !![6, -11, 6; 36, -60, 25; 150, -239, 90] ∧
    ((6 : ℝ) • A₂ ^ 2 - (11 : ℝ) • A₂ + (6 : ℝ) • 1 : Matrix (Fin 3) (Fin 3) ℝ) 0 =
      ![6, -11, 6] ∧
    (A₂ ^ 3) 0 = ![6, -11, 6] := by
  intro A₁ A₂
  have hc1 : A₁.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [charpoly_fin_two]; simp [A₁]; ring
  have hc2 : A₂.charpoly = Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 +
      Polynomial.C 11 * Polynomial.X - Polynomial.C 6 := by
    simp [A₂, charpoly, det_fin_three]; ring
  have h1 : A₁ ^ 2 = !![1, 2; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁, sq]
  have h2 : A₂ ^ 2 = !![0, 0, 1; 6, -11, 6; 36, -60, 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, sq, Fin.sum_univ_three, Matrix.mul_apply]
    all_goals norm_num
  have h3 : A₂ ^ 3 = !![6, -11, 6; 36, -60, 25; 150, -239, 90] := by
    rw [pow_succ, h2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Fin.sum_univ_three, Matrix.mul_apply]
    all_goals norm_num
  have h4 : (6 : ℝ) • A₂ ^ 2 - (11 : ℝ) • A₂ + (6 : ℝ) • 1 =
      !![6, -11, 6; 36, -60, 25; 150, -239, 90] := by
    rw [h2]; ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
    all_goals norm_num
  refine ⟨hc1, by rw [hc1]; simp [Polynomial.C_ofNat]; ring, h1, ?_, ?_, hc2,
    by rw [hc2]; simp [Polynomial.C_ofNat]; ring,
    by rw [h3, h4], h2, h3, by rw [h4]; ext j; fin_cases j <;> rfl,
    by rw [h3]; ext j; fin_cases j <;> rfl⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]
  · rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]

/-- `l06:cor:powers` `Aᵖ ∈ span{I, A, …, A^{n-1}}` for every `p ≥ 0`; if `A` is invertible,
`A⁻¹ ∈ span{I, …, A^{n-1}}`, `a₀ = (-1)ⁿ det A` and
`A⁻¹ = -(1/a₀)(A^{n-1} + a_{n-1}A^{n-2} + ⋯ + a₁I)`.
DECISION: `aᵢ = χ_A.coeff i`, `a_n = 1`, so the bracket is `∑_{i<n} a_{i+1}Aⁱ`. -/
theorem cayley_powers (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ k : ℕ, A ^ k ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ))) ∧
    (IsUnit A.det →
      A⁻¹ ∈ Submodule.span ℝ (Set.range fun i : Fin n => A ^ (i : ℕ)) ∧
      A.charpoly.coeff 0 = (-1) ^ n * A.det ∧
      A⁻¹ = -(A.charpoly.coeff 0)⁻¹ •
        ∑ i ∈ Finset.range n, A.charpoly.coeff (i + 1) • A ^ i) :=
  LinearSystems.cayley_powers A

/-- `l06:ex:fibonacci` `A = [2 1; 1 1]`: `χ_A = (λ - 2)(λ - 1) - 1 = λ² - 3λ + 1`, `A² = 3A - I`,
`A³ = 3A² - A = 8A - 3I`, `A⁴ = 8A² - 3A = 21A - 8I = [34 21; 21 13]`; the entries are Fibonacci
numbers, `A = F²`; `det A = 1`, `A⁻¹ = -(A - 3I) = 3I - A = [1 -1; -1 2]`,
`A(3I - A) = 3A - A² = I`; every power of `A`, positive or negative, is `β₁A + β₀I`. -/
theorem fibonacci_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    A.charpoly = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) - 1 ∧
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 ∧
    A ^ 2 = (3 : ℝ) • A - 1 ∧ A ^ 3 = (3 : ℝ) • A ^ 2 - A ∧ A ^ 3 = (8 : ℝ) • A - (3 : ℝ) • 1 ∧
    A ^ 4 = (8 : ℝ) • A ^ 2 - (3 : ℝ) • A ∧ A ^ 4 = (21 : ℝ) • A - (8 : ℝ) • 1 ∧
    A ^ 4 = !![34, 21; 21, 13] ∧ A = F ^ 2 ∧
    A ^ 4 = !![(Nat.fib 9 : ℝ), Nat.fib 8; Nat.fib 8, Nat.fib 7] ∧
    A.det = 1 ∧ A⁻¹ = -(A - (3 : ℝ) • 1) ∧ A⁻¹ = (3 : ℝ) • 1 - A ∧ A⁻¹ = !![1, -1; -1, 2] ∧
    A * ((3 : ℝ) • 1 - A) = (3 : ℝ) • A - A ^ 2 ∧ (3 : ℝ) • A - A ^ 2 = 1 ∧
    ∀ k : ℤ, ∃ β₁ β₀ : ℝ, A ^ k = β₁ • A + β₀ • 1 := by
  intro A F
  have hc : A.charpoly = Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
    rw [charpoly_fin_two]; simp [A, Polynomial.C_ofNat]; ring
  have h2 : A ^ 2 = (3 : ℝ) • A - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply]
    all_goals norm_num
  have h3 : A ^ 3 = (3 : ℝ) • A ^ 2 - A := by
    rw [pow_succ, h2, sub_mul, one_mul, smul_mul_assoc, ← sq, h2]
  have h3' : A ^ 3 = (8 : ℝ) • A - (3 : ℝ) • 1 := by
    rw [h3, h2]; module
  have h4 : A ^ 4 = (8 : ℝ) • A ^ 2 - (3 : ℝ) • A := by
    rw [pow_succ, h3', sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sq]
  have h4' : A ^ 4 = (21 : ℝ) • A - (8 : ℝ) • 1 := by
    rw [h4, h2]; module
  have h4e : A ^ 4 = !![34, 21; 21, 13] := by
    rw [h4']; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hdet : A.det = 1 := by simp [A, det_fin_two]; norm_num
  have hinv : A⁻¹ = (3 : ℝ) • 1 - A := by
    apply Matrix.inv_eq_right_inv
    rw [mul_sub, mul_smul_comm, mul_one, ← sq, h2]; abel
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  refine ⟨by rw [hc]; simp [Polynomial.C_ofNat]; ring, hc, h2, h3, h3', h4, h4', h4e, ?_, ?_, hdet,
    by rw [hinv]; abel, hinv, ?_, by rw [mul_sub, mul_smul_comm, mul_one, sq],
    by rw [h2]; abel, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, F, sq]
  · rw [h4e]; ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.fib_add_two]
  · rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro k
    induction k using Int.induction_on with
    | zero => exact ⟨0, 1, by simp⟩
    | succ k ih =>
      obtain ⟨b₁, b₀, hb⟩ := ih
      refine ⟨3 * b₁ + b₀, -b₁, ?_⟩
      rw [zpow_add_one hu, hb, add_mul, smul_mul_assoc, smul_mul_assoc, ← sq, h2, one_mul]
      module
    | pred k ih =>
      obtain ⟨b₁, b₀, hb⟩ := ih
      refine ⟨-b₀, b₁ + 3 * b₀, ?_⟩
      rw [zpow_sub_one hu, hb, add_mul, smul_mul_assoc, smul_mul_assoc,
        mul_nonsing_inv _ hu, one_mul, hinv]
      module

/-- `l06:pro:finitesum` If `f(A)` is defined, `f(A) ∈ span{I, A, …, A^{n-1}}`: there are scalars
`α₀, …, α_{n-1}` (depending on `f` and `A`) with `f(A) = ∑ αᵢAⁱ`.
DECISION: `𝕂 = ℝ` or `ℂ` (the book's `A` is real; complex coefficients use `toℂ A`). -/
theorem fun_finite_sum {𝕂 : Type*} [RCLike 𝕂] (c : ℕ → 𝕂) (A : Matrix (Fin n) (Fin n) 𝕂)
    (hA : IsMatFunDefined c A) :
    matFun c A ∈ Submodule.span 𝕂 (Set.range fun i : Fin n => A ^ (i : ℕ)) ∧
    ∃ α : Fin n → 𝕂, matFun c A = ∑ i, α i • A ^ (i : ℕ) :=
  LinearSystems.fun_finite_sum c A hA

/-! ### 6.8 The spectral interpolating polynomial and spectral mapping -/

/-- `l06:lem:hermite` For distinct `λ₁, …, λ_s`, positive `m₁, …, m_s` with `∑ mᵢ = n`, and any
values `v_{i,l}`, there is a unique polynomial `p` of degree at most `n - 1` with
`p^{(l)}(λᵢ) = v_{i,l}` for `l < mᵢ`.
DECISION: scalars `𝕂 = ℝ` or `ℂ`; "degree at most `n - 1`" is `p.degree < n`. -/
theorem hermite {𝕂 : Type*} [RCLike 𝕂] {s : ℕ} (lam : Fin s → 𝕂)
    (hlam : Function.Injective lam) (mult : Fin s → ℕ) (hm : ∀ i, 0 < mult i)
    (hn : ∑ i, mult i = n) (v : (i : Fin s) → Fin (mult i) → 𝕂) :
    ∃! q : Polynomial 𝕂, q.degree < n ∧
      ∀ i (l : Fin (mult i)), (Polynomial.derivative^[l] q).eval (lam i) = v i l :=
  LinearSystems.hermite lam hlam mult hm hn v

/-- `l06:thm:interp` For real `A` with distinct eigenvalues `λᵢ` of algebraic multiplicities `mᵢ`
and `r > |λᵢ|`, the unique `p` of degree at most `n - 1` with `p^{(l)}(λᵢ) = f^{(l)}(λᵢ)`
(`l < mᵢ`) gives `f(A) = p(A) = α_{n-1}A^{n-1} + ⋯ + α₀I`.
DECISION: `f(A)` is `matFun c (toℂ A)` (for real coefficients this is `toℂ` of the real `f(A)`,
`matFun_real_complex`); the theorem also states that `p` exists uniquely. -/
theorem spectral_interp (A : Matrix (Fin n) (Fin n) ℝ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (toℂ A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    (∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, ∀ l < algMult (toℂ A) (lam i),
      (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) ∧
    ∀ q : Polynomial ℂ, q.degree < n →
      (∀ i, ∀ l < algMult (toℂ A) (lam i),
        (Polynomial.derivative^[l] q).eval (lam i) = iteratedDeriv l (powSeriesFun c) (lam i)) →
      IsMatFunDefined c (toℂ A) ∧ matFun c (toℂ A) = Polynomial.aeval (toℂ A) q ∧
      Polynomial.aeval (toℂ A) q = ∑ i ∈ Finset.range n, q.coeff i • toℂ A ^ i :=
  LinearSystems.spectral_interp A lam hlam hspec c hr

/-- `l06:cor:interpdistinct` With `n` distinct eigenvalues, `f(A) = p(A)` for the unique `p` of
degree at most `n - 1` with `p(λᵢ) = f(λᵢ)`; in Lagrange form `f(A) = ∑ f(λᵢ)Pᵢ`, `Pᵢ = ℓᵢ(A)`,
`ℓᵢ(λ) = ∏_{j≠i} (λ - λⱼ)/(λᵢ - λⱼ)`; `Pᵢ² = Pᵢ`, `PᵢPⱼ = 0` (`i ≠ j`), `∑ Pᵢ = I`,
`∑ λᵢPᵢ = A`.
DECISION: `f` as in `l06:thm:interp` (`r > |λᵢ|`, the radius comes from the theorem); `Pᵢ` defined
without `f`. -/
theorem spectral_interp_distinct (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hspec : Set.range lam = spectrum ℂ (toℂ A))
    (c : ℕ → ℂ) (hr : ∀ i, (‖lam i‖₊ : ENNReal) < powRadius c) :
    let ℓ : Fin n → Polynomial ℂ := fun i => ∏ j ∈ Finset.univ.erase i,
      Polynomial.C (lam i - lam j)⁻¹ * (Polynomial.X - Polynomial.C (lam j))
    let P : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => Polynomial.aeval (toℂ A) (ℓ i)
    (∃! q : Polynomial ℂ, q.degree < n ∧ ∀ i, q.eval (lam i) = powSeriesFun c (lam i)) ∧
    (∀ q : Polynomial ℂ, q.degree < n → (∀ i, q.eval (lam i) = powSeriesFun c (lam i)) →
      IsMatFunDefined c (toℂ A) ∧ matFun c (toℂ A) = Polynomial.aeval (toℂ A) q) ∧
    matFun c (toℂ A) = ∑ i, powSeriesFun c (lam i) • P i ∧
    (∀ i, P i * P i = P i) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i, P i = 1 ∧
    ∑ i, lam i • P i = toℂ A :=
  LinearSystems.spectral_interp_distinct A lam hlam hspec c hr

/-- `l06:ex:interp2` `A = [-3 1; 0 -2]`, `f(λ) = e^{λt}`: `p = α₁λ + α₀` is determined by
`e^{-3t} = -3α₁ + α₀`, `e^{-2t} = -2α₁ + α₀`: `α₁ = e^{-2t} - e^{-3t}`,
`α₀ = e^{-2t} + 2α₁ = 3e^{-2t} - 2e^{-3t}`; `e^{At} = α₁A + α₀I` is the matrix of
`l06:ex:diag2exp`; `P₁ = (A + 2I)/(-3 + 2) = [1 -1; 0 0]`, `P₂ = (A + 3I)/(-2 + 3) = [0 1; 0 1]`,
`e^{At} = e^{-3t}P₁ + e^{-2t}P₂`, `P₁ + P₂ = I`, `P₁P₂ = 0`, `-3P₁ - 2P₂ = A`; the column spaces
of `P₁`, `P₂` are spanned by `(1, 0)`, `(1, 1)`. -/
theorem interp2_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    (∀ t : ℝ,
      let α₁ := Real.exp (-2 * t) - Real.exp (-3 * t)
      let α₀ := 3 * Real.exp (-2 * t) - 2 * Real.exp (-3 * t)
      Real.exp (-3 * t) = -3 * α₁ + α₀ ∧ Real.exp (-2 * t) = -2 * α₁ + α₀ ∧
      (∀ a₁ a₀ : ℝ, Real.exp (-3 * t) = -3 * a₁ + a₀ → Real.exp (-2 * t) = -2 * a₁ + a₀ →
        a₁ = α₁ ∧ a₀ = α₀) ∧
      α₀ = Real.exp (-2 * t) + 2 * α₁ ∧
      expm A t = α₁ • A + α₀ • 1 ∧
      α₁ • A + α₀ • 1 = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
        0, Real.exp (-2 * t)] ∧
      expm A t = Real.exp (-3 * t) • P₁ + Real.exp (-2 * t) • P₂) ∧
    P₁ = (-3 + 2 : ℝ)⁻¹ • (A + (2 : ℝ) • 1) ∧ P₂ = (-2 + 3 : ℝ)⁻¹ • (A + (3 : ℝ) • 1) ∧
    P₁ + P₂ = 1 ∧ P₁ * P₂ = 0 ∧ (-3 : ℝ) • P₁ - (2 : ℝ) • P₂ = A ∧
    LinearMap.range P₁.mulVecLin = Submodule.span ℝ {![1, 0]} ∧
    LinearMap.range P₂.mulVecLin = Submodule.span ℝ {![1, 1]} := by
  intro A P₁ P₂
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α₁ α₀
    have hM : α₁ • A + α₀ • 1 = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
        0, Real.exp (-2 * t)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, α₁, α₀]
      all_goals ring
    refine ⟨by simp only [α₁, α₀]; ring, by simp only [α₁, α₀]; ring,
      fun a₁ a₀ h1 h2 => ⟨?_, ?_⟩, by simp only [α₁, α₀]; ring,
      by rw [hM]; exact ch06e_expm_diag2exp t, hM, ?_⟩
    · simp only [α₁]; linarith
    · simp only [α₀]; linarith
    · rw [ch06e_expm_diag2exp]
      ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, P₂]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P₁]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P₂]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, P₂]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P₁, P₂]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, P₁, P₂]
  · ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y 0 - y 1, ?_⟩
      ext i; fin_cases i <;> simp [P₁, mulVec, dotProduct, Fin.sum_univ_two]; ring
    · rintro ⟨a, rfl⟩
      exact ⟨![a, 0], by ext i; fin_cases i <;> simp [P₁, mulVec, dotProduct, Fin.sum_univ_two]⟩
  · ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y 1, by ext i; fin_cases i <;> simp [P₂, mulVec, dotProduct, Fin.sum_univ_two]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨![0, a], by ext i; fin_cases i <;> simp [P₂, mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- `l06:ex:interprepeated` `A = [-1 1; 0 -1]`, `λ = -1` of algebraic multiplicity `2`,
`f(λ) = e^{λt}`: `f(-1) = e^{-t} = -α₁ + α₀`, `f'(-1) = te^{-t} = α₁` (derivative in `λ`), so
`α₁ = te^{-t}`, `α₀ = e^{-t} + te^{-t}`, and `e^{At} = α₁A + α₀I = [e^{-t} te^{-t}; 0 e^{-t}]`. -/
theorem interprepeated_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 0, -1]
    algMult (toℂ A) (-1) = 2 ∧
    ∀ t : ℝ,
      let α₁ := t * Real.exp (-t)
      let α₀ := Real.exp (-t) + t * Real.exp (-t)
      (fun μ : ℝ => Real.exp (μ * t)) (-1) = Real.exp (-t) ∧
      HasDerivAt (fun μ : ℝ => Real.exp (μ * t)) (t * Real.exp (-t)) (-1) ∧
      (∀ a₁ a₀ : ℝ, Real.exp (-t) = -a₁ + a₀ → t * Real.exp (-t) = a₁ → a₁ = α₁ ∧ a₀ = α₀) ∧
      expm A t = α₁ • A + α₀ • 1 ∧
      α₁ • A + α₀ • 1 = !![Real.exp (-t), t * Real.exp (-t); 0, Real.exp (-t)] := by
  intro A
  refine ⟨?_, fun t => ?_⟩
  · have hc : (toℂ A).charpoly = (Polynomial.X - Polynomial.C (-1)) ^ 2 := by
      rw [charpoly_fin_two]; simp [A, toℂ, trace_fin_two, det_fin_two]; ring
    rw [algMult, hc, Polynomial.rootMultiplicity_X_sub_C_pow]
  · intro α₁ α₀
    have hM : α₁ • A + α₀ • 1 = !![Real.exp (-t), t * Real.exp (-t); 0, Real.exp (-t)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, α₁, α₀]
    refine ⟨by simp, ?_, fun a₁ a₀ h1 h2 => ⟨h2.symm, ?_⟩, ?_, hM⟩
    · have := ((hasDerivAt_id (-1 : ℝ)).mul_const t).exp
      convert this using 1 <;> simp; ring
    · simp only [α₀]; linarith
    · rw [hM, ch06e_expm_jordan2]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- `l06:ex:interpcomplex` `A = [0 1; -1 0]`, eigenvalues `±i`, `f(λ) = e^{λt}`: the conditions
`e^{it} = iα₁ + α₀`, `e^{-it} = -iα₁ + α₀` give `α₀ = (e^{it} + e^{-it})/2 = cos t`,
`α₁ = (e^{it} - e^{-it})/(2i) = sin t`, so `e^{At} = (sin t)A + (cos t)I`. -/
theorem interpcomplex_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    spectrum ℂ (toℂ A) = {Complex.I, -Complex.I} ∧
    ∀ t : ℝ,
      (∀ α₁ α₀ : ℂ, Complex.exp (Complex.I * t) = Complex.I * α₁ + α₀ →
        Complex.exp (-Complex.I * t) = -Complex.I * α₁ + α₀ →
        α₀ = (Complex.exp (Complex.I * t) + Complex.exp (-Complex.I * t)) / 2 ∧
        α₀ = Real.cos t ∧
        α₁ = (Complex.exp (Complex.I * t) - Complex.exp (-Complex.I * t)) / (2 * Complex.I) ∧
        α₁ = Real.sin t) ∧
      expm A t = Real.sin t • A + Real.cos t • 1 := by
  intro A
  refine ⟨ch06e_spectrum_rot, fun t => ⟨fun α₁ α₀ h1 h2 => ?_, ?_⟩⟩
  · have hI : (2 * Complex.I) ≠ 0 := by simp
    have e1 := ch06e_exp_I_mul t
    have e2 := ch06e_exp_neg_I_mul t
    refine ⟨by rw [h1, h2]; ring, ?_, by rw [eq_div_iff hI, h1, h2]; ring, ?_⟩
    · linear_combination (e1 - h1 + e2 - h2) / 2
    · have : α₁ * (2 * Complex.I) = Real.sin t * (2 * Complex.I) := by
        linear_combination e1 - h1 - e2 + h2
      exact mul_right_cancel₀ hI this
  · rw [ch06e_expm_rot, add_comm]

set_option linter.flexible false in
/-- `l06:ex:interp3` `A = [2 1 0; 0 2 0; 1 0 3]`: `χ_A = (λ - 2)²(λ - 3)`; `λ = 2` has `m₁ = 2`,
`A - 2I = [0 1 0; 0 0 0; 1 0 1]` has rank `2`, geometric multiplicity `1`, `A` not
diagonalizable; `λ = 3` has `m₂ = 1`. For `f(λ) = e^{λt}` the conditions `p(2) = f(2)`,
`p'(2) = f'(2)`, `p(3) = f(3)` are the displayed linear equations, with solution
`α₂ = e^{3t} - e^{2t} - te^{2t}`, `α₁ = te^{2t} - 4α₂ = 4e^{2t} + 5te^{2t} - 4e^{3t}`,
`α₀ = e^{2t} - 4α₂ - 2α₁ = 4e^{3t} - 3e^{2t} - 6te^{2t}`; `A² = [4 4 0; 0 4 0; 5 1 9]`;
`e^{At} = α₂A² + α₁A + α₀I` is the displayed matrix, its upper left block is `e^{J₂(2)t}`, and it
is `I` at `t = 0`.
DECISION: "not diagonalizable" over `ℂ` (`¬ IsDiagonalizable (toℂ A)`). -/
theorem interp3_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 1, 0, 3]
    A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 * (Polynomial.X - Polynomial.C 3) ∧
    algMult A 2 = 2 ∧ A - (2 : ℝ) • 1 = !![0, 1, 0; 0, 0, 0; 1, 0, 1] ∧
    (A - (2 : ℝ) • 1).rank = 2 ∧ geoMult A 2 = 1 ∧ ¬ IsDiagonalizable (toℂ A) ∧
    algMult A 3 = 1 ∧ A ^ 2 = !![4, 4, 0; 0, 4, 0; 5, 1, 9] ∧
    expm A 0 = 1 ∧
    ∀ t : ℝ,
      let e₂ := Real.exp (2 * t)
      let e₃ := Real.exp (3 * t)
      let α₂ := e₃ - e₂ - t * e₂
      let α₁ := 4 * e₂ + 5 * t * e₂ - 4 * e₃
      let α₀ := 4 * e₃ - 3 * e₂ - 6 * t * e₂
      HasDerivAt (fun μ : ℝ => Real.exp (μ * t)) (t * e₂) 2 ∧
      4 * α₂ + 2 * α₁ + α₀ = e₂ ∧ 4 * α₂ + α₁ = t * e₂ ∧ 9 * α₂ + 3 * α₁ + α₀ = e₃ ∧
      (∀ a₂ a₁ a₀ : ℝ, 4 * a₂ + 2 * a₁ + a₀ = e₂ → 4 * a₂ + a₁ = t * e₂ →
        9 * a₂ + 3 * a₁ + a₀ = e₃ → a₂ = α₂ ∧ a₁ = α₁ ∧ a₀ = α₀) ∧
      5 * α₂ + α₁ = e₃ - e₂ ∧ α₁ = t * e₂ - 4 * α₂ ∧ α₀ = e₂ - 4 * α₂ - 2 * α₁ ∧
      expm A t = α₂ • A ^ 2 + α₁ • A + α₀ • 1 ∧
      expm A t = !![e₂, t * e₂, 0; 0, e₂, 0; e₃ - e₂, e₃ - e₂ - t * e₂, e₃] ∧
      Matrix.of (fun i j : Fin 2 => expm A t (Fin.castSucc i) (Fin.castSucc j)) =
        expm (jordanBlock 2 2) t := by
  intro A
  have hc : A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 *
      (Polynomial.X - Polynomial.C 3) := by
    trans Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 16 * Polynomial.X - 12
    · simp [A, charpoly, det_fin_three, Polynomial.C_ofNat]; ring
    · simp [Polynomial.C_ofNat]; ring
  have hne : (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 2 * (Polynomial.X - Polynomial.C 3) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow 2 |>.mul (Polynomial.monic_X_sub_C _)).ne_zero
  have hA2 : A - (2 : ℝ) • 1 = !![0, 1, 0; 0, 0, 0; 1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    norm_num
  -- the null space of `A - 2I` is spanned by `(1, 0, -1)`
  have hker : LinearMap.ker (A - (2 : ℝ) • 1).mulVecLin = Submodule.span ℝ {![1, 0, -1]} := by
    rw [hA2]
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp [mulVec, dotProduct, Fin.sum_univ_three] at h0 h2
      refine ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [h0]; linarith
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hgeo : geoMult A 2 = 1 := by
    rw [geoMult, hker, finrank_span_singleton]
    intro h; have := congrFun h 0; simp at this
  -- `M` puts `A` in Jordan form `diag(J₂(2), 3)`
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -1, -1, 1]
  let Mi : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 1, 1, 1]
  let J : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 0, 0, 3]
  have hMMi : M * Mi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_three]
  have hAJ : A = M * J * Mi := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, M, Mi, J, Matrix.mul_apply,
        Fin.sum_univ_three]
      <;> norm_num
  have hJe : ∀ t : ℝ, expm J t = !![Real.exp (2 * t), t * Real.exp (2 * t), 0;
      0, Real.exp (2 * t), 0; 0, 0, Real.exp (3 * t)] := by
    intro t
    have hNsq : (!![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0]) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_three]
    have hcomm : Commute (diagonal ![(2 : ℝ), 2, 3]) !![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
    rw [show J = diagonal ![(2 : ℝ), 2, 3] + !![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J], ch06e_expm_add_of_commute _ _ hcomm,
      ch06e_expm_diagonal, ch06e_expm_of_pow_eq_zero _ 2 hNsq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Finset.sum_range_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf
  have hAe : ∀ t : ℝ, expm A t = !![Real.exp (2 * t), t * Real.exp (2 * t), 0;
      0, Real.exp (2 * t), 0; Real.exp (3 * t) - Real.exp (2 * t),
      Real.exp (3 * t) - Real.exp (2 * t) - t * Real.exp (2 * t), Real.exp (3 * t)] := by
    intro t
    rw [ch06e_expm_conj A M Mi J hMMi hAJ, hJe]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Mi, Matrix.mul_apply, Fin.sum_univ_three] <;>
        ring
  have hAsq : A ^ 2 = !![4, 4, 0; 0, 4, 0; 5, 1, 9] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_three]
      <;> norm_num
  refine ⟨hc, ?_, hA2, ?_, hgeo, ?_, ?_, hAsq, expm_zero A, fun t => ?_⟩
  · rw [algMult, hc, Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_X_sub_C]
    norm_num
  · have h := LinearMap.finrank_range_add_finrank_ker (A - (2 : ℝ) • 1).mulVecLin
    rw [Module.finrank_fin_fun] at h
    have hg : Module.finrank ℝ (LinearMap.ker (A - (2 : ℝ) • 1).mulVecLin) = 1 := hgeo
    rw [Matrix.rank]; omega
  · rintro ⟨P, d, hP, hPd⟩
    set B := toℂ A with hB
    have hBP : B * P = P * diagonal d := by
      rw [hPd, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.mul_one]
    have hroot : ∀ i, (d i - 2) * (d i - 3) = 0 := by
      intro i
      let v : Fin 3 → ℂ := fun r => P r i
      have hv : v ≠ 0 := by
        intro h0
        have : P *ᵥ Pi.single i 1 = 0 := by
          ext r; simpa [v, mulVec_single] using congrFun h0 r
        have := eq_zero_of_mulVec_eq_zero (isUnit_iff_ne_zero.mp hP) this
        simpa using congrFun this i
      have hBv : B *ᵥ v = d i • v := by
        ext r
        have := congrFun (congrFun hBP r) i
        rw [mul_diagonal] at this
        simpa [mulVec, dotProduct, Matrix.mul_apply, v, mul_comm] using this
      have hev : (d i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B) *ᵥ v = 0 := by
        simp [sub_mulVec, hBv, smul_mulVec]
      have hdet := (exists_mulVec_eq_zero_iff (M := d i • (1 : Matrix (Fin 3) (Fin 3) ℂ) - B)).mp
        ⟨v, hv, hev⟩
      rw [det_fin_three] at hdet
      simp [B, toℂ, A] at hdet
      rcases hdet with h | h <;> simp [h]
    have hD : (diagonal d - (2 : ℂ) • 1) * (diagonal d - (3 : ℂ) • 1) = 0 := by
      rw [smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_sub, diagonal_sub,
        diagonal_mul_diagonal, show (fun i => (d i - 2) * (d i - 3)) = 0 from funext hroot]
      exact diagonal_zero
    have hcB : ∀ c : ℂ, (B - c • 1) * P = P * (diagonal d - c • 1) := fun c => by
      rw [Matrix.sub_mul, hBP, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one]
    have h1 : (B - (2 : ℂ) • 1) * (B - (3 : ℂ) • 1) * P = 0 := by
      rw [Matrix.mul_assoc, hcB, ← Matrix.mul_assoc, hcB, Matrix.mul_assoc, hD, Matrix.mul_zero]
    have hzero : (B - (2 : ℂ) • 1) * (B - (3 : ℂ) • 1) = 0 := by
      have := congrArg (· * P⁻¹) h1
      simpa [Matrix.mul_assoc, mul_nonsing_inv P hP] using this
    have := congrFun (congrFun hzero 0) 1
    rw [hB] at this
    simp [toℂ, A, Matrix.mul_apply, Fin.sum_univ_three] at this
    norm_num at this
  · rw [algMult, hc, Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero (by simp; norm_num)]
  · intro e₂ e₃ α₂ α₁ α₀
    have hM : α₂ • A ^ 2 + α₁ • A + α₀ • 1 =
        !![e₂, t * e₂, 0; 0, e₂, 0; e₃ - e₂, e₃ - e₂ - t * e₂, e₃] := by
      rw [hAsq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, α₂, α₁, α₀] <;> ring
    simp only [α₂, α₁, α₀] at hM ⊢
    refine ⟨?_, by ring, by ring, by ring, fun a₂ a₁ a₀ h1 h2 h3 => ⟨?_, ?_, ?_⟩,
      by ring, by ring, by ring, by rw [hM]; exact hAe t, hAe t, ?_⟩
    · have := ((hasDerivAt_id (2 : ℝ)).mul_const t).exp
      convert this using 1 <;> simp [e₂]; ring
    · linarith
    · linarith
    · linarith
    · rw [hAe, show jordanBlock 2 (2 : ℝ) = !![2, 1; 0, 2] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [jordanBlock], ch06e_expm_jordan2]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- `l06:thm:spectralmap` If `A` (real or complex) has eigenvalues `λ₁, …, λₙ` with multiplicity
and `r > |λᵢ|`, the eigenvalues of `f(A)` with multiplicity are `f(λ₁), …, f(λₙ)`:
`χ_{f(A)}(μ) = ∏ (μ - f(λᵢ))`, `σ(f(A)) = f(σ(A))`.
Stated for complex `A`; a real `A` with real coefficients is covered by `matFun_real_complex`
(`f(toℂ A) = toℂ f(A)`). DECISION: the theorem includes that `f(A)` is defined. -/
theorem spectral_mapping (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℂ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    IsMatFunDefined c A ∧
    (matFun c A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (powSeriesFun c (mu i))) ∧
    spectrum ℂ (matFun c A) = powSeriesFun c '' spectrum ℂ A :=
  LinearSystems.spectral_mapping A mu hmu c hr

/-- `l06:cor:spectralmap` (part: (i)–(iii)) (i) the eigenvalues of `Aᵏ` are `λᵢᵏ` for `k ≥ 0`, and
for `k < 0` if `A` is invertible; (ii) those of `e^A` are `e^{λᵢ}`, `e^A` is invertible with
`(e^A)⁻¹ = e^{-A}`; (iii) `det e^A = e^{tr A}` and `tr f(A) = ∑ f(λᵢ)`.
Stated for complex `A`; a real `A` is covered by `matFun_real_complex` and `toℂ`.
DECISION: in (iii) `f` as in `l06:thm:spectralmap` (`r > |λᵢ|`). -/
theorem spectral_mapping_cor (A : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) :
    (∀ k : ℕ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k))) ∧
    (IsUnit A.det →
      ∀ k : ℤ, (A ^ k).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i ^ k))) ∧
    (NormedSpace.exp A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (mu i))) ∧
    IsUnit (NormedSpace.exp A).det ∧ (NormedSpace.exp A)⁻¹ = NormedSpace.exp (-A) ∧
    (NormedSpace.exp A).det = Complex.exp A.trace ∧
    ∀ c : ℕ → ℂ, (∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) →
      (matFun c A).trace = ∑ i, powSeriesFun c (mu i) :=
  LinearSystems.spectral_mapping_cor A mu hmu

/-- `l06:cor:spectralmap` (part: (iv)) For real symmetric `A` and real `f` (`r > |λᵢ|`), `f(A)` is
symmetric, and positive definite iff `f(λᵢ) > 0` for all `i`.
DECISION: the (real) eigenvalues listed with multiplicity, `χ_A = ∏ (X - λᵢ)` over `ℝ`. -/
theorem spectral_mapping_symm (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (mu : Fin n → ℝ)
    (hmu : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (c : ℕ → ℝ)
    (hr : ∀ i, (‖mu i‖₊ : ENNReal) < powRadius c) :
    (matFun c A)ᵀ = matFun c A ∧ ((matFun c A).PosDef ↔ ∀ i, 0 < powSeriesFun c (mu i)) :=
  LinearSystems.spectral_mapping_symm A hA mu hmu c hr

/-- `l06:ex:spectralmap` (part: (a)) `A = [-3 1; 0 -2]`: `e^{At}` has diagonal `e^{-3t}`, `e^{-2t}`,
which are its eigenvalues `e^{λᵢt}`, and `det e^{At} = e^{-5t} = e^{(tr A)t}`. -/
theorem spectralmap_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    ∀ t : ℝ, expm A t 0 0 = Real.exp (-3 * t) ∧ expm A t 1 1 = Real.exp (-2 * t) ∧
      spectrum ℂ (toℂ (expm A t)) = {(Real.exp (-3 * t) : ℂ), (Real.exp (-2 * t) : ℂ)} ∧
      (expm A t).det = Real.exp (-5 * t) ∧ Real.exp (-5 * t) = Real.exp (A.trace * t) := by
  intro A t
  have h := ch06e_expm_diag2exp t
  refine ⟨by rw [h]; simp, by rw [h]; simp, ?_, ?_, ?_⟩
  · rw [h]; exact ch06e_spectrum_fin_two _ _ _ fun μ => by simp [toℂ]
  · rw [h, det_fin_two_of, ← Real.exp_add]; ring_nf
  · simp [A, trace_fin_two]; norm_num

/-- `l06:ex:spectralmap` (part: (b)) `A = [0 1; -1 0]`: `A² = -I` has the double eigenvalue
`-1 = (±i)²`; `e^{At}` has eigenvalues `e^{±it}`, of modulus one. -/
theorem spectralmap_example_b :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    A ^ 2 = -1 ∧
    (toℂ (A ^ 2)).charpoly = (Polynomial.X - Polynomial.C (Complex.I ^ 2)) *
      (Polynomial.X - Polynomial.C ((-Complex.I) ^ 2)) ∧
    Complex.I ^ 2 = -1 ∧ (-Complex.I) ^ 2 = -1 ∧
    ∀ t : ℝ, spectrum ℂ (toℂ (expm A t)) =
        {Complex.exp (Complex.I * t), Complex.exp (-Complex.I * t)} ∧
      norm (Complex.exp (Complex.I * t)) = 1 ∧ norm (Complex.exp (-Complex.I * t)) = 1 := by
  intro A
  have h2 : A ^ 2 = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq]
  refine ⟨h2, ?_, Complex.I_sq, by rw [neg_sq, Complex.I_sq], fun t => ⟨?_, ?_, ?_⟩⟩
  · rw [h2, charpoly_fin_two]
    simp [toℂ, trace_fin_two, det_fin_two, Complex.I_sq]; ring
  · rw [ch06e_expm_rot']
    refine ch06e_spectrum_fin_two _ _ _ fun μ => ?_
    rw [ch06e_exp_I_mul, ch06e_exp_neg_I_mul]
    simp [toℂ, Complex.ofReal_sin, Complex.ofReal_cos]
    linear_combination Complex.sin t ^ 2 * Complex.I_sq
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  · rw [show -Complex.I * t = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

/-- Helper (no book label, l06:ex:spectralmap): for `A = [2 1; 1 2]`,
`e^{At} = ½[e^t + e^{3t}  e^{3t} - e^t; e^{3t} - e^t  e^t + e^{3t}]`. -/
lemma ch06e_expm_sym (t : ℝ) :
    expm !![(2 : ℝ), 1; 1, 2] t = (1 / 2 : ℝ) • !![Real.exp t + Real.exp (3 * t),
      Real.exp (3 * t) - Real.exp t; Real.exp (3 * t) - Real.exp t,
      Real.exp t + Real.exp (3 * t)] := by
  have hd : expm !![(1 : ℝ), 0; 0, 3] t = !![Real.exp t, 0; 0, Real.exp (3 * t)] := by
    rw [show !![(1 : ℝ), 0; 0, 3] = diagonal ![1, 3] by
      ext i j; fin_cases i <;> fin_cases j <;> rfl, ch06e_expm_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [ch06e_expm_conj _ !![1, 1; -1, 1] ((1 / 2 : ℝ) • !![1, -1; 1, 1]) !![1, 0; 0, 3]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num) t, hd]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  all_goals ring

/-- `l06:ex:spectralmap` (part: (c)) `A = [2 1; 1 2]`: `A² = [5 4; 4 5]` has eigenvalues `1`, `9`;
`A^{1/2}` (`l06:ex:sqrt`) has `1`, `√3`; `e^A` has `e`, `e³` and `det e^A = e⁴ = e^{tr A}`. -/
theorem spectralmap_example_c :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let R : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1 + √3, √3 - 1; √3 - 1, 1 + √3]
    A ^ 2 = !![5, 4; 4, 5] ∧ spectrum ℂ (toℂ (A ^ 2)) = {1, 9} ∧
    spectrum ℂ (toℂ R) = {1, (√3 : ℂ)} ∧
    spectrum ℂ (toℂ (expm A 1)) = {(Real.exp 1 : ℂ), (Real.exp 3 : ℂ)} ∧
    (expm A 1).det = Real.exp 4 ∧ Real.exp 4 = Real.exp A.trace := by
  intro A R
  have hA2 : A ^ 2 = !![5, 4; 4, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, sq]
  have he : expm A 1 = (1 / 2 : ℝ) • !![Real.exp 1 + Real.exp 3,
      Real.exp 3 - Real.exp 1; Real.exp 3 - Real.exp 1, Real.exp 1 + Real.exp 3] := by
    simpa using ch06e_expm_sym 1
  refine ⟨hA2, ?_, ch06e_spectrum_sqrt, ?_, ?_, ?_⟩
  · rw [hA2]; exact ch06e_spectrum_fin_two _ _ _ fun μ => by simp [toℂ]; ring
  · rw [he]; exact ch06e_spectrum_fin_two _ _ _ fun μ => by simp [toℂ]; ring
  · rw [he, det_smul, det_fin_two_of, Fintype.card_fin, show (4 : ℝ) = 1 + 3 by norm_num,
      Real.exp_add]
    ring
  · simp [A, trace_fin_two]; norm_num

end LinearSystemsBook.Ch06

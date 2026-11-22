/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 8 (The Response of Time-Varying Linear Systems)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label.

Standing assumptions.
- `l08:standing:26` (§8.1): "`A(t) ∈ ℝ^{n×n}`, `B(t)`, `C(t)`, `D(t)` … for each integer
  `t ≥ t₀`". Although the book's list of results records its scope as the whole chapter, it is the
  setup of the discrete-time section §8.1 (and of the discrete-time half of `l08:thm:response`)
  only: §8.2 opens with "From here on, the coefficient matrices … of a continuous-time system are
  assumed piecewise continuous on the interval of interest". The first is the typing
  `A : ℤ → Matrix …`; the second (not in the book's list of results) is a hypothesis
  `IsPiecewiseContinuousOn I A` (and the same for `B`, `C`, `D`, `u`) of every continuous-time
  statement, on an interval `I` (`I.OrdConnected`) containing the times involved.

Conventions (DICTIONARY.md):
- discrete time is `ℤ`; `Φ(t, τ)` is `dtSTM A t τ`, used for `τ ≤ t`; a solution of
  `x(t+1) = A(t)x(t) + B(t)u(t)` from `t₀` is written out (`∀ t, t₀ ≤ t → x (t + 1) = …`);
- continuous time: coefficients are functions `ℝ → Matrix`; "`x` solves `ẋ = A(t)x (+ B(t)u)` on
  `I`" is `IsLTVSolutionOn I A x` / `IsLTVForcedSolutionOn I A B u x`: continuous on
  `I`, derivative within `I` off a set with finitely many points in every bounded interval (the
  book's "differentiable wherever the coefficients are continuous, continuous at the jumps"); a
  matrix solution of `Ẋ = A(t)X` is `IsLTVMatSolutionOn` (columnwise); uniqueness is equality on
  `I`; forward statements (`t ≥ t₀`) use `I ∩ [t₀, ∞)`;
- `Φ(t, τ)` is `stm A t τ`, defined as the Peano–Baker series `peanoBaker A t τ`; the
  book's definition `X(t)X(τ)⁻¹` is `stm_spec`; `∫_a^b M(s) ds` of a matrix function is
  `matIntegral M a b` (entrywise); `e^M` is `NormedSpace.exp M` (real or complex);
- statements about `∂Φ/∂t`, `∂Φ/∂s`, `d/dt X⁻¹` give the derivative (within `I`) at every point
  where `A` is continuous within `I` (matrix derivatives in the local `linftyOp` norm, as Ch. 7);
- periodic systems: `IsPeriodicLTV A T`, `monodromy A T`; Floquet multipliers are
  `spectrum ℂ (toℂ (monodromy A T))`, a Floquet exponent `ρ` of `μ` satisfies
  `Complex.exp (ρ * T) = μ` (`conv-floquet`); Lyapunov transformations are
  `IsLyapunovTransformation I P` (real or complex entries);
- as approved: eigenvalues `spectrum ℂ (toℂ A)`, lists with repetition through `charpoly`,
  Euclidean lengths as dot products, `≈` to half a unit in the last printed digit.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Real

namespace LinearSystemsBook.Ch08

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 8.1 Time-varying systems in discrete time -/

/-- `l08:def:dtstm` For integers `t ≥ τ` the state transition matrix of `A(·)` is
`Φ(t, τ) = A(t-1)A(t-2)⋯A(τ)` for `t > τ` and `Φ(τ, τ) = I`.
DECISION: integer times (`ℤ`, the standing assumption `l08:standing:26`); `dtSTM` is
the ordered product; the statement writes it as the list `[A(t-1), …, A(τ)]` multiplied left to
right. -/
theorem dtstm_spec (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    (∀ τ, dtSTM A τ τ = 1) ∧
    ∀ t τ : ℤ, τ < t →
      dtSTM A t τ = ((List.range (t - τ).toNat).map fun k : ℕ => A (t - 1 - k)).prod :=
  LinearSystems.dtSTM_eq_prod A

/-- `l08:thm:dtresponse`; `l08:thm:response` (part: discrete time) For every `t ≥ t₀`,
`x(t) = Φ(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} Φ(t, τ+1)B(τ)u(τ)`
and `y(t) = C(t)Φ(t, t₀)x(t₀) + ∑_{τ=t₀}^{t-1} C(t)Φ(t, τ+1)B(τ)u(τ) + D(t)u(t)` (empty sum zero).
The system is linear (`l06:def:linear`), and its response map decomposes into the zero-input part
`x₀ ↦ C(t)Φ(t, t₀)x₀` and a zero-state part linear in `u`.
DECISION: `x` is any solution from `t₀` (`x(t+1) = A(t)x(t) + B(t)u(t)` for `t ≥ t₀`), `y` any
signal with `y = Cx + Du` for `t ≥ t₀`; the response map `S t₀ x₀ u t` is the output formula;
"linear" is the approved `IsLinearResponse ⊤ t₀ (S t₀)` (all inputs: sums are finite). -/
theorem dt_response_ltv (A : ℤ → Matrix (Fin n) (Fin n) ℝ) (B : ℤ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℤ → Matrix (Fin p) (Fin n) ℝ) (D : ℤ → Matrix (Fin p) (Fin m) ℝ) :
    let S : ℤ → (Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℤ → Fin p → ℝ := fun t₀ x₀ u t =>
      C t *ᵥ (dtSTM A t t₀ *ᵥ x₀) +
        (∑ τ ∈ Finset.Ico t₀ t, C t *ᵥ (dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ))) + D t *ᵥ u t
    (∀ (t₀ : ℤ) (u : ℤ → Fin m → ℝ) (x : ℤ → Fin n → ℝ) (y : ℤ → Fin p → ℝ),
      (∀ t, t₀ ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) →
      (∀ t, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) →
      ∀ t, t₀ ≤ t →
        x t = dtSTM A t t₀ *ᵥ x t₀ +
          (∑ τ ∈ Finset.Ico t₀ t, dtSTM A t (τ + 1) *ᵥ (B τ *ᵥ u τ)) ∧
        y t = S t₀ (x t₀) u t) ∧
    (∀ t₀, IsLinearResponse ⊤ t₀ (S t₀)) ∧
    (∀ t₀ x₀ t, S t₀ x₀ 0 t = C t *ᵥ (dtSTM A t t₀ *ᵥ x₀)) ∧
    (∀ t₀ x₀ u t, S t₀ x₀ u t = S t₀ x₀ 0 t + S t₀ 0 u t) ∧
    ∀ t₀ (α₁ α₂ : ℝ) (u₁ u₂ : ℤ → Fin m → ℝ) t,
      S t₀ 0 (α₁ • u₁ + α₂ • u₂) t = α₁ • S t₀ 0 u₁ t + α₂ • S t₀ 0 u₂ t :=
  LinearSystems.dtLTV_response A B C D

/-- `l08:pro:dtstm` For all integers `t ≥ s ≥ r`: (i) `Φ(t, t) = I`; (ii)
`Φ(t, s)Φ(s, r) = Φ(t, r)`;
(iii) `Φ(t+1, s) = A(t)Φ(t, s)`; (iv) `det Φ(t, s) = det A(t-1)⋯det A(s)`; (v) `Φ(t, s)` is
invertible iff every `A(τ)`, `s ≤ τ ≤ t-1`, is; then `Φ(t, s)⁻¹ = A(s)⁻¹A(s+1)⁻¹⋯A(t-1)⁻¹`, and
with `Φ(s, t) := Φ(t, s)⁻¹` the composition rule (ii) holds for all triples of times at which the
matrices are defined.
DECISION: the extended `Φ` of (v) is the local `Φe a b` (`dtSTM A a b` for `b ≤ a`, else
`(dtSTM A b a)⁻¹`), "defined" is `Def a b` (`b ≤ a`, or every `A(τ)`, `a ≤ τ < b`, invertible),
so no junk inverse enters the extended rule. -/
theorem dtstm_props (A : ℤ → Matrix (Fin n) (Fin n) ℝ) :
    let Def : ℤ → ℤ → Prop := fun a b => b ≤ a ∨ ∀ τ, a ≤ τ → τ < b → IsUnit (A τ).det
    let Φe : ℤ → ℤ → Matrix (Fin n) (Fin n) ℝ := fun a b =>
      if b ≤ a then dtSTM A a b else (dtSTM A b a)⁻¹
    (∀ t s r : ℤ, r ≤ s → s ≤ t →
      dtSTM A t t = 1 ∧ dtSTM A t s * dtSTM A s r = dtSTM A t r ∧
      dtSTM A (t + 1) s = A t * dtSTM A t s ∧
      (dtSTM A t s).det = (∏ τ ∈ Finset.Ico s t, (A τ).det) ∧
      (IsUnit (dtSTM A t s).det ↔ ∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det) ∧
      ((∀ τ, s ≤ τ → τ < t → IsUnit (A τ).det) →
        (dtSTM A t s)⁻¹ = ((List.range (t - s).toNat).map fun k : ℕ => (A (s + k))⁻¹).prod)) ∧
    ∀ t s r : ℤ, Def t s → Def s r → Def t r → Φe t s * Φe s r = Φe t r :=
  LinearSystems.dtSTM_props A

/-- `l08:ex:factorial` `x(t+1) = (t+1)x(t)`: `Φ(t, τ) = t(t-1)⋯(τ+1) = t!/τ!` for `t ≥ τ ≥ 0`;
the composition rule reads `(t!/s!)(s!/r!) = t!/r!`; `Φ(2, 0) = 2`, `Φ(3, 1) = 6`, so `Φ` depends
on `t` and `τ` separately, not on `t - τ`. With `x(t+1) = (t+1)x(t) + u(t)`, `x(0) = 1`, `u ≡ 1`:
`x(3) = 3!·1 + ∑_{τ=0}^{2} 3!/(τ+1)! = 6 + 6 + 3 + 1 = 16`, and the recursion gives `x(1) = 2`,
`x(2) = 5`, `x(3) = 16`.
DECISION: scalars are `1 × 1` matrices and vectors in `Fin 1 → ℝ`; `B(t) = 1`. -/
theorem factorial_example :
    let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![(t : ℝ) + 1]
    let B : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 1
    (∀ t τ : ℕ, τ ≤ t →
      dtSTM A t τ = !![∏ k ∈ Finset.Ioc τ t, (k : ℝ)] ∧
      (∏ k ∈ Finset.Ioc τ t, (k : ℝ)) = (t.factorial : ℝ) / τ.factorial) ∧
    (∀ t s r : ℕ, r ≤ s → s ≤ t →
      (t.factorial : ℝ) / s.factorial * ((s.factorial : ℝ) / r.factorial) =
        (t.factorial : ℝ) / r.factorial) ∧
    dtSTM A 2 0 = !![2] ∧ dtSTM A 3 1 = !![6] ∧ (2 : ℤ) - 0 = 3 - 1 ∧ dtSTM A 2 0 ≠ dtSTM A 3 1 ∧
    dtSTM A 3 0 *ᵥ ![1] +
        (∑ τ ∈ Finset.Ico (0 : ℤ) 3, dtSTM A 3 (τ + 1) *ᵥ (B τ *ᵥ ![1])) =
      ![(Nat.factorial 3 : ℝ) * 1 +
        (∑ τ ∈ Finset.range 3, (Nat.factorial 3 : ℝ) / (τ + 1).factorial)] ∧
    (Nat.factorial 3 : ℝ) * 1 + (∑ τ ∈ Finset.range 3, (Nat.factorial 3 : ℝ) / (τ + 1).factorial) =
      6 + 6 + 3 + 1 ∧ (6 + 6 + 3 + 1 : ℝ) = 16 ∧
    ∀ x : ℤ → Fin 1 → ℝ, x 0 = ![1] → (∀ t, 0 ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ ![1]) →
      x 1 = ![2] ∧ x 2 = ![5] ∧ x 3 = ![16] := by
  intro A B
  have hstm : ∀ t τ : ℕ, τ ≤ t → dtSTM A t τ = !![∏ k ∈ Finset.Ioc τ t, (k : ℝ)] := by
    intro t τ h
    induction t, h using Nat.le_induction with
    | base => rw [dtSTM_self]; ext i j; fin_cases i; fin_cases j; simp
    | succ t ht ih =>
      rw [Nat.cast_succ, dtSTM_succ A (by exact_mod_cast ht), ih, Finset.prod_Ioc_succ_top ht]
      ext i j; fin_cases i; fin_cases j; simp [A]; ring
  have hfac : ∀ t τ : ℕ, τ ≤ t →
      (∏ k ∈ Finset.Ioc τ t, (k : ℝ)) * τ.factorial = t.factorial := by
    intro t τ h
    induction t, h using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [Finset.prod_Ioc_succ_top ht, Nat.factorial_succ]
      push_cast
      rw [← ih]; ring
  have hf0 : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k => by exact_mod_cast k.factorial_ne_zero
  have e20 : dtSTM A 2 0 = !![2] := by
    have := hstm 2 0 (by norm_num); push_cast at this; rw [this]; simp [Finset.prod_Ioc_succ_top]
  have e3 : ∀ τ : ℕ, τ ≤ 3 → dtSTM A 3 τ = !![(Nat.factorial 3 : ℝ) / τ.factorial] := by
    intro τ hτ
    have := hstm 3 τ hτ; push_cast at this
    rw [this]; ext i j; fin_cases i; fin_cases j
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    rw [eq_div_iff (hf0 τ), hfac 3 τ hτ]
  have e31 : dtSTM A 3 1 = !![6] := by
    have := e3 1 (by norm_num); push_cast at this; rw [this]; norm_num [Nat.factorial]
  have hx : ∀ x : ℤ → Fin 1 → ℝ, x 0 = ![1] →
      (∀ t, 0 ≤ t → x (t + 1) = A t *ᵥ x t + B t *ᵥ ![1]) →
      x 1 = ![2] ∧ x 2 = ![5] ∧ x 3 = ![16] := by
    intro x h0 hrec
    have h1 : x 1 = ![2] := by
      have := hrec 0 le_rfl; rw [zero_add, h0] at this; rw [this]
      ext i; fin_cases i; simp [A, B]; norm_num
    have h2 : x 2 = ![5] := by
      have := hrec 1 (by norm_num); rw [show (1 : ℤ) + 1 = 2 by norm_num, h1] at this
      rw [this]; ext i; fin_cases i; simp [A, B]; norm_num
    have h3 : x 3 = ![16] := by
      have := hrec 2 (by norm_num); rw [show (2 : ℤ) + 1 = 3 by norm_num, h2] at this
      rw [this]; ext i; fin_cases i; simp [A, B]; norm_num
    exact ⟨h1, h2, h3⟩
  have hIco : Finset.Ico (0 : ℤ) 3 = {0, 1, 2} := by decide
  refine ⟨fun t τ h => ⟨hstm t τ h, by rw [eq_div_iff (hf0 τ), hfac t τ h]⟩,
    fun t s r _ _ => by field_simp, e20, e31, by norm_num, by
      rw [e20, e31]; intro h; have := congrFun (congrFun h 0) 0; norm_num at this, ?_, ?_,
    by norm_num, hx⟩
  · have h30 := e3 0 (by norm_num); have h32 := e3 2 (by norm_num)
    have h33 := e3 3 le_rfl
    push_cast at h30 h32 h33
    rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [h30, e31, h32, h33, B, Finset.sum_range_succ, Nat.factorial]
    ext i; fin_cases i; simp; norm_num
  · norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `l08:ex:merge` `A(t) = [1 1; 0 1]` for `t ≠ 1`, `A(1) = [1 0; 0 0]`:
`Φ(2, 0) = A(1)A(0) = [1 1; 0 0]`, `Φ(3, 0) = A(2)Φ(2, 0) = [1 1; 0 0]`, `det Φ(t, 0) = 0` for every
`t ≥ 2`; `x₀ = (1, 0)` and `x₀' = (0, 1)` both reach `(1, 0)` at time `2`; `Φ(0, 2)` does not
exist; `A(0)A(1) = [1 0; 0 0]` differs from `A(1)A(0)`.
DECISION: "`Φ(0, 2)` does not exist" is: `Φ(2, 0)` has no left inverse. -/
theorem merge_example :
    let A : ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      if t = 1 then !![1, 0; 0, 0] else !![1, 1; 0, 1]
    dtSTM A 2 0 = A 1 * A 0 ∧ A 1 * A 0 = !![1, 1; 0, 0] ∧
    dtSTM A 3 0 = A 2 * dtSTM A 2 0 ∧ A 2 * dtSTM A 2 0 = !![1, 1; 0, 0] ∧
    (∀ t : ℤ, 2 ≤ t → (dtSTM A t 0).det = 0) ∧
    dtSTM A 2 0 *ᵥ ![1, 0] = ![1, 0] ∧ dtSTM A 2 0 *ᵥ ![0, 1] = ![1, 0] ∧
    (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] ∧
    (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M * dtSTM A 2 0 = 1) ∧
    A 0 * A 1 = !![1, 0; 0, 0] ∧ A 0 * A 1 ≠ A 1 * A 0 := by
  intro A
  have hA0 : A 0 = !![1, 1; 0, 1] := by simp [A]
  have hA1 : A 1 = !![1, 0; 0, 0] := by simp [A]
  have hA2 : A 2 = !![1, 1; 0, 1] := by simp [A]
  have h10 : dtSTM A 1 0 = A 0 := by
    have := dtSTM_succ A (t := 0) (τ := 0) le_rfl
    rw [zero_add, dtSTM_self, Matrix.mul_one] at this; exact this
  have h20 : dtSTM A 2 0 = A 1 * A 0 := by
    have := dtSTM_succ A (t := 1) (τ := 0) (by norm_num)
    rw [show (1 : ℤ) + 1 = 2 by norm_num, h10] at this; exact this
  have h30 : dtSTM A 3 0 = A 2 * dtSTM A 2 0 := by
    have := dtSTM_succ A (t := 2) (τ := 0) (by norm_num)
    rw [show (2 : ℤ) + 1 = 3 by norm_num] at this; exact this
  have hP : A 1 * A 0 = !![1, 1; 0, 0] := by
    rw [hA1, hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hP' : A 2 * dtSTM A 2 0 = !![1, 1; 0, 0] := by
    rw [h20, hP, hA2]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hdet : (dtSTM A 2 0).det = 0 := by rw [h20, hP]; simp [det_fin_two]
  have hQ : A 0 * A 1 = !![1, 0; 0, 0] := by
    rw [hA1, hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  refine ⟨h20, hP, h30, hP', fun t ht => ?_, ?_, ?_, ?_, ?_, hQ, ?_⟩
  · rw [← dtSTM_mul A (by norm_num : (0 : ℤ) ≤ 2) t ht, det_mul, hdet, mul_zero]
  · rw [h20, hP]; ext i; fin_cases i <;> simp
  · rw [h20, hP]; ext i; fin_cases i <;> simp
  · intro h; have := congrFun h 0; simp at this
  · rintro ⟨M, hM⟩
    have := congrArg Matrix.det hM
    rw [det_mul, hdet, mul_zero, det_one] at this
    exact zero_ne_one this
  · rw [hQ, hP]; intro h; have := congrFun (congrFun h 0) 1; simp at this

set_option linter.flexible false in
/-- `l08:ex:varsampling` The cart `ẋ = [0 1; 0 0]x + (0, 1)u` sampled at `t₀ < t₁ < ⋯` with a
zero-order hold satisfies `x(t_{k+1}) = A_d(T_k)x(t_k) + B_d(T_k)u(t_k)`, `T_k = t_{k+1} - t_k`,
with `A_d(T) = e^{AT} = [1 T; 0 1]`, `B_d(T) = ∫₀ᵀ e^{As}B ds = (T²/2, T)`, a discrete-time LTV
system in `k`. For `T₀ = 1`, `T₁ = 1/2`, `T₂ = 1/4`:
`Φ(3, 0) = A_d(1/4)A_d(1/2)A_d(1) = [1 7/4; 0 1]
= e^{A(T₀+T₁+T₂)}`; the zero-state response to `u ≡ 1` is
`Φ(3,1)B_d(1) + Φ(3,2)B_d(1/2) + B_d(1/4) = (49/32, 7/4)`, the state of the continuous-time
system at `t₃ = 7/4` under `u ≡ 1` from rest, `(½(7/4)², 7/4)`; the `A_d(T_k)` commute.
DECISION: the hold is `u s = u (t_k)` on `[t_k, t_{k+1})`, `u` piecewise continuous and `x` a
solution on `[t₀, ∞)` (`IsCTSolutionOn`, Ch. 7); the sampled system is the approved
`IsDTSolution` in `k : ℕ`; `T_k = (1/2)^k`; "from rest" is `t₀ = 0`, `x(0) = 0` (`finalState`). -/
theorem varsampling_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Tk : ℤ → ℝ := fun k => (1 / 2 : ℝ) ^ k.toNat
    let Ad : ℤ → Matrix (Fin 2) (Fin 2) ℝ := fun k => expm A (Tk k)
    (∀ (tk : ℕ → ℝ) (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin 2 → ℝ), StrictMono tk →
      (∀ k s, tk k ≤ s → s < tk (k + 1) → u s = u (tk k)) → IsPiecewiseContinuous (tk 0) u →
      IsCTSolutionOn A B (tk 0) u x →
      IsDTSolution (fun k => expm A (tk (k + 1) - tk k))
        (fun k => sampledB A B (tk (k + 1) - tk k)) (fun k => u (tk k)) (fun k => x (tk k))) ∧
    (∀ T : ℝ, expm A T = !![1, T; 0, 1] ∧ sampledB A B T = !![T ^ 2 / 2; T]) ∧
    Tk 0 = 1 ∧ Tk 1 = 1 / 2 ∧ Tk 2 = 1 / 4 ∧
    dtSTM Ad 3 0 = Ad 2 * Ad 1 * Ad 0 ∧ Ad 2 * Ad 1 * Ad 0 = !![1, 7 / 4; 0, 1] ∧
    (!![1, 7 / 4; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = expm A (Tk 0 + Tk 1 + Tk 2) ∧
    dtSTM Ad 3 1 *ᵥ (sampledB A B 1 *ᵥ ![1]) + dtSTM Ad 3 2 *ᵥ (sampledB A B (1 / 2) *ᵥ ![1]) +
        sampledB A B (1 / 4) *ᵥ ![1] = ![49 / 32, 7 / 4] ∧
    finalState A B (7 / 4) 0 (fun _ => ![1]) = ![49 / 32, 7 / 4] ∧
    (![49 / 32, 7 / 4] : Fin 2 → ℝ) = ![1 / 2 * (7 / 4) ^ 2, 7 / 4] ∧
    ∀ T T' : ℝ, Commute (expm A T) (expm A T') := by
  intro A B Tk Ad
  have hAA : A * A = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hE : ∀ s : ℝ, expm A s = !![1, s; 0, 1] := fun s => by
    rw [expm, exp_smul_of_mul_self_eq_zero hAA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hS : ∀ T : ℝ, sampledB A B T = !![T ^ 2 / 2; T] := by
    intro T
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sampledB, hE, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hT0 : Tk 0 = 1 := by simp [Tk]
  have hT1 : Tk 1 = 1 / 2 := by simp [Tk]
  have hT2 : Tk 2 = 1 / 4 := by norm_num [Tk]
  have hAd : ∀ k, Ad k = !![1, Tk k; 0, 1] := fun k => hE _
  have hst30 : dtSTM Ad 3 0 = Ad 2 * Ad 1 * Ad 0 := by
    simp [dtSTM, List.range_succ, mul_assoc]
  have hst31 : dtSTM Ad 3 1 = Ad 2 * Ad 1 := by
    simp [dtSTM, List.range_succ]
  have hst32 : dtSTM Ad 3 2 = Ad 2 := by
    simp [dtSTM]
  have hprod : Ad 2 * Ad 1 * Ad 0 = !![1, 7 / 4; 0, 1] := by
    rw [hAd, hAd, hAd, hT0, hT1, hT2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨fun tk u x hmono hhold hu hx k => ?_, fun T => ⟨hE T, hS T⟩, hT0, hT1, hT2, hst30,
    hprod, ?_, ?_, ?_, by norm_num, fun T T' => ?_⟩
  · have _ := hu
    exact sampled_step A B (t₀ := tk 0) (hmono.monotone (Nat.zero_le k))
      (hmono (Nat.lt_succ_self k)) u x hx (hhold k)
  · rw [hE, hT0, hT1, hT2]; norm_num
  · rw [hst31, hst32, hAd, hAd, hT1, hT2, hS, hS, hS]
    ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · have hint : ∀ τ : ℝ, expm A (7 / 4 - τ) *ᵥ (B *ᵥ ![1]) = ![7 / 4 - τ, 1] := fun τ => by
      rw [hE]; ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [finalState, Matrix.mulVec_zero, zero_add, hint]
    ext i
    rw [intervalIntegral_eval (fun j => by fin_cases j <;> simp; exact
      (by fun_prop : Continuous fun τ : ℝ => 7 / 4 - τ).intervalIntegrable _ _ ) i]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
      norm_num
    · simp
  · change expm A T * expm A T' = expm A T' * expm A T
    rw [hE, hE]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-! ### 8.2 When a closed form exists -/

/-- `l08:thm:commuting` If `A(t)` commutes with `∫_{t₀}^t A(s) ds` for all `t ≥ t₀`, then the
unique solution of `ẋ = A(t)x`, `x(t₀) = x₀`, is `x(t) = e^{∫_{t₀}^t A(s) ds} x₀`, `t ≥ t₀`, and
`Φ(t, t₀) = e^{∫_{t₀}^t A(s) ds}`.
DECISION: `A` piecewise continuous on `[t₀, ∞)` (§8.2 standing assumption); solutions and
uniqueness on `[t₀, ∞)` (`IsLTVSolutionOn`); "the unique solution" is: the formula is a solution
with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`. -/
theorem commuting (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Ici t₀) A)
    (hcomm : ∀ t, t₀ ≤ t → Commute (A t) (matIntegral A t₀ t)) (x₀ : Fin n → ℝ) :
    (IsLTVSolutionOn (Set.Ici t₀) A (fun t => NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) ∧
      NormedSpace.exp (matIntegral A t₀ t₀) *ᵥ x₀ = x₀) ∧
    (∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn (Set.Ici t₀) A x → x t₀ = x₀ →
      ∀ t, t₀ ≤ t → x t = NormedSpace.exp (matIntegral A t₀ t) *ᵥ x₀) ∧
    ∀ t, t₀ ≤ t → stm A t t₀ = NormedSpace.exp (matIntegral A t₀ t) :=
  LinearSystems.stm_eq_exp_of_commute A t₀ hA hcomm x₀

/-- `l08:pro:commutingcases` (part: (i)–(v)) Each of the following implies that `A(t)` commutes
with `∫_{t₀}^t A(s) ds` for all `t`: (i) `A(t) = a(t)I`; (ii) `A(t) = A` constant;
(iii) `A(t) = f(t)A`; (iv) `A(t) = f₁(t)A₁ + f₂(t)A₂` with `A₁A₂ = A₂A₁`, and more generally
`A(t) = ∑ᵢ fᵢ(t)Aᵢ` with pairwise commuting `Aᵢ`; (v) `A(t)A(s) = A(s)A(t)` for all `t, s`.
DECISION: on an interval `I ∋ t₀`, all scalar functions and `A` piecewise continuous on `I`
(§8.2 standing assumption, so the integrals are genuine); "for all `t`" is `t ∈ I`, and in (v)
"for all `t, s`" is `t, s ∈ I`. -/
theorem commuting_cases (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ a : ℝ → ℝ, IsPiecewiseContinuousOn I a → ∀ t ∈ I,
      Commute (a t • (1 : Matrix (Fin n) (Fin n) ℝ))
        (matIntegral (fun s => a s • (1 : Matrix (Fin n) (Fin n) ℝ)) t₀ t)) ∧
    (∀ A₀ : Matrix (Fin n) (Fin n) ℝ, ∀ t ∈ I, Commute A₀ (matIntegral (fun _ => A₀) t₀ t)) ∧
    (∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      Commute (f t • A₀) (matIntegral (fun s => f s • A₀) t₀ t)) ∧
    (∀ (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ), A₁ * A₂ = A₂ * A₁ →
      IsPiecewiseContinuousOn I f₁ → IsPiecewiseContinuousOn I f₂ → ∀ t ∈ I,
      Commute (f₁ t • A₁ + f₂ t • A₂) (matIntegral (fun s => f₁ s • A₁ + f₂ s • A₂) t₀ t)) ∧
    (∀ (k : ℕ) (f : Fin k → ℝ → ℝ) (Ai : Fin k → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, Ai i * Ai j = Ai j * Ai i) → (∀ i, IsPiecewiseContinuousOn I (f i)) → ∀ t ∈ I,
      Commute (∑ i, f i t • Ai i) (matIntegral (fun s => ∑ i, f i s • Ai i) t₀ t)) ∧
    ∀ A : ℝ → Matrix (Fin n) (Fin n) ℝ, IsPiecewiseContinuousOn I A →
      (∀ t ∈ I, ∀ s ∈ I, A t * A s = A s * A t) → ∀ t ∈ I, Commute (A t) (matIntegral A t₀ t) :=
  LinearSystems.commute_matIntegral_cases I hI t₀ ht₀

/-- `l08:pro:commutingcases` (part: formulas) In case (iii), `Φ(t, t₀) = e^{F(t)A}` with
`F(t) = ∫_{t₀}^t f(s) ds`; in case (iv), `Φ(t, t₀) = e^{F₁(t)A₁}e^{F₂(t)A₂}`,
`Fᵢ(t) = ∫_{t₀}^t fᵢ(s) ds`.
DECISION: as part (i)–(v); the formulas are stated for every `t ∈ I` (the book does not restrict
to `t ≥ t₀` here). -/
theorem commuting_cases_formulas (I : Set ℝ) (hI : I.OrdConnected) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ (f : ℝ → ℝ) (A₀ : Matrix (Fin n) (Fin n) ℝ), IsPiecewiseContinuousOn I f → ∀ t ∈ I,
      stm (fun s => f s • A₀) t t₀ = NormedSpace.exp ((∫ s in t₀..t, f s) • A₀)) ∧
    ∀ (f₁ f₂ : ℝ → ℝ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ), A₁ * A₂ = A₂ * A₁ →
      IsPiecewiseContinuousOn I f₁ → IsPiecewiseContinuousOn I f₂ → ∀ t ∈ I,
      stm (fun s => f₁ s • A₁ + f₂ s • A₂) t t₀ =
        NormedSpace.exp ((∫ s in t₀..t, f₁ s) • A₁) *
          NormedSpace.exp ((∫ s in t₀..t, f₂ s) • A₂) :=
  LinearSystems.stm_eq_exp_of_smul I hI t₀ ht₀

/-- `l08:ex:oscillator` `ẋ = ω(t)Sx`, `S = [0 -1; 1 0]`, is case (iii) with `f = ω`, `A = S`; with
`θ(t) = ∫_{t₀}^t ω(s) ds`, `Φ(t, t₀) = e^{θ(t)S} = [cos θ -sin θ; sin θ cos θ]`, whatever the
profile
of `ω`. For `ω(t) = 2t`, `t₀ = 0` it is the rotation by `t²`; from `x₀ = (1, 0)`,
`x(t) = (cos t², sin t²)` and `ẋ = 2t(-sin t², cos t²) = 2tSx`; the trajectory is a circle;
`det Φ = 1`
for all `t`.
DECISION: `ω` piecewise continuous on `ℝ`; "circle" is `x ⬝ᵥ x = 1`; `det Φ = 1` for every `ω`. -/
theorem oscillator_example :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    (∀ (ω : ℝ → ℝ) (t₀ : ℝ), IsPiecewiseContinuousOn Set.univ ω → ∀ t : ℝ,
      stm (fun s => ω s • S) t t₀ = NormedSpace.exp ((∫ s in t₀..t, ω s) • S) ∧
      NormedSpace.exp ((∫ s in t₀..t, ω s) • S) =
        !![Real.cos (∫ s in t₀..t, ω s), -Real.sin (∫ s in t₀..t, ω s);
          Real.sin (∫ s in t₀..t, ω s), Real.cos (∫ s in t₀..t, ω s)] ∧
      (stm (fun s => ω s • S) t t₀).det = 1) ∧
    (∀ t : ℝ, (∫ s in (0)..t, 2 * s) = t ^ 2) ∧
    (∀ t : ℝ, stm (fun s => (2 * s) • S) t 0 *ᵥ ![1, 0] = ![Real.cos (t ^ 2), Real.sin (t ^ 2)]) ∧
    ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ![Real.cos (s ^ 2), Real.sin (s ^ 2)])
        ((2 * t) • ![-Real.sin (t ^ 2), Real.cos (t ^ 2)]) t ∧
      (2 * t) • ![-Real.sin (t ^ 2), Real.cos (t ^ 2)] =
        (2 * t) • (S *ᵥ ![Real.cos (t ^ 2), Real.sin (t ^ 2)]) ∧
      ![Real.cos (t ^ 2), Real.sin (t ^ 2)] ⬝ᵥ ![Real.cos (t ^ 2), Real.sin (t ^ 2)] = 1 := by
  intro S
  have hU : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have hrot : ∀ θ : ℝ, NormedSpace.exp (θ • S) =
      !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := fun θ => by
    have h := expm_rotation 0 1 θ
    simp only [zero_mul, Real.exp_zero, one_smul, one_mul] at h
    exact h
  have hpart : ∀ (ω : ℝ → ℝ) (t₀ : ℝ), IsPiecewiseContinuousOn Set.univ ω → ∀ t : ℝ,
      stm (fun s => ω s • S) t t₀ = NormedSpace.exp ((∫ s in t₀..t, ω s) • S) ∧
      NormedSpace.exp ((∫ s in t₀..t, ω s) • S) =
        !![Real.cos (∫ s in t₀..t, ω s), -Real.sin (∫ s in t₀..t, ω s);
          Real.sin (∫ s in t₀..t, ω s), Real.cos (∫ s in t₀..t, ω s)] ∧
      (stm (fun s => ω s • S) t t₀).det = 1 := by
    intro ω t₀ hω t
    have h1 := (stm_eq_exp_of_smul Set.univ hU t₀ (Set.mem_univ _)).1 ω S hω t (Set.mem_univ _)
    refine ⟨h1, hrot _, ?_⟩
    rw [h1, hrot, Matrix.det_fin_two_of]
    nlinarith [Real.sin_sq_add_cos_sq (∫ s in t₀..t, ω s)]
  have hint : ∀ t : ℝ, (∫ s in (0)..t, 2 * s) = t ^ 2 := fun t => by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hω : IsPiecewiseContinuousOn Set.univ (fun s : ℝ => 2 * s) :=
    isPiecewiseContinuousOn_of_continuousOn (by fun_prop)
  refine ⟨hpart, hint, fun t => ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · rw [(hpart _ 0 hω t).1, hrot, hint]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · have := ((hasDerivAt_pow 2 t).cos)
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      refine this.congr_deriv ?_
      push_cast; ring
    · have := ((hasDerivAt_pow 2 t).sin)
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      refine this.congr_deriv ?_
      push_cast; ring
  · congr 1
    ext i; fin_cases i <;> simp [S, Matrix.mulVec, dotProduct]
  · simp [dotProduct, Fin.sum_univ_two]
    nlinarith [Real.sin_sq_add_cos_sq (t ^ 2)]

-- The approved statement binds an unused `s` in `∫ s in (0)..t, (-1 : ℝ)`.
set_option linter.unusedVariables false in
/-- `l08:ex:jordanvarying` `A(t) = [-1 2t; 0 -1] = -I + 2tN`, `N = [0 1; 0 0]`: case (iv) with
`A₁ = I`, `A₂ = N` (commuting), `f₁ = -1`, `f₂ = 2t`; from `t₀ = 0`, `F₁ = -t`, `F₂ = t²`, `N² = 0`,
`Φ(t, 0) = e^{-tI}e^{t²N} = e^{-t}(I + t²N) = e^{-t}[1 t²; 0 1]`; check: `d/dt Φ(t, 0) =
e^{-t}[-1 2t-t²; 0 -1]` and `A(t)Φ(t, 0) = e^{-t}[-1 -t²+2t; 0 -1]`. The constant block
`[-1 1; 0 -1]` has `e^{-t}[1 t; 0 1]`. Every solution tends to zero; the peak of `x₁` from
`x₀ = (0, 1)` is `max_t t²e^{-t} = 4e^{-2} ≈ 0.541` at `t = 2`, versus `e^{-1} ≈ 0.368` at `t = 1`
for
the constant block.
DECISION: "peak" is the maximum over `t ≥ 0`; `≈` to half a unit in the last digit. -/
theorem jordanvarying_example :
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![-1, 2 * t; 0, -1]
    (∀ t : ℝ, A t = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * t) • N) ∧
    Commute (1 : Matrix (Fin 2) (Fin 2) ℝ) N ∧ N * N = 0 ∧
    (∀ t : ℝ, (∫ s in (0)..t, (-1 : ℝ)) = -t ∧ (∫ s in (0)..t, 2 * s) = t ^ 2) ∧
    (∀ t : ℝ,
      stm A t 0 = NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        NormedSpace.exp ((t ^ 2) • N) ∧
      NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * NormedSpace.exp ((t ^ 2) • N) =
        Real.exp (-t) • (1 + (t ^ 2) • N) ∧
      Real.exp (-t) • (1 + (t ^ 2) • N) = Real.exp (-t) • !![1, t ^ 2; 0, 1]) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => stm A s 0) (Real.exp (-t) • !![-1, 2 * t - t ^ 2; 0, -1]) t ∧
      A t * stm A t 0 = Real.exp (-t) • !![-1, -t ^ 2 + 2 * t; 0, -1]) ∧
    (∀ t : ℝ, expm !![-1, 1; 0, -1] t = Real.exp (-t) • !![1, t; 0, 1]) ∧
    (∀ x₀ : Fin 2 → ℝ, Tendsto (fun t => stm A t 0 *ᵥ x₀) atTop (𝓝 0)) ∧
    (∀ t : ℝ, (stm A t 0 *ᵥ ![0, 1]) 0 = t ^ 2 * Real.exp (-t)) ∧
    IsMaxOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ici 0) 2 ∧
    (2 : ℝ) ^ 2 * Real.exp (-2) = 4 * Real.exp (-2) ∧ |4 * Real.exp (-2) - 0.541| < 0.0005 ∧
    (∀ t : ℝ, (expm !![-1, 1; 0, -1] t *ᵥ ![0, 1]) 0 = t * Real.exp (-t)) ∧
    IsMaxOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ici 0) 1 ∧
    |Real.exp (-1) - 0.368| < 0.0005 := by
  intro N A
  have hA : ∀ t : ℝ, A t = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * t) • N := by
    intro t; ext i j; fin_cases i <;> fin_cases j <;> simp [A, N]
  have hNN : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hint : ∀ t : ℝ, (∫ s in (0)..t, (-1 : ℝ)) = -t ∧ (∫ s in (0)..t, 2 * s) = t ^ 2 := by
    intro t; constructor
    · simp
    · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hstm1 : ∀ t : ℝ, stm A t 0 = NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      NormedSpace.exp ((t ^ 2) • N) := by
    intro t
    have h := (stm_eq_exp_of_smul Set.univ Set.ordConnected_univ (0 : ℝ) (Set.mem_univ _)).2
      (fun _ => (-1 : ℝ)) (fun s => 2 * s) 1 N (by simp)
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      (isPiecewiseContinuousOn_of_continuousOn (by fun_prop)) t (Set.mem_univ _)
    beta_reduce at h
    rw [(hint t).1, (hint t).2] at h
    rw [show A = fun s => (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * s) • N from funext hA]
    exact h
  have hexp : ∀ t : ℝ, NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      NormedSpace.exp ((t ^ 2) • N) = Real.exp (-t) • (1 + (t ^ 2) • N) := by
    intro t; rw [exp_smul_one_matrix, exp_smul_of_mul_self_eq_zero hNN, smul_one_mul]
  have hmat : ∀ t : ℝ, Real.exp (-t) • (1 + (t ^ 2) • N) = Real.exp (-t) • !![1, t ^ 2; 0, 1] := by
    intro t; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hstm : ∀ t : ℝ, stm A t 0 = Real.exp (-t) • !![1, t ^ 2; 0, 1] := fun t => by
    rw [hstm1, hexp, hmat]
  have hJ : ∀ t : ℝ, expm !![-1, 1; 0, -1] t = Real.exp (-t) • !![1, t; 0, 1] := by
    intro t
    have e : t • (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) =
        (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N]
    rw [expm, e, Matrix.exp_add_of_commute _ _ (((Commute.one_left N).smul_left _).smul_right _),
      exp_smul_one_matrix, exp_smul_of_mul_self_eq_zero hNN, smul_one_mul]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  obtain ⟨e1, e2⟩ : 7.389 < Real.exp 2 ∧ Real.exp 2 < 7.3891 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    rw [e]; constructor <;> nlinarith
  refine ⟨hA, Commute.one_left N, hNN, hint, fun t => ⟨hstm1 t, hexp t, hmat t⟩,
    fun t => ⟨?_, ?_⟩, hJ, fun x₀ => ?_, fun t => ?_, ?_, by norm_num, ?_, fun t => ?_, ?_, ?_⟩
  · have hM : HasDerivAt (fun s : ℝ => (1 : Matrix (Fin 2) (Fin 2) ℝ) + (s ^ 2) • N)
        ((2 * t) • N) t :=
      (((hasDerivAt_pow 2 t).smul_const N).const_add 1).congr_deriv (by norm_num)
    have hf : (fun s => stm A s 0) = fun s => Real.exp (-s) • (1 + (s ^ 2) • N) :=
      funext fun s => by rw [hstm1, hexp]
    rw [hf]
    refine ((hasDerivAt_neg t).exp.smul hM).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
    ring
  · rw [hstm]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [tendsto_pi_nhds]; intro i
    fin_cases i
    · have e : (fun t => (stm A t 0 *ᵥ x₀) 0) =
          fun t => x₀ 0 * Real.exp (-t) + x₀ 1 * (t ^ 2 * Real.exp (-t)) := funext fun t => by
        rw [hstm]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (x₀ 0)).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul (x₀ 1))
    · have e : (fun t => (stm A t 0 *ᵥ x₀) 1) = fun t => x₀ 1 * Real.exp (-t) := funext fun t => by
        rw [hstm]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e]
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (x₀ 1)
  · rw [hstm]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · refine isMaxOn_iff.2 fun t (ht : (0 : ℝ) ≤ t) => ?_
    have h1 := Real.add_one_le_exp (t / 2 - 1)
    have h2 : (t / 2) ^ 2 ≤ Real.exp (t / 2 - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [sq (Real.exp _), ← Real.exp_add, show t / 2 - 1 + (t / 2 - 1) = t - 2 by ring] at h2
    have e3 : Real.exp (-2) = Real.exp (t - 2) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (-t)
    rw [e3]; nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]
  · have hm : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos (-2)
    rw [abs_lt]; constructor <;> nlinarith
  · rw [hJ]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · refine isMaxOn_iff.2 fun t (ht : (0 : ℝ) ≤ t) => ?_
    have h1 := Real.add_one_le_exp (t - 1)
    have e3 : Real.exp (-1) = Real.exp (t - 1) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (-t)
    simp only [one_mul]
    rw [e3]; nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
  · have hm : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos (-1)
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    rw [abs_lt]; constructor <;> nlinarith

set_option linter.flexible false in
/-- `l08:ex:expfails` For `t ≥ 1`, `A(t) = [0 1; 0 1/t]`, `Γ(t) = ∫₁ᵗ A = [0 t-1; 0 log t]`;
`AΓ = [0 log t; 0 (log t)/t]`, `ΓA = [0 (t-1)/t; 0 (log t)/t]`, and `log t ≠ 1 - 1/t` for `t ≠ 1`,
so
the commutation hypothesis fails. The eigenvalues of `Γ(t)` are `0` and `log t`, distinct for
`t > 1`, and `e^{Γ(t)} = [1 (t-1)²/log t; 0 t]`. The true solution: `x₂(t) = t x₂(1)`,
`x₁(t) = x₁(1) + ½(t²-1)x₂(1)`, so `Φ(t, 1) = [1 (t²-1)/2; 0 t]`. At `t = 2`: `3/2` versus
`1/log 2 ≈ 1.443`; at `t = 3`: `4` versus `4/log 3 ≈ 3.641`. The (invertible) `e^{Γ(t)}` does not
satisfy `Ẋ = A(t)X`; the `(1,2)` entry of `A(t)e^{Γ(t)}` is `t`.
DECISION: the interval is `[1, ∞)` (`A` is defined on all of `ℝ`, `1/t` with Lean's `1/0 = 0`, but
only `t ≥ 1` is used); the closed form of `e^Γ` for `t > 1`; "does not satisfy" is: not a matrix
solution on `(1, ∞)`. -/
theorem expfails_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
    let Γ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => matIntegral A 1 t
    (∀ t : ℝ, 1 ≤ t →
      Γ t = !![0, t - 1; 0, Real.log t] ∧
      A t * Γ t = !![0, Real.log t; 0, Real.log t / t] ∧
      Γ t * A t = !![0, (t - 1) / t; 0, Real.log t / t]) ∧
    (∀ t : ℝ, 1 < t → Real.log t ≠ 1 - 1 / t ∧ ¬ Commute (A t) (Γ t)) ∧
    (∀ t : ℝ, 1 < t →
      (Γ t).charpoly = Polynomial.X * (Polynomial.X - Polynomial.C (Real.log t)) ∧
      Real.log t ≠ 0 ∧
      NormedSpace.exp (Γ t) = !![1, (t - 1) ^ 2 / Real.log t; 0, t] ∧
      IsUnit (NormedSpace.exp (Γ t)).det) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn (Set.Ici 1) A x → ∀ t : ℝ, 1 ≤ t →
      x t 1 = t * x 1 1 ∧ x t 0 = x 1 0 + (t ^ 2 - 1) / 2 * x 1 1) ∧
    (∀ t : ℝ, 1 ≤ t → stm A t 1 = !![1, (t ^ 2 - 1) / 2; 0, t]) ∧
    ((2 : ℝ) ^ 2 - 1) / 2 = 3 / 2 ∧ ((2 : ℝ) - 1) ^ 2 / Real.log 2 = 1 / Real.log 2 ∧
    |1 / Real.log 2 - 1.443| < 0.0005 ∧
    ((3 : ℝ) ^ 2 - 1) / 2 = 4 ∧ ((3 : ℝ) - 1) ^ 2 / Real.log 3 = 4 / Real.log 3 ∧
    |4 / Real.log 3 - 3.641| < 0.0005 ∧
    (∀ t : ℝ, 1 < t → (A t * NormedSpace.exp (Γ t)) 0 1 = t) ∧
    ¬ IsLTVMatSolutionOn (Set.Ioi 1) A (fun t => NormedSpace.exp (Γ t)) := by
  intro A Γ
  have hΓ : ∀ t : ℝ, 1 ≤ t → Γ t = !![0, t - 1; 0, Real.log t] := by
    intro t ht
    ext i j; fin_cases i <;> fin_cases j <;> simp [Γ, matIntegral, A]
    rw [integral_inv_of_pos one_pos (by linarith), div_one]
  have hAΓ : ∀ t : ℝ, 1 ≤ t → A t * Γ t = !![0, Real.log t; 0, Real.log t / t] := by
    intro t ht; rw [hΓ t ht]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hΓA : ∀ t : ℝ, 1 ≤ t → Γ t * A t = !![0, (t - 1) / t; 0, Real.log t / t] := by
    intro t ht; rw [hΓ t ht]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hlog : ∀ t : ℝ, 1 < t → Real.log t ≠ 0 := fun t ht => (Real.log_pos ht).ne'
  have hexpΓ : ∀ t : ℝ, 1 < t →
      NormedSpace.exp (Γ t) = !![1, (t - 1) ^ 2 / Real.log t; 0, t] := by
    intro t ht
    rw [hΓ t ht.le, exp_upper_two _ _ (hlog t ht), Real.exp_log (by linarith), sq]
  have hne : ∀ t : ℝ, 1 < t → Real.log t ≠ 1 - 1 / t := by
    intro t ht h
    have hlt : 1 / t < 1 := by rw [div_lt_one (by linarith)]; exact ht
    have h1 := Real.log_lt_sub_one_of_pos (x := 1 / t) (div_pos one_pos (by linarith)) hlt.ne
    rw [one_div, Real.log_inv] at h1
    rw [one_div] at h; linarith
  have hpw : IsPiecewiseContinuousOn (Set.Ici (1 : ℝ)) A := by
    refine isPiecewiseContinuousOn_of_continuousOn
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_)
    fin_cases i <;> fin_cases j <;> simp [A]
    all_goals try exact continuousOn_const
    exact continuousOn_inv₀.mono fun t ht =>
      ne_of_gt (lt_of_lt_of_le (one_pos : (0 : ℝ) < 1) (Set.mem_Ici.1 ht))
  have hst : ∀ τ t : ℝ, 1 ≤ τ → 1 ≤ t →
      stm A t τ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] :=
    fun τ t hτ ht => stm_example_tri hτ ht
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hlog32 : 0.40546 < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.40547 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num) 14
    have e : Real.log (1 - 1 / 3) = -Real.log (3 / 2) := by
      rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    constructor <;> norm_num <;> linarith
  have hl3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have b2lo : 1.4425 < 1 / Real.log 2 := by rw [lt_div_iff₀ hL2]; norm_num at l2' ⊢; linarith
  have b2hi : 1 / Real.log 2 < 1.4435 := by rw [div_lt_iff₀ hL2]; norm_num at l2 ⊢; linarith
  have b3lo : 3.6405 < 4 / Real.log 3 := by
    rw [lt_div_iff₀ hL3, hl3]; norm_num at l2' hlog32 ⊢; linarith [hlog32.2]
  have b3hi : 4 / Real.log 3 < 3.6415 := by
    rw [div_lt_iff₀ hL3, hl3]; norm_num at l2 hlog32 ⊢; linarith [hlog32.1]
  refine ⟨fun t ht => ⟨hΓ t ht, hAΓ t ht, hΓA t ht⟩, fun t ht => ⟨hne t ht, ?_⟩,
    fun t ht => ⟨?_, hlog t ht, hexpΓ t ht, ?_⟩, ?_, fun t ht => ?_, by norm_num, by norm_num,
    ?_, by norm_num, by norm_num, ?_, fun t ht => ?_, ?_⟩
  · intro hc
    have h := congrFun (congrFun hc.eq 0) 1
    rw [hAΓ t ht.le, hΓA t ht.le] at h
    simp at h
    have ht0 : t ≠ 0 := ne_of_gt (by linarith)
    exact hne t ht (by rw [h]; field_simp)
  · rw [hΓ t ht.le, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp; ring
  · rw [hexpΓ t ht, Matrix.det_fin_two_of, isUnit_iff_ne_zero,
      show (1 : ℝ) * t - (t - 1) ^ 2 / Real.log t * 0 = t by ring]
    exact ne_of_gt (by linarith)
  · intro x hx t ht
    have h := ltvSolution_eq_stm_mulVec Set.ordConnected_Ici hpw (Set.mem_Ici.2 le_rfl) hx
      (Set.mem_Ici.2 ht)
    rw [hst 1 t le_rfl ht] at h
    rw [h]
    constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hst 1 t le_rfl ht]; simp
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [hexpΓ t ht]; simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · intro hX
    have h := ltvMatSolution_eq_stm_mul Set.ordConnected_Ioi
      (hpw.mono Set.Ioi_subset_Ici_self) (τ := 2) (by norm_num) hX (t := 3) (by norm_num)
    beta_reduce at h
    rw [hst 2 3 (by norm_num) (by norm_num), hexpΓ 3 (by norm_num), hexpΓ 2 (by norm_num)] at h
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
    have key : 4 / Real.log 3 = 1 / Real.log 2 + 5 / 2 := by
      have := h01; norm_num at this ⊢; linarith
    linarith

/-! ### 8.3 Fundamental matrices -/

/-- `l08:thm:peanobaker` Let `A : [t₀, t₁] → ℝ^{n×n}` be piecewise continuous. For every `X₀` the
problem `Ẋ = A(t)X`, `X(t₀) = X₀` has a solution on `[t₀, t₁]`, namely `X(t) = Π(t, t₀)X₀`, where
`Π(t, t₀) = I + ∫_{t₀}^t A(s₁)ds₁ + ∫_{t₀}^t A(s₁)∫_{t₀}^{s₁} A(s₂)ds₂ds₁ + ⋯` is the Peano–Baker
series, which converges uniformly on `[t₀, t₁]`.
DECISION: the terms are `peanoBakerTerm A t₀ k` (`Π₀ = I`, `Π_{k+1}(t) = ∫_{t₀}^t A(s)Π_k(s) ds`,
the first two stated) and `Π = peanoBaker`; "converges" is `HasSum` at every
`t ∈ [t₀, t₁]` (so the `tsum` is not a junk value) and uniform convergence of the partial sums;
"solution" is `IsLTVMatSolutionOn` (the book's meaning for piecewise continuous `A`). The
backward use stated in the proof is covered by `stm_well_defined`. -/
theorem peano_baker (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t₀ t₁ : ℝ)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) (X₀ : Matrix (Fin n) (Fin n) ℝ) :
    (IsLTVMatSolutionOn (Set.Icc t₀ t₁) A (fun t => peanoBaker A t t₀ * X₀) ∧
      peanoBaker A t₀ t₀ * X₀ = X₀) ∧
    (∀ t, peanoBakerTerm A t₀ 0 t = 1 ∧ peanoBakerTerm A t₀ 1 t = matIntegral A t₀ t) ∧
    (∀ t ∈ Set.Icc t₀ t₁, HasSum (fun k => peanoBakerTerm A t₀ k t) (peanoBaker A t t₀)) ∧
    TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, peanoBakerTerm A t₀ k t)
      (fun t => peanoBaker A t t₀) atTop (Set.Icc t₀ t₁) :=
  LinearSystems.peanoBaker_converges A t₀ t₁ hA X₀

/-- `l08:ex:peanobaker` (a) `ẋ = tx`, `t₀ = 0`: the `k`-th term is `(t²/2)ᵏ/k!` (first terms `1`,
`t²/2`, `t⁴/8`, `t⁶/48`) and the sum is `e^{t²/2}`, the correct solution. (b) `A(t) = tN`,
`N = [0 1; 0 0]`: `A(s₁)A(s₂) = s₁s₂N² = 0`, every term after the second vanishes and
`Π(t, τ) = I + ∫_τ^t sN ds = [1 ½(t²-τ²); 0 1]`; `A` commutes with its integral, and the answer is
`e^{½(t²-τ²)N}`; it depends on `t` and `τ` separately, not on `t - τ`.
DECISION: scalars are `1 × 1` matrices; "the correct solution" is `d/dt e^{t²/2} = te^{t²/2}`; "not
on `t - τ`" is `Π(1, 0) ≠ Π(2, 1)`. -/
theorem peanobaker_example :
    (let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![t]
     (∀ (k : ℕ) (t : ℝ), peanoBakerTerm A 0 k t = !![(t ^ 2 / 2) ^ k / k.factorial]) ∧
     (∀ t : ℝ, peanoBakerTerm A 0 0 t = !![1] ∧ peanoBakerTerm A 0 1 t = !![t ^ 2 / 2] ∧
       peanoBakerTerm A 0 2 t = !![t ^ 4 / 8] ∧ peanoBakerTerm A 0 3 t = !![t ^ 6 / 48]) ∧
     (∀ t : ℝ, peanoBaker A t 0 = !![Real.exp (t ^ 2 / 2)]) ∧
     ∀ t : ℝ, HasDerivAt (fun s => Real.exp (s ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t) ∧
    (let N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
     let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => t • N
     (∀ s₁ s₂ : ℝ, A s₁ * A s₂ = (s₁ * s₂) • (N * N) ∧ N * N = 0) ∧
     (∀ (k : ℕ) (t τ : ℝ), 2 ≤ k → peanoBakerTerm A τ k t = 0) ∧
     (∀ t τ : ℝ, peanoBaker A t τ = 1 + matIntegral A τ t ∧
       1 + matIntegral A τ t = !![1, (t ^ 2 - τ ^ 2) / 2; 0, 1] ∧
       Commute (A t) (matIntegral A τ t) ∧
       peanoBaker A t τ = NormedSpace.exp (((t ^ 2 - τ ^ 2) / 2) • N)) ∧
     (1 : ℝ) - 0 = 2 - 1 ∧ peanoBaker A 1 0 ≠ peanoBaker A 2 1) := by
  have hU : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  refine ⟨?_, ?_⟩
  · intro A
    have hAc : ContinuousOn A Set.univ := by
      refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      fin_cases i; fin_cases j; simpa [A] using continuous_id'
    have hA := isPiecewiseContinuousOn_of_continuousOn hAc
    have hM : ∀ t, matIntegral A 0 t = !![t ^ 2 / 2] := fun t => by
      ext i j; fin_cases i; fin_cases j; simp [matIntegral, A, integral_id]
    have hcomm : ∀ t ∈ Set.univ, Commute (A t) (matIntegral A 0 t) := fun t _ => by
      rw [hM]; ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, mul_comm]
    have hpow : ∀ (a : ℝ) (k : ℕ), (!![a] : Matrix (Fin 1) (Fin 1) ℝ) ^ k = !![a ^ k] := by
      intro a k
      induction k with
      | zero => ext i j; fin_cases i; fin_cases j; simp
      | succ k ih =>
        rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, pow_succ]
    have hterm : ∀ (k : ℕ) (t : ℝ), peanoBakerTerm A 0 k t = !![(t ^ 2 / 2) ^ k / k.factorial] := by
      intro k t
      rw [peanoBakerTerm_eq_pow_of_commute hU hA (Set.mem_univ 0) hcomm k t (Set.mem_univ t),
        hM, hpow]
      ext i j; fin_cases i; fin_cases j; simp [div_eq_inv_mul]
    refine ⟨hterm, fun t => ⟨?_, ?_, ?_, ?_⟩, fun t => ?_, fun t => ?_⟩
    · rw [hterm]; ext i j; fin_cases i; fin_cases j; simp
    · rw [hterm]; ext i j; fin_cases i; fin_cases j; simp
    · rw [hterm]; ext i j; fin_cases i; fin_cases j; simp; ring
    · rw [hterm]; ext i j; fin_cases i; fin_cases j; simp [Nat.factorial]; ring
    · let L : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun a => !![a],
          map_add' := fun a b => by ext i j; fin_cases i; fin_cases j; simp,
          map_smul' := fun c a => by ext i j; fin_cases i; fin_cases j; simp }
      have hs := L.hasSum (NormedSpace.expSeries_div_hasSum_exp (t ^ 2 / 2))
      rw [← Real.exp_eq_exp_ℝ] at hs
      have e : (fun k => L ((t ^ 2 / 2) ^ k / k.factorial)) = fun k => peanoBakerTerm A 0 k t :=
        funext fun k => by rw [hterm]; rfl
      rw [e] at hs
      exact hs.tsum_eq
    · have h := ((hasDerivAt_pow 2 t).div_const 2).exp
      refine h.congr_deriv ?_
      push_cast; ring
  · intro N A
    have hNN : N * N = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
    have hNk : ∀ k, 2 ≤ k → N ^ k = 0 := fun k hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, sq, hNN, zero_mul]
    have hAc : ContinuousOn A Set.univ := (continuous_id.smul continuous_const).continuousOn
    have hA := isPiecewiseContinuousOn_of_continuousOn hAc
    have hM : ∀ t τ, matIntegral A τ t = ((t ^ 2 - τ ^ 2) / 2) • N := fun t τ => by
      ext i j
      simp only [matIntegral, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_mul_const, integral_id]
    have hcomm : ∀ τ, ∀ t ∈ Set.univ, Commute (A t) (matIntegral A τ t) := fun τ t _ => by
      rw [hM]; exact ((Commute.refl N).smul_left _).smul_right _
    have hterm : ∀ (k : ℕ) (t τ : ℝ), peanoBakerTerm A τ k t =
        ((k.factorial : ℝ)⁻¹) • (((t ^ 2 - τ ^ 2) / 2) • N) ^ k := fun k t τ => by
      rw [peanoBakerTerm_eq_pow_of_commute hU hA (Set.mem_univ τ) (hcomm τ) k t (Set.mem_univ t),
        hM]
    have hzero : ∀ (c : ℝ) (k : ℕ), 2 ≤ k → ((k.factorial : ℝ)⁻¹) • (c • N) ^ k = 0 :=
      fun c k hk => by rw [smul_pow, hNk k hk, smul_zero, smul_zero]
    have hPB : ∀ t τ, peanoBaker A t τ = 1 + ((t ^ 2 - τ ^ 2) / 2) • N := fun t τ => by
      rw [peanoBaker, tsum_eq_sum (s := Finset.range 2) fun k hk => by
        rw [hterm]; exact hzero _ k (by simp at hk; omega)]
      simp [Finset.sum_range_succ, hterm]
    have hexp : ∀ c : ℝ, NormedSpace.exp (c • N) = 1 + c • N := fun c => by
      rw [NormedSpace.exp_eq_tsum ℝ]
      simp only
      rw [tsum_eq_sum (s := Finset.range 2) fun k hk => hzero c k (by simp at hk; omega)]
      simp [Finset.sum_range_succ]
    refine ⟨fun s₁ s₂ => ⟨?_, hNN⟩, fun k t τ hk => by rw [hterm]; exact hzero _ k hk,
      fun t τ => ⟨by rw [hPB, hM], ?_, hcomm τ t (Set.mem_univ t), ?_⟩,
      by norm_num, ?_⟩
    · simp only [A]; rw [smul_mul_smul_comm]
    · rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
    · rw [hPB, hexp]
    · rw [hPB, hPB]
      intro h
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
      norm_num [N] at this

/-- `l08:def:fundamental` A fundamental matrix of `ẋ = A(t)x` is a matrix function `X(t)` with
`Ẋ = A(t)X` that is invertible at one time `t₀`; equivalently, its columns are solutions of
`ẋ = A(t)x` whose initial values `x₁(t₀), …, xₙ(t₀)` are linearly independent.
DECISION: on an interval `I`; `IsFundamentalMatrix I A X`; "at one time" is `∃ t₀ ∈ I`. -/
theorem fundamental_spec (I : Set ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (IsFundamentalMatrix I A X ↔ IsLTVMatSolutionOn I A X ∧ ∃ t₀ ∈ I, (X t₀).det ≠ 0) ∧
    (IsFundamentalMatrix I A X ↔
      (∀ j, IsLTVSolutionOn I A (fun t i => X t i j)) ∧
        ∃ t₀ ∈ I, LinearIndependent ℝ (fun j i => X t₀ i j)) :=
  LinearSystems.isFundamentalMatrix_iff I A X

/-- `l08:lem:jacobi` If `X(t)` is differentiable and `Ẋ = A(t)X`, then
`d/dt det X(t) = tr A(t) det X(t)`.
DECISION: pointwise: at a time `t` where `X` has derivative `A(t)X(t)` (within any set `S`, so
two-sided and one-sided derivatives are both covered), `det X` has derivative
`tr A(t) det X(t)`; matrix derivative in the `linftyOp` norm. -/
theorem jacobi (S : Set ℝ) (t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : HasDerivWithinAt X (A * X t) S t) :
    HasDerivWithinAt (fun s => (X s).det) (A.trace * (X t).det) S t :=
  LinearSystems.hasDerivWithinAt_det S t A X hX

/-- `l08:thm:liouville` If `Ẋ = A(t)X` on an interval containing `t₀`, then
`det X(t) = det X(t₀) exp(∫_{t₀}^t tr A(s) ds)`. In particular, if `det X(t₀) ≠ 0` then
`det X(t) ≠ 0` for every `t` in the interval: a fundamental matrix is invertible at all times.
DECISION: `A` piecewise continuous on the interval `I` (standing assumption; the integral is
genuine); `IsLTVMatSolutionOn I A X`. -/
theorem liouville (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsLTVMatSolutionOn I A X) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    (∀ t ∈ I, (X t).det = (X t₀).det * Real.exp (∫ s in t₀..t, (A s).trace)) ∧
    ((X t₀).det ≠ 0 → ∀ t ∈ I, (X t).det ≠ 0) ∧
    (IsFundamentalMatrix I A X → ∀ t ∈ I, IsUnit (X t).det) :=
  LinearSystems.det_ltvMatSolution_eq I hI A hA X hX t₀ ht₀

/-- `l08:ex:fundamental` For `A(t) = [0 1; 0 1/t]`, the solutions from `x(1) = e₁`, `e₂` stack to
`X(t) = [1 ½(t²-1); 0 t]`, `X(1) = I`; any other choice of independent initial states gives another
fundamental matrix; from `(1, 1)` and `(1, -1)`, `X̃(t) = [1+½(t²-1) 1-½(t²-1); t -t]
= X(t)[1 1; 1 -1]`. Both satisfy `Ẋ = A(t)X`; `det X(t) = t`, `det X̃(t) = -2t`, and Liouville
predicts `exp ∫₁ᵗ tr A = exp ∫₁ᵗ ds/s = t` times the initial determinants `1` and `-2`;
`tr A(t) = 1/t`.
DECISION: the interval is `[1, ∞)`; "any other choice of independent initial states" is
`X(t)C`, `C` invertible (the solution from `x(1) = Ce_j` is `X(t)Ce_j`). -/
theorem fundamental_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
    let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![1, (t ^ 2 - 1) / 2; 0, t]
    let Xt : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      !![1 + (t ^ 2 - 1) / 2, 1 - (t ^ 2 - 1) / 2; t, -t]
    X 1 = 1 ∧ Xt 1 = !![1, 1; 1, -1] ∧ (∀ t : ℝ, Xt t = X t * !![1, 1; 1, -1]) ∧
    IsFundamentalMatrix (Set.Ici 1) A X ∧ IsFundamentalMatrix (Set.Ici 1) A Xt ∧
    (∀ C : Matrix (Fin 2) (Fin 2) ℝ, IsUnit C.det →
      IsFundamentalMatrix (Set.Ici 1) A (fun t => X t * C)) ∧
    ∀ t : ℝ, 1 ≤ t →
      (X t).det = t ∧ (Xt t).det = -2 * t ∧ (A t).trace = 1 / t ∧
      (∫ s in (1)..t, (A s).trace) = (∫ s in (1)..t, 1 / s) ∧
      Real.exp (∫ s in (1)..t, 1 / s) = t ∧ (X 1).det = 1 ∧ (Xt 1).det = -2 ∧
      (X t).det = (X 1).det * Real.exp (∫ s in (1)..t, (A s).trace) ∧
      (Xt t).det = (Xt 1).det * Real.exp (∫ s in (1)..t, (A s).trace) := by
  intro A X Xt
  have hI : (Set.Ici (1 : ℝ)).OrdConnected := Set.ordConnected_Ici
  have hAc : ContinuousOn A (Set.Ici 1) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Ici 1) :=
      continuousOn_inv₀.mono fun s hs => by
        simp only [Set.mem_Ici] at hs
        exact (show (0 : ℝ) < s by linarith).ne'
    fin_cases i <;> fin_cases j
    · simpa [A] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 1))
    · simpa [A] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici 1))
    · simpa [A] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 1))
    · simpa [A] using hinv
  have hA := isPiecewiseContinuousOn_of_continuousOn hAc
  have hXs : ∀ t, 1 ≤ t → X t = stm A t 1 := fun t ht => by
    rw [stm_example_tri le_rfl ht]; simp [X]
  have hXsol : IsLTVMatSolutionOn (Set.Ici 1) A X := fun j =>
    (stm_isLTVMatSolutionOn hI hA (Set.mem_Ici.2 le_rfl) j).congr fun t ht => by
      simp only [hXs t ht]
  have hXt : ∀ t : ℝ, Xt t = X t * !![1, 1; 1, -1] := fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Xt, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hX1 : X 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hdetC : IsUnit (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.det_fin_two_of]; norm_num
  have hfund : ∀ C : Matrix (Fin 2) (Fin 2) ℝ, IsUnit C.det →
      IsFundamentalMatrix (Set.Ici 1) A (fun t => X t * C) := fun C hCd =>
    ⟨hXsol.mul C, 1, Set.mem_Ici.2 le_rfl, by
      simp only [hX1, Matrix.one_mul]; exact hCd⟩
  refine ⟨hX1, ?_, hXt, ?_, ?_, hfund, fun t ht => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Xt]
  · simpa [Matrix.mul_one] using hfund 1 (by simp)
  · have := hfund _ hdetC
    simpa only [← hXt] using this
  · have ht0 : t ≠ 0 := by linarith
    have hdX : ∀ s, (X s).det = s := fun s => by simp [X, Matrix.det_fin_two_of]
    have hdXt : ∀ s, (Xt s).det = -2 * s := fun s => by
      simp [Xt, Matrix.det_fin_two_of]; ring
    have htr : ∀ s, (A s).trace = 1 / s := fun s => by
      simp [A, Matrix.trace_fin_two]
    have hint : (∫ s in (1)..t, (A s).trace) = (∫ s in (1)..t, 1 / s) :=
      intervalIntegral.integral_congr fun s _ => htr s
    have hexp : Real.exp (∫ s in (1)..t, 1 / s) = t := by
      rw [integral_one_div_of_pos one_pos (by linarith), div_one, Real.exp_log (by linarith)]
    refine ⟨hdX t, hdXt t, htr t, hint, hexp, by rw [hdX], by rw [hdXt]; ring, ?_, ?_⟩
    · rw [hint, hexp, hdX, hdX, one_mul]
    · rw [hint, hexp, hdXt, hdXt]; ring

/-- `l08:pro:fmalgebra` (part: (i)) Let `X` be a fundamental matrix. For every constant invertible
`C`, `X(t)C` is a fundamental matrix, and every fundamental matrix `X̃` is of this form:
`X̃(t) = X(t)C` with `C = X(t₀)⁻¹X̃(t₀)`.
DECISION: on an interval `I` with `A` piecewise continuous; the formula holds for every `t₀ ∈ I`
(the definition's "one time" is existential, and both are invertible everywhere by
`l08:thm:liouville`). -/
theorem fm_algebra_mul (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsFundamentalMatrix I A X) :
    (∀ C : Matrix (Fin n) (Fin n) ℝ, IsUnit C.det → IsFundamentalMatrix I A (fun t => X t * C)) ∧
    ∀ Xt : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A Xt →
      ∀ t₀ ∈ I, ∀ t ∈ I, Xt t = X t * ((X t₀)⁻¹ * Xt t₀) :=
  LinearSystems.isFundamentalMatrix_mul I hI A hA X hX

/-- `l08:pro:fmalgebra` (part: (ii)) Every solution of `ẋ = A(t)x` is `x(t) = X(t)c` for a constant
`c ∈ ℝⁿ`, and conversely.
DECISION: solutions on the interval `I` (`IsLTVSolutionOn`). -/
theorem fm_algebra_solutions (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : IsFundamentalMatrix I A X) :
    (∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → ∃ c : Fin n → ℝ, ∀ t ∈ I, x t = X t *ᵥ c) ∧
    ∀ c : Fin n → ℝ, IsLTVSolutionOn I A (fun t => X t *ᵥ c) :=
  LinearSystems.ltvSolution_eq_fundamental_mulVec I hI A hA X hX

/-- `l08:pro:fmalgebra` (part: (iii)) `X(t)⁻¹` is differentiable and `d/dt X(t)⁻¹ = -X(t)⁻¹A(t)`.
DECISION: "differentiable" in the book's convention for piecewise continuous `A`: `X⁻¹` is
continuous on `I`, with derivative `-X(t)⁻¹A(t)` (within `I`) at every `t` where `A` is continuous
within `I`. -/
theorem fm_algebra_inv (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hX : IsFundamentalMatrix I A X) :
    ContinuousOn (fun t => (X t)⁻¹) I ∧
    ∀ t ∈ I, ContinuousWithinAt A I t →
      HasDerivWithinAt (fun s => (X s)⁻¹) (-((X t)⁻¹ * A t)) I t :=
  LinearSystems.hasDerivWithinAt_fundamental_inv I hI A hA X hX

/-! ### 8.4 The state transition matrix -/

/-- `l08:def:stm` For any fundamental matrix `X(t)` of `ẋ = A(t)x`, the state transition matrix is
`Φ(t, τ) = X(t)X(τ)⁻¹`, `t, τ` in the interval.
DECISION: `Φ` is `stm A t τ` (defined as the Peano–Baker series); the book's definition
is stated as a theorem: on an interval `I` with `A` piecewise continuous, a fundamental matrix
exists (`I` nonempty), every fundamental matrix is invertible at `τ` (so `⁻¹` is genuine) and
`stm A t τ = X(t)X(τ)⁻¹` for all `t, τ ∈ I`. -/
theorem stm_spec (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    (I.Nonempty → ∃ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X) ∧
    ∀ X : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X → ∀ t ∈ I, ∀ τ ∈ I,
      IsUnit (X τ).det ∧ stm A t τ = X t * (X τ)⁻¹ :=
  LinearSystems.stm_eq_mul_inv I hI A hA

/-- `l08:pro:welldefined` `Φ(t, τ)` does not depend on the fundamental matrix used to compute it.
It is the unique matrix function with `∂Φ(t, τ)/∂t = A(t)Φ(t, τ)`, `Φ(τ, τ) = I`, and
`Φ(t, τ) = Π(t, τ)` (the Peano–Baker series).
DECISION: on an interval `I`; "∂/∂t" in the solution sense (`IsLTVMatSolutionOn`), uniqueness is
equality on `I`; `Φ = Π` is definitional for `stm`, so it is stated with the convergence of the
series for all `t, τ ∈ I` (both orders of `t`, `τ`, the backward use of the proof of
`l08:thm:peanobaker`). -/
theorem stm_well_defined (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    (∀ X X' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsFundamentalMatrix I A X →
      IsFundamentalMatrix I A X' → ∀ t ∈ I, ∀ τ ∈ I, X t * (X τ)⁻¹ = X' t * (X' τ)⁻¹) ∧
    (∀ τ ∈ I, (IsLTVMatSolutionOn I A (fun t => stm A t τ) ∧ stm A τ τ = 1) ∧
      ∀ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, IsLTVMatSolutionOn I A Y → Y τ = 1 →
        ∀ t ∈ I, Y t = stm A t τ) ∧
    ∀ t ∈ I, ∀ τ ∈ I,
      stm A t τ = peanoBaker A t τ ∧ HasSum (fun k => peanoBakerTerm A τ k t) (stm A t τ) :=
  LinearSystems.stm_unique I hI A hA

/-- `l08:thm:zi` Let `A(·)` be piecewise continuous on an interval containing `t₀`. For every
`x₀`, `ẋ = A(t)x`, `x(t₀) = x₀`, has the unique solution `x(t) = Φ(t, t₀)x₀` on the whole interval.
DECISION: solutions are `IsLTVSolutionOn I A`; "unique" is: the formula is a solution with value
`x₀` at `t₀`, and every solution equals it on `I`. -/
theorem zero_input_ltv (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    (IsLTVSolutionOn I A (fun t => stm A t t₀ *ᵥ x₀) ∧ stm A t₀ t₀ *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn I A x → x t₀ = x₀ → ∀ t ∈ I, x t = stm A t t₀ *ᵥ x₀ :=
  LinearSystems.ltv_zero_input I hI A hA t₀ ht₀ x₀

/-- `l08:thm:stmprops` For all `t, s, r` in the interval: (i) `Φ(t, t) = I`;
(ii) `Φ(t, s)Φ(s, r) = Φ(t, r)`; (iii) `Φ(t, s)` is invertible with `Φ(t, s)⁻¹ = Φ(s, t)`;
(iv) `∂Φ(t, s)/∂t = A(t)Φ(t, s)`; (v) `∂Φ(t, s)/∂s = -Φ(t, s)A(s)`;
(vi) `det Φ(t, s) = exp(∫_s^t tr A(σ) dσ)`.
DECISION: `A` piecewise continuous on the interval `I`; (iv) and (v) in the book's sense for such
`A`: `t ↦ Φ(t, s)` solves `Ẋ = A(t)X` on `I` and `s ↦ Φ(t, s)` is continuous on `I`, and the
derivatives hold (within `I`) at every point where `A` is continuous within `I` (the book's
one-sided-derivative convention of §8.6);
matrix derivatives in the `linftyOp` norm. -/
theorem stm_props_ltv (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : IsPiecewiseContinuousOn I A) :
    ∀ t ∈ I, ∀ s ∈ I, ∀ r ∈ I,
      stm A t t = 1 ∧ stm A t s * stm A s r = stm A t r ∧
      IsUnit (stm A t s).det ∧ (stm A t s)⁻¹ = stm A s t ∧
      (IsLTVMatSolutionOn I A (fun t' => stm A t' s) ∧
        (ContinuousWithinAt A I t →
          HasDerivWithinAt (fun t' => stm A t' s) (A t * stm A t s) I t)) ∧
      (ContinuousOn (fun s' => stm A t s') I ∧
        (ContinuousWithinAt A I s →
          HasDerivWithinAt (fun s' => stm A t s') (-(stm A t s * A s)) I s)) ∧
      (stm A t s).det = Real.exp (∫ σ in s..t, (A σ).trace) :=
  LinearSystems.ltv_stm_props I hI A hA

/-- `l08:ex:stmtriangular` From `X(t) = [1 ½(t²-1); 0 t]`: `Φ(t, τ) = X(t)X(τ)⁻¹
= [1 ½(t²-1); 0 t][1 -(τ²-1)/(2τ); 0 1/τ] = [1 (t²-τ²)/(2τ); 0 t/τ]` for `t, τ ≥ 1`. Composition,
`(1,2)` entry: `(s²-r²)/(2r) + (t²-s²)/(2s)·(s/r) = (t²-r²)/(2r)`; inverse by exchanging `t`, `τ`,
`Φ(τ, t) = [1 (τ²-t²)/(2t); 0 τ/t]`, `Φ(t, τ)Φ(τ, t) = I`; `det Φ(t, τ) = t/τ = exp ∫_τ^t dσ/σ`.
From
`x(1) = (0, 1)` the state at `2` is `(3/2, 2)`, and `Φ(1, 2)(3/2, 2) = (0, 1)`.
`Φ(3, 2) = [1 5/4; 0 3/2]` and `Φ(2, 1) = [1 3/2; 0 2]` differ although both advance by one unit.
DECISION: `A(t) = [0 1; 0 1/t]` on `[1, ∞)`; the composition identity for `t, s, r ≥ 1`. -/
theorem stmtriangular_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
    let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![1, (t ^ 2 - 1) / 2; 0, t]
    (∀ t τ : ℝ, 1 ≤ t → 1 ≤ τ →
      stm A t τ = X t * (X τ)⁻¹ ∧ (X τ)⁻¹ = !![1, -((τ ^ 2 - 1) / (2 * τ)); 0, 1 / τ] ∧
      X t * (X τ)⁻¹ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] ∧
      stm A τ t = !![1, (τ ^ 2 - t ^ 2) / (2 * t); 0, τ / t] ∧ stm A t τ * stm A τ t = 1 ∧
      (stm A t τ).det = t / τ ∧ t / τ = Real.exp (∫ σ in τ..t, 1 / σ)) ∧
    (∀ t s r : ℝ, 1 ≤ t → 1 ≤ s → 1 ≤ r →
      (s ^ 2 - r ^ 2) / (2 * r) + (t ^ 2 - s ^ 2) / (2 * s) * (s / r) =
        (t ^ 2 - r ^ 2) / (2 * r)) ∧
    stm A 2 1 *ᵥ ![0, 1] = ![3 / 2, 2] ∧ stm A 1 2 *ᵥ ![3 / 2, 2] = ![0, 1] ∧
    stm A 3 2 = !![1, 5 / 4; 0, 3 / 2] ∧ stm A 2 1 = !![1, 3 / 2; 0, 2] ∧
    stm A 3 2 ≠ stm A 2 1 ∧ (3 : ℝ) - 2 = 2 - 1 := by
  intro A X
  have hS : ∀ t τ : ℝ, 1 ≤ t → 1 ≤ τ →
      stm A t τ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] := fun t τ ht hτ =>
    stm_example_tri hτ ht
  have hXinv : ∀ τ : ℝ, 1 ≤ τ → (X τ)⁻¹ = !![1, -((τ ^ 2 - 1) / (2 * τ)); 0, 1 / τ] := by
    intro τ hτ
    have hτ0 : τ ≠ 0 := by linarith
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
  have hprod : ∀ t τ : ℝ, 1 ≤ τ →
      X t * (X τ)⁻¹ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] := by
    intro t τ hτ
    have hτ0 : τ ≠ 0 := by linarith
    rw [hXinv τ hτ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
  refine ⟨fun t τ ht hτ => ?_, fun t s r ht hs hr => ?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · have hτ0 : τ ≠ 0 := by linarith
    have ht0 : t ≠ 0 := by linarith
    refine ⟨by rw [hS t τ ht hτ, hprod t τ hτ], hXinv τ hτ, hprod t τ hτ, hS τ t hτ ht, ?_, ?_, ?_⟩
    · rw [hS t τ ht hτ, hS τ t hτ ht]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
    · rw [hS t τ ht hτ, Matrix.det_fin_two_of]; ring
    · rw [integral_one_div_of_pos (by linarith) (by linarith), Real.exp_log (by positivity)]
  · have hr0 : r ≠ 0 := by linarith
    have hs0 : s ≠ 0 := by linarith
    field_simp; ring
  · rw [hS 2 1 (by norm_num) le_rfl]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct];
      norm_num
  · rw [hS 1 2 le_rfl (by norm_num)]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct];
      norm_num
  · rw [hS 3 2 (by norm_num) (by norm_num)]; norm_num
  · rw [hS 2 1 (by norm_num) le_rfl]; norm_num
  · rw [hS 3 2 (by norm_num) (by norm_num), hS 2 1 (by norm_num) le_rfl]
    intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    norm_num at this

/-! ### 8.5 The response to inputs -/

/-- `l08:thm:forced` The unique solution of `ẋ = A(t)x + B(t)u`, `x(t₀) = x₀`, is
`x(t) = Φ(t, t₀)x₀ + ∫_{t₀}^t Φ(t, τ)B(τ)u(τ) dτ`, `t ≥ t₀`.
DECISION: `A`, `B`, `u` piecewise continuous on an interval `I ∋ t₀` (§8.5 standing assumption,
so the integrand is integrable); solutions are `IsLTVForcedSolutionOn` on `I ∩ [t₀, ∞)`; "unique"
is: the formula is a solution with value `x₀` at `t₀`, and every solution equals it for `t ≥ t₀`
in `I`. -/
theorem variation_of_constants_ltv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hu : IsPiecewiseContinuousOn I u) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (x₀ : Fin n → ℝ) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      stm A t t₀ *ᵥ x₀ + ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ u τ)
    (IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x → x t₀ = x₀ →
      ∀ t ∈ I, t₀ ≤ t → x t = xf t :=
  LinearSystems.ltv_variation_of_constants I hI A B u hA hB hu t₀ ht₀ x₀

/-- `l08:thm:response` (part: continuous time) For `t ≥ t₀` the output of
`ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u` is
`y(t) = C(t)Φ(t, t₀)x(t₀) + ∫_{t₀}^t C(t)Φ(t, τ)B(τ)u(τ) dτ + D(t)u(t)`; the system is linear and
its response map decomposes into the zero-input response `x₀ ↦ C(t)Φ(t, t₀)x₀` and a zero-state
response linear in `u`.
DECISION: `A`, `B`, `C`, `D`, `u` piecewise continuous on `I ∋ t₀`; `x` any solution on
`I ∩ [t₀, ∞)`, `y` any signal with `y = Cx + Du` there; the response map `S x₀ u t` is the output
formula; "linear" is superposition over piecewise continuous inputs (written out: `Admissible`-type
classes and `IsLinearResponse ⊤` would put non-integrable inputs, with junk integrals, in scope). -/
theorem response_ltv (I : Set ℝ) (hI : I.OrdConnected) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (D : ℝ → Matrix (Fin p) (Fin m) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (hB : IsPiecewiseContinuousOn I B) (hC : IsPiecewiseContinuousOn I C)
    (hD : IsPiecewiseContinuousOn I D) (t₀ : ℝ) (ht₀ : t₀ ∈ I) :
    let S : (Fin n → ℝ) → (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun x₀ u t =>
      C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
        D t *ᵥ u t
    (∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsPiecewiseContinuousOn I u → IsLTVForcedSolutionOn (I ∩ Set.Ici t₀) A B u x →
      (∀ t ∈ I, t₀ ≤ t → y t = C t *ᵥ x t + D t *ᵥ u t) → ∀ t ∈ I, t₀ ≤ t → y t = S (x t₀) u t) ∧
    (∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ) (u₁ u₂ : ℝ → Fin m → ℝ),
      IsPiecewiseContinuousOn I u₁ → IsPiecewiseContinuousOn I u₂ → ∀ t ∈ I, t₀ ≤ t →
      S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t) ∧
    (∀ (x₀ : Fin n → ℝ) (t : ℝ), S x₀ 0 t = C t *ᵥ (stm A t t₀ *ᵥ x₀)) ∧
    ∀ (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuousOn I u → ∀ t ∈ I, t₀ ≤ t →
      S x₀ u t = S x₀ 0 t + S 0 u t :=
  LinearSystems.ltv_response I hI A B C D hA hB hC hD t₀ ht₀

/-- `l08:thm:response` (part: in general neither is time-invariant) Neither the continuous-time
nor the discrete-time LTV system is time-invariant in general: `Φ(t + T, t₀ + T) ≠ Φ(t, t₀)`,
with instances `l08:ex:factorial` and `l08:ex:stmtriangular`.
DECISION: "time-invariant" is the approved `IsTimeInvariant` (`l06:def:ti`) of the zero-input
response map (`C = I`, `D = 0`, no input, `X₀ = univ`, `U = {0}`), refuted on the two instances;
the continuous-time `A(t) = [0 1; 0 1/t]` is used on `[1, ∞)` only (the refutation is at
`t₀ = 1`, `T = 1`). The discrete-time output formula and
linearity are `dt_response_ltv`. -/
theorem response_ltv_not_time_invariant :
    (let A : ℤ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![(t : ℝ) + 1]
     let S : ℤ → (Fin 1 → ℝ) → (ℤ → Fin 0 → ℝ) → ℤ → Fin 1 → ℝ := fun t₀ x₀ _ t =>
       dtSTM A t t₀ *ᵥ x₀
     dtSTM A (2 + 1) (0 + 1) ≠ dtSTM A 2 0 ∧ ¬ IsTimeInvariant Set.univ {0} S) ∧
    (let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
     let S : ℝ → (Fin 2 → ℝ) → (ℝ → Fin 0 → ℝ) → ℝ → Fin 2 → ℝ := fun t₀ x₀ _ t =>
       stm A t t₀ *ᵥ x₀
     stm A (2 + 1) (1 + 1) ≠ stm A 2 1 ∧ ¬ IsTimeInvariant Set.univ {0} S) :=
  LinearSystems.ltv_response_not_timeInvariant

/-- `l08:ex:average` `ẋ = -x/(1+t) + u/(1+t)`, `y = x`, `x(0) = x₀`: `A(t) = -1/(1+t)`,
`B(t) = 1/(1+t)`; `Φ(t, τ) = exp(-∫_τ^t ds/(1+s)) = (1+τ)/(1+t)`, and
`x(t) = x₀/(1+t) + ∫₀ᵗ (1+τ)/(1+t)·1/(1+τ) u(τ) dτ = (x₀ + ∫₀ᵗ u)/(1+t)`. For `u ≡ 1`, `x₀ = 3`:
`x(t) = (3+t)/(1+t)`, `x(1) = 2`, `x(3) = 3/2`; `ẋ = -2/(1+t)²` and
`(u - x)/(1+t) = (1 - (3+t)/(1+t))/(1+t) = -2/(1+t)²`. The zero-input response `x₀/(1+t)` decays
only like `1/t`, not exponentially.
DECISION: times `t, τ ≥ 0`; `u` piecewise continuous on `[0, ∞)`; scalars `1 × 1`; "decays like
`1/t`" is `x₀/(1+t) → 0` with `t·x₀/(1+t) → x₀`, "not exponentially" is
`e^{λt}|x₀/(1+t)| → ∞` for every `λ > 0`, `x₀ ≠ 0`. -/
theorem average_example :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![-(1 / (1 + t))]
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![1 / (1 + t)]
    (∀ t τ : ℝ, 0 ≤ t → 0 ≤ τ →
      stm A t τ = !![Real.exp (-(∫ s in τ..t, 1 / (1 + s)))] ∧
      Real.exp (-(∫ s in τ..t, 1 / (1 + s))) = (1 + τ) / (1 + t)) ∧
    (∀ (x₀ : ℝ) (u : ℝ → Fin 1 → ℝ), IsPiecewiseContinuousOn (Set.Ici 0) u → ∀ t : ℝ, 0 ≤ t →
      stm A t 0 *ᵥ ![x₀] + (∫ τ in (0)..t, stm A t τ *ᵥ (B τ *ᵥ u τ)) =
        ![x₀ / (1 + t)] + (∫ τ in (0)..t, ![(1 + τ) / (1 + t) * (1 / (1 + τ)) * u τ 0]) ∧
      ![x₀ / (1 + t)] + (∫ τ in (0)..t, ![(1 + τ) / (1 + t) * (1 / (1 + τ)) * u τ 0]) =
        ![(x₀ + (∫ τ in (0)..t, u τ 0)) / (1 + t)]) ∧
    (∀ t : ℝ, 0 ≤ t →
      stm A t 0 *ᵥ ![3] + (∫ τ in (0)..t, stm A t τ *ᵥ (B τ *ᵥ ![1])) = ![(3 + t) / (1 + t)]) ∧
    ((3 : ℝ) + 1) / (1 + 1) = 2 ∧ ((3 : ℝ) + 3) / (1 + 3) = 3 / 2 ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => (3 + s) / (1 + s)) (-2 / (1 + t) ^ 2) t ∧
      (1 - (3 + t) / (1 + t)) / (1 + t) = -2 / (1 + t) ^ 2) ∧
    ∀ x₀ : ℝ, Tendsto (fun t => x₀ / (1 + t)) atTop (𝓝 0) ∧
      Tendsto (fun t => t * (x₀ / (1 + t))) atTop (𝓝 x₀) ∧
      (x₀ ≠ 0 → ∀ lam : ℝ, 0 < lam →
        Tendsto (fun t => Real.exp (lam * t) * |x₀ / (1 + t)|) atTop atTop) := by
  intro A B
  have hf : IsPiecewiseContinuousOn (Set.Ici (0 : ℝ)) (fun s : ℝ => -(1 / (1 + s))) :=
    isPiecewiseContinuousOn_of_continuousOn fun s (hs : (0 : ℝ) ≤ s) =>
      ((continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (by change (1 : ℝ) + s ≠ 0; exact ne_of_gt (by linarith))).neg).continuousWithinAt
  have hstm : ∀ t τ : ℝ, 0 ≤ t → 0 ≤ τ → stm A t τ = !![(1 + τ) / (1 + t)] := by
    intro t τ ht hτ
    change stm (fun s => !![-(1 / (1 + s))]) t τ = _
    rw [stm_fin_one (f := fun s => -(1 / (1 + s))) (Set.Ici 0) Set.ordConnected_Ici hf ht hτ,
      intervalIntegral.integral_neg,
      exp_neg_integral_one_div_one_add hτ ht]
  have hpt : ∀ (t : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ t → ∀ τ ∈ Set.uIcc 0 t,
      stm A t τ *ᵥ (B τ *ᵥ u τ) = ![(1 + τ) / (1 + t) * (1 / (1 + τ)) * u τ 0] := by
    intro t u ht τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    rw [hstm t τ ht hτ.1]
    ext i; fin_cases i; simp [B, Matrix.mulVec, dotProduct]; ring
  have hint : ∀ (x₀ t : ℝ) (u : ℝ → Fin 1 → ℝ), 0 ≤ t →
      IsPiecewiseContinuousOn (Set.Ici 0) u →
      ![x₀ / (1 + t)] + (∫ τ in (0)..t, ![(1 + τ) / (1 + t) * (1 / (1 + τ)) * u τ 0]) =
        ![(x₀ + (∫ τ in (0)..t, u τ 0)) / (1 + t)] := by
    intro x₀ t u ht hu
    have h1 : (1 : ℝ) + t ≠ 0 := ne_of_gt (by linarith)
    have hu0 : IntervalIntegrable (fun τ => u τ 0) volume 0 t :=
      (hu.comp (continuous_apply 0)).intervalIntegrable
        (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
    have hg : ContinuousOn (fun τ : ℝ => (1 + τ) / (1 + t) * (1 / (1 + τ))) (Set.uIcc 0 t) := by
      intro τ hτ; rw [Set.uIcc_of_le ht] at hτ
      have h2 : (1 : ℝ) + τ ≠ 0 := ne_of_gt (by linarith [hτ.1])
      exact (((continuousAt_const.add continuousAt_id).div_const _).mul
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) h2)).continuousWithinAt
    have hint' := hu0.continuousOn_mul hg
    have hcongr : (∫ τ in (0)..t, (1 + τ) / (1 + t) * (1 / (1 + τ)) * u τ 0) =
        (1 + t)⁻¹ * ∫ τ in (0)..t, u τ 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ht] at hτ
      have h2 : (1 : ℝ) + τ ≠ 0 := ne_of_gt (by linarith [hτ.1])
      have e : (1 + τ) / (1 + t) * (1 / (1 + τ)) = (1 + t)⁻¹ := by field_simp
      simp only [e]
    ext i; fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero]
    rw [intervalIntegral_eval (fun i => by fin_cases i; simpa using hint') 0]
    simp only [Matrix.cons_val_zero]
    rw [hcongr]; field_simp
  have hfull : ∀ (x₀ : ℝ) (u : ℝ → Fin 1 → ℝ), ∀ t : ℝ, 0 ≤ t →
      stm A t 0 *ᵥ ![x₀] + (∫ τ in (0)..t, stm A t τ *ᵥ (B τ *ᵥ u τ)) =
        ![x₀ / (1 + t)] + (∫ τ in (0)..t, ![(1 + τ) / (1 + t) * (1 / (1 + τ)) * u τ 0]) := by
    intro x₀ u t ht
    rw [hstm t 0 ht le_rfl, intervalIntegral.integral_congr (hpt t u ht)]
    congr 1; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]; ring
  have L1 : ∀ x₀ : ℝ, Tendsto (fun t : ℝ => x₀ / (1 + t)) atTop (𝓝 0) := fun x₀ =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have hu1 : IsPiecewiseContinuousOn (Set.Ici (0 : ℝ)) (fun _ : ℝ => (![1] : Fin 1 → ℝ)) :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  refine ⟨fun t τ ht hτ => ⟨by rw [hstm t τ ht hτ, exp_neg_integral_one_div_one_add hτ ht],
      exp_neg_integral_one_div_one_add hτ ht⟩,
    fun x₀ u hu t ht => ⟨hfull x₀ u t ht, hint x₀ t u ht hu⟩, fun t ht => ?_, by norm_num,
    by norm_num, fun t ht => ⟨?_, ?_⟩, fun x₀ => ⟨L1 x₀, ?_, ?_⟩⟩
  · refine (hfull 3 (fun _ => ![1]) t ht).trans ((hint 3 t _ ht hu1).trans ?_)
    simp
  · have h1 : (1 : ℝ) + t ≠ 0 := ne_of_gt (by linarith)
    exact (((hasDerivAt_id' t).const_add 3).div ((hasDerivAt_id' t).const_add 1) h1).congr_deriv
      (by field_simp; ring)
  · have h1 : (1 : ℝ) + t ≠ 0 := ne_of_gt (by linarith)
    field_simp; ring
  · have e : (fun t : ℝ => t * (x₀ / (1 + t))) =ᶠ[atTop] fun t => x₀ - x₀ / (1 + t) := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h1 : (1 : ℝ) + t ≠ 0 := ne_of_gt (by linarith)
      field_simp; ring
    refine Tendsto.congr' e.symm ?_
    simpa using tendsto_const_nhds.sub (L1 x₀)
  · intro hx lam hlam
    have hc : Tendsto (fun x => |x₀| / 2 * (Real.exp (lam * x) / x ^ (1 : ℝ))) atTop atTop :=
      (tendsto_exp_mul_div_rpow_atTop 1 lam hlam).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hc
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [Real.rpow_one, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + t)]
    calc |x₀| / 2 * (Real.exp (lam * t) / t) = Real.exp (lam * t) * |x₀| / (2 * t) := by ring
      _ ≤ Real.exp (lam * t) * |x₀| / (1 + t) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = Real.exp (lam * t) * (|x₀| / (1 + t)) := by ring

/-- `l08:ex:forcedtriangular` `A(t) = [0 1; 0 1/t]`, `B = (0, 1)`, `u ≡ 1`, `x(1) = 0`:
`Φ(t, τ)B(τ) = ((t²-τ²)/(2τ), t/τ)`, `x(t) = ∫₁ᵗ (t²/(2τ) - τ/2, t/τ) dτ
= (t² log t/2 - (t²-1)/4, t log t)`; check: `ẋ₂ = log t + 1 = x₂/t + 1`, `ẋ₁ = t log t = x₂`. At
`t = 2`: `(2 log 2 - 3/4, 2 log 2) ≈ (0.636, 1.386)`. Starting the input at `τ = 2` instead, the
state
one unit later is `(9/2 log(3/2) - 5/4, 3 log(3/2)) ≈ (0.575, 1.216)`, not the state above.
DECISION: `x t₀ t` is the zero-state response from `x(t₀) = 0` (`l08:thm:forced`); times `≥ 1`. -/
theorem forcedtriangular_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => !![0, 1; 0, 1 / t]
    let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ => !![0; 1]
    let x : ℝ → ℝ → Fin 2 → ℝ := fun t₀ t => ∫ τ in t₀..t, stm A t τ *ᵥ (B τ *ᵥ ![1])
    (∀ t τ : ℝ, 1 ≤ t → 1 ≤ τ →
      stm A t τ *ᵥ (B τ *ᵥ ![1]) = ![(t ^ 2 - τ ^ 2) / (2 * τ), t / τ] ∧
      (![(t ^ 2 - τ ^ 2) / (2 * τ), t / τ] : Fin 2 → ℝ) = ![t ^ 2 / (2 * τ) - τ / 2, t / τ]) ∧
    (∀ t : ℝ, 1 ≤ t →
      x 1 t = (∫ τ in (1)..t, ![t ^ 2 / (2 * τ) - τ / 2, t / τ]) ∧
      (∫ τ in (1)..t, ![t ^ 2 / (2 * τ) - τ / 2, t / τ]) =
        ![t ^ 2 * Real.log t / 2 - (t ^ 2 - 1) / 4, t * Real.log t]) ∧
    (∀ t : ℝ, 1 ≤ t →
      HasDerivAt (fun s => s * Real.log s) (Real.log t + 1) t ∧
      t * Real.log t / t + 1 = Real.log t + 1 ∧
      HasDerivAt (fun s => s ^ 2 * Real.log s / 2 - (s ^ 2 - 1) / 4) (t * Real.log t) t) ∧
    x 1 2 = ![2 * Real.log 2 - 3 / 4, 2 * Real.log 2] ∧
    |2 * Real.log 2 - 3 / 4 - 0.636| < 0.0005 ∧ |2 * Real.log 2 - 1.386| < 0.0005 ∧
    x 2 3 = ![9 / 2 * Real.log (3 / 2) - 5 / 4, 3 * Real.log (3 / 2)] ∧
    |9 / 2 * Real.log (3 / 2) - 5 / 4 - 0.575| < 0.0005 ∧
    |3 * Real.log (3 / 2) - 1.216| < 0.0005 ∧ x 2 3 ≠ x 1 2 := by
  intro A B x
  have hS : ∀ t τ : ℝ, 1 ≤ t → 1 ≤ τ →
      stm A t τ = !![1, (t ^ 2 - τ ^ 2) / (2 * τ); 0, t / τ] := fun t τ ht hτ =>
    stm_example_tri hτ ht
  have hv : ∀ t τ : ℝ, 1 ≤ t → 1 ≤ τ →
      stm A t τ *ᵥ (B τ *ᵥ ![1]) = ![(t ^ 2 - τ ^ 2) / (2 * τ), t / τ] := fun t τ ht hτ => by
    rw [hS t τ ht hτ]; ext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]
  have halg : ∀ t τ : ℝ, 1 ≤ τ →
      (![(t ^ 2 - τ ^ 2) / (2 * τ), t / τ] : Fin 2 → ℝ) = ![t ^ 2 / (2 * τ) - τ / 2, t / τ] :=
    fun t τ hτ => by
      have hτ0 : τ ≠ 0 := by linarith
      ext i; fin_cases i <;> simp; field_simp
  have hx : ∀ t₀ t : ℝ, 1 ≤ t₀ → t₀ ≤ t →
      x t₀ t = ∫ τ in t₀..t, ![t ^ 2 / (2 * τ) - τ / 2, t / τ] := fun t₀ t h0 ht =>
    intervalIntegral.integral_congr fun τ hτ => by
      rw [Set.uIcc_of_le ht] at hτ
      rw [hv t τ (by linarith [hτ.2]) (by linarith [hτ.1]), halg t τ (by linarith [hτ.1])]
  have hcomp : ∀ t₀ t : ℝ, 1 ≤ t₀ → t₀ ≤ t →
      (∫ τ in t₀..t, ![t ^ 2 / (2 * τ) - τ / 2, t / τ]) =
        ![t ^ 2 / 2 * Real.log (t / t₀) - (t ^ 2 - t₀ ^ 2) / 4, t * Real.log (t / t₀)] := by
    intro t₀ t h0 ht
    have hpos : ∀ τ ∈ Set.uIcc t₀ t, τ ≠ 0 := fun τ hτ => by
      rw [Set.uIcc_of_le ht] at hτ; linarith [hτ.1]
    have hinv : IntervalIntegrable (fun τ : ℝ => τ⁻¹) volume t₀ t :=
      intervalIntegral.intervalIntegrable_inv (fun τ hτ => hpos τ hτ) continuousOn_id
    have hid : IntervalIntegrable (fun τ : ℝ => τ) volume t₀ t :=
      intervalIntegral.intervalIntegrable_id
    have c0 : IntervalIntegrable (fun τ : ℝ => t ^ 2 / (2 * τ) - τ / 2) volume t₀ t := by
      have := (hinv.const_mul (t ^ 2 / 2)).sub (hid.div_const 2)
      refine this.congr fun τ _ => ?_
      field_simp
    have c1 : IntervalIntegrable (fun τ : ℝ => t / τ) volume t₀ t := by
      exact (hinv.const_mul t).congr fun τ _ => by simp [div_eq_mul_inv]
    have hc : ∀ j, IntervalIntegrable
        (fun τ => (![t ^ 2 / (2 * τ) - τ / 2, t / τ] : Fin 2 → ℝ) j) volume t₀ t := by
      intro j; fin_cases j
      · simpa using c0
      · simpa using c1
    have ha : (0 : ℝ) < t₀ := by linarith
    have hb : (0 : ℝ) < t := by linarith
    ext i
    rw [intervalIntegral_eval hc]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [intervalIntegral.integral_congr (g := fun τ => t ^ 2 / 2 * τ⁻¹ - τ / 2) fun τ hτ => by
          have := hpos τ hτ; simp only; field_simp,
        intervalIntegral.integral_sub (hinv.const_mul _) (hid.div_const 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        integral_inv_of_pos ha hb,
        integral_id]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [intervalIntegral.integral_congr (g := fun τ => t * τ⁻¹) fun τ _ => by
          simp only [div_eq_mul_inv],
        intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]
  have hx12 : x 1 2 = ![2 * Real.log 2 - 3 / 4, 2 * Real.log 2] := by
    rw [hx 1 2 le_rfl (by norm_num), hcomp 1 2 le_rfl (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have hx23 : x 2 3 = ![9 / 2 * Real.log (3 / 2) - 5 / 4, 3 * Real.log (3 / 2)] := by
    rw [hx 2 3 (by norm_num) (by norm_num), hcomp 2 3 (by norm_num) (by norm_num)]
    ext i; fin_cases i <;> norm_num
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hlog32 : 0.40546 < Real.log (3 / 2) ∧ Real.log (3 / 2) < 0.40547 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num) 14
    have e : Real.log (1 - 1 / 3) = -Real.log (3 / 2) := by
      rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv]
    rw [e] at h
    norm_num [Finset.sum_range_succ] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    constructor <;> norm_num <;> linarith
  obtain ⟨l3, l3'⟩ := hlog32
  refine ⟨fun t τ ht hτ => ⟨hv t τ ht hτ, halg t τ hτ⟩,
    fun t ht => ⟨hx 1 t le_rfl ht, by
      rw [hcomp 1 t le_rfl ht, div_one]; ext i; fin_cases i <;> simp; ring⟩,
    fun t ht => ⟨?_, ?_, ?_⟩, hx12, ?_, ?_, hx23, ?_, ?_, ?_⟩
  · have ht0 : t ≠ 0 := by linarith
    refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).congr_deriv ?_
    simp; field_simp
  · have ht0 : t ≠ 0 := by linarith
    field_simp
  · have ht0 : t ≠ 0 := by linarith
    refine ((((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_log ht0)).div_const 2).sub
      (((hasDerivAt_pow 2 t).sub_const 1).div_const 4)).congr_deriv ?_
    field_simp; ring
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith
  · rw [hx23, hx12]
    intro h
    have := congrFun h 1
    simp at this
    linarith

/-! ### 8.6 Changing state variables -/

/-- `l08:pro:cob` Let `P(t)` be differentiable and invertible for every `t`, `z = P(t)x`. If `x`
satisfies `ẋ = A(t)x + B(t)u`, `y = C(t)x + D(t)u`, `x(t₀) = x₀`, then `ż = Â(t)z + B̂(t)u`,
`y = Ĉ(t)z + D̂(t)u`, `z(t₀) = P(t₀)x₀`, with `Â = ṖP⁻¹ + PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`.
Conversely, if `z` satisfies the transformed equations then `x = P⁻¹z` satisfies the original
ones, and `𝒮̂(t₀, P(t₀)x₀, u) = 𝒮(t₀, x₀, u)` for every `t₀`, `x₀`, `u`.
DECISION: on an interval `I` with `A`, `B`, `C`, `D`, `u` piecewise continuous; "differentiable"
in the §8.6 convention: `P` continuous on `I`, with derivative `Ṗ(t) = P'(t)` within `I` off a set
with finitely many points in every bounded interval. DECISION: the added hypothesis `P'`
is piecewise continuous on `I`, so that `Â` is piecewise
continuous and `Φ̂` exists (the book's standing assumption for every coefficient matrix). The
response maps are the output formulas of `l08:thm:response`, compared for `t ≥ t₀` in `I`. -/
theorem change_of_variables_ltv (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (D : ℝ → Matrix (Fin p) (Fin m) ℝ)
    (hA : IsPiecewiseContinuousOn I A) (hB : IsPiecewiseContinuousOn I B)
    (hC : IsPiecewiseContinuousOn I C) (hD : IsPiecewiseContinuousOn I D)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t) (hP'pc : IsPiecewiseContinuousOn I P')
    (t₀ : ℝ) (ht₀ : t₀ ∈ I) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuousOn I u) :
    let Ah : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => P' t * (P t)⁻¹ + P t * A t * (P t)⁻¹
    let Bh : ℝ → Matrix (Fin n) (Fin m) ℝ := fun t => P t * B t
    let Ch : ℝ → Matrix (Fin p) (Fin n) ℝ := fun t => C t * (P t)⁻¹
    let Dh : ℝ → Matrix (Fin p) (Fin m) ℝ := D
    (∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsLTVForcedSolutionOn I A B u x → (∀ t ∈ I, y t = C t *ᵥ x t + D t *ᵥ u t) → x t₀ = x₀ →
      IsLTVForcedSolutionOn I Ah Bh u (fun t => P t *ᵥ x t) ∧
      (∀ t ∈ I, y t = Ch t *ᵥ (P t *ᵥ x t) + Dh t *ᵥ u t) ∧ P t₀ *ᵥ x t₀ = P t₀ *ᵥ x₀) ∧
    (∀ (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ),
      IsLTVForcedSolutionOn I Ah Bh u z → (∀ t ∈ I, y t = Ch t *ᵥ z t + Dh t *ᵥ u t) →
      z t₀ = P t₀ *ᵥ x₀ →
      IsLTVForcedSolutionOn I A B u (fun t => (P t)⁻¹ *ᵥ z t) ∧
      (∀ t ∈ I, y t = C t *ᵥ ((P t)⁻¹ *ᵥ z t) + D t *ᵥ u t) ∧ (P t₀)⁻¹ *ᵥ z t₀ = x₀) ∧
    ∀ (x₀ : Fin n → ℝ), ∀ t ∈ I, t₀ ≤ t →
      Ch t *ᵥ (stm Ah t t₀ *ᵥ (P t₀ *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch t *ᵥ (stm Ah t τ *ᵥ (Bh τ *ᵥ u τ))) + Dh t *ᵥ u t =
        C t *ᵥ (stm A t t₀ *ᵥ x₀) + (∫ τ in t₀..t, C t *ᵥ (stm A t τ *ᵥ (B τ *ᵥ u τ))) +
          D t *ᵥ u t :=
  LinearSystems.ltv_change_of_variables I hI A B C D hA hB hC hD P P' hPc hPinv E hE hP' hP'pc t₀
    ht₀ u hu

/-- `l08:thm:cobstm` With `P` as in `l08:pro:cob`, the transition matrix of `ż = Â(t)z`,
`Â = ṖP⁻¹ + PAP⁻¹`, is `Φ̂(t, t₀) = P(t)Φ(t, t₀)P(t₀)⁻¹`.
DECISION: hypotheses as `change_of_variables_ltv` (including `P'` piecewise continuous); for all
`t, t₀ ∈ I`. -/
theorem stm_change_of_variables (I : Set ℝ) (hI : I.OrdConnected)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : IsPiecewiseContinuousOn I A)
    (P P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P I)
    (hPinv : ∀ t ∈ I, IsUnit (P t).det) (E : Set ℝ) (hE : ∀ a b, (E ∩ Set.Icc a b).Finite)
    (hP' : ∀ t ∈ I, t ∉ E → HasDerivWithinAt P (P' t) I t)
    (hP'pc : IsPiecewiseContinuousOn I P') :
    ∀ t ∈ I, ∀ t₀ ∈ I,
      stm (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) t t₀ = P t * stm A t t₀ * (P t₀)⁻¹ :=
  LinearSystems.stm_change_of_variables I hI A hA P P' hPc hPinv E hE hP' hP'pc

/-- `l08:def:lyapunov` A differentiable matrix function `P(t)` is a Lyapunov transformation on an
interval if `P(t)`, `P(t)⁻¹` and `Ṗ(t)` are all bounded on it.
DECISION: `IsLyapunovTransformation I P` (real or complex
entries; entrywise bounds;
"differentiable" in the §8.6 convention; invertibility on `I` is part of the notion, since
`P(t)⁻¹` must exist). -/
theorem lyapunov_spec (I : Set ℝ) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsLyapunovTransformation I P ↔
      ContinuousOn P I ∧ (∀ t ∈ I, IsUnit (P t).det) ∧
        ∃ (S : Set ℝ) (P' : ℝ → Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
          (∀ a b, (S ∩ Set.Icc a b).Finite) ∧
          ∀ t ∈ I, (∀ i j, ‖P t i j‖ ≤ c ∧ ‖(P t)⁻¹ i j‖ ≤ c) ∧
            (t ∉ S → ∀ i j,
              HasDerivWithinAt (fun s => P s i j) (P' t i j) I t ∧ ‖P' t i j‖ ≤ c) :=
  LinearSystems.isLyapunovTransformation_iff I P

set_option linter.flexible false in
/-- `l08:ex:rotatingframe` For `ẋ = ω(t)Sx`, `θ(t) = ∫₀ᵗ ω`, `P(t) = e^{-θ(t)S}`: `Ṗ = -ω(t)SP`,
`P` commutes with `S`, `Â = ṖP⁻¹ + P(ωS)P⁻¹ = -ωS + ωS = 0`, so `z = P(t)x` is constant;
`P = X⁻¹` with `X = e^{θS}`; rotations have norm `1`, so `P`, `P⁻¹` are bounded, and for bounded `ω`
`P` is a Lyapunov transformation; all solutions are bounded and none tends to zero.
DECISION: `ω` piecewise continuous on `ℝ`; `Ṗ` at continuity points of `ω`; "norm 1" is
`PᵀP = I`; boundedness of solutions as constant `x ⬝ᵥ x` (stated for every `ω`, a fortiori for
bounded `ω`); "none tends to zero" for nonzero solutions. -/
theorem rotatingframe_example (ω : ℝ → ℝ) (hω : IsPiecewiseContinuousOn Set.univ ω) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let θ : ℝ → ℝ := fun t => ∫ s in (0)..t, ω s
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => NormedSpace.exp ((-θ t) • S)
    (∀ t : ℝ, ContinuousAt ω t → HasDerivAt P (-(ω t) • (S * P t)) t) ∧
    (∀ t : ℝ, Commute (P t) S) ∧
    (∀ t : ℝ, (-(ω t) • (S * P t)) * (P t)⁻¹ + P t * (ω t • S) * (P t)⁻¹ = 0) ∧
    (∀ t : ℝ, P t = (stm (fun s => ω s • S) t 0)⁻¹ ∧
      stm (fun s => ω s • S) t 0 = NormedSpace.exp (θ t • S)) ∧
    (∀ t : ℝ, (P t)ᵀ * P t = 1) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn Set.univ (fun s => ω s • S) x →
      (∀ t, P t *ᵥ x t = x 0) ∧ (∀ t, x t ⬝ᵥ x t = x 0 ⬝ᵥ x 0) ∧
      (x 0 ≠ 0 → ¬ Tendsto x atTop (𝓝 0))) ∧
    ((∃ c, ∀ t, |ω t| ≤ c) → IsLyapunovTransformation Set.univ P) := by
  intro S θ P
  have hii : ∀ a b, IntervalIntegrable ω volume a b := fun a b =>
    hω.intervalIntegrable (Set.subset_univ _)
  have hθc : Continuous θ := intervalIntegral.continuous_primitive hii 0
  have hθd : ∀ t, ContinuousAt ω t → HasDerivAt θ (ω t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right (hii 0 t)
      ⟨_, Ioo_mem_nhds (sub_one_lt t) (lt_add_one t),
        (hii (t - 1) (t + 1)).1.aestronglyMeasurable.mono_set Set.Ioo_subset_Ioc_self⟩ ht
  have hrot : ∀ u : ℝ, NormedSpace.exp (u • S) =
      !![Real.cos u, -Real.sin u; Real.sin u, Real.cos u] := by
    intro u
    have h := expm_rotation 0 1 u
    simp only [zero_mul, Real.exp_zero, one_smul, one_mul] at h
    exact h
  have hP : ∀ t, P t = !![Real.cos (θ t), Real.sin (θ t); -Real.sin (θ t), Real.cos (θ t)] := by
    intro t
    change NormedSpace.exp ((-θ t) • S) = _
    rw [hrot]; simp [Real.cos_neg, Real.sin_neg]
  have hX : ∀ t, stm (fun s => ω s • S) t 0 = NormedSpace.exp (θ t • S) := fun t =>
    (stm_eq_exp_of_smul Set.univ Set.ordConnected_univ 0 (Set.mem_univ _)).1 ω S hω t
      (Set.mem_univ _)
  have hPX : ∀ t, P t * NormedSpace.exp (θ t • S) = 1 := by
    intro t
    change NormedSpace.exp ((-θ t) • S) * NormedSpace.exp (θ t • S) = 1
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl S).smul_left _).smul_right _), ← add_smul,
      neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  have hPinv : ∀ t, P t = (NormedSpace.exp (θ t • S))⁻¹ := fun t =>
    (Matrix.inv_eq_left_inv (hPX t)).symm
  have hcomm : ∀ t, Commute (P t) S := fun t => by
    rw [hP t]; change _ * _ = _ * _
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hderiv : ∀ t, ContinuousAt ω t → HasDerivAt P (-(ω t) • (S * P t)) t := by
    intro t ht
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) S (-θ t)).scomp t (hθd t ht).neg
    exact h
  have hpw : IsPiecewiseContinuousOn Set.univ (fun s => ω s • S) :=
    hω.comp (continuous_id.smul continuous_const)
  have hxt : ∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn Set.univ (fun s => ω s • S) x → ∀ t,
      x t = NormedSpace.exp (θ t • S) *ᵥ x 0 := fun x hx t => by
    rw [ltvSolution_eq_stm_mulVec Set.ordConnected_univ hpw (Set.mem_univ 0) hx (Set.mem_univ t),
      hX]
  have hdot : ∀ (v : Fin 2 → ℝ) (u : ℝ), (NormedSpace.exp (u • S) *ᵥ v) ⬝ᵥ
      (NormedSpace.exp (u • S) *ᵥ v) = v ⬝ᵥ v := by
    intro v u
    rw [hrot]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq u
  refine ⟨hderiv, hcomm, fun t => ?_, fun t => ⟨by rw [hX t]; exact hPinv t, hX t⟩, fun t => ?_,
    fun x hx => ⟨fun t => ?_, fun t => ?_, fun h0 hT => ?_⟩, ?_⟩
  · have e : P t * (ω t • S) = -(-(ω t) • (S * P t)) := by
      rw [Matrix.mul_smul, (hcomm t).eq, neg_smul, neg_neg]
    rw [e, neg_mul, add_neg_cancel]
  · rw [hP t]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq (θ t)]
  · rw [hxt x hx t, Matrix.mulVec_mulVec, hPX, Matrix.one_mulVec]
  · rw [hxt x hx t, hdot]
  · have hc : Tendsto (fun t => x t ⬝ᵥ x t) atTop (𝓝 ((0 : Fin 2 → ℝ) ⬝ᵥ 0)) :=
      ((by fun_prop : Continuous fun v : Fin 2 → ℝ => v ⬝ᵥ v).tendsto 0).comp hT
    have hconst : (fun t => x t ⬝ᵥ x t) = fun _ => x 0 ⬝ᵥ x 0 :=
      funext fun t => by rw [hxt x hx t, hdot]
    rw [hconst, dotProduct_zero] at hc
    exact h0 (dotProduct_self_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hc))
  · rintro ⟨c, hc⟩
    have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 0)
    have hcont : Continuous P := by
      rw [funext hP]
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    refine ⟨hcont.continuousOn, fun t _ => ?_, {t | ¬ ContinuousAt ω t},
      fun t => -(ω t) • (S * P t), max c 1, fun a b => ?_, fun t _ => ⟨fun i j => ⟨?_, ?_⟩,
        fun ht i j => ⟨?_, ?_⟩⟩⟩
    · rw [hP t, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
      nlinarith [Real.sin_sq_add_cos_sq (θ t)]
    · obtain ⟨S0, hS0, -⟩ := hω a b
      refine S0.finite_toSet.subset fun t ⟨ht1, ht2⟩ => ?_
      by_contra hn
      exact ht1 (continuousWithinAt_univ _ _ |>.1 (hS0 t ⟨Set.mem_univ _, ht2⟩ hn))
    · rw [hP t]
      fin_cases i <;> fin_cases j <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
    · rw [Matrix.inv_eq_right_inv (hPX t), hrot]
      fin_cases i <;> fin_cases j <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
    · have hct : ContinuousAt ω t := not_not.1 ht
      exact hasDerivWithinAt_entries_of_matrix (hderiv t hct).hasDerivWithinAt i j
    · have h1 : ‖(S * P t) i j‖ ≤ 1 := by
        rw [hP t]
        fin_cases i <;> fin_cases j <;>
          simp [S, Matrix.mul_apply, Fin.sum_univ_two, Real.abs_cos_le_one, Real.abs_sin_le_one]
      change ‖(-(ω t) • (S * P t)) i j‖ ≤ max c 1
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, Real.norm_eq_abs]
      calc |ω t| * ‖(S * P t) i j‖ ≤ c * 1 := mul_le_mul (hc t) h1 (norm_nonneg _) hc0
        _ ≤ max c 1 := by rw [mul_one]; exact le_max_left _ _

set_option linter.flexible false in
/-- `l08:ex:vinograd` (Markus–Yamabe) For all `t ∈ ℝ`,
`A(t) = [-1 + 3/2 cos²t, 1 - 3/2 sin t cos t; -1 - 3/2 sin t cos t, -1 + 3/2 sin²t]` has trace
`-1/2`,
determinant `1/2`, characteristic polynomial `λ² + λ/2 + 1/2`, eigenvalues `-1/4 ± (√7/4)i`, real
part `-1/4`; frozen at any time, every solution decays like `e^{-t/4}`. Yet
`x(t) = e^{t/2}(cos t, -sin t)` is a solution, growing like `e^{t/2}`; `e^{-t}(sin t, cos t)` is a
second, independent one; `X(t) = [e^{t/2}cos t, e^{-t}sin t; -e^{t/2}sin t, e^{-t}cos t]`,
`X(0) = I`,
is the fundamental matrix with `Φ(t, 0) = X(t)`, `det X = e^{-t/2}` (Liouville, `tr A = -1/2`).
With `P(t) = e^{tS} = [cos t -sin t; sin t cos t]`, a Lyapunov transformation: `Ṗ = Se^{tS}`,
`ṖP⁻¹ = S`, `e^{tS}A(t)e^{-tS} = [1/2 1; -1 -1]`, `Â = S + e^{tS}A(t)e^{-tS} = diag(1/2, -1)`: in
`z = e^{tS}x` the system is LTI and diagonal with modes `e^{t/2}`, `e^{-t}`, and
`Φ(t, 0) = e^{-tS}e^{Ât}`, which reproduces `X(t)`.
DECISION: `A` is continuous, so solutions are differentiable at every `t` (`HasDerivAt`); "decays
like `e^{-t/4}`" is a bound `|(e^{A(t̄)s}x₀)ᵢ| ≤ c e^{-s/4}`, `s ≥ 0`; "grows like `e^{t/2}`" is
`x ⬝ᵥ x = eᵗ`. -/
theorem vinograd_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      !![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2]
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let xg : ℝ → Fin 2 → ℝ := fun t => Real.exp (t / 2) • ![Real.cos t, -Real.sin t]
    let xd : ℝ → Fin 2 → ℝ := fun t => Real.exp (-t) • ![Real.sin t, Real.cos t]
    let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      !![Real.exp (t / 2) * Real.cos t, Real.exp (-t) * Real.sin t;
        -(Real.exp (t / 2) * Real.sin t), Real.exp (-t) * Real.cos t]
    let Ah : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, -1]
    (∀ t : ℝ, (A t).trace = -1 / 2 ∧ (A t).det = 1 / 2 ∧
      (A t).charpoly = Polynomial.X ^ 2 + Polynomial.C (1 / 2) * Polynomial.X +
        Polynomial.C (1 / 2) ∧
      spectrum ℂ (toℂ (A t)) =
        {-1 / 4 + (Real.sqrt 7 / 4 : ℝ) * Complex.I, -1 / 4 - (Real.sqrt 7 / 4 : ℝ) * Complex.I} ∧
      ∀ μ ∈ spectrum ℂ (toℂ (A t)), μ.re = -1 / 4) ∧
    (∀ (t' : ℝ) (x₀ : Fin 2 → ℝ) (i : Fin 2), ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s →
      |(expm (A t') s *ᵥ x₀) i| ≤ c * Real.exp (-s / 4)) ∧
    (∀ t : ℝ, HasDerivAt xg (A t *ᵥ xg t) t) ∧ (∀ t : ℝ, xg t ⬝ᵥ xg t = Real.exp t) ∧
    (∀ t : ℝ, HasDerivAt xd (A t *ᵥ xd t) t) ∧ LinearIndependent ℝ ![xg 0, xd 0] ∧
    X 0 = 1 ∧ (∀ t : ℝ, (fun i => X t i 0) = xg t ∧ (fun i => X t i 1) = xd t) ∧
    (∀ t : ℝ, stm A t 0 = X t) ∧
    (∀ t : ℝ, (X t).det = Real.exp (-t / 2) ∧
      Real.exp (-t / 2) = Real.exp (∫ s in (0)..t, (A s).trace)) ∧
    (∀ t : ℝ, expm S t = !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]) ∧
    IsLyapunovTransformation Set.univ (fun t => expm S t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => expm S s) (S * expm S t) t ∧
      S * expm S t * (expm S t)⁻¹ = S ∧
      expm S t * A t * expm S (-t) = !![1 / 2, 1; -1, -1] ∧
      S + expm S t * A t * expm S (-t) = Ah) ∧
    (∀ t : ℝ, expm Ah t = !![Real.exp (t / 2), 0; 0, Real.exp (-t)]) ∧
    ∀ t : ℝ, stm A t 0 = expm S (-t) * expm Ah t ∧ expm S (-t) * expm Ah t = X t := by
  intro A S xg xd X Ah
  have hrot : ∀ u : ℝ, expm S u = !![Real.cos u, -Real.sin u; Real.sin u, Real.cos u] := by
    intro u
    have h := expm_rotation 0 1 u
    simp only [zero_mul, Real.exp_zero, one_smul, one_mul] at h
    exact h
  have hstm : ∀ t, stm A t 0 = X t := stm_vinograd
  have hRR : ∀ u : ℝ, expm S u * expm S (-u) = 1 := by
    intro u
    rw [hrot, hrot]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;>
      linarith [Real.sin_sq_add_cos_sq u]
  have hdetR : ∀ u : ℝ, IsUnit (expm S u).det := by
    intro u
    rw [hrot, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    nlinarith [Real.sin_sq_add_cos_sq u]
  have hinv : ∀ u : ℝ, (expm S u)⁻¹ = expm S (-u) := fun u => Matrix.inv_eq_right_inv (hRR u)
  have hAh : ∀ t : ℝ, expm Ah t = !![Real.exp (t / 2), 0; 0, Real.exp (-t)] := by
    intro t
    have e : t • Ah = Matrix.diagonal ![t / 2, -t] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ah, div_eq_mul_inv]
    change NormedSpace.exp (t • Ah) = _
    rw [e, Matrix.exp_diagonal, Pi.exp_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hconj : ∀ t : ℝ, expm S t * A t * expm S (-t) = !![1 / 2, 1; -1, -1] := by
    intro t
    rw [hrot, hrot]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
    · linear_combination (1 / 2 + 3 / 2 * Real.sin t ^ 2 + 3 / 2 * Real.cos t ^ 2) *
        Real.sin_sq_add_cos_sq t
    · linear_combination Real.sin_sq_add_cos_sq t
    · linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq t
    · linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq t
  have hprod : ∀ t : ℝ, expm S (-t) * expm Ah t = X t := by
    intro t
    rw [hrot, hAh]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg] <;> ring
  have htr : ∀ t, (A t).trace = -1 / 2 := fun t => (vinograd_trace_det t).1
  have hdt : ∀ t, (A t).det = 1 / 2 := fun t => (vinograd_trace_det t).2
  have hsp : ∀ t, spectrum ℂ (toℂ (A t)) =
      {-1 / 4 + (Real.sqrt 7 / 4 : ℝ) * Complex.I, -1 / 4 - (Real.sqrt 7 / 4 : ℝ) * Complex.I} := by
    intro t
    rw [spectrum_eq_pair_of_charpoly (toℂ_charpoly_fin_two_eq_of_trace_det (A t) (-1 / 4)
      (Real.sqrt 7 / 4) (by rw [htr]; norm_num)
      (by rw [hdt]; linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num) / 16))]
    push_cast
    ring_nf
  refine ⟨fun t => ⟨htr t, hdt t, ?_, hsp t, ?_⟩, fun t' x₀ i => ?_, vinograd_hasDerivAt_xg,
    fun t => ?_, vinograd_hasDerivAt_xd, ?_, ?_, fun t => ⟨?_, ?_⟩, hstm, fun t => ⟨?_, ?_⟩, hrot,
    ?_, fun t => ⟨(expm_deriv S).2.1 t, ?_, hconj t, ?_⟩, hAh, fun t => ⟨?_, hprod t⟩⟩
  · rw [Matrix.charpoly_fin_two, htr, hdt, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
      Polynomial.C_neg]
    ring
  · intro μ hμ
    rw [hsp t] at hμ
    rcases hμ with rfl | rfl <;> simp
  · exact expm_mulVec_decay_of_trace_det (A t') (htr t') (hdt t') x₀ i
  · have e : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
      rw [← Real.exp_add]; ring_nf
    simp [xg, dotProduct, Fin.sum_univ_two]
    linear_combination Real.exp (t / 2) ^ 2 * Real.sin_sq_add_cos_sq t - e
  · rw [LinearIndependent.pair_iff]
    intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    exact ⟨by simpa [xg, xd] using h0, by simpa [xg, xd] using h1⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · funext i
    fin_cases i <;> simp [X, xg]
  · funext i
    fin_cases i <;> simp [X, xd]
  · have e : Real.exp (-t / 2) = Real.exp (t / 2) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    simp [X, Matrix.det_fin_two_of]
    linear_combination Real.exp (t / 2) * Real.exp (-t) * Real.sin_sq_add_cos_sq t - e
  · simp only [htr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf
  · refine ⟨(continuous_expm S).continuousOn, fun t _ => hdetR t, ∅, fun t => S * expm S t, 1,
      fun _ _ => by simp, fun t _ => ⟨fun i j => ⟨?_, ?_⟩, fun _ i j => ⟨?_, ?_⟩⟩⟩
    · change ‖expm S t i j‖ ≤ 1
      rw [hrot]
      fin_cases i <;> fin_cases j <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
    · change ‖(expm S t)⁻¹ i j‖ ≤ 1
      rw [hinv, hrot]
      fin_cases i <;> fin_cases j <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
    · exact hasDerivWithinAt_entries_of_matrix ((expm_deriv S).2.1 t).hasDerivWithinAt i j
    · change ‖(S * expm S t) i j‖ ≤ 1
      rw [hrot]
      fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Fin.sum_univ_two, Real.abs_cos_le_one, Real.abs_sin_le_one]
  · exact Matrix.mul_nonsing_inv_cancel_right (A := expm S t) _ (hdetR t)
  · refine (congrArg (S + ·) (hconj t)).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Ah]
  · exact (hstm t).trans (hprod t).symm

/-! ### 8.7 Periodic systems and Floquet theory -/

/-- `l08:def:periodic` `ẋ = A(t)x` is `T`-periodic (`T > 0`) if `A` is piecewise continuous on `ℝ`
and `A(t + T) = A(t)` for all `t`. `M = Φ(T, 0)` is the monodromy matrix, its eigenvalues
`μ₁, …, μₙ ∈ ℂ` the Floquet multipliers, and any `ρ ∈ ℂ` with `e^{ρT} = μ` a Floquet exponent of
the multiplier `μ`.
DECISION: `IsPeriodicLTV A T` and `monodromy A T`; multipliers are
`spectrum ℂ (toℂ (monodromy A T))` (with repetition through `charpoly`), exponents are written
out (`conv-floquet`). -/
theorem periodic_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    (IsPeriodicLTV A T ↔
      0 < T ∧ IsPiecewiseContinuousOn Set.univ A ∧ ∀ t, A (t + T) = A t) ∧
    monodromy A T = stm A T 0 :=
  LinearSystems.isPeriodicLTV_iff A T

/-- `l08:lem:shift` If `ẋ = A(t)x` is `T`-periodic, `Φ(t + T, τ + T) = Φ(t, τ)` for all `t, τ`,
and `Φ(t + kT, τ) = Φ(t, τ)Φ(τ + T, τ)ᵏ` (`k = 0, 1, 2, …`). In particular `x(kT) = Mᵏx(0)` for
every solution.
DECISION: solutions on `ℝ` (`IsLTVSolutionOn Set.univ`). -/
theorem shift_invariance (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    (∀ t τ : ℝ, stm A (t + T) (τ + T) = stm A t τ) ∧
    (∀ (t τ : ℝ) (k : ℕ), stm A (t + k * T) τ = stm A t τ * stm A (τ + T) τ ^ k) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x →
      ∀ k : ℕ, x (k * T) = monodromy A T ^ k *ᵥ x 0 :=
  LinearSystems.stm_periodic_shift A T hA

/-- `l08:pro:multipliers` For every `τ`, `Φ(τ + T, τ) = Φ(τ, 0)MΦ(τ, 0)⁻¹` is similar to `M`;
hence its eigenvalues are the Floquet multipliers, whatever `τ` is. Moreover
`μ₁μ₂⋯μₙ = det M = exp(∫₀ᵀ tr A(s) ds) ≠ 0`.
DECISION: "its eigenvalues are the multipliers" with multiplicity (equal characteristic
polynomials) and as sets; the multipliers listed with repetition, `χ_{toℂ M} = ∏ (X - μᵢ)`. -/
theorem multipliers (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T) :
    (∀ τ : ℝ, IsUnit (stm A τ 0).det ∧
      stm A (τ + T) τ = stm A τ 0 * monodromy A T * (stm A τ 0)⁻¹ ∧
      (toℂ (stm A (τ + T) τ)).charpoly = (toℂ (monodromy A T)).charpoly ∧
      spectrum ℂ (toℂ (stm A (τ + T) τ)) = spectrum ℂ (toℂ (monodromy A T))) ∧
    ∀ mu : Fin n → ℂ,
      (toℂ (monodromy A T)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) →
      ∏ i, mu i = ((monodromy A T).det : ℂ) ∧
      (monodromy A T).det = Real.exp (∫ s in (0)..T, (A s).trace) ∧ (monodromy A T).det ≠ 0 :=
  LinearSystems.floquet_multipliers A T hA

-- The approved statement binds an unused `s` in `∫ s in (0)..π, (-1 / 2 : ℝ)`.
set_option linter.flexible false in
set_option linter.unusedVariables false in
/-- `l08:ex:vinogradmonodromy` The `A(t)` of `l08:ex:vinograd` is `π`-periodic;
`M = Φ(π, 0) = X(π) = diag(-e^{π/2}, -e^{-π})`, multipliers `-e^{π/2} ≈ -4.81` and
`-e^{-π} ≈ -0.043`, with product `e^{-π/2} = exp ∫₀^π (-1/2) ds`; every `π` seconds the growing
solution is multiplied by `-e^{π/2}`.
DECISION: `X(π)` written out; the growing solution is `e^{t/2}(cos t, -sin t)`. -/
theorem vinograd_monodromy_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      !![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2]
    let xg : ℝ → Fin 2 → ℝ := fun t => Real.exp (t / 2) • ![Real.cos t, -Real.sin t]
    IsPeriodicLTV A π ∧
    monodromy A π =
      !![Real.exp (π / 2) * Real.cos π, Real.exp (-π) * Real.sin π;
        -(Real.exp (π / 2) * Real.sin π), Real.exp (-π) * Real.cos π] ∧
    monodromy A π = !![-Real.exp (π / 2), 0; 0, -Real.exp (-π)] ∧
    spectrum ℂ (toℂ (monodromy A π)) = {((-Real.exp (π / 2) : ℝ) : ℂ), ((-Real.exp (-π) : ℝ) : ℂ)} ∧
    |-Real.exp (π / 2) - (-4.81)| < 0.005 ∧ |-Real.exp (-π) - (-0.043)| < 0.0005 ∧
    (-Real.exp (π / 2)) * (-Real.exp (-π)) = Real.exp (-π / 2) ∧
    Real.exp (-π / 2) = Real.exp (∫ s in (0)..π, (-1 / 2 : ℝ)) ∧
    ∀ t : ℝ, xg (t + π) = (-Real.exp (π / 2)) • xg t := by
  intro A xg
  have hM : monodromy A π =
      !![Real.exp (π / 2) * Real.cos π, Real.exp (-π) * Real.sin π;
        -(Real.exp (π / 2) * Real.sin π), Real.exp (-π) * Real.cos π] := stm_vinograd π
  have hD : monodromy A π = !![-Real.exp (π / 2), 0; 0, -Real.exp (-π)] := by
    refine hM.trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨E1, E2⟩ := exp_pi_div_two_bounds
  have hprod : Real.exp (-π) * Real.exp (π / 2) * Real.exp (π / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hpos := Real.exp_pos (-π)
  refine ⟨⟨Real.pi_pos, isPiecewiseContinuousOn_of_continuousOn vinograd_continuous.continuousOn,
    fun t => ?_⟩, hM, hD, ?_, ?_, ?_, ?_, ?_, fun t => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Real.cos_add_pi, Real.sin_add_pi]
  · rw [hD]
    apply spectrum_eq_pair_of_charpoly
    rw [Matrix.charpoly_fin_two]
    simp [toℂ, Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  · rw [abs_lt]; constructor <;> linarith
  · have h1 : 23.13 < Real.exp (π / 2) * Real.exp (π / 2) := by nlinarith
    have h2 : Real.exp (π / 2) * Real.exp (π / 2) < 23.15 := by nlinarith
    have h3 : Real.exp (-π) * (Real.exp (π / 2) * Real.exp (π / 2)) = 1 := by
      rw [← hprod]; ring
    generalize Real.exp (π / 2) * Real.exp (π / 2) = P at h1 h2 h3
    rw [abs_lt]; constructor <;> nlinarith
  · rw [neg_mul_neg, ← Real.exp_add]; ring_nf
  · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf
  · funext i
    fin_cases i <;> simp [xg, Real.cos_add_pi, Real.sin_add_pi, add_div, Real.exp_add] <;> ring

/-- `l08:lem:log` Every invertible `M ∈ ℂ^{n×n}` has a logarithm: a matrix `Λ ∈ ℂ^{n×n}` with
`e^Λ = M`.
DECISION: `e^Λ` is `NormedSpace.exp Λ`; complex matrices (the book's statement). -/
theorem matrix_log (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) :
    ∃ Λ : Matrix (Fin n) (Fin n) ℂ, NormedSpace.exp Λ = M :=
  LinearSystems.exists_exp_eq_of_isUnit_det M hM

/-- `l08:thm:floquet` Let `ẋ = A(t)x` be `T`-periodic with monodromy `M`, and `R ∈ ℂ^{n×n}` with
`e^{RT} = M`. Then `Φ(t, 0) = Q(t)e^{Rt}`, `Q(t) = Φ(t, 0)e^{-Rt}`, where `Q` is `T`-periodic,
continuous, invertible for all `t`, with `Q(0) = I`. The eigenvalues of `R` are Floquet exponents
of the multipliers, and every solution is `x(t) = Q(t)e^{Rt}x(0)`.
DECISION: complex `R` and `Q` (the real `Φ`, `M`, `x` enter through `toℂ` and the coercion
`ℝ → ℂ`); `e^{Rt}` is `NormedSpace.exp ((t : ℂ) • R)`; solutions on `ℝ`. -/
theorem floquet (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : NormedSpace.exp ((T : ℂ) • R) = toℂ (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      toℂ (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    (∀ t : ℝ, toℂ (stm A t 0) = Q t * NormedSpace.exp ((t : ℂ) • R)) ∧
    (∀ t : ℝ, Q (t + T) = Q t) ∧ Continuous Q ∧ (∀ t : ℝ, IsUnit (Q t).det) ∧ Q 0 = 1 ∧
    (∀ ρ ∈ spectrum ℂ R, Complex.exp (ρ * T) ∈ spectrum ℂ (toℂ (monodromy A T))) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      (fun i => (x t i : ℂ)) = Q t *ᵥ (NormedSpace.exp ((t : ℂ) • R) *ᵥ fun i => (x 0 i : ℂ)) :=
  LinearSystems.floquet A T hA R hR

/-- `l08:cor:reducible` With `Q`, `R` as in `l08:thm:floquet`, `z = Q(t)⁻¹x` is a Lyapunov
transformation (complex in general), and in the new coordinates the system is time-invariant:
`ż = Rz`.
DECISION: the transformation is `P = Q⁻¹` (`IsLyapunovTransformation` over `ℂ`, on `ℝ`);
"`ż = Rz`" is: for every solution `x` on `ℝ`, `z = Q⁻¹x` (complexified) has derivative `Rz(t)` at
every `t` (the transformed `Â = R` is constant, so no exceptional points). -/
theorem reducible (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (hA : IsPeriodicLTV A T)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : NormedSpace.exp ((T : ℂ) • R) = toℂ (monodromy A T)) :
    let Q : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t =>
      toℂ (stm A t 0) * NormedSpace.exp (-((t : ℂ) • R))
    IsLyapunovTransformation Set.univ (fun t => (Q t)⁻¹) ∧
    ∀ x : ℝ → Fin n → ℝ, IsLTVSolutionOn Set.univ A x → ∀ t : ℝ,
      HasDerivAt (fun s => (Q s)⁻¹ *ᵥ fun i => (x s i : ℂ))
        (R *ᵥ ((Q t)⁻¹ *ᵥ fun i => (x t i : ℂ))) t :=
  LinearSystems.floquet_reducible A T hA R hR

/-- `l08:ex:scalarperiodic` `ẋ = (a + b cos t)x` is `2π`-periodic;
`Φ(t, τ) = e^{a(t-τ) + b(sin t - sin τ)}`, `M = e^{2πa}`, the single multiplier is `e^{2πa}` and the
exponent `a`; `b cos t` integrates to zero over a period; `Φ(t, 0) = e^{b sin t}e^{at}` with
`Q(t) = e^{b sin t}` periodic and `R = a`. For `a = -1/10`, `b = 2`, from `x(0) = 1`: the modulation
`e^{2 sin t}` ranges between `e^{-2} ≈ 0.135` and `e² ≈ 7.39`; `x(π/2) = e^{2-π/20} ≈ 6.31`,
`x(2π) = e^{-π/5} ≈ 0.533`; the system amplifies its initial state by a factor of six.
DECISION: scalars `1 × 1`; "ranges between" is the range `[e^{-2}, e²]`; "a factor of six" is
`x(π/2) > 6`. -/
theorem scalarperiodic_example :
    (∀ a b : ℝ,
      let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![a + b * Real.cos t]
      IsPeriodicLTV A (2 * π) ∧
      (∀ t τ : ℝ, stm A t τ = !![Real.exp (a * (t - τ) + b * (Real.sin t - Real.sin τ))]) ∧
      monodromy A (2 * π) = !![Real.exp (2 * π * a)] ∧
      spectrum ℂ (toℂ (monodromy A (2 * π))) = {((Real.exp (2 * π * a) : ℝ) : ℂ)} ∧
      Complex.exp ((a : ℂ) * ((2 * π : ℝ) : ℂ)) = ((Real.exp (2 * π * a) : ℝ) : ℂ) ∧
      (∫ t in (0)..(2 * π), b * Real.cos t) = 0 ∧
      (∀ t : ℝ, stm A t 0 = !![Real.exp (b * Real.sin t)] * !![Real.exp (a * t)]) ∧
      (∀ t : ℝ, Real.exp (b * Real.sin (t + 2 * π)) = Real.exp (b * Real.sin t)) ∧
      Real.exp (b * Real.sin 0) = 1) ∧
    let x : ℝ → ℝ := fun t =>
      (stm (fun s => !![-1 / 10 + 2 * Real.cos s]) t 0 *ᵥ ![1]) 0
    (∀ t : ℝ, x t = Real.exp (2 * Real.sin t) * Real.exp (-t / 10)) ∧
    Set.range (fun t => Real.exp (2 * Real.sin t)) = Set.Icc (Real.exp (-2)) (Real.exp 2) ∧
    |Real.exp (-2) - 0.135| < 0.0005 ∧ |Real.exp 2 - 7.39| < 0.005 ∧
    x (π / 2) = Real.exp (2 - π / 20) ∧ |Real.exp (2 - π / 20) - 6.31| < 0.005 ∧
    x (2 * π) = Real.exp (-π / 5) ∧ |Real.exp (-π / 5) - 0.533| < 0.0005 ∧
    6 < x (π / 2) := by
  have exp2_bounds : 7.389 < Real.exp 2 ∧ Real.exp 2 < 7.3891 := by
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    rw [e]; constructor <;> nlinarith
  have expm2_bound : |Real.exp (-2) - 0.135| < 0.0005 := by
    obtain ⟨h1, h2⟩ := exp2_bounds
    have hm : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos (-2)
    rw [abs_lt]; constructor <;> nlinarith
  have exp_neg_bounds_aux : ∀ c : ℝ, |c| ≤ 1 →
      |Real.exp c - ∑ m ∈ Finset.range 10, c ^ m / m.factorial| ≤
        |c| ^ 10 * (11 / (3628800 * 10)) := by
    intro c hc
    have := Real.exp_bound hc (n := 10) (by norm_num)
    norm_num [Nat.factorial] at this ⊢
    exact this
  have exp_neg_pi_div_five : |Real.exp (-π / 5) - 0.533| < 0.0005 := by
    have p1 := Real.pi_gt_d6
    have p2 := Real.pi_lt_d6
    have lo : Real.exp (-(3.141593 : ℝ) / 5) < Real.exp (-π / 5) := Real.exp_lt_exp.2 (by linarith)
    have hi : Real.exp (-π / 5) < Real.exp (-(3.141592 : ℝ) / 5) := Real.exp_lt_exp.2 (by linarith)
    have b1 := exp_neg_bounds_aux (-(3.141593 : ℝ) / 5) (by rw [abs_le]; constructor <;> norm_num)
    have b2 := exp_neg_bounds_aux (-(3.141592 : ℝ) / 5) (by rw [abs_le]; constructor <;> norm_num)
    norm_num [Finset.sum_range_succ, abs_le] at b1 b2
    rw [abs_lt]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have exp_two_sub_pi_div_twenty : |Real.exp (2 - π / 20) - 6.31| < 0.005 := by
    have p1 := Real.pi_gt_d6
    have p2 := Real.pi_lt_d6
    obtain ⟨e1, e2⟩ := exp2_bounds
    have lo : Real.exp (-(3.141593 : ℝ) / 20) < Real.exp (-π / 20) :=
      Real.exp_lt_exp.2 (by linarith)
    have hi : Real.exp (-π / 20) < Real.exp (-(3.141592 : ℝ) / 20) :=
      Real.exp_lt_exp.2 (by linarith)
    have b1 := exp_neg_bounds_aux (-(3.141593 : ℝ) / 20) (by rw [abs_le]; constructor <;> norm_num)
    have b2 := exp_neg_bounds_aux (-(3.141592 : ℝ) / 20) (by rw [abs_le]; constructor <;> norm_num)
    norm_num [Finset.sum_range_succ, abs_le] at b1 b2
    have e : Real.exp (2 - π / 20) = Real.exp 2 * Real.exp (-π / 20) := by
      rw [← Real.exp_add]; ring_nf
    have hp := Real.exp_pos (-π / 20)
    rw [e, abs_lt]; constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]
  refine ⟨fun a b => ?_, ?_⟩
  · intro A
    have hstm : ∀ t τ, stm A t τ = !![Real.exp (a * (t - τ) + b * (Real.sin t - Real.sin τ))] :=
      stm_scalar a b
    have hM : monodromy A (2 * π) = !![Real.exp (2 * π * a)] := by
      rw [monodromy, hstm]; simp; ring_nf
    refine ⟨⟨by positivity, isPiecewiseContinuousOn_of_continuousOn
        (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => by
          fin_cases i; fin_cases j; simpa [A] using by fun_prop),
        fun t => by simp [A, Real.cos_add_two_pi]⟩,
      hstm, hM, by rw [hM, spectrum_toℂ_fin_one], by push_cast; ring_nf,
      by rw [intervalIntegral.integral_const_mul, integral_cos]; simp,
      fun t => ?_, fun t => by rw [Real.sin_add_two_pi], by simp⟩
    rw [hstm]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, ← Real.exp_add]; ring_nf
  · intro x
    have hx : ∀ t, x t = Real.exp (2 * Real.sin t) * Real.exp (-t / 10) := fun t => by
      simp only [x]
      rw [stm_scalar]
      simp [Matrix.mulVec, dotProduct, ← Real.exp_add]; ring_nf
    have hx2 : x (π / 2) = Real.exp (2 - π / 20) := by
      rw [hx, Real.sin_pi_div_two, ← Real.exp_add]; ring_nf
    have hx3 : x (2 * π) = Real.exp (-π / 5) := by
      rw [hx, Real.sin_two_pi, ← Real.exp_add]; ring_nf
    have b2 := exp_two_sub_pi_div_twenty
    refine ⟨hx, ?_, expm2_bound, ?_, hx2, b2, hx3, exp_neg_pi_div_five, ?_⟩
    · ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨Real.exp_le_exp.2 (by nlinarith [Real.neg_one_le_sin t]),
          Real.exp_le_exp.2 (by nlinarith [Real.sin_le_one t])⟩
      · rintro ⟨h1, h2⟩
        have hy : 0 < y := lt_of_lt_of_le (Real.exp_pos _) h1
        have l1 : -2 ≤ Real.log y := by
          have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
        have l2 : Real.log y ≤ 2 := by
          have := Real.log_le_log hy h2; rwa [Real.log_exp] at this
        refine ⟨Real.arcsin (Real.log y / 2), ?_⟩
        simp only
        rw [Real.sin_arcsin (by linarith) (by linarith)]
        rw [show 2 * (Real.log y / 2) = Real.log y by ring, Real.exp_log hy]
    · obtain ⟨e1, e2⟩ := exp2_bounds
      rw [abs_lt]; constructor <;> linarith
    · rw [hx2]; rw [abs_lt] at b2; linarith [b2.1]

-- The approved statement binds an unused `s` in `∫ s in (0)..(π / 2), (-1 : ℝ)`.
set_option linter.unusedVariables false in
/-- `l08:ex:switched` `A₁ = [-1/2 4; -1 -1/2]`, `A₂ = [-1/2 1; -4 -1/2]`, `A(t) = A₁` on
`[0, π/4)`, `A₂` on `[π/4, π/2)`, period `T = π/2`. Both have characteristic polynomial
`λ² + λ + 17/4`, eigenvalues `-1/2 ± 2i` (stable foci);
`e^{A₁t} = e^{-t/2}[cos 2t, 2 sin 2t; -½ sin 2t, cos 2t]`,
`e^{A₂t} = e^{-t/2}[cos 2t, ½ sin 2t; -2 sin 2t, cos 2t]`.
`M = Φ(π/2, 0) = e^{A₂π/4}e^{A₁π/4} = e^{-π/4}[0 ½; -2 0][0 2; -½ 0] = e^{-π/4}diag(-1/4, -4)`; the
multipliers `-¼e^{-π/4} ≈ -0.114` and `-4e^{-π/4} ≈ -1.824` have product
`e^{-π/2} = exp ∫₀^{π/2}(-1) ds`; `Mᵏ` is diagonal with entries `(-¼e^{-π/4})ᵏ`, `(-4e^{-π/4})ᵏ`;
from `x(0) = (0, 1)`, `x(kT) = (-4e^{-π/4})ᵏ(0, 1)`, a growth of `82%` per period, while each
system alone shrinks by `e^{-π/4} ≈ 0.456` in the same time. Reversing the order gives
`M' = e^{A₁π/4}e^{A₂π/4} = e^{-π/4}diag(-4, -1/4)`, the same multipliers (started half a period
apart); with damping `-ε` the large multiplier is `-4e^{-επ/2}`, which crosses the unit circle at
`ε = 4 log 2/π ≈ 0.883`.
DECISION: `A(t)` via `Int.fract (t / (π/2)) < 1/2`; `x` any solution on `ℝ`; "82%" is
`|4e^{-π/4} - 1.82| < 0.005`; "shrinks by `e^{-π/4}`" is `e^{Aᵢπ/2} = -e^{-π/4}I`; `M'` is
`Φ(π/4 + π/2, π/4)`; the `ε` family has diagonals `-ε`. -/
theorem switched_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 2, 4; -1, -1 / 2]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1 / 2, 1; -4, -1 / 2]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      if Int.fract (t / (π / 2)) < 1 / 2 then A₁ else A₂
    let M : Matrix (Fin 2) (Fin 2) ℝ := monodromy A (π / 2)
    IsPeriodicLTV A (π / 2) ∧
    A₁.charpoly = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (17 / 4) ∧
    A₂.charpoly = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (17 / 4) ∧
    spectrum ℂ (toℂ A₁) = {-1 / 2 + 2 * Complex.I, -1 / 2 - 2 * Complex.I} ∧
    spectrum ℂ (toℂ A₂) = {-1 / 2 + 2 * Complex.I, -1 / 2 - 2 * Complex.I} ∧
    IsStableFocus A₁ ∧ IsStableFocus A₂ ∧
    (∀ t : ℝ, expm A₁ t = Real.exp (-t / 2) •
        !![Real.cos (2 * t), 2 * Real.sin (2 * t); -(1 / 2 * Real.sin (2 * t)), Real.cos (2 * t)] ∧
      expm A₂ t = Real.exp (-t / 2) •
        !![Real.cos (2 * t), 1 / 2 * Real.sin (2 * t); -(2 * Real.sin (2 * t)), Real.cos (2 * t)]) ∧
    M = expm A₂ (π / 4) * expm A₁ (π / 4) ∧
    expm A₂ (π / 4) * expm A₁ (π / 4) =
      Real.exp (-π / 4) • (!![0, 1 / 2; -2, 0] * !![0, 2; -1 / 2, 0]) ∧
    Real.exp (-π / 4) • (!![0, 1 / 2; -2, 0] * !![0, 2; -1 / 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      Real.exp (-π / 4) • !![-1 / 4, 0; 0, -4] ∧
    spectrum ℂ (toℂ M) =
      {((-1 / 4 * Real.exp (-π / 4) : ℝ) : ℂ), ((-4 * Real.exp (-π / 4) : ℝ) : ℂ)} ∧
    |-1 / 4 * Real.exp (-π / 4) - (-0.114)| < 0.0005 ∧
    |-4 * Real.exp (-π / 4) - (-1.824)| < 0.0005 ∧
    (-1 / 4 * Real.exp (-π / 4)) * (-4 * Real.exp (-π / 4)) = Real.exp (-π / 2) ∧
    Real.exp (-π / 2) = Real.exp (∫ s in (0)..(π / 2), (-1 : ℝ)) ∧
    (∀ s : ℝ, (A s).trace = -1) ∧
    (∀ k : ℕ, M ^ k =
      !![(-1 / 4 * Real.exp (-π / 4)) ^ k, 0; 0, (-4 * Real.exp (-π / 4)) ^ k]) ∧
    (∀ x : ℝ → Fin 2 → ℝ, IsLTVSolutionOn Set.univ A x → x 0 = ![0, 1] → ∀ k : ℕ,
      x (k * (π / 2)) = (-4 * Real.exp (-π / 4)) ^ k • ![0, 1]) ∧
    |4 * Real.exp (-π / 4) - 1.82| < 0.005 ∧
    expm A₁ (π / 2) = (-Real.exp (-π / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    expm A₂ (π / 2) = (-Real.exp (-π / 4)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    |Real.exp (-π / 4) - 0.456| < 0.0005 ∧
    stm A (π / 4 + π / 2) (π / 4) = expm A₁ (π / 4) * expm A₂ (π / 4) ∧
    expm A₁ (π / 4) * expm A₂ (π / 4) = Real.exp (-π / 4) • !![-4, 0; 0, -1 / 4] ∧
    spectrum ℂ (toℂ (stm A (π / 4 + π / 2) (π / 4))) = spectrum ℂ (toℂ M) ∧
    (∀ ε : ℝ,
      let A₁ε : Matrix (Fin 2) (Fin 2) ℝ := !![-ε, 4; -1, -ε]
      let A₂ε : Matrix (Fin 2) (Fin 2) ℝ := !![-ε, 1; -4, -ε]
      let Aε : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
        if Int.fract (t / (π / 2)) < 1 / 2 then A₁ε else A₂ε
      monodromy Aε (π / 2) = Real.exp (-ε * π / 2) • !![-1 / 4, 0; 0, -4] ∧
      (4 * Real.exp (-ε * π / 2) = 1 ↔ ε = 4 * Real.log 2 / π)) ∧
    |4 * Real.log 2 / π - 0.883| < 0.0005 := by
  intro A₁ A₂ A M
  have hpi := Real.pi_pos
  have hper : IsPeriodicLTV A (π / 2) := switchedCoeff_periodicLTV A₁ A₂
  have htr1 : A₁.trace = -1 := by norm_num [A₁, Matrix.trace_fin_two]
  have hdet1 : A₁.det = 17 / 4 := by norm_num [A₁, Matrix.det_fin_two]
  have htr2 : A₂.trace = -1 := by norm_num [A₂, Matrix.trace_fin_two]
  have hdet2 : A₂.det = 17 / 4 := by norm_num [A₂, Matrix.det_fin_two]
  obtain ⟨c1, s1, f1⟩ := switched_focus_facts A₁ htr1 hdet1
  obtain ⟨c2, s2, f2⟩ := switched_focus_facts A₂ htr2 hdet2
  have hE : ∀ t : ℝ, (-1 / 2 : ℝ) * t = -t / 2 := fun t => by ring
  have hexp : ∀ t : ℝ, expm A₁ t = Real.exp (-t / 2) •
        !![Real.cos (2 * t), 2 * Real.sin (2 * t); -(1 / 2 * Real.sin (2 * t)), Real.cos (2 * t)] ∧
      expm A₂ t = Real.exp (-t / 2) •
        !![Real.cos (2 * t), 1 / 2 * Real.sin (2 * t); -(2 * Real.sin (2 * t)), Real.cos (2 * t)] :=
    fun t => by
      have h1 := switched_expm1 (-1 / 2) t
      have h2 := switched_expm2 (-1 / 2) t
      rw [hE] at h1 h2
      exact ⟨h1, h2⟩
  have hM : M = expm A₂ (π / 4) * expm A₁ (π / 4) := switched_monodromy A₁ A₂
  have q1 : expm A₁ (π / 4) = Real.exp (-1 / 2 * (π / 4)) • !![0, 2; -1 / 2, 0] :=
    switched_expm1_quarter _
  have q2 : expm A₂ (π / 4) = Real.exp (-1 / 2 * (π / 4)) • !![0, 1 / 2; -2, 0] :=
    switched_expm2_quarter _
  have hq : Real.exp (-π / 4) = Real.exp (-1 / 2 * (π / 4)) * Real.exp (-1 / 2 * (π / 4)) := by
    rw [← Real.exp_add]; ring_nf
  have hP : expm A₂ (π / 4) * expm A₁ (π / 4) =
      Real.exp (-π / 4) • (!![0, 1 / 2; -2, 0] * !![0, 2; -1 / 2, 0]) := by
    rw [q1, q2, hq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hD : Real.exp (-π / 4) • (!![0, 1 / 2; -2, 0] * !![0, 2; -1 / 2, 0] :
      Matrix (Fin 2) (Fin 2) ℝ) = Real.exp (-π / 4) • !![-1 / 4, 0; 0, -4] := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hMd : M = !![-1 / 4 * Real.exp (-π / 4), 0; 0, -4 * Real.exp (-π / 4)] := by
    rw [hM, hP, hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  obtain ⟨b1, b2⟩ := switched_exp_quarter_bounds
  have hMpow : ∀ k : ℕ, M ^ k =
      !![(-1 / 4 * Real.exp (-π / 4)) ^ k, 0; 0, (-4 * Real.exp (-π / 4)) ^ k] := by
    intro k
    have hdg : (!![-1 / 4 * Real.exp (-π / 4), 0; 0, -4 * Real.exp (-π / 4)] :
        Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![-1 / 4 * Real.exp (-π / 4), -4 * Real.exp (-π / 4)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hMd, hdg, Matrix.diagonal_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hE2 : (-1 / 2 : ℝ) * (π / 2) = -π / 4 := by ring
  refine ⟨hper, c1, c2, s1, s2, f1, f2, hexp, hM, hP, hD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, switched_log_bound⟩
  · rw [hMd]
    exact switched_spectrum_diag _ _
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [show -1 / 4 * Real.exp (-π / 4) * (-4 * Real.exp (-π / 4)) =
      Real.exp (-π / 4) * Real.exp (-π / 4) by ring, ← Real.exp_add]
    ring_nf
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_one]
    ring_nf
  · intro s
    change (switchedCoeff A₁ A₂ s).trace = -1
    unfold switchedCoeff
    split_ifs
    · exact htr1
    · exact htr2
  · exact hMpow
  · intro x hx hx0 k
    rw [(stm_periodic_shift A (π / 2) hper).2.2 x hx k, hx0]
    change M ^ k *ᵥ ![0, 1] = _
    rw [hMpow k]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [abs_lt]; constructor <;> linarith
  · have h := switched_expm1_half (-1 / 2)
    rw [hE2] at h
    exact h
  · have h := switched_expm2_half (-1 / 2)
    rw [hE2] at h
    exact h
  · rw [abs_lt]; constructor <;> linarith
  · exact switched_stm_shift A₁ A₂
  · have h := switched_prod12 (-1 / 2)
    rw [hE2] at h
    exact h
  · exact ((floquet_multipliers A (π / 2) hper).1 (π / 4)).2.2.2
  · intro ε A₁ε A₂ε Aε
    refine ⟨?_, switched_eps_iff ε⟩
    have h := switched_prod21 (-ε)
    rw [show -ε * (π / 2) = -ε * π / 2 by ring] at h
    exact (switched_monodromy A₁ε A₂ε).trans h

end LinearSystemsBook.Ch08

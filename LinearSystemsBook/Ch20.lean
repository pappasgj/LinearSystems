/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 20 (Finite-Horizon LQR)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with them are in the library: `lqrCost`, `lqrValue`,
`lqrGain`
(module `OptimalControl/LQRFinite`), `riccatiStep` and `riccatiSeq` (module
`OptimalControl/Riccati`).

Standing assumptions (§20.1): `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`, with real
`A : Matrix (Fin n) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin m) ℝ`; horizon `N ≥ 1`; weights
`Q = Qᵀ ≥ 0`, `Q_f = Q_fᵀ ≥ 0` (`PosSemidef`, which includes symmetry) and `R = Rᵀ > 0`
(`PosDef`). Conventions:
- signals are `ℕ`-indexed sequences `x : ℕ → Fin n → ℝ`, `u : ℕ → Fin m → ℝ`; "the states
  resulting from `U`" are the sequences with `x(t) = z` and `x(j + 1) = Ax(j) + Bu(j)` for
  `j = t, …, N - 1` (approved `conv-dtltv-solution`, on `ℕ`); only `u(t), …, u(N - 1)` matter;
- the constant data of §20.1–20.3 are the time-indexed approved definitions at constant
  sequences (`fun _ => A`, …), so l20:thm:ltv is the same statement with general sequences;
- "the unique optimal input" from `x₀`: an optimal trajectory exists, and a trajectory is optimal
  (its cost equals the value) iff `u(t) = K_t x(t)` for `t = 0, …, N - 1`;
- quadratic forms are written as dot products `z ⬝ᵥ (P *ᵥ z)`, never with `‖·‖`;
- approximations `≈` to half a unit in the last printed digit (approved `conv-approx`).
-/

open Matrix Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch20

open LinearSystems

variable {n m : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l20:def:lqr` The finite-horizon LQR problem: for the input sequence `U = (u(0), …, u(N-1))`
and the resulting states `x(0) = x₀, …, x(N)`, the LQR cost is
`J(U) = ∑_{t=0}^{N-1} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)`, and the optimal cost `J⋆` is its
least value over `U`.
DECISION: `J(U)` is the approved `lqrCost (fun _ => Q) (fun _ => R) Q_f 0 N x u` of the trajectory
`(x, u)`; `J⋆` is the approved `lqrValue … N 0 x₀` (an infimum: existence and uniqueness of the
minimizer are l20:thm:riccati); "the minimizing sequence `u⋆`" and "optimal cost" are names; the
definition's hypotheses (`N ≥ 1`, `Q, Q_f ≥ 0`, `R > 0`) are carried, though the identities do not
need them. -/
theorem lqr_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 0 x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u} :=
  LinearSystems.lqr_problem_spec A B Q Qf R N _hN _hQ _hQf _hR x₀

/-- Helper (no book label, l20:ex:twenty): `S = R + BᵀPB` for the cart at `P = [a, b; b, c]`. -/
lemma ch20_cart_S (a b c : ℝ) :
    (!![1] : Matrix (Fin 1) (Fin 1) ℝ) +
      (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
    !![1 + a / 4 + b + c] := by
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Helper (no book label, l20:ex:twenty): one Riccati step for the cart at `P = [a, b; b, c]`. -/
lemma ch20_cart_step (a b c : ℝ) (_hs : 1 + a / 4 + b + c ≠ 0) :
    riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)
      (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) (!![1] : Matrix (Fin 1) (Fin 1) ℝ)
      !![a, b; b, c] =
    !![1 + a - (a / 2 + b) ^ 2 / (1 + a / 4 + b + c),
      a + b - (a / 2 + b) * (a / 2 + b + (b / 2 + c)) / (1 + a / 4 + b + c);
      a + b - (a / 2 + b) * (a / 2 + b + (b / 2 + c)) / (1 + a / 4 + b + c),
      a + 2 * b + c - (a / 2 + b + (b / 2 + c)) ^ 2 / (1 + a / 4 + b + c)] := by
  rw [riccatiStep, ch20_cart_S, inv_one_one _]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Helper (no book label, l20:ex:twenty): the LQR gain for the cart at `P = [a, b; b, c]`. -/
lemma ch20_cart_gain (a b c : ℝ) (_hs : 1 + a / 4 + b + c ≠ 0) :
    lqrGain (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ) !![a, b; b, c] =
    !![-(a / 2 + b) / (1 + a / 4 + b + c), -(a / 2 + b + (b / 2 + c)) / (1 + a / 4 + b + c)] := by
  rw [lqrGain, ch20_cart_S, inv_one_one _]
  ext i j
  fin_cases i; fin_cases j <;>
    simp [vecHead, vecTail] <;> field_simp

/-- Helper (no book label, l20:ex:cart): `R = [1] > 0`. -/
lemma ch20_cart_R_posDef : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  have : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by ext i j; fin_cases i; fin_cases j; rfl
  rw [this]; exact PosDef.one

/-- `l20:ex:cart` The zero-order-hold cart with period `1`: `A = [1, 1; 0, 1]`, `B = (½, 1)ᵀ`;
the eigenvalue of `A` is `1`, a double root, on the unit circle; `det [B, AB] = det [½, 3/2; 1, 1]
= -1`, so `(A, B)` is controllable; with `Q = Q_f = [1, 0; 0, 0] = CᵀC`, `C = [1, 0]`, singular,
and `R = 1`, the cost is `J(U) = ∑_{t=0}^{N} q(t)² + ∑_{t=0}^{N-1} u(t)²`.
DECISION: "controllable" for the discrete-time pair is `rank 𝒞(A, B) = n` (Ch. 17); "a double root
on the unit circle" is `charpoly A = (X - 1)²` and `|1| = 1`; the cost identity holds for every
horizon `N` and every trajectory; the remarks on drifting carts and on velocity are not
formalized. -/
theorem cart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    A.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 ∧ spectrum ℂ (toℂ A) = {1} ∧
    ‖(1 : ℂ)‖ = 1 ∧
    (!![B 0 0, (A * B) 0 0; B 1 0, (A * B) 1 0] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 ∧
    (ctrbMatrix A B).rank = 2 ∧
    Q = Cᵀ * C ∧ Q.det = 0 ∧
    Q.PosSemidef ∧ R.PosDef ∧
    ∀ (N : ℕ) (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      lqrCost (fun _ => Q) (fun _ => R) Q 0 N x u =
        (∑ t ∈ Finset.range (N + 1), (x t 0) ^ 2) + ∑ t ∈ Finset.range N, (u t 0) ^ 2 := by
  intro A B Q C R
  have hcp : A.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 := by
    rw [sq]
    exact charpoly_fin_two_eq_X_sub_C_mul_of_trace_det A 1 1
      (by simp [A, Matrix.trace_fin_two]) (by simp [A, Matrix.det_fin_two])
  have hspec : spectrum ℂ (toℂ A) = {1} := by
    have := spectrum_toℂ_fin_two A 1 1 (fun μ => by simp [A])
    simpa using this
  have hC : ctrbMatrix A B = Matrix.of fun (i : Fin 2) (p : Fin 2 × Fin 1) =>
      (![![1/2, 3/2], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i p.1 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      norm_num [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (ctrbMatrix A B).rank = 2 := by
    rw [rank_eq_iff_vecMul]
    intro η hη
    have h0 := congrFun hη (0, 0)
    have h1 := congrFun hη (1, 0)
    simp [hC, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hQC : Q = Cᵀ * C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, C, Matrix.mul_apply]
  have hq : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (Q *ᵥ v) = (v 0) ^ 2 := fun v => by
    simp [Q, dotProduct, mulVec, Fin.sum_univ_two, sq]
  have hr : ∀ w : Fin 1 → ℝ, w ⬝ᵥ (R *ᵥ w) = (w 0) ^ 2 := fun w => by
    simp [R, dotProduct, mulVec, sq]
  refine ⟨hcp, hspec, norm_one, ?_, hrank, hQC, ?_, ?_, ?_, fun N x u => ?_⟩
  · simp [A, B, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Q, Matrix.det_fin_two]
  · rw [hQC]
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  · have : R = 1 := by ext i j; fin_cases i; fin_cases j; rfl
    rw [this]; exact PosDef.one
  · simp only [lqrCost, hq, hr, Finset.sum_add_distrib, ← Finset.range_eq_Ico,
      Finset.sum_range_succ]
    ring

/-- `l20:def:value` The value function `V_t(z)`, for `t = 0, …, N` and `z ∈ ℝⁿ`: the infimum,
over `u(t), …, u(N - 1)`, of `∑_{j=t}^{N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(N)ᵀQ_f x(N)` subject to
`x(t) = z` and `x(j + 1) = Ax(j) + Bu(j)` for `j = t, …, N - 1`.
DECISION: `V_t` is the approved `lqrValue` at constant data; stated as its unfolding for
`t ≤ N`. -/
theorem value_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N t : ℕ) (_ht : t ≤ N)
    (z : Fin n → ℝ) :
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = (∑ j ∈ Finset.Ico t N, (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
          x N ⬝ᵥ (Qf *ᵥ x N)} :=
  LinearSystems.lqrValue_const_eq_sInf A B Q Qf R N t _ht z

/-- `l20:thm:bellman` Principle of optimality (Bellman equation): for every `z` and every
`t = N - 1, …, 0`, `V_t(z) = zᵀQz + inf_w (wᵀRw + V_{t+1}(Az + Bw))`, with `V_N(z) = zᵀQ_f z`;
an input sequence from `(t, z)` attains `V_t(z)` iff `u(t)` attains the infimum and
`u(t + 1), …, u(N - 1)` attain `V_{t+1}(x(t + 1))` from `x(t + 1) = Az + Bu(t)`.
DECISION: the standing weights hypotheses (`Q, Q_f ≥ 0`, `R > 0`) are assumed; the infimum over
`w` is `⨅ w`; "attains" means the cost of the trajectory equals the value (resp. the expression at
`u(t)` equals the infimum); trajectories from `(t, z)` follow the standing convention. -/
theorem bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    (∀ z, V N z = z ⬝ᵥ (Qf *ᵥ z)) ∧
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) +
      ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
    (∀ t < N, ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      x t = z → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = V t z ↔
        (u t ⬝ᵥ (R *ᵥ u t) + V (t + 1) (A *ᵥ z + B *ᵥ u t) =
            ⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) ∧
        lqrCost (fun _ => Q) (fun _ => R) Qf (t + 1) N x u = V (t + 1) (x (t + 1)))) :=
  LinearSystems.lqrValue_bellman A B Q Qf R N hQ hQf hR

/-- `l20:lem:quadmin` Minimizing a quadratic: for `S = Sᵀ > 0`, `b ∈ ℝᵐ`, `c ∈ ℝ`, the function
`f(w) = wᵀSw + 2bᵀw + c` has the unique minimizer `w⋆ = -S⁻¹b`, with minimum value
`f(w⋆) = c - bᵀS⁻¹b`. -/
theorem quadmin (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) (b : Fin m → ℝ) (c : ℝ) :
    let f : (Fin m → ℝ) → ℝ := fun w => w ⬝ᵥ (S *ᵥ w) + 2 * (b ⬝ᵥ w) + c
    let wstar : Fin m → ℝ := -(S⁻¹ *ᵥ b)
    (∀ w, f wstar ≤ f w) ∧ (∀ w, f w = f wstar → w = wstar) ∧
    f wstar = c - b ⬝ᵥ (S⁻¹ *ᵥ b) :=
  LinearSystems.quadratic_min_posDef S hS b c

/-- `l20:thm:riccati` Finite-horizon LQR solution: with `P_N = Q_f` and the backward Riccati
recursion `P_t = Q + AᵀP_{t+1}A - AᵀP_{t+1}B(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, each `P_t` is well
defined, symmetric and positive semidefinite, and `V_t(z) = zᵀP_t z` for all `z` and
`t = 0, …, N`; with `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, the unique optimal input sequence is
`u⋆(t) = K_t x(t)`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: `P_t` is the approved `riccatiSeq` and `K_t` the approved `lqrGain A B R P_{t+1}`; "well
defined" is `R + BᵀP_{t+1}B > 0` (so the inverse exists) for `t < N`; "symmetric and positive
semidefinite" is `PosSemidef`; "unique optimal input" is the standing reading (an optimal
trajectory from `x₀` exists, and a trajectory is optimal iff `u(t) = K_t x(t)` for `t < N`). -/
theorem riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let V := lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    P N = Qf ∧
    (∀ t < N, P t = Q + Aᵀ * P (t + 1) * A -
      Aᵀ * P (t + 1) * B * (R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A) ∧
    (∀ t < N, (R + Bᵀ * P (t + 1) * B).PosDef) ∧
    (∀ t ≤ N, (P t).PosSemidef) ∧
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z)) ∧
    (∀ t < N, K t = -((R + Bᵀ * P (t + 1) * B)⁻¹ * Bᵀ * P (t + 1) * A)) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u = V 0 x₀ ↔ ∀ t < N, u t = K t *ᵥ x t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) :=
  LinearSystems.lqr_riccati_solution A B Q Qf R N _hN hQ hQf hR x₀

/-- `l20:pro:joseph` Equivalent forms of the recursion: with `K_t` as in l20:thm:riccati,
`P_t = Q + AᵀP_{t+1}(A + BK_t) = Q + K_tᵀRK_t + (A + BK_t)ᵀP_{t+1}(A + BK_t)`.
DECISION: under the hypotheses of l20:thm:riccati ("with `K_t` as in"), for `t = 0, …, N - 1`. -/
theorem joseph (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ t < N,
      P t = Q + Aᵀ * P (t + 1) * (A + B * K t) ∧
      P t = Q + (K t)ᵀ * R * K t + (A + B * K t)ᵀ * P (t + 1) * (A + B * K t) :=
  LinearSystems.riccatiSeq_joseph A B Q Qf R N _hN hQ hQf hR

/-- `l20:ex:riccaticart` The Riccati recursion for the cart (l20:ex:cart) with `N = 2`:
`P_2 = Q_f`; `B^TP_2B = ¼`, `S_1 = 5/4`, `BᵀP_2A = ½[1, 1]` (half the first row of `A`),
`K_1 = [-2/5, -2/5]`,
`P_1 = [1, 0; 0, 0] + [1, 1; 1, 1] - (1/5)[1, 1; 1, 1] = [9/5, 4/5; 4/5, 4/5]`;
`BᵀP_1B = 41/20`, `S_0 = 61/20`, `BᵀP_1A = [17/10, 29/10]`, `K_0 = [-34/61, -58/61]`,
`AᵀP_1A = (1/5)[9, 13; 13, 21]`,
`P_0 = [1, 0; 0, 0] + (1/5)[9, 13; 13, 21] - (1/305)[289, 493; 493, 841] = (1/61)[113, 60; 60, 88]`.
From `x₀ = (1, 0)ᵀ` the optimal inputs and states are `u(0) = -34/61`, `x(1) = (44/61, -34/61)ᵀ`,
`u(1) = -4/61`, `x(2) = (8/61, -38/61)ᵀ`, and the cost is
`1 + 1156/3721 + 1936/3721 + 16/3721 + 64/3721 = 113/61 = x₀ᵀP_0x₀`.
DECISION: `P_t`, `K_t` are `riccatiSeq` and `lqrGain`; "the optimal inputs and states" are those of
every optimal trajectory (cost equal to the value) from `x₀`; the cost decomposition is the sum of
the squares of the listed entries; "the input `u(1) = -(2/5)(q(1) + q̇(1))` removes only a fifth"
of the coasting position `q(1) + q̇(1)` is stated for the last step under `u(1) = K_1x(1)`; the
remarks on why the last gain is not zero, on coasting, and "the same gains serve every initial
state" are not formalized. -/
theorem riccaticart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2
    let K : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun t => lqrGain A B R (P (t + 1))
    let x₀ : Fin 2 → ℝ := ![1, 0]
    P 2 = Q ∧
    Bᵀ * P 2 * B = !![1/4] ∧ R + Bᵀ * P 2 * B = !![5/4] ∧ Bᵀ * P 2 * A = !![1/2, 1/2] ∧
    K 1 = !![-2/5, -2/5] ∧
    Aᵀ * P 2 * A = !![1, 1; 1, 1] ∧
    Aᵀ * P 2 * B * (R + Bᵀ * P 2 * B)⁻¹ * Bᵀ * P 2 * A = (1/5 : ℝ) • !![1, 1; 1, 1] ∧
    P 1 = !![9/5, 4/5; 4/5, 4/5] ∧
    Bᵀ * P 1 * B = !![41/20] ∧ R + Bᵀ * P 1 * B = !![61/20] ∧
    Bᵀ * P 1 * A = !![17/10, 29/10] ∧ K 0 = !![-34/61, -58/61] ∧
    Aᵀ * P 1 * A = (1/5 : ℝ) • !![9, 13; 13, 21] ∧
    Aᵀ * P 1 * B * (R + Bᵀ * P 1 * B)⁻¹ * Bᵀ * P 1 * A = (1/305 : ℝ) • !![289, 493; 493, 841] ∧
    P 0 = (1/61 : ℝ) • !![113, 60; 60, 88] ∧
    (∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ), x 0 = x₀ →
      (∀ t < 2, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      lqrCost (fun _ => Q) (fun _ => R) Q 0 2 x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2 0 x₀ →
      u 0 = ![-34/61] ∧ x 1 = ![44/61, -34/61] ∧ u 1 = ![-4/61] ∧ x 2 = ![8/61, -38/61] ∧
      (x 0 0) ^ 2 + (u 0 0) ^ 2 + (x 1 0) ^ 2 + (u 1 0) ^ 2 + (x 2 0) ^ 2 =
        1 + 1156/3721 + 1936/3721 + 16/3721 + 64/3721 ∧
      lqrCost (fun _ => Q) (fun _ => R) Q 0 2 x u = 113/61) ∧
    (∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ), x 2 = A *ᵥ x 1 + B *ᵥ u 1 →
      u 1 = K 1 *ᵥ x 1 →
      u 1 0 = -(2/5) * (x 1 0 + x 1 1) ∧ x 2 0 = (1 - 1/5) * (x 1 0 + x 1 1)) ∧
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2 0 x₀ = 113/61 ∧
    x₀ ⬝ᵥ (P 0 *ᵥ x₀) = 113/61 := by
  intro A B Q R P K x₀
  have hQ : Q.PosSemidef := posSemidef_one_zero_zero_zero
  have hR : R.PosDef := ch20_cart_R_posDef
  have hP2 : P 2 = Q := riccatiSeq_self _ _ _ _ _ _
  have hS2 : R + Bᵀ * P 2 * B = !![5/4] := by
    rw [hP2]; ext i j; fin_cases i; fin_cases j; simp [R, B, Q, Matrix.mul_apply]; norm_num
  have hP1 : P 1 = !![9/5, 4/5; 4/5, 4/5] := by
    have e : P 1 = riccatiStep A B Q R (P 2) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2
        (t := 1) (by norm_num)
    rw [e, riccatiStep, hS2, inv_one_one _, hP2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hS1 : R + Bᵀ * P 1 * B = !![61/20] := by
    rw [hP1]; ext i j; fin_cases i; fin_cases j; simp [R, B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hP0 : P 0 = (1/61 : ℝ) • !![113, 60; 60, 88] := by
    have e : P 0 = riccatiStep A B Q R (P 1) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2
        (t := 0) (by norm_num)
    rw [e, riccatiStep, hS1, inv_one_one _, hP1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hK1 : K 1 = !![-2/5, -2/5] := by
    change lqrGain A B R (P 2) = _
    rw [lqrGain, hS2, inv_one_one _, hP2]
    ext i j; fin_cases i; fin_cases j <;>
      simp [vecHead, vecTail, A, B, Q] <;> norm_num
  have hK0 : K 0 = !![-34/61, -58/61] := by
    change lqrGain A B R (P 1) = _
    rw [lqrGain, hS1, inv_one_one _, hP1]
    ext i j; fin_cases i; fin_cases j <;>
      simp [vecHead, vecTail, A, B] <;> norm_num
  obtain ⟨-, -, -, -, hV, -, -, hopt, hV0⟩ :=
    lqr_riccati_solution A B Q Q R 2 (by norm_num) hQ hQ hR x₀
  have hx0P : x₀ ⬝ᵥ (P 0 *ᵥ x₀) = 113/61 := by
    rw [hP0]; simp [x₀, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
  have hval : lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2 0 x₀ = 113/61 :=
    hV0.trans hx0P
  refine ⟨hP2, ?_, hS2, ?_, hK1, ?_, ?_, hP1, ?_, hS1, ?_, hK0, ?_, ?_, hP0, ?_, ?_, hval, hx0P⟩
  · rw [hP2]; ext i j; fin_cases i; fin_cases j; simp [B, Q, Matrix.mul_apply]; norm_num
  · rw [hP2]; ext i j; fin_cases i; fin_cases j <;> simp [A, B, Q, Matrix.mul_apply]
  · rw [hP2]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, Matrix.mul_apply]
  · rw [hS2, inv_one_one _, hP2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hP1]; ext i j; fin_cases i; fin_cases j; simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [hP1]; ext i j; fin_cases i; fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hP1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hS1, inv_one_one _, hP1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro x u hx0 hx hc
    have hu : ∀ t < 2, u t = K t *ᵥ x t := (hopt x u hx0 hx).mp hc
    have hu0 : u 0 = ![-34/61] := by
      rw [hu 0 (by norm_num), hK0, hx0]; ext i; fin_cases i; simp [x₀, mulVec, dotProduct]
    have hx1 : x 1 = ![44/61, -34/61] := by
      rw [hx 0 (by norm_num), hu0, hx0]; ext i; fin_cases i <;>
        norm_num [vecHead, A, B, x₀]
    have hu1 : u 1 = ![-4/61] := by
      rw [hu 1 (by norm_num), hK1, hx1]; ext i; fin_cases i
      simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hx2 : x 2 = ![8/61, -38/61] := by
      rw [hx 1 (by norm_num), hu1, hx1]; ext i; fin_cases i <;>
        simp [vecHead, vecTail, A, B] <;> norm_num
    refine ⟨hu0, hx1, hu1, hx2, ?_, hc.trans hval⟩
    rw [hu0, hx1, hu1, hx2, hx0]; simp [x₀]; norm_num
  · intro x u hx2 hu1
    rw [hK1] at hu1
    have h0 : u 1 0 = -(2/5) * (x 1 0 + x 1 1) := by
      rw [hu1]; simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    refine ⟨h0, ?_⟩
    rw [hx2]; simp [A, B, dotProduct, Fin.sum_univ_two, h0]; ring

set_option maxHeartbeats 1000000 in
-- Twenty exact Riccati steps, twenty gains and twenty states (rationals of up to 50 digits) are
-- checked in one declaration; it needs more than the default heartbeats.
/-- `l20:ex:twenty` The cart over twenty steps: `N = 20`, `Q_f = Q`, `x₀ = (1, 0)ᵀ`. To three
decimals `K_t ≈ [-0.500, -1.000]` for every `t ≤ 14`; `K_15 ≈ [-0.498, -0.996]`,
`K_16 ≈ [-0.490, -0.988]`, `K_17 ≈ [-0.491, -0.988]`, `K_18 ≈ [-0.557, -0.951]`,
`K_19 = [-2/5, -2/5]`; the optimal cost is `x₀ᵀP_0x₀ ≈ 2.000`, against `113/61 ≈ 1.852` over two
steps; along the optimal trajectory `x(0), …, x(4) ≈ (1, 0), (0.750, -0.500), (0.312, -0.375),
(0.047, -0.156), (-0.043, -0.023)` and `u(0), …, u(4) ≈ -0.500, 0.125, 0.219, 0.133, 0.045`; the
cart overshoots to about `-0.044` at `t = 5`, less than five percent of the initial displacement,
and by `t = 8` its position and velocity are both below `0.003`.
DECISION: `≈` to half a unit in the last digit (approved `conv-approx`), entrywise; "the optimal
trajectory" is every trajectory from `x₀` whose cost equals the value; "by `t = 8` … below `0.003`"
is in absolute value for every `t = 8, …, N` (checked to `|·| ≤ 0.00284`); "less than five
percent" is `|q(5)| < 0.05·|q(0)|`; the remarks on pushing and braking and the figure
(l20:fig:gains) are not formalized. -/
theorem twenty_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20
    let K : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun t => lqrGain A B R (P (t + 1))
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let near : Matrix (Fin 1) (Fin 2) ℝ → ℝ → ℝ → Prop := fun k a b =>
      |k 0 0 - a| < 0.0005 ∧ |k 0 1 - b| < 0.0005
    (∀ t ≤ 14, near (K t) (-0.500) (-1.000)) ∧
    near (K 15) (-0.498) (-0.996) ∧ near (K 16) (-0.490) (-0.988) ∧
    near (K 17) (-0.491) (-0.988) ∧ near (K 18) (-0.557) (-0.951) ∧
    K 19 = !![-2/5, -2/5] ∧
    |x₀ ⬝ᵥ (P 0 *ᵥ x₀) - 2.000| < 0.0005 ∧ |(113/61 : ℝ) - 1.852| < 0.0005 ∧
    (∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ), x 0 = x₀ →
      (∀ t < 20, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      lqrCost (fun _ => Q) (fun _ => R) Q 0 20 x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 0 x₀ →
      (|x 1 0 - 0.750| < 0.0005 ∧ |x 1 1 - (-0.500)| < 0.0005) ∧
      (|x 2 0 - 0.312| < 0.0005 ∧ |x 2 1 - (-0.375)| < 0.0005) ∧
      (|x 3 0 - 0.047| < 0.0005 ∧ |x 3 1 - (-0.156)| < 0.0005) ∧
      (|x 4 0 - (-0.043)| < 0.0005 ∧ |x 4 1 - (-0.023)| < 0.0005) ∧
      |u 0 0 - (-0.500)| < 0.0005 ∧ |u 1 0 - 0.125| < 0.0005 ∧ |u 2 0 - 0.219| < 0.0005 ∧
      |u 3 0 - 0.133| < 0.0005 ∧ |u 4 0 - 0.045| < 0.0005 ∧
      |x 5 0 - (-0.044)| < 0.0005 ∧ |x 5 0| < 0.05 * |x 0 0| ∧
      ∀ t, 8 ≤ t → t ≤ 20 → |x t 0| < 0.003 ∧ |x t 1| < 0.003) := by
  intro A B Q R P K x₀ near
  have hP20 : P 20 = !![1, 0; 0, 0] := riccatiSeq_self _ _ _ _ _ _
  have hP19 : P 19 = !![
      (9 / 5 : ℝ),
      (4 / 5 : ℝ);
      (4 / 5 : ℝ),
      (4 / 5 : ℝ)] := by
    rw [show P 19 = riccatiStep A B Q R (P 20) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 19)
        (by norm_num), hP20]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP18 : P 18 = !![
      (113 / 61 : ℝ),
      (60 / 61 : ℝ);
      (60 / 61 : ℝ),
      (88 / 61 : ℝ)] := by
    rw [show P 18 = riccatiStep A B Q R (P 19) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 18)
        (by norm_num), hP19]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP17 : P 17 = !![
      (1817 / 949 : ℝ),
      (900 / 949 : ℝ);
      (900 / 949 : ℝ),
      (1388 / 949 : ℝ)] := by
    rw [show P 17 = riccatiStep A B Q R (P 18) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 17)
        (by norm_num), hP18]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP16 : P 16 = !![
      (29249 / 14765 : ℝ),
      (14476 / 14765 : ℝ);
      (14476 / 14765 : ℝ),
      (21824 / 14765 : ℝ)] := by
    rw [show P 16 = riccatiStep A B Q R (P 17) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 16)
        (by norm_num), hP17]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP15 : P 15 = !![
      (466665 / 233509 : ℝ),
      (232980 / 233509 : ℝ);
      (232980 / 233509 : ℝ),
      (349140 / 233509 : ℝ)] := by
    rw [show P 15 = riccatiStep A B Q R (P 16) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 15)
        (by norm_num), hP16]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP14 : P 14 = !![
      (7457041 / 3729181 : ℝ),
      (3729180 / 3729181 : ℝ);
      (3729180 / 3729181 : ℝ),
      (5592360 / 3729181 : ℝ)] := by
    rw [show P 14 = riccatiStep A B Q R (P 15) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 14)
        (by norm_num), hP15]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP13 : P 13 = !![
      (119302329 / 59659925 : ℝ),
      (59652004 / 59659925 : ℝ);
      (59652004 / 59659925 : ℝ),
      (89484604 / 59659925 : ℝ)] := by
    rw [show P 13 = riccatiStep A B Q R (P 14) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 13)
        (by norm_num), hP14]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP12 : P 12 = !![
      (1908893153 / 954488461 : ℝ),
      (954415020 / 954488461 : ℝ);
      (954415020 / 954488461 : ℝ),
      (1431662608 / 954488461 : ℝ)] := by
    rw [show P 12 = riccatiStep A B Q R (P 13) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 12)
        (by norm_num), hP13]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP11 : P 11 = !![
      (30542162057 / 15271157509 : ℝ),
      (15270948660 / 15271157509 : ℝ);
      (15270948660 / 15271157509 : ℝ),
      (22906401188 / 15271157509 : ℝ)] := by
    rw [show P 11 = riccatiStep A B Q R (P 12) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 11)
        (by norm_num), hP12]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP10 : P 10 = !![
      (488672172209 / 244336191485 : ℝ),
      (244336109116 / 244336191485 : ℝ);
      (244336109116 / 244336191485 : ℝ),
      (366503675384 / 244336191485 : ℝ)] := by
    rw [show P 10 = riccatiStep A B Q R (P 11) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 10)
        (by norm_num), hP11]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP9 : P 9 = !![
      (7818748796505 / 3909376076149 : ℝ),
      (3909375141060 / 3909376076149 : ℝ);
      (3909375141060 / 3909376076149 : ℝ),
      (5864063271180 / 3909376076149 : ℝ)] := by
    rw [show P 9 = riccatiStep A B Q R (P 10) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 9)
        (by norm_num), hP10]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP8 : P 8 = !![
      (125099991146881 / 62550006750061 : ℝ),
      (62549990355660 / 62550006750061 : ℝ);
      (62549990355660 / 62550006750061 : ℝ),
      (93824996701920 / 62550006750061 : ℝ)] := by
    rw [show P 8 = riccatiStep A B Q R (P 9) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 8)
        (by norm_num), hP9]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP7 : P 7 = !![
      (2001599874615849 / 1000799966377445 : ℝ),
      (1000799897835604 / 1000799966377445 : ℝ);
      (1000799897835604 / 1000799966377445 : ℝ),
      (1501199860153204 / 1000799966377445 : ℝ)] := by
    rw [show P 7 = riccatiStep A B Q R (P 8) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 7)
        (by norm_num), hP8]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP6 : P 6 = !![
      (32025597485760593 / 16012798772080861 : ℝ),
      (16012798697413980 / 16012798772080861 : ℝ);
      (16012798697413980 / 16012798772080861 : ℝ),
      (24019197925565128 / 16012798772080861 : ℝ)] := by
    rw [show P 6 = riccatiStep A B Q R (P 7) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 6)
        (by norm_num), hP7]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP5 : P 5 = !![
      (512409557572168697 / 256204779066000469 : ℝ),
      (256204779014261220 / 256204779066000469 : ℝ);
      (256204779014261220 / 256204779066000469 : ℝ),
      (384307168365396188 / 256204779066000469 : ℝ)] := by
    rw [show P 5 = riccatiStep A B Q R (P 6) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 5)
        (by norm_num), hP6]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP4 : P 4 = !![
      (8198552921357563169 / 4099276463354800205 : ℝ),
      (4099276460202763756 / 4099276463354800205 : ℝ);
      (4099276460202763756 / 4099276463354800205 : ℝ),
      (6148914692792871344 / 4099276463354800205 : ℝ)] := by
    rw [show P 4 = riccatiStep A B Q R (P 5) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 4)
        (by norm_num), hP5]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP3 : P 3 = !![
      (466821518698282545 / 233410759383485069 : ℝ),
      (830643271580340 / 830643271827349 : ℝ);
      (830643271580340 / 830643271827349 : ℝ),
      (350116138999042020 / 233410759383485069 : ℝ)] := by
    rw [show P 3 = riccatiStep A B Q R (P 4) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 3)
        (by norm_num), hP4]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP2 : P 2 = !![
      (2098829547985102913521 / 1049414774005198750141 : ℝ),
      (1049414773967407778940 / 1049414774005198750141 : ℝ);
      (1049414773967407778940 / 1049414774005198750141 : ℝ),
      (1574122160930593270680 / 1049414774005198750141 : ℝ)] := by
    rw [show P 2 = riccatiStep A B Q R (P 3) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 2)
        (by norm_num), hP3]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP1 : P 1 = !![
      (33581272767112825180569 / 16790636383597902112565 : ℝ),
      (16790636383597298476804 / 16790636383597902112565 : ℝ);
      (16790636383597298476804 / 16790636383597902112565 : ℝ),
      (25185954575295674821804 / 16790636383597902112565 : ℝ)] := by
    rw [show P 1 = riccatiStep A B Q R (P 2) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 1)
        (by norm_num), hP2]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hP0 : P 0 = !![
      (537300364273008372490433 / 268650182137076326825261 : ℝ),
      (268650182136580867100940 / 268650182137076326825261 : ℝ);
      (268650182136580867100940 / 268650182137076326825261 : ℝ),
      (402975273205282574059648 / 268650182137076326825261 : ℝ)] := by
    rw [show P 0 = riccatiStep A B Q R (P 1) from
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 (t := 0)
        (by norm_num), hP1]
    exact (ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hK0 : K 0 = !![
      (-134325091068614844268354 / 268650182137076326825261 : ℝ),
      (-268650182136992140509178 / 268650182137076326825261 : ℝ)] := by
    change lqrGain A B R (P 1) = _
    rw [hP1]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK1 : K 1 = !![
      (-8395318191839836942802 / 16790636383597902112565 : ℝ),
      (-16790636383497025583402 / 16790636383597902112565 : ℝ)] := by
    change lqrGain A B R (P 2) = _
    rw [hP2]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK2 : K 2 = !![
      (-1867286074652867250 / 3734572149484693061 : ℝ),
      (-3734572149277186410 / 3734572149484693061 : ℝ)] := by
    change lqrGain A B R (P 3) = _
    rw [hP3]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK3 : K 3 = !![
      (-116705379656676802 / 233410759383485069 : ℝ),
      (-233410759342004250 / 233410759383485069 : ℝ)] := by
    change lqrGain A B R (P 4) = _
    rw [hP4]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK4 : K 4 = !![
      (-2049638231201382274 / 4099276463354800205 : ℝ),
      (-4099276462691489466 / 4099276463354800205 : ℝ)] := by
    change lqrGain A B R (P 5) = _
    rw [hP5]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK5 : K 5 = !![
      (-128102389761177106 / 256204779066000469 : ℝ),
      (-256204778858265578 / 256204779066000469 : ℝ)] := by
    change lqrGain A B R (P 6) = _
    rw [hP6]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK6 : K 6 = !![
      (-8006399340574114 / 16012798772080861 : ℝ),
      (-16012798576858138 / 16012798772080861 : ℝ)] := by
    change lqrGain A B R (P 7) = _
    rw [hP7]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK7 : K 7 = !![
      (-500399943716402 / 1000799966377445 : ℝ),
      (-1000799911235402 / 1000799966377445 : ℝ)] := by
    change lqrGain A B R (P 8) = _
    rw [hP8]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK8 : K 8 = !![
      (-31274998157250 / 62550006750061 : ℝ),
      (-62550001524090 / 62550006750061 : ℝ)] := by
    change lqrGain A B R (P 9) = _
    rw [hP9]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK9 : K 9 = !![
      (-1954688780882 / 3909376076149 : ℝ),
      (-3909375700650 / 3909376076149 : ℝ)] := by
    change lqrGain A B R (P 10) = _
    rw [hP10]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK10 : K 10 = !![
      (-122168118754 / 244336191485 : ℝ),
      (-244335620826 / 244336191485 : ℝ)] := by
    change lqrGain A B R (P 11) = _
    rw [hP11]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK11 : K 11 = !![
      (-7635446386 / 15271157509 : ℝ),
      (-15270926858 / 15271157509 : ℝ)] := by
    change lqrGain A B R (P 12) = _
    rw [hP12]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK12 : K 12 = !![
      (-477212674 / 954488461 : ℝ),
      (-954455098 / 954488461 : ℝ)] := by
    change lqrGain A B R (P 13) = _
    rw [hP13]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK13 : K 13 = !![
      (-29830802 / 59659925 : ℝ),
      (-59658602 / 59659925 : ℝ)] := by
    change lqrGain A B R (P 14) = _
    rw [hP14]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK14 : K 14 = !![
      (-1865250 / 3729181 : ℝ),
      (-3727770 / 3729181 : ℝ)] := by
    change lqrGain A B R (P 15) = _
    rw [hP15]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK15 : K 15 = !![
      (-116402 / 233509 : ℝ),
      (-232650 / 233509 : ℝ)] := by
    change lqrGain A B R (P 16) = _
    rw [hP16]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK16 : K 16 = !![
      (-7234 / 14765 : ℝ),
      (-14586 / 14765 : ℝ)] := by
    change lqrGain A B R (P 17) = _
    rw [hP17]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK17 : K 17 = !![
      (-466 / 949 : ℝ),
      (-938 / 949 : ℝ)] := by
    change lqrGain A B R (P 18) = _
    rw [hP18]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK18 : K 18 = !![
      (-34 / 61 : ℝ),
      (-58 / 61 : ℝ)] := by
    change lqrGain A B R (P 19) = _
    rw [hP19]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hK19 : K 19 = !![
      (-2 / 5 : ℝ),
      (-2 / 5 : ℝ)] := by
    change lqrGain A B R (P 20) = _
    rw [hP20]
    exact (ch20_cart_gain _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  obtain ⟨-, -, -, -, -, -, -, hopt, -⟩ :=
    lqr_riccati_solution A B Q Q R 20 (by norm_num) posSemidef_one_zero_zero_zero
      posSemidef_one_zero_zero_zero ch20_cart_R_posDef x₀
  refine ⟨fun t ht => ?_, ?_, ?_, ?_, ?_, hK19, ?_, by norm_num [abs_lt], fun x u hx0 hx hc => ?_⟩
  · interval_cases t <;>
      simp [near, hK0, hK1, hK2, hK3, hK4, hK5, hK6, hK7, hK8, hK9, hK10, hK11, hK12, hK13,
        hK14] <;> norm_num [abs_lt]
  · simp [near, hK15]; norm_num [abs_lt]
  · simp [near, hK16]; norm_num [abs_lt]
  · simp [near, hK17]; norm_num [abs_lt]
  · simp [near, hK18]; norm_num [abs_lt]
  · rw [hP0]; norm_num [x₀, dotProduct, mulVec, Fin.sum_univ_two, abs_lt]
  · have hu : ∀ t < 20, u t = K t *ᵥ x t := (hopt x u hx0 hx).mp hc
    have hx0' : x 0 = ![1, 0] := hx0
    have hx1 : x 1 = ![
        (201487636602768904691084 / 268650182137076326825261 : ℝ),
        (-134325091068614844268354 / 268650182137076326825261 : ℝ)] := by
      rw [show x 1 = A *ᵥ x 0 + B *ᵥ u 0 from hx 0 (by norm_num),
        show u 0 = K 0 *ᵥ x 0 from hu 0 (by norm_num), hK0, hx0']
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx2 : x 2 = ![
        (83953181917120434948368 / 268650182137076326825261 : ℝ),
        (-100743818302682095217078 / 268650182137076326825261 : ℝ)] := by
      rw [show x 2 = A *ᵥ x 1 + B *ᵥ u 1 from hx 1 (by norm_num),
        show u 1 = K 1 *ᵥ x 1 from hu 1 (by norm_num), hK1, hx1]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx3 : x 3 = ![
        (740763369688598588640 / 15802951890416254519133 : ℝ),
        (-41976590962146422665898 / 268650182137076326825261 : ℝ)] := by
      rw [show x 3 = A *ᵥ x 2 + B *ᵥ u 2 from hx 2 (by norm_num),
        show u 2 = K 2 *ᵥ x 2 from hu 2 (by norm_num), hK2, hx2]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx4 : x 4 = ![
        (-11543562520327601372288 / 268650182137076326825261 : ℝ),
        (-6296488647921132092438 / 268650182137076326825261 : ℝ)] := by
      rw [show x 4 = A *ᵥ x 3 + B *ᵥ u 3 from hx 3 (by norm_num),
        show u 3 = K 3 *ᵥ x 3 from hu 3 (by norm_num), hK3, hx3]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx5 : x 5 = ![
        (-11805916215385922825504 / 268650182137076326825261 : ℝ),
        (5771781257804489186006 / 268650182137076326825261 : ℝ)] := by
      rw [show x 5 = A *ᵥ x 4 + B *ᵥ u 4 from hx 4 (by norm_num),
        show u 4 = K 4 *ᵥ x 4 from hu 4 (by norm_num), hK4, hx4]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx6 : x 6 = ![
        (-5968546525040076598336 / 268650182137076326825261 : ℝ),
        (347232830758070780490 / 15802951890416254519133 : ℝ)] := by
      rw [show x 6 = A *ᵥ x 5 + B *ᵥ u 5 from hx 5 (by norm_num),
        show u 5 = K 5 *ᵥ x 5 from hu 5 (by norm_num), hK5, hx5]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx7 : x 7 = ![
        (-1524930804826470030944 / 268650182137076326825261 : ℝ),
        (2984273317540009866454 / 268650182137076326825261 : ℝ)] := by
      rw [show x 7 = A *ᵥ x 6 + B *ᵥ u 6 from hx 6 (by norm_num),
        show u 6 = K 6 *ᵥ x 6 from hu 6 (by norm_num), hK6, hx6]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx8 : x 8 = ![
        (348438607291626049792 / 268650182137076326825261 : ℝ),
        (762465506696182295018 / 268650182137076326825261 : ℝ)] := by
      rw [show x 8 = A *ᵥ x 7 + B *ᵥ u 7 from hx 7 (by norm_num),
        show u 7 = K 7 *ᵥ x 7 from hu 7 (by norm_num), hK7, hx7]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx9 : x 9 = ![
        (642561755201288469600 / 268650182137076326825261 : ℝ),
        (-174219210876857455402 / 268650182137076326825261 : ℝ)] := by
      rw [show x 9 = A *ᵥ x 8 + B *ᵥ u 8 from hx 8 (by norm_num),
        show u 8 = K 8 *ᵥ x 8 from hu 8 (by norm_num), hK8, hx8]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx10 : x 10 = ![
        (394811641550076419648 / 268650182137076326825261 : ℝ),
        (-321281016425566644502 / 268650182137076326825261 : ℝ)] := by
      rw [show x 10 = A *ᵥ x 9 + B *ᵥ u 9 from hx 9 (by norm_num),
        show u 9 = K 9 *ᵥ x 9 from hu 9 (by norm_num), hK9, hx9]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx11 : x 11 = ![
        (135467829174479238944 / 268650182137076326825261 : ℝ),
        (-197406608325627716906 / 268650182137076326825261 : ℝ)] := by
      rw [show x 11 = A *ᵥ x 10 + B *ᵥ u 10 from hx 10 (by norm_num),
        show u 10 = K 10 *ᵥ x 10 from hu 10 (by norm_num), hK10, hx10]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx12 : x 12 = ![
        (2896664042006129536 / 268650182137076326825261 : ℝ),
        (-67735721939318501910 / 268650182137076326825261 : ℝ)] := by
      rw [show x 12 = A *ᵥ x 11 + B *ᵥ u 11 from hx 11 (by norm_num),
        show u 11 = K 11 *ᵥ x 11 from hu 11 (by norm_num), hK11, hx11]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx13 : x 13 = ![
        (-31696498865093963296 / 268650182137076326825261 : ℝ),
        (-1450603874881683754 / 268650182137076326825261 : ℝ)] := by
      rw [show x 13 = A *ᵥ x 12 + B *ᵥ u 12 from hx 12 (by norm_num),
        show u 12 = K 12 *ᵥ x 12 from hu 12 (by norm_num), hK12, hx12]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx14 : x 14 = ![
        (-24497469162921477952 / 268650182137076326825261 : ℝ),
        (15848663279226654442 / 268650182137076326825261 : ℝ)] := by
      rw [show x 14 = A *ᵥ x 13 + B *ᵥ u 13 from hx 13 (by norm_num),
        show u 13 = K 13 *ᵥ x 13 from hu 13 (by norm_num), hK13, hx13]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx15 : x 15 = ![
        (-10443605754801034080 / 268650182137076326825261 : ℝ),
        (12259063537014233302 / 268650182137076326825261 : ℝ)] := by
      rw [show x 15 = A *ᵥ x 14 + B *ᵥ u 14 from hx 14 (by norm_num),
        show u 14 = K 14 *ᵥ x 14 from hu 14 (by norm_num), hK14, hx14]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx16 : x 16 = ![
        (-1688506807622763008 / 268650182137076326825261 : ℝ),
        (5251134357342308842 / 268650182137076326825261 : ℝ)] := by
      rw [show x 16 = A *ᵥ x 15 + B *ᵥ u 15 from hx 15 (by norm_num),
        show u 15 = K 15 *ᵥ x 15 from hu 15 (by norm_num), hK15, hx15]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx17 : x 17 = ![
        (1382526381759781216 / 268650182137076326825261 : ℝ),
        (890932021422779606 / 268650182137076326825261 : ℝ)] := by
      rw [show x 17 = A *ᵥ x 16 + B *ᵥ u 16 from hx 16 (by norm_num),
        show u 16 = K 16 *ᵥ x 16 from hu 16 (by norm_num), hK16, hx16]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx18 : x 18 = ![
        (1493715763564739264 / 268650182137076326825261 : ℝ),
        (-668553257812863510 / 268650182137076326825261 : ℝ)] := by
      rw [show x 18 = A *ᵥ x 17 + B *ᵥ u 17 from hx 17 (by norm_num),
        show u 17 = K 17 *ᵥ x 17 from hu 17 (by norm_num), hK17, hx17]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx19 : x 19 = ![
        (726717858144867136 / 268650182137076326825261 : ℝ),
        (-865442553026880746 / 268650182137076326825261 : ℝ)] := by
      rw [show x 19 = A *ᵥ x 18 + B *ᵥ u 18 from hx 18 (by norm_num),
        show u 18 = K 18 *ᵥ x 18 from hu 18 (by norm_num), hK18, hx18]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hx20 : x 20 = ![
        (-110979755905610888 / 268650182137076326825261 : ℝ),
        (-809952675074075302 / 268650182137076326825261 : ℝ)] := by
      rw [show x 20 = A *ᵥ x 19 + B *ᵥ u 19 from hx 19 (by norm_num),
        show u 19 = K 19 *ᵥ x 19 from hu 19 (by norm_num), hK19, hx19]
      ext i; fin_cases i <;> norm_num [A, B, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    have hu0' : u 0 = ![
        (-134325091068614844268354 / 268650182137076326825261 : ℝ)] := by
      rw [show u 0 = K 0 *ᵥ x 0 from hu 0 (by norm_num), hK0, hx0']
      ext i; fin_cases i; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    have hu1' : u 1 = ![
        (33581272765932749051276 / 268650182137076326825261 : ℝ)] := by
      rw [show u 1 = K 1 *ᵥ x 1 from hu 1 (by norm_num), hK1, hx1]
      ext i; fin_cases i; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    have hu2' : u 2 = ![
        (58767227340535672551180 / 268650182137076326825261 : ℝ)] := by
      rw [show u 2 = K 2 *ᵥ x 2 from hu 2 (by norm_num), hK2, hx2]
      ext i; fin_cases i; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    have hu3' : u 3 = ![
        (35680102314225290573460 / 268650182137076326825261 : ℝ)] := by
      rw [show u 3 = K 3 *ᵥ x 3 from hu 3 (by norm_num), hK3, hx3]
      ext i; fin_cases i; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    have hu4' : u 4 = ![
        (12068269905725621278444 / 268650182137076326825261 : ℝ)] := by
      rw [show u 4 = K 4 *ᵥ x 4 from hu 4 (by norm_num), hK4, hx4]
      ext i; fin_cases i; norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t h1 h2 => ?_⟩
    rotate_right
    · interval_cases t <;>
        simp [hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hx19, hx20] <;>
        norm_num [abs_lt]
    all_goals norm_num [hx0', hx1, hx2, hx3, hx4, hx5, hu0', hu1', hu2', hu3', hu4', abs_lt]

/-- `l20:thm:ltv` Time-varying LQR: for `x(t + 1) = A_t x(t) + B_t u(t)` with cost
`∑_{t=0}^{N-1} (x(t)ᵀQ_t x(t) + u(t)ᵀR_t u(t)) + x(N)ᵀQ_f x(N)`, `Q_t = Q_tᵀ ≥ 0`,
`R_t = R_tᵀ > 0` for every `t`, `Q_f = Q_fᵀ ≥ 0`, the value functions are `V_t(z) = zᵀP_t z` with
`P_N = Q_f` and `P_t = Q_t + A_tᵀP_{t+1}A_t - A_tᵀP_{t+1}B_t(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`;
the unique optimal input is `u⋆(t) = K_t x(t)` with
`K_t = -(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: the same approved definitions as l20:thm:riccati with time-indexed data; the hypotheses on
`Q_t`, `R_t` are for every `t` (only `t < N` matter); the horizon is `N ≥ 1` (standing); "unique
optimal input" is the standing reading. -/
theorem ltv (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : Fin n → ℝ) :
    let P := riccatiSeq A B Q R Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain (A t) (B t) (R t) (P (t + 1))
    let V := lqrValue A B Q R Qf N
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost Q R Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t))) +
          x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    P N = Qf ∧
    (∀ t < N, P t = Q t + (A t)ᵀ * P (t + 1) * A t -
      (A t)ᵀ * P (t + 1) * B t * (R t + (B t)ᵀ * P (t + 1) * B t)⁻¹ * (B t)ᵀ * P (t + 1) * A t) ∧
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z)) ∧
    (∀ t < N, K t = -((R t + (B t)ᵀ * P (t + 1) * B t)⁻¹ * (B t)ᵀ * P (t + 1) * A t)) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) ∧ lqrCost Q R Qf 0 N x u = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) →
      (lqrCost Q R Qf 0 N x u = V 0 x₀ ↔ ∀ t < N, u t = K t *ᵥ x t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) :=
  LinearSystems.lqr_riccati_solution_ltv A B Q R Qf N _hN hQ hR hQf x₀

/-- `l20:def:tracking` The LQR tracking problem: given desired states `x̄_0, …, x̄_N` and inputs
`ū_0, …, ū_{N-1}`, minimize
`J(U) = ∑_{t=0}^{N-1} ((x(t) - x̄_t)ᵀQ(x(t) - x̄_t) + (u(t) - ū_t)ᵀR(u(t) - ū_t))
+ (x(N) - x̄_N)ᵀQ_f(x(N) - x̄_N)` subject to `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`.
DECISION: the tracking cost is the approved `lqrCost` of the deviations `x - x̄`, `u - ū`; the
problem's optimal cost is the infimum over trajectories from `x₀`, written out (no new
definition). -/
theorem tracking_spec (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (xb x : ℕ → Fin n → ℝ) (ub u : ℕ → Fin m → ℝ) :
    lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) =
      (∑ t ∈ Finset.range N, ((x t - xb t) ⬝ᵥ (Q *ᵥ (x t - xb t)) +
        (u t - ub t) ⬝ᵥ (R *ᵥ (u t - ub t)))) + (x N - xb N) ⬝ᵥ (Qf *ᵥ (x N - xb N)) :=
  LinearSystems.lqrCost_tracking_eq Q Qf R N xb x ub u

/-- `l20:thm:tracking` LQR tracking: the value functions of the tracking problem are
`V_t(z) = zᵀP_t z + 2q_tᵀz + r_t`, with `P_t`, `K_t` those of l20:thm:riccati and, with
`S_t = R + BᵀP_{t+1}B`, `q_N = -Q_f x̄_N`, `r_N = x̄_Nᵀ Q_f x̄_N`, and for `t = N - 1, …, 0`
`q_t = -Qx̄_t + (A + BK_t)ᵀq_{t+1} - K_tᵀRū_t`,
`r_t = x̄_tᵀQx̄_t + ū_tᵀRū_t + r_{t+1} - g_tᵀS_t⁻¹g_t`, `g_t = Bᵀq_{t+1} - Rū_t`; the unique optimal
input is `u(t) = K_t x(t) + κ_t`, `κ_t = -S_t⁻¹g_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀ + 2q_0ᵀx₀ + r_0`.
DECISION: the tracking value function `V_t(z)` is the infimum of the tracking cost-to-go from
`(t, z)` (written out with `lqrCost` of the deviations); `q`, `r` are any sequences satisfying the
recursion (they are then unique); the hypotheses of l20:thm:riccati are assumed; "unique optimal
input" is the standing reading. -/
theorem tracking (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (x₀ : Fin n → ℝ)
    (xb : ℕ → Fin n → ℝ) (ub : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) (r : ℕ → ℝ) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let g : ℕ → Fin m → ℝ := fun t => Bᵀ *ᵥ q (t + 1) - R *ᵥ ub t
    let κ : ℕ → Fin m → ℝ := fun t => -((S t)⁻¹ *ᵥ g t)
    let V : ℕ → (Fin n → ℝ) → ℝ := fun t z =>
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub)}
    q N = -(Qf *ᵥ xb N) → r N = xb N ⬝ᵥ (Qf *ᵥ xb N) →
    (∀ t < N, q t = -(Q *ᵥ xb t) + (A + B * K t)ᵀ *ᵥ q (t + 1) - (K t)ᵀ *ᵥ (R *ᵥ ub t)) →
    (∀ t < N, r t = xb t ⬝ᵥ (Q *ᵥ xb t) + ub t ⬝ᵥ (R *ᵥ ub t) + r (t + 1) -
      g t ⬝ᵥ ((S t)⁻¹ *ᵥ g t)) →
    (∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) + 2 * (q t ⬝ᵥ z) + r t) ∧
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ →
      (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) = V 0 x₀ ↔
        ∀ t < N, u t = K t *ᵥ x t + κ t)) ∧
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) + 2 * (q 0 ⬝ᵥ x₀) + r 0 :=
  LinearSystems.lqr_tracking A B Q Qf R N _hN hQ hQf hR x₀ xb ub q r

end LinearSystemsBook.Ch20

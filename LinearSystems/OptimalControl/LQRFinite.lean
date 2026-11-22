/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.OptimalControl.Riccati

/-!
# LQRFinite

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 20 statements (`LinearSystemsBook/Ch20.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `lqrCost` (book l20:def:lqr, l20:def:value; module
`OptimalControl/LQRFinite`): the LQR cost (cost-to-go from time `t`) of a state sequence `x` and an
input sequence `u` over the horizon `N`,
`∑_{j=t}^{N-1} (x(j)ᵀQ_j x(j) + u(j)ᵀR_j u(j)) + x(N)ᵀQ_f x(N)`.
DECISION: the weights are time-indexed (`Q R : ℕ → Matrix`), so the time-varying cost of
l20:thm:ltv is the same object and the constant weights of l20:def:lqr are `fun _ => Q`; signals
are `ℕ`-indexed sequences, of which only the values at `t, …, N` (inputs `t, …, N - 1`) enter. -/
def lqrCost (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (t N : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : ℝ :=
  (∑ j ∈ Finset.Ico t N, (x j ⬝ᵥ (Q j *ᵥ x j) + u j ⬝ᵥ (R j *ᵥ u j))) + x N ⬝ᵥ (Qf *ᵥ x N)

/-- Dictionary entry `lqrValue` (book l20:def:value; module `OptimalControl/LQRFinite`): the
value function `V_t(z)`, the infimum of the LQR cost-to-go from state `z` at time `t` over all input
sequences, the states obeying `x(t) = z`, `x(j + 1) = A_j x(j) + B_j u(j)` for `j = t, …, N - 1`.
DECISION: the infimum is `sInf` over the set of attainable costs (the approved discrete-time LTV
solution convention, `conv-dtltv-solution`, on `ℕ`); it is meaningful for `t ≤ N` and
nonnegative weights (the set is then nonempty and bounded below by `0`). -/
noncomputable def lqrValue (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N t : ℕ) (z : Fin n → ℝ) : ℝ :=
  sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
    (∀ j ∈ Finset.Ico t N, x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) ∧ c = lqrCost Q R Qf t N x u}

/-- Dictionary entry `lqrGain` (book l20:thm:riccati, l20:thm:ltv; module
`OptimalControl/LQRFinite`): the LQR gain `K = -(R + BᵀPB)⁻¹BᵀPA` computed from the next Riccati
matrix `P = P_{t+1}`. -/
noncomputable def lqrGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A)

/-- Helper (no book label, l20:thm:riccati): moving a matrix across the dot product. -/
lemma lqr_dot_mulVec_left {k l : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) (a : Fin l → ℝ)
    (w : Fin k → ℝ) : (G *ᵥ a) ⬝ᵥ w = a ⬝ᵥ (Gᵀ *ᵥ w) := by
  rw [mulVec_transpose, dotProduct_comm a, ← dotProduct_mulVec, dotProduct_comm]

/-- Helper (no book label, l20:thm:riccati): a bilinear form with both arguments mapped. -/
lemma lqr_bil {k l l' : ℕ} (G : Matrix (Fin k) (Fin l) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin l') ℝ) (a : Fin l → ℝ) (b : Fin l' → ℝ) :
    (G *ᵥ a) ⬝ᵥ (M *ᵥ (H *ᵥ b)) = a ⬝ᵥ ((Gᵀ * M * H) *ᵥ b) := by
  rw [lqr_dot_mulVec_left, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l20:thm:riccati): swapping the arguments of a bilinear form. -/
lemma lqr_dot_swap {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (a : Fin k → ℝ) (b : Fin l → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (Mᵀ *ᵥ a) := by
  rw [dotProduct_comm, lqr_dot_mulVec_left]

/-- Helper (no book label, l20:thm:riccati): expanding a quadratic form of a sum of images. -/
lemma lqr_qf_add {k l l' : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hM : Mᵀ = M)
    (G : Matrix (Fin k) (Fin l) ℝ) (H : Matrix (Fin k) (Fin l') ℝ) (a : Fin l → ℝ)
    (b : Fin l' → ℝ) :
    (G *ᵥ a + H *ᵥ b) ⬝ᵥ (M *ᵥ (G *ᵥ a + H *ᵥ b)) =
      a ⬝ᵥ ((Gᵀ * M * G) *ᵥ a) + 2 * (a ⬝ᵥ ((Gᵀ * M * H) *ᵥ b)) +
        b ⬝ᵥ ((Hᵀ * M * H) *ᵥ b) := by
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, lqr_bil, lqr_bil, lqr_bil,
    lqr_bil, lqr_dot_swap (Hᵀ * M * G) b a]
  simp only [transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  ring

/-- Helper (no book label, l20:thm:riccati, l20:pro:joseph): with `S = R + BᵀPB` invertible and
`K = lqrGain A B R P`, `SK = -BᵀPA` and the two equivalent forms of the Riccati step. -/
lemma riccatiStep_eq_gain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hS : IsUnit (R + Bᵀ * P * B).det) :
    (R + Bᵀ * P * B) * lqrGain A B R P = -(Bᵀ * P * A) ∧
    riccatiStep A B Q R P = Q + Aᵀ * P * (A + B * lqrGain A B R P) ∧
    riccatiStep A B Q R P = Q + (lqrGain A B R P)ᵀ * R * lqrGain A B R P +
      (A + B * lqrGain A B R P)ᵀ * P * (A + B * lqrGain A B R P) := by
  set S := R + Bᵀ * P * B with hSdef
  set K := lqrGain A B R P with hK
  have hSK : S * K = -(Bᵀ * P * A) := by
    rw [hK, lqrGain, Matrix.mul_neg, hSdef]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hS, Matrix.one_mul]
  have hJ1 : riccatiStep A B Q R P = Q + Aᵀ * P * (A + B * K) := by
    rw [riccatiStep, hK, lqrGain]
    simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
    abel
  refine ⟨hSK, hJ1, ?_⟩
  have h0 : R * K + Bᵀ * P * (A + B * K) = 0 := by
    have : R * K + Bᵀ * P * (A + B * K) = S * K + Bᵀ * P * A := by
      simp only [hSdef, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [this, hSK, neg_add_cancel]
  have e : Q + Kᵀ * R * K + (A + B * K)ᵀ * P * (A + B * K) =
      Q + Aᵀ * P * (A + B * K) + Kᵀ * (R * K + Bᵀ * P * (A + B * K)) := by
    simp only [transpose_add, transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  rw [e, h0, Matrix.mul_zero, add_zero, hJ1]

/-- Helper (no book label, l20:thm:riccati): completing the square in one step of the LQR
recursion: `xᵀQx + uᵀRu + (Ax + Bu)ᵀP(Ax + Bu) = xᵀP⁺x + (u - Kx)ᵀS(u - Kx)` with
`P⁺ = riccatiStep A B Q R P`, `S = R + BᵀPB`, `K = lqrGain A B R P`. -/
lemma lqr_step_identity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hR : Rᵀ = R) (hP : Pᵀ = P) (hS : IsUnit (R + Bᵀ * P * B).det) (x : Fin n → ℝ)
    (u : Fin m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (riccatiStep A B Q R P *ᵥ x) +
        (u - lqrGain A B R P *ᵥ x) ⬝ᵥ ((R + Bᵀ * P * B) *ᵥ (u - lqrGain A B R P *ᵥ x)) := by
  obtain ⟨hSK, -, hJ2⟩ := riccatiStep_eq_gain A B Q R P hS
  set K := lqrGain A B R P with hK
  set F := A + B * K with hF
  obtain ⟨v, rfl⟩ : ∃ v, u = K *ᵥ x + v := ⟨u - K *ᵥ x, by abel⟩
  have hAx : A *ᵥ x + B *ᵥ (K *ᵥ x + v) = F *ᵥ x + B *ᵥ v := by
    rw [hF, mulVec_add, add_mulVec, mulVec_mulVec]; abel
  have hX : Kᵀ * R + Fᵀ * (P * B) = 0 := by
    have h0 : R * K + Bᵀ * P * F = 0 := by
      have : R * K + Bᵀ * P * F = (R + Bᵀ * P * B) * K + Bᵀ * P * A := by
        simp only [hF, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      rw [this, hSK, neg_add_cancel]
    have := congrArg transpose h0
    simp only [transpose_add, transpose_mul, transpose_transpose, hR, hP, transpose_zero,
      Matrix.mul_assoc] at this
    exact this
  have e1 := lqr_qf_add R hR K 1 x v
  have e2 := lqr_qf_add P hP F B x v
  rw [one_mulVec] at e1
  rw [hAx, e1, e2, add_sub_cancel_left, hJ2]
  have e5 : x ⬝ᵥ ((Kᵀ * R) *ᵥ v) + x ⬝ᵥ ((Fᵀ * (P * B)) *ᵥ v) = 0 := by
    rw [← dotProduct_add, ← add_mulVec, hX, zero_mulVec, dotProduct_zero]
  simp only [add_mulVec, dotProduct_add, transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc] at e5 ⊢
  linear_combination 2 * e5

section Seq

variable (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
  (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
  (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ)

/-- Helper (no book label, l20:thm:riccati): the terminal value `P_N = Q_f`. -/
lemma riccatiSeq_self : riccatiSeq A B Q R Qf N N = Qf := by
  rw [riccatiSeq]; simp

/-- Helper (no book label, l20:thm:riccati): one backward step of the Riccati recursion. -/
lemma riccatiSeq_of_lt {t : ℕ} (ht : t < N) :
    riccatiSeq A B Q R Qf N t =
      riccatiStep (A t) (B t) (Q t) (R t) (riccatiSeq A B Q R Qf N (t + 1)) := by
  rw [riccatiSeq]; simp [ht]

/-- Helper (no book label, l20:thm:riccati): a real positive semidefinite matrix is symmetric. -/
lemma lqr_transpose_of_psd {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosSemidef) :
    Mᵀ = M :=
  (conjTranspose_eq_transpose_of_trivial M).symm.trans h.1

/-- Helper (no book label, l20:thm:riccati): congruence preserves positive semidefiniteness. -/
lemma lqr_psd_conj {k l : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosSemidef)
    (G : Matrix (Fin k) (Fin l) ℝ) : (Gᵀ * M * G).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using h.conjTranspose_mul_mul_same G

/-- Helper (no book label, l20:thm:riccati): `wᵀSw ≥ 0` for positive definite `S`. -/
lemma lqr_res_nonneg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (w : Fin k → ℝ) :
    0 ≤ w ⬝ᵥ (S *ᵥ w) := by
  simpa using hS.posSemidef.dotProduct_mulVec_nonneg w

/-- Helper (no book label, l20:thm:riccati): `wᵀSw = 0` iff `w = 0`, for positive definite `S`. -/
lemma lqr_res_eq_zero {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) (w : Fin k → ℝ) :
    w ⬝ᵥ (S *ᵥ w) = 0 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra hw
  have := hS.dotProduct_mulVec_pos hw
  simp only [star_trivial] at this
  linarith

variable {A B Q R Qf N}

/-- Helper (no book label, l20:thm:riccati): every `P_t`, `t ≤ N`, is positive semidefinite. -/
lemma riccatiSeq_posSemidef (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) : ∀ t ≤ N, (riccatiSeq A B Q R Qf N t).PosSemidef := by
  suffices h : ∀ k t, t + k = N → (riccatiSeq A B Q R Qf N t).PosSemidef from
    fun t ht => h (N - t) t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    obtain rfl : t = N := by omega
    rw [riccatiSeq_self]; exact hQf
  | succ k ih =>
    intro t ht
    have hP1 := ih (t + 1) (by omega)
    have hS : (R t + (B t)ᵀ * riccatiSeq A B Q R Qf N (t + 1) * B t).PosDef :=
      (hR t).add_posSemidef (lqr_psd_conj hP1 _)
    rw [riccatiSeq_of_lt A B Q R Qf N (by omega : t < N),
      (riccatiStep_eq_gain _ _ (Q t) _ _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')).2.2]
    exact ((hQ t).add (lqr_psd_conj (hR t).posSemidef _)).add (lqr_psd_conj hP1 _)

/-- Helper (no book label, l20:thm:riccati): `R_t + B_tᵀP_{t+1}B_t > 0` for `t < N`. -/
lemma riccatiSeq_gain_posDef (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t < N) :
    (R t + (B t)ᵀ * riccatiSeq A B Q R Qf N (t + 1) * B t).PosDef :=
  (hR t).add_posSemidef (lqr_psd_conj (riccatiSeq_posSemidef hQ hR hQf (t + 1) ht) _)

/-- Helper (no book label, l20:thm:riccati): peeling the first stage off the cost-to-go. -/
lemma lqrCost_succ {t : ℕ} (ht : t < N) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    lqrCost Q R Qf t N x u =
      x t ⬝ᵥ (Q t *ᵥ x t) + u t ⬝ᵥ (R t *ᵥ u t) + lqrCost Q R Qf (t + 1) N x u := by
  unfold lqrCost; rw [Finset.sum_eq_sum_Ico_succ_bot ht]; ring

/-- Helper (no book label, l20:thm:riccati): the cost-to-go of any trajectory is
`x(t)ᵀP_t x(t) + ∑_{j=t}^{N-1} (u(j) - K_j x(j))ᵀS_j(u(j) - K_j x(j))`. -/
lemma lqrCost_eq_riccati (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t ≤ N) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) :
    lqrCost Q R Qf t N x u = x t ⬝ᵥ (riccatiSeq A B Q R Qf N t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j) ⬝ᵥ
          ((R j + (B j)ᵀ * riccatiSeq A B Q R Qf N (j + 1) * B j) *ᵥ
            (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j)) := by
  suffices h : ∀ k t, t + k = N → (∀ j, t ≤ j → j < N → x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) →
      lqrCost Q R Qf t N x u = x t ⬝ᵥ (riccatiSeq A B Q R Qf N t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j) ⬝ᵥ
          ((R j + (B j)ᵀ * riccatiSeq A B Q R Qf N (j + 1) * B j) *ᵥ
            (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j)) from
    h (N - t) t (by omega) hx
  intro k
  induction k with
  | zero =>
    intro t ht _
    obtain rfl : t = N := by omega
    simp [lqrCost, riccatiSeq_self]
  | succ k ih =>
    intro t ht hx
    have htN : t < N := by omega
    have hP1 := riccatiSeq_posSemidef (A := A) (B := B) hQ hR hQf (t + 1) htN
    have hS := riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf htN
    have e := lqr_step_identity (A t) (B t) (Q t) (R t) (riccatiSeq A B Q R Qf N (t + 1))
      (lqr_transpose_of_psd (hR t).posSemidef) (lqr_transpose_of_psd hP1)
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne') (x t) (u t)
    rw [lqrCost_succ htN, ih (t + 1) (by omega) (fun j hj hj' => hx j (by omega) hj'),
      hx t le_rfl htN, Finset.sum_eq_sum_Ico_succ_bot htN,
      riccatiSeq_of_lt A B Q R Qf N htN]
    linear_combination e

/-- Helper (no book label, l20:thm:riccati): a trajectory of `x(j + 1) = f_j(x(j))`, `j ≥ t`, from
`x(t) = z` exists. -/
lemma lqr_traj_exists (f : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℕ) (z : Fin n → ℝ) :
    ∃ x : ℕ → Fin n → ℝ, x t = z ∧ ∀ j, t ≤ j → x (j + 1) = f j (x j) := by
  let y : ℕ → Fin n → ℝ := fun k => Nat.rec (motive := fun _ => Fin n → ℝ) z
    (fun k yk => f (t + k) yk) k
  refine ⟨fun j => y (j - t), by simp [y], fun j hj => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = t + k := ⟨j - t, by omega⟩
  simp only [show t + k + 1 - t = k + 1 by omega, show t + k - t = k by omega, y]

/-- Helper (no book label, l20:thm:riccati): the closed-loop trajectory `u(j) = K_j x(j)` from
`x(t) = z` exists. -/
lemma lqr_feedback_traj (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) (z : Fin n → ℝ) :
    ∃ x : ℕ → Fin n → ℝ, x t = z ∧
      ∀ j, t ≤ j → x (j + 1) = A j *ᵥ x j + B j *ᵥ (K j *ᵥ x j) :=
  lqr_traj_exists (fun j v => A j *ᵥ v + B j *ᵥ (K j *ᵥ v)) t z

/-- Helper (no book label, l20:thm:riccati): `V_t(z) = zᵀP_t z` for `t ≤ N`. -/
lemma lqrValue_eq_riccati (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t ≤ N) (z : Fin n → ℝ) :
    lqrValue A B Q R Qf N t z = z ⬝ᵥ (riccatiSeq A B Q R Qf N t *ᵥ z) := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj A B
      (fun j => lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1))) t z
    refine ⟨x, _, hx0, fun j hj => hx j (Finset.mem_Ico.mp hj).1, ?_⟩
    rw [lqrCost_eq_riccati hQ hR hQf ht x _ (fun j h1 _ => hx j h1), hx0]
    simp
  · rintro c ⟨x, u, hx0, hx, rfl⟩
    rw [lqrCost_eq_riccati hQ hR hQf ht x u
      (fun j h1 h2 => hx j (Finset.mem_Ico.mpr ⟨h1, h2⟩)), hx0]
    have := Finset.sum_nonneg (s := Finset.Ico t N) (fun j hj =>
      lqr_res_nonneg (riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf (Finset.mem_Ico.mp hj).2)
        (u j - lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j))
    linarith

/-- Helper (no book label, l20:thm:riccati): a trajectory from `(t, x(t))` attains `V_t(x(t))` iff
`u(j) = K_j x(j)` for `t ≤ j < N`. -/
lemma lqrCost_eq_value_iff (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (hQf : Qf.PosSemidef) {t : ℕ} (ht : t ≤ N) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A j *ᵥ x j + B j *ᵥ u j) :
    lqrCost Q R Qf t N x u = lqrValue A B Q R Qf N t (x t) ↔
      ∀ j, t ≤ j → j < N →
        u j = lqrGain (A j) (B j) (R j) (riccatiSeq A B Q R Qf N (j + 1)) *ᵥ x j := by
  rw [lqrCost_eq_riccati hQ hR hQf ht x u hx, lqrValue_eq_riccati hQ hR hQf ht, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      lqr_res_nonneg
        (riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf (Finset.mem_Ico.mp hj).2) _)]
  refine ⟨fun h j h1 h2 => ?_, fun h j hj => ?_⟩
  · have := (lqr_res_eq_zero (riccatiSeq_gain_posDef (A := A) (B := B) hQ hR hQf h2) _).mp
      (h j (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    exact sub_eq_zero.mp this
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    rw [← h j h1 h2, sub_self]
    simp

end Seq

/-- `l20:def:lqr` The finite-horizon LQR problem: for the input sequence `U = (u(0), …, u(N-1))`
and the resulting states `x(0) = x₀, …, x(N)`, the LQR cost is
`J(U) = ∑_{t=0}^{N-1} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)`, and the optimal cost `J⋆` is its
least value over `U`.
DECISION: `J(U)` is the approved `lqrCost (fun _ => Q) (fun _ => R) Q_f 0 N x u` of the trajectory
`(x, u)`; `J⋆` is the approved `lqrValue … N 0 x₀` (an infimum: existence and uniqueness of the
minimizer are l20:thm:riccati); "the minimizing sequence `u⋆`" and "optimal cost" are names; the
definition's hypotheses (`N ≥ 1`, `Q, Q_f ≥ 0`, `R > 0`) are carried, though the identities do not
need them. -/
theorem lqr_problem_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u =
        (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x N ⬝ᵥ (Qf *ᵥ x N)) ∧
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 0 x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t < N, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u} := by
  refine ⟨fun x u => by simp only [lqrCost, Finset.range_eq_Ico], ?_⟩
  unfold lqrValue
  simp only [Finset.mem_Ico, zero_le, true_and]

/-- `l20:def:value` The value function `V_t(z)`, for `t = 0, …, N` and `z ∈ ℝⁿ`: the infimum,
over `u(t), …, u(N - 1)`, of `∑_{j=t}^{N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(N)ᵀQ_f x(N)` subject to
`x(t) = z` and `x(j + 1) = Ax(j) + Bu(j)` for `j = t, …, N - 1`.
DECISION: `V_t` is the approved `lqrValue` at constant data; stated as its unfolding for
`t ≤ N`. -/
theorem lqrValue_const_eq_sInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N t : ℕ) (_ht : t ≤ N)
    (z : Fin n → ℝ) :
    lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        c = (∑ j ∈ Finset.Ico t N, (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
          x N ⬝ᵥ (Qf *ᵥ x N)} := by
  unfold lqrValue lqrCost
  simp only [Finset.mem_Ico, and_imp]

/-- `l20:thm:bellman` Principle of optimality (Bellman equation): for every `z` and every
`t = N - 1, …, 0`, `V_t(z) = zᵀQz + inf_w (wᵀRw + V_{t+1}(Az + Bw))`, with `V_N(z) = zᵀQ_f z`;
an input sequence from `(t, z)` attains `V_t(z)` iff `u(t)` attains the infimum and
`u(t + 1), …, u(N - 1)` attain `V_{t+1}(x(t + 1))` from `x(t + 1) = Az + Bu(t)`.
DECISION: the standing weights hypotheses (`Q, Q_f ≥ 0`, `R > 0`) are assumed; the infimum over
`w` is `⨅ w`; "attains" means the cost of the trajectory equals the value (resp. the expression at
`u(t)` equals the infimum); trajectories from `(t, z)` follow the standing convention. -/
theorem lqrValue_bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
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
        lqrCost (fun _ => Q) (fun _ => R) Qf (t + 1) N x u = V (t + 1) (x (t + 1)))) := by
  intro V
  set P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N with hPdef
  have hQ' : ∀ _ : ℕ, Q.PosSemidef := fun _ => hQ
  have hR' : ∀ _ : ℕ, R.PosDef := fun _ => hR
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) :=
    fun t ht z => lqrValue_eq_riccati hQ' hR' hQf ht z
  have key : ∀ t < N, ∀ z w, w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w) =
      z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
        (w - lqrGain A B R (P (t + 1)) *ᵥ z) ⬝ᵥ
          ((R + Bᵀ * P (t + 1) * B) *ᵥ (w - lqrGain A B R (P (t + 1)) *ᵥ z)) := by
    intro t ht z w
    have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
    have e := lqr_step_identity A B Q R (P (t + 1)) (lqr_transpose_of_psd hR.posSemidef)
      (lqr_transpose_of_psd (riccatiSeq_posSemidef hQ' hR' hQf (t + 1) ht))
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne') z w
    have hP : P t = riccatiStep A B Q R (P (t + 1)) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N ht
    rw [hval (t + 1) ht, hP]
    linear_combination e
  have hinf : ∀ t < N, ∀ z, (⨅ w : Fin m → ℝ, (w ⬝ᵥ (R *ᵥ w) + V (t + 1) (A *ᵥ z + B *ᵥ w))) =
      z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) := by
    intro t ht z
    have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
    simp_rw [key t ht z]
    apply le_antisymm
    · refine (ciInf_le ⟨z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z), ?_⟩
        (lqrGain A B R (P (t + 1)) *ᵥ z)).trans ?_
      · rintro c ⟨w, rfl⟩
        have := lqr_res_nonneg hS (w - lqrGain A B R (P (t + 1)) *ᵥ z)
        dsimp only
        linarith
      · simp
    · exact le_ciInf fun w => by
        have := lqr_res_nonneg hS (w - lqrGain A B R (P (t + 1)) *ᵥ z)
        linarith
  refine ⟨fun z => by rw [hval N le_rfl, hPdef, riccatiSeq_self], fun t ht z => ?_,
    fun t ht z x u hx0 hx => ?_⟩
  · rw [hinf t ht z, hval t ht.le]; ring
  · have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
    have c0 := lqrCost_eq_riccati hQ' hR' hQf ht.le x u hx
    have c1 := lqrCost_eq_riccati hQ' hR' hQf (Nat.succ_le_of_lt ht) x u
      (fun j hj hj' => hx j (by omega) hj')
    rw [Finset.sum_eq_sum_Ico_succ_bot ht, hx0] at c0
    have k1 := key t ht z (u t)
    have hr := lqr_res_nonneg hS (u t - lqrGain A B R (P (t + 1)) *ᵥ z)
    have hsum := Finset.sum_nonneg (s := Finset.Ico (t + 1) N) (fun j hj =>
      lqr_res_nonneg (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf
        (Finset.mem_Ico.mp hj).2)
        (u j - lqrGain A B R (P (j + 1)) *ᵥ x j))
    rw [hinf t ht z, k1, hval t ht.le, hval (t + 1) ht, c0, c1]
    constructor
    · intro h
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      linarith

/-- `l20:lem:quadmin` Minimizing a quadratic: for `S = Sᵀ > 0`, `b ∈ ℝᵐ`, `c ∈ ℝ`, the function
`f(w) = wᵀSw + 2bᵀw + c` has the unique minimizer `w⋆ = -S⁻¹b`, with minimum value
`f(w⋆) = c - bᵀS⁻¹b`. -/
theorem quadratic_min_posDef (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef) (b : Fin m → ℝ)
    (c : ℝ) :
    let f : (Fin m → ℝ) → ℝ := fun w => w ⬝ᵥ (S *ᵥ w) + 2 * (b ⬝ᵥ w) + c
    let wstar : Fin m → ℝ := -(S⁻¹ *ᵥ b)
    (∀ w, f wstar ≤ f w) ∧ (∀ w, f w = f wstar → w = wstar) ∧
    f wstar = c - b ⬝ᵥ (S⁻¹ *ᵥ b) := by
  intro f wstar
  have hSt : Sᵀ = S := lqr_transpose_of_psd hS.posSemidef
  have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hSw : S *ᵥ wstar = -b := by
    simp only [wstar, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h3 : wstar ⬝ᵥ (S *ᵥ wstar) = -(b ⬝ᵥ wstar) := by
    rw [hSw, dotProduct_neg, dotProduct_comm]
  have key : ∀ w, f w = f wstar + (w - wstar) ⬝ᵥ (S *ᵥ (w - wstar)) := by
    intro w
    have h1 : wstar ⬝ᵥ (S *ᵥ w) = -(b ⬝ᵥ w) := by
      rw [lqr_dot_swap, hSt, hSw, dotProduct_neg, dotProduct_comm]
    have h2 : w ⬝ᵥ (S *ᵥ wstar) = -(b ⬝ᵥ w) := by
      rw [hSw, dotProduct_neg, dotProduct_comm]
    simp only [f]
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, h1, h2, h3]
    ring
  refine ⟨fun w => by linarith [key w, lqr_res_nonneg hS (w - wstar)], fun w hw => ?_, ?_⟩
  · have := (lqr_res_eq_zero hS (w - wstar)).mp (by linarith [key w])
    exact sub_eq_zero.mp this
  · simp only [f]
    rw [h3]
    simp only [wstar, dotProduct_neg]
    ring

/-- `l20:thm:riccati` Finite-horizon LQR solution: with `P_N = Q_f` and the backward Riccati
recursion `P_t = Q + AᵀP_{t+1}A - AᵀP_{t+1}B(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, each `P_t` is well
defined, symmetric and positive semidefinite, and `V_t(z) = zᵀP_t z` for all `z` and
`t = 0, …, N`; with `K_t = -(R + BᵀP_{t+1}B)⁻¹BᵀP_{t+1}A`, the unique optimal input sequence is
`u⋆(t) = K_t x(t)`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: `P_t` is the approved `riccatiSeq` and `K_t` the approved `lqrGain A B R P_{t+1}`; "well
defined" is `R + BᵀP_{t+1}B > 0` (so the inverse exists) for `t < N`; "symmetric and positive
semidefinite" is `PosSemidef`; "unique optimal input" is the standing reading (an optimal
trajectory from `x₀` exists, and a trajectory is optimal iff `u(t) = K_t x(t)` for `t < N`). -/
theorem lqr_riccati_solution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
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
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  intro P K V
  have hQ' : ∀ _ : ℕ, Q.PosSemidef := fun _ => hQ
  have hR' : ∀ _ : ℕ, R.PosDef := fun _ => hR
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) :=
    fun t ht z => lqrValue_eq_riccati hQ' hR' hQf ht z
  refine ⟨riccatiSeq_self _ _ _ _ _ _, fun t ht => ?_, fun t ht =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht,
    riccatiSeq_posSemidef hQ' hR' hQf, hval, fun t _ => rfl, ?_, ?_, hval 0 (Nat.zero_le N) x₀⟩
  · change riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t = _
    rw [riccatiSeq_of_lt _ _ _ _ _ N ht]
    rfl
  · obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj (fun _ => A) (fun _ => B) K 0 x₀
    refine ⟨x, fun j => K j *ᵥ x j, hx0, fun t _ => hx t (Nat.zero_le t), ?_⟩
    rw [← hx0]
    exact (lqrCost_eq_value_iff hQ' hR' hQf (Nat.zero_le N) x _
      (fun j _ _ => hx j (Nat.zero_le j))).mpr (fun j _ _ => rfl)
  · intro x u hx0 hx
    rw [← hx0]
    have := lqrCost_eq_value_iff (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf (Nat.zero_le N)
      x u (fun j _ hj => hx j hj)
    simpa only [zero_le, true_implies] using this

/-- `l20:pro:joseph` Equivalent forms of the recursion: with `K_t` as in l20:thm:riccati,
`P_t = Q + AᵀP_{t+1}(A + BK_t) = Q + K_tᵀRK_t + (A + BK_t)ᵀP_{t+1}(A + BK_t)`.
DECISION: under the hypotheses of l20:thm:riccati ("with `K_t` as in"), for `t = 0, …, N - 1`. -/
theorem riccatiSeq_joseph (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    ∀ t < N,
      P t = Q + Aᵀ * P (t + 1) * (A + B * K t) ∧
      P t = Q + (K t)ᵀ * R * K t + (A + B * K t)ᵀ * P (t + 1) * (A + B * K t) := by
  intro P K t ht
  have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ)
    (fun _ => hR) hQf ht
  obtain ⟨-, e1, e2⟩ := riccatiStep_eq_gain A B Q R (P (t + 1))
    (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hP : P t = riccatiStep A B Q R (P (t + 1)) :=
    riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N ht
  exact ⟨hP.trans e1, hP.trans e2⟩

/-- `l20:thm:ltv` Time-varying LQR: for `x(t + 1) = A_t x(t) + B_t u(t)` with cost
`∑_{t=0}^{N-1} (x(t)ᵀQ_t x(t) + u(t)ᵀR_t u(t)) + x(N)ᵀQ_f x(N)`, `Q_t = Q_tᵀ ≥ 0`,
`R_t = R_tᵀ > 0` for every `t`, `Q_f = Q_fᵀ ≥ 0`, the value functions are `V_t(z) = zᵀP_t z` with
`P_N = Q_f` and `P_t = Q_t + A_tᵀP_{t+1}A_t - A_tᵀP_{t+1}B_t(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`;
the unique optimal input is `u⋆(t) = K_t x(t)` with
`K_t = -(R_t + B_tᵀP_{t+1}B_t)⁻¹B_tᵀP_{t+1}A_t`, and `J⋆ = V_0(x₀) = x₀ᵀP_0x₀`.
DECISION: the same approved definitions as l20:thm:riccati with time-indexed data; the hypotheses on
`Q_t`, `R_t` are for every `t` (only `t < N` matter); the horizon is `N ≥ 1` (standing); "unique
optimal input" is the standing reading. -/
theorem lqr_riccati_solution_ltv (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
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
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  intro P K V
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) :=
    fun t ht z => lqrValue_eq_riccati hQ hR hQf ht z
  refine ⟨fun x u => by simp only [lqrCost, Finset.range_eq_Ico], riccatiSeq_self A B Q R Qf N,
    fun t ht => ?_, hval, fun t _ => rfl, ?_, ?_, hval 0 (Nat.zero_le N) x₀⟩
  · change riccatiSeq A B Q R Qf N t = _
    rw [riccatiSeq_of_lt A B Q R Qf N ht]
    rfl
  · obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj A B K 0 x₀
    refine ⟨x, fun j => K j *ᵥ x j, hx0, fun t _ => hx t (Nat.zero_le t), ?_⟩
    rw [← hx0]
    exact (lqrCost_eq_value_iff hQ hR hQf (Nat.zero_le N) x _
      (fun j _ _ => hx j (Nat.zero_le j))).mpr (fun j _ _ => rfl)
  · intro x u hx0 hx
    rw [← hx0]
    have := lqrCost_eq_value_iff hQ hR hQf (Nat.zero_le N) x u (fun j _ hj => hx j hj)
    simpa only [zero_le, true_implies] using this

/-- `l20:def:tracking` The LQR tracking problem: given desired states `x̄_0, …, x̄_N` and inputs
`ū_0, …, ū_{N-1}`, minimize
`J(U) = ∑_{t=0}^{N-1} ((x(t) - x̄_t)ᵀQ(x(t) - x̄_t) + (u(t) - ū_t)ᵀR(u(t) - ū_t))
+ (x(N) - x̄_N)ᵀQ_f(x(N) - x̄_N)` subject to `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`.
DECISION: the tracking cost is the approved `lqrCost` of the deviations `x - x̄`, `u - ū`; the
problem's optimal cost is the infimum over trajectories from `x₀`, written out (no new
definition). -/
theorem lqrCost_tracking_eq (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (xb x : ℕ → Fin n → ℝ) (ub u : ℕ → Fin m → ℝ) :
    lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (x - xb) (u - ub) =
      (∑ t ∈ Finset.range N, ((x t - xb t) ⬝ᵥ (Q *ᵥ (x t - xb t)) +
        (u t - ub t) ⬝ᵥ (R *ᵥ (u t - ub t)))) + (x N - xb N) ⬝ᵥ (Qf *ᵥ (x N - xb N)) := by
  simp only [lqrCost, Finset.range_eq_Ico, Pi.sub_apply]

/-- Helper (no book label, l20:thm:tracking): completing the square in one step of the tracking
recursion, with the affine value `zᵀP z + 2qᵀz + r` at the next step. -/
lemma lqr_track_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P' Pt : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin m) (Fin m) ℝ) (g κ : Fin m → ℝ)
    (q' qt : Fin n → ℝ) (r' rt : ℝ) (x xb : Fin n → ℝ) (u ub : Fin m → ℝ)
    (hQ : Qᵀ = Q) (hR : Rᵀ = R) (hP : P'ᵀ = P') (hS : S = R + Bᵀ * P' * B)
    (hdet : IsUnit S.det) (hK : K = lqrGain A B R P') (hg : g = Bᵀ *ᵥ q' - R *ᵥ ub)
    (hκ : κ = -(S⁻¹ *ᵥ g)) (hPt : Pt = riccatiStep A B Q R P')
    (hqt : qt = -(Q *ᵥ xb) + (A + B * K)ᵀ *ᵥ q' - Kᵀ *ᵥ (R *ᵥ ub))
    (hrt : rt = xb ⬝ᵥ (Q *ᵥ xb) + ub ⬝ᵥ (R *ᵥ ub) + r' - g ⬝ᵥ (S⁻¹ *ᵥ g)) :
    (x - xb) ⬝ᵥ (Q *ᵥ (x - xb)) + (u - ub) ⬝ᵥ (R *ᵥ (u - ub)) +
      ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P' *ᵥ (A *ᵥ x + B *ᵥ u)) + 2 * (q' ⬝ᵥ (A *ᵥ x + B *ᵥ u)) + r') =
    x ⬝ᵥ (Pt *ᵥ x) + 2 * (qt ⬝ᵥ x) + rt + (u - K *ᵥ x - κ) ⬝ᵥ (S *ᵥ (u - K *ᵥ x - κ)) := by
  have e := lqr_step_identity A B Q R P' hR hP (hS ▸ hdet) x u
  rw [← hK, ← hS, ← hPt] at e
  have hSs : Sᵀ = S := by
    rw [hS]
    simp only [transpose_add, transpose_mul, transpose_transpose, hR, hP, Matrix.mul_assoc]
  have hSκ : S *ᵥ κ = -g := by
    rw [hκ, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have E1 : ∀ w : Fin m → ℝ, (w - κ) ⬝ᵥ (S *ᵥ (w - κ)) = w ⬝ᵥ (S *ᵥ w) + 2 * (g ⬝ᵥ w) +
      g ⬝ᵥ (S⁻¹ *ᵥ g) := by
    intro w
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hSκ, lqr_dot_swap S κ w, hSs,
      hSκ, hκ]
    simp only [dotProduct_neg, neg_dotProduct, neg_neg]
    rw [dotProduct_comm w g, dotProduct_comm (S⁻¹ *ᵥ g) g]
    ring
  have L1 : (x - xb) ⬝ᵥ (Q *ᵥ (x - xb)) =
      x ⬝ᵥ (Q *ᵥ x) - 2 * (xb ⬝ᵥ (Q *ᵥ x)) + xb ⬝ᵥ (Q *ᵥ xb) := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, lqr_dot_swap Q x xb, hQ]
    ring
  have L2 : (u - ub) ⬝ᵥ (R *ᵥ (u - ub)) =
      u ⬝ᵥ (R *ᵥ u) - 2 * (ub ⬝ᵥ (R *ᵥ u)) + ub ⬝ᵥ (R *ᵥ ub) := by
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, lqr_dot_swap R u ub, hR]
    ring
  have L3 : q' ⬝ᵥ (A *ᵥ x + B *ᵥ u) = q' ⬝ᵥ (A *ᵥ x) + q' ⬝ᵥ (B *ᵥ u) := dotProduct_add _ _ _
  have L4 : g ⬝ᵥ (u - K *ᵥ x) = q' ⬝ᵥ (B *ᵥ u) - ub ⬝ᵥ (R *ᵥ u) - q' ⬝ᵥ (B *ᵥ (K *ᵥ x)) +
      ub ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
    rw [hg]
    simp only [dotProduct_sub, sub_dotProduct, lqr_dot_mulVec_left, transpose_transpose, hR]
    ring
  have L5 : qt ⬝ᵥ x = -(xb ⬝ᵥ (Q *ᵥ x)) + q' ⬝ᵥ (A *ᵥ x) + q' ⬝ᵥ (B *ᵥ (K *ᵥ x)) -
      ub ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
    rw [hqt]
    simp only [sub_dotProduct, add_dotProduct, neg_dotProduct, lqr_dot_mulVec_left,
      transpose_transpose, hQ, hR, add_mulVec, ← mulVec_mulVec, dotProduct_add]
    ring
  rw [hrt]
  linear_combination e + L1 + L2 + 2 * L3 - 2 * L5 - E1 (u - K *ᵥ x) - 2 * L4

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
theorem lqr_tracking (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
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
    V 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) + 2 * (q 0 ⬝ᵥ x₀) + r 0 := by
  intro P K S g κ V hqN hrN hq hr
  have hQ' : ∀ _ : ℕ, Q.PosSemidef := fun _ => hQ
  have hR' : ∀ _ : ℕ, R.PosDef := fun _ => hR
  have hSpd : ∀ t < N, (S t).PosDef := fun t ht =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf ht
  have hQs := lqr_transpose_of_psd hQ
  have hRs := lqr_transpose_of_psd hR.posSemidef
  have hQfs := lqr_transpose_of_psd hQf
  have hcost : ∀ t ≤ N, ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub) =
        x t ⬝ᵥ (P t *ᵥ x t) + 2 * (q t ⬝ᵥ x t) + r t +
          ∑ j ∈ Finset.Ico t N, (u j - K j *ᵥ x j - κ j) ⬝ᵥ (S j *ᵥ (u j - K j *ᵥ x j - κ j)) := by
    intro t ht x u hx
    suffices h : ∀ k t, t + k = N → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
        lqrCost (fun _ => Q) (fun _ => R) Qf t N (x - xb) (u - ub) =
          x t ⬝ᵥ (P t *ᵥ x t) + 2 * (q t ⬝ᵥ x t) + r t +
            ∑ j ∈ Finset.Ico t N, (u j - K j *ᵥ x j - κ j) ⬝ᵥ
              (S j *ᵥ (u j - K j *ᵥ x j - κ j)) from h (N - t) t (by omega) hx
    intro k
    induction k with
    | zero =>
      intro t ht _
      obtain rfl : t = N := by omega
      have hPN : P t = Qf := riccatiSeq_self _ _ _ _ _ _
      simp only [lqrCost, Finset.Ico_self, Finset.sum_empty, zero_add, add_zero, Pi.sub_apply]
      rw [hPN, hqN, hrN, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        lqr_dot_swap Qf (x t) (xb t), hQfs, neg_dotProduct, lqr_dot_mulVec_left, hQfs]
      ring
    | succ k ih =>
      intro t ht hx
      have htN : t < N := by omega
      have hP1 : (P (t + 1)).PosSemidef :=
        riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) hQ' hR' hQf (t + 1) htN
      have hPt : P t = riccatiStep A B Q R (P (t + 1)) :=
        riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N htN
      have e := lqr_track_step A B Q R (P (t + 1)) (P t) (K t) (S t) (g t) (κ t) (q (t + 1)) (q t)
        (r (t + 1)) (r t) (x t) (xb t) (u t) (ub t) hQs hRs (lqr_transpose_of_psd hP1) rfl
        (isUnit_iff_ne_zero.mpr (hSpd t htN).det_pos.ne') rfl rfl rfl hPt (hq t htN) (hr t htN)
      rw [lqrCost_succ htN, ih (t + 1) (by omega) (fun j hj hj' => hx j (by omega) hj'),
        hx t le_rfl htN, Finset.sum_eq_sum_Ico_succ_bot htN]
      simp only [Pi.sub_apply]
      linear_combination e
  have hval : ∀ t ≤ N, ∀ z, V t z = z ⬝ᵥ (P t *ᵥ z) + 2 * (q t ⬝ᵥ z) + r t := by
    intro t ht z
    change sInf _ = _
    apply IsLeast.csInf_eq
    constructor
    · obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun j v => A *ᵥ v + B *ᵥ (K j *ᵥ v + κ j)) t z
      refine ⟨x, fun j => K j *ᵥ x j + κ j, hx0, fun j h1 _ => hx j h1, ?_⟩
      rw [hcost t ht x _ (fun j h1 _ => hx j h1), hx0]
      simp
    · rintro c ⟨x, u, hx0, hx, rfl⟩
      rw [hcost t ht x u hx, hx0]
      have := Finset.sum_nonneg (s := Finset.Ico t N) (fun j hj =>
        lqr_res_nonneg (hSpd j (Finset.mem_Ico.mp hj).2) (u j - K j *ᵥ x j - κ j))
      linarith
  refine ⟨hval, ?_, fun x u hx0 hx => ?_, hval 0 (Nat.zero_le N) x₀⟩
  · obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun j v => A *ᵥ v + B *ᵥ (K j *ᵥ v + κ j)) 0 x₀
    refine ⟨x, fun j => K j *ᵥ x j + κ j, hx0, fun t _ => hx t (Nat.zero_le t), ?_⟩
    rw [hval 0 (Nat.zero_le N), hcost 0 (Nat.zero_le N) x _ (fun j h1 _ => hx j h1), hx0]
    simp
  · rw [hval 0 (Nat.zero_le N), hcost 0 (Nat.zero_le N) x u (fun j _ hj => hx j hj), hx0,
      add_eq_left, Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
        lqr_res_nonneg (hSpd j (Finset.mem_Ico.mp hj).2) _)]
    refine ⟨fun h t ht => ?_, fun h j hj => ?_⟩
    · have := (lqr_res_eq_zero (hSpd t ht) _).mp (h t (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht⟩))
      rw [sub_sub, sub_eq_zero] at this
      exact this
    · rw [h j (Finset.mem_Ico.mp hj).2]
      simp

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.SVD

/-!
# DT

Discrete-time systems x(t+1) = Ax(t) + Bu(t) and their solutions.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 05 statements (`LinearSystemsBook/Ch05.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section dtState

variable {ι : Type*} [Fintype ι]

/-- State of `x(t+1) = Ax(t) + Bu(t)` after `N` steps. -/
def dtState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → ι → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ dtState A B x₀ u t + B *ᵥ u t

/-- Helper: closed form `x_N = A^N x₀ + ∑_{k<N} A^{N-1-k} B u_k`. -/
lemma dtState_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    dtState A B x₀ u N = (A ^ N) *ᵥ x₀ + ∑ k : Fin N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
  induction N with
  | zero => simp [dtState]
  | succ N ih =>
    rw [dtState, ih, Fin.sum_univ_castSucc, mulVec_add, mulVec_mulVec, ← pow_succ',
      mulVec_sum]
    simp only [Fin.val_castSucc, Fin.val_last, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have : ∀ k : Fin N, A ^ (N - 1 - k + 1) = A ^ (N + 1 - 1 - k) := by
      intro k; congr 1; have := k.isLt; omega
    simp only [this, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    abel

end dtState

/-- Dictionary entry `IsDTSolution` (book l05:def:dtss; module `Model/DT`): `x` solves the
discrete-time state equation `x(t+1) = A(t)x(t) + B(t)u(t)` for every `t ∈ {0, 1, 2, …}`. For
constant matrices this is `x t = dtState A B (x 0) u t`. -/
def IsDTSolution {ι : Type*} [Fintype ι] (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → Matrix (Fin n) ι ℝ) (u : ℕ → ι → ℝ) (x : ℕ → Fin n → ℝ) : Prop :=
  ∀ t, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t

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
      IsDTSolution (fun _ => A₀) (fun _ => B₀) u x ↔ ∀ t, x t = dtState A₀ B₀ (x 0) u t := by
  refine ⟨Iff.rfl, ⟨fun h => ⟨A 0, B 0, C 0, D 0, funext fun t => (h t 0).1,
    funext fun t => (h t 0).2.1, funext fun t => (h t 0).2.2.1, funext fun t => (h t 0).2.2.2⟩,
    ?_⟩, fun A₀ B₀ => ⟨fun h t => ?_, fun h t => ?_⟩⟩
  · rintro ⟨A₀, B₀, C₀, D₀, rfl, rfl, rfl, rfl⟩ s t
    exact ⟨rfl, rfl, rfl, rfl⟩
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [h t, ih]
      rfl
  · rw [h (t + 1), h t]
    rfl

end LinearSystems

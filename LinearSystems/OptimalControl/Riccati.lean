/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Riccati

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 20 statements (`LinearSystemsBook/Ch20.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `riccatiStep` (book l20:thm:riccati; module `OptimalControl/Riccati`): one
step of the discrete-time Riccati recursion,
`Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA`. -/
noncomputable def riccatiStep (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A

/-- Dictionary entry `riccatiSeq` (book l20:thm:riccati, l20:thm:ltv; module
`OptimalControl/Riccati`): the backward Riccati recursion `P_N = Q_f`,
`P_t = riccatiStep A_t B_t Q_t R_t P_{t+1}` for `t = N - 1, …, 0`.
DECISION: time-indexed data (constant data are `fun _ => A`, …); the value `Q_f` for `t > N` is
junk, never used (statements take `t ≤ N`). -/
noncomputable def riccatiSeq (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (B : ℕ → Matrix (Fin n) (Fin m) ℝ)
    (Q : ℕ → Matrix (Fin n) (Fin n) ℝ) (R : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if t < N then riccatiStep (A t) (B t) (Q t) (R t) (riccatiSeq A B Q R Qf N (t + 1)) else Qf
termination_by N - t

/-- Dictionary entry `IsDARESolution` (book l21:def:dare; module `OptimalControl/Riccati`):
`P` solves the discrete-time algebraic Riccati equation `P = Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA`
for the data `(A, B, Q, R)`: `P = Pᵀ`, `R + BᵀPB > 0`, and `P = riccatiStep A B Q R P`.
DECISION: the right-hand side is the approved `riccatiStep` (Ch. 20). -/
def IsDARESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Pᵀ = P ∧ (R + Bᵀ * P * B).PosDef ∧ P = riccatiStep A B Q R P

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.OptimalControl.LQRInfinite

/-!
# ScalarMatrix

Part of the `LinearSystems` library (see LIBRARY.md). Arithmetic of `1 × 1` real matrices
`!![a]`, the scalar Riccati step and LQR gain, and the cart weight `[1, 0; 0, 0] ⪰ 0`, shared by
the examples of the book's Ch. 20, 21, 23 and 25 (formerly helpers in
`LinearSystemsBook/Ch20.lean` and `LinearSystemsBook/Ch21.lean`).
-/

open Matrix

namespace LinearSystems

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): the inverse of a `1 × 1` matrix. -/
lemma inv_one_one (s : ℝ) : (!![s] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![s⁻¹] := by
  by_cases hs : s = 0
  · subst hs
    rw [show (!![0] : Matrix (Fin 1) (Fin 1) ℝ) = 0 by ext i j; fin_cases i; fin_cases j; rfl,
      Matrix.inv_zero, _root_.inv_zero]
    ext i j; fin_cases i; fin_cases j; rfl
  · exact Matrix.inv_eq_left_inv (by ext i j; fin_cases i; fin_cases j; simp [hs])

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): a `1 × 1` matrix is `!![M 0 0]`. -/
lemma eta_one_one (M : Matrix (Fin 1) (Fin 1) ℝ) : M = !![M 0 0] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): equal entries give equal `1 × 1`
matrices. -/
lemma one_one_congr {x y : ℝ} (h : x = y) : (!![x] : Matrix (Fin 1) (Fin 1) ℝ) = !![y] := by
  rw [h]

/-- Helper (no book label, Ch. 23, Ch. 25): the `1 × 1` identity. -/
lemma one_eq_one_one : (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![1] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] * !![b] = !![ab]`. -/
lemma mul_one_one (a b : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) * !![b] = !![a * b] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] + !![b] = !![a + b]`. -/
lemma add_one_one (a b : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) + !![b] = !![a + b] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] - !![b] = !![a - b]`. -/
lemma sub_one_one (a b : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ) - !![b] = !![a - b] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a]ᵀ = !![a]`. -/
lemma transpose_one_one (a : ℝ) : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = !![a] := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, Ch. 25 scalar examples): `!![a] v = (a v₀)`. -/
lemma mulVec_one_one (a : ℝ) (v : Fin 1 → ℝ) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ v = ![a * v 0] := by
  ext i; fin_cases i; simp [mulVec, dotProduct]

/-- Helper (no book label, l21:ex:scalar, Ch. 25): `!![s] ≥ 0` iff `s ≥ 0`. -/
lemma posSemidef_one_one (s : ℝ) : (!![s] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ↔ 0 ≤ s := by
  constructor
  · intro h
    simpa [dotProduct, mulVec] using quad_nonneg h ![1]
  · intro h
    refine psd_of_quad (by ext i j; fin_cases i; fin_cases j; rfl) fun z => ?_
    simp only [dotProduct, mulVec, Fin.sum_univ_one]
    simp; nlinarith [sq_nonneg (z 0)]

/-- Helper (no book label, l21:ex:scalar, Ch. 23): `!![s] > 0` iff `s > 0`. -/
lemma posDef_one_one (s : ℝ) : (!![s] : Matrix (Fin 1) (Fin 1) ℝ).PosDef ↔ 0 < s := by
  constructor
  · intro h
    have := h.dotProduct_mulVec_pos (x := ![1]) (by intro h0; simpa using congrFun h0 0)
    simpa [dotProduct, mulVec] using this
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; rfl)
      fun z hz => ?_
    have hz0 : z 0 ≠ 0 := fun h0 => hz (funext fun i => by fin_cases i; exact h0)
    simp [dotProduct, mulVec]
    have := mul_self_pos.2 hz0
    nlinarith

/-- Helper (no book label, l21:ex:scalar, Ch. 23, Ch. 25): a nonzero scalar input gives a
stabilizable scalar pair (`a + bk = 0` for `k = -a/b`). -/
lemma isStabilizableDT_one_one (a b : ℝ) (hb : b ≠ 0) :
    IsStabilizableDT (!![a] : Matrix (Fin 1) (Fin 1) ℝ) !![b] := by
  refine isStabilizableDT_of_isSchur (K := !![-a / b]) (isSchur_of_isNilpotent ⟨1, ?_⟩)
  ext i j; fin_cases i; fin_cases j; simp; field_simp; ring

/-- Helper (no book label, l21:ex:zeroQ, Ch. 23, Ch. 25): the spectrum of a `1 × 1` real matrix. -/
lemma mem_spectrum_one_one (a : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (toℂ (!![a] : Matrix (Fin 1) (Fin 1) ℝ)) ↔ μ = a := by
  rw [mem_spectrum_iff_det, Matrix.det_fin_one]
  simp [toℂ, sub_eq_zero]

/-- Helper (no book label, l21:ex:zeroQ, Ch. 23, Ch. 25): `!![a]` is Schur iff `|a| < 1`. -/
lemma isSchur_one_one (a : ℝ) : IsSchur (!![a] : Matrix (Fin 1) (Fin 1) ℝ) ↔ |a| < 1 := by
  constructor
  · intro h
    have := h a ((mem_spectrum_one_one a a).2 rfl)
    simpa [Complex.norm_real] using this
  · intro h μ hμ
    rw [(mem_spectrum_one_one a μ).1 hμ]
    simpa [Complex.norm_real] using h

/-- Helper (no book label, l21:ex:scalar, Ch. 23): `R + BᵀPB` for scalar data. -/
lemma gain_S_one_one (b r p : ℝ) :
    (!![r] : Matrix (Fin 1) (Fin 1) ℝ) + !![b]ᵀ * !![p] * !![b] = !![r + b * p * b] := by
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Helper (no book label, l21:ex:scalar, Ch. 23): the scalar Riccati step. -/
lemma riccatiStep_one_one (a b q r p : ℝ) :
    riccatiStep !![a] !![b] !![q] !![r] !![p] =
      !![q + a * p * a - a * p * b * (r + b * p * b)⁻¹ * b * p * a] := by
  have hS : (!![r] : Matrix (Fin 1) (Fin 1) ℝ) + !![b]ᵀ * !![p] * !![b] = !![r + b * p * b] :=
    gain_S_one_one b r p
  rw [riccatiStep, hS, inv_one_one]
  ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Helper (no book label, l21:ex:scalar, Ch. 23): the scalar LQR gain. -/
lemma lqrGain_one_one (a b r p : ℝ) :
    lqrGain !![a] !![b] !![r] !![p] = !![-((r + b * p * b)⁻¹ * b * p * a)] := by
  have hS : (!![r] : Matrix (Fin 1) (Fin 1) ℝ) + !![b]ᵀ * !![p] * !![b] = !![r + b * p * b] :=
    gain_S_one_one b r p
  rw [lqrGain, hS, inv_one_one]
  ext i j; fin_cases i; fin_cases j
  simp [vecHead, vecTail, Function.swap]

/-- Helper (no book label, l20:ex:cart, Ch. 23): `[1, 0; 0, 0] ⪰ 0`. -/
lemma posSemidef_one_zero_zero_zero : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [this]
  simpa [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)

end LinearSystems

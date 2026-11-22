/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Certified numerics

Alternating Taylor bounds of `sin` and `cos` on `[0, ∞)`, and certified enclosures of
`sin`, `cos` at `π/18` (`10°`) and `π/36` (`5°`), used by the numeric examples of Ch. 24
(`l24:ex:beacons`, `l24:ex:beaconsseq`).
-/

open Finset

namespace LinearSystems

/-- Helper (no book label): a function vanishing at `0` whose derivative is nonnegative on
`[0, ∞)` is nonnegative on `[0, ∞)`. -/
theorem nonneg_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} (h0 : g 0 = 0)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ g x := by
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hg z).continuousAt.continuousWithinAt)
      (fun z _ => (hg z).differentiableAt.differentiableWithinAt) fun z hz => ?_
    rw [(hg z).deriv]
    rw [interior_Ici] at hz
    exact hg' z (le_of_lt hz)
  have := hmono Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  rwa [h0] at this

/-- Helper (no book label): the Taylor polynomial `∑_{k<n} (-1)^k x^{2k+1}/(2k+1)!` of `sin`. -/
noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

/-- Helper (no book label): the Taylor polynomial `∑_{k<n} (-1)^k x^{2k}/(2k)!` of `cos`. -/
noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Helper (no book label): `d/dx sinTaylor n = cosTaylor n`. -/
theorem hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  have h := HasDerivAt.sum (u := range n) (A := fun k (y : ℝ) =>
      (-1) ^ k * y ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
    (A' := fun k => (-1) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) fun k _ => by
      have h1 := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const
        ((2 * k + 1).factorial : ℝ)
      convert h1 using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
  convert h using 1
  · funext y
    simp only [sinTaylor, Finset.sum_apply]
  · simp only [cosTaylor]

/-- Helper (no book label): `d/dx cosTaylor (n + 1) = -sinTaylor n`. -/
theorem hasDerivAt_cosTaylor_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have hc : cosTaylor (n + 1) = fun y => (∑ k ∈ range n,
      (-1) ^ (k + 1) * y ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) + 1 := by
    funext y; simp only [cosTaylor]; rw [sum_range_succ']; simp
  have h := HasDerivAt.sum (u := range n) (A := fun k (y : ℝ) =>
      (-1) ^ (k + 1) * y ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
    (A' := fun k => -((-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) fun k _ => by
      have h1 := ((hasDerivAt_pow (2 * (k + 1)) x).const_mul ((-1 : ℝ) ^ (k + 1))).div_const
        ((2 * (k + 1)).factorial : ℝ)
      have hf : ((2 * (k + 1)).factorial : ℝ) = (2 * k + 2) * ((2 * k + 1).factorial : ℝ) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ]; push_cast; ring
      convert h1 using 1
      rw [hf, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      have : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
  rw [hc]
  convert (h.add_const 1) using 1
  · funext y; simp only [Finset.sum_apply]
  · simp only [sinTaylor, Finset.sum_neg_distrib]

/-- Helper (no book label): the alternating Taylor bounds of `cos` and `sin` on `[0, ∞)`:
`(-1)^{n+1} (cos x - cosTaylor (n+1) x) ≥ 0` and `(-1)^{n+1} (sin x - sinTaylor (n+1) x) ≥ 0`. -/
theorem cos_sin_taylor_alternating (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ (n + 1) * (Real.cos x - cosTaylor (n + 1) x) ∧
      0 ≤ (-1) ^ (n + 1) * (Real.sin x - sinTaylor (n + 1) x) := by
  -- each cos bound gives the sin bound of the same order
  have step_sin : ∀ m : ℕ, (∀ y, 0 ≤ y → 0 ≤ (-1) ^ m * (Real.cos y - cosTaylor m y)) →
      ∀ y, 0 ≤ y → 0 ≤ (-1) ^ m * (Real.sin y - sinTaylor m y) := fun m hm y hy =>
    nonneg_of_hasDerivAt_nonneg (g := fun z => (-1) ^ m * (Real.sin z - sinTaylor m z))
      (by simp [sinTaylor]) (fun z => ((Real.hasDerivAt_sin z).sub
        (hasDerivAt_sinTaylor m z)).const_mul _) hm hy
  -- each sin bound gives the next cos bound
  have step_cos : ∀ m : ℕ, (∀ y, 0 ≤ y → 0 ≤ (-1) ^ m * (Real.sin y - sinTaylor m y)) →
      ∀ y, 0 ≤ y → 0 ≤ (-1) ^ (m + 1) * (Real.cos y - cosTaylor (m + 1) y) := fun m hm y hy =>
    nonneg_of_hasDerivAt_nonneg
      (g := fun z => (-1) ^ (m + 1) * (Real.cos z - cosTaylor (m + 1) z))
      (by simp [cosTaylor, sum_range_succ']) (fun z => (((Real.hasDerivAt_cos z).sub
        (hasDerivAt_cosTaylor_succ m z)).const_mul _).congr_deriv (by ring)) hm hy
  have base : ∀ y, 0 ≤ y → 0 ≤ (-1) ^ 1 * (Real.cos y - cosTaylor 1 y) := fun y _ => by
    simp [cosTaylor, Real.cos_le_one]
  have key : ∀ k : ℕ, (∀ y, 0 ≤ y → 0 ≤ (-1) ^ (k + 1) * (Real.cos y - cosTaylor (k + 1) y)) ∧
      ∀ y, 0 ≤ y → 0 ≤ (-1) ^ (k + 1) * (Real.sin y - sinTaylor (k + 1) y) := by
    intro k
    induction k with
    | zero => exact ⟨base, step_sin 1 base⟩
    | succ k ih =>
      have hc := step_cos (k + 1) ih.2
      exact ⟨hc, step_sin (k + 2) hc⟩
  exact ⟨(key n).1 x hx, (key n).2 x hx⟩

/-- Helper (no book label): enclosures of `sin x` and `cos x` from an enclosure
`0 ≤ a ≤ x ≤ b`, by the Taylor bounds of orders 7, 9 (sin) and 6, 8 (cos). -/
theorem sin_cos_enclosure {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    a - b ^ 3 / 6 + a ^ 5 / 120 - b ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ b - a ^ 3 / 6 + b ^ 5 / 120 - a ^ 7 / 5040 + b ^ 9 / 362880 ∧
      1 - b ^ 2 / 2 + a ^ 4 / 24 - b ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - a ^ 2 / 2 + b ^ 4 / 24 - a ^ 6 / 720 + b ^ 8 / 40320 := by
  have hx : 0 ≤ x := ha.trans hax
  obtain ⟨hc4, hs4⟩ := cos_sin_taylor_alternating 3 hx
  obtain ⟨hc3, hs3⟩ := cos_sin_taylor_alternating 4 hx
  simp only [sinTaylor, cosTaylor, sum_range_succ, sum_range_zero, Nat.factorial] at hc4 hs4 hc3 hs3
  norm_num at hc4 hs4 hc3 hs3
  have p : ∀ k : ℕ, a ^ k ≤ x ^ k ∧ x ^ k ≤ b ^ k := fun k =>
    ⟨pow_le_pow_left₀ ha hax k, pow_le_pow_left₀ hx hxb k⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [(p 2).1, (p 2).2, (p 3).1, (p 3).2, (p 4).1, (p 4).2, (p 5).1, (p 5).2,
      (p 6).1, (p 6).2, (p 7).1, (p 7).2, (p 8).1, (p 8).2, (p 9).1, (p 9).2]

/-- Helper (no book label, l24:ex:beacons): `sin 10°`, `cos 10°` to `10⁻⁹`. -/
theorem sin_cos_pi_div_18 :
    0.173648177 < Real.sin (Real.pi / 18) ∧ Real.sin (Real.pi / 18) < 0.173648178 ∧
      0.984807752 < Real.cos (Real.pi / 18) ∧ Real.cos (Real.pi / 18) < 0.984807754 := by
  have h := sin_cos_enclosure (a := 3.14159265358979323846 / 18)
    (b := 3.14159265358979323847 / 18) (x := Real.pi / 18) (by norm_num)
    (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_lt_d20])
  obtain ⟨h1, h2, h3, h4⟩ := h
  norm_num at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Helper (no book label, l24:ex:beacons): `sin 5°`, `cos 5°` to `10⁻⁹`. -/
theorem sin_cos_pi_div_36 :
    0.087155742 < Real.sin (Real.pi / 36) ∧ Real.sin (Real.pi / 36) < 0.087155743 ∧
      0.996194698 < Real.cos (Real.pi / 36) ∧ Real.cos (Real.pi / 36) < 0.996194699 := by
  have h := sin_cos_enclosure (a := 3.14159265358979323846 / 36)
    (b := 3.14159265358979323847 / 36) (x := Real.pi / 36) (by norm_num)
    (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_lt_d20])
  obtain ⟨h1, h2, h3, h4⟩ := h
  norm_num at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Helper (no book label, l24:ex:beacons): the inverse of a symmetric `2 × 2` matrix,
`[m₁₁, p; p, m₂₂]⁻¹ = d⁻¹[m₂₂, -p; -p, m₁₁]` with `d = m₁₁m₂₂ - p² ≠ 0`. -/
theorem inv_fin_two_symm (m11 p m22 : ℝ) (hd : m11 * m22 - p ^ 2 ≠ 0) :
    (!![m11, p; p, m22] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![m22 / (m11 * m22 - p ^ 2), -p / (m11 * m22 - p ^ 2);
        -p / (m11 * m22 - p ^ 2), m11 / (m11 * m22 - p ^ 2)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Helper (no book label, l24:ex:beacons): `|√v - t| < ε` from `(t - ε)² < v < (t + ε)²`,
`0 < ε ≤ t`. -/
theorem abs_sqrt_sub_lt {v t ε : ℝ} (hε : 0 < ε) (h0 : 0 ≤ t - ε) (h1 : (t - ε) ^ 2 < v)
    (h2 : v < (t + ε) ^ 2) : |Real.sqrt v - t| < ε := by
  have l : t - ε < Real.sqrt v := (Real.lt_sqrt h0).2 h1
  have u : Real.sqrt v < t + ε := (Real.sqrt_lt' (by linarith)).2 h2
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Helper (no book label, l24:ex:beacons): interval bounds on `m₁₁m₂₂ - p²` from enclosures of
positive `m₁₁`, `m₂₂`, `p`. -/
theorem det_bounds {m11 m22 p l1 u1 l2 u2 lp up : ℝ} (h1 : l1 < m11) (h2 : m11 < u1)
    (h3 : l2 < m22) (h4 : m22 < u2) (h5 : lp < p) (h6 : p < up) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hlp : 0 < lp) :
    l1 * l2 - up ^ 2 < m11 * m22 - p ^ 2 ∧ m11 * m22 - p ^ 2 < u1 * u2 - lp ^ 2 := by
  constructor <;> nlinarith [mul_lt_mul'' h1 h3 hl1.le hl2.le,
    mul_lt_mul'' h2 h4 (by linarith) (by linarith), mul_lt_mul'' h5 h5 hlp.le hlp.le,
    mul_lt_mul'' h6 h6 (by linarith) (by linarith)]

/-- Helper (no book label, l24:ex:beacons): `|x / d - t| < ε` from
`(t - ε) d < x < (t + ε) d`, `d > 0`. -/
theorem abs_div_sub_lt {x d t ε : ℝ} (hd : 0 < d) (h1 : (t - ε) * d < x)
    (h2 : x < (t + ε) * d) : |x / d - t| < ε := by
  rw [abs_sub_lt_iff]; constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith
  · rw [sub_lt_comm, lt_div_iff₀ hd]; linarith

end LinearSystems

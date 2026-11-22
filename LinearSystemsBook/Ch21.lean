/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems
import LinearSystemsBook.Ch20

/-!
# Chapter 21 (Infinite-Horizon LQR and the Algebraic Riccati Equation)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each docstring
starts with the book label. The definitions new with it are in the
library: `ihlqrCost`, `ihlqrValue`, `IsStabilizingDARESolution`, `IsRecedingHorizonLaw` (module
`OptimalControl/LQRInfinite`) and `IsDARESolution` (module `OptimalControl/Riccati`).

Standing assumptions (l21:def:ihlqr): `x(t + 1) = Ax(t) + Bu(t)`, `x(0) = x₀`, with real
`A : Matrix (Fin n) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin m) ℝ`; weights `Q = Qᵀ ≥ 0`
(`PosSemidef`, which includes symmetry) and `R = Rᵀ > 0` (`PosDef`), assumed in every result.
Conventions (Ch. 20's, approved):
- signals are `ℕ`-indexed sequences; the states resulting from `U` are the sequences with
  `x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)` for all `t`;
- the infinite-horizon cost and the value function take values in `EReal` (`⊤` = infinite cost);
  `J⋆` from `x₀` is `ihlqrValue A B Q R x₀`, and "`J⋆ < ∞`" is `< ⊤`;
- the Riccati iterates of l21:thm:dare are `P^{(N)} = (riccatiStep A B Q R)^[N] 0` (from `Q_f`:
  `^[N] Q_f`), and the gain of a matrix `P` is the approved `lqrGain A B R P`;
- matrix inequalities `X ≤ Y` are `(Y - X).PosSemidef`; "Schur" is the approved `IsSchur`;
  discrete-time "controllable" / "observable" are `rank 𝒞(A, B) = n` / `rank 𝒪(A, C) = n` (Ch. 17,
  Ch. 20); "stabilizable" / "detectable" are the approved `IsStabilizableDT` / `IsDetectableDT`;
- "the unique optimal input" from `z`: the stated input is optimal (its cost equals `V(z)`), and a
  trajectory from `z` is optimal only if it uses that input at every `t` (as Ch. 20);
- quadratic forms are dot products `z ⬝ᵥ (P *ᵥ z)`; `≈` to half a unit in the last printed digit
  (approved `conv-approx`).
-/

open Matrix Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch21

open LinearSystems

variable {n m : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Helper (no book label, l21:ex:scalar): `√5 ∈ (2.236, 2.2361)`. -/
lemma sqrt5_bounds : 2.236 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Helper (no book label, l21:ex:scalar): the quadratic form of a `1 × 1` matrix. -/
lemma quad_one_one (s : ℝ) (z : Fin 1 → ℝ) :
    z ⬝ᵥ ((!![s] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ z) = s * z 0 ^ 2 := by
  simp [dotProduct, mulVec]; ring

/-- Helper (no book label, l21:ex:scalar): the roots of `p² - 4p - 1`. -/
lemma scalar_roots (p : ℝ) : p ^ 2 - 4 * p - 1 = 0 ↔ p = 2 + Real.sqrt 5 ∨ p = 2 - Real.sqrt 5 := by
  have h : p ^ 2 - 4 * p - 1 = (p - (2 + Real.sqrt 5)) * (p - (2 - Real.sqrt 5)) := by
    linear_combination (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Helper (no book label, l21:ex:cart): the cart's Riccati step `P ↦ riccatiStep A B Q R P`. -/
local notation "cartF" => (riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
  (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
  (!![1] : Matrix (Fin 1) (Fin 1) ℝ))

/-- Helper (no book label, l21:ex:cart): twenty Riccati steps from `Q_f = Q` for the cart
(the iterates of l20:ex:twenty). -/
lemma cart_twenty : cartF^[20] !![1, 0; 0, 0] = !![
      (537300364273008372490433 / 268650182137076326825261 : ℝ),
      (268650182136580867100940 / 268650182137076326825261 : ℝ);
      (268650182136580867100940 / 268650182137076326825261 : ℝ),
      (402975273205282574059648 / 268650182137076326825261 : ℝ)] := by
  have hT0 : cartF^[0] !![1, 0; 0, 0] = !![1, 0; 0, 0] := rfl
  have hT1 : cartF^[1] !![1, 0; 0, 0] = !![
      (9 / 5 : ℝ),
      (4 / 5 : ℝ);
      (4 / 5 : ℝ),
      (4 / 5 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT0]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT2 : cartF^[2] !![1, 0; 0, 0] = !![
      (113 / 61 : ℝ),
      (60 / 61 : ℝ);
      (60 / 61 : ℝ),
      (88 / 61 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT1]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT3 : cartF^[3] !![1, 0; 0, 0] = !![
      (1817 / 949 : ℝ),
      (900 / 949 : ℝ);
      (900 / 949 : ℝ),
      (1388 / 949 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT2]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT4 : cartF^[4] !![1, 0; 0, 0] = !![
      (29249 / 14765 : ℝ),
      (14476 / 14765 : ℝ);
      (14476 / 14765 : ℝ),
      (21824 / 14765 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT3]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT5 : cartF^[5] !![1, 0; 0, 0] = !![
      (466665 / 233509 : ℝ),
      (232980 / 233509 : ℝ);
      (232980 / 233509 : ℝ),
      (349140 / 233509 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT4]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT6 : cartF^[6] !![1, 0; 0, 0] = !![
      (7457041 / 3729181 : ℝ),
      (3729180 / 3729181 : ℝ);
      (3729180 / 3729181 : ℝ),
      (5592360 / 3729181 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT5]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT7 : cartF^[7] !![1, 0; 0, 0] = !![
      (119302329 / 59659925 : ℝ),
      (59652004 / 59659925 : ℝ);
      (59652004 / 59659925 : ℝ),
      (89484604 / 59659925 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT6]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT8 : cartF^[8] !![1, 0; 0, 0] = !![
      (1908893153 / 954488461 : ℝ),
      (954415020 / 954488461 : ℝ);
      (954415020 / 954488461 : ℝ),
      (1431662608 / 954488461 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT7]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT9 : cartF^[9] !![1, 0; 0, 0] = !![
      (30542162057 / 15271157509 : ℝ),
      (15270948660 / 15271157509 : ℝ);
      (15270948660 / 15271157509 : ℝ),
      (22906401188 / 15271157509 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT8]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT10 : cartF^[10] !![1, 0; 0, 0] = !![
      (488672172209 / 244336191485 : ℝ),
      (244336109116 / 244336191485 : ℝ);
      (244336109116 / 244336191485 : ℝ),
      (366503675384 / 244336191485 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT9]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT11 : cartF^[11] !![1, 0; 0, 0] = !![
      (7818748796505 / 3909376076149 : ℝ),
      (3909375141060 / 3909376076149 : ℝ);
      (3909375141060 / 3909376076149 : ℝ),
      (5864063271180 / 3909376076149 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT10]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT12 : cartF^[12] !![1, 0; 0, 0] = !![
      (125099991146881 / 62550006750061 : ℝ),
      (62549990355660 / 62550006750061 : ℝ);
      (62549990355660 / 62550006750061 : ℝ),
      (93824996701920 / 62550006750061 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT11]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT13 : cartF^[13] !![1, 0; 0, 0] = !![
      (2001599874615849 / 1000799966377445 : ℝ),
      (1000799897835604 / 1000799966377445 : ℝ);
      (1000799897835604 / 1000799966377445 : ℝ),
      (1501199860153204 / 1000799966377445 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT12]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT14 : cartF^[14] !![1, 0; 0, 0] = !![
      (32025597485760593 / 16012798772080861 : ℝ),
      (16012798697413980 / 16012798772080861 : ℝ);
      (16012798697413980 / 16012798772080861 : ℝ),
      (24019197925565128 / 16012798772080861 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT13]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT15 : cartF^[15] !![1, 0; 0, 0] = !![
      (512409557572168697 / 256204779066000469 : ℝ),
      (256204779014261220 / 256204779066000469 : ℝ);
      (256204779014261220 / 256204779066000469 : ℝ),
      (384307168365396188 / 256204779066000469 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT14]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT16 : cartF^[16] !![1, 0; 0, 0] = !![
      (8198552921357563169 / 4099276463354800205 : ℝ),
      (4099276460202763756 / 4099276463354800205 : ℝ);
      (4099276460202763756 / 4099276463354800205 : ℝ),
      (6148914692792871344 / 4099276463354800205 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT15]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT17 : cartF^[17] !![1, 0; 0, 0] = !![
      (466821518698282545 / 233410759383485069 : ℝ),
      (830643271580340 / 830643271827349 : ℝ);
      (830643271580340 / 830643271827349 : ℝ),
      (350116138999042020 / 233410759383485069 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT16]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT18 : cartF^[18] !![1, 0; 0, 0] = !![
      (2098829547985102913521 / 1049414774005198750141 : ℝ),
      (1049414773967407778940 / 1049414774005198750141 : ℝ);
      (1049414773967407778940 / 1049414774005198750141 : ℝ),
      (1574122160930593270680 / 1049414774005198750141 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT17]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT19 : cartF^[19] !![1, 0; 0, 0] = !![
      (33581272767112825180569 / 16790636383597902112565 : ℝ),
      (16790636383597298476804 / 16790636383597902112565 : ℝ);
      (16790636383597298476804 / 16790636383597902112565 : ℝ),
      (25185954575295674821804 / 16790636383597902112565 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT18]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hT20 : cartF^[20] !![1, 0; 0, 0] = !![
      (537300364273008372490433 / 268650182137076326825261 : ℝ),
      (268650182136580867100940 / 268650182137076326825261 : ℝ);
      (268650182136580867100940 / 268650182137076326825261 : ℝ),
      (402975273205282574059648 / 268650182137076326825261 : ℝ)] := by
    rw [Function.iterate_succ_apply', hT19]
    exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  exact hT20

/-- Helper (no book label, l21:ex:cart): one Riccati step from `Q` for the cart. -/
lemma cart_iter1 : cartF^[1] !![1, 0; 0, 0] = !![9/5, 4/5; 4/5, 4/5] := by
  rw [Function.iterate_one]
  exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)

/-- Helper (no book label, l21:ex:cart): two Riccati steps from `Q` for the cart. -/
lemma cart_iter2 : cartF^[2] !![1, 0; 0, 0] = !![113/61, 60/61; 60/61, 88/61] := by
  rw [Function.iterate_succ_apply', cart_iter1]
  exact (Ch20.ch20_cart_step _ _ _ (by norm_num)).trans
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)

/-- Helper (no book label, l21:ex:cart): the observability matrix of the cart with `C = [1, 0]`. -/
lemma cart_obs_rank : (obsMatrix (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
    (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)).rank = 2 := by
  have hobs : obsMatrix (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![1,
      0] : Matrix (Fin 1) (Fin 2) ℝ) =
      Matrix.of fun (p : Fin 2 × Fin 1) (j : Fin 2) =>
        (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℝ) p.1 j := by
    ext ⟨k, i⟩ j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [obsMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hobs, rank_eq_iff_mulVec]
  intro v hv
  have h0 := congrFun hv (0, 0)
  have h1 := congrFun hv (1, 0)
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  ext i; fin_cases i <;> simp <;> linarith

/-- Helper (no book label, l21:ex:cart): the optimal closed-loop trajectory of the cart. -/
lemma cart_traj : ∀ x : ℕ → Fin 2 → ℝ, x 0 = ![1, 0] →
    (∀ t, x (t + 1) = (!![3/4, 1/2; -1/2, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) →
    x 1 = ![3/4, -1/2] ∧ x 2 = ![5/16, -3/8] ∧ x 3 = ![3/64, -5/32] ∧
    x 4 = ![-11/256, -3/128] ∧
    (!![-1/2, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x 0 = ![-1/2] ∧
    (!![-1/2, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x 1 = ![1/8] ∧
    (!![-1/2, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x 2 = ![7/32] ∧
    (!![-1/2, -1] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x 3 = ![17/128] ∧
    0 < x 3 0 ∧ x 4 0 < 0 ∧ (∀ t, -x t 0 ≤ -x 5 0) ∧ |-x 5 0 - 0.044| < 0.0005 := by
  intro x hx0 hx
  have h1 : x 1 = ![3/4, -1/2] := by
    rw [hx 0, hx0]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : x 2 = ![5/16, -3/8] := by
    rw [hx 1, h1]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h3 : x 3 = ![3/64, -5/32] := by
    rw [hx 2, h2]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h4 : x 4 = ![-11/256, -3/128] := by
    rw [hx 3, h3]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h5 : x 5 = ![-45/1024, 11/512] := by
    rw [hx 4, h4]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h6 : x 6 = ![-91/4096, 45/2048] := by
    rw [hx 5, h5]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hrec : ∀ t, x (t + 1 + 1) 0 = 3/4 * x (t + 1) 0 - 1/4 * x t 0 := by
    intro t
    rw [hx (t + 1), hx t]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hb : ∀ k, |x (k + 5) 0| ≤ 45/1024 ∧ |x (k + 6) 0| ≤ 45/1024 := by
    intro k
    induction k with
    | zero => rw [h5, h6]; norm_num [abs_of_neg]
    | succ k ih =>
      refine ⟨by rw [show k + 1 + 5 = k + 6 by ring]; exact ih.2, ?_⟩
      have e := hrec (k + 5)
      rw [show k + 5 + 1 + 1 = k + 1 + 6 by ring, show k + 5 + 1 = k + 6 by ring] at e
      rw [e]
      obtain ⟨a1, a2⟩ := abs_le.1 ih.1
      obtain ⟨b1, b2⟩ := abs_le.1 ih.2
      exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, by rw [h3]; norm_num, by rw [h4]; norm_num, ?_, ?_⟩
  · rw [hx0]; ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [h1]; ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · rw [h2]; ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · rw [h3]; ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · intro t
    rcases lt_or_ge t 5 with ht | ht
    · interval_cases t <;> simp [hx0, h1, h2, h3, h4, h5] <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 5 := ⟨t - 5, by omega⟩
      have := (hb k).1
      rw [h5]
      have := neg_abs_le (x (k + 5) 0)
      simp
      linarith [neg_le_abs (x (k + 5) 0)]
  · rw [h5]; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero]
    rw [abs_lt]; constructor <;> norm_num

/-- Helper (no book label, l21:ex:cart): the deadbeat trajectory of the cart and its cost. -/
lemma cart_db : ∀ x : ℕ → Fin 2 → ℝ, x 0 = ![1, 0] →
    (∀ t, x (t + 1) = (!![1/2, 1/4; -1, -1/2] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) →
    x 1 = ![1/2, -1] ∧ x 2 = 0 ∧ (!![-1, -3/2] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x 0 = ![-1] ∧
    (!![-1, -3/2] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x 1 = ![1] ∧
    ihlqrCost (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) (!![1] : Matrix (Fin 1) (Fin 1) ℝ) x
      (fun t => (!![-1, -3/2] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x t) = ((13/4 : ℝ) : EReal) := by
  have hQpsd : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    refine psd_of_quad (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun z => ?_
    simp [dotProduct, mulVec, Fin.sum_univ_two]; nlinarith [sq_nonneg (z 0)]
  have hR : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := (posDef_one_one 1).2 one_pos
  intro x hx0 hx
  have d1 : x 1 = ![1/2, -1] := by
    rw [hx 0, hx0]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have d2 : x 2 = 0 := by
    rw [hx 1, d1]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hz : ∀ t, x (t + 1 + 1) = 0 := by
    intro t
    induction t with
    | zero => exact d2
    | succ t ih => rw [hx (t + 1 + 1), ih, mulVec_zero]
  refine ⟨d1, d2, ?_, ?_, ihlqrCost_eq_of_tendsto hQpsd hR x _
    (tendsto_atTop_of_eventually_const (i₀ := 2) fun N hN => ?_)⟩
  · rw [hx0]; ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [d1]; ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 + 1 := ⟨N - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [hz i]; simp, hx0, show (0 + 1 : ℕ) = 1 from rfl, d1]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

/-- `l21:def:ihlqr` The infinite-horizon LQR problem: for `U = (u(0), u(1), …)` with states
`x(0) = x₀, x(1), …`, the cost is `J(U) = ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))`, and
`J⋆ = inf_U J(U)`.
DECISION: `J(U)` is the `ihlqrCost` (an `EReal`); stated as: it is the supremum of the
partial sums, equals the sum of the series when that converges and `⊤` when it diverges;
`J⋆` is the `ihlqrValue … x₀`, the infimum over trajectories from `x₀`. "Find an input
that minimizes" names the problem; existence is l21:thm:dare. -/
theorem ihlqr_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ihlqrCost Q R x u = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
        (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) →
      ihlqrCost Q R x u = (((∑' t, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ¬ Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) → ihlqrCost Q R x u = ⊤) ∧
    ihlqrValue A B Q R x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ c = ihlqrCost Q R x u} :=
  LinearSystems.ihlqr_problem_spec A B Q R _hQ _hR x₀

/-- `l21:ex:infinite` `A = diag(2, ½)`, `B = (0, 1)ᵀ`, `Q = I`, `R = 1`, `x₀ = (1, 1)ᵀ`: every
input leaves `x₁(t) = 2ᵗ`, so `J(U) ≥ ∑ 4ᵗ = ∞` for every `U` and `J⋆ = +∞`. With
`x₁(t + 1) = ½x₁(t)` instead, `U = 0` gives `x₁(t) = x₂(t) = 2⁻ᵗ` and costs `8/3`; with
`B = (1, 1)ᵀ`, `det [B, AB] = -3/2 ≠ 0`, `(A, B)` is controllable and some input has finite cost;
with `Q = diag(0, 1)`, `U = 0` costs `4/3` although `x₁` grows without bound.
DECISION: "`J(U) ≥ ∑ 4ᵗ = ∞`" is `J(U) = ⊤` for every trajectory from `x₀`; the three variants
change one datum each; "the next proposition provides an input of finite cost" is
`J⋆ < ⊤`; "grows without bound" is: for every `M` some `x₁(t) > M`; the commentary ("the problem
is empty", "perfectly useful") is not formalized. -/
theorem infinite_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1/2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let x₀ : Fin 2 → ℝ := ![1, 1]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 0; 0, 1/2]
    let B' : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let Q' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    (∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (∀ t, x t 0 = 2 ^ t) ∧ ihlqrCost Q R x u = ⊤) ∧
    ihlqrValue A B Q R x₀ = ⊤ ∧
    (∀ x : ℕ → Fin 2 → ℝ, x 0 = x₀ → (∀ t, x (t + 1) = A' *ᵥ x t + B *ᵥ (0 : Fin 1 → ℝ)) →
      (∀ t, x t 0 = (2 : ℝ)⁻¹ ^ t ∧ x t 1 = (2 : ℝ)⁻¹ ^ t) ∧
      ihlqrCost Q R x (fun _ => 0) = ((8 / 3 : ℝ) : EReal)) ∧
    (!![B' 0 0, (A * B') 0 0; B' 1 0, (A * B') 1 0] : Matrix (Fin 2) (Fin 2) ℝ).det = -3/2 ∧
    (ctrbMatrix A B').rank = 2 ∧ ihlqrValue A B' Q R x₀ < ⊤ ∧
    (∀ x : ℕ → Fin 2 → ℝ, x 0 = x₀ → (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (0 : Fin 1 → ℝ)) →
      ihlqrCost Q' R x (fun _ => 0) = ((4 / 3 : ℝ) : EReal) ∧ ∀ M : ℝ, ∃ t, M < x t 0) := by
  dsimp only
  have hQ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := PosSemidef.one
  have hR : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := (posDef_one_one 1).2 one_pos
  have hQ' : (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    refine psd_of_quad (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun z => ?_
    simp [dotProduct, mulVec, Fin.sum_univ_two]; nlinarith [sq_nonneg (z 1)]
  -- first component along `A`
  have hx0comp : ∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ), x 0 = ![1, 1] →
      (∀ t, x (t + 1) = !![2, 0; 0, 1/2] *ᵥ x t + !![0; 1] *ᵥ u t) → ∀ t, x t 0 = 2 ^ t := by
    intro x u hx0 hx t
    induction t with
    | zero => simp [hx0]
    | succ t ih =>
      rw [hx t]; simp [dotProduct, Fin.sum_univ_two, ih, pow_succ]; ring
  have hstage : ∀ (v : Fin 2 → ℝ) (w : Fin 1 → ℝ),
      v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) + w ⬝ᵥ ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w) =
        v 0 ^ 2 + v 1 ^ 2 + w 0 ^ 2 := fun v w => by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  have htop : ∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ), x 0 = ![1, 1] →
      (∀ t, x (t + 1) = !![2, 0; 0, 1/2] *ᵥ x t + !![0; 1] *ᵥ u t) →
      ihlqrCost 1 !![1] x u = ⊤ := by
    intro x u hx0 hx
    rw [ihlqrCost_eq_iSup]
    refine ereal_iSup_eq_top (tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop)
    calc (N : ℝ) = ∑ t ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun t _ => by
        rw [hstage, hx0comp x u hx0 hx t]
        nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := t), sq_nonneg (x t 1),
          sq_nonneg (u t 0)]
  have hgeo : ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ c : ℝ,
      Tendsto (fun N => ∑ t ∈ Finset.range N, c * r ^ t) atTop (𝓝 (c * (1 - r)⁻¹)) :=
    fun r h0 h1 c => ((hasSum_geometric_of_lt_one h0 h1).mul_left c).tendsto_sum_nat
  -- `x(t) = 2⁻ᵗ(1, 1)` along `A'` with `u = 0`
  have hhalf : ∀ x : ℕ → Fin 2 → ℝ, x 0 = ![1, 1] →
      (∀ t, x (t + 1) = !![1/2, 0; 0, 1/2] *ᵥ x t + !![0; 1] *ᵥ (0 : Fin 1 → ℝ)) →
      ∀ t, x t 0 = (2 : ℝ)⁻¹ ^ t ∧ x t 1 = (2 : ℝ)⁻¹ ^ t := by
    intro x hx0 hx t
    induction t with
    | zero => simp [hx0]
    | succ t ih =>
      rw [hx t]; simp [dotProduct, Fin.sum_univ_two, ih.1, ih.2, pow_succ]; ring_nf
  have hctrb : ctrbMatrix (!![2, 0; 0, 1/2] : Matrix (Fin 2) (Fin 2) ℝ) !![1; 1] =
      Matrix.of fun (i : Fin 2) (p : Fin 2 × Fin 1) =>
        (![![1, 2], ![1, 1/2]] : Fin 2 → Fin 2 → ℝ) i p.1 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      norm_num [ctrbMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (ctrbMatrix (!![2, 0; 0, 1/2] : Matrix (Fin 2) (Fin 2) ℝ) !![1; 1]).rank = 2 := by
    rw [rank_eq_iff_vecMul]
    intro η hη
    rw [hctrb] at hη
    have h0 := congrFun hη (0, 0)
    have h1 := congrFun hη (1, 0)
    simp [vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  refine ⟨fun x u hx0 hx => ⟨hx0comp x u hx0 hx, htop x u hx0 hx⟩, ?_, fun x hx0 hx => ?_, ?_,
    hrank, ?_, fun x hx0 hx => ?_⟩
  · exact top_le_iff.1 (le_ihlqrValue _ _ _ _ _ _ fun x u hx0 hx => (htop x u hx0 hx).ge)
  · refine ⟨hhalf x hx0 hx, ihlqrCost_eq_of_tendsto hQ hR x _ ?_⟩
    have h := hgeo (1/4) (by norm_num) (by norm_num) 2
    rw [show (2 : ℝ) * (1 - 1/4)⁻¹ = 8/3 by norm_num] at h
    refine h.congr fun N => Finset.sum_congr rfl fun t _ => ?_
    rw [hstage, (hhalf x hx0 hx t).1, (hhalf x hx0 hx t).2]
    have e : ((2 : ℝ)⁻¹ ^ t) ^ 2 = (1 / 4) ^ t := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    simp only [Pi.zero_apply, e]; ring
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · obtain ⟨hc1, -⟩ := ihlqrValue_lt_top_of_controllable _ _ _ _ hQ hR hrank
    obtain ⟨x, u, hx0, hx, hc⟩ := hc1 ![1, 1]
    exact lt_of_le_of_lt (by rw [← hx0]; exact ihlqrValue_le_cost _ _ _ _ x u hx) hc
  · have h0 := hx0comp x 0 hx0 (by simpa using hx)
    have h1 : ∀ t, x t 1 = (2 : ℝ)⁻¹ ^ t := by
      intro t
      induction t with
      | zero => simp [hx0]
      | succ t ih => rw [hx t]; simp [dotProduct, Fin.sum_univ_two, ih, pow_succ]; ring
    refine ⟨ihlqrCost_eq_of_tendsto hQ' hR x _ ?_, fun M => ?_⟩
    · have h := hgeo (1/4) (by norm_num) (by norm_num) 1
      rw [show (1 : ℝ) * (1 - 1/4)⁻¹ = 4/3 by norm_num] at h
      refine h.congr fun N => Finset.sum_congr rfl fun t _ => ?_
      have e : (1 : ℝ) * (1 / 4) ^ t = (2 : ℝ)⁻¹ ^ t * (2 : ℝ)⁻¹ ^ t := by
        rw [← mul_pow]; norm_num
      rw [e]
      simp [dotProduct, mulVec, Fin.sum_univ_two, h1 t]
    · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
      exact ⟨t, by rw [h0 t]; exact ht⟩

/-- `l21:pro:controllable` If `(A, B)` is controllable, then for every `x₀` some input has
`J(U) < ∞`; in fact there is a symmetric `P̄ ≥ 0`, independent of `x₀`, with `J⋆ ≤ x₀ᵀP̄x₀`.
DECISION: "controllable" is `rank 𝒞(A, B) = n`; "independent of `x₀`" is the order `∃ P̄, ∀ x₀`. -/
theorem controllable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (hAB : (ctrbMatrix A B).rank = n) :
    (∀ x₀ : Fin n → ℝ, ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ ihlqrCost Q R x u < ⊤) ∧
    ∃ Pbar : Matrix (Fin n) (Fin n) ℝ, Pbar.PosSemidef ∧
      ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ ≤ ((x₀ ⬝ᵥ (Pbar *ᵥ x₀) : ℝ) : EReal) :=
  LinearSystems.ihlqrValue_lt_top_of_controllable A B Q R _hQ _hR hAB

/-- `l21:pro:feedbackcost` Let `A + BK` be Schur and `P_K` the unique solution of the Stein
equation `P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Then `P_K = P_Kᵀ ≥ 0`, and `u(t) = Kx(t)` has
cost `J = x₀ᵀP_Kx₀` for every `x₀`. Consequently, if `(A, B)` is stabilizable, `J⋆ < ∞` for every
`x₀`.
DECISION: "the unique solution" is stated (a solution exists and is unique), and `P_K` is any
matrix solving the equation; the trajectory of `u = Kx` from `x₀` is `x(t + 1) = (A + BK)x(t)`;
the consequence ("if `(A, B)` is stabilizable") is the separate `feedbackcost_stabilizable`. -/
theorem feedbackcost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) ∧
    PK.PosSemidef ∧
    (∀ (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal)) :=
  LinearSystems.ihlqrCost_stateFeedback A B Q R _hQ _hR K hK PK hPK

/-- `l21:pro:feedbackcost` (part: consequence) If `(A, B)` is stabilizable then `J⋆ < ∞` for every
`x₀`. -/
theorem feedbackcost_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤ :=
  LinearSystems.ihlqrValue_lt_top_of_stabilizable A B Q R _hQ _hR _hAB

/-- `l21:pro:necessary` Write `Q = CᵀC` with `(A, C)` detectable. If `J⋆ < ∞` for every `x₀`, then
`(A, B)` is stabilizable.
DECISION: `C : Matrix (Fin p) (Fin n) ℝ` for some `p`; `Q ≥ 0` follows from `Q = CᵀC`, so only
`R > 0` is assumed besides. -/
theorem necessary {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hdet : IsDetectableDT A C)
    (hfin : ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤) :
    IsStabilizableDT A B :=
  LinearSystems.stabilizable_of_ihlqrValue_lt_top A B Q R C _hR _hQC _hdet hfin

/-- `l21:def:value` The value function `V(z) = inf_U ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` subject
to `x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)`, over all input sequences.
DECISION: `V` is the `ihlqrValue`; stated as its unfolding with the cost written out as
the supremum of its partial sums. -/
theorem value_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) :
    ihlqrValue A B Q R z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)} :=
  LinearSystems.ihlqrValue_spec A B Q R z

/-- `l21:pro:bellman` Stationary Bellman equation: for every `z`,
`V(z) = zᵀQz + inf_w (wᵀRw + V(Az + Bw))`. If `V(z) < ∞`, an input sequence from `z` is optimal
iff `u(0)` attains the infimum and the tail `(u(1), u(2), …)` is optimal from `Az + Bu(0)`.
DECISION: in `EReal`; "optimal" means the cost of the trajectory equals `V(z)`; the tail is the
shifted trajectory `(x(t + 1), u(t + 1))`. -/
theorem bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let V := ihlqrValue A B Q R
    (∀ z, V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
    ∀ z, V z < ⊤ → ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (ihlqrCost Q R x u = V z ↔
        (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0) =
            ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) = V (A *ᵥ z + B *ᵥ u 0)) :=
  LinearSystems.ihlqrValue_bellman A B Q R _hQ _hR

/-- `l21:def:dare` The DARE `P = Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA` in the unknown `P = Pᵀ` with
`R + BᵀPB > 0`; to a solution are associated the gain `K = -(R + BᵀPB)⁻¹BᵀPA` and the closed-loop
matrix `A + BK`.
DECISION: the `IsDARESolution`, stated as its unfolding; the gain is the
`lqrGain A B R P`, stated as its formula; "closed-loop matrix" is a name. -/
theorem dare_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (IsDARESolution A B Q R P ↔ Pᵀ = P ∧ (R + Bᵀ * P * B).PosDef ∧
      P = Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
    lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) :=
  LinearSystems.isDARESolution_spec A B Q R P

/-- `l21:lem:square` Let `P = Pᵀ` solve the DARE, `S = R + BᵀPB > 0`, `K = -S⁻¹BᵀPA`. For every
input sequence, every `x(0) = z` and every `N ≥ 1`,
`∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) = zᵀPz - x(N)ᵀPx(N) + ∑_{t<N} (u(t) - Kx(t))ᵀS(u(t) - Kx(t))`.
DECISION: the standing weights hypotheses are assumed; the states follow the dynamics up to
`N - 1` (all `t`, as the standing convention). -/
theorem square (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) :
    let S := R + Bᵀ * P * B
    let K := lqrGain A B R P
    ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ), 1 ≤ N → x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x N ⬝ᵥ (P *ᵥ x N) +
          ∑ t ∈ Finset.range N, (u t - K *ᵥ x t) ⬝ᵥ (S *ᵥ (u t - K *ᵥ x t)) :=
  LinearSystems.dare_completion_of_squares A B Q R _hQ _hR P hP

/-- `l21:thm:dare` Let `(A, B)` be stabilizable, `P^{(0)} = 0`, `P^{(N+1)}` the Riccati step of
`P^{(N)}`, so that `zᵀP^{(N)}z` is the minimum `N`-step cost from `z` with no terminal cost.
(i) `0 = P^{(0)} ≤ P^{(1)} ≤ ⋯ ≤ P_K̃` for every `K̃` with `A + BK̃` Schur, and `P^{(N)}` converges
to `P = Pᵀ ≥ 0`; (ii) `P` solves the DARE; (iii) `V(z) = zᵀPz` for every `z`; `u(t) = Kx(t)`,
`K = -(R + BᵀPB)⁻¹BᵀPA`, is an optimal input from every initial state, and the unique one.
DECISION: `P^{(N)} = (riccatiStep A B Q R)^[N] 0`; "the minimum `N`-step cost with no terminal
cost" is the approved `lqrValue` with `Q_f = 0` (a stated conjunct); `P_K̃` is any solution of the
Stein equation of l21:pro:feedbackcost; the limit is in the matrix topology; "unique optimal
input" is the standing reading. -/
theorem dare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    (∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z)) ∧
    Pit 0 = 0 ∧ (∀ N, (Pit (N + 1) - Pit N).PosSemidef) ∧
    (∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ), IsSchur (A + B * Kt) →
      PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N, (PKt - Pit N).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto Pit atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P ∧
      (∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℕ → Fin n → ℝ, x 0 = z → (∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) →
          ihlqrCost Q R x (fun t => lqrGain A B R P *ᵥ x t) = ihlqrValue A B Q R z) ∧
        ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
          (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
          ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = lqrGain A B R P *ᵥ x t :=
  LinearSystems.riccatiSeq_tendsto_dare A B Q R _hQ _hR _hAB

/-- `l21:ex:scalar` `x(t + 1) = 2x(t) + u(t)`, `Q = R = 1`. The DARE is `p = 1 + 4p - 4p²/(1 + p)`,
i.e. `p² - 4p - 1 = 0`, roots `2 ± √5`. From `P^{(0)} = 0`: `1, 3, 4, 21/5, 55/13, 144/34, …`,
increasing to `2 + √5 ≈ 4.236`; `2 - √5 ≈ -0.236` is not positive semidefinite. The least cost
from `x₀` is `(2 + √5)x₀²`, from `x₀ = 1` about `4.24`, less than the cost `5` of the deadbeat
input `u(0) = -2`, which reaches the origin in one step. The gain is
`K = -2p/(1 + p) = -(1 + √5)/2 ≈ -1.618` and the closed loop `x(t + 1) = (3 - √5)/2·x(t)`,
`≈ 0.382`, is stable. The gains `K^{(N)}` are `-1, -3/2, -8/5, -21/13, …`, the multipliers
`2 + K^{(N)}` are `1, 1/2, 2/5, 5/13, …`: the one-step gain leaves the closed loop on the stability
boundary, and every longer horizon stabilizes.
DECISION: `1 × 1` matrices; the DARE's solutions are stated both as the scalar equation (for
`1 + p ≠ 0`) and through `IsDARESolution`; "the deadbeat input" is `u(0) = -2`, `u(t) = 0` after,
whose trajectory is `x(1) = 0`; "every longer horizon stabilizes" is `|2 + K^{(N)}| < 1` for all
`N ≥ 2`; the Fibonacci remark points to an exercise and is not formalized. -/
theorem scalar_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Pit : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    let Kit : ℕ → ℝ := fun N => lqrGain A B R (Pit N) 0 0
    (∀ p : ℝ, 1 + p ≠ 0 →
      (p = 1 + 4 * p - 4 * p ^ 2 / (1 + p) ↔ p ^ 2 - 4 * p - 1 = 0)) ∧
    (∀ p : ℝ, p ^ 2 - 4 * p - 1 = 0 ↔ p = 2 + Real.sqrt 5 ∨ p = 2 - Real.sqrt 5) ∧
    (∀ p : ℝ, IsDARESolution A B Q R !![p] ↔ p = 2 + Real.sqrt 5 ∨ p = 2 - Real.sqrt 5) ∧
    Pit 1 = !![1] ∧ Pit 2 = !![3] ∧ Pit 3 = !![4] ∧ Pit 4 = !![21/5] ∧ Pit 5 = !![55/13] ∧
    Pit 6 = !![144/34] ∧
    (∀ N, Pit N 0 0 ≤ Pit (N + 1) 0 0) ∧ Tendsto Pit atTop (𝓝 !![2 + Real.sqrt 5]) ∧
    |2 + Real.sqrt 5 - 4.236| < 0.0005 ∧ |2 - Real.sqrt 5 - (-0.236)| < 0.0005 ∧
    ¬ (!![2 - Real.sqrt 5] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    (∀ z : Fin 1 → ℝ, ihlqrValue A B Q R z = (((2 + Real.sqrt 5) * z 0 ^ 2 : ℝ) : EReal)) ∧
    |(2 + Real.sqrt 5) * 1 ^ 2 - 4.24| < 0.005 ∧
    (∀ (x : ℕ → Fin 1 → ℝ) (u : ℕ → Fin 1 → ℝ), x 0 = ![1] →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) → u 0 = ![-2] → (∀ t, 1 ≤ t → u t = 0) →
      x 1 = 0 ∧ ihlqrCost Q R x u = ((5 : ℝ) : EReal)) ∧
    2 + Real.sqrt 5 < 5 ∧
    lqrGain A B R !![2 + Real.sqrt 5] =
      !![-(2 * (2 + Real.sqrt 5)) / (1 + (2 + Real.sqrt 5))] ∧
    lqrGain A B R !![2 + Real.sqrt 5] = !![-(1 + Real.sqrt 5) / 2] ∧
    |-(1 + Real.sqrt 5) / 2 - (-1.618)| < 0.0005 ∧
    (A + B * lqrGain A B R !![2 + Real.sqrt 5]) = !![(3 - Real.sqrt 5) / 2] ∧
    |(3 - Real.sqrt 5) / 2 - 0.382| < 0.0005 ∧ |(3 - Real.sqrt 5) / 2| < 1 ∧
    (∀ N, Kit N = -2 * Pit N 0 0 / (1 + Pit N 0 0)) ∧
    Kit 1 = -1 ∧ Kit 2 = -3/2 ∧ Kit 3 = -8/5 ∧ Kit 4 = -21/13 ∧
    2 + Kit 1 = 1 ∧ 2 + Kit 2 = 1/2 ∧ 2 + Kit 3 = 2/5 ∧ 2 + Kit 4 = 5/13 ∧
    |2 + Kit 1| = 1 ∧ ∀ N, 2 ≤ N → |2 + Kit N| < 1 := by
  dsimp only
  have hQ : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := (posSemidef_one_one 1).2 zero_le_one
  have hR : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := (posDef_one_one 1).2 one_pos
  have hAB := isStabilizableDT_one_one 2 1 one_ne_zero
  obtain ⟨-, -, hmono, -, P, hP, hPpsd, hdare, hV, -, -⟩ := dare _ _ _ _ hQ hR hAB
  have hs5 := sqrt5_bounds
  have h55 := (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  set F := riccatiStep (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] !![1] with hF
  have hstep : ∀ p : ℝ, 1 + p ≠ 0 → F !![p] = !![(1 + 5 * p) / (1 + p)] := by
    intro p hp
    rw [hF, riccatiStep_one_one]
    refine one_one_congr ?_
    rw [eq_div_iff hp]
    have : 1 + 1 * p * 1 = 1 + p := by ring
    rw [this]
    field_simp
    ring
  have hit : ∀ N, F^[N + 1] 0 = F (F^[N] 0) := fun N => Function.iterate_succ_apply' _ _ _
  have hP0 : F^[0] (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![0] := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hP1 : F^[1] 0 = !![1] := by
    rw [hit, hP0, hstep 0 (by norm_num)]; exact one_one_congr (by norm_num)
  have hP2 : F^[2] 0 = !![3] := by
    rw [hit, hP1, hstep 1 (by norm_num)]; exact one_one_congr (by norm_num)
  have hP3 : F^[3] 0 = !![4] := by
    rw [hit, hP2, hstep 3 (by norm_num)]; exact one_one_congr (by norm_num)
  have hP4 : F^[4] 0 = !![21/5] := by
    rw [hit, hP3, hstep 4 (by norm_num)]; exact one_one_congr (by norm_num)
  have hP5 : F^[5] 0 = !![55/13] := by
    rw [hit, hP4, hstep (21/5) (by norm_num)]; exact one_one_congr (by norm_num)
  have hP6 : F^[6] 0 = !![144/34] := by
    rw [hit, hP5, hstep (55/13) (by norm_num)]; exact one_one_congr (by norm_num)
  have hpsd : ∀ N, 0 ≤ (F^[N] 0) 0 0 := fun N => by
    have h := iterate_riccatiStep_posSemidef hQ hR PosSemidef.zero (A := !![2]) (B := !![1]) N
    rw [eta_one_one ((riccatiStep _ _ _ _)^[N] 0), posSemidef_one_one] at h
    exact h
  have hmono' : ∀ N, (F^[N] 0) 0 0 ≤ (F^[N + 1] 0) 0 0 := fun N => by
    have h : 0 ≤ (F^[N + 1] 0 - F^[N] 0) 0 0 := by
      have h0 := hmono N
      rw [eta_one_one (F^[N + 1] 0 - F^[N] 0), posSemidef_one_one] at h0
      exact h0
    rw [Matrix.sub_apply] at h
    linarith
  have hdareiff : ∀ p : ℝ, IsDARESolution (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] !![1]
      !![p] ↔ p = 2 + Real.sqrt 5 ∨ p = 2 - Real.sqrt 5 := by
    intro p
    rw [← scalar_roots]
    constructor
    · rintro ⟨-, hS, he⟩
      rw [gain_S_one_one, posDef_one_one] at hS
      have hp : 1 + p ≠ 0 := by linarith
      rw [← hF, hstep p hp] at he
      have he' := congrFun (congrFun he 0) 0
      simp only [of_apply, cons_val', empty_val', cons_val_fin_one] at he'
      rw [eq_div_iff hp] at he'
      nlinarith
    · intro hp2
      have hp1 : 0 < 1 + p := by
        rcases (scalar_roots p).1 hp2 with rfl | rfl <;> linarith [hs5.1, hs5.2]
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_, ?_⟩
      · rw [gain_S_one_one, posDef_one_one]; linarith
      · rw [← hF, hstep p hp1.ne']
        refine one_one_congr ?_
        rw [eq_div_iff hp1.ne']
        nlinarith
  have hPval : P = !![2 + Real.sqrt 5] := by
    rw [eta_one_one P] at hdare hPpsd ⊢
    rw [posSemidef_one_one] at hPpsd
    rcases (hdareiff _).1 hdare with h | h
    · rw [h]
    · exfalso; rw [h] at hPpsd; linarith [hs5.1]
  have hgain : lqrGain (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] !![2 + Real.sqrt 5] =
      !![-(1 + Real.sqrt 5) / 2] := by
    rw [lqrGain_one_one]
    refine one_one_congr ?_
    have h3 : (1 + 1 * (2 + Real.sqrt 5) * 1) ≠ 0 := by linarith [hs5.1]
    field_simp
    linear_combination h55
  have hKit : ∀ N, lqrGain (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] (F^[N] 0) 0 0 =
      -2 * (F^[N] 0) 0 0 / (1 + (F^[N] 0) 0 0) := fun N => by
    have hp := hpsd N
    rw [eta_one_one (F^[N] 0), lqrGain_one_one]
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    have : 1 + (F^[N] 0) 0 0 ≠ 0 := by linarith
    field_simp
  have hval : ∀ (N : ℕ) (q : ℝ), F^[N] 0 = !![q] → (F^[N] 0) 0 0 = q := fun N q h => by
    rw [h]; rfl
  have hmon : Monotone fun N => (F^[N] 0) 0 0 := monotone_nat_of_le_succ hmono'
  refine ⟨fun p hp => ⟨fun h => ?_, fun h => ?_⟩, scalar_roots, hdareiff, hP1, hP2, hP3, hP4, hP5,
    hP6, hmono', by rw [← hPval]; exact hP, ?_, ?_, ?_, fun z => by rw [hV, hPval, quad_one_one],
    ?_, fun x u hx0 hx hu0 hu => ?_, by linarith [hs5.2], ?_, hgain, ?_, ?_, ?_, ?_, hKit, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun N hN => ?_⟩
  · have hX : 4 * p ^ 2 / (1 + p) = 1 + 3 * p := by linarith
    rw [div_eq_iff hp] at hX
    nlinarith
  · have hX : 4 * p ^ 2 / (1 + p) = 1 + 3 * p := by rw [div_eq_iff hp]; nlinarith
    linarith
  · rw [abs_lt]; constructor <;> norm_num <;> linarith [hs5.1, hs5.2]
  · rw [abs_lt]; constructor <;> norm_num <;> linarith [hs5.1, hs5.2]
  · rw [posSemidef_one_one]; linarith [hs5.1]
  · rw [abs_lt]; constructor <;> norm_num <;> linarith [hs5.1, hs5.2]
  · have hx1 : x 1 = 0 := by
      rw [hx 0, hx0, hu0]; ext i; fin_cases i; simp
    have hxt : ∀ t, x (t + 1) = 0 := by
      intro t
      induction t with
      | zero => exact hx1
      | succ t ih => rw [hx (t + 1), ih, hu (t + 1) (by omega)]; simp
    refine ⟨hx1, ihlqrCost_eq_of_tendsto hQ hR x u (tendsto_atTop_of_eventually_const
      (i₀ := 1) fun N hN => ?_)⟩
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i _ => by
      rw [hxt i, hu (i + 1) (by omega)]; simp, hx0, hu0]
    simp [mulVec, dotProduct]; norm_num
  · rw [lqrGain_one_one]
    refine one_one_congr ?_
    ring
  · rw [abs_lt]; constructor <;> norm_num <;> linarith [hs5.1, hs5.2]
  · rw [hgain]; ext i j; fin_cases i; fin_cases j; simp; ring
  · rw [abs_lt]; constructor <;> norm_num <;> linarith [hs5.1, hs5.2]
  · rw [abs_lt]; constructor <;> linarith [hs5.1, hs5.2]
  · rw [hKit, hval 1 1 hP1]; norm_num
  · rw [hKit, hval 2 3 hP2]; norm_num
  · rw [hKit, hval 3 4 hP3]; norm_num
  · rw [hKit, hval 4 _ hP4]; norm_num
  · rw [hKit, hval 1 1 hP1]; norm_num
  · rw [hKit, hval 2 3 hP2]; norm_num
  · rw [hKit, hval 3 4 hP3]; norm_num
  · rw [hKit, hval 4 _ hP4]; norm_num
  · rw [hKit, hval 1 1 hP1]; norm_num
  · rw [hKit]
    have h3 : 3 ≤ (F^[N] 0) 0 0 := by rw [← hval 2 3 hP2]; exact hmon hN
    have hp1 : 0 < 1 + (F^[N] 0) 0 0 := by linarith
    have he : 2 + -2 * (F^[N] 0) 0 0 / (1 + (F^[N] 0) 0 0) = 2 / (1 + (F^[N] 0) 0 0) := by
      field_simp; ring
    rw [he, abs_lt]
    constructor
    · have := div_pos (two_pos (α := ℝ)) hp1; linarith
    · rw [div_lt_one hp1]; linarith

/-- `l21:ex:zeroQ` `x(t + 1) = 2x(t) + u(t)`, `R = 1`, `Q = 0`. The DARE is `p(1 + p) = 4p`, with
the two solutions `p = 0` and `p = 3`, both positive semidefinite. The recursion from `0` stays at
`0`, so `P = 0`, `V ≡ 0`, the optimal input is `u = Kx` with `K = 0`, and the closed loop
`x(t + 1) = 2x(t)` is unstable. For `p = 3`: gain `-3/2`, closed loop `½`, stable, and
`u = -(3/2)x` has cost exactly `3x₀²`, since `x(N)ᵀPx(N) → 0` along it. `(A, C) = (2, 0)` is not
detectable.
DECISION: `1 × 1` matrices; `C = 0` with `Q = CᵀC`; "unstable" is `¬ IsSchur`; the DARE's
solutions through `IsDARESolution`; the explanation of why the regulator does nothing is not
formalized. -/
theorem zeroQ_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let C : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Pit : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    (∀ p : ℝ, 1 + p ≠ 0 → (p = 4 * p - 4 * p ^ 2 / (1 + p) ↔ p * (1 + p) = 4 * p)) ∧
    (∀ p : ℝ, IsDARESolution A B Q R !![p] ↔ p = 0 ∨ p = 3) ∧
    (!![0] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧ (!![3] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    (∀ N, Pit N = 0) ∧ Tendsto Pit atTop (𝓝 0) ∧
    (∀ z, ihlqrValue A B Q R z = 0) ∧ lqrGain A B R 0 = 0 ∧
    (∀ z : Fin 1 → ℝ, ∀ x : ℕ → Fin 1 → ℝ, x 0 = z →
      (∀ t, x (t + 1) = (A + B * lqrGain A B R 0) *ᵥ x t) →
      ihlqrCost Q R x (fun t => lqrGain A B R 0 *ᵥ x t) = ihlqrValue A B Q R z) ∧
    A + B * lqrGain A B R 0 = !![2] ∧ ¬ IsSchur (A + B * lqrGain A B R 0) ∧
    lqrGain A B R !![3] = !![-3/2] ∧ A + B * lqrGain A B R !![3] = !![1/2] ∧
    IsSchur (A + B * lqrGain A B R !![3]) ∧
    (∀ (z : Fin 1 → ℝ) (x : ℕ → Fin 1 → ℝ), x 0 = z →
      (∀ t, x (t + 1) = (A + B * lqrGain A B R !![3]) *ᵥ x t) →
      Tendsto (fun N => x N ⬝ᵥ (!![3] *ᵥ x N)) atTop (𝓝 0) ∧
      ihlqrCost Q R x (fun t => lqrGain A B R !![3] *ᵥ x t) = ((3 * z 0 ^ 2 : ℝ) : EReal)) ∧
    Q = Cᵀ * C ∧ ¬ IsDetectableDT A C := by
  dsimp only
  have hQ0 : (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![0] := eta_one_one 0
  have hQ : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := PosSemidef.zero
  have hR : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := (posDef_one_one 1).2 one_pos
  have hAB := isStabilizableDT_one_one 2 1 one_ne_zero
  have hit0 : ∀ N, (riccatiStep (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] 0 !![1])^[N] 0 = 0 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [Function.iterate_succ_apply', ih]; simp [riccatiStep]
  obtain ⟨-, -, -, -, P, hP, -, hdare, hV, -, hopt⟩ := dare _ _ _ _ hQ hR hAB
  have hP0 : P = 0 := by
    have : Tendsto (fun N => (riccatiStep (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] 0 !![1])^[N] 0)
        atTop (𝓝 0) := by simp only [hit0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hP this
  subst hP0
  have hstep : ∀ p : ℝ, riccatiStep (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] 0 !![1] !![p] =
      !![4 * p - 4 * p ^ 2 / (1 + p)] := by
    intro p
    rw [hQ0, riccatiStep_one_one]
    refine one_one_congr ?_
    have : 1 + 1 * p * 1 = 1 + p := by ring
    rw [this, div_eq_mul_inv]
    ring
  have hg0 : lqrGain (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] 0 = 0 := by simp [lqrGain]
  have hg3 : lqrGain (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] !![3] = !![-3/2] := by
    rw [lqrGain_one_one]; exact one_one_congr (by norm_num)
  have hcl3 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * !![-3/2] = !![1/2] := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hcl0 : (!![2] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * 0 = !![2] := by simp
  have hS3 : IsSchur ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * !![-3/2]) := by
    rw [hcl3, isSchur_one_one]; norm_num [abs_of_pos]
  refine ⟨fun p hp => ⟨fun h => ?_, fun h => ?_⟩, fun p => ⟨fun h => ?_, fun h => ?_⟩,
    (posSemidef_one_one 0).2 le_rfl, (posSemidef_one_one 3).2 (by norm_num), hit0,
    by simp only [hit0]; exact tendsto_const_nhds, fun z => by rw [hV]; simp, hg0,
    fun z x hx0 hx => (hopt z).1 x hx0 hx, by rw [hg0, hcl0], by
      rw [hg0, hcl0, isSchur_one_one]; norm_num, hg3, by rw [hg3, hcl3], by rw [hg3]; exact hS3,
    fun z x hx0 hx => ?_, by simp, ?_⟩
  · have hX : 4 * p ^ 2 / (1 + p) = 3 * p := by linarith
    rw [div_eq_iff hp] at hX
    nlinarith
  · have hX : 4 * p ^ 2 / (1 + p) = 3 * p := by rw [div_eq_iff hp]; nlinarith
    linarith
  · obtain ⟨-, hS, he⟩ := h
    rw [gain_S_one_one, posDef_one_one] at hS
    rw [hstep] at he
    have he' := congrFun (congrFun he 0) 0
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one] at he'
    have hp : 1 + p ≠ 0 := by linarith
    have hX : 4 * p ^ 2 / (1 + p) = 3 * p := by linarith
    rw [div_eq_iff hp] at hX
    have : p * (p - 3) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · have hp1 : 0 < 1 + p := by rcases h with rfl | rfl <;> norm_num
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, ?_, ?_⟩
    · rw [gain_S_one_one, posDef_one_one]; linarith
    · rw [hstep]
      refine one_one_congr ?_
      rcases h with rfl | rfl <;> norm_num
  · rw [hg3] at hx
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hS3 x hx
    refine ⟨tendsto_bilin_zero hx0' hx0' _, ?_⟩
    have hPK : (!![3] : Matrix (Fin 1) (Fin 1) ℝ) =
        ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * !![-3/2])ᵀ * !![3] *
          ((!![2] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * !![-3/2]) + 0 +
          (!![-3/2] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * !![1] * !![-3/2] := by
      rw [hcl3]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; norm_num
    rw [hg3, (feedbackcost_aux _ _ _ _ hQ hR _ hS3 _ hPK).2.2 z x hx0 hx, quad_one_one]
  · rw [(dt_pbh (!![2] : Matrix (Fin 1) (Fin 1) ℝ) (!![1] : Matrix (Fin 1) (Fin 1) ℝ) 0).2]
    intro h
    have hr := h 2 (by norm_num)
    have hker : (fromRows ((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        toℂ (!![2] : Matrix (Fin 1) (Fin 1) ℝ)) (toℂ (0 : Matrix (Fin 1) (Fin 1)
            ℝ))) *ᵥ ![1] = 0 := by
      rw [fromRows_mulVec]
      ext i; rcases i with i | i <;> fin_cases i <;>
        simp [toℂ, mulVec, dotProduct, Matrix.one_apply]
    exact absurd hr (rank_lt_of_mulVec_eq_zero _ (by simp) hker).ne

/-- `l21:def:stabilizing` A solution `P = Pᵀ` of the DARE is stabilizing if its closed-loop matrix
`A + BK`, `K = -(R + BᵀPB)⁻¹BᵀPA`, is Schur.
DECISION: the `IsStabilizingDARESolution`, stated as its unfolding. -/
theorem stabilizing_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingDARESolution A B Q R P ↔
      IsDARESolution A B Q R P ∧ IsSchur (A + B * (-((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A))) :=
  LinearSystems.isStabilizingDARESolution_spec A B Q R P

/-- `l21:thm:stability` Let `(A, B)` be stabilizable and `(A, C)` detectable, `Q = CᵀC`, and `P`
the limit of l21:thm:dare. (i) `P` is stabilizing: the closed loop `x(t + 1) = (A + BK)x(t)` is
exponentially stable; (ii) `P` is the only positive semidefinite solution of the DARE, and the only
stabilizing solution; (iii) `P > 0` iff `(A, C)` is observable.
DECISION: "the limit of l21:thm:dare" is the hypothesis `P^{(N)} → P`; "exponentially stable" is
the approved `IsExponentiallyStableDT` of `y ↦ (A + BK)y` on `ℝⁿ`; "observable" is
`rank 𝒪(A, C) = n`. -/
theorem stability {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    (IsStabilizingDARESolution A B Q R P ∧
      IsExponentiallyStableDT (fun y => (A + B * lqrGain A B R P) *ᵥ y) Set.univ) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsStabilizingDARESolution A B Q R P' → P' = P) ∧
    (P.PosDef ↔ (obsMatrix A C).rank = n) :=
  LinearSystems.ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P _hP

/-- `l21:cor:anyterminal` Under the hypotheses of l21:thm:stability, let `Q_f = Q_fᵀ ≥ 0` and
`P_{Q_f}^{(N)}` the Riccati iterates started from `Q_f`. Then `P_{Q_f}^{(N)} → P`, the
stabilizing solution.
DECISION: `P_{Q_f}^{(N)} = (riccatiStep A B Q R)^[N] Q_f`; "the stabilizing solution" is stated
as `IsStabilizingDARESolution A B Q R P`. -/
theorem anyterminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef) :
    Tendsto (fun N => (riccatiStep A B Q R)^[N] Qf) atTop (𝓝 P) ∧
      IsStabilizingDARESolution A B Q R P :=
  LinearSystems.riccatiSeq_tendsto_of_terminal A B Q R C _hR _hQC _hAB _hAC P _hP Qf _hQf

/-- `l21:ex:cart` The cart `A = [1, 1; 0, 1]`, `B = (½, 1)ᵀ`, `Q = CᵀC`, `C = [1, 0]`, `R = 1`:
the open loop has the double eigenvalue `1`; `det [B, AB] = -1`, `(A, B)` controllable; `C` and
`CA = [1, 1]` independent, `(A, C)` observable. The iterates are `P^{(1)} = Q`,
`P^{(2)} = (1/5)[9, 4; 4, 4]`, `P^{(3)} = (1/61)[113, 60; 60, 88]`, approaching
`P = [2, 1; 1, 3/2]`, which solves the DARE exactly (`BᵀP = [2, 2]`, `R + BᵀPB = 4`,
`BᵀPA = [2, 4]`, `AᵀPA = [2, 3; 3, 11/2]`), with `det P = 2 > 0`. The gain is `K = [-½, -1]`,
`u = -½q - q̇`; the next velocity `q̇ + u = -½q`. The closed loop `A + BK = [¾, ½; -½, 0]` has
`λ² - ¾λ + ¼ = 0`, `λ = (3 ± i√7)/8`, of modulus `½` (`|λ|² = det(A + BK) = ¼`). From
`x₀ = (1, 0)ᵀ`: states `(1, 0), (¾, -½), (5/16, -3/8), (3/64, -5/32), (-11/256, -3/128)`, inputs
`-½, 1/8, 7/32, 17/128`; the cart crosses the origin at `t = 4` and overshoots by at most about
`0.044`, at `t = 5`. The optimal cost is `x₀ᵀPx₀ = 2`; over twenty steps (l20:ex:twenty) the least
cost falls short of it by less than `10⁻¹¹`. The deadbeat gain `K_db = [-1, -3/2]` makes
`A + BK_db` nilpotent and reaches the origin in two steps through `(½, -1)`, with inputs `-1`,
`1`; its cost matrix (Stein equation) is `P_{K_db} = [13/4, 17/8; 17/8, 41/16]` and its cost from
`x₀` is `13/4`, against the optimal `2`.
DECISION: "double eigenvalue" is `charpoly A = (X - 1)²`; "controllable"/"observable" are rank
`2`; "approach" is `P^{(N)} → P`; "crosses the origin at `t = 4`" is `q(3) > 0 > q(4)`;
"overshoots by at most about `0.044`, at `t = 5`" is `-q(t) ≤ -q(5)` for all `t` and
`|-q(5) - 0.044| < 0.0005`; the twenty-step cost is the approved `lqrValue` with `N = 20`,
`Q_f = Q`; "two steps" is `(A + BK_db)² = 0`; the interpretive remarks (drifting carts, gentle
pushes, "slower and cheaper", where the cost puts the eigenvalues) are not formalized. -/
theorem cart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Cᵀ * C
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Pit : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3/2]
    let K := lqrGain A B R P
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let Kdb : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -3/2]
    A.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 ∧ spectrum ℂ (toℂ A) = {1} ∧
    (!![B 0 0, (A * B) 0 0; B 1 0, (A * B) 1 0] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 ∧
    (ctrbMatrix A B).rank = 2 ∧ C * A = !![1, 1] ∧ (obsMatrix A C).rank = 2 ∧
    Pit 1 = Q ∧ Pit 2 = (1/5 : ℝ) • !![9, 4; 4, 4] ∧ Pit 3 = (1/61 : ℝ) • !![113, 60; 60, 88] ∧
    Tendsto Pit atTop (𝓝 P) ∧ IsDARESolution A B Q R P ∧
    Bᵀ * P = !![2, 2] ∧ R + Bᵀ * P * B = !![4] ∧ Bᵀ * P * A = !![2, 4] ∧
    Aᵀ * P * A = !![2, 3; 3, 11/2] ∧
    Q + Aᵀ * P * A -
      (1/4 : ℝ) • ((!![2; 4] : Matrix (Fin 2) (Fin 1) ℝ) * (!![2, 4] : Matrix (Fin 1) (Fin 2) ℝ)) =
        P ∧
    P.det = 2 ∧ P.PosDef ∧
    K = !![-1/2, -1] ∧
    (∀ z : Fin 2 → ℝ, (A *ᵥ z + B *ᵥ (K *ᵥ z)) 1 = -(1/2) * z 0) ∧
    A + B * K = !![3/4, 1/2; -1/2, 0] ∧
    (A + B * K).charpoly = Polynomial.X ^ 2 - Polynomial.C (3/4) * Polynomial.X +
      Polynomial.C (1/4) ∧
    spectrum ℂ (toℂ (A + B * K)) =
      {(3 + Complex.I * Real.sqrt 7) / 8, (3 - Complex.I * Real.sqrt 7) / 8} ∧
    (∀ μ ∈ spectrum ℂ (toℂ (A + B * K)), ‖μ‖ = 1/2) ∧ (A + B * K).det = 1/4 ∧
    (∀ x : ℕ → Fin 2 → ℝ, x 0 = x₀ → (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      x 1 = ![3/4, -1/2] ∧ x 2 = ![5/16, -3/8] ∧ x 3 = ![3/64, -5/32] ∧
      x 4 = ![-11/256, -3/128] ∧
      K *ᵥ x 0 = ![-1/2] ∧ K *ᵥ x 1 = ![1/8] ∧ K *ᵥ x 2 = ![7/32] ∧ K *ᵥ x 3 = ![17/128] ∧
      0 < x 3 0 ∧ x 4 0 < 0 ∧ (∀ t, -x t 0 ≤ -x 5 0) ∧ |-x 5 0 - 0.044| < 0.0005) ∧
    ihlqrValue A B Q R x₀ = ((2 : ℝ) : EReal) ∧ x₀ ⬝ᵥ (P *ᵥ x₀) = 2 ∧
    (0 ≤ 2 - lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 0 x₀ ∧
      2 - lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 0 x₀ < 1e-11) ∧
    (A + B * Kdb) ^ 2 = 0 ∧
    (∀ x : ℕ → Fin 2 → ℝ, x 0 = x₀ → (∀ t, x (t + 1) = (A + B * Kdb) *ᵥ x t) →
      x 1 = ![1/2, -1] ∧ x 2 = 0 ∧ Kdb *ᵥ x 0 = ![-1] ∧ Kdb *ᵥ x 1 = ![1] ∧
      ihlqrCost Q R x (fun t => Kdb *ᵥ x t) = ((13/4 : ℝ) : EReal)) ∧
    (!![13/4, 17/8; 17/8, 41/16] : Matrix (Fin 2) (Fin 2) ℝ) =
      (A + B * Kdb)ᵀ * !![13/4, 17/8; 17/8, 41/16] * (A + B * Kdb) + Q + Kdbᵀ * R * Kdb ∧
    x₀ ⬝ᵥ ((!![13/4, 17/8; 17/8, 41/16] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x₀) = 13/4 ∧
    (2 : ℝ) < 13/4 := by
  dsimp only
  have hQ : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) =
      !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hQpsd : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    have h := lqr_psd_conj PosSemidef.one (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)
    rwa [Matrix.mul_one, hQ] at h
  have hR : (!![1] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := (posDef_one_one 1).2 one_pos
  rw [hQ]
  have hdbM : (!![1, 1; 0,
      1] : Matrix (Fin 2) (Fin 2) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![-1, -3/2] : Matrix (Fin 1) (Fin 2) ℝ) = !![1/2, 1/4; -1, -1/2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdb2 : ((!![1, 1; 0,
      1] : Matrix (Fin 2) (Fin 2) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![-1, -3/2] : Matrix (Fin 1) (Fin 2) ℝ)) ^ 2 = 0 := by
    rw [hdbM, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAB : IsStabilizableDT (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] :=
    isStabilizableDT_of_isSchur (isSchur_of_isNilpotent ⟨2, hdb2⟩)
  have hobs2 : ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ + (!![1,
      0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ *
      (!![-2, -1] : Matrix (Fin 1) (Fin 2) ℝ)) ^ 2 = 0 := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAC : IsDetectableDT (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![1,
      0] : Matrix (Fin 1) (Fin 2) ℝ) :=
    (isDetectableDT_iff_transpose _ _).2 (isStabilizableDT_of_isSchur (isSchur_of_isNilpotent ⟨2,
        hobs2⟩))
  obtain ⟨-, -, -, -, Ps, hPs, -, -, hV, -, -⟩ := dare _ _ _ _ hQpsd hR hAB
  have stab := stability _ _ _ _ _ hR hQ.symm hAB hAC Ps hPs
  have hK : lqrGain (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1] !![2, 1; 1, 3/2] =
      !![-1/2, -1] :=
    (Ch20.ch20_cart_gain 2 1 (3/2) (by norm_num)).trans
      (by ext i j; fin_cases i; fin_cases j <;> norm_num)
  have hcl : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
      (!![-1/2, -1] : Matrix (Fin 1) (Fin 2) ℝ) = !![3/4, 1/2; -1/2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hstepP : riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0,
      0] !![1]
      !![2, 1; 1, 3/2] = !![2, 1; 1, 3/2] :=
    (Ch20.ch20_cart_step 2 1 (3/2) (by norm_num)).trans
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
  have hS : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
      (!![2, 1; 1, 3/2] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
      !![4] :=
    (Ch20.ch20_cart_S 2 1 (3/2)).trans (one_one_congr (by norm_num))
  have hdareP : IsDARESolution (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0, 0]
      !![1] !![2, 1; 1, 3/2] :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, by rw [hS, posDef_one_one]; norm_num,
      hstepP.symm⟩
  have hspec := spectrum_conj_pair (!![3/4, 1/2; -1/2, 0] : Matrix (Fin 2) (Fin 2) ℝ) 3 7 8
    (by norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num)
  have hnorm : Real.sqrt (3 ^ 2 + 7) / |(8 : ℝ)| = 1/2 := by
    rw [show (3 : ℝ) ^ 2 + 7 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    norm_num
  have hμ : ∀ μ ∈ spectrum ℂ (toℂ (!![3/4, 1/2; -1/2,
      0] : Matrix (Fin 2) (Fin 2) ℝ)), ‖μ‖ = 1/2 := by
    intro μ hμ
    rw [hspec] at hμ
    obtain ⟨n1, n2⟩ := norm_conj_pair 3 7 8 (by norm_num)
    rcases hμ with rfl | hμ
    · rw [n1, hnorm]
    · rw [Set.mem_singleton_iff.1 hμ, n2, hnorm]
  have hSchur : IsSchur ((!![1, 1; 0,
      1] : Matrix (Fin 2) (Fin 2) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
      lqrGain (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1] !![2, 1; 1, 3/2]) := by
    rw [hK, hcl]; intro μ h; rw [hμ μ h]; norm_num
  have hPeq : (!![2, 1; 1, 3/2] : Matrix (Fin 2) (Fin 2) ℝ) = Ps := stab.2.2.1 _ ⟨hdareP, hSchur⟩
  have hstep0 : riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0,
      0] !![1]
      0 = !![1, 0; 0, 0] := by simp [riccatiStep]
  have hPitT : ∀ k, (riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0,
      0]
      !![1])^[k + 1] 0 = (riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1]
      !![1, 0; 0, 0] !![1])^[k] !![1, 0; 0, 0] := fun k => by
    rw [Function.iterate_succ_apply, hstep0]
  have hctrb : ctrbMatrix (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] =
      Matrix.of fun (i : Fin 2) (p : Fin 2 × Fin 1) =>
        (![![1/2, 3/2], ![1, 1]] : Fin 2 → Fin 2 → ℝ) i p.1 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      norm_num [ctrbMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [Function.iterate_one, hstep0], ?_, ?_,
    by rw [hPeq]; exact hPs, hdareP, ?_, hS, ?_, ?_, ?_, ?_, ?_, hK, ?_, by rw [hK, hcl],
    ?_, by rw [hK, hcl, hspec]; push_cast; rfl,
    by rw [hK, hcl]; exact hμ, ?_, ?_, ?_, ?_, ?_, hdb2, ?_, ?_, ?_, by norm_num⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      ]
    norm_num
    rw [show (Polynomial.C (2 : ℝ)) = 2 from map_ofNat _ 2]
    ring
  · have h := spectrum_toℂ_fin_two (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (fun μ => by
      simp)
    rw [h, Set.pair_eq_singleton]
  · simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hctrb, rank_eq_iff_vecMul]
    intro η hη
    have h0 := congrFun hη (0, 0)
    have h1 := congrFun hη (1, 0)
    simp [vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply]
  · exact cart_obs_rank
  · rw [hPitT 1, cart_iter1]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [hPitT 2, cart_iter2]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [Matrix.det_fin_two]; norm_num
  · rw [hPeq]; exact (stab.2.2.2).2 cart_obs_rank
  · intro z; rw [hK]; simp [dotProduct, Fin.sum_univ_two]; ring
  · rw [hK, hcl, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      ]
    norm_num
  · rw [hK, hcl]; simp [Matrix.det_fin_two]; norm_num
  · intro x hx0 hx
    rw [hK, hcl] at hx
    rw [hK]; exact cart_traj x hx0 hx
  · rw [hV, ← hPeq]; simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [lqrValue_eq_riccati (fun _ => hQpsd) (fun _ => hR) hQpsd (t := 0) (by norm_num),
      riccatiSeq_const_eq_iterate _ _ _ _ _ 20 20 0 rfl, cart_twenty]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · intro x hx0 hx
    rw [hdbM] at hx
    exact cart_db x hx0 hx
  · rw [hdbM]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `l21:pro:lyapunov` Under the hypotheses of l21:thm:stability, `V(x) = xᵀPx` satisfies, along
every trajectory of `x(t + 1) = (A + BK)x(t)`, `V(x(t + 1)) - V(x(t)) = -(x(t)ᵀQx(t) +
u(t)ᵀRu(t)) ≤ 0` with `u(t) = Kx(t)`. If in addition `Q > 0`, `V` is a strict quadratic Lyapunov
function for the closed loop, and l10:thm:dtmain(v) gives its stability directly.
DECISION: "strict quadratic Lyapunov function" is `P > 0` and `(A + BK)ᵀP(A + BK) - P < 0`
(approved `conv-negdef`); "gives its stability" is `IsSchur (A + BK)`. -/
theorem lyapunov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    let K := lqrGain A B R P
    (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) → ∀ t,
      x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) - x t ⬝ᵥ (P *ᵥ x t) =
        -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ∧
      -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ≤ 0) ∧
    (Q.PosDef → P.PosDef ∧ (-((A + B * K)ᵀ * P * (A + B * K) - P)).PosDef ∧
      IsSchur (A + B * K)) :=
  LinearSystems.dare_lyapunov A B Q R C _hR _hQC _hAB _hAC P _hP

/-- `l21:pro:bestgain` Under the hypotheses of l21:thm:stability, for every `K̃` with `A + BK̃`
Schur, `P ≤ P_K̃`, with equality iff `K̃ = K`.
DECISION: `P_K̃` is any solution of the Stein equation of l21:pro:feedbackcost (unique there). -/
theorem bestgain {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Kt : Matrix (Fin m) (Fin n) ℝ) (_hKt : IsSchur (A + B * Kt)) (PKt : Matrix (Fin n) (Fin n) ℝ)
    (_hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) :
    (PKt - P).PosSemidef ∧ (PKt = P ↔ Kt = lqrGain A B R P) :=
  LinearSystems.lqrGain_dare_optimal A B Q R C _hR _hQC _hAB _hAC P _hP Kt _hKt PKt _hPKt

/-- `l21:def:rhc` Receding-horizon control: fix `N ≥ 1` and `Q_f = Q_fᵀ ≥ 0`; at each `t`, from
`x(t)`, let `û(t), …, û(t + N - 1)` minimize the `N`-step cost
`∑_{τ=t}^{t+N-1} (x(τ)ᵀQx(τ) + u(τ)ᵀRu(τ)) + x(t + N)ᵀQ_f x(t + N)`; the RHC law applies
`u(t) = û(t)`, discards the rest of the plan, and repeats at `t + 1` from `x(t + 1)`.
DECISION: the `IsRecedingHorizonLaw`, stated as its unfolding under the definition's
`N ≥ 1`, `Q_f ≥ 0` and the standing weights; the closed loop it
generates is `x(t + 1) = Ax(t) + Bκ_t(x(t))` (the "repeat" step). -/
theorem rhc_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) :
    IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ (t : ℕ) (z : Fin n → ℝ),
      (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z) ∧
      ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z →
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z →
        u t = κ t z :=
  LinearSystems.isRecedingHorizonLaw_spec A B Q Qf R N _hN _hQ _hQf _hR κ

/-- `l21:pro:rhc` With `P_N = Q_f` and `P_{N-1}, …, P_1` the Riccati recursion of
l20:thm:riccati, the RHC law with horizon `N` and terminal weight `Q_f` is the constant linear
state feedback `u(t) = K^{rh}_N x(t)`, `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. For `Q_f = Q`,
`K^{rh}_N = K^{(N)}`, the gain of `P^{(N)}`; for `Q_f = 0` it is `K^{(N-1)}`.
DECISION: the hypotheses of the definition (`N ≥ 1`, `Q_f ≥ 0`) and the standing weights are
assumed; "the RHC law is the feedback" is: `κ` is an RHC law iff `κ_t(z) = K^{rh}_N z` for all
`t`, `z` (so it exists, is unique, and is constant); `P_1` is the approved `riccatiSeq` at `t = 1`;
`K^{(N)}` is `lqrGain` of `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. -/
theorem rhc (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    (∀ κ : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ t z, κ t z = Krh *ᵥ z) ∧
    (Qf = Q → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N] 0)) ∧
    (Qf = 0 → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N - 1] 0)) :=
  LinearSystems.recedingHorizon_lqrGain A B Q Qf R N _hN _hQ _hQf _hR

/-- `l21:ex:onestep` `N = 1`, `Q_f = Q`: the controller minimizes
`x(t)ᵀQx(t) + u(t)ᵀRu(t) + x(t + 1)ᵀQx(t + 1)` over `u(t)`, i.e. `uᵀRu + (Ax + Bu)ᵀQ(Ax + Bu)`, and
l20:lem:quadmin gives `u(t) = -(R + BᵀQB)⁻¹BᵀQAx(t)`, the gain of `P^{(1)} = Q`. For
`x(t + 1) = 2x(t) + u(t)`, `Q = R = 1`: `u = -x`, closed loop `x(t + 1) = x(t)`, not asymptotically
stable. For the cart (l21:ex:cart): `BᵀQB = ¼`, `BᵀQA = [½, ½]`, one-step gain `[-2/5, -2/5]`,
the last gain `K_19` of l20:ex:twenty; it is not zero, because the input moves the position by
`½u` within the step. The closed loop `[4/5, 4/5; -2/5, 3/5]` has `λ² - (7/5)λ + 4/5`,
eigenvalues `(7 ± i√31)/10` of modulus `2/√5 ≈ 0.894`, so it stabilizes, but slowly: farther from
`0` than the optimal `½`.
DECISION: the general claim is for every `A, B` and weights `Q ≥ 0`, `R > 0`: `u⋆ = Kx` minimizes
`uᵀRu + (Ax + Bu)ᵀQ(Ax + Bu)` uniquely, `K = -(R + BᵀQB)⁻¹BᵀQA = lqrGain A B R Q`, and
`P^{(1)} = Q`; "not asymptotically stable" is `¬ IsSchur`; `K_19` is the approved `lqrGain` of
`riccatiSeq … Q 20 20`; "slow" is `½ < 2/√5`; the commentary on myopia is not formalized. -/
theorem onestep_example :
    (∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ), Q.PosSemidef → R.PosDef →
      lqrGain A B R Q = -((R + Bᵀ * Q * B)⁻¹ * Bᵀ * Q * A) ∧
      (riccatiStep A B Q R)^[1] 0 = Q ∧
      riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 1 1 = Q ∧
      ∀ (z : Fin n → ℝ) (w : Fin m → ℝ),
        let f : (Fin m → ℝ) → ℝ := fun v =>
          v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (Q *ᵥ (A *ᵥ z + B *ᵥ v))
        f (lqrGain A B R Q *ᵥ z) ≤ f w ∧
          (f w = f (lqrGain A B R Q *ᵥ z) → w = lqrGain A B R Q *ᵥ z)) ∧
    (let a : Matrix (Fin 1) (Fin 1) ℝ := !![2]
     let b : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     lqrGain a b q q = !![-1] ∧ a + b * lqrGain a b q q = !![1] ∧
       ¬ IsSchur (a + b * lqrGain a b q q)) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
     let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
     let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
     let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let K1 := lqrGain A B R Q
     Bᵀ * Q * B = !![1/4] ∧ Bᵀ * Q * A = !![1/2, 1/2] ∧ K1 = !![-2/5, -2/5] ∧
     K1 = lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 20) ∧
     K1 ≠ 0 ∧ (∀ v : Fin 1 → ℝ, (B *ᵥ v) 0 = (1/2) * v 0) ∧
     A + B * K1 = !![4/5, 4/5; -2/5, 3/5] ∧
     (A + B * K1).charpoly = Polynomial.X ^ 2 - Polynomial.C (7/5) * Polynomial.X +
       Polynomial.C (4/5) ∧
     spectrum ℂ (toℂ (A + B * K1)) =
       {(7 + Complex.I * Real.sqrt 31) / 10, (7 - Complex.I * Real.sqrt 31) / 10} ∧
     (∀ μ ∈ spectrum ℂ (toℂ (A + B * K1)), ‖μ‖ = 2 / Real.sqrt 5) ∧
     |2 / Real.sqrt 5 - 0.894| < 0.0005 ∧ IsSchur (A + B * K1) ∧ (1/2 : ℝ) < 2 / Real.sqrt 5) := by
  have hs5 := sqrt5_bounds
  have h55 := (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  refine ⟨fun A B Q R hQ hR => ⟨rfl, by simp [riccatiStep], riccatiSeq_self _ _ _ _ _ _,
      fun z w => ?_⟩, ?_, ?_⟩
  · dsimp only
    have hS : (R + Bᵀ * Q * B).PosDef := hR.add_posSemidef (lqr_psd_conj hQ B)
    have key : ∀ u : Fin m → ℝ, u ⬝ᵥ (R *ᵥ u) + (A *ᵥ z + B *ᵥ u) ⬝ᵥ (Q *ᵥ (A *ᵥ z + B *ᵥ u)) =
        z ⬝ᵥ (riccatiStep A B 0 R Q *ᵥ z) + (u - lqrGain A B R Q *ᵥ z) ⬝ᵥ
          ((R + Bᵀ * Q * B) *ᵥ (u - lqrGain A B R Q *ᵥ z)) := fun u => by
      have h := lqr_step_identity A B 0 R Q (lqr_transpose_of_psd hR.posSemidef)
        (lqr_transpose_of_psd hQ) (isUnit_iff_ne_zero.mpr hS.det_pos.ne') z u
      simpa only [zero_mulVec, dotProduct_zero, zero_add] using h
    rw [key, key, sub_self, mulVec_zero, dotProduct_zero, add_zero]
    refine ⟨le_add_of_nonneg_right (lqr_res_nonneg hS _), fun h => ?_⟩
    have h0 : (w - lqrGain A B R Q *ᵥ z) ⬝ᵥ ((R + Bᵀ * Q * B) *ᵥ (w - lqrGain A B R Q *ᵥ
        z)) = 0 := by
      linarith
    exact sub_eq_zero.1 ((lqr_res_eq_zero hS _).1 h0)
  · dsimp only
    have hK : lqrGain (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1] !![1] = !![-1] := by
      rw [lqrGain_one_one]; exact one_one_congr (by norm_num)
    have hcl : (!![2] : Matrix (Fin 1) (Fin 1) ℝ) + !![1] * !![-1] = !![1] := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    refine ⟨hK, by rw [hK, hcl], ?_⟩
    rw [hK, hcl, isSchur_one_one]; norm_num
  · dsimp only
    have hBQB : (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (!![1, 0; 0,
        0] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) = !![1/4] := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hBQA : (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ * (!![1, 0; 0,
        0] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) = !![1/2, 1/2] := by
      ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hRS : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) + !![1/4] = !![5/4] := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    have hK : lqrGain (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1]
        !![1, 0; 0, 0] = !![-2/5, -2/5] := by
      rw [lqrGain, hBQB, hRS, inv_one_one]
      ext i j; fin_cases i; fin_cases j <;>
        simp [vecHead, vecTail, Function.swap] <;> norm_num
    have hcl : (!![1, 1; 0,
        1] : Matrix (Fin 2) (Fin 2) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
        (!![-2/5, -2/5] : Matrix (Fin 1) (Fin 2) ℝ) =
        !![4/5, 4/5; -2/5, 3/5] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hspec : spectrum ℂ (toℂ (!![4/5, 4/5; -2/5, 3/5] : Matrix (Fin 2) (Fin 2) ℝ)) =
        {(7 + Complex.I * Real.sqrt 31) / 10, (7 - Complex.I * Real.sqrt 31) / 10} := by
      have h := spectrum_conj_pair (!![4/5, 4/5; -2/5, 3/5] : Matrix (Fin 2) (Fin 2) ℝ) 7 31 10
        (by norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num)
      rw [h]; push_cast; rfl
    have hnorm : Real.sqrt (7 ^ 2 + 31) / |(10 : ℝ)| = 2 / Real.sqrt 5 := by
      have h80 : Real.sqrt (7 ^ 2 + 31) = 4 * Real.sqrt 5 := by
        rw [show (7 : ℝ) ^ 2 + 31 = 4 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hs0 : Real.sqrt 5 ≠ 0 := by linarith [hs5.1]
      rw [h80, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      field_simp
      linear_combination 4 * h55
    have hμ : ∀ μ ∈ spectrum ℂ (toℂ (!![4/5, 4/5; -2/5, 3/5] : Matrix (Fin 2) (Fin 2) ℝ)),
        ‖μ‖ = 2 / Real.sqrt 5 := by
      intro μ hμ
      rw [hspec] at hμ
      obtain ⟨n1, n2⟩ := norm_conj_pair 7 31 10 (by norm_num)
      push_cast at n1 n2
      rcases hμ with rfl | hμ
      · rw [n1, hnorm]
      · rw [Set.mem_singleton_iff.1 hμ, n2, hnorm]
    have hlt : 2 / Real.sqrt 5 < 1 := by
      rw [div_lt_one (by linarith [hs5.1])]; linarith [hs5.1]
    refine ⟨hBQB, hBQA, hK, by rw [riccatiSeq_self], by
      intro h; rw [hK] at h; have := congrFun (congrFun h 0) 0; norm_num at this, fun v => by
      simp [mulVec, dotProduct], by rw [hK, hcl], ?_, by rw [hK, hcl, hspec], by
      rw [hK, hcl]; exact hμ, ?_, by rw [hK, hcl]; intro μ h; rw [hμ μ h]; exact hlt, ?_⟩
    · rw [hK, hcl, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        cons_val_zero]
      norm_num
    · have hd1 : 2 / Real.sqrt 5 < 2 / 2.236 := div_lt_div_of_pos_left two_pos (by norm_num) hs5.1
      have hd2 : 2 / 2.2361 < 2 / Real.sqrt 5 :=
        div_lt_div_of_pos_left two_pos (by linarith [hs5.1]) hs5.2
      rw [abs_lt]; constructor <;> norm_num at hd1 hd2 ⊢ <;> linarith
    · rw [lt_div_iff₀ (by linarith [hs5.1])]; linarith [hs5.2]

/-- `l21:ex:twostep` The scalar system, `N = 2`, `Q_f = Q`: the gain of `P^{(2)} = 3`,
`u = -(3/2)x`, closed loop `x(t + 1) = ½x(t)`, stable. For `N = 3, 4, 5` the multipliers are
`2/5, 5/13, 13/34`, approaching the optimal `(3 - √5)/2 ≈ 0.382`. For the cart with `Q_f = Q`,
`P^{(2)} = Q + AᵀQA - AᵀQBBᵀQA/(1 + BᵀQB) = [9/5, 4/5; 4/5, 4/5]`,
`K^{rh}_2 = -BᵀP^{(2)}A/(1 + BᵀP^{(2)}B) = [-34/61, -58/61]`, the `P_1` and `K_0` of
l20:ex:riccaticart and the `K_18` of l20:ex:twenty; the closed loop has
`λ² - (47/61)λ + 20/61` and complex eigenvalues of modulus `√(20/61) ≈ 0.573`.
DECISION: the RHC gain for `Q_f = Q` is `lqrGain` of `P^{(N)}` (l21:pro:rhc); "approaching" is
convergence of `2 + K^{(N)}` as `N → ∞`; l20:ex:riccaticart's `P_1`, `K_0` are `riccatiSeq … Q 2 1`
and its gain, `K_18` is the gain of `riccatiSeq … Q 20 19`; the pointer to the exercise ("two steps
always suffice") is a remark. -/
theorem twostep_example :
    (let a : Matrix (Fin 1) (Fin 1) ℝ := !![2]
     let b : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let Pit : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun N => (riccatiStep a b q q)^[N] 0
     let mult : ℕ → ℝ := fun N => 2 + lqrGain a b q (Pit N) 0 0
     Pit 2 = !![3] ∧ lqrGain a b q (Pit 2) = !![-3/2] ∧ mult 2 = 1/2 ∧ |mult 2| < 1 ∧
     mult 3 = 2/5 ∧ mult 4 = 5/13 ∧ mult 5 = 13/34 ∧
     Tendsto mult atTop (𝓝 ((3 - Real.sqrt 5) / 2)) ∧
     |(3 - Real.sqrt 5) / 2 - 0.382| < 0.0005) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
     let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
     let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
     let R : Matrix (Fin 1) (Fin 1) ℝ := !![1]
     let P2 := (riccatiStep A B Q R)^[2] 0
     let K2 := lqrGain A B R P2
     P2 = Q + Aᵀ * Q * A - (1 + (Bᵀ * Q * B) 0 0)⁻¹ • (Aᵀ * Q * B * Bᵀ * Q * A) ∧
     P2 = !![9/5, 4/5; 4/5, 4/5] ∧
     K2 = -((1 + (Bᵀ * P2 * B) 0 0)⁻¹ • (Bᵀ * P2 * A)) ∧ K2 = !![-34/61, -58/61] ∧
     P2 = riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2 1 ∧
     K2 = lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 2 1) ∧
     K2 = lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Q 20 19) ∧
     (A + B * K2).charpoly = Polynomial.X ^ 2 - Polynomial.C (47/61) * Polynomial.X +
       Polynomial.C (20/61) ∧
     (∀ μ ∈ spectrum ℂ (toℂ (A + B * K2)), μ.im ≠ 0 ∧ ‖μ‖ = Real.sqrt (20/61)) ∧
     |Real.sqrt (20/61) - 0.573| < 0.0005) := by
  have hs5 := sqrt5_bounds
  have h55 := (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  obtain ⟨-, -, -, hP1, hP2, hP3, hP4, hP5, -, -, hPit, -, -, -, -, -, -, -, -, -, -, -, h382, -,
    hKit, -, hK2, -, -, -, hm2, hm3, hm4, -, -⟩ := scalar_example
  dsimp only at hP1 hP2 hP3 hP4 hP5 hPit hKit hK2 hm2 hm3 hm4 ⊢
  refine ⟨⟨hP2, ?_, hm2, by rw [hm2, abs_of_pos (by norm_num)]; norm_num, hm3, hm4, ?_, ?_, h382⟩,
      ?_⟩
  · rw [hP2, lqrGain_one_one]; exact one_one_congr (by norm_num)
  · rw [hKit, hP5]; simp; norm_num
  · have he : Tendsto (fun N => ((riccatiStep (!![2] : Matrix (Fin 1) (Fin 1) ℝ) !![1] !![1]
      !![1])^[N]
        0) 0 0) atTop (𝓝 (2 + Real.sqrt 5)) := by
      have h := ((continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin
          1))).continuousAt.tendsto.comp hPit
      exact h
    have hne : (1 : ℝ) + (2 + Real.sqrt 5) ≠ 0 := by linarith [hs5.1]
    have hl := tendsto_const_nhds (x := (2 : ℝ)).add
      (((tendsto_const_nhds (x := (-2 : ℝ))).mul he).div (tendsto_const_nhds.add he) hne)
    have hv : (2 : ℝ) + -2 * (2 + Real.sqrt 5) / (1 + (2 + Real.sqrt 5)) = (3 - Real.sqrt
        5) / 2 := by
      field_simp
      linear_combination h55
    rw [hv] at hl
    refine hl.congr fun N => ?_
    rw [hKit]; rfl
  · have hS0 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
        !![5/4] := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hst0 : riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0, 0]
        !![1] 0 = !![1, 0; 0, 0] := by simp [riccatiStep]
    have hst1 : riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0, 0]
        !![1] !![1, 0; 0, 0] = !![9/5, 4/5; 4/5, 4/5] := by
      rw [riccatiStep, hS0, inv_one_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
    have hP2 : (riccatiStep (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1, 0; 0, 0]
        !![1])^[2] 0 = !![9/5, 4/5; 4/5, 4/5] := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hst0, hst1]
    have hS2 : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        (!![9/5, 4/5; 4/5, 4/5] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1/2; 1] : Matrix (Fin 2) (Fin 1)
            ℝ) =
        !![61/20] := by
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hK2 : lqrGain (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![1/2; 1] !![1]
        !![9/5, 4/5; 4/5, 4/5] = !![-34/61, -58/61] := by
      rw [lqrGain, hS2, inv_one_one]
      ext i j; fin_cases i; fin_cases j <;>
        simp [vecHead, vecTail, Function.swap] <;> norm_num
    have hseq : ∀ N, riccatiSeq (fun _ => (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ => !![1/2; 1]) (fun _ => !![1, 0; 0, 0]) (fun _ => !![1]) !![1, 0; 0, 0] (N + 1) N =
        !![9/5, 4/5; 4/5, 4/5] := fun N => by
      rw [riccatiSeq_const_eq_iterate _ _ _ _ _ (N + 1) 1 N rfl, Function.iterate_one, hst1]
    have hcl : (!![1, 1; 0,
        1] : Matrix (Fin 2) (Fin 2) ℝ) + (!![1/2; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
        (!![-34/61, -58/61] : Matrix (Fin 1) (Fin 2) ℝ) = !![44/61, 32/61; -34/61, 3/61] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hspec := spectrum_conj_pair (!![44/61, 32/61; -34/61, 3/61] : Matrix (Fin 2) (Fin 2) ℝ)
      47 2671 122 (by norm_num) (by norm_num) (by simp; norm_num) (by simp; norm_num)
    have hnorm : Real.sqrt (47 ^ 2 + 2671) / |(122 : ℝ)| = Real.sqrt (20/61) := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 122),
        show (20/61 : ℝ) = (Real.sqrt (47 ^ 2 + 2671) / 122) ^ 2 by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
        Real.sqrt_sq (by positivity)]
    have hb1 : (0.5725 : ℝ) < Real.sqrt (20/61) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hb2 : Real.sqrt (20/61) < 0.5735 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine ⟨?_, hP2, ?_, by rw [hP2, hK2], by rw [hP2, hseq 1], by rw [hP2, hseq 1],
      by rw [hP2, hseq 19], ?_, ?_, by rw [abs_lt]; constructor <;> linarith⟩
    · rw [hP2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
    · rw [hP2, hK2]
      ext i j; fin_cases i; fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
    · rw [hP2, hK2, hcl, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
        ]
      norm_num
    · rw [hP2, hK2, hcl, hspec]
      obtain ⟨n1, n2⟩ := norm_conj_pair 47 2671 122 (by norm_num)
      have hsq : 0 < Real.sqrt 2671 := Real.sqrt_pos.2 (by norm_num)
      intro μ hμ
      rcases hμ with rfl | hμ
      · refine ⟨?_, by rw [n1, hnorm]⟩
        rw [Complex.div_ofReal_im]; simp
      · rw [Set.mem_singleton_iff.1 hμ]
        refine ⟨?_, by rw [n2, hnorm]⟩
        rw [Complex.div_ofReal_im]; simp

end LinearSystemsBook.Ch21

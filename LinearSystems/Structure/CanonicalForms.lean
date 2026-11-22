/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability

/-!
# Controllable and observable companion forms

The controllable and observable companion forms.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`, `Ch14.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry (`ccfA`, book l13:pro:companion / l05:thm:companion): the companion matrix
`A_c` with ones on the superdiagonal and last row `(-α₀, …, -α_{n-1})`. -/
def ccfA (α : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = n then -α j else if (j : ℕ) = i + 1 then 1 else 0

/-- Dictionary entry (`ccfB`, book l13:pro:companion): `B_c = (0, …, 0, β₀)ᵀ`. -/
def ccfB (β₀ : ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ => if (i : ℕ) + 1 = n then β₀ else 0

/-- Dictionary entry `ocfA` (book l14:pro:companion / l05:prob:obscanon): the observable
canonical
form `A_o`: first column `(-α_{n-1}, …, -α₀)ᵀ`, ones on the superdiagonal. -/
def ocfA (α : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (j : ℕ) = 0 then -α (Fin.rev i) else if (j : ℕ) = i + 1 then 1 else 0

/-- Dictionary entry `ocfC` (book l14:pro:companion): `C_o = (1, 0, …, 0)`. -/
def ocfC : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j => if (j : ℕ) = 0 then 1 else 0

/-- Helper: the columns `A_cᵏB_c` of the companion form vanish above the anti-diagonal and
equal `β₀` on it. -/
lemma ccf_pow_mul_apply (α : Fin n → ℝ) (β₀ : ℝ) (k : ℕ) (i : Fin n)
    (hi : (i : ℕ) + k + 1 ≤ n) :
    ((ccfA α) ^ k * (ccfB β₀ : Matrix (Fin n) (Fin 1) ℝ)) i 0 =
      if (i : ℕ) + k + 1 = n then β₀ else 0 := by
  induction k generalizing i with
  | zero => simp [ccfB]
  | succ k ih =>
    have hi1 : (i : ℕ) + 1 < n := by omega
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply,
      Finset.sum_eq_single ⟨(i : ℕ) + 1, hi1⟩]
    · rw [ih ⟨(i : ℕ) + 1, hi1⟩ (by simp only; omega)]
      simp only [ccfA, of_apply, show (i : ℕ) + 1 ≠ n by omega, ite_false, ite_true, one_mul]
      congr 1
      simp only [eq_iff_iff]
      omega
    · intro j _ hj
      have : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
      simp [ccfA, show (i : ℕ) + 1 ≠ n by omega, this]
    · simp

/-- `l13:pro:companion` The controllable canonical form `(A_c, B_c)` (`ccfA`,
`ccfB`) with `β₀ ≠ 0` is controllable for every choice of `α₀, …, α_{n-1}`, and
`det 𝒞(A_c, B_c) = (-1)^{n(n-1)/2} β₀ⁿ`.
DECISION: `𝒞` (single input) is made square by reindexing columns `(k, 0) ↦ k`. -/
theorem companion_controllable (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    (∀ T : ℝ, 0 < T → ControllableOn (ccfA α) (ccfB β₀) T) ∧
    ((ctrbMatrix (ccfA α) (ccfB β₀)).submatrix id (fun k : Fin n => (k, (0 : Fin 1)))).det =
      (-1) ^ (n * (n - 1) / 2) * β₀ ^ n := by
  set M := (ctrbMatrix (ccfA α) (ccfB β₀)).submatrix id (fun k : Fin n => (k, (0 : Fin 1)))
  have hM : ∀ i k : Fin n,
      M i k = ((ccfA α) ^ (k : ℕ) * (ccfB β₀ : Matrix (Fin n) (Fin 1) ℝ)) i 0 := fun _ _ => rfl
  set M' := M.submatrix id Fin.revPerm
  have hMM : M = M'.submatrix id Fin.revPerm := by
    ext i k; simp [M', Fin.revPerm_apply]
  have hlow : M'.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp only [M', submatrix_apply, id, Fin.revPerm_apply, hM, Fin.val_rev]
    rw [ccf_pow_mul_apply α β₀ _ i (by omega), ite_eq_right (by omega)]
  have hdiag : ∀ i : Fin n, M' i i = β₀ := by
    intro i
    simp only [M', submatrix_apply, id, Fin.revPerm_apply, hM, Fin.val_rev]
    rw [ccf_pow_mul_apply α β₀ _ i (by omega), ite_eq_left (by omega)]
  have hdet : M.det = (-1) ^ (n * (n - 1) / 2) * β₀ ^ n := by
    rw [hMM, det_permute', det_of_isLowerTriangular _ hlow, sign_revPerm,
      Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    ring
  refine ⟨fun T hT => (controllableOn_iff_det_ctrb _ _ hT).mpr ?_, hdet⟩
  rw [hdet]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hβ)

/-- Helper (no book label, l14:ex:duality (b)): `A_o = PA_cᵀP`. -/
lemma ocfA_eq_rev (α : Fin n → ℝ) :
    ocfA α = (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) * (ccfA α)ᵀ *
      (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) := by
  ext i j
  rw [mul_revMat_apply, revMat_mul_apply]
  simp only [ocfA, ccfA, of_apply, transpose_apply, Fin.val_rev]
  split_ifs <;> first | rfl | omega

/-- Helper (no book label, l14:ex:duality (b)): `C_o = (PB_c)ᵀ` with `β₀ = 1`. -/
lemma ocfC_eq_rev :
    (ocfC : Matrix (Fin 1) (Fin n) ℝ) =
      ((Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) *
        (ccfB 1 : Matrix (Fin n) (Fin 1) ℝ))ᵀ := by
  ext i j
  rw [transpose_apply, revMat_mul_apply]
  simp only [ocfC, ccfB, of_apply, Fin.val_rev]
  split_ifs <;> first | rfl | omega

/-- `l14:pro:companion` The observable canonical form `(A_o, C_o)` (`ocfA`, `ocfC`) is
observable for every choice of `α₀, …, α_{n-1}`, and `det 𝒪(A_o, C_o) = 1`.
DECISION: `𝒪` (single output) is made square by reindexing rows `(k, 0) ↦ k`. -/
theorem companion_observable (α : Fin n → ℝ) :
    (∀ T : ℝ, 0 < T → ObservableOn (ocfA α) ocfC T) ∧
    ((obsMatrix (ocfA α) ocfC).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id).det = 1 := by
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j = Fin.rev i then 1 else 0
    with hPdef
  have hPP : P * P = 1 := revMat_mul_self
  have hPt : Pᵀ = P := revMat_transpose
  have hPinv : P⁻¹ = P := inv_eq_left_inv hPP
  have hPdet : IsUnit P.det := by
    have := congrArg det hPP
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at this
  have hA : ocfA α = P * (ccfA α)ᵀ * P := ocfA_eq_rev α
  have hC : (ocfC : Matrix (Fin 1) (Fin n) ℝ) = (P * (ccfB 1 : Matrix (Fin n) (Fin 1) ℝ))ᵀ :=
    ocfC_eq_rev
  have hAt : (ocfA α)ᵀ = P⁻¹ * ccfA α * P := by
    rw [hA, hPinv]
    simp only [transpose_mul, transpose_transpose, hPt, Matrix.mul_assoc]
  have hCt : (ocfC : Matrix (Fin 1) (Fin n) ℝ)ᵀ = P⁻¹ * (ccfB 1 : Matrix (Fin n) (Fin 1) ℝ) := by
    rw [hC, hPinv, transpose_transpose]
  refine ⟨fun T hT => ?_, ?_⟩
  · rw [observableOn_iff_controllableOn _ _ hT, hAt, hCt]
    exact (controllable_similarity_iff _ _ _ hPdet T).2
      ((companion_controllable α 1 one_ne_zero).1 T hT)
  · have hO : ((obsMatrix (ocfA α) ocfC).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id)ᵀ =
        ((ctrbMatrix (ccfA α) (ccfB 1)).submatrix id
          (fun k : Fin n => (k, (0 : Fin 1)))).submatrix Fin.revPerm id := by
      rw [transpose_submatrix, obsMatrix_transpose, hAt, hCt, ctrbMatrix_similarity _ _ _ hPdet,
        hPinv]
      ext i k
      simp only [submatrix_apply, id, Fin.revPerm_apply]
      exact revMat_mul_apply _ i (k, 0)
    rw [← det_transpose, hO, det_permute, (companion_controllable α 1 one_ne_zero).2,
      sign_revPerm]
    push_cast
    rw [one_pow, mul_one, ← mul_pow]
    norm_num

/-- `l17:def:ccf` A single-input system `ẋ = A_cx + b_cu` is in controllable canonical form if
`A_c` has ones on the superdiagonal, zeros elsewhere in its first `n - 1` rows and last row
`(-α₀, -α₁, …, -α_{n-1})`, and `b_c = (0, …, 0, 1)ᵀ = e_n`, for some real `α₀, …, α_{n-1}`.
DECISION: the form is the approved `ccfA α`, `ccfB 1` (no new predicate); the definition is stated
as the entries of those matrices (rows and columns counted from `0`, so the book's `α_{i-1}` is
`α i`). -/
theorem ccfA_ccfB_spec (α : Fin n → ℝ) :
    (∀ i j : Fin n, (i : ℕ) + 1 < n → ccfA α i j = if (j : ℕ) = i + 1 then 1 else 0) ∧
    (∀ i j : Fin n, (i : ℕ) + 1 = n → ccfA α i j = -α j) ∧
    ∀ i : Fin n, ccfB 1 i 0 = if (i : ℕ) + 1 = n then 1 else 0 :=
  ⟨fun i j hi => by simp [ccfA, hi.ne], fun i j hi => by simp [ccfA, hi], fun i => by simp [ccfB]⟩

/-- Helper (no book label, l17:pro:charpoly): `A_cᵀ eₖ = eₖ₊₁` for `k + 1 < n`. -/
lemma ccfA_transpose_mulVec_single_of_lt (α : Fin n → ℝ) (k : Fin n) (hk : (k : ℕ) + 1 < n) :
    (ccfA α)ᵀ *ᵥ Pi.single k 1 = Pi.single ⟨k + 1, hk⟩ 1 := by
  ext i
  rw [mulVec_single_one]
  simp [Matrix.col, ccfA, Pi.single_apply, Fin.ext_iff, hk.ne]

/-- Helper (no book label, l17:pro:charpoly): `A_cᵀ e_{n-1} = -α`. -/
lemma ccfA_transpose_mulVec_single_last (α : Fin n → ℝ) (k : Fin n) (hk : (k : ℕ) + 1 = n) :
    (ccfA α)ᵀ *ᵥ Pi.single k 1 = -α := by
  ext i
  rw [mulVec_single_one]
  simp [Matrix.col, ccfA, hk]

/-- Helper (no book label, l17:pro:charpoly): `e₀` is a cyclic vector of `A_cᵀ`:
`(A_cᵀ)ᵏ e₀ = eₖ` for `k < n`. -/
lemma ccfA_transpose_pow_mulVec_single (α : Fin n → ℝ) (h0 : 0 < n) :
    ∀ k (hk : k < n), (ccfA α)ᵀ ^ k *ᵥ Pi.single ⟨0, h0⟩ 1 = Pi.single ⟨k, hk⟩ 1
  | 0, _ => by rw [pow_zero, one_mulVec]
  | k + 1, hk => by
    rw [pow_succ', ← mulVec_mulVec, ccfA_transpose_pow_mulVec_single α h0 k (by omega),
      ccfA_transpose_mulVec_single_of_lt α ⟨k, by omega⟩ hk]

open Polynomial in
/-- `l17:pro:charpoly` The characteristic polynomial of `A_c` is
`χ_{A_c}(λ) = det(λI - A_c) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₁λ + α₀`: the entries of the last row,
with their signs reversed, are its coefficients.
DECISION: `det(λI - A_c)` is Mathlib's `charpoly` (approved l04:pro:charpoly). -/
theorem charpoly_ccfA (α : Fin n → ℝ) :
    (ccfA α).charpoly = X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ) := by
  set p : ℝ[X] := X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ)
  set M := (ccfA α)ᵀ
  rw [← Matrix.charpoly_transpose]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [p, Matrix.charpoly, Matrix.det_isEmpty]
  have hlow : (∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ)).degree < (n : WithBot ℕ) :=
    degree_sum_fin_lt α
  have hpdeg : p.degree = n := by
    simp only [p]
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hcdeg : M.charpoly.degree = n := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
  set r := M.charpoly - p
  have hr : r.degree < n := by
    have := degree_sub_lt_left (p := M.charpoly) (q := p) (by rw [hcdeg, hpdeg])
      (M.charpoly_monic.ne_zero)
      (by rw [M.charpoly_monic.leadingCoeff, (monic_X_pow_add hlow).leadingCoeff])
    rwa [hcdeg] at this
  have hrc : ∀ k, n ≤ k → r.coeff k = 0 := fun k hk =>
    coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hr (by exact_mod_cast hk))
  set e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  -- `q(M) e₀ = (q₀, …, q_{n-1})` for `deg q < n`
  have key : ∀ q : ℝ[X], (∀ k, n ≤ k → q.coeff k = 0) →
      aeval M q *ᵥ e0 = fun j : Fin n => q.coeff (j : ℕ) := by
    intro q hq
    have hqn : q.natDegree < n := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simpa using hn
      · by_contra h
        exact (leadingCoeff_ne_zero.2 hq0) (hq _ (not_lt.1 h))
    rw [aeval_eq_sum_range' hqn, Matrix.sum_mulVec]
    ext j
    simp only [Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (j : ℕ)]
    · rw [ccfA_transpose_pow_mulVec_single α hn j j.2]
      simp
    · intro k hk hkj
      rw [ccfA_transpose_pow_mulVec_single α hn k (Finset.mem_range.1 hk)]
      simp [Fin.ext_iff, Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_range.2 j.2) h
  -- `p(M) e₀ = 0`
  have hpe : aeval M p *ᵥ e0 = 0 := by
    have hlast : M ^ n *ᵥ e0 = -α := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ', ← mulVec_mulVec, ccfA_transpose_pow_mulVec_single α hn k (by omega),
        ccfA_transpose_mulVec_single_last α ⟨k, by omega⟩ rfl]
    have hsum : aeval M (∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ)) *ᵥ e0 = α := by
      rw [key _ fun k hk => ?_]
      · ext j
        rw [Polynomial.finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          simp [Fin.val_ne_of_ne (Ne.symm hb)]
        · simp
      · rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [coeff_C_mul, coeff_X_pow]
        split_ifs with h
        · have := i.2; omega
        · rw [mul_zero]
    simp only [p, map_add, map_pow, aeval_X, Matrix.add_mulVec, hlast, hsum, neg_add_cancel]
  have hre : aeval M r *ᵥ e0 = 0 := by
    simp only [r, map_sub, Matrix.aeval_self_charpoly, zero_sub, Matrix.neg_mulVec, hpe, neg_zero]
  have hr0 : r = 0 := by
    ext k
    by_cases hk : n ≤ k
    · simpa using hrc k hk
    · have := congrFun ((key r hrc).symm.trans hre) ⟨k, not_le.1 hk⟩
      simpa using this
  exact (sub_eq_zero.1 hr0)


end LinearSystems

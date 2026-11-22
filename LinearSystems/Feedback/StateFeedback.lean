/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.LTI
import LinearSystems.Foundations.Spectrum
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.CanonicalForms
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Model.LTV
import LinearSystems.Stability.LTV
import LinearSystems.Structure.Kalman
import LinearSystems.Structure.Stabilizability

/-!
# StateFeedback

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 17 statements (`LinearSystemsBook/Ch17.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l17:def:feedback` A linear state feedback is an input `u = Kx + v`, `K ∈ ℝ^{m×n}`, and a
linear static output feedback an input `u = Ky + v`, `y = Cx`, `K ∈ ℝ^{m×p}`, with `v` a new
external input; substituting either law into `ẋ = Ax + Bu` gives the closed loop
`ẋ = (A + BK)x + Bv`, resp. `ẋ = (A + BKC)x + Bv`.
DECISION: the definition (a naming) is given content by the closed-loop equations displayed right
after it: for every gain, external input `v` and signal `x`, `x` solves the plant under the law iff
it solves the closed loop with input `v` (approved `IsCTSolution`, two-sided derivative at every
`t`). -/
theorem isCTSolution_feedback_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ x t + v t) x ↔
        IsCTSolution (fun _ => A + B * K) (fun _ => B) v x) ∧
    ∀ (K : Matrix (Fin m) (Fin p) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ (C *ᵥ x t) + v t) x ↔
        IsCTSolution (fun _ => A + B * K * C) (fun _ => B) v x := by
  refine ⟨fun K v x => forall_congr' fun t => ?_, fun K v x => forall_congr' fun t => ?_⟩
  · rw [Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, add_assoc]
  · rw [Matrix.mulVec_add, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      add_assoc]

/-- Helper (no book label, l17:pro:ccfplacement): the coefficient of `λʲ`, `j < n`, in
`λⁿ + aₙ₋₁λⁿ⁻¹ + ⋯ + a₀` is `aⱼ`. -/
lemma coeff_X_pow_add_sum_fin (a : Fin n → ℝ) (j : Fin n) :
    (X ^ n + ∑ i : Fin n, Polynomial.C (a i) * X ^ (i : ℕ) : ℝ[X]).coeff j = a j := by
  simp only [coeff_add, coeff_X_pow, (Fin.is_lt j).ne, ↓reduceIte, zero_add, finsetSum_coeff,
    coeff_C_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Fin.val_ne_of_ne (Ne.symm hb)]
  · simp

/-- Helper (no book label, l17:pro:ccfplacement): a monic real polynomial of degree `n` is
`λⁿ + βₙ₋₁λⁿ⁻¹ + ⋯ + β₀` with `βᵢ` its coefficients. -/
lemma eq_X_pow_add_sum_fin_of_monic {χd : ℝ[X]} (hm : χd.Monic) (hd : χd.natDegree = n) :
    χd = X ^ n + ∑ i : Fin n, Polynomial.C (χd.coeff i) * X ^ (i : ℕ) := by
  conv_lhs => rw [hm.as_sum, hd]
  rw [Finset.sum_range (fun i => Polynomial.C (χd.coeff i) * X ^ i)]

/-- `l17:pro:ccfplacement` For `(A_c, b_c)` in controllable canonical form with coefficients
`α₀, …, α_{n-1}` and `u = kᵀx`, `A_c + b_ckᵀ` is again in controllable canonical form, with last
row `(k₁ - α₀, …, kₙ - α_{n-1})`, and
`det(λI - A_c - b_ckᵀ) = λⁿ + (α_{n-1} - kₙ)λ^{n-1} + ⋯ + (α₀ - k₁)`. Consequently for every monic
real `χ_d(λ) = λⁿ + β_{n-1}λ^{n-1} + ⋯ + β₀` exactly one gain achieves
`det(λI - A_c - b_ckᵀ) = χ_d(λ)`, namely `kᵢ = α_{i-1} - β_{i-1}`.
DECISION: indices from `0` (the book's `kᵢ`, `α_{i-1}` are `k i`, `α i`); "exactly one gain,
namely" is: a gain achieves `χ_d` iff it equals the formula. -/
theorem ccf_placement (α : Fin n → ℝ) :
    (∀ k : Fin n → ℝ, ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k = ccfA (fun i => α i - k i) ∧
      (ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly =
        X ^ n + ∑ i : Fin n, Polynomial.C (α i - k i) * X ^ (i : ℕ)) ∧
    ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n → ∀ k : Fin n → ℝ,
      (ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly = χd ↔
        k = fun i => α i - χd.coeff i := by
  have hfeed : ∀ k : Fin n → ℝ,
      ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k = ccfA (fun i => α i - k i) := by
    intro k
    ext i j
    simp only [ccfA, ccfB, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> ring
  refine ⟨fun k => ⟨hfeed k, by rw [hfeed, charpoly_ccfA]⟩, fun χd hm hd k => ?_⟩
  rw [hfeed, charpoly_ccfA]
  constructor
  · intro h
    funext i
    have := coeff_X_pow_add_sum_fin (fun i => α i - k i) i
    rw [h] at this
    linarith
  · intro hk
    rw [eq_X_pow_add_sum_fin_of_monic hm hd]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk]
    ring_nf

/-- `l17:lem:lastrow` Let `(A, b)` be controllable and `p = e_nᵀ𝒞⁻¹` the last row of `𝒞⁻¹`. Then
`pb = pAb = ⋯ = pA^{n-2}b = 0` and `pA^{n-1}b = 1`. -/
theorem ctrb_lastRow_spec (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 := by
  intro 𝒞 p j hj
  have hdet : IsUnit 𝒞.det :=
    isUnit_iff_ne_zero.2 ((controllableOn_iff_det_ctrb A b one_pos).1 (hc 1 one_pos))
  have hp𝒞 : p * 𝒞 = (ccfB 1)ᵀ := by
    change (ccfB 1)ᵀ * 𝒞⁻¹ * 𝒞 = _
    exact (Matrix.mul_assoc _ _ _).trans (by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one])
  have h : (p * A ^ j * b) 0 0 = (p * 𝒞) 0 ⟨j, hj⟩ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  rw [h, hp𝒞]
  simp [ccfB]

/-- `l17:thm:convert` Let `(A, b)` be controllable, `p` the last row of `𝒞⁻¹`, and `P` the matrix
with rows `p, pA, …, pA^{n-1}`. Then `P` is invertible, and in the coordinates `z = Px` the system
`ẋ = Ax + bu` is in controllable canonical form: `PAP⁻¹ = A_c` with last row `(-α₀, …, -α_{n-1})`,
`α₀, …, α_{n-1}` the coefficients of `χ_A(λ) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₀`, and `Pb = e_n`.
DECISION: "in the coordinates `z = Px` the system is in controllable canonical form" is stated both
as the two matrix identities and on solutions (`x` solves `ẋ = Ax + bu` iff `Px` solves
`ż = A_cz + b_cu`, approved `IsCTSolution`). -/
theorem ccf_conversion (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    IsUnit P.det ∧ P * A * P⁻¹ = ccfA (fun i => A.charpoly.coeff i) ∧ P * b = ccfB 1 ∧
    ∀ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => b) u x ↔
        IsCTSolution (fun _ => ccfA (fun i => A.charpoly.coeff i)) (fun _ => ccfB 1) u
          (fun t => P *ᵥ x t) := by
  intro 𝒞 p P
  set α : Fin n → ℝ := fun i => A.charpoly.coeff i
  have hlr : ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 :=
    ctrb_lastRow_spec A b hc
  have hdet𝒞 : IsUnit 𝒞.det :=
    isUnit_iff_ne_zero.2 ((controllableOn_iff_det_ctrb A b one_pos).1 (hc 1 one_pos))
  -- `P b = e_n`
  have hPb : P * b = ccfB 1 := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have := hlr i i.2
    rw [Matrix.mul_apply] at this
    rw [Matrix.mul_apply]
    simp only [P, Matrix.of_apply]
    rw [this]
    simp [ccfB]
  -- Cayley–Hamilton: `Aⁿ = -∑ αₗ Aˡ`
  have hCH : A ^ n = -∑ l : Fin n, α l • A ^ (l : ℕ) := by
    have h := Matrix.aeval_self_charpoly A
    rw [eq_X_pow_add_sum_fin_of_monic (Matrix.charpoly_monic A)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])] at h
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  -- the rows of `P A` are `p A^{i+1}`
  have hrow : ∀ (i : Fin n) (j : Fin n), (P * A) i j = (p * A ^ ((i : ℕ) + 1)) 0 j := by
    intro i j
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hPA : P * A = ccfA α * P := by
    ext i j
    rw [hrow]
    by_cases hi : (i : ℕ) + 1 = n
    · rw [hi, hCH, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_sum, Matrix.sum_apply,
        Matrix.mul_apply]
      simp only [ccfA, Matrix.of_apply, hi, ↓reduceIte, P]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    · conv_rhs => rw [Matrix.mul_apply]
      simp only [ccfA, Matrix.of_apply, hi, ↓reduceIte, P]
      rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by have := i.2; omega⟩]
      · simp
      · intro l _ hl
        rw [ite_eq_right_iff.2 (fun h => absurd (Fin.ext h) hl), zero_mul]
      · simp
  -- `P` is invertible: `P 𝒞` with reversed columns is unit lower triangular
  have hPdet : IsUnit P.det := by
    set N := P * 𝒞.submatrix id Fin.rev
    have hN : ∀ i j : Fin n, N i j = (p * A ^ ((i : ℕ) + (n - ((j : ℕ) + 1))) * b) 0 0 := by
      intro i j
      have : N i j = (p * A ^ (i : ℕ) * (A ^ (n - ((j : ℕ) + 1)) * b)) 0 0 := by
        simp only [N, P, 𝒞, Matrix.mul_apply, Matrix.submatrix_apply, id, ctrbMatrix,
          Matrix.of_apply, Fin.val_rev]
      rw [this, ← Matrix.mul_assoc, Matrix.mul_assoc p, ← pow_add]
    have hlow : N.IsLowerTriangular := by
      intro i j hij
      have h1 : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
      have h2 := j.2
      rw [hN, hlr _ (by omega), ite_eq_right_iff.2 (fun h => by omega)]
    have hdiag : ∀ i : Fin n, N i i = 1 := fun i => by
      have h2 := i.2
      rw [hN, hlr _ (by omega), ite_eq_left_iff.2 (fun h => by omega)]
    have hNdet : N.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular N hlow]
      simp [hdiag]
    have h𝒞r : IsUnit (𝒞.submatrix id Fin.rev).det := by
      rw [show (𝒞.submatrix id Fin.rev) = 𝒞.submatrix id (Fin.revPerm : Equiv.Perm (Fin n)) from
        rfl, Matrix.det_permute']
      exact (isUnit_iff_ne_zero.2 (by simp)).mul hdet𝒞
    have : IsUnit (P.det * (𝒞.submatrix id Fin.rev).det) := by
      rw [← Matrix.det_mul]
      exact hNdet ▸ isUnit_one
    exact isUnit_of_mul_isUnit_left this
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPAP : P * A * P⁻¹ = ccfA α := by
    rw [hPA, Matrix.mul_assoc, hPinv, Matrix.mul_one]
  refine ⟨hPdet, hPAP, hPb, fun u x => ⟨fun hx => ?_, fun hz => ?_⟩⟩
  · have := (change_of_state A b (0 : Matrix (Fin 0) (Fin n) ℝ) 0 P hPdet u x hx).1
    rwa [hPAP, hPb] at this
  · intro t
    have h := hasDerivAt_const_mulVec P⁻¹ (hz t)
    have hx : (fun s => P⁻¹ *ᵥ (P *ᵥ x s)) = x := funext fun s => by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mulVec]
    rw [hx] at h
    convert h using 1
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rw [← hPA, ← hPb, Matrix.nonsing_inv_mul_cancel_left P A hPdet,
      Matrix.nonsing_inv_mul_cancel_left P b hPdet]

/-- Helper (no book label, l17:cor:ackermann): for a monic `χ` of degree `n`,
`χ(A) = Aⁿ + βₙ₋₁Aⁿ⁻¹ + ⋯ + β₀I`. -/
lemma aeval_eq_pow_add_sum_of_monic (A : Matrix (Fin n) (Fin n) ℝ) {χ : ℝ[X]} (hm : χ.Monic)
    (hd : χ.natDegree = n) :
    Polynomial.aeval A χ = A ^ n + ∑ i : Fin n, χ.coeff i • A ^ (i : ℕ) := by
  conv_lhs => rw [eq_X_pow_add_sum_fin_of_monic hm hd]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Helper (no book label, l17:cor:ackermann): if `PAP⁻¹ = A'` and `PB = B'` with `P`
invertible, then `A + BK` and `A' + B'(KP⁻¹)` have the same characteristic polynomial. -/
lemma charpoly_feedback_conj {A A' P : Matrix (Fin n) (Fin n) ℝ} {B B' : Matrix (Fin n) (Fin m) ℝ}
    (hP : IsUnit P.det) (hA : P * A * P⁻¹ = A') (hB : P * B = B') (K : Matrix (Fin m) (Fin n) ℝ) :
    (A + B * K).charpoly = (A' + B' * (K * P⁻¹)).charpoly := by
  have h : A' + B' * (K * P⁻¹) = P * (A + B * K) * P⁻¹ := by
    rw [← hA, ← hB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [h, Matrix.charpoly_mul_comm, Matrix.nonsing_inv_mul_cancel_left _ _ hP]

/-- `l17:cor:ackermann` Let `(A, b)` be controllable, `χ_d` a monic real polynomial of degree `n`,
and `p = e_nᵀ𝒞⁻¹`. Then the unique gain with `det(λI - A - bkᵀ) = χ_d(λ)` is
`kᵀ = -pχ_d(A) = -e_nᵀ𝒞⁻¹χ_d(A)`, where `χ_d(A) = Aⁿ + β_{n-1}A^{n-1} + ⋯ + β₀I`.
DECISION: "the unique gain" is: this gain achieves `χ_d`, and every gain achieving `χ_d` equals
it. -/
theorem ackermann (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A χd)
    Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) ∧
    (A + b * k).charpoly = χd ∧
    ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly = χd → k' = k := by
  intro 𝒞 p k
  obtain ⟨hPdet, hPAP, hPb, -⟩ := ccf_conversion A b hc
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j with hPdef
  set α : Fin n → ℝ := fun i => A.charpoly.coeff i
  set β : Fin n → ℝ := fun i => χd.coeff i
  have hχA : Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) :=
    aeval_eq_pow_add_sum_of_monic A hm hd
  have hCH : A ^ n = -∑ i : Fin n, α i • A ^ (i : ℕ) := by
    have h := aeval_eq_pow_add_sum_of_monic A (Matrix.charpoly_monic A)
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    rw [Matrix.aeval_self_charpoly] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hrowP : ∀ c : Fin n → ℝ,
      Matrix.replicateRow (Fin 1) c * P = ∑ i : Fin n, c i • (p * A ^ (i : ℕ)) := by
    intro c
    ext a j
    obtain rfl : a = 0 := Subsingleton.elim _ _
    simp [Matrix.mul_apply, P, Matrix.sum_apply]
  have hk : k = Matrix.replicateRow (Fin 1) (fun i => α i - β i) * P := by
    rw [hrowP]
    simp only [k, hχA, hCH, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul,
      sub_smul, Finset.sum_sub_distrib, β]
    abel
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hrow : ∀ r : Matrix (Fin 1) (Fin n) ℝ, r = Matrix.replicateRow (Fin 1) (r 0) := by
    intro r
    ext a j
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rfl
  have hconj : ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly =
      (ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) ((k' * P⁻¹) 0)).charpoly := by
    intro k'
    rw [← hrow, charpoly_feedback_conj hPdet hPAP hPb]
  have hplace := (ccf_placement α).2 χd hm hd
  refine ⟨hχA, ?_, fun k' hk' => ?_⟩
  · rw [hconj, hplace, hk, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    rfl
  · rw [hconj, hplace] at hk'
    rw [hrow k', hk]
    have : k' = k' * P⁻¹ * P := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hPdet, Matrix.mul_one]
    rw [this, hrow (k' * P⁻¹), hk']
    rfl

/-- Helper (no book label, l17:lem:heymann): for a controllable `(A, B)`, the only `A`-invariant
subspace containing the range of `B` is the whole space. -/
lemma eq_top_of_controllable_of_invariant (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hc : ∀ T, 0 < T → ControllableOn A B T)
    (S : Submodule ℝ (Fin n → ℝ)) (hA : ∀ x ∈ S, A *ᵥ x ∈ S)
    (hB : ∀ w : Fin m → ℝ, B *ᵥ w ∈ S) : S = ⊤ := by
  have hn : Module.finrank ℝ (reachSub A B) = n :=
    (controllableOn_iff_rank_ctrb A B one_pos).1 (hc 1 one_pos)
  have htop : reachSub A B = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hn, Module.finrank_fin_fun])
  have hle := (reachSub_extremal A B).2.2 S hA
    (by rintro _ ⟨w, rfl⟩; exact hB w)
  rw [htop] at hle
  exact top_le_iff.1 hle

/-- Helper (no book label, l17:lem:heymann): one step of Heymann's construction. If
`x₀, …, x_k` are independent with `x_{i+1} = Ax_i + Bu_i` and `k + 1 < n`, some input `w` makes
`Ax_k + Bw` independent of them. -/
lemma heymann_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) {k : ℕ} (hk : k + 1 < n)
    (x : Fin (k + 1) → Fin n → ℝ) (u : Fin k → Fin m → ℝ)
    (hrel : ∀ i : Fin k, x i.succ = A *ᵥ x i.castSucc + B *ᵥ u i) :
    ∃ w : Fin m → ℝ, A *ᵥ x (Fin.last k) + B *ᵥ w ∉ Submodule.span ℝ (Set.range x) := by
  by_contra! h
  set S := Submodule.span ℝ (Set.range x)
  have hB : ∀ w, B *ᵥ w ∈ S := fun w => by
    have h1 := h w
    have h0 := h 0
    rw [Matrix.mulVec_zero, add_zero] at h0
    simpa using S.sub_mem h1 h0
  have hgen : ∀ i, A *ᵥ x i ∈ S := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h 0
    · have : A *ᵥ x j.castSucc = x j.succ - B *ᵥ u j := by rw [hrel]; abel
      rw [this]
      exact S.sub_mem (Submodule.subset_span ⟨_, rfl⟩) (hB _)
  have hA : ∀ y ∈ S, A *ᵥ y ∈ S := by
    have : S ≤ S.comap A.mulVecLin :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hgen i)
    exact fun y hy => this hy
  have htop := eq_top_of_controllable_of_invariant A B hc S hA hB
  have h1 : Module.finrank ℝ S ≤ k + 1 := by
    have := finrank_range_le_card (R := ℝ) x
    rw [Fintype.card_fin] at this
    exact this
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  omega

/-- Helper (no book label, l17:lem:heymann): Heymann's sequence. For `b = Bv ≠ 0` and every
`k + 1 ≤ n` there are independent `x₀ = b, x₁, …, x_k` and inputs with `x_{i+1} = Ax_i + Bu_i`. -/
lemma heymann_seq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (b : Fin n → ℝ) (hb : b ≠ 0) :
    ∀ k : ℕ, k + 1 ≤ n → ∃ (x : Fin (k + 1) → Fin n → ℝ) (u : Fin k → Fin m → ℝ),
      x 0 = b ∧ (∀ i : Fin k, x i.succ = A *ᵥ x i.castSucc + B *ᵥ u i) ∧
      LinearIndependent ℝ x
  | 0, _ => ⟨fun _ => b, Fin.elim0, rfl, fun i => i.elim0,
      (linearIndependent_unique_iff (ι := Fin 1) (v := fun _ => b)).2 hb⟩
  | k + 1, hk => by
    obtain ⟨x, u, hx0, hrel, hli⟩ := heymann_seq A B hc b hb k (by omega)
    obtain ⟨w, hw⟩ := heymann_step A B hc (by omega) x u hrel
    refine ⟨Fin.snoc x (A *ᵥ x (Fin.last k) + B *ᵥ w), Fin.snoc u w, ?_, fun i => ?_,
      hli.finSnoc hw⟩
    · rw [← hx0]
      exact Fin.snoc_castSucc (α := fun _ => Fin n → ℝ) (i := 0) ..
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      · rw [Fin.succ_castSucc]
        simp only [Fin.snoc_castSucc]
        exact hrel j

/-- `l17:lem:heymann` Let `(A, B)` be controllable and `v ∈ ℝᵐ` with `b = Bv ≠ 0`. Then some
`K₀ ∈ ℝ^{m×n}` makes the single-input pair `(A + BK₀, b)` controllable. -/
theorem heymann (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (v : Fin m → ℝ) (hv : B *ᵥ v ≠ 0) :
    ∃ K₀ : Matrix (Fin m) (Fin n) ℝ,
      ∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim _ _) hv
    · exact ⟨n - 1, by omega⟩
  obtain ⟨x, u, hx0, hrel, hli⟩ := heymann_seq A B hc (B *ᵥ v) hv k le_rfl
  set X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j => x j i
  have hXu : IsUnit X := Matrix.linearIndependent_col_iff_isUnit.1 hli
  have hdetX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).1 hXu
  set w : Fin (k + 1) → Fin m → ℝ := Fin.snoc (α := fun _ => Fin m → ℝ) u 0
  set U : Matrix (Fin m) (Fin (k + 1)) ℝ := Matrix.of fun i j => w j i
  refine ⟨U * X⁻¹, fun T hT => ?_⟩
  set A' := A + B * (U * X⁻¹)
  have hxj : ∀ j, x j = X *ᵥ Pi.single j 1 := fun j => by
    rw [mulVec_single_one]; rfl
  have hkey : ∀ j, (U * X⁻¹) *ᵥ x j = w j := fun j => by
    rw [hxj, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul X hdetX, Matrix.mul_one,
      mulVec_single_one]
    rfl
  have hstep : ∀ i : Fin k, A' *ᵥ x i.castSucc = x i.succ := fun i => by
    rw [Matrix.add_mulVec, ← mulVec_mulVec, hkey, hrel]
    simp only [w, Fin.snoc_castSucc]
  have hpow : ∀ j (hj : j < k + 1), A' ^ j *ᵥ (B *ᵥ v) = x ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, one_mulVec, ← hx0]; rfl
    | succ j ih =>
      intro hj
      rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
      exact hstep ⟨j, by omega⟩
  rw [controllableOn_iff_det_ctrb _ _ hT]
  have h𝒞 : (ctrbMatrix A' (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
      (fun j : Fin (k + 1) => (j, (0 : Fin 1))) = X := by
    ext i j
    have := congrFun (hpow j j.2) i
    simp only [ctrbMatrix, Matrix.submatrix_apply, Matrix.of_apply, id, X]
    rw [← this]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [h𝒞]
  exact hdetX.ne_zero

/-- `l17:thm:mimo` Let `(A, B)` be controllable with `B ≠ 0`. For every monic real `χ_d` of degree
`n` there is a real gain `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. One such gain is
`K = K₀ + vkᵀ`, where `Bv ≠ 0`, `K₀` is a gain of l17:lem:heymann for `b = Bv` (`(A + BK₀, b)`
controllable) and `kᵀ = -pχ_d(A + BK₀)` is Ackermann's gain for `(A + BK₀, b)`
(`p = e_nᵀ𝒞(A + BK₀, b)⁻¹`).
DECISION: "`K₀` is the gain of Lemma l17:lem:heymann" is any `K₀` with `(A + BK₀, b)`
controllable (the lemma's conclusion; the book's construction is one of them); "one such gain" is
stated for every such `v` and `K₀`. -/
theorem mimo_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (hB : B ≠ 0) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (ctrbMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd := by
  have h2 : ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (ctrbMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd := by
    intro v _ K₀ hc₀ A₀ 𝒞 p k
    have hBv : B * Matrix.replicateCol (Fin 1) v = Matrix.replicateCol (Fin 1) (B *ᵥ v) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have : A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k) =
        A₀ + Matrix.replicateCol (Fin 1) (B *ᵥ v) * k := by
      rw [Matrix.mul_add, ← add_assoc, ← Matrix.mul_assoc, hBv]
    rw [this]
    exact (ackermann A₀ _ hc₀ χd hm hd).2.1
  refine ⟨?_, h2⟩
  obtain ⟨v, hv⟩ : ∃ v, B *ᵥ v ≠ 0 := by
    by_contra! h
    refine hB (Matrix.ext fun i j => ?_)
    have := congrFun (h (Pi.single j 1)) i
    rwa [mulVec_single_one] at this
  obtain ⟨K₀, hK₀⟩ := heymann A B hc v hv
  exact ⟨_, h2 v hv K₀ hK₀⟩

/-- Helper (no book label, l17:thm:placement): the characteristic polynomial of the
complexification is the complexified characteristic polynomial. -/
lemma charpoly_toℂ_eq_map (M : Matrix (Fin n) (Fin n) ℝ) :
    (toℂ M).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
  rw [← Matrix.charpoly_map]
  rfl

/-- Helper (no book label, l17:thm:placement): an uncontrollable pair has a mode that no state
feedback moves: some `μ ∈ ℂ` is a root of the characteristic polynomial of every `A + BK`. -/
lemma exists_fixed_mode_of_not_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ¬ ∀ T, 0 < T → ControllableOn A B T) :
    ∃ μ : ℂ, ∀ K : Matrix (Fin m) (Fin n) ℝ,
      ((A + B * K).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 := by
  push Not at h
  obtain ⟨T, hT, hnc⟩ := h
  obtain ⟨η, μ, hη, hηA, hηB⟩ := (not_controllableOn_iff_exists_left_eigvec A B hT).1 hnc
  refine ⟨μ, fun K => ?_⟩
  rw [← charpoly_toℂ_eq_map, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨η, hη, ?_⟩
  have hsplit : toℂ (A + B * K) = toℂ A + toℂ B * toℂ K := by
    ext i j
    simp [toℂ, Matrix.mul_apply]
  rw [hsplit, Matrix.vecMul_sub, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηA, hηB,
    Matrix.zero_vecMul, add_zero, sub_eq_zero]
  ext i
  simp [Matrix.vecMul, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]

/-- Helper (no book label, l17:thm:placement): the polynomial `∏ (λ - μᵢ)` of a
conjugate-closed list is the complexification of a monic real polynomial of degree `n`. -/
lemma exists_real_of_isConjClosed (μ : Fin n → ℂ) (hμ : IsConjClosed μ) :
    ∃ χ : ℝ[X], χ.Monic ∧ χ.natDegree = n ∧
      χ.map (algebraMap ℝ ℂ) = ∏ i, (X - Polynomial.C (μ i)) := by
  set q : ℂ[X] := ∏ i, (X - Polynomial.C (μ i))
  have hqm : q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hqd : q.natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hconj : q.map (starRingEnd ℂ) = q := by
    have hq : q = ((Finset.univ.val.map μ).map fun a => X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [hq, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← hμ, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  have hlift : q ∈ lifts (algebraMap ℝ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    have h := congrArg (fun p => p.coeff k) hconj
    simp only [coeff_map] at h
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
    exact ⟨r, by rw [hr]; rfl⟩
  obtain ⟨χ, hmap, -, hχm⟩ := lifts_and_degree_eq_and_monic hlift hqm
  refine ⟨χ, hχm, ?_, hmap⟩
  rw [← hqd, ← hmap, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

/-- `l17:thm:placement` For real `A`, `B` the following are equivalent: (i) `(A, B)` is
controllable; (ii) for every conjugate-closed multiset `{μ₁, …, μₙ}` of complex numbers there is a
real gain `K ∈ ℝ^{m×n}` such that the eigenvalues of `A + BK`, counted with multiplicity, are
`μ₁, …, μₙ`; (iii) for every monic real polynomial `χ_d` of degree `n` there is a real gain `K` with
`det(λI - A - BK) = χ_d(λ)`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii); the multiset is a list `μ : Fin n → ℂ` with the
`IsConjClosed`, "eigenvalues counted with multiplicity" is the factorization of the
complexified characteristic polynomial.
The book proves (i) ⇒ (iii) in §17.3–17.5 and completes it with l17:thm:mimo; the converses use
an uncontrollable mode (PBH left eigenvector), which no feedback moves. -/
theorem eigenvalue_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ K : Matrix (Fin m) (Fin n) ℝ,
        (toℂ (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) := by
  have fwd : (∀ T, 0 < T → ControllableOn A B T) →
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd := by
    intro hc χd hm hd
    by_cases hB : B = 0
    · subst hB
      have hn : Module.finrank ℝ (reachSub A (0 : Matrix (Fin n) (Fin m) ℝ)) = n :=
        (controllableOn_iff_rank_ctrb A 0 one_pos).1 (hc 1 one_pos)
      have h0 : ctrbMatrix A (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
        ext i q
        simp [ctrbMatrix]
      have h0' : Module.finrank ℝ (reachSub A (0 : Matrix (Fin n) (Fin m) ℝ)) = 0 := by
        rw [reachSub, h0]
        simp
      obtain rfl : n = 0 := hn.symm.trans h0'
      refine ⟨0, ?_⟩
      rw [hm.natDegree_eq_zero.1 hd]
      exact Matrix.charpoly_isEmpty
    · exact (mimo_placement A B hc hB χd hm hd).1
  -- a real `c` that differs from the fixed mode `μ`
  have bwd : ∀ (μ : ℂ), (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly =
      (X - Polynomial.C (μ.re + 1)) ^ n) →
      (∀ K : Matrix (Fin m) (Fin n) ℝ, ((A + B * K).charpoly.map (algebraMap ℝ ℂ)).eval μ = 0) →
      False := by
    rintro μ ⟨K, hK⟩ hμ
    have h := hμ K
    rw [hK] at h
    simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C, eval_pow,
      eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at h
    have := congrArg Complex.re h.1
    simp at this
  have hpow : ∀ c : ℝ, ((X - Polynomial.C c) ^ n : ℝ[X]).Monic ∧
      ((X - Polynomial.C c) ^ n : ℝ[X]).natDegree = n :=
    fun c => ⟨(monic_X_sub_C c).pow n, by rw [natDegree_pow, natDegree_X_sub_C, mul_one]⟩
  refine ⟨⟨fun hc μ hμ => ?_, fun h => ?_⟩, ⟨fwd, fun h => ?_⟩⟩
  · obtain ⟨χ, hχm, hχd, hmap⟩ := exists_real_of_isConjClosed μ hμ
    obtain ⟨K, hK⟩ := fwd hc χ hχm hχd
    exact ⟨K, by rw [charpoly_toℂ_eq_map, hK, hmap]⟩
  · by_contra hnc
    obtain ⟨μ, hμ⟩ := exists_fixed_mode_of_not_controllable A B hnc
    refine bwd μ ?_ hμ
    obtain ⟨K, hK⟩ := h (fun _ => ((μ.re + 1 : ℝ) : ℂ)) (by
      simp [IsConjClosed, Complex.conj_ofReal])
    refine ⟨K, (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective) ?_⟩
    rw [← charpoly_toℂ_eq_map, hK, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_C]
    rfl
  · by_contra hnc
    obtain ⟨μ, hμ⟩ := exists_fixed_mode_of_not_controllable A B hnc
    exact bwd μ (h _ (hpow _).1 (hpow _).2) hμ

/-- Helper (no book label, l17:thm:kleinman): the Hermitian form `η M η̄ᴴ` of a real matrix. -/
noncomputable def quadC (M : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℂ) : ℂ :=
  η ⬝ᵥ (toℂ M *ᵥ star η)

/-- Helper (no book label, l17:thm:kleinman): for symmetric real `M` and `η = a + ib`,
`η M η̄ = aᵀMa + bᵀMb`. -/
lemma quadC_eq_of_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (η : Fin n → ℂ) :
    quadC M η = (((fun i => (η i).re) ⬝ᵥ (M *ᵥ fun i => (η i).re) +
      (fun i => (η i).im) ⬝ᵥ (M *ᵥ fun i => (η i).im) : ℝ) : ℂ) := by
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hη : η = (fun i => (a i : ℂ)) + Complex.I • (fun i => (b i : ℂ)) := by
    ext i
    simp only [a, b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have hsη : star η = (fun i => (a i : ℂ)) - Complex.I • (fun i => (b i : ℂ)) := by
    ext i
    apply Complex.ext <;> simp [a, b]
  have hreal : ∀ x y : Fin n → ℝ, (fun i => (x i : ℂ)) ⬝ᵥ (toℂ M *ᵥ fun i => (y i : ℂ)) =
      ((x ⬝ᵥ (M *ᵥ y) : ℝ) : ℂ) := by
    intro x y
    simp [dotProduct, mulVec, toℂ, Complex.ofReal_sum, Finset.mul_sum]
  have hsym : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [quadC, hsη]
  conv_lhs => rw [hη]
  simp only [mulVec_sub, mulVec_smul, add_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hreal, smul_eq_mul]
  rw [hsym]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Helper (no book label, l17:thm:kleinman): `ηX = μη` gives `η(XY)η̄ = μ (ηYη̄)`. -/
lemma quadC_mul_left {X Y : Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℂ} {μ : ℂ}
    (h : η ᵥ* toℂ X = μ • η) : quadC (X * Y) η = μ * quadC Y η := by
  rw [quadC, quadC, toℂ_mul, ← mulVec_mulVec, dotProduct_mulVec, h, smul_dotProduct,
    smul_eq_mul]

/-- Helper (no book label, l17:thm:kleinman): `ηX = μη` gives `η(YXᵀ)η̄ = μ̄ (ηYη̄)`. -/
lemma quadC_mul_transpose {X Y : Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℂ} {μ : ℂ}
    (h : η ᵥ* toℂ X = μ • η) : quadC (Y * Xᵀ) η = star μ * quadC Y η := by
  have hs : toℂ Xᵀ *ᵥ star η = star μ • star η := by
    have : toℂ Xᵀ *ᵥ star η = star (η ᵥ* toℂ X) := by
      ext i
      simp [mulVec, vecMul, dotProduct, toℂ, mul_comm]
    rw [this, h, star_smul]
  rw [quadC, quadC, toℂ_mul, ← mulVec_mulVec, hs, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Helper (no book label, l17:thm:kleinman): the form is additive. -/
lemma quadC_add (M N : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℂ) :
    quadC (M + N) η = quadC M η + quadC N η := by
  have : toℂ (M + N) = toℂ M + toℂ N := by ext i j; simp [toℂ]
  rw [quadC, quadC, quadC, this, add_mulVec, dotProduct_add]

/-- Helper (no book label, l17:thm:kleinman): the form of `-M`. -/
lemma quadC_neg (M : Matrix (Fin n) (Fin n) ℝ) (η : Fin n → ℂ) :
    quadC (-M) η = -quadC M η := by
  have : toℂ (-M) = -toℂ M := by ext i j; simp [toℂ]
  rw [quadC, quadC, this, neg_mulVec, dotProduct_neg]

/-- Helper (no book label, l17:thm:kleinman): `η(BBᵀ)η̄ = ‖Bᵀa‖² + ‖Bᵀb‖²`, `η = a + ib`. -/
lemma quadC_mul_transpose_self {k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) (η : Fin n → ℂ) :
    quadC (B * Bᵀ) η = ((((fun i => (η i).re) ᵥ* B) ⬝ᵥ ((fun i => (η i).re) ᵥ* B) +
      ((fun i => (η i).im) ᵥ* B) ⬝ᵥ ((fun i => (η i).im) ᵥ* B) : ℝ) : ℂ) := by
  have h : ∀ x : Fin n → ℝ, x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = (x ᵥ* B) ⬝ᵥ (x ᵥ* B) := fun x => by
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [quadC_eq_of_symm (by rw [Matrix.transpose_mul, Matrix.transpose_transpose]) η, h, h]

/-- `l17:thm:kleinman` Let `(A, B)` be controllable, `T > 0`, and
`W̄_T = ∫_0^T e^{-At}BBᵀe^{-Aᵀt} dt`. Then `W̄_T` is symmetric positive definite,
`AW̄_T + W̄_TAᵀ = BBᵀ - e^{-AT}BBᵀe^{-AᵀT}`, and `u = Kx` with `K = -BᵀW̄_T⁻¹` makes
`A + BK = A - BBᵀW̄_T⁻¹` Hurwitz.
DECISION: `W̄_T` is the approved `gramian (-A) B T` (`e^{-At} = expm (-A) t`); `e^{-AᵀT}` is
`(expm (-A) T)ᵀ`. -/
theorem gramian_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (T : ℝ) (hT : 0 < T) :
    let W := gramian (-A) B T
    let K := -(Bᵀ * W⁻¹)
    W.PosDef ∧
    A * W + W * Aᵀ = B * Bᵀ - expm (-A) T * B * Bᵀ * (expm (-A) T)ᵀ ∧
    A + B * K = A - B * Bᵀ * W⁻¹ ∧ IsHurwitz (A + B * K) := by
  intro W K
  -- `(-A, B)` is controllable
  have hcn : ∀ T, 0 < T → ControllableOn (-A) B T := by
    intro T' hT'
    rw [controllableOn_iff_rank_ctrb (-A) B hT']
    have hS := eq_top_of_controllable_of_invariant A B hc (reachSub (-A) B)
      (fun x hx => by
        have h2 := (reachSub (-A) B).neg_mem ((reachSub_extremal (-A) B).1 x hx)
        rwa [Matrix.neg_mulVec, neg_neg] at h2)
      (fun w => by
        have := pow_mul_mulVec_mem_range (-A) B 0 w
        rw [pow_zero, Matrix.one_mul] at this
        exact this)
    change Module.finrank ℝ (reachSub (-A) B) = n
    rw [hS, finrank_top, Module.finrank_fin_fun]
  have hW : W.PosDef := (controllableOn_iff_gramian_posDef (-A) B hT).1 (hcn T hT)
  have hWsym : Wᵀ = W := gramian_transpose (-A) B T
  have hWu : IsUnit W.det := isUnit_iff_ne_zero.2 hW.det_pos.ne'
  set E := expm (-A) T * B * Bᵀ * (expm (-A) T)ᵀ with hEdef
  -- the Lyapunov identity, by the fundamental theorem of calculus
  set F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => expm (-A) t * B * Bᵀ * (expm (-A) t)ᵀ
  have hFc : Continuous F := continuous_gramian_integrand (-A) B
  have key : (-A) * W + W * (-A)ᵀ = F T - F 0 := by
    ext i j
    have h1 := intervalIntegral_lyap (-A) F hFc 0 T i j
    have h2 : ∫ t in (0)..T, ((-A) * F t + F t * (-A)ᵀ) i j = F T i j - F 0 i j := by
      refine integral_eq_sub_of_hasDerivAt (f := fun t => F t i j) (fun t _ => ?_) ?_
      · exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gramian_integrand (-A) B t)
      · exact (((continuous_const.matrix_mul hFc).add
          (hFc.matrix_mul continuous_const)).matrix_elem i j).intervalIntegrable 0 T
    rw [Matrix.sub_apply, ← h2, h1]
    rfl
  have hF0 : F 0 = B * Bᵀ := by simp [F, expm_zero]
  have hlyap : A * W + W * Aᵀ = B * Bᵀ - E := by
    have : A * W + W * Aᵀ = -((-A) * W + W * (-A)ᵀ) := by
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_add, neg_neg, neg_neg]
    rw [this, key, hF0, neg_sub]
  have hK : A + B * K = A - B * Bᵀ * W⁻¹ := by
    simp only [K, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]
  refine ⟨hW, hlyap, hK, fun μ hμ => ?_⟩
  -- a left eigenvector of the closed loop
  rw [mem_spectrum_iff_det] at hμ
  obtain ⟨η, hη, hη0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hμ
  have heig : η ᵥ* toℂ (A + B * K) = μ • η := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] at hη0
    exact (sub_eq_zero.1 hη0).symm
  set Acl := A + B * K
  have hcl : Acl * W + W * Aclᵀ = -(B * Bᵀ + E) := by
    have h1 : Acl * W = A * W - B * Bᵀ := by
      rw [show Acl = A - B * Bᵀ * W⁻¹ from hK, Matrix.sub_mul, Matrix.mul_assoc (B * Bᵀ),
        Matrix.nonsing_inv_mul W hWu, Matrix.mul_one]
    have h2 : W * Aclᵀ = W * Aᵀ - B * Bᵀ := by
      rw [show Acl = A - B * Bᵀ * W⁻¹ from hK, Matrix.transpose_sub, Matrix.mul_sub,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hWsym, Matrix.transpose_mul,
        Matrix.transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv W hWu,
        Matrix.one_mul]
    rw [h1, h2, sub_add_sub_comm, hlyap]
    abel
  have hE : E = (expm (-A) T * B) * (expm (-A) T * B)ᵀ := by
    rw [Matrix.transpose_mul, hEdef]
    simp only [Matrix.mul_assoc]
  have hq := congrArg (fun M => quadC M η) hcl
  rw [quadC_add, quadC_mul_left heig, quadC_mul_transpose heig, quadC_neg, quadC_add,
    quadC_eq_of_symm hWsym, quadC_mul_transpose_self, hE, quadC_mul_transpose_self] at hq
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hre := congrArg Complex.re hq
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hη
    ext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hwpos : 0 < a ⬝ᵥ (W *ᵥ a) + b ⬝ᵥ (W *ᵥ b) := by
    have ha := hW.posSemidef.dotProduct_mulVec_nonneg a
    have hb := hW.posSemidef.dotProduct_mulVec_nonneg b
    simp only [star_trivial] at ha hb
    rcases hab with h | h
    · have := hW.dotProduct_mulVec_pos h
      simp only [star_trivial] at this
      linarith
    · have := hW.dotProduct_mulVec_pos h
      simp only [star_trivial] at this
      linarith
  have hsB := dotProduct_self_star_nonneg (a ᵥ* B)
  have hsB' := dotProduct_self_star_nonneg (b ᵥ* B)
  have hsE := dotProduct_self_star_nonneg (a ᵥ* (expm (-A) T * B))
  have hsE' := dotProduct_self_star_nonneg (b ᵥ* (expm (-A) T * B))
  simp only [star_trivial] at hsB hsB' hsE hsE'
  by_contra hnot
  push Not at hnot
  have hμ0 : μ.re = 0 := by nlinarith
  have hB0a : a ᵥ* B = 0 := by
    rw [← dotProduct_self_eq_zero]
    nlinarith
  have hB0b : b ᵥ* B = 0 := by
    rw [← dotProduct_self_eq_zero]
    nlinarith
  have hηB : η ᵥ* toℂ B = 0 := by
    ext l
    apply Complex.ext
    · exact (congrFun (re_vecMul_toℂ η B) l).trans (congrFun hB0a l)
    · exact (congrFun (im_vecMul_toℂ η B) l).trans (congrFun hB0b l)
  have hηA : η ᵥ* toℂ A = μ • η := by
    have hsplit : toℂ Acl = toℂ A + toℂ B * toℂ K := by
      ext i j
      simp [Acl, toℂ, Matrix.mul_apply]
    rw [hsplit, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηB, Matrix.zero_vecMul,
      add_zero] at heig
    exact heig
  exact (not_controllableOn_iff_exists_left_eigvec A B hT).2 ⟨η, μ, hη, hηA, hηB⟩ (hc T hT)

/-- Helper (no book label, l17:thm:ltv): Cauchy–Schwarz for a positive semidefinite form,
`(uᵀWv)² ≤ (uᵀWu)(vᵀWv)`. -/
lemma sq_dotProduct_mulVec_le {W : Matrix (Fin n) (Fin n) ℝ} (hWs : Wᵀ = W)
    (hW : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (W *ᵥ x)) (u v : Fin n → ℝ) :
    (u ⬝ᵥ (W *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (W *ᵥ u)) * (v ⬝ᵥ (W *ᵥ v)) := by
  have hsym : v ⬝ᵥ (W *ᵥ u) = u ⬝ᵥ (W *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hWs, dotProduct_comm]
  have hq : ∀ s : ℝ, 0 ≤ u ⬝ᵥ (W *ᵥ u) - 2 * s * (u ⬝ᵥ (W *ᵥ v)) +
      s ^ 2 * (v ⬝ᵥ (W *ᵥ v)) := by
    intro s
    have := hW (u - s • v)
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, hsym] at this
    nlinarith
  rcases (hW v).lt_or_eq with hv | hv
  · have := hq ((u ⬝ᵥ (W *ᵥ v)) / (v ⬝ᵥ (W *ᵥ v)))
    rw [div_pow] at this
    have h2 : (u ⬝ᵥ (W *ᵥ v)) ^ 2 / (v ⬝ᵥ (W *ᵥ v)) ≤ u ⬝ᵥ (W *ᵥ u) := by
      have e : 2 * (u ⬝ᵥ (W *ᵥ v) / v ⬝ᵥ (W *ᵥ v)) * u ⬝ᵥ (W *ᵥ v) -
          (u ⬝ᵥ (W *ᵥ v)) ^ 2 / (v ⬝ᵥ (W *ᵥ v)) ^ 2 * v ⬝ᵥ (W *ᵥ v) =
          (u ⬝ᵥ (W *ᵥ v)) ^ 2 / (v ⬝ᵥ (W *ᵥ v)) := by
        field_simp
        ring
      linarith
    rwa [div_le_iff₀ hv] at h2
  · -- `vᵀWv = 0` forces `uᵀWv = 0`
    have h0 : u ⬝ᵥ (W *ᵥ v) = 0 := by
      by_contra hne
      have h1 := hq ((u ⬝ᵥ (W *ᵥ u) + 1) / (2 * (u ⬝ᵥ (W *ᵥ v))))
      rw [← hv, mul_zero, add_zero] at h1
      have h2 : 2 * ((u ⬝ᵥ (W *ᵥ u) + 1) / (2 * (u ⬝ᵥ (W *ᵥ v)))) * (u ⬝ᵥ (W *ᵥ v)) =
          u ⬝ᵥ (W *ᵥ u) + 1 := by
        field_simp
      linarith
    rw [h0, ← hv]
    simp

/-- Helper (no book label, l17:thm:ltv): if `c₁‖x‖² ≤ xᵀWx ≤ c₂‖x‖²` (`c₁ > 0`, `W` symmetric
and invertible), then `‖x‖² ≤ c₂ xᵀW⁻¹x` and `c₁ xᵀW⁻¹x ≤ ‖x‖²`. -/
lemma inv_quad_bounds {W : Matrix (Fin n) (Fin n) ℝ} (hWs : Wᵀ = W) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 ≤ c₂)
    (hb : ∀ x : Fin n → ℝ, c₁ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (W *ᵥ x) ∧ x ⬝ᵥ (W *ᵥ x) ≤ c₂ * (x ⬝ᵥ x))
    (hWu : IsUnit W.det) (x : Fin n → ℝ) :
    x ⬝ᵥ x ≤ c₂ * (x ⬝ᵥ (W⁻¹ *ᵥ x)) ∧ c₁ * (x ⬝ᵥ (W⁻¹ *ᵥ x)) ≤ x ⬝ᵥ x := by
  set y := W⁻¹ *ᵥ x
  have hx : x = W *ᵥ y := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv W hWu, one_mulVec]
  have hq : x ⬝ᵥ y = y ⬝ᵥ (W *ᵥ y) := by
    conv_lhs => rw [hx]
    rw [dotProduct_comm]
  have hxx : x ⬝ᵥ x = y ⬝ᵥ (W *ᵥ x) := by
    calc x ⬝ᵥ x = (W *ᵥ y) ⬝ᵥ x := by rw [← hx]
      _ = y ⬝ᵥ (W *ᵥ x) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hWs, dotProduct_comm]
  have hdd : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ z := fun z => by
    simpa using dotProduct_self_star_nonneg z
  have hWn : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ (W *ᵥ z) := fun z =>
    le_trans (mul_nonneg hc₁.le (hdd z)) (hb z).1
  have hcs1 := sq_dotProduct_mulVec_le (W := 1) (by simp) (fun z => by simpa using hdd z) x y
  simp only [one_mulVec] at hcs1
  have hcsW := sq_dotProduct_mulVec_le hWs hWn y x
  rw [← hxx, ← hq] at hcsW
  have hy := (hb y).1
  have hxW := (hb x).2
  rw [← hq] at hy
  have hq0 : 0 ≤ x ⬝ᵥ y := le_trans (mul_nonneg hc₁.le (hdd y)) hy
  constructor
  · rcases (hdd x).lt_or_eq with h | h
    · have : (x ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ y) * (c₂ * (x ⬝ᵥ x)) :=
        hcsW.trans (mul_le_mul_of_nonneg_left hxW hq0)
      nlinarith
    · rw [← h]
      exact mul_nonneg hc₂ hq0
  · rcases hq0.lt_or_eq with h | h
    · nlinarith [hdd x, hdd y]
    · rw [← h, mul_zero]
      exact hdd x

/-- Helper (no book label, l17:thm:ltv): `vᵀ(GGᵀ)v = ‖Gᵀv‖²`. -/
lemma dotProduct_mul_transpose_mulVec {k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((G * Gᵀ) *ᵥ v) = (Gᵀ *ᵥ v) ⬝ᵥ (Gᵀ *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- Helper (no book label, l17:thm:ltv): the sliding-window Gramian is symmetric. -/
lemma slidingGramian_transpose (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T t : ℝ) :
    (slidingGramian A B T t)ᵀ = slidingGramian A B T t := by
  ext i j
  simp only [Matrix.transpose_apply, slidingGramian, Matrix.of_apply]
  congr 1
  funext τ
  rw [← Matrix.transpose_apply (stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ) i j]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Helper (no book label, l17:thm:ltv): a solution of `ẋ = A(t)x` on `[t₀, ∞)` with `A`
continuous has the derivative `A(t)x(t)` within `[t₀, ∞)` at every `t ≥ t₀`. -/
lemma IsLTVSolutionOn.hasDerivWithinAt_of_continuous {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {t₀ : ℝ} {x : ℝ → Fin n → ℝ} (hx : IsLTVSolutionOn (Set.Ici t₀) A x)
    {t : ℝ} (ht : t₀ ≤ t) : HasDerivWithinAt x (A t *ᵥ x t) (Set.Ici t₀) t := by
  have hpc : IsPiecewiseContinuousOn (Set.Ici t₀) A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  have hI := Set.ordConnected_Ici (a := t₀)
  have hd := stm_hasDerivWithinAt_matrix hI hpc Set.self_mem_Ici (Set.mem_Ici.2 ht)
    hA.continuousWithinAt
  have hd' := hasDerivWithinAt_mulVec hd (hasDerivWithinAt_const t (Set.Ici t₀) (x t₀))
  rw [Matrix.mulVec_zero, add_zero, ← mulVec_mulVec,
    ← ltvSolution_eq_stm_mulVec hI hpc Set.self_mem_Ici hx (Set.mem_Ici.2 ht)] at hd'
  exact hd'.congr (fun s hs => ltvSolution_eq_stm_mulVec hI hpc Set.self_mem_Ici hx hs)
    (ltvSolution_eq_stm_mulVec hI hpc Set.self_mem_Ici hx (Set.mem_Ici.2 ht))

/-- `l17:thm:ltv` Let `A(·)`, `B(·)` be continuous (and bounded, §17.6.1), let
`ẋ = A(t)x + B(t)u` be uniformly controllable with horizon `T` (constants `c₁`, `c₂`), and
`u = K(t)x` with `K(t) = -B(t)ᵀW̄_T(t)⁻¹`. Then along every trajectory of the closed loop
`ẋ = (A(t) + B(t)K(t))x` the function `V(t, x) = xᵀW̄_T(t)⁻¹x` satisfies
`(d/dt)V(t, x(t)) = -‖B(t)ᵀW̄_T(t)⁻¹x(t)‖₂² - ‖B(t + T)ᵀΦ(t, t + T)ᵀW̄_T(t)⁻¹x(t)‖₂² ≤ 0`, and the
closed loop is uniformly stable: `‖x(t)‖₂ ≤ √(c₂/c₁)‖x(t₀)‖₂` for all `t ≥ t₀`.
DECISION: trajectories are solutions on `[t₀, ∞)` (approved `IsLTVSolutionOn`) for every real
`t₀`; the derivative is taken within `[t₀, ∞)` (one-sided at `t₀`); "uniformly stable" is stated
as the displayed bound, the form the theorem gives; the bridge to Ch. 11's `IsUniformlyStableLTV` is
`gramian_feedback_ltv_uniformlyStable`. -/
theorem gramian_feedback_ltv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (slidingGramian A B T t)⁻¹
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => -((B t)ᵀ * H t)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t →
        let w₁ := (B t)ᵀ *ᵥ (H t *ᵥ x t)
        let w₂ := (B (t + T))ᵀ *ᵥ ((stm A t (t + T))ᵀ *ᵥ (H t *ᵥ x t))
        HasDerivWithinAt (fun s => x s ⬝ᵥ (H s *ᵥ x s)) (-(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂)
          (Set.Ici t₀) t ∧
        -(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂ ≤ 0 ∧
        Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
  intro H K t₀ x hx
  obtain ⟨hc₁, hc₁₂, hUb⟩ := hU
  set W := slidingGramian A B T with hWdef
  set Acl : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => A t + B t * K t
  set E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => stm A s (s + T) * B (s + T) * (B (s + T))ᵀ * (stm A s (s + T))ᵀ
  have hWs : ∀ s, (W s)ᵀ = W s := slidingGramian_transpose A B T
  have hdd : ∀ {k : ℕ} (z : Fin k → ℝ), 0 ≤ z ⬝ᵥ z := fun z => by
    simpa using dotProduct_self_star_nonneg z
  have hWb : ∀ s (v : Fin n → ℝ), c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (W s *ᵥ v) ∧
      v ⬝ᵥ (W s *ᵥ v) ≤ c₂ * (v ⬝ᵥ v) := by
    intro s v
    have h1 := (hUb s).1.dotProduct_mulVec_nonneg v
    have h2 := (hUb s).2.dotProduct_mulVec_nonneg v
    have hsm : ∀ c : ℝ, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = c • v := fun c => by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at h1 h2
    constructor <;> linarith
  have hWu : ∀ s, IsUnit (W s).det := by
    intro s
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 ?_)
    intro a b hab
    have h0 : W s *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have h1 := (hWb s (a - b)).1
    rw [h0, dotProduct_zero] at h1
    have h2 : (a - b) ⬝ᵥ (a - b) = 0 := le_antisymm (by nlinarith [hdd (a - b)]) (hdd _)
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
  set W' : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun s => A s * W s + W s * (A s)ᵀ + E s - B s * (B s)ᵀ
  have hWd : ∀ s, HasDerivAt W (W' s) s := fun s =>
    (hasDerivAt_slidingGramian A B hA hB hAb hBb T hT s).1
  set H' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => -(H s * W' s * H s)
  have hHd : ∀ s, HasDerivAt H (H' s) s := fun s =>
    hasDerivWithinAt_univ.1 (hasDerivWithinAt_matrix_inv (hWd s).hasDerivWithinAt (hWu s))
  have hHs : ∀ s, (H s)ᵀ = H s := fun s => by
    rw [show H s = (W s)⁻¹ from rfl, Matrix.transpose_nonsing_inv, hWs]
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun s => (hHd s).continuousAt
  have hAcl : Continuous Acl :=
    hA.add (hB.matrix_mul (hB.matrix_transpose.matrix_mul hHc).neg)
  have hWH : ∀ s, W s * H s = 1 := fun s => Matrix.mul_nonsing_inv _ (hWu s)
  have hHW : ∀ s X, H s * (W s * X) = X := fun s X => by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hWu s), Matrix.one_mul]
  have halg : ∀ s, (Acl s)ᵀ * H s + H s * Acl s + H' s =
      -(H s * (B s * (B s)ᵀ) * H s) - H s * E s * H s := by
    intro s
    simp only [Acl, K, H', W', Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
      Matrix.transpose_transpose, hHs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hWH, hHW,
      Matrix.mul_one]
    abel
  have hHdot : ∀ s v, v ⬝ᵥ (H s *ᵥ (H s *ᵥ v)) = (H s *ᵥ v) ⬝ᵥ (H s *ᵥ v) := fun s v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hHs]
  have hval : ∀ s, x s ⬝ᵥ (((Acl s)ᵀ * H s + H s * Acl s + H' s) *ᵥ x s) =
      -(((B s)ᵀ *ᵥ (H s *ᵥ x s)) ⬝ᵥ ((B s)ᵀ *ᵥ (H s *ᵥ x s))) -
        ((B (s + T))ᵀ *ᵥ ((stm A s (s + T))ᵀ *ᵥ (H s *ᵥ x s))) ⬝ᵥ
          ((B (s + T))ᵀ *ᵥ ((stm A s (s + T))ᵀ *ᵥ (H s *ᵥ x s))) := by
    intro s
    have hE : E s = (stm A s (s + T) * B (s + T)) * (stm A s (s + T) * B (s + T))ᵀ := by
      simp only [E, Matrix.transpose_mul, Matrix.mul_assoc]
    have key : ∀ G : Matrix (Fin n) (Fin n) ℝ, x s ⬝ᵥ ((H s * G * H s) *ᵥ x s) =
        (H s *ᵥ x s) ⬝ᵥ (G *ᵥ (H s *ᵥ x s)) := fun G => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hHs]
    rw [halg, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_neg, key, key, hE,
      dotProduct_mul_transpose_mulVec, dotProduct_mul_transpose_mulVec, Matrix.transpose_mul,
      ← mulVec_mulVec]
  have hV : ∀ s, t₀ ≤ s → HasDerivWithinAt (fun r => x r ⬝ᵥ (H r *ᵥ x r))
      (x s ⬝ᵥ (((Acl s)ᵀ * H s + H s * Acl s + H' s) *ᵥ x s)) (Set.Ici t₀) s := fun s hs =>
    (hasDerivWithinAt_quadForm_ltv (Set.Ici t₀) Set.ordConnected_Ici Acl
      (isPiecewiseContinuousOn_of_continuousOn hAcl.continuousOn) H H' (fun r _ => hHs r)
      (fun r _ => (hHd r).hasDerivWithinAt) x hx).1 s hs
      (hx.hasDerivWithinAt_of_continuous hAcl hs)
  have hneg : ∀ s, x s ⬝ᵥ (((Acl s)ᵀ * H s + H s * Acl s + H' s) *ᵥ x s) ≤ 0 := fun s => by
    rw [hval]
    nlinarith [hdd ((B s)ᵀ *ᵥ (H s *ᵥ x s)),
      hdd ((B (s + T))ᵀ *ᵥ ((stm A s (s + T))ᵀ *ᵥ (H s *ᵥ x s)))]
  intro t ht w₁ w₂
  have hVt := hV t ht
  rw [hval] at hVt
  refine ⟨hVt, by rw [← hval]; exact hneg t, ?_⟩
  -- `V` is nonincreasing on `[t₀, ∞)`
  have hanti : AntitoneOn (fun r => x r ⬝ᵥ (H r *ᵥ x r)) (Set.Ici t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun s hs => (hV s hs).continuousWithinAt) (fun s hs => ?_) (fun s _ => hneg s)
    rw [interior_Ici] at hs ⊢
    exact (hV s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
  have hle := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hb1 := (inv_quad_bounds (hWs t) hc₁ (hc₁.le.trans hc₁₂) (hWb t) (hWu t) (x t)).1
  have hb2 := (inv_quad_bounds (hWs t₀) hc₁ (hc₁.le.trans hc₁₂) (hWb t₀) (hWu t₀) (x t₀)).2
  simp only at hle
  have hfin : x t ⬝ᵥ x t ≤ c₂ / c₁ * (x t₀ ⬝ᵥ x t₀) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
    have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
    nlinarith [mul_le_mul_of_nonneg_left hle hc₂]
  rw [← Real.sqrt_mul (div_nonneg (hc₁.le.trans hc₁₂) hc₁.le)]
  exact Real.sqrt_le_sqrt hfin

/-- Helper (no book label, l17:cor:rate): `(c • I)⁻¹ = c⁻¹ • I` for `c ≠ 0`. -/
lemma inv_smul_one_of_ne {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = c⁻¹ • 1 :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Matrix.one_mul, one_smul])

/-- Helper (no book label, l17:cor:rate): shifting `A` by `γI` scales the transition matrix,
`Φ_{A+γI}(t, τ) = e^{γ(t - τ)}Φ_A(t, τ)`. -/
lemma stm_add_smul_one (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A) (γ t τ : ℝ) :
    stm (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) t τ =
      Real.exp (γ * (t - τ)) • stm A t τ := by
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  set e : ℝ → ℝ := fun s => Real.exp (γ * s)
  have he : Continuous e := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hne : ∀ s, e s ≠ 0 := fun s => (Real.exp_pos _).ne'
  set P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => e s • 1
  set P' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (e s * (γ * 1)) • 1
  have hPc : Continuous P := he.smul continuous_const
  have hP'c : Continuous P' := (he.mul continuous_const).smul continuous_const
  have hPinv : ∀ s ∈ Set.univ, IsUnit (P s).det := fun s _ => by
    have h1 : P s * ((e s)⁻¹ • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (hne s), Matrix.one_mul, one_smul]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ h1)
  have hP' : ∀ s ∈ Set.univ, s ∉ (∅ : Set ℝ) → HasDerivWithinAt P (P' s) Set.univ s :=
    fun s _ _ => by
      have h1 : HasDerivAt e (e s * (γ * 1)) s :=
        (Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul γ)
      exact (h1.smul_const (1 : Matrix (Fin n) (Fin n) ℝ)).hasDerivWithinAt
  have h := stm_change_of_variables Set.univ Set.ordConnected_univ A hpc P P' hPc.continuousOn
    hPinv ∅ (by simp) hP' (isPiecewiseContinuousOn_of_continuousOn hP'c.continuousOn) t trivial
    τ trivial
  have hfun : (fun s => P' s * (P s)⁻¹ + P s * A s * (P s)⁻¹) =
      fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    funext s
    simp only [P, P', inv_smul_one_of_ne (hne s), smul_mul_smul_comm, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_one]
    rw [mul_inv_cancel₀ (hne s), one_smul, add_comm]
    congr 2
    field_simp [hne s]
  rw [hfun] at h
  rw [h]
  simp only [P, inv_smul_one_of_ne (hne τ), Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, e]
  congr 1
  rw [← Real.exp_neg, ← Real.exp_add]
  ring_nf

/-- Helper (no book label, l17:cor:rate): `vᵀ(∫ G)v = ∫ vᵀGv` for an entrywise integral of a
continuous matrix function. -/
lemma dotProduct_of_integral_mulVec (g : ℝ → Matrix (Fin n) (Fin n) ℝ) (hg : Continuous g)
    (a b : ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j => ∫ τ in a..b, g τ i j) *ᵥ v) = ∫ τ in a..b, v ⬝ᵥ (g τ *ᵥ v) := by
  have hge : ∀ i j, Continuous fun τ => g τ i j := fun i j => hg.matrix_elem i j
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  have hc : ∀ i j, Continuous fun τ => v i * (g τ i j * v j) := fun i j => by
    have := hge i j
    fun_prop
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (show Continuous fun τ => ∑ j, v i * (g τ i j * v j) from
      continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hc i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Helper (no book label, l17:cor:rate): the integrand of the sliding Gramian is continuous in
`τ`. -/
lemma continuous_slidingGramian_integrand (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B) (t : ℝ) :
    Continuous fun τ => stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ := by
  have hc : Continuous fun τ => stm A t τ :=
    continuousOn_univ.1 (stm_snd Set.ordConnected_univ
      (isPiecewiseContinuousOn_of_continuousOn hA.continuousOn) trivial).1
  exact ((hc.matrix_mul hB).matrix_mul hB.matrix_transpose).matrix_mul hc.matrix_transpose

/-- Helper (no book label, l17:cor:rate): `W̄_T^{(γ)}` for `(A, B)` is the sliding Gramian of
`(A + γI, B)`. -/
lemma weightedSlidingGramian_eq (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (T γ t : ℝ) :
    weightedSlidingGramian A B T γ t =
      slidingGramian (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) B T t := by
  ext i j
  simp only [weightedSlidingGramian, slidingGramian, Matrix.of_apply, stm_add_smul_one A hA]
  congr 1
  funext τ
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_apply,
    smul_eq_mul]
  rw [show 2 * γ * (t - τ) = γ * (t - τ) + γ * (t - τ) by ring, Real.exp_add]
  ring

/-- Helper (no book label, l17:thm:ltv): the Loewner bounds of uniform controllability as
quadratic-form bounds. -/
lemma quad_bounds_of_isUniformlyControllable {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {T c₁ c₂ : ℝ} (hU : IsUniformlyControllable A B T c₁ c₂)
    (t : ℝ) (v : Fin n → ℝ) :
    c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ∧
      v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ≤ c₂ * (v ⬝ᵥ v) := by
  have h1 := (hU.2.2 t).1.dotProduct_mulVec_nonneg v
  have h2 := (hU.2.2 t).2.dotProduct_mulVec_nonneg v
  have hsm : ∀ c : ℝ, (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = c • v := fun c => by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩

/-- Helper (no book label, l17:cor:rate): quadratic-form bounds give the Loewner bounds of
uniform controllability. -/
lemma isUniformlyControllable_of_quad_bounds {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {T c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hb : ∀ t (v : Fin n → ℝ), c₁ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ∧
      v ⬝ᵥ (slidingGramian A B T t *ᵥ v) ≤ c₂ * (v ⬝ᵥ v)) :
    IsUniformlyControllable A B T c₁ c₂ := by
  refine ⟨hc₁, hc₁₂, fun t => ⟨?_, ?_⟩⟩
  all_goals
    have hsm : ∀ (c : ℝ) (v : Fin n → ℝ), (c • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v = c • v :=
      fun c v => by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        slidingGramian_transpose, Matrix.transpose_smul, Matrix.transpose_one]
    · have := hb t v
      simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hsm, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      linarith [this.1, this.2]

/-- Helper (no book label, l17:cor:rate): `(A + γI, B)` is uniformly controllable with constants
`e^{-2γT}c₁`, `c₂` when `(A, B)` is, with `c₁`, `c₂` (`γ ≥ 0`). -/
lemma isUniformlyControllable_shift (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B) {T c₁ c₂ : ℝ}
    (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) {γ : ℝ} (hγ : 0 ≤ γ) :
    IsUniformlyControllable (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) B T
      (Real.exp (-2 * γ * T) * c₁) c₂ := by
  have ⟨hc₁, hc₁₂, _⟩ := hU
  have hE1 : Real.exp (-2 * γ * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  refine isUniformlyControllable_of_quad_bounds (mul_pos (Real.exp_pos _) hc₁)
    ((mul_le_of_le_one_left hc₁.le hE1).trans hc₁₂) fun t v => ?_
  set M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ
  have hMc : Continuous M := continuous_slidingGramian_integrand A B hA hB t
  set q : ℝ → ℝ := fun τ => v ⬝ᵥ (M τ *ᵥ v)
  have hqc : Continuous q := continuous_const.dotProduct (hMc.matrix_mulVec continuous_const)
  have hq0 : ∀ τ, 0 ≤ q τ := fun τ => by
    have : M τ = (stm A t τ * B τ) * (stm A t τ * B τ)ᵀ := by
      simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
    simp only [q]
    rw [this, dotProduct_mul_transpose_mulVec]
    simpa using dotProduct_self_star_nonneg ((stm A t τ * B τ)ᵀ *ᵥ v)
  set w : ℝ → ℝ := fun τ => Real.exp (2 * γ * (t - τ))
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    (continuous_const.sub continuous_id))
  have hW : v ⬝ᵥ (slidingGramian A B T t *ᵥ v) = ∫ τ in t..(t + T), q τ :=
    dotProduct_of_integral_mulVec M hMc t (t + T) v
  have hWγ : v ⬝ᵥ (slidingGramian (fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) B T t *ᵥ v)
      = ∫ τ in t..(t + T), w τ * q τ := by
    rw [← weightedSlidingGramian_eq A B hA]
    have : weightedSlidingGramian A B T γ t =
        Matrix.of fun i j => ∫ τ in t..(t + T), (w τ • M τ) i j := by
      ext i j
      simp [weightedSlidingGramian, w, M]
    rw [this]
    refine (dotProduct_of_integral_mulVec (fun τ => w τ • M τ) (hwc.smul hMc) _ _ v).trans ?_
    congr 1
    funext τ
    simp only [q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : t ≤ t + T := by linarith
  have hb := quad_bounds_of_isUniformlyControllable hU t v
  rw [hW] at hb
  rw [hWγ]
  constructor
  · have hmono : ∫ τ in t..(t + T), Real.exp (-2 * γ * T) * q τ ≤ ∫ τ in t..(t + T), w τ * q τ :=
      intervalIntegral.integral_mono_on hle ((continuous_const.mul hqc).intervalIntegrable _ _)
        ((hwc.mul hqc).intervalIntegrable _ _) fun τ hτ =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hτ.2])) (hq0 τ)
    rw [intervalIntegral.integral_const_mul] at hmono
    nlinarith [hb.1, Real.exp_pos (-2 * γ * T)]
  · have hmono : ∫ τ in t..(t + T), w τ * q τ ≤ ∫ τ in t..(t + T), q τ :=
      intervalIntegral.integral_mono_on hle ((hwc.mul hqc).intervalIntegrable _ _)
        (hqc.intervalIntegrable _ _) fun τ hτ =>
          mul_le_of_le_one_left (hq0 τ) (Real.exp_le_one_iff.2 (by nlinarith [hτ.1]))
    linarith [hb.2]

/-- `l17:cor:rate` Let `A(·)`, `B(·)` be continuous (and bounded, §17.6.1), let `ẋ = A(t)x + B(t)u`
be uniformly controllable with horizon `T` and constants `c₁`, `c₂`, and `γ > 0`. Then
`u = K_γ(t)x` with `K_γ(t) = -B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹` makes the closed loop uniformly
exponentially stable with rate `γ`:
`‖x(t)‖₂ ≤ e^{γT}√(c₂/c₁)e^{-γ(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀`.
DECISION: as l17:thm:ltv (solutions on `[t₀, ∞)`, every real `t₀`); "uniformly exponentially
stable with rate `γ`" is stated as the displayed bound; the bridge to Ch. 11's
`IsUniformlyExponentiallyStableLTV` is `gramian_feedback_rate_ues`. -/
theorem gramian_feedback_rate (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ :=
      fun t => -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.exp (γ * T) * Real.sqrt (c₂ / c₁) * Real.exp (-γ * (t - t₀)) *
          Real.sqrt (x t₀ ⬝ᵥ x t₀) := by
  intro K t₀ x hx t ht
  have ⟨hc₁, hc₁₂, _⟩ := hU
  set A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hA' : Continuous A' := hA.add continuous_const
  have hAb' : ∃ M : ℝ, ∀ t i j, |A' t i j| ≤ M := by
    obtain ⟨M, hM⟩ := hAb
    refine ⟨M + |γ|, fun s i j => ?_⟩
    change |(A s + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j| ≤ _
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (add_le_add (hM s i j) ?_)
    rw [abs_mul]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  have hU' := isUniformlyControllable_shift A B hA hB hT hU hγ.le
  have hG : ∀ s, weightedSlidingGramian A B T γ s = slidingGramian A' B T s :=
    weightedSlidingGramian_eq A B hA T γ
  set e : ℝ → ℝ := fun s => Real.exp (γ * (s - t₀))
  set z : ℝ → Fin n → ℝ := fun s => e s • x s
  have hz : IsLTVSolutionOn (Set.Ici t₀)
      (fun s => A' s + B s * -((B s)ᵀ * (slidingGramian A' B T s)⁻¹)) z := by
    obtain ⟨hxc, S, hS, hxd⟩ := hx
    have hec : Continuous e := Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))
    refine ⟨hec.continuousOn.smul hxc, S, hS, fun s hs hsS => ?_⟩
    have he : HasDerivWithinAt e (e s * (γ * 1)) (Set.Ici t₀) s :=
      ((Real.hasDerivAt_exp _).comp s (((hasDerivAt_id s).sub_const t₀).const_mul γ))
        |>.hasDerivWithinAt
    convert he.smul (hxd s hs hsS) using 1
    simp only [z, A', K, ← hG s, Matrix.add_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    rw [smul_add, smul_add, smul_add, smul_smul, mul_one]
    abel
  have key := (gramian_feedback_ltv A' B hA' hB hAb' hBb T _ c₂ hT hU' t₀ z hz t ht).2.2
  have hz0 : z t₀ = x t₀ := by simp [z, e]
  have hzt : Real.sqrt (z t ⬝ᵥ z t) = e t * Real.sqrt (x t ⬝ᵥ x t) := by
    simp only [z, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    rw [Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos _).le]
  have hcst : Real.sqrt (c₂ / (Real.exp (-2 * γ * T) * c₁)) =
      Real.exp (γ * T) * Real.sqrt (c₂ / c₁) := by
    have : c₂ / (Real.exp (-2 * γ * T) * c₁) = Real.exp (γ * T) * Real.exp (γ * T) * (c₂ / c₁) := by
      rw [← Real.exp_add, show -2 * γ * T = -(γ * T + γ * T) by ring, Real.exp_neg]
      field_simp
    rw [this, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hzt, hz0, hcst] at key
  have hinv : Real.exp (-γ * (t - t₀)) * e t = 1 := by
    rw [← Real.exp_add, show -γ * (t - t₀) + γ * (t - t₀) = 0 by ring, Real.exp_zero]
  calc Real.sqrt (x t ⬝ᵥ x t) = Real.exp (-γ * (t - t₀)) * (e t * Real.sqrt (x t ⬝ᵥ x t)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-γ * (t - t₀)) *
        (Real.exp (γ * T) * Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = _ := by ring

/-- `l17:thm:ltv` (part: Ch. 11 bridge) Under the hypotheses of l17:thm:ltv, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀW̄_T(t)⁻¹)x` is uniformly stable in the sense of Ch. 11 (l11:def:stable).
A bridge to Ch. 11. -/
theorem isUniformlyStableLTV_gramian_feedback (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    IsUniformlyStableLTV (fun t => A t + B t * -((B t)ᵀ * (slidingGramian A B T t)⁻¹)) := by
  intro ε hε
  have hs : 0 < Real.sqrt (c₂ / c₁) :=
    Real.sqrt_pos.2 (div_pos (hU.1.trans_le hU.2.1) hU.1)
  refine ⟨ε / Real.sqrt (c₂ / c₁), div_pos hε hs, fun t₀ _ x hx h0 t ht => ?_⟩
  have := (gramian_feedback_ltv A B hA hB hAb hBb T c₁ c₂ hT hU t₀ x hx t ht).2.2
  calc Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀) := this
    _ ≤ Real.sqrt (c₂ / c₁) * (ε / Real.sqrt (c₂ / c₁)) := mul_le_mul_of_nonneg_left h0 hs.le
    _ = ε := by field_simp

/-- `l17:cor:rate` (part: Ch. 11 bridge) Under the hypotheses of l17:cor:rate, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹)x` is uniformly exponentially stable in the sense of Ch. 11
(l11:def:ues). A bridge to Ch. 11. -/
theorem isUniformlyExponentiallyStableLTV_gramian_feedback (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    IsUniformlyExponentiallyStableLTV
      (fun t => A t + B t * -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)) := by
  refine ⟨Real.exp (γ * T) * Real.sqrt (c₂ / c₁), γ,
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_sqrt.2 ((one_le_div hU.1).2 hU.2.1)), hγ,
    fun t₀ _ x hx t ht => gramian_feedback_rate A B hA hB hAb hBb T c₁ c₂ hT hU γ hγ t₀ x hx t ht⟩

/-- Helper (no book label, l17:thm:stab): in the coordinates of a controllability decomposition
(`r = dim ℛ(𝒞)`), `σ(A + BK̂P⁻¹) = σ(A₁₁ + B₁K̂₁) ∪ σ(A₂₂)` for every `K̂`, `K̂₁` its first `r`
columns. -/
lemma spectrum_feedback_ctrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) {r : ℕ}
    (hr : Module.finrank ℝ (reachSub A B) = r) (Kh : Matrix (Fin m) (Fin n) ℝ) :
    spectrum ℂ (toℂ (A + B * (Kh * P⁻¹))) =
      spectrum ℂ (toℂ (blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P) +
        rowsOf (idxSet 0 r) (P⁻¹ * B) * colsOf (idxSet 0 r) Kh)) ∪
      spectrum ℂ (toℂ (blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P))) := by
  have hrn : r ≤ n := hr ▸ (Submodule.finrank_le _).trans (by simp)
  obtain ⟨-, -, -, hA21, hB2, -, -⟩ := ctrb_decomposition_of_le A B r hr hrn P hP
  have hPu := hP.1
  have hF : P⁻¹ * (A + B * (Kh * P⁻¹)) * P = P⁻¹ * A * P + P⁻¹ * B * Kh := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hPu, Matrix.mul_one]
  have hBK : ∀ i j : Fin n, r ≤ (i : ℕ) → (P⁻¹ * B * Kh) i j = 0 := fun i j hi => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hB2 i l hi, zero_mul]
  have hF21 : ∀ i j : Fin n, r ≤ (i : ℕ) → (j : ℕ) < r →
      (P⁻¹ * A * P + P⁻¹ * B * Kh) i j = 0 := fun i j hi hj => by
    rw [Matrix.add_apply, hA21 i j hi hj, hBK i j hi, add_zero]
  have h11 : blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P + P⁻¹ * B * Kh) =
      blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P) +
        rowsOf (idxSet 0 r) (P⁻¹ * B) * colsOf (idxSet 0 r) Kh := by
    ext a b
    simp only [blk, rowsOf, colsOf, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.mul_apply, id]
  have h22 : blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P + P⁻¹ * B * Kh) =
      blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P) := by
    ext a b
    simp only [blk, Matrix.submatrix_apply, Matrix.add_apply]
    rw [hBK _ _ (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ a)).1, add_zero]
  rw [← spectrum_toℂ_conj _ P hPu, hF]
  ext μ
  simp only [Set.mem_union, Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_toℂ_eq_map]
  rw [charpoly_eq_mul_blk_of_blockTriangular r _ hF21, h11, h22, Polynomial.map_mul,
    Polynomial.root_mul]

/-- `l17:thm:stab` `(A, B)` is stabilizable iff some gain `K ∈ ℝ^{m×n}` makes `A + BK` Hurwitz.
More precisely, with `P`, `r = dim ℛ(𝒞)`, `A₁₁`, `A₂₂`, `B₁` as in the controllability
decomposition (l15:thm:ctrb; `x = Pz`), for every `K₁ ∈ ℝ^{m×r}` the gain `K = [K₁ 0]P⁻¹` gives
`σ(A + BK) = σ(A₁₁ + B₁K₁) ∪ σ(A₂₂)`; the first set can be made any conjugate-closed multiset of
size `r` by choosing `K₁`; and `A + BK` is Hurwitz whenever `A₂₂` is Hurwitz and `K₁` places
`σ(A₁₁ + B₁K₁)` in the open left half-plane.
DECISION: stabilizable is the `IsStabilizable`; `P` is any basis matrix of the
decomposition (`IsCtrbBasis`; it includes the book's `P = I` when `r = n` and when
`B = 0`, `r = 0`, where `A₂₂ = P⁻¹AP`); `[K₁ 0]` is a gain `K̂ ∈ ℝ^{m×n}` whose columns `j ≥ r`
vanish, with `K₁ = colsOf (idxSet 0 r) K̂`; "any conjugate-closed multiset of size `r`" is a list
`μ` of length `r` with the `IsConjClosed`, placed with multiplicity. -/
theorem isStabilizable_iff_exists_hurwitz_feedback (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz (A + B * K)) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachSub A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (toℂ (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (toℂ A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) := by
  have hblock : ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachSub A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (toℂ (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (toℂ A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) := by
    intro P hP r A₁₁ A₂₂ B₁
    have hrn : r ≤ n := (Submodule.finrank_le _).trans (by simp)
    obtain ⟨-, -, -, -, -, -, hctrl⟩ := ctrb_decomposition_of_le A B r rfl hrn P hP
    have hspec : ∀ Kh : Matrix (Fin m) (Fin n) ℝ,
        spectrum ℂ (toℂ (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (toℂ A₂₂) :=
      spectrum_feedback_ctrbBasis A B P hP rfl
    refine ⟨fun Kh _ => hspec Kh, fun μ hμ => ?_, fun Kh _ h2 h1 μ hμ => ?_⟩
    · obtain ⟨K₁, hK₁⟩ := ((eigenvalue_placement A₁₁ B₁).1.1 hctrl) μ hμ
      have her : ∀ a, (((idxSet (n := n) 0 r).orderEmbOfFin rfl a : Fin n) : ℕ) < r := fun a =>
        (mem_idxSet.1 (Finset.orderEmbOfFin_mem _ _ a)).2
      set E : Matrix (Fin (idxSet (n := n) 0 r).card) (Fin n) ℝ :=
        (1 : Matrix (Fin n) (Fin n) ℝ).submatrix ((idxSet (n := n) 0 r).orderEmbOfFin rfl) id
      refine ⟨K₁ * E, fun i j hj => ?_, ?_⟩
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        have : (idxSet (n := n) 0 r).orderEmbOfFin rfl a ≠ j := fun h => by
          have := her a
          rw [h] at this
          omega
        simp [E, this]
      · have hE : colsOf (idxSet 0 r) (K₁ * E) = K₁ := by
          ext i b
          simp [colsOf, E, Matrix.mul_apply, Matrix.one_apply]
        rw [hE, hK₁]
    · rw [hspec Kh] at hμ
      rcases hμ with hμ | hμ
      · exact h1 μ hμ
      · exact h2 μ hμ
  refine ⟨⟨fun hst => ?_, fun ⟨K, hK⟩ => ?_⟩, hblock⟩
  · obtain ⟨P, hP⟩ := exists_isCtrbBasis A B
    obtain ⟨-, hplace, hhur⟩ := hblock P hP
    obtain ⟨Kh, hKh, hcp⟩ := hplace (fun _ => (-1 : ℂ)) (by simp [IsConjClosed])
    refine ⟨Kh * P⁻¹, hhur Kh hKh (hst P hP) fun μ hμ => ?_⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp, Finset.prod_const, IsRoot,
      eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at hμ
    rw [hμ.1]
    norm_num
  · rw [(pbh_stabilizable A B).2]
    rintro ⟨η, μ, hη, hηA, hre, hηB⟩
    have hsplit : toℂ (A + B * K) = toℂ A + toℂ B * toℂ K := by
      ext i j
      simp [toℂ, Matrix.mul_apply]
    have hmem : μ ∈ spectrum ℂ (toℂ (A + B * K)) := by
      refine mem_spectrum_of_left_eigvec hη ?_
      rw [hsplit, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hηA, hηB, Matrix.zero_vecMul,
        add_zero]
    exact absurd (hK μ hmem) (not_lt.2 hre)

/-- Helper (no book label, l17:thm:dt): `rank 𝒞(A, B) = n` is controllability on every
horizon. -/
lemma rank_ctrb_eq_iff_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (ctrbMatrix A B).rank = n ↔ ∀ T, 0 < T → ControllableOn A B T :=
  ⟨fun h _T hT => (controllableOn_iff_rank_ctrb A B hT).2 h,
    fun h => (controllableOn_iff_rank_ctrb A B one_pos).1 (h 1 one_pos)⟩

/-- Helper (no book label, l17:def:deadbeat): over a field, a square matrix is nilpotent iff its
characteristic polynomial is `λⁿ`. -/
lemma isNilpotent_iff_charpoly_eq_X_pow {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) :
    IsNilpotent M ↔ M.charpoly = X ^ n := by
  constructor
  · intro h
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.1 this.eq_zero
  · intro h
    refine ⟨n, ?_⟩
    have := Matrix.aeval_self_charpoly M
    rwa [h, map_pow, aeval_X] at this

/-- `l17:thm:dt` (part: general) `(A, B)` is reachable, `rank 𝒞(A, B) = n`, iff for every monic
real `χ_d` of degree `n` there is `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. If `(A, B)` is
not reachable, the eigenvalues of the unreachable block are eigenvalues of `A + BK` for every `K`,
and `A + BK` can be made Schur iff those eigenvalues lie in the open unit disk.
DECISION: "the unreachable block" is `A₂₂` of the controllability decomposition for any admissible
basis `P` (approved `IsCtrbBasis`, discrete-time decomposition l15:thm:dt). -/
theorem dt_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((ctrbMatrix A B).rank = n ↔ ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
      ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ((ctrbMatrix A B).rank ≠ n → ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachSub A B)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      (∀ K : Matrix (Fin m) (Fin n) ℝ, spectrum ℂ (toℂ A₂₂) ⊆ spectrum ℂ (toℂ (A + B * K))) ∧
      ((∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K)) ↔
        ∀ μ ∈ spectrum ℂ (toℂ A₂₂), ‖μ‖ < 1)) := by
  refine ⟨(rank_ctrb_eq_iff_controllable A B).trans (eigenvalue_placement A B).2,
    fun _ P hP => ?_⟩
  intro r A₂₂
  have hPu := hP.1
  have hsub : ∀ K : Matrix (Fin m) (Fin n) ℝ,
      spectrum ℂ (toℂ A₂₂) ⊆ spectrum ℂ (toℂ (A + B * K)) := by
    intro K μ hμ
    have h := spectrum_feedback_ctrbBasis A B P hP rfl (K * P)
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one] at h
    rw [h]
    exact Or.inr hμ
  refine ⟨hsub, ⟨fun ⟨K, hK⟩ μ hμ => hK μ (hsub K hμ), fun h => ?_⟩⟩
  obtain ⟨-, hplace, -⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).2 P hP
  obtain ⟨Kh, -, hcp⟩ := hplace (fun _ => 0) (by simp [IsConjClosed])
  refine ⟨Kh * P⁻¹, fun μ hμ => ?_⟩
  rw [spectrum_feedback_ctrbBasis A B P hP rfl Kh] at hμ
  rcases hμ with hμ | hμ
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hcp] at hμ
    simp only [map_zero, sub_zero, Finset.prod_const, IsRoot, eval_pow, eval_X,
      pow_eq_zero_iff'] at hμ
    rw [hμ.1, norm_zero]
    exact one_pos
  · exact h μ hμ

/-- `l17:thm:dt` (part: single input) For a single input, `rank 𝒞(A, b) = n` and `χ_d` monic real
of degree `n`, the gain with `det(λI - A - bkᵀ) = χ_d(λ)` is unique and given by Ackermann's
formula `kᵀ = -e_nᵀ𝒞⁻¹χ_d(A)`.
DECISION: "unique and given by" is: a gain achieves `χ_d` iff it equals the formula. -/
theorem dt_placement_single (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hr : (ctrbMatrix A b).rank = n) (χd : ℝ[X]) (hm : χd.Monic) (hd : χd.natDegree = n) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ k : Matrix (Fin 1) (Fin n) ℝ, (A + b * k).charpoly = χd ↔
      k = -(p * Polynomial.aeval A χd) := by
  intro 𝒞 p k
  obtain ⟨-, hach, huniq⟩ := ackermann A b ((rank_ctrb_eq_iff_controllable A b).1 hr) χd hm hd
  exact ⟨huniq k, fun h => h ▸ hach⟩

/-- `l17:def:deadbeat` A state feedback `u = Kx` for `x(k + 1) = Ax(k) + Bu(k)` is deadbeat if
`A + BK` is nilpotent, i.e. if every eigenvalue of `A + BK` is zero.
DECISION: "deadbeat" is Mathlib's `IsNilpotent (A + B * K)` (no new definition); the "i.e." is
stated as an equivalence, eigenvalues over `ℂ`. -/
theorem isNilpotent_iff_spectrum_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsNilpotent (A + B * K) ↔ ∀ μ ∈ spectrum ℂ (toℂ (A + B * K)), μ = 0 := by
  set M := A + B * K
  rw [isNilpotent_iff_charpoly_eq_X_pow]
  have hmap : M.charpoly = X ^ n ↔ (toℂ M).charpoly = X ^ n := by
    rw [charpoly_toℂ_eq_map, ← Polynomial.map_X (algebraMap ℝ ℂ), ← Polynomial.map_pow]
    exact (Polynomial.map_injective _ (algebraMap ℝ ℂ).injective).eq_iff.symm
  rw [hmap]
  constructor
  · intro h μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h, IsRoot, eval_pow, eval_X] at hμ
    exact pow_eq_zero_iff'.1 hμ |>.1
  · intro h
    set p := (toℂ M).charpoly
    have hm : p.Monic := Matrix.charpoly_monic _
    have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
    have hdeg : p.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hroots : p.roots = Multiset.replicate n 0 := by
      rw [Multiset.eq_replicate]
      refine ⟨hcard.trans hdeg, fun μ hμ => h μ ?_⟩
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact (mem_roots hm.ne_zero).1 hμ
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard, hroots]
    simp

/-- `l17:pro:deadbeat` If `u = Kx` is deadbeat then `(A + BK)ⁿ = 0`, so the closed-loop state
satisfies `x(k) = 0` for every `k ≥ n` and every `x(0)`. If `(A, B)` is reachable, a deadbeat gain
exists.
DECISION: the closed-loop state is any sequence with `x(k + 1) = Ax(k) + B(Kx(k))`; reachable is
`rank 𝒞(A, B) = n` (l17:thm:dt). -/
theorem deadbeat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K) →
      (A + B * K) ^ n = 0 ∧
      ∀ x : ℕ → Fin n → ℝ, (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) →
        ∀ k, n ≤ k → x k = 0) ∧
    ((ctrbMatrix A B).rank = n → ∃ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K)) := by
  refine ⟨fun K hK => ?_, fun hr => ?_⟩
  · have hn : (A + B * K) ^ n = 0 := by
      have := Matrix.aeval_self_charpoly (A + B * K)
      rwa [(isNilpotent_iff_charpoly_eq_X_pow _).1 hK, map_pow, aeval_X] at this
    refine ⟨hn, fun x hx k hk => ?_⟩
    have hpow : ∀ j, x j = (A + B * K) ^ j *ᵥ x 0 := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_mulVec]
      | succ j ih =>
        rw [hx, ih, pow_succ', ← mulVec_mulVec, Matrix.add_mulVec, ← mulVec_mulVec]
    rw [hpow, ← Nat.add_sub_cancel' hk, pow_add, hn, Matrix.zero_mul, zero_mulVec]
  · obtain ⟨K, hK⟩ := (dt_placement A B).1.1 hr (X ^ n) (monic_X_pow n) (natDegree_X_pow n)
    exact ⟨K, (isNilpotent_iff_charpoly_eq_X_pow _).2 hK⟩

/-- `l17:pro:deadbeat` (part: single input) For a single input with `rank 𝒞(A, b) = n` the deadbeat
gain is unique and equals `kᵀ = -e_nᵀ𝒞⁻¹Aⁿ`. -/
theorem deadbeat_single (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hr : (ctrbMatrix A b).rank = n) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ k : Matrix (Fin 1) (Fin n) ℝ, IsNilpotent (A + b * k) ↔ k = -(p * A ^ n) := by
  intro 𝒞 p k
  rw [isNilpotent_iff_charpoly_eq_X_pow,
    dt_placement_single A b hr (X ^ n) (monic_X_pow n) (natDegree_X_pow n) k, map_pow, aeval_X]

end LinearSystems

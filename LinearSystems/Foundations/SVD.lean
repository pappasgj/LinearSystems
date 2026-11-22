/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.OperatorNorm
import LinearSystems.Foundations.MatrixExp

/-!
# SVD

The singular value decomposition, the induced 2-norm and the Frobenius norm.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 04 statements (`LinearSystemsBook/Ch04.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `rectDiag` (book l04:thm:svd; module `Foundations/SVD`): the `m × n` matrix
with `σ₁, …, σ_{min(m,n)}` on its diagonal and `0` elsewhere. -/
def rectDiag {m k : ℕ} (σ : Fin (min m k) → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j => if h : (i : ℕ) = j then σ ⟨i, lt_min i.2 (h ▸ j.2)⟩ else 0

/-- Dictionary entry `IsSVD` (book l04:thm:svd; module `Foundations/SVD`): `A = UΣVᵀ` is a
singular value decomposition: `U`, `V` orthogonal (`UᵀU = I`, `VᵀV = I`), `Σ = rectDiag σ` with `σ₁
≥ σ₂ ≥ … ≥ σ_{min(m,n)} ≥ 0`. -/
def IsSVD {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m k) → ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧ A = U * rectDiag σ * Vᵀ

/-- Dictionary entry `matNorm2` (book l04:def:matnorm; module `Foundations/SVD`): the induced
Euclidean norm `‖A‖₂ = sup_{x ≠ 0} ‖Ax‖₂ / ‖x‖₂`, Euclidean norms as dot products (a real
`⨆`; `0` when there is no `x ≠ 0`). -/
noncomputable def matNorm2 {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ⨆ x : {x : Fin k → ℝ // x ≠ 0},
    Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)

/-- Dictionary entry `frobNorm` (book l04:def:matnorm; module `Foundations/SVD`): the Frobenius
norm `‖A‖_F = (∑ᵢ ∑ⱼ a_{ij}²)^{1/2}`. -/
noncomputable def frobNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

/-- Helper (no book label, l04:thm:svd): the columns of `M * rectDiag σ`. -/
theorem mul_rectDiag_apply {k : ℕ} (M : Matrix (Fin p) (Fin m) ℝ)
    (σ : Fin (min m k) → ℝ) (a : Fin p) (j : Fin k) :
    (M * rectDiag σ) a j =
      if h : (j : ℕ) < min m k then M a ⟨j, (lt_min_iff.mp h).1⟩ * σ ⟨j, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, (lt_min_iff.mp h).1⟩]
    · simp [rectDiag]
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun h' => hb (Fin.ext h')
      simp [rectDiag, this]
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    have : (i : ℕ) ≠ j := fun h' => h (lt_min_iff.mpr ⟨h' ▸ i.2, j.2⟩)
    simp [rectDiag, this]

/-- Helper (no book label, l04:thm:svd): `rectDiag σ` acting on a vector. -/
theorem rectDiag_mulVec_apply {k : ℕ} (σ : Fin (min m k) → ℝ) (y : Fin k → ℝ) (i : Fin m) :
    (rectDiag σ *ᵥ y) i =
      if h : (i : ℕ) < min m k then σ ⟨i, h⟩ * y ⟨i, (lt_min_iff.mp h).2⟩ else 0 := by
  simp only [mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, (lt_min_iff.mp h).2⟩]
    · simp [rectDiag]
    · intro b _ hb
      have : (i : ℕ) ≠ b := fun h' => hb (Fin.ext h'.symm)
      simp [rectDiag, this]
    · simp
  · refine Finset.sum_eq_zero fun j _ => ?_
    have : (i : ℕ) ≠ j := fun h' => h (lt_min_iff.mpr ⟨i.2, h' ▸ j.2⟩)
    simp [rectDiag, this]

/-- Helper (no book label, l04:thm:svd): matrix consequences of an SVD `A = UΣVᵀ`. -/
theorem isSVD_matrix_identities {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {U : Matrix (Fin m) (Fin m)
    ℝ}
    {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ} (h : IsSVD A U σ V) :
    U * Uᵀ = 1 ∧ V * Vᵀ = 1 ∧ A * V = U * rectDiag σ ∧ Uᵀ * A = rectDiag σ * Vᵀ ∧
    Aᵀ * A = V * ((rectDiag σ)ᵀ * rectDiag σ) * Vᵀ := by
  obtain ⟨hU, hV, -, -, hA⟩ := h
  refine ⟨mul_eq_one_comm.mp hU, mul_eq_one_comm.mp hV, ?_, ?_, ?_⟩
  · rw [hA, Matrix.mul_assoc, hV, Matrix.mul_one]
  · rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  · rw [hA]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-- Helper (no book label, l04:pro:svdrank): `A vⱼ = σⱼ uⱼ` (`0` for `j ≥ min(m,n)`). -/
theorem mulVec_col_of_isSVD {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsSVD A U σ V) (j : Fin k) :
    A *ᵥ (fun r => V r j) = fun a =>
      if hj : (j : ℕ) < min m k then U a ⟨j, (lt_min_iff.mp hj).1⟩ * σ ⟨j, hj⟩ else 0 := by
  funext a
  rw [← mul_rectDiag_apply, ← (isSVD_matrix_identities h).2.2.1]
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- `l04:pro:svdrank` If `A = UΣVᵀ` is an SVD with `r` nonzero singular values, then `rank A = r`,
`ℛ(A) = span{u₁, …, u_r}` and `𝒩(A) = span{v_{r+1}, …, vₙ}`.
DECISION: "`r` nonzero singular values" is `r ≤ min(m,n)` and `σᵢ ≠ 0 ↔ i < r` (the nonzero
ones come first since `σ` is antitone). -/
theorem svd_rank {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V) (r : ℕ)
    (hrle : r ≤ min m n) (hr : ∀ i : Fin (min m n), ((i : ℕ) < r ↔ σ i ≠ 0)) :
    A.rank = r ∧
    LinearMap.range A.mulVecLin =
      Submodule.span ℝ ((fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r}) ∧
    LinearMap.ker A.mulVecLin =
      Submodule.span ℝ ((fun j r' => V r' j) '' {j : Fin n | r ≤ (j : ℕ)}) := by
  obtain ⟨hUU, hVV, -, hUA, -⟩ := isSVD_matrix_identities h
  have hσ0 : ∀ i : Fin (min m n), r ≤ (i : ℕ) → σ i = 0 := fun i hi => by
    by_contra h0
    have := (hr i).mpr h0
    omega
  have hrange : LinearMap.range A.mulVecLin =
      Submodule.span ℝ ((fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r}) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply]
      have hx : A *ᵥ x = U *ᵥ (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← h.2.2.2.2]
      rw [hx]
      set z := rectDiag σ *ᵥ (Vᵀ *ᵥ x)
      have hz : U *ᵥ z = ∑ i, z i • fun r' => U r' i := by
        ext a
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hz]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : (i : ℕ) < r
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have hzi : z i = 0 := by
          simp only [z, rectDiag_mulVec_apply]
          split_ifs with hk
          · rw [hσ0 _ (not_lt.mp hi), zero_mul]
          · rfl
        rw [hzi, zero_smul]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hik : (i : ℕ) < min m n := lt_of_lt_of_le hi hrle
      have hin : (i : ℕ) < n := (lt_min_iff.mp hik).2
      have hne := (hr ⟨i, hik⟩).mp hi
      refine ⟨(σ ⟨i, hik⟩)⁻¹ • fun r' => V r' ⟨i, hin⟩, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_smul, mulVec_col_of_isSVD h]
      funext a
      simp only [hik, dite_eq_left, Pi.smul_apply, smul_eq_mul]
      field_simp
  have hker : LinearMap.ker A.mulVecLin =
      Submodule.span ℝ ((fun j r' => V r' j) '' {j : Fin n | r ≤ (j : ℕ)}) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      set y := Vᵀ *ᵥ x
      have hy : rectDiag σ *ᵥ y = 0 := by
        have : Uᵀ *ᵥ (A *ᵥ x) = rectDiag σ *ᵥ y := by
          rw [mulVec_mulVec, hUA, ← mulVec_mulVec]
        rw [← this, hx, mulVec_zero]
      have hxy : x = ∑ j, y j • fun r' => V r' j := by
        have : x = V *ᵥ y := by rw [mulVec_mulVec, hVV, one_mulVec]
        conv_lhs => rw [this]
        ext a
        simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hxy]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : r ≤ (j : ℕ)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      · push Not at hj
        have hjk : (j : ℕ) < min m n := lt_of_lt_of_le hj hrle
        have hjm : (j : ℕ) < m := (lt_min_iff.mp hjk).1
        have h1 := congrFun hy ⟨j, hjm⟩
        rw [rectDiag_mulVec_apply, dite_eq_left hjk] at h1
        have hne := (hr ⟨j, hjk⟩).mp hj
        have hyj : y j = 0 := (mul_eq_zero.mp h1).resolve_left hne
        rw [hyj, zero_smul]
        exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        mulVec_col_of_isSVD h]
      funext a
      split_ifs with hjk
      · rw [hσ0 ⟨j, hjk⟩ hj, mul_zero]
        rfl
      · rfl
  refine ⟨?_, hrange, hker⟩
  have hrm : r ≤ m := hrle.trans (min_le_left m n)
  have himg : (fun i r' => U r' i) '' {i : Fin m | (i : ℕ) < r} =
      Set.range (U.col ∘ Fin.castLE hrm) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, i.2, rfl⟩
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr
    (Matrix.isUnit_det_of_left_inverse h.1)
  have hli : LinearIndependent ℝ U.col := linearIndependent_col_iff_isUnit.mpr hunit
  rw [Matrix.rank, hrange, himg, finrank_span_eq_card (hli.comp _ (Fin.castLE_injective hrm)),
    Fintype.card_fin]

/-- Helper (no book label, l04:thm:svd): a product over `Fin m` of a function that is `f` on the
first `k` indices and `c` afterwards. -/
theorem prod_dite_lt_eq_mul_pow {M : Type*} [CommMonoid M] {k m : ℕ} (hk : k ≤ m) (f : Fin k → M)
    (c : M) :
    ∏ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else c) = (∏ i, f i) * c ^ (m - k) := by
  let g : ℕ → M := fun j => if h : j < k then f ⟨j, h⟩ else c
  have h1 : ∏ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else c) =
      ∏ j ∈ Finset.range m, g j :=
    Fin.prod_univ_eq_prod_range g m
  have h2 : ∏ i, f i = ∏ j ∈ Finset.range k, g j := by
    rw [← Fin.prod_univ_eq_prod_range g k]
    exact Finset.prod_congr rfl fun i _ => by simp [g]
  rw [h1, h2, ← Finset.prod_range_mul_prod_Ico g hk]
  congr 1
  rw [Finset.prod_congr rfl (fun j hj => dite_eq_right (by simp at hj; omega)), Finset.prod_const,
    Nat.card_Ico]

/-- Helper (no book label, l04:thm:svd): `Σᵀ Σ` is diagonal with entries `σᵢ²` (then `0`). -/
theorem transpose_rectDiag_mul_rectDiag {k : ℕ} (σ : Fin (min m k) → ℝ) :
    (rectDiag σ)ᵀ * rectDiag σ =
      diagonal fun j : Fin k => if h : (j : ℕ) < min m k then σ ⟨j, h⟩ ^ 2 else 0 := by
  ext i j
  rw [mul_rectDiag_apply]
  by_cases h : (j : ℕ) < min m k
  · rw [dite_eq_left h]
    by_cases hij : i = j
    · subst hij
      have hm : (i : ℕ) < m := (lt_min_iff.mp h).1
      simp [rectDiag, sq, hm]
    · have : (j : ℕ) ≠ i := fun h' => hij (Fin.ext h'.symm)
      simp [rectDiag, hij, this]
  · rw [dite_eq_right h]
    by_cases hij : i = j
    · subst hij
      have hm : ¬ (i : ℕ) < m := fun hm => h (lt_min_iff.mpr ⟨hm, i.2⟩)
      simp [hm]
    · simp [hij]

/-- Helper (no book label, l04:thm:svd): `x ⬝ᵥ x ≥ 0`. -/
theorem dotProduct_self_nonneg_real {k : ℕ} (x : Fin k → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- Helper (no book label, l04:thm:svd): the characteristic polynomial of `AᵀA` from an SVD. -/
theorem charpoly_transpose_mul_self_of_isSVD {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsSVD A U σ V) :
    (Aᵀ * A).charpoly =
      Polynomial.X ^ (k - min m k) * ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
  rw [(isSVD_matrix_identities h).2.2.2.2, charpoly_mul_comm, ← Matrix.mul_assoc, h.2.1,
    Matrix.one_mul, transpose_rectDiag_mul_rectDiag, charpoly_diagonal]
  have hf : ∀ j : Fin k,
      (Polynomial.X - Polynomial.C (if h : (j : ℕ) < min m k then σ ⟨j, h⟩ ^ 2 else 0)) =
        if h : (j : ℕ) < min m k then Polynomial.X - Polynomial.C (σ ⟨j, h⟩ ^ 2)
        else Polynomial.X := by
    intro j
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun j _ => hf j), prod_dite_lt_eq_mul_pow (min_le_right m k)
    (fun i => Polynomial.X - Polynomial.C (σ i ^ 2)) Polynomial.X, mul_comm]

/-- Helper (no book label, l04:pro:svdrank): a nonnegative antitone sequence is nonzero exactly
on an initial segment. -/
theorem exists_lt_iff_ne_zero_of_antitone {k : ℕ} (σ : Fin k → ℝ) (hanti : Antitone σ)
    (hnn : ∀ i, 0 ≤ σ i) : ∃ r ≤ k, ∀ i : Fin k, ((i : ℕ) < r ↔ σ i ≠ 0) := by
  classical
  have hP : ∃ j, j = k ∨ ∃ h : j < k, σ ⟨j, h⟩ = 0 := ⟨k, Or.inl rfl⟩
  refine ⟨Nat.find hP, Nat.find_min' hP (Or.inl rfl), fun i => ⟨fun hi h0 => ?_, fun hi => ?_⟩⟩
  · exact Nat.find_min hP hi (Or.inr ⟨i.2, h0⟩)
  · by_contra hle
    push Not at hle
    rcases Nat.find_spec hP with heq | ⟨hlt, h0⟩
    · have := i.2
      omega
    · apply hi
      have := hanti (show (⟨Nat.find hP, hlt⟩ : Fin k) ≤ i from Fin.le_iff_val_le_val.mpr hle)
      exact le_antisymm (h0 ▸ this) (hnn i)

/-- Helper (no book label, l04:thm:svd): two nonnegative antitone sequences with the same
`∏ (X - σᵢ²)` coincide. -/
theorem eq_of_prod_X_sub_C_sq_eq_of_antitone {k : ℕ} (σ σ' : Fin k → ℝ) (ha : Antitone σ) (ha' :
    Antitone σ')
    (hn : ∀ i, 0 ≤ σ i) (hn' : ∀ i, 0 ≤ σ' i)
    (h : ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) =
      ∏ i, (Polynomial.X - Polynomial.C (σ' i ^ 2))) : σ = σ' := by
  have hsq : ∀ s : Fin k → ℝ, Antitone s → (∀ i, 0 ≤ s i) → Antitone fun i => s i ^ 2 :=
    fun s hs hs0 i j hij => pow_le_pow_left₀ (hs0 j) (hs hij) 2
  have hr : ∀ s : Fin k → ℝ,
      (∏ i, (Polynomial.X - Polynomial.C (s i))).roots = Multiset.map s Finset.univ.val := by
    intro s
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h1 : (∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2))).roots =
      Multiset.map (fun i => σ i ^ 2) Finset.univ.val := hr _
  have h2 : (∏ i, (Polynomial.X - Polynomial.C (σ' i ^ 2))).roots =
      Multiset.map (fun i => σ' i ^ 2) Finset.univ.val := hr _
  have hroots := congrArg Polynomial.roots h
  rw [h1, h2, Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hroots
  have hl := hroots.eq_of_sortedGE (hsq σ ha hn).sortedGE_ofFn (hsq σ' ha' hn').sortedGE_ofFn
  have hf := List.ofFn_injective hl
  funext i
  have := congrFun hf i
  exact (pow_left_inj₀ (hn i) (hn' i) two_ne_zero).mp this

/-- Helper (no book label, l04:thm:svd): `(Ax)ᵀ(Ay) = xᵀ(AᵀA)y`. -/
theorem mulVec_dotProduct_mulVec {k : ℕ} (A : Matrix (Fin p) (Fin k) ℝ) (x y : Fin k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
  rw [← mulVec_mulVec, dotProduct_mulVec x Aᵀ, vecMul_transpose]

/-- Helper (no book label, l04:thm:svd): the columns of the matrix of an orthonormal basis of
`ℝᵏ` are orthonormal (`MᵀM = I`). -/
theorem transpose_mul_self_of_orthonormalBasis {k : ℕ}
    (b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k))) :
    (Matrix.of fun r j => (b j).ofLp r)ᵀ * (Matrix.of fun r j => (b j).ofLp r) = 1 := by
  ext i j
  have := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  rw [Matrix.mul_apply, Matrix.one_apply, ← this]
  simp only [transpose_apply, of_apply, dotProduct]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- Helper (no book label, l04:thm:svd): every real matrix has an SVD. -/
theorem exists_isSVD {k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m k) → ℝ) (V : Matrix (Fin k) (Fin k) ℝ),
      IsSVD A U σ V := by
  have hH : (Aᵀ * A).IsHermitian := by
    have := Matrix.isHermitian_conjTranspose_mul_self A
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hT : (Aᵀ * A).toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn
  set lam := hT.eigenvalues hn
  have hanti : Antitone lam := hT.eigenvalues_antitone hn
  let v : Fin k → Fin k → ℝ := fun j => (b j).ofLp
  have hVV : (Matrix.of fun r j => v j r)ᵀ * (Matrix.of fun r j => v j r) = 1 :=
    transpose_mul_self_of_orthonormalBasis b
  have hv : ∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hVV i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this, dotProduct]
    rfl
  have heig : ∀ j, (Aᵀ * A) *ᵥ v j = lam j • v j := by
    intro j
    have := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn j)
    rw [WithLp.ofLp_smul] at this
    exact this
  have hAv : ∀ i j, (A *ᵥ v i) ⬝ᵥ (A *ᵥ v j) = if i = j then lam j else 0 := by
    intro i j
    rw [mulVec_dotProduct_mulVec, heig, dotProduct_smul, hv, smul_eq_mul]
    split_ifs <;> simp
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => by
    have := hAv j j
    rw [ite_eq_left rfl] at this
    rw [← this]
    exact dotProduct_self_nonneg_real _
  have hAv0 : ∀ j, lam j = 0 → A *ᵥ v j = 0 := fun j hj =>
    dotProduct_self_eq_zero.mp (by rw [hAv, ite_eq_left rfl, hj])
  have hlam_m : ∀ j : Fin k, 0 < lam j → (j : ℕ) < m := by
    intro j hj
    have hjk : (j : ℕ) + 1 ≤ k := j.2
    let w : Fin ((j : ℕ) + 1) → (Fin m → ℝ) := fun i => A *ᵥ v (Fin.castLE hjk i)
    have hw : LinearIndependent ℝ w := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congrArg (fun z => (A *ᵥ v (Fin.castLE hjk i)) ⬝ᵥ z) hg
      simp only [dotProduct_sum, dotProduct_smul, w, hAv, dotProduct_zero, smul_eq_mul] at h1
      rw [Finset.sum_eq_single i] at h1
      · have hpos : 0 < lam (Fin.castLE hjk i) :=
          lt_of_lt_of_le hj (hanti (Fin.le_iff_val_le_val.mpr (by simp; omega)))
        simp only at h1
        exact (mul_eq_zero.mp h1).resolve_right hpos.ne'
      · intro x _ hx
        have : Fin.castLE hjk i ≠ Fin.castLE hjk x := fun h' => hx (Fin.castLE_injective _ h').symm
        simp [this]
      · simp
    have := hw.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  have hkn : min m k ≤ k := min_le_right m k
  let σ : Fin (min m k) → ℝ := fun i => Real.sqrt (lam (Fin.castLE hkn i))
  let s : Set (Fin m) := {i | ∃ h : (i : ℕ) < k, 0 < lam ⟨i, h⟩}
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun i =>
    if h : (i : ℕ) < k then WithLp.toLp 2 ((Real.sqrt (lam ⟨i, h⟩))⁻¹ • (A *ᵥ v ⟨i, h⟩)) else 0
  have hu : Orthonormal ℝ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi, hpi⟩ ⟨j, hj, hpj⟩
    simp only [Set.domRestrict, u, dite_eq_left hi, dite_eq_left hj, EuclideanSpace.inner_toLp_toLp,
      star_trivial, smul_dotProduct, dotProduct_smul, hAv, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hs : 0 < Real.sqrt (lam ⟨i, hi⟩) := Real.sqrt_pos.mpr hpi
      have e := Real.mul_self_sqrt hpi.le
      simp only [↓reduceIte]
      field_simp
      linarith
    · have h1 : (⟨j, hj⟩ : Fin k) ≠ ⟨i, hi⟩ := fun h' => hij (Fin.ext (by simpa using h'.symm))
      have h2 : (⟨i, ⟨hi, hpi⟩⟩ : s) ≠ ⟨j, ⟨hj, hpj⟩⟩ := fun h' => hij (congrArg Subtype.val h')
      simp [h1, h2]
  obtain ⟨ub, hub⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r i => (ub i).ofLp r
  let V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j => v j r
  have hUU : Uᵀ * U = 1 := transpose_mul_self_of_orthonormalBasis ub
  refine ⟨U, σ, V, hUU, hVV, ?_, fun i => Real.sqrt_nonneg _, ?_⟩
  · intro i j hij
    exact Real.sqrt_le_sqrt (hanti (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)))
  have hAV : A * V = U * rectDiag σ := by
    ext a j
    rw [mul_rectDiag_apply]
    have hL : (A * V) a j = (A *ᵥ v j) a := by
      simp [Matrix.mul_apply, mulVec, dotProduct, V]
    rw [hL]
    rcases (hlam0 j).eq_or_lt with h0 | hpos
    · rw [hAv0 j h0.symm]
      split_ifs with hjk
      · have : σ ⟨j, hjk⟩ = 0 := by
          simp only [σ]
          rw [show Fin.castLE hkn ⟨j, hjk⟩ = j from rfl, ← h0, Real.sqrt_zero]
        rw [this, mul_zero]
        rfl
      · rfl
    · have hjm := hlam_m j hpos
      have hjk : (j : ℕ) < min m k := lt_min_iff.mpr ⟨hjm, j.2⟩
      rw [dite_eq_left hjk]
      have hmem : (⟨j, hjm⟩ : Fin m) ∈ s := ⟨j.2, hpos⟩
      have hU : U a ⟨j, hjm⟩ = (Real.sqrt (lam j))⁻¹ * (A *ᵥ v j) a := by
        simp only [U, of_apply, hub _ hmem, u, dite_eq_left j.2]
        rfl
      have hσ : σ ⟨j, hjk⟩ = Real.sqrt (lam j) := rfl
      rw [hU, hσ]
      have hs : 0 < Real.sqrt (lam j) := Real.sqrt_pos.mpr hpos
      field_simp
  have hVV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hVV
  calc A = A * V * Vᵀ := by rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    _ = U * rectDiag σ * Vᵀ := by rw [hAV]

/-- `l04:thm:svd` Every `A ∈ ℝ^{m×n}` of rank `r` has `A = UΣVᵀ` with `U`, `V` orthogonal,
`Σ = [Σ_r 0; 0 0]`, `σ₁ ≥ ⋯ ≥ σ_r > 0` (and `σ_{r+1} = ⋯ = σ_{min(m,n)} = 0`). The singular
values are uniquely determined by `A`: in every SVD, `σᵢ > 0` exactly for `i < r`, the
`σᵢ²` with `n - r` zeros are the eigenvalues of `AᵀA`
(`χ_{AᵀA} = X^{n - min(m,n)} ∏ᵢ (X - σᵢ²)`), and any two SVDs have the same `σ`.
DECISION: an SVD is `IsSVD` (`Σ = rectDiag σ`, `σ : Fin (min m n) → ℝ` antitone,
nonnegative); the `n - r` zeros are the `min(m,n) - r` zero `σᵢ` and the factor
`X^{n - min(m,n)}`. -/
theorem svd {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVD A U σ V ∧ ∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i)) ∧
    ∀ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ),
      IsSVD A U σ V →
      (∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i)) ∧
      (Aᵀ * A).charpoly =
        Polynomial.X ^ (n - min m n) * ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) ∧
      ∀ (U' : Matrix (Fin m) (Fin m) ℝ) (σ' : Fin (min m n) → ℝ)
        (V' : Matrix (Fin n) (Fin n) ℝ), IsSVD A U' σ' V' → σ' = σ := by
  have hgen : ∀ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m n) → ℝ)
      (V : Matrix (Fin n) (Fin n) ℝ), IsSVD A U σ V →
      ∀ i : Fin (min m n), ((i : ℕ) < A.rank ↔ 0 < σ i) := by
    intro U σ V h
    obtain ⟨r, hrle, hr⟩ := exists_lt_iff_ne_zero_of_antitone σ h.2.2.1 h.2.2.2.1
    rw [(svd_rank A U σ V h r hrle hr).1]
    intro i
    rw [hr i]
    exact ⟨fun h' => lt_of_le_of_ne (h.2.2.2.1 i) (Ne.symm h'), ne_of_gt⟩
  obtain ⟨U, σ, V, h⟩ := exists_isSVD A
  refine ⟨⟨U, σ, V, h, hgen U σ V h⟩, fun U σ V h =>
    ⟨hgen U σ V h, charpoly_transpose_mul_self_of_isSVD h, fun U' σ' V' h' => ?_⟩⟩
  have e := (charpoly_transpose_mul_self_of_isSVD h').symm.trans
      (charpoly_transpose_mul_self_of_isSVD h)
  have e2 := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) e
  exact eq_of_prod_X_sub_C_sq_eq_of_antitone σ' σ h'.2.2.1 h.2.2.1 h'.2.2.2.1 h.2.2.2.1 e2

/-- `l04:ex:svd` (part: general) For square `A` with an SVD, `|det A| = ∏ᵢ σᵢ`, since
`det U = ±1` and `det V = ±1` for orthogonal matrices. -/
theorem abs_det_eq_prod_sigma (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin (min n n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V) :
    |A.det| = ∏ i, σ i ∧ (U.det = 1 ∨ U.det = -1) ∧ (V.det = 1 ∨ V.det = -1) := by
  obtain ⟨hU, hV, -, hnn, hA⟩ := h
  have hdet : ∀ W : Matrix (Fin n) (Fin n) ℝ, Wᵀ * W = 1 → W.det = 1 ∨ W.det = -1 := by
    intro W hW
    have := congrArg Matrix.det hW
    rw [det_mul, det_transpose, det_one] at this
    exact mul_self_eq_one_iff.mp this
  refine ⟨?_, hdet U hU, hdet V hV⟩
  have hSig : (rectDiag σ).det = ∏ i, σ i := by
    have : rectDiag σ = diagonal fun i : Fin n => σ ⟨i, by simp⟩ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [rectDiag]
      · have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        simp [rectDiag, hij, this]
    rw [this, det_diagonal]
    exact Fintype.prod_equiv (finCongr (min_self n)).symm _ _ (fun i => rfl)
  have hp : 0 ≤ ∏ i, σ i := Finset.prod_nonneg fun i _ => hnn i
  rw [hA, det_mul, det_mul, det_transpose, hSig]
  rcases hdet U hU with h1 | h1 <;> rcases hdet V hV with h2 | h2 <;>
    simp [h1, h2, abs_of_nonneg hp]

/-- Helper (no book label, l04:thm:svd): a sum over `Fin m` of a function that is `f` on the
first `k` indices and `0` afterwards. -/
theorem sum_dite_lt_eq_sum {M : Type*} [AddCommMonoid M] {k m : ℕ} (hk : k ≤ m) (f : Fin k → M) :
    ∑ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else 0) = ∑ i, f i := by
  let g : ℕ → M := fun j => if h : j < k then f ⟨j, h⟩ else 0
  have h1 : ∑ i : Fin m, (if h : (i : ℕ) < k then f ⟨i, h⟩ else 0) =
      ∑ j ∈ Finset.range m, g j :=
    Fin.sum_univ_eq_sum_range g m
  have h2 : ∑ i, f i = ∑ j ∈ Finset.range k, g j := by
    rw [← Fin.sum_univ_eq_sum_range g k]
    exact Finset.sum_congr rfl fun i _ => by simp [g]
  rw [h1, h2, ← Finset.sum_range_add_sum_Ico g hk]
  have h3 : ∑ j ∈ Finset.Ico k m, g j = 0 :=
    Finset.sum_eq_zero fun j hj => dite_eq_right (by simp at hj; omega)
  rw [h3, add_zero]

/-- Helper (no book label, l04:thm:svd): entries of `UΣVᵀ`. -/
theorem mul_rectDiag_mul_transpose_apply {k : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin (min m k) →
    ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) (a : Fin m) (b : Fin k) :
    (U * rectDiag σ * Vᵀ) a b = ∑ l : Fin (min m k),
      σ l * U a ⟨l, (lt_min_iff.mp l.2).1⟩ * V b ⟨l, (lt_min_iff.mp l.2).2⟩ := by
  rw [Matrix.mul_apply, ← sum_dite_lt_eq_sum (M := ℝ) (m := k) (min_le_right m k)
    (fun l => σ l * U a ⟨l, (lt_min_iff.mp l.2).1⟩ * V b ⟨l, (lt_min_iff.mp l.2).2⟩)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_rectDiag_apply, transpose_apply]
  split_ifs
  · ring
  · simp

/-- `l04:ex:svdrank1` (part: general) A rank-one matrix is an outer product, exhibited by its SVD:
`A = σ₁u₁v₁ᵀ`. -/
theorem rank_one_svd {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V)
    (hr : A.rank = 1) (h0 : 0 < min m n) :
    A = σ ⟨0, h0⟩ • vecMulVec (fun r => U r ⟨0, (lt_min_iff.mp h0).1⟩)
      (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) := by
  obtain ⟨r, hrle, hr'⟩ := exists_lt_iff_ne_zero_of_antitone σ h.2.2.1 h.2.2.2.1
  have hr1 : r = 1 := by rw [← (svd_rank A U σ V h r hrle hr').1, hr]
  subst hr1
  have hσ : ∀ i : Fin (min m n), i ≠ ⟨0, h0⟩ → σ i = 0 := by
    intro i hi
    by_contra hne
    have := (hr' i).mpr hne
    exact hi (Fin.ext (by simp; omega))
  conv_lhs => rw [h.2.2.2.2]
  ext a b
  rw [mul_rectDiag_mul_transpose_apply, Finset.sum_eq_single ⟨0, h0⟩]
  · simp [vecMulVec_apply]
    ring
  · intro l _ hl
    rw [hσ l hl]
    ring
  · simp

/-- `l04:def:matnorm` `‖A‖₂ = sup_{x ≠ 0} ‖Ax‖₂/‖x‖₂ = sup_{‖x‖₂ = 1} ‖Ax‖₂` and
`‖A‖_F = (∑ᵢ ∑ⱼ aᵢⱼ²)^{1/2}`.
DECISION: `matNorm2`, `frobNorm`; Euclidean norms as dot products (real `⨆`). -/
theorem matnorm_spec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matNorm2 A = (⨆ x : {x : Fin n → ℝ // x ≠ 0},
      Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) ∧
    matNorm2 A = (⨆ x : {x : Fin n → ℝ // x ⬝ᵥ x = 1}, Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1))) ∧
    frobNorm A = Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  refine ⟨rfl, ?_, rfl⟩
  unfold matNorm2
  change sSup (Set.range _) = sSup (Set.range _)
  congr 1
  ext t
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpos : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (dotProduct_self_nonneg_real x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hs : 0 < Real.sqrt (x ⬝ᵥ x) := Real.sqrt_pos.mpr hpos
    have hsq := Real.sq_sqrt hpos.le
    refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹ • x, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp
      linarith
    · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
      field_simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · rintro rfl
      simp at hx
    · rw [hx, Real.sqrt_one, div_one]

/-- Helper (no book label, l04:pro:svdnorms): `‖Ax‖₂² ≤ σ₁² ‖x‖₂²` for an SVD. -/
theorem mulVec_dotProduct_self_le_of_isSVD {k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {σ : Fin (min m k) → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}
    (h : IsSVD A U σ V) (h0 : 0 < min m k) (x : Fin k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ σ ⟨0, h0⟩ ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨-, hVV, -, -, -⟩ := isSVD_matrix_identities h
  have hx : A *ᵥ x = U *ᵥ (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← h.2.2.2.2]
  have h1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) =
      (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) ⬝ᵥ (rectDiag σ *ᵥ (Vᵀ *ᵥ x)) := by
    rw [hx, mulVec_dotProduct_mulVec, h.1, one_mulVec]
  have h2 : (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [mulVec_dotProduct_mulVec, transpose_transpose, hVV, one_mulVec]
  let y := Vᵀ *ᵥ x
  let f : Fin (min m k) → ℝ := fun l => y ⟨l, (lt_min_iff.mp l.2).2⟩ ^ 2
  have h3 : (rectDiag σ *ᵥ y) ⬝ᵥ (rectDiag σ *ᵥ y) ≤ σ ⟨0, h0⟩ ^ 2 * ∑ l, f l := by
    rw [← sum_dite_lt_eq_sum (m := m) (min_le_left m k) f, Finset.mul_sum, dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [rectDiag_mulVec_apply]
    split_ifs with hi
    · have hle : σ ⟨i, hi⟩ ≤ σ ⟨0, h0⟩ :=
        h.2.2.1 (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
      have hnn := h.2.2.2.1 ⟨i, hi⟩
      have hsq : σ ⟨i, hi⟩ ^ 2 ≤ σ ⟨0, h0⟩ ^ 2 := pow_le_pow_left₀ hnn hle 2
      simp only [f]
      nlinarith [sq_nonneg (y ⟨i, (lt_min_iff.mp hi).2⟩)]
    · simp
  have h4 : ∑ l, f l ≤ y ⬝ᵥ y := by
    rw [← sum_dite_lt_eq_sum (m := k) (min_le_right m k) f, dotProduct]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simp [f, sq]
    · exact mul_self_nonneg _
  rw [h1, ← h2]
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))

/-- `l04:pro:svdnorms` For every `A` with SVD `UΣVᵀ`: `‖A‖₂ = σ₁`, `‖A‖_F = (∑_{i ≤ r} σᵢ²)^{1/2}`,
and the supremum defining `‖A‖₂` is attained at `x = v₁`.
DECISION: stated for any SVD (the singular values do not depend on it, `svd`); `min(m,n) ≥ 1`
so that `σ₁` and `v₁` exist (singular values `σ₁, …, σ_{min(m,n)}` per `l04:thm:svd`). -/
theorem svd_norms {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V)
    (h0 : 0 < min m n) :
    matNorm2 A = σ ⟨0, h0⟩ ∧
    frobNorm A = Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) => (i : ℕ) < A.rank),
      σ i ^ 2) ∧
    (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ≠ 0 ∧
    Real.sqrt ((A *ᵥ fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ⬝ᵥ
        (A *ᵥ fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) /
      Real.sqrt ((fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) ⬝ᵥ
        (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) = matNorm2 A := by
  have hmn := lt_min_iff.mp h0
  have hnn0 := h.2.2.2.1 ⟨0, h0⟩
  have hv0 : (fun r => V r ⟨0, hmn.2⟩) ⬝ᵥ (fun r => V r ⟨0, hmn.2⟩) = 1 := by
    have := congrFun (congrFun h.2.1 ⟨0, hmn.2⟩) ⟨0, hmn.2⟩
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this, dotProduct]
    rfl
  have hu0 : (fun r => U r ⟨0, hmn.1⟩) ⬝ᵥ (fun r => U r ⟨0, hmn.1⟩) = 1 := by
    have := congrFun (congrFun h.1 ⟨0, hmn.1⟩) ⟨0, hmn.1⟩
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this, dotProduct]
    rfl
  have hv0ne : (fun r => V r ⟨0, hmn.2⟩) ≠ 0 := by
    intro h'
    rw [h', zero_dotProduct] at hv0
    exact zero_ne_one hv0
  have hAv0 : A *ᵥ (fun r => V r ⟨0, hmn.2⟩) = σ ⟨0, h0⟩ • fun r => U r ⟨0, hmn.1⟩ := by
    rw [mulVec_col_of_isSVD h]
    funext a
    simp [h0, mul_comm]
  have hratio : Real.sqrt ((A *ᵥ fun r => V r ⟨0, hmn.2⟩) ⬝ᵥ (A *ᵥ fun r => V r ⟨0, hmn.2⟩)) /
      Real.sqrt ((fun r => V r ⟨0, hmn.2⟩) ⬝ᵥ (fun r => V r ⟨0, hmn.2⟩)) = σ ⟨0, h0⟩ := by
    rw [hAv0, hv0, smul_dotProduct, dotProduct_smul, hu0, Real.sqrt_one, div_one, smul_eq_mul,
      smul_eq_mul, mul_one, Real.sqrt_mul_self hnn0]
  have hnorm : matNorm2 A = σ ⟨0, h0⟩ := by
    unfold matNorm2
    have hle : ∀ x : {x : Fin n → ℝ // x ≠ 0},
        Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1) ≤ σ ⟨0, h0⟩ := by
      rintro ⟨x, hx⟩
      have hpos : 0 < x ⬝ᵥ x :=
        lt_of_le_of_ne (dotProduct_self_nonneg_real x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
      calc Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ Real.sqrt (σ ⟨0, h0⟩ ^ 2 * (x ⬝ᵥ x)) :=
            Real.sqrt_le_sqrt (mulVec_dotProduct_self_le_of_isSVD h h0 x)
        _ = σ ⟨0, h0⟩ * Real.sqrt (x ⬝ᵥ x) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn0]
    have : Nonempty {x : Fin n → ℝ // x ≠ 0} := ⟨⟨_, hv0ne⟩⟩
    refine le_antisymm (ciSup_le hle) ?_
    calc σ ⟨0, h0⟩ = _ := hratio.symm
      _ ≤ _ := le_ciSup (f := fun x : {x : Fin n → ℝ // x ≠ 0} =>
          Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1))
          ⟨σ ⟨0, h0⟩, Set.forall_mem_range.mpr hle⟩ ⟨_, hv0ne⟩
  refine ⟨hnorm, ?_, hv0ne, by rw [hratio, hnorm]⟩
  have hfrob : ∑ i, ∑ j, A i j ^ 2 = ∑ i, σ i ^ 2 := by
    have e1 : ∑ i, ∑ j, A i j ^ 2 = (Aᵀ * A).trace := by
      rw [Matrix.trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mul_apply, sq]
    rw [e1, (isSVD_matrix_identities h).2.2.2.2, trace_mul_comm, ← Matrix.mul_assoc, h.2.1,
      Matrix.one_mul, transpose_rectDiag_mul_rectDiag, trace_diagonal,
      sum_dite_lt_eq_sum (min_le_right m n) (fun l => σ l ^ 2)]
  unfold frobNorm
  rw [hfrob]
  congr 1
  symm
  apply Finset.sum_filter_of_ne
  intro i _ hne
  exact ((svd A).2 U σ V h).1 i |>.mpr
    (lt_of_le_of_ne (h.2.2.2.1 i) (Ne.symm fun h' => hne (by rw [h']; ring)))

/-- Helper (no book label, l10:lem:growth): `e^{tM}v` grows at most like `p(t)e^{αt}`, `p` a
polynomial with nonnegative coefficients and degree `< n`, when every eigenvalue of `M` has
real part `≤ α`. -/
lemma norm_exp_smul_mulVec_le_poly (M : Matrix (Fin n) (Fin n) ℂ) (α : ℝ)
    (hα : ∀ μ ∈ spectrum ℂ M, μ.re ≤ α) (v : Fin n → ℂ) :
    ∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ p.eval t * Real.exp (α * t) := by
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := fun v => ∃ p : Polynomial ℝ,
    (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖ ≤ p.eval t * Real.exp (α * t))
    hv ?_ ?_ ?_
  · intro μ w hw
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun,
      Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_sub_smul_apply] at hw
    by_cases hw0 : w = 0
    · exact ⟨0, fun k => by simp, by simp, fun t _ => by simp [hw0]⟩
    have hspec : μ ∈ spectrum ℂ M := by
      by_contra hμ
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      have hu : IsUnit ((M - μ • 1) ^ n) := by
        have : M - μ • 1 = -(μ • 1 - M) := by abel
        rw [this]; exact hμ.neg.pow n
      obtain ⟨u, hu⟩ := hu
      apply hw0
      calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by rw [Units.inv_mul, one_mulVec]
        _ = 0 := by rw [← mulVec_mulVec, hu, hw, mulVec_zero]
    set N := M - μ • (1 : Matrix (Fin n) (Fin n) ℂ)
    refine ⟨∑ i ∈ Finset.range n, Polynomial.C (‖N ^ i *ᵥ w‖ / i.factorial) * Polynomial.X ^ i,
      fun k => ?_, ?_, fun t ht => ?_⟩
    · rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> positivity
    · rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · subst h; simp only [Finset.mem_range] at hi; omega
      · rfl
    · rw [exp_smul_mulVec_of_pow_mulVec_eq_zero M μ n w hw, norm_smul, Complex.norm_exp]
      have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
      rw [hre, Polynomial.eval_finsetSum, mul_comm _ (Real.exp (α * t))]
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hα μ hspec]))
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
        (Real.exp_pos _).le
      rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg ht]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      apply le_of_eq; ring
  · exact ⟨0, fun k => by simp, by simp, fun t _ => by simp⟩
  · rintro x y ⟨p, hp0, hpd, hp⟩ ⟨q, hq0, hqd, hq⟩
    refine ⟨p + q, fun k => by rw [Polynomial.coeff_add]; exact add_nonneg (hp0 k) (hq0 k),
      (Polynomial.degree_add_le _ _).trans_lt (max_lt hpd hqd), fun t ht => ?_⟩
    rw [mulVec_add, Polynomial.eval_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hp t ht) (hq t ht))


/-- Helper (no book label, l10:lem:growth): a polynomial with nonnegative coefficients is
nonnegative on `[0, ∞)`. -/
lemma eval_nonneg_of_coeff_nonneg (p : Polynomial ℝ) (hp : ∀ k, 0 ≤ p.coeff k) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ p.eval t := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg ht i)

/-- Helper (no book label, l10:lem:growth): `p(t)e^{αt} ≤ Me^{βt}` on `[0, ∞)` for `β > α` and
`p` with nonnegative coefficients. -/
lemma exists_eval_mul_exp_le (p : Polynomial ℝ) (hp : ∀ k, 0 ≤ p.coeff k) (α β : ℝ)
    (h : α < β) : ∃ M : ℝ, ∀ t, 0 ≤ t → p.eval t * Real.exp (α * t) ≤ M * Real.exp (β * t) := by
  set ε := β - α
  have hε : 0 < ε := sub_pos.2 h
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (i.factorial / ε ^ i),
    fun t ht => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  have hβ : Real.exp (β * t) = Real.exp (ε * t) * Real.exp (α * t) := by
    rw [← Real.exp_add]; congr 1; simp only [ε]; ring
  rw [hβ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hp i)
  have hfac := Real.pow_div_factorial_le_exp (x := ε * t) (mul_nonneg hε.le ht) i
  have hpos : 0 < ε ^ i := pow_pos hε i
  have hf : (0 : ℝ) < i.factorial := by positivity
  rw [mul_pow, div_le_iff₀ hf] at hfac
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  linarith

/-- Helper (no book label, l10:lem:growth): `‖M‖₂ ≤ nc` when every entry has `|mᵢⱼ| ≤ c`. -/
lemma matNorm2_le_of_abs_apply_le (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c) : matNorm2 M ≤ n * c := by
  refine Real.iSup_le (fun x => ?_) (by positivity)
  have hx : 0 < x.1 ⬝ᵥ x.1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 x.2
    exact lt_of_lt_of_le (mul_self_pos.2 hj)
      (Finset.single_le_sum (f := fun j => x.1 j * x.1 j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ j))
  have hs : ∑ i, ∑ j, M i j ^ 2 ≤ (n * c) ^ 2 := by
    calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ _i : Fin n, ∑ _j : Fin n, c ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = (n * c) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcs : (M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1) ≤ (∑ i, ∑ j, M i j ^ 2) * (x.1 ⬝ᵥ x.1) := by
    simp only [dotProduct, mulVec, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) x.1
    simpa [sq, Finset.sum_mul] using h
  rw [div_le_iff₀ (Real.sqrt_pos.2 hx)]
  calc Real.sqrt ((M *ᵥ x.1) ⬝ᵥ (M *ᵥ x.1))
      ≤ Real.sqrt ((∑ i, ∑ j, M i j ^ 2) * (x.1 ⬝ᵥ x.1)) :=
        Real.sqrt_le_sqrt hcs
    _ ≤ Real.sqrt ((n * c) ^ 2 * (x.1 ⬝ᵥ x.1)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs hx.le)
    _ = n * c * Real.sqrt (x.1 ⬝ᵥ x.1) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- `l10:lem:growth` Let `A ∈ ℝⁿˣⁿ` and `α = maxᵢ Re λᵢ` over its distinct eigenvalues. There is a
polynomial `p` with nonnegative coefficients and degree less than `n` such that
`‖e^{At}‖₂ ≤ p(t)e^{αt}` for all `t ≥ 0`. In particular, for every `β > α` there is `M_β` with
`‖e^{At}‖₂ ≤ M_β e^{βt}` for all `t ≥ 0`.
DECISION: `α` is the greatest real part over `spectrum ℂ (toℂ A)` (`IsGreatest`; the book's `n ≥ 1`
makes it exist); "degree less than `n`" is `p.degree < n` (the zero polynomial allowed). -/
theorem matNorm2_expm_le_poly_mul_exp (A : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (hα : IsGreatest ((fun lam : ℂ => lam.re) '' spectrum ℂ (toℂ A)) α) :
    (∃ p : Polynomial ℝ, (∀ k, 0 ≤ p.coeff k) ∧ p.degree < n ∧
      ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ p.eval t * Real.exp (α * t)) ∧
    ∀ β : ℝ, α < β → ∃ M : ℝ, ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ M * Real.exp (β * t) := by
  have hα' : ∀ μ ∈ spectrum ℂ (toℂ A), μ.re ≤ α := fun μ hμ => hα.2 ⟨μ, hμ, rfl⟩
  choose p hp0 hpd hp using fun j : Fin n =>
    norm_exp_smul_mulVec_le_poly (toℂ A) α hα' (Pi.single j 1)
  set q := Polynomial.C (n : ℝ) * ∑ j, p j
  have hs0 : ∀ k, 0 ≤ (∑ j, p j).coeff k := fun k => by
    rw [Polynomial.finsetSum_coeff]; exact Finset.sum_nonneg fun j _ => hp0 j k
  have hq0 : ∀ k, 0 ≤ q.coeff k := fun k => by
    rw [Polynomial.coeff_C_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hs0 k)
  have hqd : q.degree < n := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun j _ =>
      (Polynomial.degree_lt_iff_coeff_zero _ _).1 (hpd j) m hm, mul_zero]
  have hbound : ∀ t, 0 ≤ t → matNorm2 (expm A t) ≤ q.eval t * Real.exp (α * t) := by
    intro t ht
    have hc : 0 ≤ (∑ j, p j).eval t * Real.exp (α * t) :=
      mul_nonneg (eval_nonneg_of_coeff_nonneg _ hs0 ht) (Real.exp_pos _).le
    have hent : ∀ i j, |expm A t i j| ≤ (∑ j, p j).eval t * Real.exp (α * t) := by
      intro i j
      have h1 : |expm A t i j| = ‖(NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ Pi.single j 1) i‖ := by
        rw [← toℂ_expm]
        simp [toℂ, mulVec, dotProduct, Pi.single_apply]
      rw [h1]
      refine (norm_le_pi_norm _ i).trans ((hp j t ht).trans ?_)
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      exact Finset.single_le_sum (f := fun j => (p j).eval t * Real.exp (α * t))
        (fun k _ => mul_nonneg (eval_nonneg_of_coeff_nonneg _ (hp0 k) ht) (Real.exp_pos _).le)
        (Finset.mem_univ j)
    refine (matNorm2_le_of_abs_apply_le _ _ hc hent).trans (le_of_eq ?_)
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  refine ⟨⟨q, hq0, hqd, hbound⟩, fun β hβ => ?_⟩
  obtain ⟨M, hM⟩ := exists_eval_mul_exp_le q hq0 α β hβ
  exact ⟨M, fun t ht => (hbound t ht).trans (hM t ht)⟩

/-! ### Bridge: `matNorm2` is the induced Euclidean norm (l02:def:opnorm, l04:def:matnorm) -/

/-- Library lemma (bridge, l04:def:matnorm): `‖Ax‖₂² ≤ (∑ᵢⱼ aᵢⱼ²)‖x‖₂²` (Cauchy–Schwarz on each
row), so the ratios in `matNorm2` are bounded. -/
theorem mulVec_dotProduct_self_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (x : Fin k → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ (∑ i, ∑ j, A i j ^ 2) * (x ⬝ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x
  simpa [sq, Finset.sum_mul] using h

/-- Library lemma (bridge, l04:def:matnorm): the ratios `‖Ax‖₂/‖x‖₂` defining `matNorm2` are
bounded above. -/
theorem bddAbove_matNorm2_ratio {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    BddAbove (Set.range fun x : {x : Fin k → ℝ // x ≠ 0} =>
      Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) := by
  refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), Set.forall_mem_range.2 fun x => ?_⟩
  have hx : 0 < x.1 ⬝ᵥ x.1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 x.2
    exact lt_of_lt_of_le (mul_self_pos.2 hj)
      (Finset.single_le_sum (f := fun j => x.1 j * x.1 j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ j))
  rw [div_le_iff₀ (Real.sqrt_pos.2 hx), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (mulVec_dotProduct_self_le A x.1)

/-- Library lemma (bridge between l02:def:opnorm and l04:def:matnorm): `‖A‖₂` (`matNorm2`) is the
induced operator norm (`inducedOpNorm`) of `x ↦ Ax` with the Euclidean norm `‖v‖₂ = √(vᵀv)` on
both sides; `inducedOpNorm` is valued in `[0, ∞]`, and the norm is finite. -/
theorem ofReal_matNorm2_eq_inducedOpNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    ENNReal.ofReal (matNorm2 A) =
      inducedOpNorm (fun x : Fin k → ℝ => Real.sqrt (x ⬝ᵥ x))
        (fun y : Fin m → ℝ => Real.sqrt (y ⬝ᵥ y)) (fun x => A *ᵥ x) := by
  have hbdd := bddAbove_matNorm2_ratio A
  have hle : inducedOpNorm (fun x : Fin k → ℝ => Real.sqrt (x ⬝ᵥ x))
      (fun y : Fin m → ℝ => Real.sqrt (y ⬝ᵥ y)) (fun x => A *ᵥ x) ≤
      ENNReal.ofReal (matNorm2 A) :=
    iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (le_ciSup hbdd ⟨x, hx⟩)
  refine le_antisymm ?_ hle
  rcases isEmpty_or_nonempty {x : Fin k → ℝ // x ≠ 0} with he | hne
  · simp [matNorm2]
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  refine ciSup_le fun x => ?_
  have hr : 0 ≤ Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1) := by positivity
  rw [← ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono hfin (le_iSup₂ (f := fun (x : Fin k → ℝ) (_ : x ≠ 0) =>
    ENNReal.ofReal (Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) / Real.sqrt (x ⬝ᵥ x))) x.1 x.2)

/-- Library lemma (bridge between l02:def:opnorm and l04:def:matnorm): the induced Euclidean
operator norm of `x ↦ Ax` is finite (`IsBounded`) and its real value is `matNorm2 A`. -/
theorem matNorm2_eq_toReal_inducedOpNorm {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    IsBounded (fun x : Fin k → ℝ => Real.sqrt (x ⬝ᵥ x))
        (fun y : Fin m → ℝ => Real.sqrt (y ⬝ᵥ y)) (fun x => A *ᵥ x) ∧
      matNorm2 A = (inducedOpNorm (fun x : Fin k → ℝ => Real.sqrt (x ⬝ᵥ x))
        (fun y : Fin m → ℝ => Real.sqrt (y ⬝ᵥ y)) (fun x => A *ᵥ x)).toReal := by
  rw [IsBounded, ← ofReal_matNorm2_eq_inducedOpNorm]
  refine ⟨ENNReal.ofReal_lt_top, (ENNReal.toReal_ofReal ?_).symm⟩
  exact Real.iSup_nonneg fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end LinearSystems

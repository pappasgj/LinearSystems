/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Matrix facts: ranks, kernels, block and permutation bookkeeping

Small matrix facts used throughout: ranks, kernels, block and permutation bookkeeping.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`, `Ch14.lean`, `Ch15.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `condNum` (book l15:ex:vandermonde): the ratio `σ_max / σ_min` of the
largest to
the smallest singular value of a square real matrix, the singular values being the square roots
of the eigenvalues of `MᵀM`. Junk value `0` when `M` is singular (division by `0`). -/
noncomputable def condNum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  Real.sqrt ((⨆ i, (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i) /
    (⨅ i, (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues i))

/-- Helper (no book label): a real matrix with `n` rows has rank `n` iff it is onto. -/
lemma rank_eq_iff_surj {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι ℝ) :
    M.rank = n ↔ ∀ y, ∃ v, M *ᵥ v = y := by
  rw [Matrix.rank]
  constructor
  · intro h y
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa using h)
    obtain ⟨v, hv⟩ := (LinearMap.range_eq_top.mp htop) y
    exact ⟨v, hv⟩
  · intro h
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr fun y => by obtain ⟨v, hv⟩ := h y; exact ⟨v, hv⟩
    rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Helper (Cayley–Hamilton): every power of `A` is a combination of `A^0, …, A^{n-1}`. -/
lemma pow_eq_sum_range (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ c : ℕ → ℝ, A ^ k = ∑ i ∈ Finset.range n, c i • A ^ i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨(Polynomial.X ^ k %ₘ A.charpoly).coeff, ?_⟩
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range']
  have hne : A.charpoly ≠ 1 := by
    intro h
    have := A.charpoly_natDegree_eq_dim
    rw [h, Polynomial.natDegree_one, Fintype.card_fin] at this
    omega
  calc _ < A.charpoly.natDegree :=
        Polynomial.natDegree_modByMonic_lt _ A.charpoly_monic hne
    _ = n := by simp

/-- Helper (no book label): a matrix with `n` rows over a field has rank `n` iff its
left kernel is trivial. -/
lemma rank_eq_iff_vecMul {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (M : Matrix (Fin n) ι K) : M.rank = n ↔ ∀ η : Fin n → K, η ᵥ* M = 0 → η = 0 := by
  rw [← rank_transpose, Matrix.rank]
  have hrn := LinearMap.finrank_range_add_finrank_ker (Mᵀ.mulVecLin)
  rw [Module.finrank_fin_fun] at hrn
  constructor
  · intro h η hη
    have hk : Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
    rw [Submodule.finrank_eq_zero] at hk
    have hmem : η ∈ LinearMap.ker Mᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]; exact hη
    rw [hk] at hmem
    simpa using hmem
  · intro h
    have : LinearMap.ker Mᵀ.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr fun η hη =>
      h η (by rwa [mulVecLin_apply, mulVec_transpose] at hη)
    rw [this, finrank_bot] at hrn
    omega

/-- Helper (no book label): two real matrices with `n` rows have the same column space if
their transposes have the same kernel (via `ℛ(M) = 𝒩(Mᵀ)ᗮ` in Euclidean space). -/
lemma range_mulVecLin_eq_of_ker {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix (Fin n) ι ℝ) (N : Matrix (Fin n) κ ℝ)
    (h : ∀ x, Mᵀ *ᵥ x = 0 ↔ Nᵀ *ᵥ x = 0) :
    LinearMap.range M.mulVecLin = LinearMap.range N.mulVecLin := by
  classical
  have key : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'] (P : Matrix (Fin n) ι' ℝ),
      LinearMap.range (toEuclideanLin P) = (LinearMap.ker (toEuclideanLin Pᴴ))ᗮ := by
    intro ι' _ _ P
    rw [toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.orthogonal_range,
      Submodule.orthogonal_orthogonal]
  have hk : LinearMap.ker (toEuclideanLin Mᴴ) = LinearMap.ker (toEuclideanLin Nᴴ) := by
    ext x
    simp only [LinearMap.mem_ker, toLpLin_apply, conjTranspose_eq_transpose_of_trivial,
      WithLp.toLp_eq_zero]
    exact h _
  have hr : LinearMap.range (toEuclideanLin M) = LinearMap.range (toEuclideanLin N) := by
    rw [key, key, hk]
  have transfer : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'] (P : Matrix (Fin n) ι' ℝ) y,
      y ∈ LinearMap.range P.mulVecLin ↔ WithLp.toLp 2 y ∈ LinearMap.range (toEuclideanLin P) := by
    intro ι' _ _ P y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨WithLp.toLp 2 v, rfl⟩
    · rintro ⟨v, hv⟩
      refine ⟨WithLp.ofLp v, ?_⟩
      have := congrArg WithLp.ofLp hv
      simpa [toLpLin_apply] using this
  ext y
  rw [transfer, hr, ← transfer]

/-- Helper (abs_mul_apply_le). -/
lemma abs_mul_apply_le {k l p : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) (Y : Matrix (Fin l) (Fin p) ℝ)
    {a b : ℝ} (hX : ∀ i j, |X i j| ≤ a) (hY : ∀ i j, |Y i j| ≤ b) (i : Fin k) (j : Fin p) :
    |(X * Y) i j| ≤ l * (a * b) := by
  rw [Matrix.mul_apply]
  calc |∑ r, X i r * Y r j| ≤ ∑ r, |X i r * Y r j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin l, a * b := Finset.sum_le_sum fun r _ => by
        rw [abs_mul]
        exact mul_le_mul (hX i r) (hY r j) (abs_nonneg _) ((abs_nonneg _).trans (hX i r))
    _ = l * (a * b) := by simp

/-- Helper: `rank M = n` for a matrix with `n` rows iff its range is everything. -/
lemma rank_eq_iff_range_eq_top {ι : Type} [Fintype ι] (M : Matrix (Fin n) ι ℝ) :
    M.rank = n ↔ LinearMap.range M.mulVecLin = ⊤ := by
  rw [rank_eq_iff_surj, LinearMap.range_eq_top]
  rfl

/-- Helper: the reversal `i ↦ n - 1 - i` of `Fin n` has sign `(-1)^{n(n-1)/2}`. -/
lemma sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have h : ∀ j : Fin n, ∏ i ∈ Finset.Iio j,
      (if Fin.revPerm i < Fin.revPerm j then (1 : ℤˣ) else -1) = (-1) ^ (j : ℕ) := by
    intro j
    rw [Finset.prod_congr rfl fun i hi => ite_eq_right (by
      rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      exact not_lt.mpr (Finset.mem_Iio.mp hi).le), Finset.prod_const, Fin.card_Iio]
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun j => j) n, Finset.sum_range_id]

/-- Helper: a positive semidefinite real matrix has a positive semidefinite square root
(built from the spectral theorem). -/
lemma exists_psd_sqrt {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = W := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hW.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec := hW.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => Real.sqrt (hW.1.eigenvalues i)
  have hUU : star U * U = 1 := by simp [U]
  refine ⟨U * D * star U, ?_, ?_⟩
  · have := (PosSemidef.diagonal (d := fun i => Real.sqrt (hW.1.eigenvalues i))
      fun i => Real.sqrt_nonneg _).mul_mul_conjTranspose_same U
    simpa [star_eq_conjTranspose] using this
  · have hDD : D * D = diagonal (RCLike.ofReal ∘ hW.1.eigenvalues) := by
      simp only [D, diagonal_mul_diagonal]
      congr 1; ext i
      simp [Real.mul_self_sqrt (hW.eigenvalues_nonneg i)]
    calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by
          simp only [Matrix.mul_assoc]
      _ = W := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U D D, hDD, ← hspec]

/-- Helper: for a symmetric invertible `S`, `(Sv)ᵀ (S S)⁻¹ (Sv) = vᵀv`. -/
lemma dotProduct_sq_inv_mulVec {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (hu : IsUnit S.det)
    (v : Fin n → ℝ) : (S *ᵥ v) ⬝ᵥ ((S * S)⁻¹ *ᵥ (S *ᵥ v)) = v ⬝ᵥ v := by
  have h1 : S⁻¹ *ᵥ (S *ᵥ v) = v := by rw [mulVec_mulVec, nonsing_inv_mul S hu, one_mulVec]
  rw [Matrix.mul_inv_rev, ← mulVec_mulVec, h1, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, hS, mulVec_mulVec, mul_nonsing_inv S hu, one_mulVec]

/-- Helper (no book label): `(a - b) ⬝ (a - b) = a ⬝ a - 2 b ⬝ a + b ⬝ b`. -/
lemma sub_dotProduct_sub_self (a b : Fin p → ℝ) :
    (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (b ⬝ᵥ a) + b ⬝ᵥ b := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm a b]
  ring

/-- Helper (no book label): `[X; Y]ᵀ = [Xᵀ, Yᵀ]`. -/
lemma transpose_fromRows' {k l r : ℕ} {R : Type*} (X : Matrix (Fin k) (Fin r) R)
    (Y : Matrix (Fin l) (Fin r) R) : (fromRows X Y)ᵀ = fromCols Xᵀ Yᵀ := by
  ext i (j | j) <;> rfl

/-- Helper (no book label, l14:ex:duality): `(PM)ᵢⱼ = M_{n+1-i, j}` for the antidiagonal
permutation `P`. -/
lemma revMat_mul_apply {κ : Type*} (M : Matrix (Fin n) κ ℝ) (i : Fin n) (j : κ) :
    ((Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) * M) i j =
      M (Fin.rev i) j := by
  rw [Matrix.mul_apply]
  simp

/-- Helper (no book label, l14:ex:duality): `(MP)ᵢⱼ = M_{i, n+1-j}` for the antidiagonal
permutation `P`. -/
lemma mul_revMat_apply {k : ℕ} (M : Matrix (Fin k) (Fin n) ℝ) (i : Fin k) (j : Fin n) :
    (M * Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) i j =
      M i (Fin.rev j) := by
  have h : ∀ l : Fin n, (j = Fin.rev l) ↔ (l = Fin.rev j) := fun l => by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_rev]
    omega
  rw [Matrix.mul_apply]
  simp [h]

/-- Helper (no book label, l14:ex:duality): the antidiagonal permutation is an involution. -/
lemma revMat_mul_self :
    (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) *
      (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0) = 1 := by
  ext i j
  rw [revMat_mul_apply, of_apply, Matrix.one_apply, Fin.rev_rev]
  simp only [eq_comm]

/-- Helper (no book label, l14:ex:duality): the antidiagonal permutation is symmetric. -/
lemma revMat_transpose :
    (Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0)ᵀ =
      Matrix.of fun i j : Fin n => if j = Fin.rev i then (1 : ℝ) else 0 := by
  ext i j
  simp only [transpose_apply, of_apply]
  congr 1
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_rev]
  apply propext
  omega

/-- Helper (no book label, l14:thm:dt): a matrix with `n` columns has rank `n` iff its kernel
is trivial. -/
lemma rank_eq_iff_mulVec {ι : Type} [Finite ι] (M : Matrix ι (Fin n) ℝ) :
    M.rank = n ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  have := Fintype.ofFinite ι
  rw [← rank_transpose, rank_eq_iff_vecMul]
  simp only [vecMul_transpose]

/-- Helper (no book label, l15:thm:ctrb): a sum over `Fin n` of a function vanishing off a
finset `s` is the sum over the increasing enumeration of `s`. -/
lemma sum_eq_sum_orderEmbOfFin_of_eq_zero {M : Type*} [AddCommMonoid M] (s : Finset (Fin n)) (f :
    Fin n → M)
    (hf : ∀ r, r ∉ s → f r = 0) : ∑ r, f r = ∑ b, f (s.orderEmbOfFin rfl b) := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun r _ hr => hf r hr)]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.sum_map]
  rfl

/-- Helper (no book label, l15:cor:ctrbmodes): rank–nullity for the left kernel: a matrix with
`r` rows has rank `r - dim {η | ηᵀM = 0}`. -/
lemma rank_add_finrank_ker_transpose_mulVecLin {K : Type*} [Field K] {r : ℕ} {ι : Type*} [Fintype ι]
    (M : Matrix (Fin r) ι K) :
    M.rank + Module.finrank K (LinearMap.ker Mᵀ.mulVecLin) = r := by
  rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

/-- Helper (no book label, l15:cor:ctrbmodes): a square matrix over a field has full rank iff
it is invertible. -/
lemma rank_eq_card_iff_isUnit {K : Type*} [Field K] {r : ℕ} (M : Matrix (Fin r) (Fin r) K) :
    M.rank = r ↔ IsUnit M := by
  rw [rank_eq_iff_vecMul, ← vecMul_injective_iff_isUnit]
  constructor
  · intro h x y hxy
    change x ᵥ* M = y ᵥ* M at hxy
    have := h (x - y) (by rw [sub_vecMul, hxy, sub_self])
    exact sub_eq_zero.mp this
  · intro h η hη
    exact h (show η ᵥ* M = 0 ᵥ* M by rw [hη, zero_vecMul])

/-- Helper (no book label, l15:thm:dt): the `q`-th column of `MNK`. -/
lemma mul_mul_apply_eq_mulVec_mulVec_col {a b c d : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) (K : Matrix (Fin c) (Fin d) ℝ) (l : Fin a) (q : Fin d) :
    (M * N * K) l q = (M *ᵥ (N *ᵥ fun i => K i q)) l := by
  rw [Matrix.mul_assoc]
  rfl

/-- Helper (no book label, l15:thm:dt): a sum over the indices of `s`, in increasing order, is
the sum over `s`. -/
lemma sum_orderEmbOfFin_eq_sum_finset {M : Type*} [AddCommMonoid M] (s : Finset (Fin n)) (g : Fin n
    → M) :
    ∑ b : Fin s.card, g (s.orderEmbOfFin rfl b) = ∑ j ∈ s, g j := by
  rw [← Finset.sum_image (fun x _ y _ h => (s.orderEmbOfFin rfl).injective h)]
  congr 1
  have := Finset.range_orderEmbOfFin s rfl
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Finset.mem_coe, ← this]
  rfl

/-- Helper (no book label, l15:pro:generic): a real matrix with `n` rows has rank `n` iff
`det(MMᵀ) ≠ 0`. -/
lemma rank_eq_iff_det_mul_transpose_ne_zero {ι : Type*} [Fintype ι] (M : Matrix (Fin n) ι ℝ) :
    M.rank = n ↔ (M * Mᵀ).det ≠ 0 := by
  rw [rank_eq_iff_vecMul, Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro h ⟨η, hη, h0⟩
    apply hη (h η ?_)
    have h2 : (η ᵥ* M) ⬝ᵥ (η ᵥ* M) = 0 := by
      calc (η ᵥ* M) ⬝ᵥ (η ᵥ* M) = (η ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ η) := by rw [mulVec_transpose]
        _ = (η ᵥ* (M * Mᵀ)) ⬝ᵥ η := by rw [dotProduct_mulVec, vecMul_vecMul]
        _ = 0 := by rw [h0, zero_dotProduct]
    exact dotProduct_self_eq_zero.mp h2
  · rintro h η hη
    by_contra hne
    exact h ⟨η, hne, by rw [← vecMul_vecMul, hη, zero_vecMul]⟩

/-- Helper (no book label, l15:thm:io): a sum over a finite set of indices is the sum over its
increasing enumeration. -/
lemma sum_finset_eq_sum_orderEmbOfFin_real {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℝ) :
    ∑ j ∈ s, f j = ∑ a, f (s.orderEmbOfFin rfl a) := by
  conv_lhs => rw [← s.map_orderEmbOfFin_univ rfl]
  rw [Finset.sum_map]
  rfl

/-- Dictionary entry `IsIndefinite` (book l04:def:pd; module `Foundations/Matrix`): the
quadratic form `xᵀQx` takes both strictly positive and strictly negative values. -/
def IsIndefinite (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∃ x : Fin n → ℝ, 0 < x ⬝ᵥ (Q *ᵥ x)) ∧ ∃ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) < 0

/-- Helper (no book label, l08:lem:jacobi): `det` is differentiable (a polynomial in the
entries). -/
theorem differentiableAt_det (M : Matrix (Fin n) (Fin n) ℝ) :
    DifferentiableAt ℝ (fun N : Matrix (Fin n) (Fin n) ℝ => N.det) M := by
  have he : ∀ a b : Fin n, DifferentiableAt ℝ (fun N : Matrix (Fin n) (Fin n) ℝ => N a b) M :=
    fun a b => (LinearMap.toContinuousLinearMap
      ({ toFun := fun N : Matrix (Fin n) (Fin n) ℝ => N a b, map_add' := fun _ _ => rfl,
         map_smul' := fun _ _ => rfl } : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)).differentiableAt
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul
    (HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => (he (σ i) i).hasFDerivAt).differentiableAt

/-- Helper (no book label, l08:lem:jacobi): `d/dr det(1 + rA)` at `r = 0` is `tr A`. -/
theorem hasDerivAt_det_one_add (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun r : ℝ => (1 + r • A).det) A.trace 0 := by
  set Q := (det (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C)).divX.divX
  have hf : (fun r : ℝ => (1 + r • A).det) = fun r => 1 + A.trace * r + Q.eval r * r ^ 2 :=
    funext fun r => det_one_add_smul r A
  rw [hf]
  have := (((hasDerivAt_id (0 : ℝ)).const_mul A.trace).const_add 1).add
    ((Q.hasDerivAt 0).mul (hasDerivAt_pow 2 (0 : ℝ)))
  convert this using 1
  · funext r; simp
  · simp

/-- `l08:lem:jacobi` If `X(t)` is differentiable and `Ẋ = A(t)X`, then
`d/dt det X(t) = tr A(t) det X(t)`.
DECISION: pointwise: at a time `t` where `X` has derivative `A(t)X(t)` (within any set `S`, so
two-sided and one-sided derivatives are both covered), `det X` has derivative
`tr A(t) det X(t)`; matrix derivative in the `linftyOp` norm. -/
theorem hasDerivWithinAt_det (S : Set ℝ) (t : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : HasDerivWithinAt X (A * X t) S t) :
    HasDerivWithinAt (fun s => (X s).det) (A.trace * (X t).det) S t := by
  have hL := (differentiableAt_det (X t)).hasFDerivAt
  have hY := ((((hasDerivAt_id t).sub_const t).smul_const A).const_add 1).mul_const (X t)
  have h1 := hL.comp_hasDerivAt_of_eq t hY (by simp)
  have h2 : HasDerivAt (fun s => ((1 + (s - t) • A) * X t).det) (A.trace * (X t).det) t := by
    simp_rw [det_mul]
    have hc := hasDerivAt_det_one_add A
    rw [← sub_self t] at hc
    have := (HasDerivAt.comp (h₂ := fun r : ℝ => (1 + r • A).det) (h := fun s : ℝ => s - t) t hc
      ((hasDerivAt_id t).sub_const t)).mul_const (X t).det
    simpa [Function.comp_def] using this
  have heq := h1.unique h2
  rw [one_smul] at heq
  have h3 := hL.comp_hasDerivWithinAt t hX
  rw [heq] at h3
  exact h3

/-- Helper (no book label): `(v, w) ↦ v ⬝ᵥ w` is continuous (stated on pairs; composing
`Continuous.dotProduct` with `continuous_fst`/`continuous_snd` times out since Mathlib v4.36). -/
theorem continuous_dotProduct_fst_snd {ι : Type*} [Fintype ι] :
    Continuous fun q : (ι → ℝ) × (ι → ℝ) => q.1 ⬝ᵥ q.2 := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

/-- Helper (no book label): `(M, v) ↦ M *ᵥ v` is continuous (stated on pairs; composing
`Continuous.matrix_mulVec` with `continuous_fst`/`continuous_snd` times out since Mathlib v4.36). -/
theorem continuous_mulVec_fst_snd {κ ι : Type*} [Fintype ι] :
    Continuous fun q : Matrix κ ι ℝ × (ι → ℝ) => q.1 *ᵥ q.2 := by
  have h : (fun q : Matrix κ ι ℝ × (ι → ℝ) => q.1 *ᵥ q.2) =
      fun q i => ∑ j, q.1 i j * q.2 j := by
    ext q i; simp [mulVec, dotProduct]
  rw [h]
  exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
      ((continuous_apply j).comp continuous_snd)

/-- `l24:lem:schur` For `Σ = [Σ_x, Σ_xy; Σ_yx, Σ_y]` symmetric positive definite, `L = Σ_xyΣ_y⁻¹`,
`Λ = Σ_x - Σ_xyΣ_y⁻¹Σ_yx`: `Σ = [I, L; 0, I][Λ, 0; 0, Σ_y][I, 0; Lᵀ, I]`, `Λ > 0`,
`det Σ = det Λ det Σ_y`, and `Σ⁻¹ = [Λ⁻¹, -Λ⁻¹L; -LᵀΛ⁻¹, Σ_y⁻¹ + LᵀΛ⁻¹L]`.
DECISION: symmetry is `Σ_yx = Σ_xyᵀ`, so `Σ = fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`, positive definite. -/
theorem fromBlocks_schur_factorization (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ) (_hS : (fromBlocks Sx Sxy Sxyᵀ Sy).PosDef) :
    let L := Sxy * Sy⁻¹
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    fromBlocks Sx Sxy Sxyᵀ Sy = fromBlocks 1 L 0 1 * fromBlocks Λ 0 0 Sy * fromBlocks 1 0 Lᵀ 1 ∧
    Λ.PosDef ∧ (fromBlocks Sx Sxy Sxyᵀ Sy).det = Λ.det * Sy.det ∧
    (fromBlocks Sx Sxy Sxyᵀ Sy)⁻¹ = fromBlocks Λ⁻¹ (-(Λ⁻¹ * L)) (-(Lᵀ * Λ⁻¹))
      (Sy⁻¹ + Lᵀ * Λ⁻¹ * L) := by
  intro L Λ
  have hSy : Sy.PosDef := by
    have := _hS.submatrix (e := (Sum.inr : Fin m → Fin n ⊕ Fin m)) Sum.inr_injective
    convert this using 1
    ext i j; rfl
  have hSyt : Syᵀ = Sy := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hSy.isHermitian.eq
  let : Invertible Sy := invertibleOfIsUnitDet Sy (isUnit_iff_ne_zero.mpr hSy.det_pos.ne')
  have hinv : ⅟Sy = Sy⁻¹ := invOf_eq_nonsing_inv Sy
  have hLt : Lᵀ = Sy⁻¹ * Sxyᵀ := by
    simp only [L, transpose_mul, transpose_nonsing_inv, hSyt]
  have hfac : fromBlocks Sx Sxy Sxyᵀ Sy =
      fromBlocks 1 L 0 1 * fromBlocks Λ 0 0 Sy * fromBlocks 1 0 Lᵀ 1 := by
    have := fromBlocks_eq_of_invertible₂₂ Sx Sxy Sxyᵀ Sy
    rw [hinv] at this; rw [this, hLt]
  -- conjugate by Q = P⁻¹
  set Q : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := fromBlocks 1 (-L) 0 1
  have hQP : Q * fromBlocks 1 L 0 1 = 1 := by
    simp [Q, fromBlocks_multiply, fromBlocks_one]
  have hPQ : fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Lᵀ 1 * Qᵀ = 1 := by
    simp [Q, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  have hD : (fromBlocks Λ 0 0 Sy) = Q * fromBlocks Sx Sxy Sxyᵀ Sy * Qᵀ := by
    rw [hfac]
    simp only [← Matrix.mul_assoc]
    rw [hQP, Matrix.one_mul, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hQinj : Function.Injective (Qᵀ).mulVec := by
    intro u v huv
    have := congrArg (fun z => fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 Lᵀ 1 *ᵥ z) huv
    simpa [mulVec_mulVec, hPQ] using this
  have hDpd : (fromBlocks Λ 0 0 Sy).PosDef := by
    rw [hD]
    have := _hS.conjTranspose_mul_mul_same hQinj
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  have hΛ : Λ.PosDef := by
    have := hDpd.submatrix (e := (Sum.inl : Fin n → Fin n ⊕ Fin m)) Sum.inl_injective
    convert this using 1
    ext i j; rfl
  let : Invertible Λ := invertibleOfIsUnitDet Λ (isUnit_iff_ne_zero.mpr hΛ.det_pos.ne')
  refine ⟨hfac, hΛ, ?_, ?_⟩
  · rw [det_fromBlocks₂₂, hinv, mul_comm]
  · let : Invertible (fromBlocks Sx Sxy Sxyᵀ Sy) :=
      invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr _hS.det_pos.ne')
    let : Invertible (Sx - Sxy * ⅟Sy * Sxyᵀ) := by rw [hinv]; infer_instance
    rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq]
    simp only [invOf_eq_nonsing_inv, hLt]
    simp only [L, Λ, Matrix.mul_assoc]

/-- Helper (no book label, l24:ex:twocomp): the inverse of a `1 × 1` real matrix. -/
lemma inv_fin_one_apply (A : Matrix (Fin 1) (Fin 1) ℝ) : A⁻¹ 0 0 = (A 0 0)⁻¹ := by
  rw [inv_def, adjugate_fin_one, det_fin_one]; simp [Ring.inverse_eq_inv']

/-- Helper (no book label, l24:ex:twocomp): `1 × 1` matrices are equal when their entries are. -/
lemma fin_one_mat_ext {A B : Matrix (Fin 1) (Fin 1) ℝ} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.Integrals
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability
import LinearSystems.Structure.CanonicalForms

/-!
# Reachable and unobservable subspaces, the Kalman decomposition

The reachable and unobservable subspaces and the Kalman decomposition.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch15.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.

Inputs and outputs are indexed by any finite types `ι`, `κ` (LIBRARY.md, D3); the book
layer instantiates them at `Fin m`, `Fin p`. States stay indexed by `Fin n`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `reachSub` (book l15:def:subspaces): the reachable subspace
`ℛ(A, B) = ℛ(𝒞) = ℛ[B  AB  ⋯  A^{n-1}B]`, the column space of the controllability matrix. -/
def reachSub (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (ctrbMatrix A B).mulVecLin

/-- Dictionary entry `unobsSub` (book l15:def:subspaces): the unobservable subspace
`𝓝(A, C) = 𝓝(𝒪) = 𝓝[C; CA; …; CA^{n-1}]`, the nullspace of the observability matrix. -/
def unobsSub (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  LinearMap.ker (obsMatrix A C).mulVecLin

/-- Dictionary entry `dotPerp` (book l15:thm:kalman): the orthogonal complement `S^⊥` of a
subspace of
`ℝⁿ` for the Euclidean inner product, written as a dot product: `{x | y ⬝ x = 0 ∀ y ∈ S}`. -/
def dotPerp (S : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∀ y ∈ S, y ⬝ᵥ x = 0}
  add_mem' := by
    intro a b ha hb y hy
    simp [dotProduct_add, ha y hy, hb y hy]
  zero_mem' := by
    intro y _
    simp
  smul_mem' := by
    intro c x hx y hy
    simp [dotProduct_smul, hx y hy]

/-- Dictionary entry `idxSet` (block index ranges): the indices `i` (counted from `0`) with
`lo ≤ i < hi`. The book's block `z₁ ∈ ℝᵏ` occupies `idxSet 0 k`, `z₂` occupies `idxSet k n`. -/
def idxSet (lo hi : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => lo ≤ (i : ℕ) ∧ (i : ℕ) < hi

/-- Dictionary entry `blk` (a block `M_{ST}`): the submatrix of `M` on the rows in `S` and the
columns
in `T`, both in increasing order. -/
def blk {R : Type*} {k l : ℕ} (S : Finset (Fin k)) (T : Finset (Fin l))
    (M : Matrix (Fin k) (Fin l) R) : Matrix (Fin S.card) (Fin T.card) R :=
  M.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)

/-- Dictionary entry `rowsOf` (a block row such as `B₁`): the rows of `M` in `S`, in increasing
order. -/
def rowsOf {R : Type*} {k l : ℕ} (S : Finset (Fin k)) (M : Matrix (Fin k) (Fin l) R) :
    Matrix (Fin S.card) (Fin l) R :=
  M.submatrix (S.orderEmbOfFin rfl) id

/-- Dictionary entry `colsOf` (a block column such as `C₁`): the columns of `M` in `T`, in
increasing
order. -/
def colsOf {R : Type*} {k l : ℕ} (T : Finset (Fin l)) (M : Matrix (Fin k) (Fin l) R) :
    Matrix (Fin k) (Fin T.card) R :=
  M.submatrix id (T.orderEmbOfFin rfl)

/-- Dictionary entry `isCtrbBasis` (book l15:thm:ctrb): `P` is the matrix of a basis `p₁, …,
pₙ` of `ℝⁿ`
whose first `k = dim ℛ(𝒞)` vectors lie in `ℛ(𝒞)` (hence form a basis of it). -/
def IsCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧
    ∀ j : Fin n, (j : ℕ) < Module.finrank ℝ (reachSub A B) → (fun i => P i j) ∈ reachSub A B

/-- Dictionary entry `isObsvBasis` (book l15:thm:obsv): `P` is the matrix of a basis `p₁, …,
pₙ` of `ℝⁿ`
whose last `n - k` vectors, `k = rank 𝒪`, lie in `𝓝(𝒪)` (hence form a basis of it). -/
def IsObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧
    ∀ j : Fin n, (obsMatrix A C).rank ≤ (j : ℕ) → (fun i => P i j) ∈ unobsSub A C

/-- Dictionary entry `kalZ` (book l15:thm:kalman): the four Kalman subspaces, indexed `0, 1, 2,
3` for
the book's `Z₁, Z₂, Z₃, Z₄`: `Z₂ = 𝒱_r ∩ 𝒱_uo`, `Z₁ = 𝒱_r ∩ Z₂^⊥`, `Z₃ = (𝒱_r + 𝒱_uo)^⊥`,
`Z₄ = 𝒱_uo ∩ Z₂^⊥`, with `𝒱_r = reachSub A B` and `𝒱_uo = unobsSub A C`. -/
def kalZ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) : Fin 4 → Submodule ℝ (Fin n → ℝ) :=
  ![reachSub A B ⊓ dotPerp (reachSub A B ⊓ unobsSub A C),
    reachSub A B ⊓ unobsSub A C,
    dotPerp (reachSub A B ⊔ unobsSub A C),
    unobsSub A C ⊓ dotPerp (reachSub A B ⊓ unobsSub A C)]

/-- Dictionary entry `kalIdx` (book l15:thm:kalman): the indices of the block `zᵣ₊₁` in
`z = (z₁, z₂, z₃, z₄)`, `zᵢ ∈ ℝ^{nᵢ}`, `nᵢ = dim Zᵢ`: block `r` (`r = 0, 1, 2, 3`) occupies
`n₁ + ⋯ + n_r ≤ i < n₁ + ⋯ + n_{r+1}`. -/
noncomputable def kalIdx (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (r : Fin 4) : Finset (Fin n) :=
  idxSet (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i < r), Module.finrank ℝ (kalZ A B C i))
    (∑ i ∈ Finset.univ.filter (fun i : Fin 4 => i ≤ r), Module.finrank ℝ (kalZ A B C i))

/-- Dictionary entry `isKalmanBasis` (book l15:thm:kalman): `P` is the matrix of a basis of
`ℝⁿ` formed
by a basis of `Z₁` followed by bases of `Z₂`, `Z₃`, `Z₄`: `P` is invertible and its columns in
block `r` lie in `kalZ A B C r`. -/
def IsKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit P.det ∧ ∀ r : Fin 4, ∀ j ∈ kalIdx A B C r, (fun i => P i j) ∈ kalZ A B C r

/-- Helper (no book label, l15:pro:extremal): `𝒞v = ∑ₖ AᵏB vₖ`, the product of the
controllability matrix with a vector, split by block columns. -/
lemma ctrbMatrix_mulVec_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n × Fin m → ℝ) :
    ctrbMatrix A B *ᵥ v = ∑ k : Fin n, (A ^ (k : ℕ) * B) *ᵥ fun j => v (k, j) := by
  ext i
  simp only [mulVec, dotProduct, ctrbMatrix, of_apply, Fintype.sum_prod_type, Finset.sum_apply]

/-- Helper (no book label, l15:thm:ctrb): the index range `lo ≤ i < hi` of `Fin n`, `hi ≤ n`,
has `hi - lo` elements. -/
lemma idxSet_card (lo hi : ℕ) (h : hi ≤ n) :
    (idxSet lo hi : Finset (Fin n)).card = hi - lo := by
  have : (idxSet lo hi : Finset (Fin n)).map Fin.valEmbedding = Finset.Ico lo hi := by
    ext x
    simp only [idxSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi', rfl⟩; exact hi'
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico]

/-- Helper (no book label, l15:thm:ctrb): the `a`-th element of the index range `lo ≤ i < hi`
is `lo + a`. -/
lemma idxSet_orderEmbOfFin_val (lo hi : ℕ) (h : hi ≤ n)
    (a : Fin (idxSet lo hi : Finset (Fin n)).card) :
    (((idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl a : Fin n) : ℕ) = lo + a := by
  have hc := idxSet_card lo hi h
  let f : Fin (idxSet lo hi : Finset (Fin n)).card → Fin n := fun b =>
    ⟨lo + b, by have := lt_of_lt_of_eq b.2 hc; omega⟩
  have hf : f = (idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique rfl (fun b => ?_) (fun b c hbc => ?_)
    · have := lt_of_lt_of_eq b.2 hc
      simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, f]
      omega
    · change lo + (b : ℕ) < lo + c
      have : (b : ℕ) < c := hbc
      omega
  rw [← hf]

/-- Helper (no book label, l15:thm:ctrb): `P⁻¹` applied to the `j`-th column of `P` is the
`j`-th unit vector. -/
lemma inv_mulVec_col_eq_single (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : Fin n) :
    P⁻¹ *ᵥ (fun i => P i j) = Pi.single j 1 := by
  ext i
  rw [show (P⁻¹ *ᵥ fun r => P r j) i = (P⁻¹ * P) i j from rfl, nonsing_inv_mul P hP,
    Matrix.one_apply, Pi.single_apply]

/-- Helper (no book label, l15:thm:ctrb): if the first `k` columns of an invertible `P` lie in a
subspace `W` of dimension `k`, then `P⁻¹v` vanishes below row `k` for every `v ∈ W`. -/
lemma inv_mulVec_apply_eq_zero_of_first_cols_mem (W : Submodule ℝ (Fin n → ℝ)) (P : Matrix (Fin n)
    (Fin n) ℝ)
    (hP : IsUnit P.det) (k : ℕ) (hk : Module.finrank ℝ W = k) (hkn : k ≤ n)
    (hcol : ∀ j : Fin n, (j : ℕ) < k → (fun i => P i j) ∈ W) :
    ∀ v ∈ W, ∀ i : Fin n, k ≤ (i : ℕ) → (P⁻¹ *ᵥ v) i = 0 := by
  let f : Fin k → (Fin n → ℝ) := fun a i => P i (Fin.castLE hkn a)
  have hli : LinearIndependent ℝ f := by
    have h := (linearIndependent_col_iff_isUnit (A := P)).mpr
      ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
    exact h.comp _ (Fin.castLE_injective hkn)
  have hle : Submodule.span ℝ (Set.range f) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hcol _ a.2)
  have heq : Submodule.span ℝ (Set.range f) = W := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hk]
  intro v hv i hi
  rw [← heq] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [mulVec_smul, Pi.smul_apply, inv_mulVec_col_eq_single P hP, Pi.single_apply, ite_eq_right,
      smul_zero]
  intro h
  have : (i : ℕ) = a := by rw [h]; rfl
  omega

/-- Helper (no book label, l15:thm:ctrb): every index `i < k` is an element of the increasing
enumeration of `idxSet 0 k`, and every `k ≤ i` one of `idxSet k n`. -/
lemma exists_idxSet_orderEmbOfFin_eq (lo hi : ℕ) (i : Fin n) (h : lo ≤ (i : ℕ) ∧ (i : ℕ) < hi) :
    ∃ a, (idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl a = i := by
  have hm : i ∈ (idxSet lo hi : Finset (Fin n)) := by simp [idxSet, h]
  have : i ∈ Set.range ((idxSet lo hi : Finset (Fin n)).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hm
  exact this

/-- Helper (no book label, l15:cor:ctrbmodes): for a block-triangular pair `(Â, B̂)`
(`Â₂₁ = 0`, `B̂₂ = 0`) whose block `(Â₁₁, B̂₁)` passes the PBH test at `s`, the left kernels
of `[sI - Â, B̂]` and of `sI - Â₂₂` have the same dimension. -/
lemma finrank_ker_pbh_transpose_eq_blk {K : Type*} [Field K] (k : ℕ) (hkn : k ≤ n)
    (Ah : Matrix (Fin n) (Fin n) K) (Bh : Matrix (Fin n) (Fin m) K) (s : K)
    (hA : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ah i j = 0)
    (hB : ∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bh i l = 0)
    (hpbh : ∀ x, x ᵥ* blk (idxSet 0 k) (idxSet 0 k) Ah = s • x →
      x ᵥ* rowsOf (idxSet 0 k) Bh = 0 → x = 0) :
    Module.finrank K (LinearMap.ker
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) K) - Ah) Bh)ᵀ.mulVecLin) =
    Module.finrank K (LinearMap.ker
      (s • (1 : Matrix _ _ K) - blk (idxSet k n) (idxSet k n) Ah)ᵀ.mulVecLin) := by
  classical
  set e₁ := (idxSet 0 k : Finset (Fin n)).orderEmbOfFin rfl with he₁def
  set e₂ := (idxSet k n : Finset (Fin n)).orderEmbOfFin rfl with he₂def
  have he₁ : ∀ a, ((e₁ a : Fin n) : ℕ) < k := fun a => by
    rw [idxSet_orderEmbOfFin_val 0 k hkn a, Nat.zero_add]
    exact lt_of_lt_of_eq a.2 (by rw [idxSet_card 0 k hkn, Nat.sub_zero])
  have he₂ : ∀ b, k ≤ ((e₂ b : Fin n) : ℕ) := fun b => by
    rw [idxSet_orderEmbOfFin_val k n le_rfl b]; omega
  -- left kernel of a `fromCols`
  have hsplit : ∀ η : Fin n → K,
      η ᵥ* fromCols (s • (1 : Matrix (Fin n) (Fin n) K) - Ah) Bh = 0 ↔
        η ᵥ* Ah = s • η ∧ η ᵥ* Bh = 0 := by
    intro η
    have hel : ∀ (f : Fin n → K) (g : Fin m → K), Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
      fun f g => ⟨fun h => ⟨funext fun j => congrFun h (Sum.inl j),
        funext fun j => congrFun h (Sum.inr j)⟩,
        fun ⟨h1, h2⟩ => by rw [h1, h2]; exact Sum.elim_zero_zero⟩
    rw [vecMul_fromCols, hel, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]
  have hsq : ∀ {c : ℕ} (M : Matrix (Fin c) (Fin c) K) (ξ : Fin c → K),
      ξ ᵥ* (s • (1 : Matrix (Fin c) (Fin c) K) - M) = 0 ↔ ξ ᵥ* M = s • ξ := by
    intro c M ξ
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]
  let E : Matrix (Fin (idxSet k n : Finset (Fin n)).card) (Fin n) K :=
    (1 : Matrix (Fin n) (Fin n) K).submatrix e₂ id
  have hφ₂ : ∀ ξ b, (ξ ᵥ* E) (e₂ b) = ξ b := by
    intro ξ b
    simp [E, vecMul, dotProduct, Matrix.one_apply, e₂.injective.eq_iff]
  have hφ₁ : ∀ ξ (i : Fin n), (i : ℕ) < k → (ξ ᵥ* E) i = 0 := by
    intro ξ i hi
    simp only [E, vecMul, dotProduct, submatrix_apply, id, Matrix.one_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right, mul_zero]
    intro h
    have := he₂ b
    rw [h] at this
    omega
  let φ := Eᵀ.mulVecLin
  have hφ : ∀ ξ, φ ξ = ξ ᵥ* E := fun ξ => by
    simp only [φ, mulVecLin_apply, mulVec_transpose]
  have hinj : Function.Injective φ := by
    intro ξ ξ' h
    ext b
    rw [← hφ₂ ξ, ← hφ₂ ξ', ← hφ, ← hφ, h]
  have hmap : LinearMap.ker (fromCols (s • (1 : Matrix (Fin n) (Fin n) K) - Ah) Bh)ᵀ.mulVecLin =
      (LinearMap.ker (s • (1 : Matrix _ _ K) -
        blk (idxSet k n) (idxSet k n) Ah)ᵀ.mulVecLin).map φ := by
    ext η
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose, Submodule.mem_map]
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      -- the first block of `η` vanishes by PBH for `(Â₁₁, B̂₁)`
      have hx : (fun a => η (e₁ a)) = 0 := by
        refine hpbh _ ?_ ?_
        · ext a
          have := congrFun h1 (e₁ a)
          simp only [vecMul, dotProduct, Pi.smul_apply] at this ⊢
          rw [← this, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet 0 k : Finset (Fin n))]
          · rfl
          · intro r hr
            have : k ≤ (r : ℕ) := by
              simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              omega
            rw [hA r _ this (he₁ a), mul_zero]
        · ext l
          have := congrFun h2 l
          simp only [vecMul, dotProduct, Pi.zero_apply] at this ⊢
          rw [← this, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet 0 k : Finset (Fin n))]
          · rfl
          · intro r hr
            have : k ≤ (r : ℕ) := by
              simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
              omega
            rw [hB r l this, mul_zero]
      have hη0 : ∀ i : Fin n, (i : ℕ) < k → η i = 0 := by
        intro i hi
        obtain ⟨a, rfl⟩ := exists_idxSet_orderEmbOfFin_eq 0 k i ⟨Nat.zero_le _, hi⟩
        exact congrFun hx a
      refine ⟨fun b => η (e₂ b), ?_, ?_⟩
      · rw [hsq]
        ext b
        have := congrFun h1 (e₂ b)
        simp only [vecMul, dotProduct, Pi.smul_apply] at this ⊢
        rw [← this, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet k n : Finset (Fin n))]
        · rfl
        · intro r hr
          have : (r : ℕ) < k := by
            simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hr
            by_contra h'
            exact hr (by omega) r.2
          rw [hη0 r this, zero_mul]
      · rw [hφ]
        ext i
        by_cases hi : (i : ℕ) < k
        · rw [hφ₁ _ i hi, hη0 i hi]
        · obtain ⟨b, rfl⟩ := exists_idxSet_orderEmbOfFin_eq k n i ⟨by omega, i.2⟩
          rw [hφ₂]
    · rintro ⟨ξ, hξ, rfl⟩
      rw [hsq] at hξ
      rw [hφ]
      have hφ₁' := hφ₁ ξ
      have hφ₂' := hφ₂ ξ
      generalize ξ ᵥ* E = η at hφ₁' hφ₂' ⊢
      constructor
      · ext j
        simp only [vecMul, dotProduct, Pi.smul_apply]
        by_cases hj : (j : ℕ) < k
        · rw [hφ₁' j hj, smul_zero]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : (r : ℕ) < k
          · rw [hφ₁' r hr, zero_mul]
          · rw [hA r j (by omega) hj, mul_zero]
        · obtain ⟨b, rfl⟩ := exists_idxSet_orderEmbOfFin_eq k n j ⟨by omega, j.2⟩
          have hξb := congrFun hξ b
          rw [Pi.smul_apply] at hξb
          rw [hφ₂', ← hξb, sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet k n : Finset (Fin n))]
          · simp only [vecMul, dotProduct]
            exact Finset.sum_congr rfl fun b' _ => by rw [← hφ₂' b']; rfl
          · intro r hr
            have : (r : ℕ) < k := by
              simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hr
              by_contra h'
              exact hr (by omega) r.2
            rw [hφ₁' r this, zero_mul]
      · ext l
        simp only [vecMul, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : (r : ℕ) < k
        · rw [hφ₁' r hr, zero_mul]
        · rw [hB r l (by omega), mul_zero]
  rw [hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hinj _)).symm

/-- Helper (no book label, l15:cor:ctrbmodes): a change of basis does not change the rank of
the PBH matrix `[sI - A, B]`. -/
lemma rank_pbh_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (s : ℂ) :
    (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ (P⁻¹ * A * P)) (toℂ (P⁻¹ * B))).rank =
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank := by
  have hQP : toℂ P⁻¹ * toℂ P = 1 := by rw [← toℂ_mul, nonsing_inv_mul P hP, toℂ_one]
  have hPQ : toℂ P * toℂ P⁻¹ = 1 := by rw [← toℂ_mul, mul_nonsing_inv P hP, toℂ_one]
  have hF : fromBlocks (toℂ P⁻¹) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ) *
      fromBlocks (toℂ P) 0 0 1 = 1 := by
    rw [fromBlocks_multiply, hQP]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
    exact fromBlocks_one
  have heq : fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ (P⁻¹ * A * P)) (toℂ (P⁻¹ * B)) =
      (toℂ P⁻¹ * fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B) :
        Matrix (Fin n) (Fin n ⊕ Fin m) ℂ) *
        (fromBlocks (toℂ P) 0 0 1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, toℂ_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQP]
  rw [heq, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse hF),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse hQP)]

/-- Helper (no book label, l15:cor:ctrbmodes): the square block of `M` on the indices with
`b i = a` has the characteristic polynomial of `blk s s M` when `s` is that index set. -/
lemma charpoly_toSquareBlock_bool_eq_blk {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (b : Fin n → Bool) (a : Bool) (s : Finset (Fin n)) (hs : ∀ i, i ∈ s ↔ b i = a) :
    (M.toSquareBlock b a).charpoly = (blk s s M).charpoly := by
  let σ : Fin s.card ≃ {i // b i = a} :=
    (s.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight hs)
  have hσ : ∀ x, ((σ x : {i // b i = a}) : Fin n) = s.orderEmbOfFin rfl x := fun x => by
    simp [σ, Finset.coe_orderIsoOfFin_apply]
  have : blk s s M = reindex σ.symm σ.symm (M.toSquareBlock b a) := by
    ext x y
    simp [blk, toSquareBlock_def, hσ]
  rw [this, charpoly_reindex]

/-- Helper (no book label, l15:cor:ctrbmodes): if `M i j = 0` for `i ≥ k > j`, then
`det(sI - M) = det(sI - M₁₁) det(sI - M₂₂)` (characteristic polynomials). -/
lemma charpoly_eq_mul_blk_of_blockTriangular {R : Type*} [CommRing R] (k : ℕ) (M : Matrix (Fin n)
    (Fin n) R)
    (hM : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → M i j = 0) :
    M.charpoly = (blk (idxSet 0 k) (idxSet 0 k) M).charpoly *
      (blk (idxSet k n) (idxSet k n) M).charpoly := by
  classical
  let b : Fin n → Bool := fun i => decide (k ≤ (i : ℕ))
  have hb : M.BlockTriangular b := by
    intro i j hij
    have hj : b j = false := by
      cases h : b j
      · rfl
      · rw [h] at hij; exact absurd hij (by simp)
    have hi : b i = true := by
      cases h : b i
      · rw [h] at hij; exact absurd hij (by simp)
      · rfl
    simp only [b, decide_eq_false_iff_not, not_le, decide_eq_true_eq] at hj hi
    exact hM i j hi hj
  rw [hb.charpoly, Finset.prod_subset (Finset.subset_univ (Finset.image b Finset.univ))]
  · rw [Fintype.prod_bool, mul_comm,
      charpoly_toSquareBlock_bool_eq_blk M b false (idxSet 0 k) (fun i => by simp [idxSet, b]),
      charpoly_toSquareBlock_bool_eq_blk M b true (idxSet k n) (fun i => by simp [idxSet, b])]
  · intro a _ ha
    have : IsEmpty {i // b i = a} := ⟨fun ⟨i, hi⟩ => ha (Finset.mem_image.mpr ⟨i, by simp, hi⟩)⟩
    exact charpoly_isEmpty

/-- Helper (no book label, l15:thm:obsv): if the last `n - k` columns of an invertible `P` lie in
a subspace `W` of dimension `n - k`, then `P⁻¹v` vanishes above row `k` for every `v ∈ W`. -/
lemma inv_mulVec_apply_eq_zero_of_last_cols_mem (W : Submodule ℝ (Fin n → ℝ)) (P : Matrix (Fin n)
    (Fin n) ℝ)
    (hP : IsUnit P.det) (k : ℕ) (hk : Module.finrank ℝ W = n - k)
    (hcol : ∀ j : Fin n, k ≤ (j : ℕ) → (fun i => P i j) ∈ W) :
    ∀ v ∈ W, ∀ i : Fin n, (i : ℕ) < k → (P⁻¹ *ᵥ v) i = 0 := by
  let g : Fin (n - k) → Fin n := fun a => ⟨k + a, by omega⟩
  have hg : Function.Injective g := fun a b h => by
    simp only [g, Fin.mk.injEq, Nat.add_left_cancel_iff] at h
    exact Fin.ext h
  let f : Fin (n - k) → (Fin n → ℝ) := fun a i => P i (g a)
  have hli : LinearIndependent ℝ f := by
    have h := (linearIndependent_col_iff_isUnit (A := P)).mpr
      ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
    exact h.comp _ hg
  have hle : Submodule.span ℝ (Set.range f) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hcol _ (Nat.le_add_right k a))
  have heq : Submodule.span ℝ (Set.range f) = W := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hk]
  intro v hv i hi
  rw [← heq] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hcolv : P⁻¹ *ᵥ f a = Pi.single (g a) 1 := by
    ext r
    rw [show (P⁻¹ *ᵥ f a) r = (P⁻¹ * P) r (g a) from rfl, nonsing_inv_mul P hP,
      Matrix.one_apply, Pi.single_apply]
  rw [mulVec_smul, Pi.smul_apply, hcolv, Pi.single_apply, ite_eq_right, smul_zero]
  intro h
  have : (i : ℕ) = k + a := by rw [h]
  omega

/-- Helper (no book label, l15:thm:obsv): duality for the decompositions: if `P` is an
observability basis of `(A, C)`, then `(P⁻¹)ᵀ` is a controllability basis of `(Aᵀ, Cᵀ)`, and
`dim ℛ(Aᵀ, Cᵀ) = rank 𝒪(A, C)`. -/
lemma isCtrbBasis_transpose_of_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin
    n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    Module.finrank ℝ (reachSub Aᵀ Cᵀ) = (obsMatrix A C).rank ∧
      IsCtrbBasis Aᵀ Cᵀ (P⁻¹)ᵀ := by
  have hR : reachSub Aᵀ Cᵀ = LinearMap.range (obsMatrix A C)ᵀ.mulVecLin := by
    rw [reachSub, obsMatrix_transpose]
  have hfin : Module.finrank ℝ (reachSub Aᵀ Cᵀ) = (obsMatrix A C).rank := by
    rw [hR, ← rank_transpose]
    rfl
  refine ⟨hfin, ?_, fun j hj => ?_⟩
  · rw [det_transpose, Matrix.det_nonsing_inv]
    exact hP.1.ringInverse
  · rw [hfin] at hj
    rw [hR]
    refine mem_range_of_orth_ker _ _ fun z hz => ?_
    rw [transpose_transpose] at hz
    have hnull := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C).mulVecLin
    rw [Module.finrank_fin_fun] at hnull
    have hdim : Module.finrank ℝ (unobsSub A C) = n - (obsMatrix A C).rank := by
      change Module.finrank ℝ (LinearMap.ker (obsMatrix A C).mulVecLin) = _
      have : (obsMatrix A C).rank =
          Module.finrank ℝ (LinearMap.range (obsMatrix A C).mulVecLin) := rfl
      omega
    have := inv_mulVec_apply_eq_zero_of_last_cols_mem (unobsSub A C) P hP.1 _ hdim hP.2 z hz j hj
    rw [← this]
    rfl

/-- Helper (no book label, l15:thm:obsv): with `Q = (P⁻¹)ᵀ`, `Q⁻¹AᵀQ = (P⁻¹AP)ᵀ` and
`Q⁻¹Cᵀ = (CP)ᵀ`. -/
lemma similarity_transpose_inv (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    (P⁻¹)ᵀ⁻¹ * Aᵀ * (P⁻¹)ᵀ = (P⁻¹ * A * P)ᵀ ∧ (P⁻¹)ᵀ⁻¹ * Cᵀ = (C * P)ᵀ := by
  rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv P hP]
  exact ⟨by rw [transpose_mul, transpose_mul, Matrix.mul_assoc], by rw [transpose_mul]⟩

/-- Helper (no book label, l15:thm:kalman): `dotPerp` is the orthogonal complement for the
dot-product bilinear form. -/
lemma dotPerp_eq_orthogonal (S : Submodule ℝ (Fin n → ℝ)) :
    dotPerp S = (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) ℝ)).orthogonal S := by
  ext x
  simp [dotPerp, LinearMap.BilinForm.mem_orthogonal_iff,
    Matrix.toBilin'_apply']

/-- Helper (no book label, l15:thm:kalman): `ℝⁿ = S ⊕ S^⊥` for the dot product. -/
lemma isCompl_dotPerp (S : Submodule ℝ (Fin n → ℝ)) : IsCompl S (dotPerp S) := by
  rw [dotPerp_eq_orthogonal]
  refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint ?_).2 ?_
  · intro x y h
    simpa [Matrix.toBilin'_apply', dotProduct_comm] using h
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [← dotPerp_eq_orthogonal] at hx'
    exact dotProduct_self_eq_zero.mp (hx' x hx)

/-- Helper (no book label, l15:thm:kalman): a vector in `S` and in `S^⊥` is zero. -/
lemma eq_zero_of_mem_dotPerp {S : Submodule ℝ (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ S)
    (hx' : x ∈ dotPerp S) : x = 0 :=
  dotProduct_self_eq_zero.mp (hx' x hx)

/-- Helper (no book label, l15:thm:kalman): if `W ≤ X`, then `X = (X ∩ W^⊥) ⊕ W`. -/
lemma inf_dotPerp_sup_eq_of_le {W X : Submodule ℝ (Fin n → ℝ)} (h : W ≤ X) :
    X = X ⊓ dotPerp W ⊔ W ∧ Disjoint (X ⊓ dotPerp W) W := by
  refine ⟨le_antisymm (fun x hx => ?_) (sup_le inf_le_left h), ?_⟩
  · have hx' : x ∈ W ⊔ dotPerp W := by rw [(isCompl_dotPerp W).sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx'
    have hbX : b ∈ X := by
      have := X.sub_mem hx (h ha)
      rwa [add_sub_cancel_left] at this
    rw [add_comm]
    exact Submodule.add_mem_sup ⟨hbX, hb⟩ ha
  · exact ((isCompl_dotPerp W).disjoint.symm.mono_left inf_le_right)

/-- Helper (no book label, l15:thm:kalman (iii)): the dimensions of the Kalman subspaces:
`n₁ + n₂ = dim 𝒱_r`, `n₂ + n₄ = dim 𝒱_uo`, `n₁ + n₂ + n₃ + n₄ = n`. -/
lemma finrank_kalZ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) =
      Module.finrank ℝ (reachSub A B) ∧
    Module.finrank ℝ (kalZ A B C 1) + Module.finrank ℝ (kalZ A B C 3) =
      Module.finrank ℝ (unobsSub A C) ∧
    Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) +
      Module.finrank ℝ (kalZ A B C 2) + Module.finrank ℝ (kalZ A B C 3) = n := by
  set R := reachSub A B
  set U := unobsSub A C
  have hR := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := R) inf_le_left
  have hU := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := U) inf_le_right
  have e0 : Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) =
      Module.finrank ℝ R := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (R ⊓ dotPerp (R ⊓ U)) (R ⊓ U)
    rw [← hR.1, disjoint_iff.mp hR.2, finrank_bot, add_zero] at this
    exact this.symm
  have e3 : Module.finrank ℝ (kalZ A B C 1) + Module.finrank ℝ (kalZ A B C 3) =
      Module.finrank ℝ U := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ dotPerp (R ⊓ U)) (R ⊓ U)
    rw [← hU.1, disjoint_iff.mp hU.2, finrank_bot, add_zero] at this
    rw [add_comm]
    exact this.symm
  have e2 := Submodule.finrank_add_eq_of_isCompl (isCompl_dotPerp (R ⊔ U))
  have e4 := Submodule.finrank_sup_add_finrank_inf_eq R U
  rw [Module.finrank_fin_fun] at e2
  have e2' : Module.finrank ℝ (R ⊔ U : Submodule ℝ (Fin n → ℝ)) +
      Module.finrank ℝ (kalZ A B C 2) = n := e2
  have e4' : Module.finrank ℝ (R ⊔ U : Submodule ℝ (Fin n → ℝ)) +
      Module.finrank ℝ (kalZ A B C 1) = Module.finrank ℝ R + Module.finrank ℝ U := e4
  refine ⟨e0, e3, ?_⟩
  omega

/-- Helper (no book label, l15:thm:kalman): membership in an index range. -/
lemma mem_idxSet {lo hi : ℕ} {i : Fin n} : i ∈ (idxSet lo hi : Finset (Fin n)) ↔
    lo ≤ (i : ℕ) ∧ (i : ℕ) < hi := by
  simp [idxSet]

/-- Helper (no book label, l15:thm:kalman): the index range `lo ≤ i < hi` has `hi - lo`
elements when `hi ≤ n`. -/
lemma card_idxSet {lo hi : ℕ} (hhi : hi ≤ n) :
    (idxSet lo hi : Finset (Fin n)).card = hi - lo := by
  rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext x
  simp only [Finset.mem_map, mem_idxSet, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩

/-- Helper (no book label, l15:thm:kalman): if the columns `pⱼ`, `j ∈ J`, of an invertible `P`
lie in `Z` and `|J| = dim Z`, then every `v ∈ Z` has `P⁻¹v` supported in `J`. -/
lemma inv_mulVec_apply_eq_zero_of_notMem (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (J :
    Finset (Fin n))
    (Z : Submodule ℝ (Fin n → ℝ)) (hJ : ∀ j ∈ J, (fun i => P i j) ∈ Z)
    (hcard : J.card = Module.finrank ℝ Z) {v : Fin n → ℝ} (hv : v ∈ Z) {i : Fin n}
    (hi : i ∉ J) : (P⁻¹ *ᵥ v) i = 0 := by
  classical
  set b : J → (Fin n → ℝ) := fun j => fun i => P i j with hb
  have hli : LinearIndependent ℝ b := by
    have := Matrix.linearIndependent_cols_of_det_ne_zero hP.ne_zero
    exact this.comp (fun j : J => (j : Fin n)) Subtype.val_injective
  have hspan : Submodule.span ℝ (Set.range b) = Z := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hJ j j.2
    · rw [finrank_span_eq_card hli, Fintype.card_coe, hcard]
  rw [← hspan] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  have hcol : ∀ j : J, P⁻¹ *ᵥ b j = Pi.single (j : Fin n) 1 := by
    intro j
    have : b j = P *ᵥ Pi.single (j : Fin n) 1 := by
      ext k; simp [hb, Matrix.mulVec_single]
    rw [this, mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, one_mulVec]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mulVec_smul, hcol, Pi.smul_apply, Pi.single_apply, ite_eq_right]
  · simp
  · rintro rfl; exact hi j.2

/-- Helper (no book label, l15:thm:kalman): the four Kalman index blocks are the consecutive
ranges of lengths `n₁, n₂, n₃, n₄`. -/
lemma kalIdx_eq_idxSet_of_finrank (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {d₀ d₁ d₂ d₃ : ℕ}
    (h₀ : Module.finrank ℝ (kalZ A B C 0) = d₀) (h₁ : Module.finrank ℝ (kalZ A B C 1) = d₁)
    (h₂ : Module.finrank ℝ (kalZ A B C 2) = d₂) (h₃ : Module.finrank ℝ (kalZ A B C 3) = d₃) :
    kalIdx A B C 0 = idxSet 0 d₀ ∧ kalIdx A B C 1 = idxSet d₀ (d₀ + d₁) ∧
    kalIdx A B C 2 = idxSet (d₀ + d₁) (d₀ + d₁ + d₂) ∧
    kalIdx A B C 3 = idxSet (d₀ + d₁ + d₂) (d₀ + d₁ + d₂ + d₃) := by
  subst h₀ h₁ h₂ h₃
  simp [kalIdx, Finset.sum_filter, Fin.sum_univ_four, add_assoc]

/-- Helper (no book label, l15:thm:kalman): the Kalman index blocks partition `{0, …, n-1}`
and have sizes `nᵣ = dim Zᵣ`. -/
lemma kalIdx_partition (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ r : Fin 4, (kalIdx A B C r).card = Module.finrank ℝ (kalZ A B C r)) ∧
    (∀ i : Fin n, ∃ r : Fin 4, i ∈ kalIdx A B C r) ∧
    (∀ r r' : Fin 4, r ≠ r' → ∀ i ∈ kalIdx A B C r, i ∉ kalIdx A B C r') := by
  obtain ⟨-, -, e⟩ := finrank_kalZ A B C
  obtain ⟨k0, k1, k2, k3⟩ := kalIdx_eq_idxSet_of_finrank A B C rfl rfl rfl rfl
  have hc : ∀ r : Fin 4, (kalIdx A B C r).card = Module.finrank ℝ (kalZ A B C r) := by
    intro r
    fin_cases r
    · change (kalIdx A B C 0).card = Module.finrank ℝ (kalZ A B C 0)
      rw [k0, card_idxSet (by omega)]; omega
    · change (kalIdx A B C 1).card = Module.finrank ℝ (kalZ A B C 1)
      rw [k1, card_idxSet (by omega)]; omega
    · change (kalIdx A B C 2).card = Module.finrank ℝ (kalZ A B C 2)
      rw [k2, card_idxSet (by omega)]; omega
    · change (kalIdx A B C 3).card = Module.finrank ℝ (kalZ A B C 3)
      rw [k3, card_idxSet (by omega)]; omega
  refine ⟨hc, ?_⟩
  generalize Module.finrank ℝ (kalZ A B C 0) = d₀ at e k0 k1 k2 k3
  generalize Module.finrank ℝ (kalZ A B C 1) = d₁ at e k0 k1 k2 k3
  generalize Module.finrank ℝ (kalZ A B C 2) = d₂ at e k0 k1 k2 k3
  generalize Module.finrank ℝ (kalZ A B C 3) = d₃ at e k0 k1 k2 k3
  refine ⟨fun i => ?_, fun r r' h i hi => ?_⟩
  · have := i.2
    by_cases h0 : (i : ℕ) < d₀
    · exact ⟨0, by rw [k0, mem_idxSet]; omega⟩
    by_cases h1 : (i : ℕ) < d₀ + d₁
    · exact ⟨1, by rw [k1, mem_idxSet]; omega⟩
    by_cases h2 : (i : ℕ) < d₀ + d₁ + d₂
    · exact ⟨2, by rw [k2, mem_idxSet]; omega⟩
    · exact ⟨3, by rw [k3, mem_idxSet]; omega⟩
  · fin_cases r <;> fin_cases r' <;> simp at h <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
      first
      | rw [k0] at hi | rw [k1] at hi | rw [k2] at hi | rw [k3] at hi
    all_goals first | rw [k0] | rw [k1] | rw [k2] | rw [k3]
    all_goals rw [mem_idxSet] at hi ⊢; omega

/-- Helper (no book label, l15:thm:kalman (i), (ii)): a diagonal block `(M_{TT}, N_T)` is
controllable when the rows outside `S ⊇ T` of every `MᵏN` vanish, `M_{T, S∖T} = 0`, and every
row vector annihilating all `MᵏN` vanishes on `T`. -/
lemma controllableOn_blk (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin n) (Fin m) ℝ)
    (S T : Finset (Fin n)) (h₁ : ∀ k : ℕ, ∀ i ∉ S, ∀ l, (M ^ k * N) i l = 0)
    (h₂ : ∀ i ∈ T, ∀ j ∈ S, j ∉ T → M i j = 0)
    (h₃ : ∀ ζ : Fin n → ℝ, (∀ k : ℕ, ζ ᵥ* (M ^ k * N) = 0) → ∀ j ∈ T, ζ j = 0)
    {τ : ℝ} (hτ : 0 < τ) : ControllableOn (blk T T M) (rowsOf T N) τ := by
  set e := T.orderEmbOfFin rfl with he
  have hsum : ∀ f : Fin n → ℝ, ∑ j ∈ T, f j = ∑ b, f (e b) := by
    intro f
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ T rfl]
    rw [Finset.sum_map]
    rfl
  have key : ∀ k : ℕ, rowsOf T (M ^ k * N) = blk T T M ^ k * rowsOf T N := by
    intro k
    induction k with
    | zero => ext a l; simp [rowsOf]
    | succ k ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← ih]
      ext a l
      change ∑ j, M (e a) j * (M ^ k * N) j l = ∑ b, M (e a) (e b) * (M ^ k * N) (e b) l
      rw [← Finset.sum_subset (Finset.subset_univ T), hsum]
      · intro j _ hj
        by_cases hjS : j ∈ S
        · rw [h₂ _ (Finset.orderEmbOfFin_mem T rfl a) j hjS hj, zero_mul]
        · rw [h₁ k j hjS l, mul_zero]
  rw [controllableOn_iff_vecMul _ _ hτ]
  intro η hη
  set E : Matrix (Fin T.card) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id
  have hE : ∀ X : Matrix (Fin n) (Fin m) ℝ, E * X = rowsOf T X := by
    intro X
    ext a l
    simp only [E, rowsOf, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hξ := h₃ (η ᵥ* E) fun k => by rw [vecMul_vecMul, hE, key, hη]
  ext a
  have := hξ (e a) (Finset.orderEmbOfFin_mem T rfl a)
  simp only [E, vecMul, dotProduct, Matrix.submatrix_apply, id, Matrix.one_apply] at this
  simpa [e.injective.eq_iff] using this

/-- Helper (no book label, l15:def:stabilizable): the block of `M` on all indices has the
spectrum of `M`. -/
lemma spectrum_toℂ_blk_univ (M : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℂ (toℂ (blk (idxSet 0 n) (idxSet 0 n) M)) = spectrum ℂ (toℂ M) := by
  set s : Finset (Fin n) := idxSet 0 n with hsdef
  have hs : s = Finset.univ := by
    ext i
    simp [s, idxSet]
  have hc : s.card = n := by rw [hs, Finset.card_univ, Fintype.card_fin]
  have hbij : Function.Bijective (s.orderEmbOfFin rfl) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨(s.orderEmbOfFin rfl).injective, by simp [hc]⟩
  let σ : Fin s.card ≃ Fin n := Equiv.ofBijective _ hbij
  have : toℂ (blk s s M) = Matrix.reindexAlgEquiv ℂ ℂ σ.symm (toℂ M) := by
    ext i j
    simp [blk, toℂ, Matrix.coe_reindexAlgEquiv, σ]
  rw [this, AlgEquiv.spectrum_eq]

/-- Helper (no book label, l15:def:stabilizable): a block on an empty index range has empty
spectrum (an empty matrix is Hurwitz). -/
lemma spectrum_toℂ_blk_eq_empty (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : n ≤ k) :
    spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) M)) = ∅ := by
  have hc : (idxSet k n : Finset (Fin n)).card = 0 := by
    rw [Finset.card_eq_zero]
    ext i
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and, not_lt]
    intro h
    have := i.2
    omega
  have : IsEmpty (Fin (idxSet k n : Finset (Fin n)).card) := by
    rw [hc]
    infer_instance
  ext μ
  simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
  exact isUnit_of_subsingleton _

/-- Helper (no book label, l15:thm:dt): a controllable pair is controllable in discrete time in
some number of steps. -/
lemma exists_controllableIn_of_controllableOn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (h : ControllableOn A B 1) : ∃ N : ℕ, ControllableIn A B N :=
  (dt_reachable_iff_rank_ctrb A B).1.2 ((controllableOn_iff_rank_ctrb A B one_pos).1 h)

/-- Helper (no book label, l15:thm:dt): an observable pair is observable in discrete time in some
number of steps. -/
lemma exists_observableIn_of_observableOn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ)
    (h : ObservableOn A C 1) : ∃ N : ℕ, ObservableIn A C N :=
  (dt_observable_iff A C).2.2.2.1.2 ((observableOn_iff_rank A C one_pos).1 h)

/-- Helper (no book label, l15:thm:dt): `(P⁻¹AP)ʲ = P⁻¹AʲP`. -/
lemma inv_mul_mul_pow (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : ℕ) :
    (P⁻¹ * A * P) ^ j = P⁻¹ * A ^ j * P := by
  induction j with
  | zero => simp [Matrix.nonsing_inv_mul _ hP]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP]

/-- Helper (no book label, l15:thm:kalman): when `n₁ + n₂ + n₃ + n₄ = n`, the four Kalman blocks
cover all indices. -/
lemma mem_kalIdx_of_finrank_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ)
    (hsum : Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) +
      Module.finrank ℝ (kalZ A B C 2) + Module.finrank ℝ (kalZ A B C 3) = n) (i : Fin n) :
    i ∈ kalIdx A B C 0 ∨ i ∈ kalIdx A B C 1 ∨ i ∈ kalIdx A B C 2 ∨ i ∈ kalIdx A B C 3 := by
  simp only [kalIdx, idxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_filter,
    Fin.sum_univ_four]
  simp
  have := i.2
  omega

/-- Helper (no book label, l15:pro:generic): along the segment `(A + tΔA, B + tΔB)` the
controllability matrix is the evaluation at `t` of a polynomial matrix. -/
lemma ctrbMatrix_add_smul_eq_map_eval (A ΔA : Matrix (Fin n) (Fin n) ℝ) (B ΔB : Matrix (Fin n) (Fin
    m) ℝ)
    (t : ℝ) :
    (Matrix.of fun i (q : Fin n × Fin m) =>
      ((A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔA.map Polynomial.C) ^ (q.1 : ℕ) *
        (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔB.map Polynomial.C)) i q.2).map
        (Polynomial.evalRingHom t) = ctrbMatrix (A + t • ΔA) (B + t • ΔB) := by
  have hA : (A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔA.map Polynomial.C).map
      (Polynomial.evalRingHom t) = A + t • ΔA := by
    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]; simp [mul_comm t]
  have hB : (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔB.map Polynomial.C).map
      (Polynomial.evalRingHom t) = B + t • ΔB := by
    ext i j; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]; simp [mul_comm t]
  have hk : ∀ k : ℕ, ((A.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔA.map Polynomial.C)
      ^ k * (B.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • ΔB.map Polynomial.C)).map
      (Polynomial.evalRingHom t) = (A + t • ΔA) ^ k * (B + t • ΔB) := by
    intro k
    rw [Matrix.map_mul, hB, ← hA]
    congr 1
    exact map_pow (Polynomial.evalRingHom t).mapMatrix _ k
  ext i q
  have := congrFun (congrFun (hk q.1) i) q.2
  simpa [ctrbMatrix] using this

/-- Helper (no book label, l15:thm:kalman): the four Kalman index blocks are consecutive ranges
of lengths `n₁, n₂, n₃, n₄`. -/
lemma kalIdx_eq_idxSet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
    kalIdx A B C 0 = idxSet 0 (d 0) ∧ kalIdx A B C 1 = idxSet (d 0) (d 0 + d 1) ∧
    kalIdx A B C 2 = idxSet (d 0 + d 1) (d 0 + d 1 + d 2) ∧
    kalIdx A B C 3 = idxSet (d 0 + d 1 + d 2) (d 0 + d 1 + d 2 + d 3) := by
  simp [kalIdx, Finset.sum_filter, Fin.sum_univ_four]

/-- Helper (no book label, l15:thm:io): `(P⁻¹AP)ʲ = P⁻¹AʲP`. -/
lemma similarity_pow (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (j : ℕ) :
    (P⁻¹ * A * P) ^ j = P⁻¹ * A ^ j * P := by
  induction j with
  | zero => simp [Matrix.nonsing_inv_mul _ hP]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc P⁻¹ * A ^ j * P * (P⁻¹ * A * P) = P⁻¹ * A ^ j * (P * P⁻¹) * A * P := by
          simp only [Matrix.mul_assoc]
      _ = P⁻¹ * (A ^ j * A) * P := by
          rw [Matrix.mul_nonsing_inv _ hP]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- `l15:def:subspaces` The reachable subspace `ℛ(A, B)` is the range of the controllability
matrix and the unobservable subspace `𝓝(A, C)` is the nullspace of the observability matrix
(`reachSub`, `unobsSub`, unfolded). -/
theorem subspaces_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    reachSub A B = LinearMap.range (ctrbMatrix A B).mulVecLin ∧
    unobsSub A C = LinearMap.ker (obsMatrix A C).mulVecLin := by
  exact ⟨rfl, rfl⟩

/-- `l15:pro:extremal` (part: i) `ℛ(𝒞)` is the smallest `A`-invariant subspace containing
`ℛ(B)`: it is `A`-invariant, it contains the columns of `B`, and every `A`-invariant subspace
containing `ℛ(B)` contains it. -/
theorem reachSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ x ∈ reachSub A B, A *ᵥ x ∈ reachSub A B) ∧
    (∀ j : Fin m, (fun i => B i j) ∈ reachSub A B) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      LinearMap.range B.mulVecLin ≤ V → reachSub A B ≤ V := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨v, rfl⟩
    change A *ᵥ (ctrbMatrix A B *ᵥ v) ∈ LinearMap.range (ctrbMatrix A B).mulVecLin
    rw [ctrbMatrix_mulVec_eq_sum, mulVec_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    exact pow_mul_mulVec_mem_range A B _ _
  · intro j
    have h := pow_mul_mulVec_mem_range A B 0 (Pi.single j 1)
    rw [pow_zero, Matrix.one_mul, mulVec_single_one] at h
    exact h
  · intro V hV hB
    rintro x ⟨v, rfl⟩
    change ctrbMatrix A B *ᵥ v ∈ V
    rw [ctrbMatrix_mulVec_eq_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have key : ∀ (l : ℕ) (w : Fin m → ℝ), (A ^ l * B) *ᵥ w ∈ V := by
      intro l
      induction l with
      | zero => intro w; rw [pow_zero, Matrix.one_mul]; exact hB ⟨w, rfl⟩
      | succ l ih =>
        intro w; rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]; exact hV _ (ih w)
    exact key _ _

/-- `l15:pro:extremal` (part: ii) `𝓝(𝒪)` is the largest `A`-invariant subspace contained in
`𝓝(C)`: it is `A`-invariant, `C` vanishes on it, and every `A`-invariant subspace on which `C`
vanishes is contained in it. -/
theorem unobsSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ x ∈ unobsSub A C, A *ᵥ x ∈ unobsSub A C) ∧
    (∀ x ∈ unobsSub A C, C *ᵥ x = 0) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      (∀ x ∈ V, C *ᵥ x = 0) → V ≤ unobsSub A C := by
  have hmem : ∀ x, x ∈ unobsSub A C ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := fun x =>
    obsMatrix_mulVec_eq_zero_iff A C x
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hmem] at hx ⊢
    intro k
    have := hx (k + 1)
    rwa [pow_succ, ← mulVec_mulVec] at this
  · intro x hx
    have := (hmem x).mp hx 0
    rwa [pow_zero, one_mulVec] at this
  · intro V hV hC x hx
    rw [hmem]
    intro k
    have key : ∀ l : ℕ, A ^ l *ᵥ x ∈ V := by
      intro l
      induction l with
      | zero => rw [pow_zero, one_mulVec]; exact hx
      | succ l ih => rw [pow_succ', ← mulVec_mulVec]; exact hV _ ih
    exact hC _ (key k)

/-- Helper (no book label, l15:thm:ctrb): the controllability decomposition for every
`k = dim ℛ(𝒞) ≤ n`, including the trivial cases `k = 0` and `k = n`. -/
lemma ctrb_decomposition_of_le (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachSub A B) = k) (hkn : k ≤ n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let B₁ := rowsOf (idxSet 0 k) Bhat
    (idxSet 0 k : Finset (Fin n)).card = k ∧ (idxSet k n : Finset (Fin n)).card = n - k ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), 0 ≤ t → Admissible t u →
      P⁻¹ *ᵥ finalState A B t x₀ u = finalState Ahat Bhat t (P⁻¹ *ᵥ x₀) u) ∧
    (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ahat i j = 0) ∧
    (∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bhat i l = 0) ∧
    (ctrbMatrix A₁₁ B₁).rank = k ∧
    ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T := by
  intro Ahat Bhat A₁₁ B₁
  obtain ⟨hPu, hcol⟩ := hP
  have hcol' : ∀ j : Fin n, (j : ℕ) < k → (fun i => P i j) ∈ reachSub A B := fun j hj =>
    hcol j (hk ▸ hj)
  have hzero := inv_mulVec_apply_eq_zero_of_first_cols_mem (reachSub A B) P hPu k hk hkn hcol'
  obtain ⟨hinv, hBcol, -⟩ := reachSub_extremal A B
  have hc1 : (idxSet 0 k : Finset (Fin n)).card = k := by
    rw [idxSet_card 0 k hkn, Nat.sub_zero]
  have hc2 : (idxSet k n : Finset (Fin n)).card = n - k := idxSet_card k n le_rfl
  have hA21 : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ahat i j = 0 := by
    intro i j hi hj
    have : Ahat i j = (P⁻¹ *ᵥ (A *ᵥ fun r => P r j)) i := by
      simp only [Ahat, mulVec_mulVec]; rfl
    rw [this]
    exact hzero _ (hinv _ (hcol' j hj)) i hi
  have hB2 : ∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bhat i l = 0 := by
    intro i l hi
    have : Bhat i l = (P⁻¹ *ᵥ fun r => B r l) i := rfl
    rw [this]
    exact hzero _ (hBcol l) i hi
  let e := (idxSet 0 k : Finset (Fin n)).orderEmbOfFin rfl
  have he : ∀ a, ((e a : Fin n) : ℕ) = a := fun a => by
    rw [idxSet_orderEmbOfFin_val 0 k hkn a, Nat.zero_add]
  have hek : ∀ a, ((e a : Fin n) : ℕ) < k := fun a => by
    rw [he]; exact lt_of_lt_of_eq a.2 hc1
  have hblk : ∀ j : ℕ, (∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → (Ahat ^ j * Bhat) i l = 0) ∧
      ∀ a l, (Ahat ^ j * Bhat) (e a) l = (A₁₁ ^ j * B₁) a l := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, Matrix.one_mul]
      exact ⟨hB2, fun a l => rfl⟩
    | succ j ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hsum : ∀ i l, (Ahat ^ (j + 1) * Bhat) i l =
          ∑ b, Ahat i (e b) * (A₁₁ ^ j * B₁) b l := by
        intro i l
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply,
          sum_eq_sum_orderEmbOfFin_of_eq_zero (idxSet 0 k : Finset (Fin n))]
        · exact Finset.sum_congr rfl fun b _ => congrArg _ (ih2 b l)
        · intro r hr
          have : k ≤ (r : ℕ) := by
            simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            omega
          rw [ih1 r l this, mul_zero]
      refine ⟨fun i l hi => ?_, fun a l => ?_⟩
      · rw [hsum]
        exact Finset.sum_eq_zero fun b _ => by rw [hA21 i (e b) hi (hek b), zero_mul]
      · rw [hsum, pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
        rfl
  have hctrl : ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T := by
    intro T hT
    rw [controllableOn_iff_vecMul _ _ hT]
    intro x hx
    let y : Fin n → ℝ := x ᵥ* (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id
    have hy : ∀ b, y (e b) = x b := by
      intro b
      simp [y, vecMul, dotProduct, Matrix.one_apply, e.injective.eq_iff]
    have hyM : ∀ M : Matrix (Fin n) (Fin m) ℝ, y ᵥ* M = x ᵥ* M.submatrix e id := by
      intro M
      rw [vecMul_vecMul]
      congr 1
      ext a l
      simp [Matrix.mul_apply, Matrix.one_apply]
    have hy0 : y ᵥ* ctrbMatrix Ahat Bhat = 0 := by
      rw [vecMul_ctrbMatrix_eq_zero_iff]
      intro j
      rw [hyM]
      have : (Ahat ^ j * Bhat).submatrix e id = A₁₁ ^ j * B₁ := by
        ext a l
        exact (hblk j).2 a l
      rw [this, hx j]
    have hsim : ctrbMatrix Ahat Bhat = P⁻¹ * ctrbMatrix A B := ctrbMatrix_similarity A B P hPu
    rw [hsim, ← vecMul_vecMul] at hy0
    ext b
    obtain ⟨w, hw⟩ := hcol' (e b) (hek b)
    have h1 : (y ᵥ* P⁻¹) ⬝ᵥ (fun i => P i (e b)) = 0 := by
      rw [← hw, mulVecLin_apply, dotProduct_mulVec, hy0, zero_dotProduct]
    have h2 : (y ᵥ* P⁻¹) ⬝ᵥ (fun i => P i (e b)) = y (e b) := by
      rw [show (y ᵥ* P⁻¹) ⬝ᵥ (fun i => P i (e b)) = ((y ᵥ* P⁻¹) ᵥ* P) (e b) from rfl,
        vecMul_vecMul, nonsing_inv_mul P hPu, vecMul_one]
    rw [← hy, ← h2, h1]
    rfl
  refine ⟨hc1, hc2, ?_, hA21, hB2, ?_, hctrl⟩
  · intro t x₀ u _ _
    change P⁻¹ *ᵥ _ = finalState (P⁻¹ * A * P) (P⁻¹ * B) _ _ _
    rw [finalState_similarity A B P hPu, mulVec_mulVec, mul_nonsing_inv P hPu, one_mulVec]
  · rw [(controllableOn_iff_rank_ctrb A₁₁ B₁ one_pos).mp (hctrl 1 one_pos), hc1]

/-- `l15:thm:ctrb` Controllability decomposition. Let `dim ℛ(𝒞) = k`, `0 < k < n`, and let `P`
be the matrix of a basis of `ℝⁿ` whose first `k` vectors form a basis of `ℛ(𝒞)`. Then
`z = P⁻¹x` turns `ẋ = Ax + Bu` into `ż = Âz + B̂u`, `Â = P⁻¹AP`, `B̂ = P⁻¹B`; the blocks
`z₁ ∈ ℝᵏ`, `z₂ ∈ ℝ^{n-k}` have sizes `k`, `n - k`; `A₂₁ = 0` and `B₂ = 0`; and `(A₁₁, B₁)` is
controllable: `rank [B₁  A₁₁B₁  ⋯  A₁₁^{k-1}B₁] = k`.
DECISION: "the system becomes" is stated on the variation-of-constants solution: for every
`t ≥ 0`, initial state and admissible input, `P⁻¹x(t)` is the state of the new system from
`P⁻¹x(0)`. DECISION: the zero blocks are stated entrywise (`i ≥ k`, `j < k`). -/
theorem ctrb_decomposition (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachSub A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let B₁ := rowsOf (idxSet 0 k) Bhat
    (idxSet 0 k : Finset (Fin n)).card = k ∧ (idxSet k n : Finset (Fin n)).card = n - k ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), 0 ≤ t → Admissible t u →
      P⁻¹ *ᵥ finalState A B t x₀ u = finalState Ahat Bhat t (P⁻¹ *ᵥ x₀) u) ∧
    (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ahat i j = 0) ∧
    (∀ (i : Fin n) (l : Fin m), k ≤ (i : ℕ) → Bhat i l = 0) ∧
    (ctrbMatrix A₁₁ B₁).rank = k ∧
    ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T := by
  have _ := hk0 -- `0 < k` is not needed: the argument works for every `k ≤ n`
  exact ctrb_decomposition_of_le A B k hk hkn.le P hP

/-- `l15:cor:ctrbmodes` Uncontrollable modes. In the setting of `l15:thm:ctrb`, for every
`s ∈ ℂ`: `rank [sI - A, B] = k + rank (sI - A₂₂)`; hence `rank [sI - A, B] < n` iff
`s ∈ σ(A₂₂)`, with rank deficiency the geometric multiplicity `dim 𝓝(sI - A₂₂)`; `σ(A₂₂)` does
not depend on the choice of `P`; and `det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`.
DECISION: ranks over `ℂ` (pbh-matrix); the determinant identity is the factorization of
characteristic polynomials. -/
theorem ctrb_modes (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (hk : Module.finrank ℝ (reachSub A B) = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P) :
    let Ahat := P⁻¹ * A * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let A₂₂ := blk (idxSet k n) (idxSet k n) Ahat
    (∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank =
      k + (s • 1 - toℂ A₂₂).rank) ∧
    (∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank < n ↔
      s ∈ spectrum ℂ (toℂ A₂₂)) ∧
    (∀ s : ℂ, n - (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - toℂ A₂₂).mulVecLin)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P' →
      spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
        spectrum ℂ (toℂ A₂₂)) ∧
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  dsimp only
  obtain ⟨_, hc2, -, hA21, -, -, -⟩ := ctrb_decomposition A B k hk hk0 hkn P hP
  have key : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P' → ∀ s : ℂ,
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank =
        k + (s • 1 - toℂ (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))).rank := by
    intro P' hP' s
    obtain ⟨_, hc2', -, hA21', hB2', -, hctrl'⟩ :=
      ctrb_decomposition A B k hk hk0 hkn P' hP'
    rw [← rank_pbh_similarity A B P' hP'.1 s]
    have hpbh : ∀ x, x ᵥ* blk (idxSet 0 k) (idxSet 0 k) (toℂ (P'⁻¹ * A * P')) = s • x →
        x ᵥ* rowsOf (idxSet 0 k) (toℂ (P'⁻¹ * B)) = 0 → x = 0 := by
      intro x h1 h2
      by_contra hx
      exact (not_controllableOn_iff_exists_left_eigvec _ _ one_pos).mpr ⟨x, s, hx, h1, h2⟩
        (hctrl' 1 one_pos)
    have hL := finrank_ker_pbh_transpose_eq_blk k hkn.le (toℂ (P'⁻¹ * A * P')) (toℂ (P'⁻¹ * B)) s
      (fun i j hi hj => by simp [toℂ, hA21' i j hi hj])
      (fun i l hi => by simp [toℂ, hB2' i l hi]) hpbh
    have h1 := rank_add_finrank_ker_transpose_mulVecLin
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ (P'⁻¹ * A * P')) (toℂ (P'⁻¹ * B)))
    have h2 := (rank_add_finrank_ker_transpose_mulVecLin
      (s • (1 : Matrix _ _ ℂ) - blk (idxSet k n) (idxSet k n) (toℂ (P'⁻¹ * A * P')))).trans hc2'
    change _ = k + (s • 1 - blk (idxSet k n) (idxSet k n) (toℂ (P'⁻¹ * A * P'))).rank
    omega
  have hnull : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank +
      Module.finrank ℂ (LinearMap.ker (s • (1 : Matrix _ _ ℂ) -
        toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin) = n - k := by
    intro s
    have h := LinearMap.finrank_range_add_finrank_ker
      (s • (1 : Matrix _ _ ℂ) - toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin
    rw [Module.finrank_fin_fun] at h
    exact h.trans hc2
  have hle : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank ≤ n - k := fun s => by
    have := hnull s; omega
  refine ⟨key P hP, fun s => ?_, fun s => ?_, fun P' hP' => ?_, ?_⟩
  · rw [key P hP s, mem_spectrum_iff_rank_lt]
    have := hle s
    omega
  · rw [key P hP s]
    have := hnull s
    omega
  · ext s
    rw [mem_spectrum_iff_rank_lt, mem_spectrum_iff_rank_lt]
    have := (key P' hP' s).symm.trans (key P hP s)
    omega
  · have hu := (Matrix.isUnit_iff_isUnit_det P).mpr hP.1
    have hconj := charpoly_units_conj' hu.unit A
    simp only [IsUnit.unit_spec] at hconj
    rw [← hconj]
    exact charpoly_eq_mul_blk_of_blockTriangular k _ hA21

/-- `l15:thm:obsv` Observability decomposition. Let `rank 𝒪 = k`, `0 < k < n`, and let `P` be
the matrix of a basis of `ℝⁿ` whose last `n - k` vectors form a basis of `𝓝(𝒪)`. Then
`z = P⁻¹x` turns `ẋ = Ax`, `y = Cx` into `ż = Âz`, `y = Ĉz`, `Â = P⁻¹AP`, `Ĉ = CP`; the blocks
have sizes `k`, `n - k`; `A₁₂ = 0` and `C₂ = 0`; and `(A₁₁, C₁)` is observable:
`rank [C₁; C₁A₁₁; …; C₁A₁₁^{k-1}] = k`.
DECISION: "the system becomes" is `P⁻¹e^{At}x₀ = e^{Ât}P⁻¹x₀` and `Cx = Ĉ(P⁻¹x)`; zero blocks
entrywise. -/
theorem obsv_decomposition (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (obsMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let Ahat := P⁻¹ * A * P
    let Chat := C * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let C₁ := colsOf (idxSet 0 k) Chat
    (idxSet 0 k : Finset (Fin n)).card = k ∧ (idxSet k n : Finset (Fin n)).card = n - k ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ), P⁻¹ *ᵥ (expm A t *ᵥ x₀) = expm Ahat t *ᵥ (P⁻¹ *ᵥ x₀)) ∧
    (∀ x : Fin n → ℝ, C *ᵥ x = Chat *ᵥ (P⁻¹ *ᵥ x)) ∧
    (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ahat i j = 0) ∧
    (∀ (l : Fin p) (j : Fin n), k ≤ (j : ℕ) → Chat l j = 0) ∧
    (obsMatrix A₁₁ C₁).rank = k ∧
    ∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T := by
  dsimp only
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, hQC⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨hc1, hc2, -, hA21, hB2, -, hctrl⟩ :=
    ctrb_decomposition Aᵀ Cᵀ k (hfin.trans hk) hk0 hkn (P⁻¹)ᵀ hQ
  rw [hQA] at hA21 hctrl
  rw [hQC] at hB2 hctrl
  have hobs : ∀ T : ℝ, 0 < T → ObservableOn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
      (colsOf (idxSet 0 k) (C * P)) T :=
    fun T hT => (observableOn_iff_controllableOn _ _ hT).mpr (hctrl T hT)
  refine ⟨hc1, hc2, fun t x₀ => ?_, fun x => ?_, fun i j hi hj => hA21 j i hj hi,
    fun l j hj => hB2 j l hj, ?_, hobs⟩
  · rw [expm_similarity A P hP.1]
    simp only [mulVec_mulVec]
    rw [Matrix.mul_assoc (P⁻¹ * expm A t) P P⁻¹, mul_nonsing_inv P hP.1, Matrix.mul_one]
  · rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv P hP.1, Matrix.mul_one]
  · rw [(observableOn_iff_rank _ _ one_pos).mp (hobs 1 one_pos), hc1]

/-- `l15:cor:obsvmodes` Unobservable modes. In the setting of `l15:thm:obsv`, for every
`s ∈ ℂ`: `rank [sI - A; C] = k + rank (sI - A₂₂)`; the PBH test fails exactly at
`s ∈ σ(A₂₂)`, with rank deficiency the geometric multiplicity; `σ(A₂₂)` does not depend on `P`;
`det(sI - A) = det(sI - A₁₁) det(sI - A₂₂)`. -/
theorem obsv_modes (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (hk : (obsMatrix A C).rank = k) (hk0 : 0 < k) (hkn : k < n)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P) :
    let Ahat := P⁻¹ * A * P
    let A₁₁ := blk (idxSet 0 k) (idxSet 0 k) Ahat
    let A₂₂ := blk (idxSet k n) (idxSet k n) Ahat
    (∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank =
      k + (s • 1 - toℂ A₂₂).rank) ∧
    (∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n ↔
      s ∈ spectrum ℂ (toℂ A₂₂)) ∧
    (∀ s : ℂ, n - (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank =
      Module.finrank ℂ (LinearMap.ker (s • 1 - toℂ A₂₂).mulVecLin)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P' →
      spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P'⁻¹ * A * P'))) =
        spectrum ℂ (toℂ A₂₂)) ∧
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly := by
  dsimp only
  obtain ⟨hfin, hQ⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P hP
  obtain ⟨hQA, -⟩ := similarity_transpose_inv A C P hP.1
  obtain ⟨h1, h2, -, h4, h5⟩ := ctrb_modes Aᵀ Cᵀ k (hfin.trans hk) hk0 hkn (P⁻¹)ᵀ hQ
  have hT : ∀ (lo hi : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      blk (idxSet lo hi) (idxSet lo hi) Mᵀ = (blk (idxSet lo hi) (idxSet lo hi) M)ᵀ :=
    fun _ _ _ => rfl
  have hrkT : ∀ {r : ℕ} (N : Matrix (Fin r) (Fin r) ℝ) (s : ℂ),
      (s • (1 : Matrix (Fin r) (Fin r) ℂ) - toℂ Nᵀ).rank =
        (s • (1 : Matrix (Fin r) (Fin r) ℂ) - toℂ N).rank := by
    intro r N s
    rw [toℂ_transpose, ← rank_transpose, transpose_sub, transpose_smul, transpose_one,
      transpose_transpose]
  rw [hQA, hT] at h1 h2
  rw [hQA, hT, hT] at h5
  rw [charpoly_transpose, charpoly_transpose, charpoly_transpose] at h5
  have hc2 : (idxSet k n : Finset (Fin n)).card = n - k := idxSet_card k n le_rfl
  have hR : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank =
        k + (s • 1 - toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank := by
    intro s
    rw [rank_fromRows_eq, h1 s, hrkT]
  have hnull : ∀ s : ℂ, (s • (1 : Matrix _ _ ℂ) -
      toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).rank +
      Module.finrank ℂ (LinearMap.ker (s • (1 : Matrix _ _ ℂ) -
        toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin) = n - k := by
    intro s
    have h := LinearMap.finrank_range_add_finrank_ker
      (s • (1 : Matrix _ _ ℂ) - toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))).mulVecLin
    rw [Module.finrank_fin_fun] at h
    exact h.trans hc2
  refine ⟨hR, fun s => ?_, fun s => ?_, fun P' hP' => ?_, h5⟩
  · rw [rank_fromRows_eq, h2 s, spectrum_toℂ_transpose]
  · rw [hR s]
    have := hnull s
    omega
  · obtain ⟨-, hQ'⟩ := isCtrbBasis_transpose_of_isObsvBasis A C P' hP'
    obtain ⟨hQA', -⟩ := similarity_transpose_inv A C P' hP'.1
    have := h4 _ hQ'
    rw [hQA', hQA, hT, hT, spectrum_toℂ_transpose, spectrum_toℂ_transpose] at this
    exact this

/-- `l15:lem:intsum` (part: general) Intersections and sums of `A`-invariant subspaces are
`A`-invariant. -/
theorem invariant_inf_sup (A : Matrix (Fin n) (Fin n) ℝ) (M₁ M₂ : Submodule ℝ (Fin n → ℝ))
    (h₁ : ∀ x ∈ M₁, A *ᵥ x ∈ M₁) (h₂ : ∀ x ∈ M₂, A *ᵥ x ∈ M₂) :
    (∀ x ∈ M₁ ⊓ M₂, A *ᵥ x ∈ M₁ ⊓ M₂) ∧ (∀ x ∈ M₁ ⊔ M₂, A *ᵥ x ∈ M₁ ⊔ M₂) := by
  refine ⟨fun x hx => ⟨h₁ x hx.1, h₂ x hx.2⟩, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [mulVec_add]
  exact Submodule.add_mem_sup (h₁ a ha) (h₂ b hb)

/-- `l15:lem:intsum` (part: in particular) `ℛ(𝒞) ∩ 𝓝(𝒪)` and `ℛ(𝒞) + 𝓝(𝒪)` are
`A`-invariant. -/
theorem reach_unobs_invariant (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ x ∈ reachSub A B ⊓ unobsSub A C, A *ᵥ x ∈ reachSub A B ⊓ unobsSub A C) ∧
    (∀ x ∈ reachSub A B ⊔ unobsSub A C, A *ᵥ x ∈ reachSub A B ⊔ unobsSub A C) := by
  exact invariant_inf_sup A _ _ (reachSub_extremal A B).1 (unobsSub_extremal A C).1

/-- `l15:thm:kalman` (part: subspaces) `𝒱_r = Z₁ ⊕ Z₂`, `𝒱_uo = Z₂ ⊕ Z₄` and
`ℝⁿ = Z₁ ⊕ Z₂ ⊕ Z₃ ⊕ Z₄` (`kalZ`: index `r` is the book's `Z_{r+1}`). -/
theorem kalman_subspaces (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    reachSub A B = kalZ A B C 0 ⊔ kalZ A B C 1 ∧ Disjoint (kalZ A B C 0) (kalZ A B C 1) ∧
    unobsSub A C = kalZ A B C 1 ⊔ kalZ A B C 3 ∧ Disjoint (kalZ A B C 1) (kalZ A B C 3) ∧
    DirectSum.IsInternal (kalZ A B C) := by
  set R := reachSub A B
  set U := unobsSub A C
  have hR := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := R) inf_le_left
  have hU := inf_dotPerp_sup_eq_of_le (W := R ⊓ U) (X := U) inf_le_right
  have h0 : kalZ A B C 0 = R ⊓ dotPerp (R ⊓ U) := rfl
  have h1 : kalZ A B C 1 = R ⊓ U := rfl
  have h2 : kalZ A B C 2 = dotPerp (R ⊔ U) := rfl
  have h3 : kalZ A B C 3 = U ⊓ dotPerp (R ⊓ U) := rfl
  refine ⟨by rw [h0, h1]; exact hR.1, by rw [h0, h1]; exact hR.2, ?_, ?_, ?_⟩
  · rw [h1, h3, sup_comm]; exact hU.1
  · rw [h1, h3]; exact hU.2.symm
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum
    classical
    set w : Fin 4 → (Fin n → ℝ) := fun i => if i ∈ s then v i else 0 with hw
    have hwm : ∀ i, w i ∈ kalZ A B C i := by
      intro i
      by_cases hi : i ∈ s
      · simp only [hw, hi, ite_true]; exact hv i hi
      · simp only [hw, hi, ite_false]; exact Submodule.zero_mem _
    have hws : w 0 + w 1 + w 2 + w 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hsum, hw, Finset.sum_ite_mem, Finset.univ_inter]
    have m0 := hwm 0
    have m1 := hwm 1
    have m2 := hwm 2
    have m3 := hwm 3
    rw [h0] at m0
    rw [h1] at m1
    rw [h2] at m2
    rw [h3] at m3
    have e2 : w 2 = 0 := by
      refine eq_zero_of_mem_dotPerp ?_ m2
      have : w 2 = -(w 0 + w 1) + -w 3 := by
        rw [← sub_eq_zero, ← hws]; abel
      rw [this]
      exact Submodule.add_mem_sup (R.neg_mem (R.add_mem m0.1 m1.1)) (U.neg_mem m3.1)
    have e0 : w 0 = 0 := by
      refine eq_zero_of_mem_dotPerp (S := R ⊓ U) ⟨m0.1, ?_⟩ m0.2
      have : w 0 = -(w 1 + w 3) := by
        rw [eq_neg_iff_add_eq_zero, ← hws, e2]; abel
      rw [this]
      exact U.neg_mem (U.add_mem m1.2 m3.1)
    have e3 : w 3 = 0 := by
      refine eq_zero_of_mem_dotPerp ?_ m3.2
      have : w 3 = -w 1 := by
        rw [eq_neg_iff_add_eq_zero, ← hws, e2, e0]; abel
      rw [this]
      exact (R ⊓ U).neg_mem m1
    have e1 : w 1 = 0 := by
      rw [← hws, e0, e2, e3]; abel
    intro i hi
    have : w i = v i := by simp [hw, hi]
    rw [← this]
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  · refine eq_top_iff.mpr fun x _ => ?_
    have hx : x ∈ (R ⊔ U) ⊔ dotPerp (R ⊔ U) := by
      rw [(isCompl_dotPerp _).sup_eq_top]; trivial
    have hle : (R ⊔ U) ⊔ dotPerp (R ⊔ U) ≤ ⨆ i, kalZ A B C i := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [hR.1]
        exact sup_le (h0 ▸ le_iSup (kalZ A B C) 0) (h1 ▸ le_iSup (kalZ A B C) 1)
      · rw [hU.1]
        exact sup_le (h3 ▸ le_iSup (kalZ A B C) 3) (h1 ▸ le_iSup (kalZ A B C) 1)
      · exact h2 ▸ le_iSup (kalZ A B C) 2
    exact hle hx

/-- `l15:thm:kalman` (part: the form) In any basis formed by bases of `Z₁, Z₂, Z₃, Z₄` in this
order (`IsKalmanBasis`), `z = P⁻¹x` turns `ẋ = Ax + Bu`, `y = Cx` into `ż = Âz + B̂u`,
`y = Ĉz` with `Â = P⁻¹AP`, `B̂ = P⁻¹B`, `Ĉ = CP` and the zero pattern
`A₁₂ = A₁₄ = 0`, `A₃₁ = A₃₂ = A₃₄ = 0`, `A₄₁ = A₄₂ = 0`, `B₃ = B₄ = 0`, `C₂ = C₄ = 0`.
DECISION: block `r` of the book is `kalIdx A B C (r - 1)`; the zero blocks are stated
entrywise; "the system takes the form" as in `ctrb_decomposition`. -/
theorem kalman_form (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let Chat := C * P
    let I := kalIdx A B C
    let Z : Fin 4 → Fin 4 → Prop := fun r c => ∀ i ∈ I r, ∀ j ∈ I c, Ahat i j = 0
    (∀ r : Fin 4, (I r).card = Module.finrank ℝ (kalZ A B C r)) ∧
    (∀ (t : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ), 0 ≤ t → Admissible t u →
      P⁻¹ *ᵥ finalState A B t x₀ u = finalState Ahat Bhat t (P⁻¹ *ᵥ x₀) u) ∧
    (∀ x : Fin n → ℝ, C *ᵥ x = Chat *ᵥ (P⁻¹ *ᵥ x)) ∧
    Z 0 1 ∧ Z 0 3 ∧ Z 2 0 ∧ Z 2 1 ∧ Z 2 3 ∧ Z 3 0 ∧ Z 3 1 ∧
    (∀ i ∈ I 2, ∀ l : Fin m, Bhat i l = 0) ∧ (∀ i ∈ I 3, ∀ l : Fin m, Bhat i l = 0) ∧
    (∀ j ∈ I 1, ∀ l : Fin p, Chat l j = 0) ∧ (∀ j ∈ I 3, ∀ l : Fin p, Chat l j = 0) := by
  intro Ahat Bhat Chat I Z
  obtain ⟨hcard, -, hdis⟩ := kalIdx_partition A B C
  obtain ⟨hR, -, hU, -, -⟩ := kalman_subspaces A B C
  have hRinv := (reachSub_extremal A B).1
  have hBcol := (reachSub_extremal A B).2.1
  have hUinv := (unobsSub_extremal A C).1
  have hCU := (unobsSub_extremal A C).2.1
  have hWinv := (reach_unobs_invariant A B C).1
  have hsupp : ∀ r : Fin 4, ∀ v ∈ kalZ A B C r, ∀ i, i ∉ I r → (P⁻¹ *ᵥ v) i = 0 :=
    fun r v hv i hi => inv_mulVec_apply_eq_zero_of_notMem P hP.1 (I r) _ (hP.2 r) (hcard r) hv hi
  have hsupp2 : ∀ r r' : Fin 4, ∀ v ∈ kalZ A B C r ⊔ kalZ A B C r', ∀ i, i ∉ I r → i ∉ I r' →
      (P⁻¹ *ᵥ v) i = 0 := by
    intro r r' v hv i hi hi'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mulVec_add, Pi.add_apply, hsupp r a ha i hi, hsupp r' b hb i hi', add_zero]
  have hA : ∀ i j, Ahat i j = (P⁻¹ *ᵥ (A *ᵥ fun k => P k j)) i := by
    intro i j
    rw [mulVec_mulVec]
    rfl
  have hB : ∀ i l, Bhat i l = (P⁻¹ *ᵥ fun k => B k l) i := fun _ _ => rfl
  have hC : ∀ l j, Chat l j = (C *ᵥ fun k => P k j) l := fun _ _ => rfl
  have hcol : ∀ r, ∀ j ∈ I r, (fun k => P k j) ∈ kalZ A B C r := hP.2
  have hZ1 : ∀ j ∈ I 1, A *ᵥ (fun k => P k j) ∈ kalZ A B C 1 := fun j hj => hWinv _ (hcol 1 j hj)
  have hZ0 : ∀ j ∈ I 0, A *ᵥ (fun k => P k j) ∈ kalZ A B C 0 ⊔ kalZ A B C 1 := by
    intro j hj
    rw [← hR]
    exact hRinv _ (hcol 0 j hj).1
  have hZ3 : ∀ j ∈ I 3, A *ᵥ (fun k => P k j) ∈ kalZ A B C 1 ⊔ kalZ A B C 3 := by
    intro j hj
    rw [← hU]
    exact hUinv _ (hcol 3 j hj).1
  have hne : ∀ r r' : Fin 4, r ≠ r' → ∀ i ∈ I r, i ∉ I r' := hdis
  refine ⟨hcard, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x₀ u _ _
    rw [finalState_similarity A B P hP.1, mulVec_mulVec, Matrix.mul_nonsing_inv _ hP.1,
      one_mulVec]
  · intro x
    change C *ᵥ x = (C * P) *ᵥ (P⁻¹ *ᵥ x)
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP.1, Matrix.mul_one]
  · intro i hi j hj
    rw [hA]; exact hsupp 1 _ (hZ1 j hj) i (hne 0 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 1 3 _ (hZ3 j hj) i (hne 0 1 (by decide) i hi) (hne 0 3 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 0 1 _ (hZ0 j hj) i (hne 2 0 (by decide) i hi) (hne 2 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]; exact hsupp 1 _ (hZ1 j hj) i (hne 2 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 1 3 _ (hZ3 j hj) i (hne 2 1 (by decide) i hi) (hne 2 3 (by decide) i hi)
  · intro i hi j hj
    rw [hA]
    exact hsupp2 0 1 _ (hZ0 j hj) i (hne 3 0 (by decide) i hi) (hne 3 1 (by decide) i hi)
  · intro i hi j hj
    rw [hA]; exact hsupp 1 _ (hZ1 j hj) i (hne 3 1 (by decide) i hi)
  · intro i hi l
    rw [hB]
    refine hsupp2 0 1 _ ?_ i (hne 2 0 (by decide) i hi) (hne 2 1 (by decide) i hi)
    rw [← hR]; exact hBcol l
  · intro i hi l
    rw [hB]
    refine hsupp2 0 1 _ ?_ i (hne 3 0 (by decide) i hi) (hne 3 1 (by decide) i hi)
    rw [← hR]; exact hBcol l
  · intro j hj l
    rw [hC, hCU _ (hcol 1 j hj).2]; rfl
  · intro j hj l
    rw [hC, hCU _ (hcol 3 j hj).1]; rfl

/-- `l15:thm:kalman` (part: i, ii) In a Kalman basis: `([A₁₁, 0; A₂₁, A₂₂], [B₁; B₂])` and
`(A₁₁, B₁)` are controllable; `([A₁₁, A₁₃; 0, A₃₃], [C₁, C₃])` and `(A₁₁, C₁)` are
observable. -/
theorem kalman_pairs (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let Ahat := P⁻¹ * A * P
    let Bhat := P⁻¹ * B
    let Chat := C * P
    let I := kalIdx A B C
    (∀ T : ℝ, 0 < T → ControllableOn (blk (I 0 ∪ I 1) (I 0 ∪ I 1) Ahat)
      (rowsOf (I 0 ∪ I 1) Bhat) T) ∧
    (∀ T : ℝ, 0 < T → ControllableOn (blk (I 0) (I 0) Ahat) (rowsOf (I 0) Bhat) T) ∧
    (∀ T : ℝ, 0 < T → ObservableOn (blk (I 0 ∪ I 2) (I 0 ∪ I 2) Ahat)
      (colsOf (I 0 ∪ I 2) Chat) T) ∧
    (∀ T : ℝ, 0 < T → ObservableOn (blk (I 0) (I 0) Ahat) (colsOf (I 0) Chat) T) := by
  intro Ahat Bhat Chat I
  obtain ⟨hcard, hcov, hdis⟩ := kalIdx_partition A B C
  obtain ⟨hR, -, hU, -, -⟩ := kalman_subspaces A B C
  have hform := kalman_form A B C P hP
  have hRinv := (reachSub_extremal A B).1
  have hBcol := (reachSub_extremal A B).2.1
  have hUinv := (unobsSub_extremal A C).1
  have hCU := (unobsSub_extremal A C).2.1
  have hsupp : ∀ r : Fin 4, ∀ v ∈ kalZ A B C r, ∀ i, i ∉ I r → (P⁻¹ *ᵥ v) i = 0 :=
    fun r v hv i hi => inv_mulVec_apply_eq_zero_of_notMem P hP.1 (I r) _ (hP.2 r) (hcard r) hv hi
  have hsupp2 : ∀ r r' : Fin 4, ∀ v ∈ kalZ A B C r ⊔ kalZ A B C r', ∀ i, i ∉ I r → i ∉ I r' →
      (P⁻¹ *ᵥ v) i = 0 := by
    intro r r' v hv i hi hi'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    rw [mulVec_add, Pi.add_apply, hsupp r a ha i hi, hsupp r' b hb i hi', add_zero]
  have hcol : ∀ r, ∀ j ∈ I r, (fun k => P k j) ∈ kalZ A B C r := hP.2
  have hpow : ∀ k : ℕ, Ahat ^ k = P⁻¹ * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [Matrix.nonsing_inv_mul _ hP.1]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Ahat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
  have hinvpow : ∀ (V : Submodule ℝ (Fin n → ℝ)), (∀ x ∈ V, A *ᵥ x ∈ V) →
      ∀ k : ℕ, ∀ x ∈ V, A ^ k *ᵥ x ∈ V := by
    intro V hV k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [pow_succ', ← mulVec_mulVec]; exact hV _ (ih x hx)
  have hPe : ∀ j, P⁻¹ *ᵥ (fun k => P k j) = Pi.single j 1 := by
    intro j
    have : (fun k => P k j) = P *ᵥ Pi.single j 1 := by
      ext k; simp [Matrix.mulVec_single]
    rw [this, mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.1, one_mulVec]
  have hlast : ∀ i, i ∉ I 0 → i ∉ I 1 → i ∉ I 2 → i ∉ I 3 → False := by
    intro i h0 h1 h2 h3
    obtain ⟨r, hr⟩ := hcov i
    fin_cases r
    · exact h0 hr
    · exact h1 hr
    · exact h2 hr
    · exact h3 hr
  -- controllable side
  have c1 : ∀ k : ℕ, ∀ i ∉ I 0 ∪ I 1, ∀ l, (Ahat ^ k * Bhat) i l = 0 := by
    intro k i hi l
    rw [Finset.mem_union, not_or] at hi
    have : (Ahat ^ k * Bhat) i l = (P⁻¹ *ᵥ (A ^ k *ᵥ fun r => B r l)) i := by
      have hm : Ahat ^ k * Bhat = P⁻¹ * (A ^ k * B) := by
        rw [hpow]
        simp only [Bhat, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
      rw [hm, ← Matrix.mul_assoc, mulVec_mulVec]
      rfl
    rw [this]
    refine hsupp2 0 1 _ ?_ i hi.1 hi.2
    rw [← hR]
    exact hinvpow _ hRinv k _ (hBcol l)
  have c3 : ∀ ζ : Fin n → ℝ, (∀ k : ℕ, ζ ᵥ* (Ahat ^ k * Bhat) = 0) →
      ∀ j ∈ I 0 ∪ I 1, ζ j = 0 := by
    intro ζ hζ j hj
    have hz : (ζ ᵥ* P⁻¹) ᵥ* ctrbMatrix A B = 0 := by
      rw [vecMul_ctrbMatrix_eq_zero_iff]
      intro k
      rw [vecMul_vecMul, ← hζ k, hpow]
      congr 1
      simp only [Bhat, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
    have hjR : (fun k => P k j) ∈ reachSub A B := by
      rw [hR]
      rcases Finset.mem_union.mp hj with h | h
      · exact Submodule.mem_sup_left (hcol 0 j h)
      · exact Submodule.mem_sup_right (hcol 1 j h)
    obtain ⟨w, hw⟩ := hjR
    have : ζ j = ζ ⬝ᵥ (P⁻¹ *ᵥ fun k => P k j) := by
      rw [hPe]; simp
    rw [this, ← hw, mulVecLin_apply, dotProduct_mulVec, dotProduct_mulVec, hz, zero_dotProduct]
  -- observable side
  have hT : ∀ k : ℕ, Ahatᵀ ^ k * Chatᵀ = (C * A ^ k * P)ᵀ := by
    intro k
    rw [← transpose_pow, ← transpose_mul, hpow]
    congr 1
    simp only [Chat, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hP.1, Matrix.one_mul]
  have o1 : ∀ k : ℕ, ∀ i ∉ I 0 ∪ I 2, ∀ l, (Ahatᵀ ^ k * Chatᵀ) i l = 0 := by
    intro k i hi l
    rw [Finset.mem_union, not_or] at hi
    rw [hT, transpose_apply]
    have hiU : (fun r => P r i) ∈ unobsSub A C := by
      by_cases h1 : i ∈ I 1
      · exact (hcol 1 i h1).2
      by_cases h3 : i ∈ I 3
      · exact (hcol 3 i h3).1
      exact (hlast i hi.1 h1 hi.2 h3).elim
    have := hCU _ (hinvpow _ hUinv k _ hiU)
    rw [mulVec_mulVec] at this
    exact congrFun this l
  have o3 : ∀ ζ : Fin n → ℝ, (∀ k : ℕ, ζ ᵥ* (Ahatᵀ ^ k * Chatᵀ) = 0) →
      ∀ j ∈ I 0 ∪ I 2, ζ j = 0 := by
    intro ζ hζ j hj
    have hU' : P *ᵥ ζ ∈ unobsSub A C := by
      change obsMatrix A C *ᵥ (P *ᵥ ζ) = 0
      rw [obsMatrix_mulVec_eq_zero_iff]
      intro k
      have := hζ k
      rw [hT, vecMul_transpose] at this
      rw [mulVec_mulVec, mulVec_mulVec]
      exact this
    rw [hU] at hU'
    rcases Finset.mem_union.mp hj with h | h
    · have := hsupp2 1 3 _ hU' j (hdis 0 1 (by decide) j h) (hdis 0 3 (by decide) j h)
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.1, one_mulVec] at this
    · have := hsupp2 1 3 _ hU' j (hdis 2 1 (by decide) j h) (hdis 2 3 (by decide) j h)
      rwa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP.1, one_mulVec] at this
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact controllableOn_blk Ahat Bhat (I 0 ∪ I 1) (I 0 ∪ I 1) c1
      (fun _ _ j _ hj' => absurd ‹j ∈ I 0 ∪ I 1› hj') c3 hτ
  · refine controllableOn_blk Ahat Bhat (I 0 ∪ I 1) (I 0) c1 ?_
      (fun ζ hζ j hj => c3 ζ hζ j (Finset.mem_union_left _ hj)) hτ
    intro i hi j hj hj'
    have hj1 : j ∈ I 1 := (Finset.mem_union.mp hj).resolve_left hj'
    exact hform.2.2.2.1 i hi j hj1
  · rw [observableOn_iff_controllableOn _ _ hτ]
    exact controllableOn_blk Ahatᵀ Chatᵀ (I 0 ∪ I 2) (I 0 ∪ I 2) o1
      (fun _ _ j _ hj' => absurd ‹j ∈ I 0 ∪ I 2› hj') o3 hτ
  · rw [observableOn_iff_controllableOn _ _ hτ]
    refine controllableOn_blk Ahatᵀ Chatᵀ (I 0 ∪ I 2) (I 0) o1 ?_
      (fun ζ hζ j hj => o3 ζ hζ j (Finset.mem_union_left _ hj)) hτ
    intro i hi j hj hj'
    have hj2 : j ∈ I 2 := (Finset.mem_union.mp hj).resolve_left hj'
    exact hform.2.2.2.2.2.1 j hj2 i hi

/-- `l15:thm:kalman` (part: iii) `n₂ = dim(𝒱_r ∩ 𝒱_uo)`, `n₁ = rank 𝒞 - n₂`,
`n₄ = (n - rank 𝒪) - n₂`, `n₃ = n - n₁ - n₂ - n₄`, with `nᵢ = dim Zᵢ`.
DECISION: the differences are taken in `ℤ` (no truncated subtraction). -/
theorem kalman_dims (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
    d 1 = Module.finrank ℝ (reachSub A B ⊓ unobsSub A C : Submodule ℝ (Fin n → ℝ)) ∧
    (d 0 : ℤ) = (ctrbMatrix A B).rank - d 1 ∧
    (d 3 : ℤ) = ((n : ℤ) - (obsMatrix A C).rank) - d 1 ∧
    (d 2 : ℤ) = n - d 0 - d 1 - d 3 := by
  intro d
  simp only [d]
  obtain ⟨e0, e3, e⟩ := finrank_kalZ A B C
  have hrk : (ctrbMatrix A B).rank = Module.finrank ℝ (reachSub A B) := rfl
  have hnull := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C).mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  have hro : (obsMatrix A C).rank + Module.finrank ℝ (unobsSub A C) = n := hnull
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hrk, ← e0]; push_cast; ring
  · have : ((obsMatrix A C).rank : ℤ) = n - Module.finrank ℝ (unobsSub A C) := by omega
    rw [this, ← e3]; push_cast; ring
  · omega

/-- `l15:pro:generic` (part: controllable) The controllable pairs are open and dense in
`ℝ^{n×n} × ℝ^{n×m}`: every controllable pair stays controllable under all sufficiently small
perturbations, and every pair is a limit of controllable ones.
DECISION: `m ≥ 1` (for `m = 0` and `n ≥ 1` no pair is controllable; BOOK-FIX candidate). -/
theorem controllable_generic (hm : 0 < m) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} ∧
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} := by
  let F : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ → ℝ :=
    fun q => (ctrbMatrix q.1 q.2 * (ctrbMatrix q.1 q.2)ᵀ).det
  have hS : {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} = {q | F q ≠ 0} := by
    refine Set.ext fun q => ?_
    change (∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T) ↔ F q ≠ 0
    constructor
    · intro h
      exact (rank_eq_iff_det_mul_transpose_ne_zero _).mp ((controllableOn_iff_rank_ctrb _ _
          one_pos).mp
        (h 1 one_pos))
    · intro h T hT
      exact (controllableOn_iff_rank_ctrb _ _ hT).mpr ((rank_eq_iff_det_mul_transpose_ne_zero _).mpr
          h)
  have hc : Continuous fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
      ctrbMatrix q.1 q.2 := by
    refine continuous_matrix fun i r => ?_
    exact ((continuous_fst.pow r.1).matrix_mul continuous_snd).matrix_elem i r.2
  have hFc : Continuous F := (hc.matrix_mul hc.matrix_transpose).matrix_det
  rw [hS]
  refine ⟨isOpen_ne_fun hFc continuous_const, ?_⟩
  -- a controllable pair: the companion pair, padded with zero columns
  let j0 : Fin m := ⟨0, hm⟩
  let A0 : Matrix (Fin n) (Fin n) ℝ := ccfA fun _ => 0
  let B0 : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j => if j = j0 then ccfB 1 i 0 else 0
  have hq0 : F (A0, B0) ≠ 0 := by
    have hmem : (A0, B0) ∈ {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
        ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} := by
      intro T hT
      change ControllableOn A0 B0 T
      rw [controllableOn_iff_vecMul _ _ hT]
      intro x hx
      have hc0 := (companion_controllable (n := n) (fun _ => 0) 1 one_ne_zero).1 T hT
      rw [controllableOn_iff_vecMul _ _ hT] at hc0
      apply hc0
      intro k
      ext l
      have := congrFun (hx k) j0
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      simpa [vecMul, dotProduct, Matrix.mul_apply, B0, A0] using this
    rw [hS] at hmem
    exact hmem
  intro q
  let Δ := (A0, B0) - q
  let AX : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    q.1.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • Δ.1.map Polynomial.C
  let BX : Matrix (Fin n) (Fin m) (Polynomial ℝ) :=
    q.2.map Polynomial.C + (Polynomial.X : Polynomial ℝ) • Δ.2.map Polynomial.C
  let CX : Matrix (Fin n) (Fin n × Fin m) (Polynomial ℝ) :=
    Matrix.of fun i r => (AX ^ (r.1 : ℕ) * BX) i r.2
  let g : Polynomial ℝ := (CX * CXᵀ).det
  have heval : ∀ t : ℝ, g.eval t = F (q + t • Δ) := by
    intro t
    have h1 : g.eval t = Polynomial.evalRingHom t g := rfl
    rw [h1, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map]
    have h2 : CX.map (Polynomial.evalRingHom t) = ctrbMatrix (q + t • Δ).1 (q + t • Δ).2 :=
      ctrbMatrix_add_smul_eq_map_eval q.1 Δ.1 q.2 Δ.2 t
    rw [h2]
  have hg : g ≠ 0 := by
    intro h0
    apply hq0
    have := heval 1
    rw [h0, Polynomial.eval_zero, one_smul] at this
    have hq : q + Δ = (A0, B0) := by simp [Δ]
    rw [hq] at this
    exact this.symm
  have hZ : {t : ℝ | g.eval t = 0}.Finite := by
    refine (g.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simpa [Polynomial.mem_roots hg] using ht
  have hD : Dense {t : ℝ | g.eval t = 0}ᶜ := hZ.countable.dense_compl ℝ
  have hline : Continuous fun t : ℝ => q + t • Δ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have := map_mem_closure hline (hD 0) (t := {q | F q ≠ 0}) fun t ht => by
    change F (q + t • Δ) ≠ 0
    rw [← heval]
    exact ht
  simpa using this

/-- `l15:pro:generic` (part: observable) The same for observable pairs `(A, C)`.
DECISION: `p ≥ 1`. -/
theorem observable_generic (hp : 0 < p) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} ∧
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} := by
  let τ : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ ≃ₜ
      Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ :=
    { toFun := fun q => (q.1ᵀ, q.2ᵀ)
      invFun := fun q => (q.1ᵀ, q.2ᵀ)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := (continuous_fst.matrix_transpose).prodMk
        (continuous_snd.matrix_transpose)
      continuous_invFun := (continuous_fst.matrix_transpose).prodMk
        (continuous_snd.matrix_transpose) }
  have hS : {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} =
      τ ⁻¹' {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ |
        ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} := by
    refine Set.ext fun q => ?_
    change (∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T) ↔
      ∀ T : ℝ, 0 < T → ControllableOn q.1ᵀ q.2ᵀ T
    exact forall₂_congr fun T hT => observableOn_iff_controllableOn q.1 q.2 hT
  obtain ⟨ho, hd⟩ := controllable_generic (n := n) hp
  rw [hS]
  exact ⟨ho.preimage τ.continuous, hd.preimage τ.isOpenMap⟩

/-- `l15:thm:io` The input–output map sees only `z₁`. In a Kalman basis, for every `t ≥ 0` and
`j ≥ 0`, `Ce^{At}B = C₁e^{A₁₁t}B₁` and `CAʲB = C₁A₁₁ʲB₁`; consequently the zero-state response
of `ẋ = Ax + Bu`, `y = Cx + Du` to any input is that of `ż₁ = A₁₁z₁ + B₁u`, `y = C₁z₁ + Du`.
DECISION: "any input" is an input admissible on every `[0, T]`; the response is compared at
every `t ≥ 0`. -/
theorem io_map (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    (∀ t : ℝ, 0 ≤ t → C * expm A t * B = C₁ * expm A₁₁ t * B₁) ∧
    (∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁) ∧
    ∀ (D : Matrix (Fin p) (Fin m) ℝ) (u : ℝ → Fin m → ℝ), (∀ T : ℝ, Admissible T u) →
      ∀ t : ℝ, 0 ≤ t → forcedOutput A B C D 0 u t = forcedOutput A₁₁ B₁ C₁ D 0 u t := by
  intro I A₁₁ B₁ C₁
  have hK := kalman_form A B C P hP
  obtain ⟨-, -, -, h01, h03, h20, h21, h23, h30, h31, hB2, hB3, hC1, hC3⟩ := hK
  have hdet : IsUnit P.det := hP.1
  have hsum : Module.finrank ℝ (kalZ A B C 0) + Module.finrank ℝ (kalZ A B C 1) +
      Module.finrank ℝ (kalZ A B C 2) + Module.finrank ℝ (kalZ A B C 3) = n := by
    have hI := (kalman_subspaces A B C).2.2.2.2
    have h := Module.finrank_eq_card_basis
      (hI.collectedBasis fun r => Module.finBasis ℝ (kalZ A B C r))
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at h
    simp only [Fintype.card_fin, Fin.sum_univ_four] at h
    exact h.symm
  have hcov : ∀ j, j ∈ I 0 ∨ j ∈ I 1 ∨ j ∈ I 2 ∨ j ∈ I 3 := by
    intro j
    obtain ⟨h0, h1, h2, h3⟩ := kalIdx_eq_idxSet A B C
    change j ∈ kalIdx A B C 0 ∨ j ∈ kalIdx A B C 1 ∨ j ∈ kalIdx A B C 2 ∨ j ∈ kalIdx A B C 3
    rw [h0, h1, h2, h3]
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  set Ahat := P⁻¹ * A * P with hAhat
  set Bhat := P⁻¹ * B with hBhat
  set Chat := C * P with hChat
  let e := (I 0).orderEmbOfFin rfl
  let R : (Fin n → ℝ) → Fin (I 0).card → ℝ := fun z a => z (e a)
  let W : (Fin n → ℝ) → Prop := fun z => ∀ i, (i ∈ I 2 ∨ i ∈ I 3) → z i = 0
  have hW : ∀ z, W z → W (Ahat *ᵥ z) := by
    intro z hz i hi
    change ∑ j, Ahat i j * z j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hi with hi | hi
    · rcases hcov j with hj | hj | hj | hj
      · rw [h20 i hi j hj, zero_mul]
      · rw [h21 i hi j hj, zero_mul]
      · rw [hz j (Or.inl hj), mul_zero]
      · rw [h23 i hi j hj, zero_mul]
    · rcases hcov j with hj | hj | hj | hj
      · rw [h30 i hi j hj, zero_mul]
      · rw [h31 i hi j hj, zero_mul]
      · rw [hz j (Or.inl hj), mul_zero]
      · rw [hz j (Or.inr hj), mul_zero]
  have hR : ∀ z, W z → R (Ahat *ᵥ z) = A₁₁ *ᵥ R z := by
    intro z hz
    funext a
    change ∑ j, Ahat (e a) j * z j = ∑ b, Ahat (e a) (e b) * z (e b)
    have he : e a ∈ I 0 := Finset.orderEmbOfFin_mem _ _ a
    rw [← Finset.sum_subset (Finset.subset_univ (I 0)) fun j _ hj => ?_]
    · exact sum_finset_eq_sum_orderEmbOfFin_real (I 0) fun j => Ahat (e a) j * z j
    · rcases hcov j with hj' | hj' | hj' | hj'
      · exact absurd hj' hj
      · rw [h01 _ he j hj', zero_mul]
      · rw [hz j (Or.inl hj'), mul_zero]
      · rw [h03 _ he j hj', zero_mul]
  have hC : ∀ z, W z → Chat *ᵥ z = C₁ *ᵥ R z := by
    intro z hz
    funext l
    change ∑ j, Chat l j * z j = ∑ b, Chat l (e b) * z (e b)
    rw [← Finset.sum_subset (Finset.subset_univ (I 0)) fun j _ hj => ?_]
    · exact sum_finset_eq_sum_orderEmbOfFin_real (I 0) fun j => Chat l j * z j
    · rcases hcov j with hj' | hj' | hj' | hj'
      · exact absurd hj' hj
      · rw [hC1 j hj' l, zero_mul]
      · rw [hz j (Or.inl hj'), mul_zero]
      · rw [hC3 j hj' l, zero_mul]
  have hpow : ∀ j : ℕ, ∀ z, W z → W (Ahat ^ j *ᵥ z) ∧ R (Ahat ^ j *ᵥ z) = A₁₁ ^ j *ᵥ R z := by
    intro j
    induction j with
    | zero => intro z hz; rw [pow_zero, pow_zero, one_mulVec, one_mulVec]; exact ⟨hz, rfl⟩
    | succ j ih =>
      intro z hz
      obtain ⟨h1, h2⟩ := ih z hz
      have e1 : Ahat ^ (j + 1) *ᵥ z = Ahat *ᵥ (Ahat ^ j *ᵥ z) := by
        rw [pow_succ', mulVec_mulVec]
      have e2 : A₁₁ ^ (j + 1) *ᵥ R z = A₁₁ *ᵥ (A₁₁ ^ j *ᵥ R z) := by
        rw [pow_succ', mulVec_mulVec]
      rw [e1, e2, ← h2]
      exact ⟨hW _ h1, hR _ h1⟩
  have hjp : ∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁ := by
    intro j
    have hconj : C * A ^ j * B = Chat * Ahat ^ j * Bhat := by
      rw [hAhat, similarity_pow A P hdet j, hChat, hBhat]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
        ← Matrix.mul_assoc P P⁻¹, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [hconj]
    ext k l
    have hb : W fun i => Bhat i l := by
      intro i hi
      rcases hi with hi | hi
      · exact hB2 i hi l
      · exact hB3 i hi l
    obtain ⟨h1, h2⟩ := hpow j _ hb
    have := congrFun (hC _ h1) k
    rw [h2] at this
    rw [Matrix.mul_assoc Chat (Ahat ^ j) Bhat, Matrix.mul_assoc C₁]
    exact this
  have hexp : ∀ t : ℝ, C * expm A t * B = C₁ * expm A₁₁ t * B₁ :=
    mul_expm_mul_eq_of_mul_pow_mul_eq A B C A₁₁ B₁ C₁ hjp
  refine ⟨fun t _ => hexp t, hjp, ?_⟩
  intro D u hu t ht
  have hint := reachOp_integrable A B ht (hu t)
  have hint' := reachOp_integrable A₁₁ B₁ ht (hu t)
  simp only [forcedOutput, finalState, mulVec_zero, zero_add]
  congr 1
  have e1 : ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ u τ) =
      ∫ τ in (0)..t, (expm A (t - τ) * B) *ᵥ u τ := by simp only [mulVec_mulVec]
  have e2 : ∫ τ in (0)..t, expm A₁₁ (t - τ) *ᵥ (B₁ *ᵥ u τ) =
      ∫ τ in (0)..t, (expm A₁₁ (t - τ) * B₁) *ᵥ u τ := by simp only [mulVec_mulVec]
  rw [e1, e2]
  let LC : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ) := LinearMap.toContinuousLinearMap C.mulVecLin
  let LC₁ : (Fin (I 0).card → ℝ) →L[ℝ] (Fin p → ℝ) :=
    LinearMap.toContinuousLinearMap C₁.mulVecLin
  have k1 := LC.intervalIntegral_comp_comm hint
  have k2 := LC₁.intervalIntegral_comp_comm hint'
  change LC (∫ τ in (0)..t, (expm A (t - τ) * B) *ᵥ u τ) =
    LC₁ (∫ τ in (0)..t, (expm A₁₁ (t - τ) * B₁) *ᵥ u τ)
  rw [← k1, ← k2]
  congr 1
  funext τ
  change C *ᵥ ((expm A (t - τ) * B) *ᵥ u τ) = C₁ *ᵥ ((expm A₁₁ (t - τ) * B₁) *ᵥ u τ)
  rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hexp]

/-- `l15:thm:dt` (part: i) The decompositions hold verbatim in discrete time: `z = P⁻¹x` turns
`x(t+1) = Ax(t) + Bu(t)` into `z(t+1) = Âz(t) + B̂u(t)`, and the controllable/observable
sub-pairs of `l15:thm:ctrb`, `l15:thm:obsv`, `l15:thm:kalman` are controllable/observable in
the discrete-time sense. The purely algebraic content (block zero patterns, ranks, the mode
corollaries, `l15:pro:feedback`) is the same statement as in continuous time and is covered by
those declarations.
DECISION: discrete-time "controllable" is `ControllableIn` in some number of steps (Ch. 13),
"observable" is `ObservableIn` in some number of steps. -/
theorem dt_verbatim (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det →
      ∀ (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ),
        P⁻¹ *ᵥ dtState A B x₀ u t = dtState (P⁻¹ * A * P) (P⁻¹ * B) (P⁻¹ *ᵥ x₀) u t) ∧
    (∀ k : ℕ, Module.finrank ℝ (reachSub A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
        ∃ N : ℕ, ControllableIn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
          (rowsOf (idxSet 0 k) (P⁻¹ * B)) N) ∧
    (∀ k : ℕ, (obsMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
        ∃ N : ℕ, ObservableIn (blk (idxSet 0 k) (idxSet 0 k) (P⁻¹ * A * P))
          (colsOf (idxSet 0 k) (C * P)) N) ∧
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsKalmanBasis A B C P →
      let I := kalIdx A B C
      (∃ N : ℕ, ControllableIn (blk (I 0 ∪ I 1) (I 0 ∪ I 1) (P⁻¹ * A * P))
        (rowsOf (I 0 ∪ I 1) (P⁻¹ * B)) N) ∧
      (∃ N : ℕ, ControllableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (rowsOf (I 0) (P⁻¹ * B)) N) ∧
      (∃ N : ℕ, ObservableIn (blk (I 0 ∪ I 2) (I 0 ∪ I 2) (P⁻¹ * A * P))
        (colsOf (I 0 ∪ I 2) (C * P)) N) ∧
      (∃ N : ℕ, ObservableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (colsOf (I 0) (C * P)) N)) := by
  refine ⟨fun P hP x₀ u t => ?_, fun k hk hk0 hkn P hP => ?_, fun k hk hk0 hkn P hP => ?_,
    fun P hP => ?_⟩
  · induction t with
    | zero => rfl
    | succ t ih =>
      simp only [dtState]
      rw [← ih, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        Matrix.mul_assoc (P⁻¹ * A), Matrix.mul_nonsing_inv _ hP, Matrix.mul_one]
  · exact exists_controllableIn_of_controllableOn _ _
      ((ctrb_decomposition A B k hk hk0 hkn P hP).2.2.2.2.2.2 1 one_pos)
  · exact exists_observableIn_of_observableOn _ _
      ((obsv_decomposition A C k hk hk0 hkn P hP).2.2.2.2.2.2.2 1 one_pos)
  · obtain ⟨h1, h2, h3, h4⟩ := kalman_pairs A B C P hP
    exact ⟨exists_controllableIn_of_controllableOn _ _ (h1 1 one_pos),
      exists_controllableIn_of_controllableOn _ _ (h2 1 one_pos),
      exists_observableIn_of_observableOn _ _ (h3 1 one_pos), exists_observableIn_of_observableOn _
          _ (h4 1 one_pos)⟩

/-- `l15:thm:dt` (part: ii) The discrete-time zero-state response
`y(t) = ∑_{j<t} CA^{t-1-j}Bu(j)` depends only on `(A₁₁, B₁, C₁)`, since `CAʲB = C₁A₁₁ʲB₁`. -/
theorem dt_io (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    let I := kalIdx A B C
    let A₁₁ := blk (I 0) (I 0) (P⁻¹ * A * P)
    let B₁ := rowsOf (I 0) (P⁻¹ * B)
    let C₁ := colsOf (I 0) (C * P)
    (∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁) ∧
    ∀ (u : ℕ → Fin m → ℝ) (t : ℕ),
      C *ᵥ dtState A B 0 u t = ∑ j ∈ Finset.range t, C *ᵥ (A ^ (t - 1 - j) *ᵥ (B *ᵥ u j)) ∧
      C *ᵥ dtState A B 0 u t = C₁ *ᵥ dtState A₁₁ B₁ 0 u t := by
  intro I A₁₁ B₁ C₁
  obtain ⟨-, -, -, Z01, -, Z20, Z21, -, Z30, Z31, hB3, hB4, hC2, -⟩ := kalman_form A B C P hP
  obtain ⟨-, -, -, hd⟩ := kalman_dims A B C
  simp only at hd
  have hcov : ∀ i : Fin n, i ∈ I 0 ∨ i ∈ I 1 ∨ i ∈ I 2 ∨ i ∈ I 3 :=
    mem_kalIdx_of_finrank_sum A B C (by omega)
  have hS : ∀ i : Fin n, ¬ (i ∈ I 0 ∨ i ∈ I 1) → i ∈ I 2 ∨ i ∈ I 3 := by
    intro i hi
    rcases hcov i with h | h | h | h
    · exact absurd (Or.inl h) hi
    · exact absurd (Or.inr h) hi
    · exact Or.inl h
    · exact Or.inr h
  have ha : ∀ w : Fin n → ℝ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → w i = 0) →
      ∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → ((P⁻¹ * A * P) *ᵥ w) i = 0 := by
    intro w hw i hi
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ I 0 ∨ j ∈ I 1
    · rcases hS i hi with h2 | h3 <;> rcases hj with h0 | h1
      · rw [Z20 i h2 j h0, zero_mul]
      · rw [Z21 i h2 j h1, zero_mul]
      · rw [Z30 i h3 j h0, zero_mul]
      · rw [Z31 i h3 j h1, zero_mul]
    · rw [hw j hj, mul_zero]
  have hb : ∀ w : Fin n → ℝ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → w i = 0) →
      (fun a => ((P⁻¹ * A * P) *ᵥ w) ((I 0).orderEmbOfFin rfl a)) =
        A₁₁ *ᵥ (fun a => w ((I 0).orderEmbOfFin rfl a)) := by
    intro w hw
    ext a
    change ∑ j, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) j * w j =
      ∑ b, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) ((I 0).orderEmbOfFin rfl b) *
        w ((I 0).orderEmbOfFin rfl b)
    calc ∑ j, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) j * w j
        = ∑ j ∈ I 0, (P⁻¹ * A * P) ((I 0).orderEmbOfFin rfl a) j * w j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          by_cases h1 : j ∈ I 1
          · rw [Z01 _ (Finset.orderEmbOfFin_mem _ _ a) j h1, zero_mul]
          · rw [hw j (by tauto), mul_zero]
      _ = _ := (sum_orderEmbOfFin_eq_sum_finset (I 0) _).symm
  have hc : ∀ w : Fin n → ℝ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → w i = 0) →
      (C * P) *ᵥ w = C₁ *ᵥ (fun a => w ((I 0).orderEmbOfFin rfl a)) := by
    intro w hw
    ext l
    change ∑ j, (C * P) l j * w j =
      ∑ b, (C * P) l ((I 0).orderEmbOfFin rfl b) * w ((I 0).orderEmbOfFin rfl b)
    calc ∑ j, (C * P) l j * w j = ∑ j ∈ I 0, (C * P) l j * w j := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm
          by_cases h1 : j ∈ I 1
          · rw [hC2 j h1 l, zero_mul]
          · rw [hw j (by tauto), mul_zero]
      _ = _ := (sum_orderEmbOfFin_eq_sum_finset (I 0) _).symm
  have hpow : ∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁ := by
    intro j
    ext l q
    have hw₀ : ∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) → (fun i => (P⁻¹ * B) i q) i = 0 := by
      intro i hi
      rcases hS i hi with h | h
      · exact hB3 i h q
      · exact hB4 i h q
    have key : ∀ j : ℕ, (∀ i, ¬ (i ∈ I 0 ∨ i ∈ I 1) →
        ((P⁻¹ * A * P) ^ j *ᵥ fun i => (P⁻¹ * B) i q) i = 0) ∧
        (fun a => ((P⁻¹ * A * P) ^ j *ᵥ fun i => (P⁻¹ * B) i q) ((I 0).orderEmbOfFin rfl a)) =
          A₁₁ ^ j *ᵥ (fun a => (P⁻¹ * B) ((I 0).orderEmbOfFin rfl a) q) := by
      intro j
      induction j with
      | zero => simpa using hw₀
      | succ j ih =>
        rw [pow_succ', pow_succ', ← mulVec_mulVec _ (P⁻¹ * A * P), ← mulVec_mulVec _ A₁₁]
        exact ⟨ha _ ih.1, by rw [hb _ ih.1, ih.2]⟩
    have hconj : C * A ^ j * B = C * P * (P⁻¹ * A * P) ^ j * (P⁻¹ * B) := by
      rw [inv_mul_mul_pow A P hP.1 j]
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hP.1]
    rw [hconj, mul_mul_apply_eq_mulVec_mulVec_col, mul_mul_apply_eq_mulVec_mulVec_col, hc _ (key
        j).1, (key j).2]
    rfl
  refine ⟨hpow, fun u t => ⟨?_, ?_⟩⟩
  · rw [dtState_eq]
    simp only [mulVec_zero, zero_add, mulVec_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => C *ᵥ ((A ^ (t - 1 - k) * B) *ᵥ u k)) t]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mulVec_mulVec]
  · rw [dtState_eq, dtState_eq]
    simp only [mulVec_zero, zero_add, mulVec_sum, mulVec_mulVec, ← Matrix.mul_assoc, hpow]

end LinearSystems

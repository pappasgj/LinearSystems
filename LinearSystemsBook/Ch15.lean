/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystemsBook.Ch14
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Stability.BIBO
import LinearSystems.Structure.Kalman
import LinearSystems.Structure.Stabilizability

/-!
# Chapter 15 — The Kalman Decomposition

Every mathematical assertion inside a labeled result
of Ch. 15 has a Lean statement. `l15:ex:vandermonde` is split into `vandermonde_growth` (the
asymptotic claim) and `vandermonde_n8` (the finite claims). DECISION: the
free-response conjunct of `hidden_example` restricts the initial state (see its docstring), and
`controllable_generic`, `observable_generic` assume `0 < m`, `0 < p`.

Every result is proved. Every declaration carries its book label, a part note where one result maps
to several declarations, and its DECISIONs. The chapter has no standing assumptions.

The dictionary definitions these use (`reachSub`, `unobsSub`, `dotPerp`, `idxSet`, `blk`,
`rowsOf`, `colsOf`, `IsCtrbBasis`, `IsObsvBasis`, `IsStabilizable`, `IsDetectable`,
`IsStabilizableDT`, `IsDetectableDT`, `kalZ`, `kalIdx`, `IsKalmanBasis`, `IsBIBOStable`,
`condNum`) were approved with them and are in the library (DICTIONARY.md lists their
modules).

Block conventions: indices are counted from `0`, so the book's `z₁ ∈ ℝᵏ` occupies
`idxSet 0 k = {0, …, k-1}` and `z₂` occupies `idxSet k n`; a block such as `A₂₂` is
`blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)`. In the Kalman decomposition the four blocks are
`kalIdx A B C r`, `r = 0, 1, 2, 3`, for the book's `z₁, z₂, z₃, z₄`. In the examples, blocks are
read off the full matrix `P⁻¹AP` by explicit index maps.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch15

open LinearSystems

open LinearSystemsBook.Ch13 hiding
  companion_controllable controllability_notions_tfae controllability_tfae
  controllableOn_iff_gramian_posDef controllableOn_iff_of_pos controllableOn_iff_pbh_rank
  controllableOn_iff_rank_ctrb controllableOn_iff_reachOp_surjective controllable_similarity_iff
  ctrbMatrix_similarity dt_controllable_ge_iff dt_reachableFromZero_iff dt_reachable_iff
  dt_reachable_iff_rank_ctrb dt_reachable_lt_imp gramianInf_posDef_iff_gramian
  gramianInf_posSemidef gramianInf_spec gramian_eq_shifted gramian_hasDerivAt gramian_le_gramianInf
  gramian_posSemidef gramian_similarity gramian_tendsto_gramianInf gramian_test_parts minEnergy
  minEnergy_unique not_controllableOn_iff_exists_left_eigvec pbh_rank_all range_ctrbMatrixN_const
  range_ctrbMatrixN_mono range_ctrbMatrix_similarity range_gramian_eq_range_ctrb range_reachOp
  reachAdj_adjoint reachOp_spec reachable_ellipsoid reachable_parts
open LinearSystemsBook.Ch14 hiding
  adjoint_duality companion_observable dt_obs_defs dt_observable_iff dt_observable_lt_imp
  dt_reconstructible_iff duality kalman_rank_obs knownInput lsq_reconstruct obsAdj_adjoint
  obsGramianInf_spec obsGramian_eq_shifted obsGramian_hasDerivAt obsMatrix_spec obsOp_spec
  obs_invariance obs_nullspace observability_notions_tfae observability_tfae
  observableOn_iff_formula observableOn_iff_injective observableOn_iff_obsGramian outputEnergy
  pbh_eigenvector_obs pbh_rank_obs quiet_ellipsoid unobservable_subspace

variable {n m p : ℕ}

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Dictionary definitions -/

/-- Helper (no book label, l15:ex:ctrb): along an eigenvector, `e^{At}v = e^{μt}v`. -/
lemma ch15a_expm_mulVec_eigen (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (μ : ℝ)
    (hv : A *ᵥ v = μ • v) (t : ℝ) : expm A t *ᵥ v = Real.exp (μ * t) • v := by
  set N := A - μ • (1 : Matrix (Fin n) (Fin n) ℝ) with hN
  have hNv : N *ᵥ v = 0 := by
    rw [hN, sub_mulVec, hv, smul_mulVec, one_mulVec, sub_self]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ v
      map_add' := fun X Y => add_mulVec X Y v
      map_smul' := fun c X => smul_mulVec c X v }
  have hfin : NormedSpace.exp (t • N) *ᵥ v = v := by
    have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • N))
    have hz : ∀ i ∉ Finset.range 1, L (((i.factorial : ℝ)⁻¹) • (t • N) ^ i) = 0 := by
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      change (((1 + j).factorial : ℝ)⁻¹ • (t • N) ^ (1 + j)) *ᵥ v = 0
      rw [smul_pow, smul_smul, smul_mulVec, add_comm 1 j, pow_succ N j, ← mulVec_mulVec, hNv,
        mulVec_zero, smul_zero]
    have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
    change L _ = _
    erw [this]
    change (((Nat.factorial 0 : ℝ)⁻¹) • (t • N) ^ 0) *ᵥ v + 0 = v
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_mulVec, add_zero]
  have h1 : t • A = (μ * t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • N := by
    rw [hN, smul_sub, smul_smul, mul_comm t μ]; abel
  have hc : Commute ((μ * t) • (1 : Matrix (Fin n) (Fin n) ℝ)) (t • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have he : NormedSpace.exp ((μ * t) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp (μ * t) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have hsplit : expm A t = NormedSpace.exp ((μ * t) • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      NormedSpace.exp (t • N) := by
    unfold expm
    rw [h1]
    exact NormedSpace.exp_add_of_commute hc
  rw [hsplit, he, smul_mul_assoc, Matrix.one_mul, smul_mulVec, hfin]

/-- Helper (no book label, l15:ex:ctrb): a vector-valued integral is orthogonal to `w` when
the integrand is. -/
lemma ch15a_dot_integral_eq_zero (w : Fin n → ℝ) (f : ℝ → Fin n → ℝ) (a b : ℝ)
    (h : ∀ τ, w ⬝ᵥ f τ = 0) : w ⬝ᵥ (∫ τ in a..b, f τ) = 0 := by
  by_cases hf : IntervalIntegrable f MeasureTheory.volume a b
  · let φ : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun x => w ⬝ᵥ x
        map_add' := dotProduct_add w
        map_smul' := fun c x => dotProduct_smul c w x }
    have := φ.intervalIntegral_comp_comm hf
    change w ⬝ᵥ _ = 0
    rw [← show φ (∫ τ in a..b, f τ) = w ⬝ᵥ ∫ τ in a..b, f τ from rfl, ← this]
    simp [φ, h]
  · rw [intervalIntegral.integral_undef hf, dotProduct_zero]

/-- Helper (no book label, l15:ex:ctrb): a square complex matrix of size one has its entry as
its only eigenvalue. -/
lemma ch15a_spectrum_size_one {r : ℕ} (hr : r = 1) (M : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    spectrum ℂ M = {M i i} := by
  subst hr
  ext s
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, Matrix.det_unique, Set.mem_singleton_iff,
    Subsingleton.elim i default]
  simp [sub_eq_zero]

/-- Helper (no book label, l15:ex:ctrb): the eigenvalues of a real matrix are the complex
roots of its characteristic polynomial. -/
lemma ch15a_mem_spectrum_toℂ (A : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    s ∈ spectrum ℂ (toℂ A) ↔ (A.charpoly.map Complex.ofRealHom).IsRoot s := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.charpoly_map]
  rfl

/-- Helper (no book label, l15:ex:jordan): two vectors with only the trivial vanishing
combination span a plane. -/
lemma ch15a_finrank_span_pair (u v : Fin n → ℝ)
    (h : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
  have hli : LinearIndependent ℝ ![u, v] := LinearIndependent.pair_iff.mpr h
  have hrange : Set.range ![u, v] = {u, v} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [cons_val_zero, cons_val_one]
    tauto
  have := finrank_span_eq_card hli
  rw [hrange] at this
  exact this.trans (Fintype.card_fin 2)

/-- Helper (no book label, l15:ex:kalman): `μ` is an eigenvalue of a complex square matrix iff
`det(μI - M) = 0`. -/
lemma ch15b_mem_spectrum_iff_det {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ • (1 : Matrix (Fin k) (Fin k) ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- Helper (no book label, l15:ex:kalman): `x ⊥ span s` iff `x` is orthogonal to every vector
of `s`. -/
lemma ch15b_mem_dotPerp_span (s : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ dotPerp (Submodule.span ℝ s) ↔ ∀ v ∈ s, v ⬝ᵥ x = 0 := by
  constructor
  · intro h v hv
    exact h v (Submodule.subset_span hv)
  · intro h y hy
    induction hy using Submodule.span_induction with
    | mem v hv => exact h v hv
    | zero => exact zero_dotProduct x
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]

/-- Helper (no book label, l15:ex:kalman): the span of two independent vectors has dimension
`2`. -/
lemma ch15b_finrank_span_pair {a b : Fin n → ℝ}
    (h : ∀ s t : ℝ, s • a + t • b = 0 → s = 0 ∧ t = 0) :
    Module.finrank ℝ (Submodule.span ℝ {a, b}) = 2 := by
  have hli : LinearIndependent ℝ ![a, b] := LinearIndependent.pair_iff.mpr h
  have : ({a, b} : Set (Fin n → ℝ)) = Set.range ![a, b] := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [this, finrank_span_eq_card hli, Fintype.card_fin]

/-- Helper (no book label, l15:ex:oscillators): the `4 × 4` determinant, expanded. -/
lemma ch15c_det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.submatrix_apply]
  ring

/-- Helper (no book label, l15:ex:vandermonde): `‖Ny‖² ≤ ‖N‖_F² ‖y‖²` (Cauchy–Schwarz row by
row; Euclidean norms written as dot products). -/
lemma ch15c_mulVec_sq_le {a b : ℕ} (N : Matrix (Fin a) (Fin b) ℝ) (y : Fin b → ℝ) :
    (N *ᵥ y) ⬝ᵥ (N *ᵥ y) ≤ (∑ i, ∑ j, N i j ^ 2) * (y ⬝ᵥ y) := by
  calc (N *ᵥ y) ⬝ᵥ (N *ᵥ y) = ∑ i, (∑ j, N i j * y j) ^ 2 := by
        simp [dotProduct, mulVec, pow_two]
    _ ≤ ∑ i, (∑ j, N i j ^ 2) * (∑ j, y j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, N i j ^ 2) * (y ⬝ᵥ y) := by
        rw [← Finset.sum_mul]
        simp [dotProduct, pow_two]

/-- Helper (no book label, l15:ex:vandermonde): for `M = NᵀN`, the eigenvalues lie between
`1/‖G‖_F²` (`G` a left inverse of `N`) and `‖N‖_F²`, and the Rayleigh quotients
`‖Nw‖²/‖w‖²` lie between the least and the greatest eigenvalue. -/
lemma ch15c_eig_bounds {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ) :
    let hM := Matrix.isHermitian_conjTranspose_mul_self N
    (∀ i, hM.eigenvalues i ≤ ∑ a, ∑ b, N a b ^ 2) ∧
    (∀ G : Matrix (Fin k) (Fin k) ℝ, G * N = 1 → ∀ i,
      1 ≤ (∑ a, ∑ b, G a b ^ 2) * hM.eigenvalues i) ∧
    (∀ w : Fin k → ℝ, ∃ y : Fin k → ℝ, (N *ᵥ w) ⬝ᵥ (N *ᵥ w) = ∑ i, hM.eigenvalues i * y i ^ 2 ∧
      w ⬝ᵥ w = ∑ i, y i ^ 2) := by
  intro hM
  have hT : Nᴴ = Nᵀ := Matrix.conjTranspose_eq_transpose_of_trivial N
  have hquad : ∀ v : Fin k → ℝ, v ⬝ᵥ ((Nᴴ * N) *ᵥ v) = (N *ᵥ v) ⬝ᵥ (N *ᵥ v) := by
    intro v
    rw [hT, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  -- eigenvectors are unit vectors
  have hunit : ∀ i, (⇑(hM.eigenvectorBasis i) : Fin k → ℝ) ⬝ᵥ ⇑(hM.eigenvectorBasis i) = 1 := by
    intro i
    have h1 := hM.eigenvectorBasis.orthonormal.1 i
    have h2 := EuclideanSpace.norm_sq_eq (hM.eigenvectorBasis i)
    rw [h1, one_pow] at h2
    rw [dotProduct, h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, pow_two]
  have heig : ∀ i, hM.eigenvalues i =
      (N *ᵥ ⇑(hM.eigenvectorBasis i)) ⬝ᵥ (N *ᵥ ⇑(hM.eigenvectorBasis i)) := by
    intro i
    rw [← hquad, hM.mulVec_eigenvectorBasis i, dotProduct_smul, hunit, smul_eq_mul, mul_one]
  refine ⟨fun i => ?_, fun G hG i => ?_, fun w => ?_⟩
  · rw [heig i]
    have := ch15c_mulVec_sq_le N ⇑(hM.eigenvectorBasis i)
    rw [hunit, mul_one] at this
    exact this
  · rw [heig i]
    have := ch15c_mulVec_sq_le G (N *ᵥ ⇑(hM.eigenvectorBasis i))
    rw [mulVec_mulVec, hG, one_mulVec, hunit] at this
    exact this
  · let U : Matrix (Fin k) (Fin k) ℝ := hM.eigenvectorUnitary
    have hU1 : Uᵀ * U = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.prop
      change star U * U = 1 at h
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hU2 : U * Uᵀ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop
      change U * star U = 1 at h
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    have hMU : (Nᴴ * N) * U = U * Matrix.diagonal hM.eigenvalues := by
      ext a j
      rw [Matrix.mul_diagonal]
      have := congrFun (hM.mulVec_eigenvectorBasis j) a
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [Matrix.mul_apply]
      simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [this, mul_comm]
    obtain ⟨y, hy⟩ : ∃ y, y = Uᵀ *ᵥ w := ⟨_, rfl⟩
    have hw : w = U *ᵥ y := by rw [hy, mulVec_mulVec, hU2, one_mulVec]
    refine ⟨y, ?_, ?_⟩
    · rw [← hquad, hw, mulVec_mulVec, hMU, ← mulVec_mulVec]
      rw [dotProduct_comm, dotProduct_mulVec, vecMul_mulVec, hU1, vecMul_one]
      simp only [dotProduct, mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · rw [hw, dotProduct_mulVec, vecMul_mulVec, hU1, vecMul_one]
      simp only [dotProduct, pow_two]

/-- Helper (no book label, l15:ex:vandermonde): bounds on the ratio of extreme singular values
(`condNum`): below by two Rayleigh quotients, above by `‖N‖_F ‖G‖_F` for a left inverse
`G` of `N`. -/
lemma ch15c_condNum_bounds {k : ℕ} [NeZero k] (N G : Matrix (Fin k) (Fin k) ℝ) (hG : G * N = 1)
    (v w : Fin k → ℝ) (hv : 0 < v ⬝ᵥ v) (hw : 0 < w ⬝ᵥ w) :
    Real.sqrt (((N *ᵥ v) ⬝ᵥ (N *ᵥ v) / (v ⬝ᵥ v)) / ((N *ᵥ w) ⬝ᵥ (N *ᵥ w) / (w ⬝ᵥ w))) ≤
      condNum N ∧
    condNum N ≤ Real.sqrt ((∑ a, ∑ b, N a b ^ 2) * (∑ a, ∑ b, G a b ^ 2)) := by
  obtain ⟨h1, h2, h3⟩ := ch15c_eig_bounds N
  set hM := Matrix.isHermitian_conjTranspose_mul_self N
  set ev := hM.eigenvalues
  have hbddA : BddAbove (Set.range ev) := (Set.finite_range _).bddAbove
  have hbddB : BddBelow (Set.range ev) := (Set.finite_range _).bddBelow
  set nN := ∑ a, ∑ b, N a b ^ 2
  set nG := ∑ a, ∑ b, G a b ^ 2
  have hnG : 0 < nG := by
    have h : 1 ≤ nG * ev 0 := h2 G hG 0
    have h0 : 0 ≤ nG := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    rcases h0.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, zero_mul] at h
      norm_num at h
  have hSup : (⨆ i, ev i) ≤ nN := ciSup_le h1
  have hInf : 1 / nG ≤ ⨅ i, ev i := le_ciInf fun i => by
    rw [div_le_iff₀ hnG, mul_comm]
    exact h2 G hG i
  have hInfpos : 0 < ⨅ i, ev i := lt_of_lt_of_le (by positivity) hInf
  have hRv : (N *ᵥ v) ⬝ᵥ (N *ᵥ v) / (v ⬝ᵥ v) ≤ ⨆ i, ev i := by
    obtain ⟨y, hy1, hy2⟩ := h3 v
    rw [div_le_iff₀ hv, hy1, hy2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (le_ciSup hbddA i) (sq_nonneg _)
  have hRw : ⨅ i, ev i ≤ (N *ᵥ w) ⬝ᵥ (N *ᵥ w) / (w ⬝ᵥ w) := by
    obtain ⟨y, hy1, hy2⟩ := h3 w
    rw [le_div_iff₀ hw, hy1, hy2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (ciInf_le hbddB i) (sq_nonneg _)
  have hRvpos : 0 ≤ (N *ᵥ v) ⬝ᵥ (N *ᵥ v) / (v ⬝ᵥ v) :=
    div_nonneg (by simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      hv.le
  constructor
  · apply Real.sqrt_le_sqrt
    exact div_le_div₀ (hRvpos.trans hRv) hRv hInfpos hRw
  · apply Real.sqrt_le_sqrt
    calc (⨆ i, ev i) / (⨅ i, ev i) ≤ nN / (1 / nG) :=
          div_le_div₀ (by positivity) hSup (by positivity) hInf
      _ = nN * nG := by field_simp

/-- Helper (no book label, l15:ex:vandermonde): a monic real polynomial of degree `k` with `k`
distinct roots `r₁, …, r_k` is `∏ (X - rᵢ)`. -/
lemma ch15c_monic_eq_prod {k : ℕ} (q : Polynomial ℝ) (hq : q.Monic) (hd : q.natDegree = k)
    (r : Fin k → ℝ) (hinj : Function.Injective r) (hr : ∀ i, q.IsRoot (r i)) :
    q = ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
  have hdvd : ∏ i, (Polynomial.X - Polynomial.C (r i)) ∣ q :=
    Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinj) fun i =>
      Polynomial.dvd_iff_isRoot.mpr (hr i)
  have hm : (∏ i, (Polynomial.X - Polynomial.C (r i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm hq hdvd ?_
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
  simp [hd]

/-- Helper (no book label, l15:ex:vandermonde (n = 8)): an exact inverse of the Vandermonde
matrix `[2^(ik)]`, `i, k = 0, …, 7`. -/
lemma ch15c_vd8_inv :
    (!![268435456 / 78129765, -2097152 / 615195, 32768 / 29295, -1024 / 6615, 64 / 6615,
      -8 / 29295, 2 / 615195, -1 / 78129765; -2097152 / 615195, 3129344 / 615195, -57088 / 29295,
      1912 / 6615, -247 / 13230, 251 / 468720, -253 / 39372480, 1 / 39372480; 32768 / 29295,
      -57088 / 29295, 3212 / 3255, -47 / 280, 467 / 40320, -3431 / 9999360, 251 / 59996160,
      -1 / 59996160; -1024 / 6615, 1912 / 6615, -47 / 280, 6847 / 188160, -25847 / 9031680,
      467 / 5160960, -247 / 216760320, 1 / 216760320; 64 / 6615, -247 / 13230, 467 / 40320,
      -25847 / 9031680, 6847 / 24084480, -47 / 4587520, 239 / 1734082560, -1 / 1734082560;
      -8 / 29295, 251 / 468720, -3431 / 9999360, 467 / 5160960, -47 / 4587520, 803 / 1706557440,
      -223 / 30718033920, 1 / 30718033920; 2 / 615195, -253 / 39372480, 251 / 59996160,
      -247 / 216760320, 239 / 1734082560, -223 / 30718033920, 191 / 1290157424640,
      -1 / 1290157424640; -1 / 78129765, 1 / 39372480, -1 / 59996160, 1 / 216760320,
      -1 / 1734082560, 1 / 30718033920, -1 / 1290157424640, 1 / 163849992929280]
        : Matrix (Fin 8) (Fin 8) ℝ) *
      Matrix.of (fun i k : Fin 8 => (2 : ℝ) ^ ((i : ℕ) * (k : ℕ))) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fin.sum_univ_eight, of_apply]
  fin_cases i <;> fin_cases j
  all_goals simp
  all_goals norm_num

/-- Helper (no book label, l15:ex:vandermonde (n = 8)): two Rayleigh quotients of `[2^(ik)]`
whose ratio exceeds `2^104`. -/
lemma ch15c_vd8_lo :
    let V := Matrix.of (fun i k : Fin 8 => (2 : ℝ) ^ ((i : ℕ) * (k : ℕ)))
    let v : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, 0, 1]
    let w : Fin 8 → ℝ :=
      ![2586265088 / 390648825, -8840644 / 1025325, 7628587 / 2343600, -2730173 / 5644800,
        8488549 / 270950400, -160037 / 177766400, 2179963 / 201587097600, -364961 / 8533853798400]
    (2 : ℝ) ^ 52 < Real.sqrt (((V *ᵥ v) ⬝ᵥ (V *ᵥ v) / (v ⬝ᵥ v)) /
      ((V *ᵥ w) ⬝ᵥ (V *ᵥ w) / (w ⬝ᵥ w))) := by
  intro V v w
  rw [Real.lt_sqrt (by norm_num)]
  simp only [V, v, w, mulVec, dotProduct, Fin.sum_univ_eight, of_apply]
  simp
  norm_num

/-- Helper (no book label, l15:ex:vandermonde (n = 8)): `‖[2^(ik)]‖_F ‖G‖_F < 5.5·10¹⁵` for the
inverse `G` of `ch15c_vd8_inv`. -/
lemma ch15c_vd8_hi :
    Real.sqrt ((∑ a, ∑ b,
      (Matrix.of (fun i k : Fin 8 => (2 : ℝ) ^ ((i : ℕ) * (k : ℕ))) :
        Matrix (Fin 8) (Fin 8) ℝ) a b ^ 2) *
      (∑ a, ∑ b,
        (!![268435456 / 78129765, -2097152 / 615195, 32768 / 29295, -1024 / 6615, 64 / 6615,
      -8 / 29295, 2 / 615195, -1 / 78129765; -2097152 / 615195, 3129344 / 615195, -57088 / 29295,
      1912 / 6615, -247 / 13230, 251 / 468720, -253 / 39372480, 1 / 39372480; 32768 / 29295,
      -57088 / 29295, 3212 / 3255, -47 / 280, 467 / 40320, -3431 / 9999360, 251 / 59996160,
      -1 / 59996160; -1024 / 6615, 1912 / 6615, -47 / 280, 6847 / 188160, -25847 / 9031680,
      467 / 5160960, -247 / 216760320, 1 / 216760320; 64 / 6615, -247 / 13230, 467 / 40320,
      -25847 / 9031680, 6847 / 24084480, -47 / 4587520, 239 / 1734082560, -1 / 1734082560;
      -8 / 29295, 251 / 468720, -3431 / 9999360, 467 / 5160960, -47 / 4587520, 803 / 1706557440,
      -223 / 30718033920, 1 / 30718033920; 2 / 615195, -253 / 39372480, 251 / 59996160,
      -247 / 216760320, 239 / 1734082560, -223 / 30718033920, 191 / 1290157424640,
      -1 / 1290157424640; -1 / 78129765, 1 / 39372480, -1 / 59996160, 1 / 216760320,
      -1 / 1734082560, 1 / 30718033920, -1 / 1290157424640, 1 / 163849992929280]
        : Matrix (Fin 8) (Fin 8) ℝ) a b ^ 2)) <
      5.5 * 10 ^ 15 := by
  rw [Real.sqrt_lt' (by norm_num)]
  simp only [Fin.sum_univ_eight, of_apply]
  simp
  norm_num

/-- Helper (no book label, l15:thm:kalman): `(ℝⁿ)^⊥ = {0}`. -/
lemma ch15c_dotPerp_top : dotPerp (⊤ : Submodule ℝ (Fin n → ℝ)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  exact (Submodule.mem_bot ℝ).mpr (dotProduct_self_eq_zero.mp (hx x Submodule.mem_top))

/-- Helper (no book label, l15:thm:kalman): `{0}^⊥ = ℝⁿ`. -/
lemma ch15c_dotPerp_bot : dotPerp (⊥ : Submodule ℝ (Fin n → ℝ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _ y hy
  rw [(Submodule.mem_bot ℝ).mp hy, zero_dotProduct]

/-- Helper (no book label, l15:ex:oscillators): `μ ∈ σ(M)` iff `det(μI - M) = 0`. -/
lemma ch15c_mem_spectrum_iff_det {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ • (1 : Matrix (Fin k) (Fin k) ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]

/-- Helper (no book label, l15:ex:oscillators): the hidden oscillation `δ = (q₁ - q₂)/2` of the
free response, `δ(t) = cos(√3 t) δ(0) + sin(√3 t) δ̇(0)/√3` (energy argument). -/
lemma ch15c_osc_delta (x₀ : Fin 4 → ℝ) (t : ℝ) :
    ((expm !![0, 1, 0, 0; -2, 0, 1, 0; 0, 0, 0, 1; 1, 0, -2, 0] t *ᵥ x₀) 0 -
      (expm !![0, 1, 0, 0; -2, 0, 1, 0; 0, 0, 0, 1; 1, 0, -2, 0] t *ᵥ x₀) 2) / 2 =
      Real.cos (Real.sqrt 3 * t) * ((x₀ 0 - x₀ 2) / 2) +
        Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 * ((x₀ 1 - x₀ 3) / 2) := by
  set A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -2, 0, 1, 0; 0, 0, 0, 1; 1, 0, -2, 0]
  let ℓ1 : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => ((M *ᵥ x₀) 0 - (M *ᵥ x₀) 2) / 2
      map_add' := fun M N => by
        simp only [add_mulVec, Pi.add_apply]
        ring
      map_smul' := fun c M => by
        simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let ℓ2 : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => ((M *ᵥ x₀) 1 - (M *ᵥ x₀) 3) / 2
      map_add' := fun M N => by
        simp only [add_mulVec, Pi.add_apply]
        ring
      map_smul' := fun c M => by
        simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let φ : ℝ → ℝ := fun s => ℓ1 (expm A s)
  let ψ : ℝ → ℝ := fun s => ℓ2 (expm A s)
  have hAy : ∀ y : Fin 4 → ℝ, ((A *ᵥ y) 0 - (A *ᵥ y) 2) / 2 = (y 1 - y 3) / 2 ∧
      ((A *ᵥ y) 1 - (A *ᵥ y) 3) / 2 = -3 * ((y 0 - y 2) / 2) := by
    intro y
    constructor
    · simp [A, mulVec, dotProduct, Fin.sum_univ_four]
    · simp [A, mulVec, dotProduct, Fin.sum_univ_four]
      ring
  have hφ : ∀ s, HasDerivAt φ (ψ s) s := by
    intro s
    have h := ℓ1.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expm A s)
    refine h.congr_deriv ?_
    change (((expm A s * A) *ᵥ x₀) 0 - ((expm A s * A) *ᵥ x₀) 2) / 2 =
      ((expm A s *ᵥ x₀) 1 - (expm A s *ᵥ x₀) 3) / 2
    rw [← expm_commute, ← mulVec_mulVec, (hAy _).1]
  have hψ : ∀ s, HasDerivAt ψ (-3 * φ s) s := by
    intro s
    have h := ℓ2.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expm A s)
    refine h.congr_deriv ?_
    change (((expm A s * A) *ᵥ x₀) 1 - ((expm A s * A) *ᵥ x₀) 3) / 2 =
      -3 * (((expm A s *ᵥ x₀) 0 - (expm A s *ᵥ x₀) 2) / 2)
    rw [← expm_commute, ← mulVec_mulVec, (hAy _).2]
  set a := (x₀ 0 - x₀ 2) / 2
  set b := (x₀ 1 - x₀ 3) / 2
  set r := Real.sqrt 3
  have hr : r * r = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : r ≠ 0 := by positivity
  let G : ℝ → ℝ := fun s => Real.cos (r * s) * a + Real.sin (r * s) / r * b
  let H : ℝ → ℝ := fun s => -(r * Real.sin (r * s)) * a + Real.cos (r * s) * b
  have hc : ∀ s, HasDerivAt (fun s => Real.cos (r * s)) (-Real.sin (r * s) * r) s := fun s =>
    (Real.hasDerivAt_cos (r * s)).comp s ((hasDerivAt_id s).const_mul r |>.congr_deriv
      (by simp))
  have hs : ∀ s, HasDerivAt (fun s => Real.sin (r * s)) (Real.cos (r * s) * r) s := fun s =>
    (Real.hasDerivAt_sin (r * s)).comp s ((hasDerivAt_id s).const_mul r |>.congr_deriv
      (by simp))
  have hG : ∀ s, HasDerivAt G (H s) s := by
    intro s
    refine (((hc s).mul_const a).add (((hs s).div_const r).mul_const b)).congr_deriv ?_
    simp only [H]
    field_simp
  have hH : ∀ s, HasDerivAt H (-3 * G s) s := by
    intro s
    refine ((((hs s).const_mul r).neg.mul_const a).add ((hc s).mul_const b)).congr_deriv ?_
    simp only [G]
    rw [show (3 : ℝ) = r * r from hr.symm]
    field_simp
    ring
  let E : ℝ → ℝ := fun s => 3 * (φ s - G s) ^ 2 + (ψ s - H s) ^ 2
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    refine ((((hφ s).sub (hG s)).pow 2).const_mul 3 |>.add
      (((hψ s).sub (hH s)).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.sub_apply]
    ring
  have hE0 : E 0 = 0 := by
    have h1 : φ 0 = a := by
      change ((expm A 0 *ᵥ x₀) 0 - (expm A 0 *ᵥ x₀) 2) / 2 = a
      rw [expm_zero, one_mulVec]
    have h2 : ψ 0 = b := by
      change ((expm A 0 *ᵥ x₀) 1 - (expm A 0 *ᵥ x₀) 3) / 2 = b
      rw [expm_zero, one_mulVec]
    simp [E, G, H, h1, h2]
  have hEt : E t = 0 := by
    rw [← hE0]
    exact is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt) (fun s => (hE s).deriv) t 0
  have hsq : (φ t - G t) ^ 2 = 0 := by
    nlinarith [sq_nonneg (φ t - G t), sq_nonneg (ψ t - H t)]
  have := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
  exact this

/-- Helper (no book label, l15:ex:oscillators): two vectors with only the trivial vanishing
combination span a plane. -/
lemma ch15c_finrank_span_pair (v w : Fin n → ℝ)
    (h : ∀ s t : ℝ, s • v + t • w = 0 → s = 0 ∧ t = 0) :
    Module.finrank ℝ (Submodule.span ℝ {v, w}) = 2 := by
  have hli : LinearIndependent ℝ ![v, w] := LinearIndependent.pair_iff.mpr h
  have := finrank_span_eq_card hli
  rw [Matrix.range_cons_cons_empty, Fintype.card_fin] at this
  exact this

/-- Helper (no book label, l15:ex:oscillators): `μ² + 3 = (μ - i√3)(μ + i√3)`. -/
lemma ch15c_sq_add_three (μ : ℂ) :
    μ ^ 2 + 3 = (μ - Real.sqrt 3 * Complex.I) * (μ + Real.sqrt 3 * Complex.I) := by
  have h1 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (-1 : ℂ) * h1 + ((Real.sqrt 3 : ℂ) ^ 2) * Complex.I_sq

/-- Helper (no book label, l15:ex:oscillators): `μ² + 1 = (μ - i)(μ + i)`. -/
lemma ch15c_sq_add_one (μ : ℂ) : μ ^ 2 + 1 = (μ - Complex.I) * (μ + Complex.I) := by
  linear_combination Complex.I_sq

/-- Helper (no book label, l15:thm:kalman): membership in `S^⊥` (`dotPerp`). -/
lemma ch15c_mem_dotPerp (S : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x ∈ dotPerp S ↔ ∀ y ∈ S, y ⬝ᵥ x = 0 := Iff.rfl

/-- Helper (no book label, l15:thm:kalman): `S ∩ S^⊥ = {0}`. -/
lemma ch15c_inf_dotPerp_self (S : Submodule ℝ (Fin n → ℝ)) : S ⊓ dotPerp S = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx, hp⟩
  exact (Submodule.mem_bot ℝ).mpr (dotProduct_self_eq_zero.mp (hp x hx))

/-- Helper (no book label, l15:thm:kalman): `x ⊥ span{v}` iff `v ⬝ x = 0`. -/
lemma ch15c_mem_dotPerp_span (v x : Fin n → ℝ) :
    x ∈ dotPerp (Submodule.span ℝ {v}) ↔ v ⬝ᵥ x = 0 := by
  rw [ch15c_mem_dotPerp]
  constructor
  · intro h
    exact h v (Submodule.subset_span rfl)
  · intro h y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_dotProduct, h, smul_zero]

/-- Helper (no book label, l15:ex:hidden): a line `span{v}` in `ℝ²` with `v₁ = 1`, as an
equation. -/
lemma ch15c_mem_span_fin_two (v x : Fin 2 → ℝ) (hv : v 0 = 1) :
    x ∈ Submodule.span ℝ {v} ↔ x 1 = v 1 * x 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [hv, mul_comm]
  · intro h
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · simp [hv]
    · simp [h, mul_comm]

/-- Helper (no book label, l15:ex:hidden): `e^{At}` from a diagonalization `A = V diag(d) W`,
`WV = I`. -/
lemma ch15c_expm_of_diag {k : ℕ} (A V W : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ)
    (hWV : W * V = 1) (hA : A = V * Matrix.diagonal d * W) (t : ℝ) :
    expm A t = V * Matrix.diagonal (fun i => Real.exp (t * d i)) * W := by
  have hW : IsUnit W.det := Matrix.isUnit_det_of_right_inverse hWV
  have hinv : W⁻¹ = V := Matrix.inv_eq_right_inv hWV
  rw [hA, ← hinv, expm_similarity _ _ hW, Ch13.expm_diagonal]

/-! ### Reachable and unobservable subspaces -/

/-- `l15:def:subspaces` The reachable subspace `ℛ(A, B)` is the range of the controllability
matrix and the unobservable subspace `𝓝(A, C)` is the nullspace of the observability matrix
(`reachSub`, `unobsSub`, unfolded). -/
theorem subspaces_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    reachSub A B = LinearMap.range (ctrbMatrix A B).mulVecLin ∧
    unobsSub A C = LinearMap.ker (obsMatrix A C).mulVecLin :=
  LinearSystems.subspaces_spec A B C

/-- `l15:pro:extremal` (part: i) `ℛ(𝒞)` is the smallest `A`-invariant subspace containing
`ℛ(B)`: it is `A`-invariant, it contains the columns of `B`, and every `A`-invariant subspace
containing `ℛ(B)` contains it. -/
theorem reachSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ x ∈ reachSub A B, A *ᵥ x ∈ reachSub A B) ∧
    (∀ j : Fin m, (fun i => B i j) ∈ reachSub A B) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      LinearMap.range B.mulVecLin ≤ V → reachSub A B ≤ V :=
  LinearSystems.reachSub_extremal A B

/-- `l15:pro:extremal` (part: ii) `𝓝(𝒪)` is the largest `A`-invariant subspace contained in
`𝓝(C)`: it is `A`-invariant, `C` vanishes on it, and every `A`-invariant subspace on which `C`
vanishes is contained in it. -/
theorem unobsSub_extremal (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ x ∈ unobsSub A C, A *ᵥ x ∈ unobsSub A C) ∧
    (∀ x ∈ unobsSub A C, C *ᵥ x = 0) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      (∀ x ∈ V, C *ᵥ x = 0) → V ≤ unobsSub A C :=
  LinearSystems.unobsSub_extremal A C

set_option linter.flexible false in
/-- `l15:ex:twin` (part: the example) Two identical systems, `A = -I`, `B = (1, 1)ᵀ`,
`C = [1, 0]`: `AB = -B`, `𝒞 = [1, -1; 1, -1]` of rank `1`, `ℛ(𝒞) = span{(1, 1)}`, an
`A`-invariant line with `A(1, 1) = -(1, 1)`, the smallest subspace containing `B` at all, and
contained in every `A`-invariant subspace containing `(1, 1)`; `CA = [-1, 0]`,
`𝒪 = [1, 0; -1, 0]` of rank `1`, `𝓝(𝒪) = span{e₂}`, `A`-invariant with `C` vanishing on it;
the only larger subspace is `ℝ²`, on which `C` does not vanish; `𝓝(C) = span{e₂}`.
DECISION: `𝒞`, `𝒪` for `m = p = 1` are compared with the book's square matrices after
reindexing `(k, 0) ↦ k` (as in Ch. 14). -/
theorem twin_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let L : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 1]}
    let E : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![0, 1]}
    A * B = -B ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, -1; 1, -1] ∧
    (ctrbMatrix A B).rank = 1 ∧
    reachSub A B = L ∧
    (∀ x ∈ L, A *ᵥ x ∈ L) ∧
    A *ᵥ ![1, 1] = -![1, 1] ∧
    (∀ V : Submodule ℝ (Fin 2 → ℝ), (fun i => B i 0) ∈ V → L ≤ V) ∧
    (∀ V : Submodule ℝ (Fin 2 → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) → ![1, 1] ∈ V → L ≤ V) ∧
    C * A = !![-1, 0] ∧
    (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![1, 0; -1, 0] ∧
    (obsMatrix A C).rank = 1 ∧
    unobsSub A C = E ∧
    (∀ x ∈ E, A *ᵥ x ∈ E) ∧
    (∀ x ∈ E, C *ᵥ x = 0) ∧
    (∀ V : Submodule ℝ (Fin 2 → ℝ), E < V → V = ⊤) ∧
    (∃ x : Fin 2 → ℝ, C *ᵥ x ≠ 0) ∧
    LinearMap.ker C.mulVecLin = E := by
  intro A B C L E
  have hC : ctrbMatrix A B = Matrix.of fun _ q => if q.1 = 0 then 1 else -1 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hO : obsMatrix A C = Matrix.of fun q j => if j = 0 then (if q.1 = 0 then 1 else -1)
      else 0 := by
    ext ⟨k, i⟩ j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : reachSub A B = L := by
    ext x
    simp only [reachSub, LinearMap.mem_range, mulVecLin_apply, L, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v (0, 0) - v (1, 0), ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type] <;> ring
    · rintro ⟨c, rfl⟩
      refine ⟨Pi.single (0, 0) c, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type]
  have hKC : LinearMap.ker C.mulVecLin = E := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, E, Submodule.mem_span_singleton]
    constructor
    · intro h
      have := congrFun h 0
      simp [C, mulVec, dotProduct, Fin.sum_univ_two] at this
      exact ⟨x 1, by ext i; fin_cases i <;> simp [this]⟩
    · rintro ⟨c, rfl⟩
      ext i
      fin_cases i
      simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  have hU : unobsSub A C = E := by
    ext x
    simp only [unobsSub, LinearMap.mem_ker, mulVecLin_apply, E, Submodule.mem_span_singleton]
    constructor
    · intro h
      have := congrFun h (0, 0)
      simp [hO, mulVec, dotProduct] at this
      exact ⟨x 1, by ext i; fin_cases i <;> simp [this]⟩
    · rintro ⟨c, rfl⟩
      ext ⟨k, i⟩
      simp [hO, mulVec, dotProduct]
  have hE1 : Module.finrank ℝ E = 1 := finrank_span_singleton (by simp)
  obtain ⟨hRA, hRB, hRV⟩ := reachSub_extremal A B
  obtain ⟨hUA, hUC, -⟩ := unobsSub_extremal A C
  have hspan : ∀ V : Submodule ℝ (Fin 2 → ℝ), ![1, 1] ∈ V → L ≤ V := fun V h =>
    (Submodule.span_le).mpr (Set.singleton_subset_iff.mpr h)
  have hB0 : (fun i => B i 0) = ![1, 1] := by ext i; fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_, hR, ?_, ?_, ?_, fun V _ h => hspan V h, ?_, ?_, ?_, hU, ?_, ?_, ?_, ?_,
    hKC⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hC]
  · refine rank_eq_one_of_two_rows _ (Pi.single (0, 0) 1) ?_ ![1, -1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [hC, mulVec, dotProduct, Fintype.sum_prod_type] at this
    · ext q
      simp [hC, vecMul, dotProduct, Fin.sum_univ_two]
  · intro x hx
    rw [← hR] at hx ⊢
    exact hRA x hx
  · ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · intro V h
    rw [hB0] at h
    exact hspan V h
  · ext i j
    fin_cases i; fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hO]
  · rw [← rank_transpose]
    refine rank_eq_one_of_two_rows _ (Pi.single (0, 0) 1) ?_ ![0, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [hO, mulVec, dotProduct, Fintype.sum_prod_type] at this
    · ext q
      simp [hO, vecMul, dotProduct]
  · intro x hx
    rw [← hU] at hx ⊢
    exact hUA x hx
  · intro x hx
    rw [← hU] at hx
    exact hUC x hx
  · intro V hV
    have h1 := Submodule.finrank_lt_finrank_of_lt hV
    have h2 := Submodule.finrank_le V
    rw [hE1] at h1
    rw [Module.finrank_fin_fun] at h2
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  · refine ⟨![1, 0], fun h => ?_⟩
    have := congrFun h 0
    simp [C, mulVec, dotProduct] at this

/-- `l15:ex:twin` (part: the general pattern) When `𝓝(C)` is `A`-invariant it is the
unobservable subspace, and when `ℛ(B)` is `A`-invariant it is the reachable subspace. -/
theorem invariant_kernel_range (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    ((∀ x ∈ LinearMap.ker C.mulVecLin, A *ᵥ x ∈ LinearMap.ker C.mulVecLin) →
      unobsSub A C = LinearMap.ker C.mulVecLin) ∧
    ((∀ x ∈ LinearMap.range B.mulVecLin, A *ᵥ x ∈ LinearMap.range B.mulVecLin) →
      reachSub A B = LinearMap.range B.mulVecLin) := by
  obtain ⟨_, hC1, hV1⟩ := unobsSub_extremal A C
  obtain ⟨_, _, hV2⟩ := reachSub_extremal A B
  refine ⟨fun h => le_antisymm (fun x hx => hC1 x hx) (hV1 _ h fun x hx => hx),
    fun h => le_antisymm (hV2 _ h le_rfl) ?_⟩
  rintro x ⟨w, rfl⟩
  change B *ᵥ w ∈ reachSub A B
  have h := pow_mul_mulVec_mem_range A B 0 w
  rwa [pow_zero, Matrix.one_mul] at h

/-! ### The controllability decomposition -/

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
    ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T :=
  LinearSystems.ctrb_decomposition A B k hk hk0 hkn P hP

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
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly :=
  LinearSystems.ctrb_modes A B k hk hk0 hkn P hP

set_option linter.flexible false in
/-- `l15:ex:ctrb` Two tanks and a sump. `𝒞 = [1, -1, 1; 1, -1, 1; 0, 2, -6]`, whose second and
third columns are `-1` and `1` times the first plus `2` and `-6` times `e₃`; `rank 𝒞 = 2`,
`ℛ(𝒞) = span{(1, 1, 0), e₃}`; eigenvalues `-1, -1, -2`. With `P` as given (a valid basis),
`P⁻¹`, `z₁ = ((x₁ + x₂)/2, x₃)`, `z₂ = (x₁ - x₂)/2`, `Â`, `B̂` as displayed, `A₁₁`, `A₁₂ = 0`,
`A₂₂ = -1`, `B₁ = (1, 0)ᵀ`; `[B₁  A₁₁B₁] = [1, -1; 0, 2]` of rank `2`; the uncontrollable mode
is `σ(A₂₂) = {-1}` (for every valid basis); PBH ranks `2` at `s = -1` and `3` at `s = -2`;
`-1` is also a mode of `A₁₁`; `(s+1)²(s+2) = (s+1)(s+2) · (s+1)`; the difference of the twin
levels decays at rate `1` whatever the input.
DECISION: "decays at rate 1 … nothing the pump does will change that" is
`x₁(t) - x₂(t) = e^{-t}(x₁(0) - x₂(0))` for every admissible input. -/
theorem tanks_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 1, 1, -2]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 0]
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 1, 0, -1; 0, 1, 0]
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 2, -2]
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let 𝒞 := (ctrbMatrix A B).submatrix id (fun k : Fin 3 => (k, (0 : Fin 1)))
    𝒞 = !![1, -1, 1; 1, -1, 1; 0, 2, -6] ∧
    (fun i => 𝒞 i 1) = -(fun i => 𝒞 i 0) + (2 : ℝ) • ![0, 0, 1] ∧
    (fun i => 𝒞 i 2) = (fun i => 𝒞 i 0) + (-6 : ℝ) • ![0, 0, 1] ∧
    (ctrbMatrix A B).rank = 2 ∧
    reachSub A B = Submodule.span ℝ {![1, 1, 0], ![0, 0, 1]} ∧
    spectrum ℂ (toℂ A) = {-1, -2} ∧
    A.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X + 2) ∧
    IsCtrbBasis A B P ∧
    P⁻¹ = !![1 / 2, 1 / 2, 0; 0, 0, 1; 1 / 2, -1 / 2, 0] ∧
    (∀ x : Fin 3 → ℝ, P⁻¹ *ᵥ x = ![(x 0 + x 1) / 2, x 2, (x 0 - x 1) / 2]) ∧
    P⁻¹ * A * P = !![-1, 0, 0; 2, -2, 0; 0, 0, -1] ∧
    P⁻¹ * B = !![1; 0; 0] ∧
    (P⁻¹ * A * P).submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num)) = A₁₁ ∧
    (P⁻¹ * A * P).submatrix (Fin.castLE (by norm_num : 2 ≤ 3)) (fun _ : Fin 1 => (2 : Fin 3)) =
      0 ∧
    (P⁻¹ * A * P) 2 2 = -1 ∧
    (P⁻¹ * B).submatrix (Fin.castLE (by norm_num)) id = B₁ ∧
    (ctrbMatrix A₁₁ B₁).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, -1; 0, 2] ∧
    (ctrbMatrix A₁₁ B₁).rank = 2 ∧
    (∀ P' : Matrix (Fin 3) (Fin 3) ℝ, IsCtrbBasis A B P' →
      spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P'⁻¹ * A * P'))) = {-1}) ∧
    (fromCols ((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) B).submatrix id
      finSumFinEquiv.symm = !![0, 0, 0, 1; 0, 0, 0, 1; -1, -1, 1, 0] ∧
    (fromCols ((-1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 2 ∧
    (fromCols ((-2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) B).submatrix id
      finSumFinEquiv.symm = !![-1, 0, 0, 1; 0, -1, 0, 1; -1, -1, 0, 0] ∧
    (fromCols ((-2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 3 ∧
    spectrum ℂ (toℂ A₁₁) = {-1, -2} ∧
    A₁₁.charpoly = (Polynomial.X + 1) * (Polynomial.X + 2) ∧
    (!![-1] : Matrix (Fin 1) (Fin 1) ℝ).charpoly = Polynomial.X + 1 ∧
    ∀ (u : ℝ → Fin 1 → ℝ) (x₀ : Fin 3 → ℝ) (t : ℝ), 0 ≤ t → Admissible t u →
      finalState A B t x₀ u 0 - finalState A B t x₀ u 1 = Real.exp (-t) * (x₀ 0 - x₀ 1) := by
  intro A B P A₁₁ B₁ 𝒞
  have hC : ctrbMatrix A B = Matrix.of fun i (q : Fin 3 × Fin 1) =>
      (!![1, -1, 1; 1, -1, 1; 0, 2, -6] : Matrix (Fin 3) (Fin 3) ℝ) i q.1 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hR : reachSub A B = Submodule.span ℝ {![1, 1, 0], ![0, 0, 1]} := by
    ext x
    simp only [reachSub, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_span_pair]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v (0, 0) - v (1, 0) + v (2, 0), 2 * v (1, 0) - 6 * v (2, 0), ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      all_goals ring
    · rintro ⟨a, b, rfl⟩
      refine ⟨fun q => if q.1 = 0 then a + b / 2 else if q.1 = 1 then b / 2 else 0, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      ring
  have hk : Module.finrank ℝ (reachSub A B) = 2 := by
    rw [hR]
    have hli : LinearIndependent ℝ ![(![1, 1, 0] : Fin 3 → ℝ), ![0, 0, 1]] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp at h0 h2
      exact ⟨h0, h2⟩
    have hrange : Set.range ![(![1, 1, 0] : Fin 3 → ℝ), ![0, 0, 1]] =
        {![1, 1, 0], ![0, 0, 1]} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [cons_val_zero, cons_val_one]
      tauto
    have := finrank_span_eq_card hli
    rw [hrange] at this
    exact this.trans (Fintype.card_fin 2)
  have hPinv : P⁻¹ = !![1 / 2, 1 / 2, 0; 0, 0, 1; 1 / 2, -1 / 2, 0] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp [P]
  have hP : IsCtrbBasis A B P := by
    refine ⟨hdet, fun j hj => ?_⟩
    rw [hk] at hj
    rw [hR]
    fin_cases j
    · refine Submodule.subset_span (Or.inl ?_)
      ext i; fin_cases i <;> rfl
    · refine Submodule.subset_span (Or.inr ?_)
      ext i; fin_cases i <;> rfl
    · simp at hj
  have hAhat : P⁻¹ * A * P = !![-1, 0, 0; 2, -2, 0; 0, 0, -1] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hPB : P⁻¹ * B = !![1; 0; 0] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hcp : A.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X + 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    simp [A]
    ring_nf
    simp [Polynomial.C_ofNat]
    ring
  obtain ⟨hm1, hm2, -, hm4, -⟩ := ctrb_modes A B 2 hk (by norm_num) (by norm_num) P hP
  have he2 : (idxSet 2 3 : Finset (Fin 3)).orderEmbOfFin rfl ⟨0, by decide⟩ = 2 :=
    Fin.ext (by rw [idxSet_orderEmbOfFin_val 2 3 le_rfl]; rfl)
  have hspec : spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P⁻¹ * A * P))) = {-1} := by
    rw [ch15a_spectrum_size_one (by decide) _ ⟨0, by decide⟩]
    simp [toℂ, blk, he2, hAhat]
  have hpbh1 := hm1 (-1)
  have hpbh2 := hm1 (-2)
  have hlt1 := (hm2 (-1)).mpr (by rw [hspec]; rfl)
  have hlt2 : ¬ _ := fun h => (by norm_num : (-2 : ℂ) ≠ -1) ((hspec ▸ (hm2 (-2)).mp h :
    (-2 : ℂ) ∈ ({-1} : Set ℂ)))
  have hle2 :=
    (fromCols ((-2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank_le_card_height
  rw [Fintype.card_fin] at hle2
  have hs0 : ((finSumFinEquiv.symm (0 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inl 0 := rfl
  have hs1 : ((finSumFinEquiv.symm (1 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inl 1 := rfl
  have hs2 : ((finSumFinEquiv.symm (2 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inl 2 := rfl
  have hs3 : ((finSumFinEquiv.symm (3 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inr 0 := rfl
  have hw : ∀ (s : ℝ) (y : Fin 3 → ℝ), ![1, -1, 0] ⬝ᵥ (expm A s *ᵥ y) =
      Real.exp (-s) * (![1, -1, 0] ⬝ᵥ y) := by
    intro s y
    have hAw : Aᵀ *ᵥ ![1, -1, 0] = (-1 : ℝ) • ![1, -1, 0] := by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    rw [dotProduct_mulVec, ← mulVec_transpose, expm_transpose,
      ch15a_expm_mulVec_eigen Aᵀ _ (-1) hAw s, smul_dotProduct, smul_eq_mul, neg_one_mul]
  refine ⟨?_, ?_, ?_, hk, hR, ?_, hcp, hP, hPinv, fun x => ?_, hAhat, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun P' hP' => by rw [hm4 P' hP', hspec], ?_, by omega, ?_, by omega, ?_, ?_, ?_,
    fun u x₀ t _ _ => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [𝒞, hC]
  · ext i
    fin_cases i <;> simp [𝒞, hC]
  · ext i
    fin_cases i <;> simp [𝒞, hC]
  · ext s
    rw [ch15a_mem_spectrum_toℂ, hcp]
    simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · left; linear_combination (pow_eq_zero_iff (two_ne_zero)).mp h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> norm_num
  · rw [hPinv]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · exact hPB
  · rw [hAhat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hAhat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hAhat]
    rfl
  · rw [hPB]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i k
    fin_cases i <;> fin_cases k <;>
      simp [ctrbMatrix, A₁₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← controllableOn_iff_rank_ctrb _ _ one_pos, controllableOn_iff_det_ctrb _ _ one_pos,
      Matrix.det_fin_two]
    simp [ctrbMatrix, A₁₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, fromCols, hs0, hs1, hs2, hs3]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, fromCols, hs0, hs1, hs2, hs3]
    all_goals norm_num
  · ext s
    rw [mem_spectrum_fin_two]
    simp only [toℂ, A₁₁, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    constructor
    · intro h
      have h' : (s + 1) * (s + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> norm_num
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [A₁₁, Polynomial.C_ofNat]
    ring
  · rw [Matrix.charpoly, Matrix.det_unique]
    simp
  · have key : ![1, -1, 0] ⬝ᵥ finalState A B t x₀ u = Real.exp (-t) * (![1, -1, 0] ⬝ᵥ x₀) := by
      unfold finalState
      rw [dotProduct_add, hw, ch15a_dot_integral_eq_zero _ _ 0 t (fun τ => ?_), add_zero]
      rw [hw]
      simp [B, mulVec, dotProduct, Fin.sum_univ_three]
    simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using key

set_option linter.flexible false in
/-- `l15:ex:jordan` One eigenvalue on both sides. `A` = Jordan block of size two plus a `1×1`
block, all eigenvalue `1`, `B = (0, 1, 1)ᵀ`: `AB = (1, 1, 1)`, `A²B = (2, 1, 1) = 2AB - B`,
`𝒞` as displayed, `rank 𝒞 = 2`, `ℛ(𝒞) = span{e₁, (0, 1, 1)}`; `P = [e₁, (0, 1, 1), e₃]` is a
valid basis; `Ae₁ = e₁`, `A(0, 1, 1) = (1, 1, 1) = e₁ + (0, 1, 1)`, `Ae₃ = e₃`; `Â`, `B̂` as
displayed; `A₁₁ = [1, 1; 0, 1]`, `B₁ = (0, 1)ᵀ` controllable, `A₂₂ = 1`; the uncontrollable
mode is `1` (every valid basis), as are both controllable modes; `(s-1)³ = (s-1)² (s-1)`; `A`
has only two independent eigenvectors and a single eigenvalue; the PBH matrix at `s = 1` is as
displayed, of rank `2 = k + rank(1 - 1)`. -/
theorem jordan_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 1]
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 1, 1]
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    A * B = !![1; 1; 1] ∧ A ^ 2 * B = !![2; 1; 1] ∧ A ^ 2 * B = 2 • (A * B) - B ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 3 => (k, (0 : Fin 1))) =
      !![0, 1, 2; 1, 1, 1; 1, 1, 1] ∧
    (ctrbMatrix A B).rank = 2 ∧
    reachSub A B = Submodule.span ℝ {![1, 0, 0], ![0, 1, 1]} ∧
    IsCtrbBasis A B P ∧
    A *ᵥ ![1, 0, 0] = ![1, 0, 0] ∧
    A *ᵥ ![0, 1, 1] = ![1, 1, 1] ∧ A *ᵥ ![0, 1, 1] = ![1, 0, 0] + ![0, 1, 1] ∧
    A *ᵥ ![0, 0, 1] = ![0, 0, 1] ∧
    P⁻¹ * A * P = !![1, 1, 0; 0, 1, 0; 0, 0, 1] ∧
    P⁻¹ * B = !![0; 1; 0] ∧
    (P⁻¹ * A * P).submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num)) = A₁₁ ∧
    (P⁻¹ * B).submatrix (Fin.castLE (by norm_num)) id = B₁ ∧
    (ctrbMatrix A₁₁ B₁).rank = 2 ∧
    (P⁻¹ * A * P) 2 2 = 1 ∧
    (∀ P' : Matrix (Fin 3) (Fin 3) ℝ, IsCtrbBasis A B P' →
      spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P'⁻¹ * A * P'))) = {1}) ∧
    spectrum ℂ (toℂ A₁₁) = {1} ∧
    A.charpoly = (Polynomial.X - 1) ^ 3 ∧ A₁₁.charpoly = (Polynomial.X - 1) ^ 2 ∧
    spectrum ℂ (toℂ A) = {1} ∧
    Module.finrank ℝ (LinearMap.ker (A - 1).mulVecLin) = 2 ∧
    (fromCols ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) B).submatrix id
      finSumFinEquiv.symm = !![0, -1, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1] ∧
    (fromCols ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 2 ∧
    (fromCols ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank =
      2 + ((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - toℂ !![1]).rank := by
  intro A B P A₁₁ B₁
  have hAB : A * B = !![1; 1; 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hA2B : A ^ 2 * B = !![2; 1; 1] := by
    rw [sq, Matrix.mul_assoc, hAB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hC : ctrbMatrix A B = Matrix.of fun i (q : Fin 3 × Fin 1) =>
      (!![0, 1, 2; 1, 1, 1; 1, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) i q.1 := by
    ext i ⟨k, j⟩
    fin_cases k <;> fin_cases j
    · fin_cases i <;> simp [ctrbMatrix, B]
    · fin_cases i <;> simp [ctrbMatrix, hAB]
    · fin_cases i <;> simp [ctrbMatrix, hA2B]
  have hR : reachSub A B = Submodule.span ℝ {![1, 0, 0], ![0, 1, 1]} := by
    ext x
    simp only [reachSub, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_span_pair]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v (1, 0) + 2 * v (2, 0), v (0, 0) + v (1, 0) + v (2, 0), ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    · rintro ⟨a, b, rfl⟩
      refine ⟨fun q => if q.1 = 0 then b - a else if q.1 = 1 then a else 0, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hk : Module.finrank ℝ (reachSub A B) = 2 := by
    rw [hR]
    refine ch15a_finrank_span_pair _ _ fun s t h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  have hPinv : P⁻¹ = !![1, 0, 0; 0, 1, 0; 0, -1, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp [P]
  have hP : IsCtrbBasis A B P := by
    refine ⟨hdet, fun j hj => ?_⟩
    rw [hk] at hj
    rw [hR]
    fin_cases j
    · refine Submodule.subset_span (Or.inl ?_)
      ext i; fin_cases i <;> rfl
    · refine Submodule.subset_span (Or.inr ?_)
      ext i; fin_cases i <;> rfl
    · simp at hj
  have hAhat : P⁻¹ * A * P = !![1, 1, 0; 0, 1, 0; 0, 0, 1] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_three]
  have hPB : P⁻¹ * B = !![0; 1; 0] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three]
  have hcp : A.charpoly = (Polynomial.X - 1) ^ 3 := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    simp [A]
    ring
  obtain ⟨hm1, hm2, -, hm4, -⟩ := ctrb_modes A B 2 hk (by norm_num) (by norm_num) P hP
  have he2 : (idxSet 2 3 : Finset (Fin 3)).orderEmbOfFin rfl ⟨0, by decide⟩ = 2 :=
    Fin.ext (by rw [idxSet_orderEmbOfFin_val 2 3 le_rfl]; rfl)
  have hspec : spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P⁻¹ * A * P))) = {1} := by
    rw [ch15a_spectrum_size_one (by decide) _ ⟨0, by decide⟩]
    simp [toℂ, blk, he2, hAhat]
  have hpbh := hm1 1
  have hlt := (hm2 1).mpr (by rw [hspec]; rfl)
  have hs0 : ((finSumFinEquiv.symm (0 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inl 0 := rfl
  have hs1 : ((finSumFinEquiv.symm (1 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inl 1 := rfl
  have hs2 : ((finSumFinEquiv.symm (2 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inl 2 := rfl
  have hs3 : ((finSumFinEquiv.symm (3 : Fin 4)) : Fin 3 ⊕ Fin 1) = Sum.inr 0 := rfl
  have hrank2 : (fromCols ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 2 := by
    omega
  refine ⟨hAB, hA2B, ?_, ?_, hk, hR, hP, ?_, ?_, ?_, ?_, hAhat, hPB, ?_, ?_, ?_, ?_,
    fun P' hP' => by rw [hm4 P' hP', hspec], ?_, hcp, ?_, ?_, ?_, ?_, hrank2, ?_⟩
  · rw [hA2B, hAB]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
    all_goals norm_num
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hC]
  · ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hAhat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hPB]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [← controllableOn_iff_rank_ctrb _ _ one_pos, controllableOn_iff_det_ctrb _ _ one_pos,
      Matrix.det_fin_two]
    simp [ctrbMatrix, A₁₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hAhat]
    rfl
  · ext s
    rw [mem_spectrum_fin_two]
    simp only [toℂ, A₁₁, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Set.mem_singleton_iff]
    push_cast
    constructor
    · intro h
      have h' : (s - 1) ^ 2 = 0 := by linear_combination h
      linear_combination pow_eq_zero_iff (two_ne_zero) |>.mp h'
    · rintro rfl
      norm_num
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [A₁₁]
    ring
  · ext s
    rw [ch15a_mem_spectrum_toℂ, hcp]
    simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one, Set.mem_singleton_iff]
    constructor
    · intro h
      linear_combination (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp h
    · rintro rfl
      norm_num
  · have hker : LinearMap.ker (A - 1).mulVecLin = Submodule.span ℝ {![1, 0, 0], ![0, 0, 1]} := by
      ext x
      simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_pair]
      constructor
      · intro h
        have h0 := congrFun h 0
        simp [A, mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at h0
        refine ⟨x 0, x 2, ?_⟩
        ext i
        fin_cases i <;> simp [h0]
      · rintro ⟨a, b, rfl⟩
        ext i
        fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply]
    rw [hker]
    refine ch15a_finrank_span_pair _ _ fun s t h => ?_
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, fromCols, hs0, hs1, hs2, hs3]
  · have h0 : (1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - toℂ !![1] = 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [toℂ]
    rw [h0, Matrix.rank_zero, hrank2]

/-! ### The observability decomposition -/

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
    ∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T :=
  LinearSystems.obsv_decomposition A C k hk hk0 hkn P hP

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
    A.charpoly = A₁₁.charpoly * A₂₂.charpoly :=
  LinearSystems.obsv_modes A C k hk hk0 hkn P hP

set_option linter.flexible false in
/-- `l15:ex:obsv` An oscillator, a filter and one sensor. Eigenvalues `-1, -2, -1`;
`𝒪 = [1, 0, 1; 1, 1, -1; -3, -2, 1]`, third row `= -1·first - 2·second`, `rank 𝒪 = 2`,
`𝓝(𝒪) = span{(-1, 2, 1)}`; `A(-1, 2, 1) = (2, -4, -2) = -2(-1, 2, 1)`, `C(-1, 2, 1) = 0` (PBH
fails at `-2`); from `(-1, 2, 1)` the position is `q(t) = -e^{-2t}` and the output is `0` for
all time. `P`, `P⁻¹`, `z₁ = (x₁ + x₃, x₂ - 2x₃)`, `z₂ = x₃`, `Â`, `Ĉ` as displayed (`P` a valid
basis); `A₁₁ = [1, 1; -4, -3]`, `A₂₁ = [1, 0]`, `A₂₂ = -2`, `C₁ = [1, 0]`;
`[C₁; C₁A₁₁] = [1, 0; 1, 1]` invertible; `A₁₁` has characteristic polynomial
`s² + 2s + 1 = (s + 1)²`; the unobservable mode is `σ(A₂₂) = {-2}` (every valid basis); the
output is `z₁₁` and `ż₁₁ = z₁₁ + z₁₂`, `ż₁₂ = -4z₁₁ - 3z₁₂`. -/
theorem oscFilter_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -2, -3, 0; 1, 0, -1]
    let C : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 1]
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, -1; 0, 1, 2; 0, 0, 1]
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -4, -3]
    let C₁ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let 𝒪 := (obsMatrix A C).submatrix (fun k : Fin 3 => (k, (0 : Fin 1))) id
    spectrum ℂ (toℂ A) = {-1, -2} ∧
    A.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X + 2) ∧
    𝒪 = !![1, 0, 1; 1, 1, -1; -3, -2, 1] ∧
    𝒪 2 = -𝒪 0 - 2 • 𝒪 1 ∧
    (obsMatrix A C).rank = 2 ∧
    unobsSub A C = Submodule.span ℝ {![-1, 2, 1]} ∧
    A *ᵥ ![-1, 2, 1] = ![2, -4, -2] ∧ A *ᵥ ![-1, 2, 1] = (-2 : ℝ) • ![-1, 2, 1] ∧
    C *ᵥ ![-1, 2, 1] = 0 ∧
    (∀ t : ℝ, (expm A t *ᵥ ![-1, 2, 1]) 0 = -Real.exp (-2 * t)) ∧
    (∀ t : ℝ, C *ᵥ (expm A t *ᵥ ![-1, 2, 1]) = 0) ∧
    IsObsvBasis A C P ∧
    P⁻¹ = !![1, 0, 1; 0, 1, -2; 0, 0, 1] ∧
    (∀ x : Fin 3 → ℝ, P⁻¹ *ᵥ x = ![x 0 + x 2, x 1 - 2 * x 2, x 2]) ∧
    P⁻¹ * A * P = !![1, 1, 0; -4, -3, 0; 1, 0, -2] ∧
    C * P = !![1, 0, 0] ∧
    (P⁻¹ * A * P).submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num)) = A₁₁ ∧
    (P⁻¹ * A * P).submatrix (fun _ : Fin 1 => (2 : Fin 3)) (Fin.castLE (by norm_num)) =
      !![1, 0] ∧
    (P⁻¹ * A * P) 2 2 = -2 ∧
    (C * P).submatrix id (Fin.castLE (by norm_num)) = C₁ ∧
    (obsMatrix A₁₁ C₁).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![1, 0; 1, 1] ∧
    IsUnit (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det ∧
    A₁₁.charpoly = Polynomial.X ^ 2 + 2 * Polynomial.X + 1 ∧
    A₁₁.charpoly = (Polynomial.X + 1) ^ 2 ∧
    (∀ P' : Matrix (Fin 3) (Fin 3) ℝ, IsObsvBasis A C P' →
      spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P'⁻¹ * A * P'))) = {-2}) ∧
    (∀ x : Fin 3 → ℝ, (C *ᵥ x) 0 = (P⁻¹ *ᵥ x) 0) ∧
    (∀ z : Fin 3 → ℝ, ((P⁻¹ * A * P) *ᵥ z) 0 = z 0 + z 1 ∧
      ((P⁻¹ * A * P) *ᵥ z) 1 = -4 * z 0 - 3 * z 1) := by
  intro A C P A₁₁ C₁ 𝒪
  have hCA : C * A = !![1, 1, -1] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_three]
  have hCA2 : C * A ^ 2 = !![-3, -2, 1] := by
    rw [sq, ← Matrix.mul_assoc, hCA]
    ext i j
    fin_cases i; fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals norm_num
  have hO : obsMatrix A C = Matrix.of fun (q : Fin 3 × Fin 1) j =>
      (!![1, 0, 1; 1, 1, -1; -3, -2, 1] : Matrix (Fin 3) (Fin 3) ℝ) q.1 j := by
    ext ⟨k, i⟩ j
    fin_cases k <;> fin_cases i
    · fin_cases j <;> simp [obsMatrix, C]
    · fin_cases j <;> simp [obsMatrix, hCA]
    · fin_cases j <;> simp [obsMatrix, hCA2]
  have hU : unobsSub A C = Submodule.span ℝ {![-1, 2, 1]} := by
    ext x
    simp only [unobsSub, LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h (0, 0)
      have h1 := congrFun h (1, 0)
      simp [hO, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      refine ⟨x 2, ?_⟩
      ext i
      fin_cases i <;> simp <;> linarith
    · rintro ⟨c, rfl⟩
      ext ⟨k, i⟩
      fin_cases k <;> fin_cases i <;> simp [hO, mulVec, dotProduct, Fin.sum_univ_three]
      all_goals ring
  have hU1 : Module.finrank ℝ (unobsSub A C) = 1 := by
    rw [hU]
    exact finrank_span_singleton (by simp)
  have hrank : (obsMatrix A C).rank = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C).mulVecLin
    rw [Module.finrank_fin_fun] at h
    change (obsMatrix A C).rank + Module.finrank ℝ (unobsSub A C) = 3 at h
    omega
  have hPinv : P⁻¹ = !![1, 0, 1; 0, 1, -2; 0, 0, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp [P]
  have hv : (fun i => P i 2) = ![-1, 2, 1] := by ext i; fin_cases i <;> rfl
  have hP : IsObsvBasis A C P := by
    refine ⟨hdet, fun j hj => ?_⟩
    rw [hrank] at hj
    rw [hU]
    fin_cases j
    · simp at hj
    · simp at hj
    · exact Submodule.subset_span (by simp [hv])
  have hAhat : P⁻¹ * A * P = !![1, 1, 0; -4, -3, 0; 1, 0, -2] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals norm_num
  have hCP : C * P = !![1, 0, 0] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [P, C, Matrix.mul_apply, Fin.sum_univ_three]
  have hcp : A.charpoly = (Polynomial.X + 1) ^ 2 * (Polynomial.X + 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply]
    simp [A]
    ring_nf
    simp [Polynomial.C_ofNat]
    ring
  have hAv : A *ᵥ ![-1, 2, 1] = (-2 : ℝ) • ![-1, 2, 1] := by
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
    all_goals norm_num
  obtain ⟨-, -, -, hm4, -⟩ := obsv_modes A C 2 hrank (by norm_num) (by norm_num) P hP
  have he2 : (idxSet 2 3 : Finset (Fin 3)).orderEmbOfFin rfl ⟨0, by decide⟩ = 2 :=
    Fin.ext (by rw [idxSet_orderEmbOfFin_val 2 3 le_rfl]; rfl)
  have hspec : spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P⁻¹ * A * P))) = {-2} := by
    rw [ch15a_spectrum_size_one (by decide) _ ⟨0, by decide⟩]
    simp [toℂ, blk, he2, hAhat]
  refine ⟨?_, hcp, ?_, ?_, hrank, hU, ?_, hAv, ?_, fun t => ?_, fun t => ?_, hP, hPinv,
    fun x => ?_, hAhat, hCP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun P' hP' => by rw [hm4 P' hP', hspec], fun x => ?_, fun z => ?_⟩
  · ext s
    rw [ch15a_mem_spectrum_toℂ, hcp]
    simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h | h
      · left; linear_combination (pow_eq_zero_iff (two_ne_zero)).mp h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [𝒪, hO]
  · ext j
    fin_cases j <;> simp [𝒪, hO]
    all_goals norm_num
  · rw [hAv]
    ext i
    fin_cases i <;> simp
    norm_num
  · ext i
    fin_cases i
    simp [C, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [ch15a_expm_mulVec_eigen A _ (-2) hAv t]
    simp
  · rw [ch15a_expm_mulVec_eigen A _ (-2) hAv t, mulVec_smul]
    have : C *ᵥ ![-1, 2, 1] = 0 := by
      ext i
      fin_cases i
      simp [C, mulVec, dotProduct, Fin.sum_univ_three]
    rw [this, smul_zero]
  · rw [hPinv]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · rw [hAhat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hAhat]
    ext i j
    fin_cases i; fin_cases j <;> rfl
  · rw [hAhat]
    rfl
  · rw [hCP]
    ext i j
    fin_cases i; fin_cases j <;> rfl
  · ext k j
    fin_cases k <;> fin_cases j <;>
      simp [obsMatrix, A₁₁, C₁, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [A₁₁, Polynomial.C_ofNat]
    ring
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [A₁₁, Polynomial.C_ofNat]
    ring
  · rw [hPinv]
    simp [C, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hAhat]
    simp [mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-! ### The Kalman decomposition -/

/-- `l15:lem:intsum` (part: general) Intersections and sums of `A`-invariant subspaces are
`A`-invariant. -/
theorem invariant_inf_sup (A : Matrix (Fin n) (Fin n) ℝ) (M₁ M₂ : Submodule ℝ (Fin n → ℝ))
    (h₁ : ∀ x ∈ M₁, A *ᵥ x ∈ M₁) (h₂ : ∀ x ∈ M₂, A *ᵥ x ∈ M₂) :
    (∀ x ∈ M₁ ⊓ M₂, A *ᵥ x ∈ M₁ ⊓ M₂) ∧ (∀ x ∈ M₁ ⊔ M₂, A *ᵥ x ∈ M₁ ⊔ M₂) :=
  LinearSystems.invariant_inf_sup A M₁ M₂ h₁ h₂

/-- `l15:lem:intsum` (part: in particular) `ℛ(𝒞) ∩ 𝓝(𝒪)` and `ℛ(𝒞) + 𝓝(𝒪)` are
`A`-invariant. -/
theorem reach_unobs_invariant (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ x ∈ reachSub A B ⊓ unobsSub A C, A *ᵥ x ∈ reachSub A B ⊓ unobsSub A C) ∧
    (∀ x ∈ reachSub A B ⊔ unobsSub A C, A *ᵥ x ∈ reachSub A B ⊔ unobsSub A C) :=
  LinearSystems.reach_unobs_invariant A B C

/-- `l15:thm:kalman` (part: subspaces) `𝒱_r = Z₁ ⊕ Z₂`, `𝒱_uo = Z₂ ⊕ Z₄` and
`ℝⁿ = Z₁ ⊕ Z₂ ⊕ Z₃ ⊕ Z₄` (`kalZ`: index `r` is the book's `Z_{r+1}`). -/
theorem kalman_subspaces (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    reachSub A B = kalZ A B C 0 ⊔ kalZ A B C 1 ∧ Disjoint (kalZ A B C 0) (kalZ A B C 1) ∧
    unobsSub A C = kalZ A B C 1 ⊔ kalZ A B C 3 ∧ Disjoint (kalZ A B C 1) (kalZ A B C 3) ∧
    DirectSum.IsInternal (kalZ A B C) :=
  LinearSystems.kalman_subspaces A B C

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
    (∀ j ∈ I 1, ∀ l : Fin p, Chat l j = 0) ∧ (∀ j ∈ I 3, ∀ l : Fin p, Chat l j = 0) :=
  LinearSystems.kalman_form A B C P hP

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
    (∀ T : ℝ, 0 < T → ObservableOn (blk (I 0) (I 0) Ahat) (colsOf (I 0) Chat) T) :=
  LinearSystems.kalman_pairs A B C P hP

/-- `l15:thm:kalman` (part: iii) `n₂ = dim(𝒱_r ∩ 𝒱_uo)`, `n₁ = rank 𝒞 - n₂`,
`n₄ = (n - rank 𝒪) - n₂`, `n₃ = n - n₁ - n₂ - n₄`, with `nᵢ = dim Zᵢ`.
DECISION: the differences are taken in `ℤ` (no truncated subtraction). -/
theorem kalman_dims (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
    d 1 = Module.finrank ℝ (reachSub A B ⊓ unobsSub A C : Submodule ℝ (Fin n → ℝ)) ∧
    (d 0 : ℤ) = (ctrbMatrix A B).rank - d 1 ∧
    (d 3 : ℤ) = ((n : ℤ) - (obsMatrix A C).rank) - d 1 ∧
    (d 2 : ℤ) = n - d 0 - d 1 - d 3 :=
  LinearSystems.kalman_dims A B C

set_option linter.flexible false in
/-- `l15:ex:kalman` A four-state system with all four parts. Eigenvalues `-1, -2, -3, 1`;
`𝒞` as displayed, `rank 𝒞 = 2`, `𝒱_r = span{e₁, e₂}`; `𝒪` as displayed, `rank 𝒪 = 2`, its
second column zero and fourth the negative of the first, `𝒱_uo = span{e₂, e₁ + e₄}`;
`Z₂ = span{e₂}`, `Z₁ = span{e₁}`, `Z₄ = span{e₁ + e₄}`, `𝒱_r + 𝒱_uo = span{e₁, e₂, e₄}`,
`Z₃ = span{e₃}`; `n₁ = n₂ = n₃ = n₄ = 1`; `P`, `P⁻¹`, `z = (x₁ - x₄, x₂, x₃, x₄)`, `Â`, `B̂`,
`Ĉ` as displayed (`P` a Kalman basis, block `r` = index `r`). -/
theorem fourState_example :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![-1, 0, 2, 2; 1, -2, 0, 0; 0, 0, -3, 0; 0, 0, 1, 1]
    let B : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]
    let C : Matrix (Fin 1) (Fin 4) ℝ := !![1, 0, 1, -1]
    let P : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    let 𝒪 := (obsMatrix A C).submatrix (fun k : Fin 4 => (k, (0 : Fin 1))) id
    spectrum ℂ (toℂ A) = {-1, -2, -3, 1} ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 4 => (k, (0 : Fin 1))) =
      !![1, -1, 1, -1; 0, 1, -3, 7; 0, 0, 0, 0; 0, 0, 0, 0] ∧
    (ctrbMatrix A B).rank = 2 ∧
    reachSub A B = Submodule.span ℝ {![1, 0, 0, 0], ![0, 1, 0, 0]} ∧
    𝒪 = !![1, 0, 1, -1; -1, 0, -2, 1; 1, 0, 5, -1; -1, 0, -14, 1] ∧
    (obsMatrix A C).rank = 2 ∧
    (fun i => 𝒪 i 1) = 0 ∧ (fun i => 𝒪 i 3) = -(fun i => 𝒪 i 0) ∧
    unobsSub A C = Submodule.span ℝ {![0, 1, 0, 0], ![1, 0, 0, 1]} ∧
    kalZ A B C 1 = Submodule.span ℝ {![0, 1, 0, 0]} ∧
    kalZ A B C 0 = Submodule.span ℝ {![1, 0, 0, 0]} ∧
    kalZ A B C 3 = Submodule.span ℝ {![1, 0, 0, 1]} ∧
    reachSub A B ⊔ unobsSub A C =
      Submodule.span ℝ {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]} ∧
    kalZ A B C 2 = Submodule.span ℝ {![0, 0, 1, 0]} ∧
    (∀ r : Fin 4, Module.finrank ℝ (kalZ A B C r) = 1) ∧
    (∀ r : Fin 4, kalIdx A B C r = {r}) ∧
    IsKalmanBasis A B C P ∧
    P⁻¹ = !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] ∧
    (∀ x : Fin 4 → ℝ, P⁻¹ *ᵥ x = ![x 0 - x 3, x 1, x 2, x 3]) ∧
    P⁻¹ * A * P = !![-1, 0, 1, 0; 1, -2, 0, 1; 0, 0, -3, 0; 0, 0, 1, 1] ∧
    P⁻¹ * B = !![1; 0; 0; 0] ∧
    C * P = !![1, 0, 1, 0] := by
  intro A B C P 𝒪
  have hAB1 : A * B = !![-1; 1; 0; 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hAB2 : A ^ 2 * B = !![1; -3; 0; 0] := by
    rw [sq, Matrix.mul_assoc, hAB1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hAB3 : A ^ 3 * B = !![-1; 7; 0; 0] := by
    rw [pow_succ', Matrix.mul_assoc, hAB2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hctrb : ∀ i (q : Fin 4 × Fin 1), ctrbMatrix A B i q =
      (!![1, -1, 1, -1; 0, 1, -3, 7; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i q.1 := by
    rintro i ⟨k, l⟩
    fin_cases k <;> fin_cases l <;> simp only [ctrbMatrix, of_apply] <;>
      fin_cases i <;> simp [hAB1, hAB2, hAB3, B]
  have hCA1 : C * A = !![-1, 0, -2, 1] := by
    ext i j; fin_cases i; fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
  have hCA2 : C * A ^ 2 = !![1, 0, 5, -1] := by
    rw [sq, ← Matrix.mul_assoc, hCA1]
    ext i j; fin_cases i; fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hCA3 : C * A ^ 3 = !![-1, 0, -14, 1] := by
    rw [pow_succ, ← Matrix.mul_assoc, hCA2]
    ext i j; fin_cases i; fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hobs : ∀ (q : Fin 4 × Fin 1) j, obsMatrix A C q j =
      (!![1, 0, 1, -1; -1, 0, -2, 1; 1, 0, 5, -1; -1, 0, -14, 1] : Matrix (Fin 4) (Fin 4) ℝ)
        q.1 j := by
    rintro ⟨k, l⟩ j
    fin_cases k <;> fin_cases l <;> simp only [obsMatrix, of_apply] <;>
      fin_cases j <;> simp [hCA1, hCA2, hCA3, C]
  have hRm : ∀ x : Fin 4 → ℝ, x ∈ reachSub A B ↔ x 2 = 0 ∧ x 3 = 0 := by
    intro x
    constructor
    · rintro ⟨v, rfl⟩
      simp [mulVec, dotProduct, hctrb, Fintype.sum_prod_type, Fin.sum_univ_four]
    · rintro ⟨h2, h3⟩
      refine ⟨fun q => if q.1 = 0 then x 0 + x 1 else if q.1 = 1 then x 1 else 0, ?_⟩
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, hctrb, Fintype.sum_prod_type, Fin.sum_univ_four, h2, h3]
  have hR : reachSub A B = Submodule.span ℝ {![1, 0, 0, 0], ![0, 1, 0, 0]} := by
    ext x
    rw [hRm, Submodule.mem_span_pair]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨x 0, x 1, by ext i; fin_cases i <;> simp [h2, h3]⟩
    · rintro ⟨a, b, rfl⟩
      simp
  have hUm : ∀ x : Fin 4 → ℝ, x ∈ unobsSub A C ↔ x 2 = 0 ∧ x 0 = x 3 := by
    intro x
    change obsMatrix A C *ᵥ x = 0 ↔ _
    constructor
    · intro h
      have e0 := congrFun h (0, 0)
      have e1 := congrFun h (1, 0)
      simp [mulVec, dotProduct, hobs, Fin.sum_univ_four] at e0 e1
      constructor <;> linarith
    · rintro ⟨h2, h0⟩
      ext ⟨k, l⟩
      fin_cases k <;> fin_cases l <;> simp [mulVec, dotProduct, hobs, Fin.sum_univ_four, h2, h0]
  have hU : unobsSub A C = Submodule.span ℝ {![0, 1, 0, 0], ![1, 0, 0, 1]} := by
    ext x
    rw [hUm, Submodule.mem_span_pair]
    constructor
    · rintro ⟨h2, h0⟩
      exact ⟨x 1, x 0, by ext i; fin_cases i <;> simp [h2, h0]⟩
    · rintro ⟨a, b, rfl⟩
      simp
  have hZ1 : kalZ A B C 1 = Submodule.span ℝ {![0, 1, 0, 0]} := by
    ext x
    change x ∈ reachSub A B ⊓ unobsSub A C ↔ _
    rw [Submodule.mem_inf, hRm, hUm, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h2, h3⟩, -, h0⟩
      exact ⟨x 1, by ext i; fin_cases i <;> simp [h2, h3, h0]⟩
    · rintro ⟨a, rfl⟩
      simp
  have hW : reachSub A B ⊓ unobsSub A C = Submodule.span ℝ {![0, 1, 0, 0]} := hZ1
  have hWp : ∀ x : Fin 4 → ℝ, x ∈ dotPerp (reachSub A B ⊓ unobsSub A C) ↔ x 1 = 0 := by
    intro x
    rw [hW, ch15b_mem_dotPerp_span]
    simp [dotProduct, Fin.sum_univ_four]
  have hZ0 : kalZ A B C 0 = Submodule.span ℝ {![1, 0, 0, 0]} := by
    ext x
    change x ∈ reachSub A B ⊓ dotPerp (reachSub A B ⊓ unobsSub A C) ↔ _
    rw [Submodule.mem_inf, hRm, hWp, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h2, h3⟩, h1⟩
      exact ⟨x 0, by ext i; fin_cases i <;> simp [h2, h3, h1]⟩
    · rintro ⟨a, rfl⟩
      simp
  have hZ3 : kalZ A B C 3 = Submodule.span ℝ {![1, 0, 0, 1]} := by
    ext x
    change x ∈ unobsSub A C ⊓ dotPerp (reachSub A B ⊓ unobsSub A C) ↔ _
    rw [Submodule.mem_inf, hUm, hWp, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨h2, h0⟩, h1⟩
      exact ⟨x 0, by ext i; fin_cases i <;> simp [h2, h0, h1]⟩
    · rintro ⟨a, rfl⟩
      simp
  have hsupm : ∀ x : Fin 4 → ℝ, x ∈ reachSub A B ⊔ unobsSub A C ↔ x 2 = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      rw [Pi.add_apply, ((hRm a).mp ha).1, ((hUm b).mp hb).1, add_zero]
    · intro h2
      have ha : ![x 0 - x 3, x 1, 0, 0] ∈ reachSub A B := (hRm _).mpr ⟨rfl, rfl⟩
      have hb : ![x 3, 0, 0, x 3] ∈ unobsSub A C := (hUm _).mpr ⟨rfl, rfl⟩
      have : x = ![x 0 - x 3, x 1, 0, 0] + ![x 3, 0, 0, x 3] := by
        ext i; fin_cases i <;> simp [h2]
      rw [this]
      exact Submodule.add_mem_sup ha hb
  have hsup : reachSub A B ⊔ unobsSub A C =
      Submodule.span ℝ {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]} := by
    ext x
    rw [hsupm, Submodule.mem_span_insert]
    constructor
    · intro h2
      refine ⟨x 0, ![0, x 1, 0, x 3],
        Submodule.mem_span_pair.mpr ⟨x 1, x 3, by ext i; fin_cases i <;> simp⟩, ?_⟩
      ext i; fin_cases i <;> simp [h2]
    · rintro ⟨a, z, hz, rfl⟩
      obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hz
      simp
  have hZ2 : kalZ A B C 2 = Submodule.span ℝ {![0, 0, 1, 0]} := by
    ext x
    change x ∈ dotPerp (reachSub A B ⊔ unobsSub A C) ↔ _
    rw [hsup, ch15b_mem_dotPerp_span, Submodule.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    simp only [dotProduct, Fin.sum_univ_four]
    constructor
    · rintro ⟨h0, h1, h3⟩
      simp at h0 h1 h3
      exact ⟨x 2, by ext i; fin_cases i <;> simp [h0, h1, h3]⟩
    · rintro ⟨a, rfl⟩
      simp
  have hfr : ∀ r : Fin 4, Module.finrank ℝ (kalZ A B C r) = 1 := by
    intro r
    fin_cases r
    · change Module.finrank ℝ (kalZ A B C 0) = 1
      rw [hZ0]; exact finrank_span_singleton (by simp)
    · change Module.finrank ℝ (kalZ A B C 1) = 1
      rw [hZ1]; exact finrank_span_singleton (by simp)
    · change Module.finrank ℝ (kalZ A B C 2) = 1
      rw [hZ2]; exact finrank_span_singleton (by simp)
    · change Module.finrank ℝ (kalZ A B C 3) = 1
      rw [hZ3]; exact finrank_span_singleton (by simp)
  have hidx : ∀ r : Fin 4, kalIdx A B C r = {r} := by
    obtain ⟨k0, k1, k2, k3⟩ := kalIdx_eq_idxSet_of_finrank A B C (hfr 0) (hfr 1) (hfr 2) (hfr 3)
    intro r
    fin_cases r
    · change kalIdx A B C 0 = {0}
      rw [k0]; decide
    · change kalIdx A B C 1 = {1}
      rw [k1]; decide
    · change kalIdx A B C 2 = {2}
      rw [k2]; decide
    · change kalIdx A B C 3 = {3}
      rw [k3]; decide
  have hPinv : P⁻¹ = !![1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four]
  have hdet : P.det = 1 := by
    simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrkR : Module.finrank ℝ (reachSub A B) = 2 := by
    rw [hR]
    refine ch15b_finrank_span_pair fun s t h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  have hrkU : Module.finrank ℝ (unobsSub A C) = 2 := by
    rw [hU]
    refine ch15b_finrank_span_pair fun s t h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h1, h0⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C).mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  have hro : (obsMatrix A C).rank + Module.finrank ℝ (unobsSub A C) = 4 := hnull
  refine ⟨?_, ?_, hrkR, hR, ?_, by omega, ?_, ?_, hU, hZ1, hZ0, hZ3, hsup, hZ2, hfr, hidx, ?_,
    hPinv, ?_, ?_, ?_, ?_⟩
  · ext μ
    rw [ch15b_mem_spectrum_iff_det]
    have : (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A).det =
        (μ + 1) * (μ + 2) * (μ + 3) * (μ - 1) := by
      simp [A, toℂ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.one_apply]
      ring
    rw [this]
    simp only [mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff, sub_eq_zero,
      add_eq_zero_iff_eq_neg]
    simp only [or_assoc]
  · ext i k; exact hctrb i (k, 0)
  · ext i j; exact hobs (i, 0) j
  · ext i; fin_cases i <;> simp [𝒪, hobs]
  · ext i; fin_cases i <;> simp [𝒪, hobs]
  · refine ⟨by rw [hdet]; exact isUnit_one, fun r j hj => ?_⟩
    rw [hidx r, Finset.mem_singleton] at hj
    subst hj
    fin_cases j
    · change (fun i => P i 0) ∈ kalZ A B C 0
      rw [hZ0, Submodule.mem_span_singleton]
      exact ⟨1, by ext i; fin_cases i <;> simp [P]⟩
    · change (fun i => P i 1) ∈ kalZ A B C 1
      rw [hZ1, Submodule.mem_span_singleton]
      exact ⟨1, by ext i; fin_cases i <;> simp [P]⟩
    · change (fun i => P i 2) ∈ kalZ A B C 2
      rw [hZ2, Submodule.mem_span_singleton]
      exact ⟨1, by ext i; fin_cases i <;> simp [P]⟩
    · change (fun i => P i 3) ∈ kalZ A B C 3
      rw [hZ3, Submodule.mem_span_singleton]
      exact ⟨1, by ext i; fin_cases i <;> simp [P]⟩
  · intro x
    rw [hPinv]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · rw [hPinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, P, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
  · rw [hPinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i; fin_cases j <;> simp [C, P, Matrix.mul_apply, Fin.sum_univ_four]

set_option linter.flexible false in
/-- `l15:ex:orthtanks` The tanks in orthonormal coordinates: `ℛ(𝒞) = span{q₁, q₂}` with
`q₁ = (1, 1, 0)/√2`, `q₂ = e₃` orthonormal, the orthogonal complement spanned by
`q₃ = (1, -1, 0)/√2`; `Aq₁ = (-1, -1, 2)/√2 = -q₁ + √2 q₂`, `Aq₂ = -2q₂`, `Aq₃ = -q₃`;
`Â = PᵀAP`, `B̂ = PᵀB` as displayed, `P = [q₁ q₂ q₃]` orthogonal and a valid basis; `A₂₂ = -1`
and the eigenvalues of `A₁₁` (`-1, -2`) are unchanged. -/
theorem orthTanks_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 1, 1, -2]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 0]
    let q₁ : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    let q₂ : Fin 3 → ℝ := ![0, 0, 1]
    let q₃ : Fin 3 → ℝ := ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0]
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![q₁, q₂, q₃] j i
    reachSub A B = Submodule.span ℝ {![1, 1, 0], ![0, 0, 1]} ∧
    reachSub A B = Submodule.span ℝ {q₁, q₂} ∧
    q₁ ⬝ᵥ q₁ = 1 ∧ q₂ ⬝ᵥ q₂ = 1 ∧ q₁ ⬝ᵥ q₂ = 0 ∧
    dotPerp (reachSub A B) = Submodule.span ℝ {q₃} ∧
    A *ᵥ q₁ = ![-1 / Real.sqrt 2, -1 / Real.sqrt 2, 2 / Real.sqrt 2] ∧
    A *ᵥ q₁ = -q₁ + Real.sqrt 2 • q₂ ∧
    A *ᵥ q₂ = (-2 : ℝ) • q₂ ∧ A *ᵥ q₃ = -q₃ ∧
    Pᵀ * P = 1 ∧ IsCtrbBasis A B P ∧
    Pᵀ * A * P = !![-1, 0, 0; Real.sqrt 2, -2, 0; 0, 0, -1] ∧
    Pᵀ * B = !![Real.sqrt 2; 0; 0] ∧
    spectrum ℂ (toℂ (!![-1, 0; Real.sqrt 2, -2] : Matrix (Fin 2) (Fin 2) ℝ)) =
      spectrum ℂ (toℂ (!![-1, 0; 2, -2] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A B q₁ q₂ q₃ P
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have hAB1 : A * B = !![-1; -1; 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hAB2 : A ^ 2 * B = !![1; 1; -6] := by
    rw [sq, Matrix.mul_assoc, hAB1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hctrb : ∀ i (q : Fin 3 × Fin 1), ctrbMatrix A B i q =
      (!![1, -1, 1; 1, -1, 1; 0, 2, -6] : Matrix (Fin 3) (Fin 3) ℝ) i q.1 := by
    rintro i ⟨k, l⟩
    fin_cases k <;> fin_cases l <;> simp only [ctrbMatrix, of_apply] <;>
      fin_cases i <;> simp [hAB1, hAB2, B]
  have hRm : ∀ x : Fin 3 → ℝ, x ∈ reachSub A B ↔ x 0 = x 1 := by
    intro x
    constructor
    · rintro ⟨v, rfl⟩
      simp [mulVec, dotProduct, hctrb, Fintype.sum_prod_type, Fin.sum_univ_three]
    · intro h
      refine ⟨fun q => if q.1 = 0 then x 0 + x 2 / 2 else if q.1 = 1 then x 2 / 2 else 0, ?_⟩
      ext i
      fin_cases i <;>
        simp [mulVec, dotProduct, hctrb, Fintype.sum_prod_type, Fin.sum_univ_three, h]
      ring
  have hR : reachSub A B = Submodule.span ℝ {![1, 1, 0], ![0, 0, 1]} := by
    ext x
    rw [hRm, Submodule.mem_span_pair]
    constructor
    · intro h
      exact ⟨x 0, x 2, by ext i; fin_cases i <;> simp [h]⟩
    · rintro ⟨a, b, rfl⟩
      simp
  have hq1 : q₁ ⬝ᵥ q₁ = 1 := by
    simp [q₁, dotProduct, Fin.sum_univ_three]
    field_simp
    linarith
  have hq2 : q₂ ⬝ᵥ q₂ = 1 := by simp [q₂, dotProduct, Fin.sum_univ_three]
  have hq12 : q₁ ⬝ᵥ q₂ = 0 := by simp [q₁, q₂, dotProduct, Fin.sum_univ_three]
  have hAq1 : A *ᵥ q₁ = ![-1 / Real.sqrt 2, -1 / Real.sqrt 2, 2 / Real.sqrt 2] := by
    ext i
    fin_cases i
    · simp [A, q₁, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [A, q₁, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [A, q₁, mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
  have hPT : Pᵀ * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, q₁, q₂, q₃, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> linarith
  have hdet : IsUnit P.det := by
    have := congrArg Matrix.det hPT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hrk : Module.finrank ℝ (reachSub A B) = 2 := by
    rw [hR]
    refine ch15b_finrank_span_pair fun s t h => ?_
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩
  refine ⟨hR, ?_, hq1, hq2, hq12, ?_, hAq1, ?_, ?_, ?_, hPT, ⟨hdet, fun j hj => ?_⟩, ?_, ?_, ?_⟩
  · ext x
    rw [hRm, Submodule.mem_span_pair]
    constructor
    · intro h
      refine ⟨x 0 * Real.sqrt 2, x 2, ?_⟩
      ext i; fin_cases i <;> simp [q₁, q₂, h]
    · rintro ⟨a, b, rfl⟩
      simp [q₁, q₂]
  · ext x
    rw [hR, ch15b_mem_dotPerp_span, Submodule.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    simp only [dotProduct, Fin.sum_univ_three]
    constructor
    · rintro ⟨h0, h2⟩
      simp at h0 h2
      refine ⟨x 0 * Real.sqrt 2, ?_⟩
      ext i; fin_cases i <;> simp [q₃, h2]
      field_simp
      linarith
    · rintro ⟨a, rfl⟩
      constructor <;> simp [q₃]
      ring
  · rw [hAq1]
    ext i; fin_cases i <;> simp [q₁, q₂] <;> field_simp
  · ext i; fin_cases i <;> simp [A, q₂, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [A, q₃, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · rw [hrk] at hj
    rw [hRm]
    fin_cases j
    · simp [P, q₁]
    · simp [P, q₂]
    · simp at hj
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, P, q₁, q₂, q₃, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, P, q₁, q₂, q₃, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> linarith
  · ext μ
    rw [mem_spectrum_fin_two, mem_spectrum_fin_two]
    simp [toℂ]

set_option linter.flexible false in
/-- `l15:ex:vandermonde` (part: n = 4) `A = diag(1, 2, 4, 8)`, `B = (1, 1, 1, 1)ᵀ`: `A` has the
distinct eigenvalues `1, 2, 4, 8`, every entry of `B` is nonzero, and the pair is controllable;
`𝒞` is the displayed Vandermonde matrix; its singular values are `520.3, 9.26, 1.32, 0.158`
and their ratio is about `3300`; the last entry of the fourth column is `512` times its first.
DECISION: the singular values are the square roots `σᵢ ≥ 0` of the roots of the characteristic
polynomial of `𝒞ᵀ𝒞` (with multiplicity); "≈" with `k` decimals is `|x - a| < 5·10^{-(k+1)}`
and "about 3300" is `|x - 3300| < 50` (Ch. 13 tolerance convention); the ratio is the
`condNum`. -/
theorem vandermonde_example :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 4, 8]
    let B : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ => 1
    let 𝒞 := (ctrbMatrix A B).submatrix id (fun k : Fin 4 => (k, (0 : Fin 1)))
    spectrum ℂ (toℂ A) = {1, 2, 4, 8} ∧ Function.Injective (![1, 2, 4, 8] : Fin 4 → ℝ) ∧
    (∀ i : Fin 4, B i 0 ≠ 0) ∧
    (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧
    𝒞 = !![1, 1, 1, 1; 1, 2, 4, 8; 1, 4, 16, 64; 1, 8, 64, 512] ∧
    (∃ σ : Fin 4 → ℝ, (∀ i, 0 ≤ σ i) ∧
      (𝒞ᵀ * 𝒞).charpoly = ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) ∧
      |σ 0 - 520.3| < 0.05 ∧ |σ 1 - 9.26| < 0.005 ∧ |σ 2 - 1.32| < 0.005 ∧
      |σ 3 - 0.158| < 0.0005) ∧
    |condNum 𝒞 - 3300| < 50 ∧
    𝒞 3 3 = 512 * 𝒞 0 3 := by
  intro A B 𝒞
  have h𝒞 : 𝒞 = !![1, 1, 1, 1; 1, 2, 4, 8; 1, 4, 16, 64; 1, 8, 64, 512] := by
    ext i k
    simp only [𝒞, A, B, ctrbMatrix, submatrix_apply, id, of_apply, Matrix.diagonal_pow,
      Matrix.diagonal_mul]
    fin_cases i <;> fin_cases k <;> norm_num
  have hdet : 𝒞.det ≠ 0 := by
    rw [h𝒞, ch15c_det_fin_four]
    simp
    norm_num
  have hspec : spectrum ℂ (toℂ A) = {1, 2, 4, 8} := by
    have h : toℂ A = Matrix.diagonal ![(1 : ℂ), 2, 4, 8] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toℂ, A]
    rw [h, spectrum_diagonal]
    ext μ
    simp [Matrix.range_cons]
    simp only [or_comm, or_assoc]
  have hinj : Function.Injective (![1, 2, 4, 8] : Fin 4 → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals simp at h ⊢
  have hB : ∀ i : Fin 4, B i 0 ≠ 0 := fun i => by simp [B]
  have hctrl : ∀ T : ℝ, 0 < T → ControllableOn A B T := fun T hT =>
    (controllableOn_iff_det_ctrb A B hT).mpr hdet
  -- the singular values
  have hMm : 𝒞ᵀ * 𝒞 = !![4, 15, 85, 585; 15, 85, 585, 4369; 85, 585, 4369, 33825;
      585, 4369, 33825, 266305] := by
    rw [h𝒞]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hq : ∀ x : ℝ, (𝒞ᵀ * 𝒞).charpoly.eval x =
      x ^ 4 - 270763 * x ^ 3 + 23666185 * x ^ 2 - 41072112 * x + 1016064 := by
    intro x
    rw [hMm, Matrix.charpoly, ch15c_det_fin_four]
    simp
    ring
  have hivt : ∀ a b : ℝ, a ≤ b → (𝒞ᵀ * 𝒞).charpoly.eval a * (𝒞ᵀ * 𝒞).charpoly.eval b ≤ 0 →
      ∃ r ∈ Set.Icc a b, (𝒞ᵀ * 𝒞).charpoly.IsRoot r := by
    intro a b hab hs
    have hc := ((𝒞ᵀ * 𝒞).charpoly.continuous).continuousOn (s := Set.Icc a b)
    rcases mul_nonpos_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨r, hr, h⟩ := intermediate_value_Icc' hab hc ⟨h2, h1⟩
      exact ⟨r, hr, h⟩
    · obtain ⟨r, hr, h⟩ := intermediate_value_Icc hab hc ⟨h1, h2⟩
      exact ⟨r, hr, h⟩
  obtain ⟨r0, ⟨a0, b0⟩, hr0⟩ := hivt 270675 270676 (by norm_num) (by rw [hq, hq]; norm_num)
  obtain ⟨r1, ⟨a1, b1⟩, hr1⟩ := hivt 85.66 85.67 (by norm_num) (by rw [hq, hq]; norm_num)
  obtain ⟨r2, ⟨a2, b2⟩, hr2⟩ := hivt 1.745 1.746 (by norm_num) (by rw [hq, hq]; norm_num)
  obtain ⟨r3, ⟨a3, b3⟩, hr3⟩ := hivt 0.0251 0.02511 (by norm_num) (by rw [hq, hq]; norm_num)
  let r : Fin 4 → ℝ := ![r0, r1, r2, r3]
  have hrinj : Function.Injective r := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals simp [r] at h ⊢
    all_goals linarith
  have hfac : (𝒞ᵀ * 𝒞).charpoly = ∏ i, (Polynomial.X - Polynomial.C (r i)) := by
    refine ch15c_monic_eq_prod _ (Matrix.charpoly_monic _) ?_ r hrinj fun i => ?_
    · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    · fin_cases i
      · exact hr0
      · exact hr1
      · exact hr2
      · exact hr3
  have hsv : ∃ σ : Fin 4 → ℝ, (∀ i, 0 ≤ σ i) ∧
      (𝒞ᵀ * 𝒞).charpoly = ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) ∧
      |σ 0 - 520.3| < 0.05 ∧ |σ 1 - 9.26| < 0.005 ∧ |σ 2 - 1.32| < 0.005 ∧
      |σ 3 - 0.158| < 0.0005 := by
    refine ⟨fun i => Real.sqrt (r i), fun i => Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfac]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hri : 0 ≤ r i := by
        fin_cases i
        all_goals simp [r]
        all_goals linarith
      rw [Real.sq_sqrt hri]
    · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by simp [r]; linarith)
        (by simp [r]; linarith)
    · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by simp [r]; linarith)
        (by simp [r]; linarith)
    · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by simp [r]; linarith)
        (by simp [r]; linarith)
    · exact abs_sqrt_sub_lt (by norm_num) (by norm_num) (by simp [r]; linarith)
        (by simp [r]; linarith)
  -- the ratio of extreme singular values
  let G : Matrix (Fin 4) (Fin 4) ℝ := !![64 / 21, -8 / 3, 2 / 3, -1 / 21;
    -8 / 3, 11 / 3, -13 / 12, 1 / 12; 2 / 3, -13 / 12, 11 / 24, -1 / 24;
    -1 / 21, 1 / 12, -1 / 24, 1 / 168]
  have hG : G * 𝒞 = 1 := by
    rw [h𝒞]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [G, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  let v : Fin 4 → ℝ := ![0, 0, 0, 1]
  let w : Fin 4 → ℝ := ![5813 / 1050, -3791 / 600, 2159 / 1200, -1151 / 8400]
  obtain ⟨hlo, hhi⟩ := ch15c_condNum_bounds 𝒞 G hG v w (by simp [v, dotProduct, Fin.sum_univ_four])
    (by simp [w, dotProduct, Fin.sum_univ_four]; norm_num)
  have hlo' : 3250 < Real.sqrt (((𝒞 *ᵥ v) ⬝ᵥ (𝒞 *ᵥ v) / (v ⬝ᵥ v)) /
      ((𝒞 *ᵥ w) ⬝ᵥ (𝒞 *ᵥ w) / (w ⬝ᵥ w))) := by
    rw [Real.lt_sqrt (by norm_num), h𝒞]
    simp [v, w, mulVec, dotProduct, Fin.sum_univ_four]
    norm_num
  have hhi' : Real.sqrt ((∑ a, ∑ b, 𝒞 a b ^ 2) * (∑ a, ∑ b, G a b ^ 2)) < 3350 := by
    rw [Real.sqrt_lt' (by norm_num), h𝒞]
    simp [G, Fin.sum_univ_four]
    norm_num
  have hcond : |condNum 𝒞 - 3300| < 50 := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  exact ⟨hspec, hinj, hB, hctrl, h𝒞, hsv, hcond, by rw [h𝒞]; simp⟩

/-- Helper (no book label, l15:ex:vandermonde): `n² ≤ 2ⁿ` for `n ≥ 4`. -/
lemma vandermonde_sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : (n : ℝ) ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    rw [pow_succ (2 : ℝ) k]
    nlinarith

/-- Helper (no book label, l15:ex:vandermonde): the controllability matrix of
`(diag(1, 2, …, 2^{n-1}), (1, …, 1)ᵀ)` is the Vandermonde matrix of `(2^i)`. -/
lemma vandermonde_ctrb_eq (n : ℕ) :
    (ctrbMatrix (Matrix.diagonal fun i : Fin n => (2 : ℝ) ^ (i : ℕ))
        (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin n) (Fin 1) ℝ)).submatrix id
          (fun k : Fin n => (k, (0 : Fin 1))) =
      Matrix.vandermonde fun i : Fin n => (2 : ℝ) ^ (i : ℕ) := by
  ext i k
  simp [ctrbMatrix, diagonal_pow, vandermonde_apply]

/-- `l15:ex:vandermonde` (part: growth) With `A = diag(1, 2, 4, …, 2^{n-1})` and
`B = (1, …, 1)ᵀ` the ratio `κₙ` of extreme singular values of `𝒞` grows faster than
`2^{n²/2}`.
The book asserts the growth without proof; here it is proved, not just cited: `𝒞` is the Vandermonde
matrix
of `(2^i)`, its last column has entry `2^{(n-1)²}` and its first column is `𝟙`, so
`κₙ ≥ 2^{(n-1)²}/n ≥ n · 2^{n²/2}` for `n ≥ 6`.
DECISION: "grows faster than" is `κₙ / 2^{n²/2} → ∞`. -/
theorem vandermonde_growth :
    let κ : ℕ → ℝ := fun n =>
      condNum ((ctrbMatrix (Matrix.diagonal fun i : Fin n => (2 : ℝ) ^ (i : ℕ))
        (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin n) (Fin 1) ℝ)).submatrix id
          (fun k : Fin n => (k, (0 : Fin 1))))
    Tendsto (fun n : ℕ => κ n / (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2)) atTop atTop := by
  intro κ
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6] with n hn
  have : NeZero n := ⟨by omega⟩
  have hκ : κ n = condNum (Matrix.vandermonde fun i : Fin n => (2 : ℝ) ^ (i : ℕ)) := by
    simp only [κ, vandermonde_ctrb_eq]
  set N := Matrix.vandermonde fun i : Fin n => (2 : ℝ) ^ (i : ℕ) with hNdef
  have hinj : Function.Injective fun i : Fin n => (2 : ℝ) ^ (i : ℕ) := by
    intro i j h
    have h' : (2 : ℝ) ^ (i : ℕ) = 2 ^ (j : ℕ) := h
    have h'' : (2 : ℕ) ^ (i : ℕ) = 2 ^ (j : ℕ) := by exact_mod_cast h'
    exact Fin.ext (Nat.pow_right_injective le_rfl h'')
  have hdet : IsUnit N.det := isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hinj)
  have hG : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hdet
  set l : Fin n := ⟨n - 1, by omega⟩
  have hv : (Pi.single l 1 : Fin n → ℝ) ⬝ᵥ Pi.single l 1 = 1 := by simp
  have hw : (Pi.single 0 1 : Fin n → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  obtain ⟨hlo, -⟩ := ch15c_condNum_bounds N N⁻¹ hG (Pi.single l 1) (Pi.single 0 1)
    (by rw [hv]; norm_num) (by rw [hw]; norm_num)
  rw [hv, hw, div_one, div_one, mulVec_single_one, mulVec_single_one] at hlo
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hW : N.col 0 ⬝ᵥ N.col 0 = n := by
    simp [N, dotProduct, vandermonde_apply]
  set T : ℝ := (2 : ℝ) ^ ((n - 1) * (n - 1)) with hT
  have hTpos : 0 < T := by positivity
  have hS : T ^ 2 ≤ N.col l ⬝ᵥ N.col l := by
    have hll : N.col l l * N.col l l = T ^ 2 := by
      rw [hT, col_apply, hNdef, vandermonde_apply, ← pow_mul, sq]
    rw [← hll]
    exact Finset.single_le_sum (f := fun i => N.col l i * N.col l i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ l)
  rw [hW] at hlo
  have hlow : T / n ≤ condNum N := by
    refine le_trans ?_ hlo
    rw [← Real.sqrt_sq (div_nonneg hTpos.le hnpos.le)]
    apply Real.sqrt_le_sqrt
    rw [div_pow]
    calc T ^ 2 / (n : ℝ) ^ 2 ≤ T ^ 2 / n :=
          div_le_div_of_nonneg_left (by positivity) hnpos (by nlinarith)
      _ ≤ N.col l ⬝ᵥ N.col l / n := div_le_div_of_nonneg_right hS hnpos.le
  set x : ℝ := (2 : ℝ) ^ ((n : ℝ) ^ 2 / 2) with hx
  have hxpos : 0 < x := by positivity
  have h1 : (n : ℝ) ^ 2 * x ≤ 2 ^ n * x :=
    mul_le_mul_of_nonneg_right (vandermonde_sq_le_two_pow (by omega)) hxpos.le
  have h2 : (2 : ℝ) ^ n * x ≤ T := by
    rw [hx, hT, ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos,
      ← Real.rpow_natCast 2 ((n - 1) * (n - 1))]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith
  have h3 : (n : ℝ) * x ≤ T / n := by
    rw [le_div_iff₀ hnpos]
    nlinarith
  rw [hκ, le_div_iff₀ hxpos]
  linarith

set_option linter.flexible false in
/-- `l15:ex:vandermonde` (part: n = 8) For the same family at `n = 8` the ratio `κ₈` is about
`5×10¹⁵`, past `1/ε ≈ 4.5×10¹⁵` for double precision.
DECISION: double precision has `ε = 2⁻⁵²`; "about `5×10¹⁵`" is within `0.5×10¹⁵`,
"`≈ 4.5×10¹⁵`" within `0.05×10¹⁵`. -/
theorem vandermonde_n8 :
    let κ : ℕ → ℝ := fun n =>
      condNum ((ctrbMatrix (Matrix.diagonal fun i : Fin n => (2 : ℝ) ^ (i : ℕ))
        (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin n) (Fin 1) ℝ)).submatrix id
          (fun k : Fin n => (k, (0 : Fin 1))))
    |κ 8 - 5 * 10 ^ 15| < 5 * 10 ^ 14 ∧
    |1 / (2 : ℝ) ^ (-52 : ℤ) - 4.5 * 10 ^ 15| < 5 * 10 ^ 13 ∧
    1 / (2 : ℝ) ^ (-52 : ℤ) < κ 8 := by
  intro κ
  let 𝒞 : Matrix (Fin 8) (Fin 8) ℝ :=
    (ctrbMatrix (Matrix.diagonal fun i : Fin 8 => (2 : ℝ) ^ (i : ℕ))
      (Matrix.of fun _ _ => (1 : ℝ) : Matrix (Fin 8) (Fin 1) ℝ)).submatrix id
        (fun k : Fin 8 => (k, (0 : Fin 1)))
  have hκ : κ 8 = condNum 𝒞 := rfl
  have h𝒞 : 𝒞 = Matrix.of (fun i k : Fin 8 => (2 : ℝ) ^ ((i : ℕ) * (k : ℕ))) := by
    ext i k
    simp only [𝒞, ctrbMatrix, submatrix_apply, id, of_apply, Matrix.diagonal_pow,
      Matrix.diagonal_mul, mul_one, Pi.pow_apply, ← pow_mul]
  obtain ⟨hlo, hhi⟩ := ch15c_condNum_bounds _ _ ch15c_vd8_inv ![0, 0, 0, 0, 0, 0, 0, 1]
      ![2586265088 / 390648825, -8840644 / 1025325, 7628587 / 2343600, -2730173 / 5644800,
        8488549 / 270950400, -160037 / 177766400, 2179963 / 201587097600, -364961 / 8533853798400]
    (by simp [dotProduct, Fin.sum_univ_eight])
    (by simp [dotProduct, Fin.sum_univ_eight]; norm_num)
  have hlo' := ch15c_vd8_lo
  have hhi' := ch15c_vd8_hi
  have h52 : 1 / (2 : ℝ) ^ (-52 : ℤ) = 2 ^ 52 := by
    rw [_root_.zpow_neg, one_div, inv_inv]
    norm_num
  rw [hκ, h𝒞, h52]
  refine ⟨?_, by norm_num, by linarith⟩
  rw [abs_sub_lt_iff]
  constructor <;> nlinarith

/-- `l15:pro:generic` (part: controllable) The controllable pairs are open and dense in
`ℝ^{n×n} × ℝ^{n×m}`: every controllable pair stays controllable under all sufficiently small
perturbations, and every pair is a limit of controllable ones.
DECISION: `m ≥ 1` (for `m = 0` and `n ≥ 1` no pair is controllable; BOOK-FIX candidate). -/
theorem controllable_generic (hm : 0 < m) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} ∧
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ |
      ∀ T : ℝ, 0 < T → ControllableOn q.1 q.2 T} :=
  LinearSystems.controllable_generic hm

/-- `l15:pro:generic` (part: observable) The same for observable pairs `(A, C)`.
DECISION: `p ≥ 1`. -/
theorem observable_generic (hp : 0 < p) :
    IsOpen {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} ∧
    Dense {q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ |
      ∀ T : ℝ, 0 < T → ObservableOn q.1 q.2 T} :=
  LinearSystems.observable_generic hp

set_option linter.flexible false in
/-- `l15:ex:oscillators` Two coupled oscillators. In `σ = (q₁ + q₂)/2`, `δ = (q₁ - q₂)/2` the
equations decouple: `σ̈ = -σ + u`, `δ̈ = -3δ`; the modes are `±i` and `±i√3`; `AB = (1, 0, 1, 0)`,
`A²B = -B`, `rank 𝒞 = 2`, `ℛ(𝒞)` is the symmetric subspace `{q₁ = q₂, q̇₁ = q̇₂}`; the
uncontrollable modes are `±i√3` (every valid basis), on the imaginary axis; whatever the input,
`δ(t) = cos(√3 t) δ(0) + sin(√3 t) δ̇(0)/√3`. With `C = [1, 0, 0, 0]`, `rank 𝒪 = 4`
(observable); with `C = [1, 0, 1, 0]`, `rank 𝒪 = 2`, the antisymmetric subspace is
unobservable, `Z₁` is the symmetric subspace, `Z₄` the antisymmetric one, `Z₂ = Z₃ = {0}`.
DECISION: "decouple" is stated on the vector field `ẋ = Ax + Bu` at every state and input value;
"the hidden oscillation never decays, whatever the input" is the closed form of `δ`. -/
theorem oscillators_example :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -2, 0, 1, 0; 0, 0, 0, 1; 1, 0, -2, 0]
    let B : Matrix (Fin 4) (Fin 1) ℝ := !![0; 1; 0; 1]
    let C₁ : Matrix (Fin 1) (Fin 4) ℝ := !![1, 0, 0, 0]
    let C₂ : Matrix (Fin 1) (Fin 4) ℝ := !![1, 0, 1, 0]
    let Sym : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {![1, 0, 1, 0], ![0, 1, 0, 1]}
    let Anti : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ {![1, 0, -1, 0], ![0, 1, 0, -1]}
    (∀ (x : Fin 4 → ℝ) (v : ℝ),
      ((A *ᵥ x + B *ᵥ ![v]) 0 + (A *ᵥ x + B *ᵥ ![v]) 2) / 2 = (x 1 + x 3) / 2 ∧
      ((A *ᵥ x + B *ᵥ ![v]) 1 + (A *ᵥ x + B *ᵥ ![v]) 3) / 2 = -((x 0 + x 2) / 2) + v ∧
      ((A *ᵥ x + B *ᵥ ![v]) 0 - (A *ᵥ x + B *ᵥ ![v]) 2) / 2 = (x 1 - x 3) / 2 ∧
      ((A *ᵥ x + B *ᵥ ![v]) 1 - (A *ᵥ x + B *ᵥ ![v]) 3) / 2 = -3 * ((x 0 - x 2) / 2)) ∧
    spectrum ℂ (toℂ A) =
      {Complex.I, -Complex.I, Real.sqrt 3 * Complex.I, -(Real.sqrt 3 * Complex.I)} ∧
    A * B = !![1; 0; 1; 0] ∧ A ^ 2 * B = -B ∧
    (ctrbMatrix A B).rank = 2 ∧
    reachSub A B = Sym ∧
    (Sym : Set (Fin 4 → ℝ)) = {x | x 0 = x 2 ∧ x 1 = x 3} ∧
    (∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsCtrbBasis A B P →
      spectrum ℂ (toℂ (blk (idxSet 2 4) (idxSet 2 4) (P⁻¹ * A * P))) =
        {Real.sqrt 3 * Complex.I, -(Real.sqrt 3 * Complex.I)}) ∧
    (∀ (u : ℝ → Fin 1 → ℝ) (x₀ : Fin 4 → ℝ) (t : ℝ), 0 ≤ t → Admissible t u →
      (finalState A B t x₀ u 0 - finalState A B t x₀ u 2) / 2 =
        Real.cos (Real.sqrt 3 * t) * ((x₀ 0 - x₀ 2) / 2) +
          Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 * ((x₀ 1 - x₀ 3) / 2)) ∧
    (obsMatrix A C₁).rank = 4 ∧ (∀ T : ℝ, 0 < T → ObservableOn A C₁ T) ∧
    (obsMatrix A C₂).rank = 2 ∧ unobsSub A C₂ = Anti ∧
    kalZ A B C₂ 0 = Sym ∧ kalZ A B C₂ 3 = Anti ∧ kalZ A B C₂ 1 = ⊥ ∧ kalZ A B C₂ 2 = ⊥ := by
  intro A B C₁ C₂ Sym Anti
  -- the decoupling
  have hdec : ∀ (x : Fin 4 → ℝ) (v : ℝ),
      ((A *ᵥ x + B *ᵥ ![v]) 0 + (A *ᵥ x + B *ᵥ ![v]) 2) / 2 = (x 1 + x 3) / 2 ∧
      ((A *ᵥ x + B *ᵥ ![v]) 1 + (A *ᵥ x + B *ᵥ ![v]) 3) / 2 = -((x 0 + x 2) / 2) + v ∧
      ((A *ᵥ x + B *ᵥ ![v]) 0 - (A *ᵥ x + B *ᵥ ![v]) 2) / 2 = (x 1 - x 3) / 2 ∧
      ((A *ᵥ x + B *ᵥ ![v]) 1 - (A *ᵥ x + B *ᵥ ![v]) 3) / 2 = -3 * ((x 0 - x 2) / 2) := by
    intro x v
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals simp [A, B, dotProduct, Fin.sum_univ_four]
    all_goals ring
  -- the spectrum of `A`
  have hspec : spectrum ℂ (toℂ A) =
      {Complex.I, -Complex.I, Real.sqrt 3 * Complex.I, -(Real.sqrt 3 * Complex.I)} := by
    ext μ
    have hd : (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) =
        !![μ, -1, 0, 0; 2, μ, -1, 0; 0, 0, μ, -1; -1, 0, 2, μ] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toℂ, A]
    have key : (μ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A).det = (μ ^ 2 + 1) * (μ ^ 2 + 3) := by
      rw [hd, ch15c_det_fin_four]
      simp
      ring
    rw [ch15c_mem_spectrum_iff_det, key]
    rw [ch15c_sq_add_one, ch15c_sq_add_three]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]
  -- `AB`, `A²B`, `A³B` and `𝒞`
  have hAB : A * B = !![1; 0; 1; 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hA2B : A ^ 2 * B = -B := by
    rw [pow_two, Matrix.mul_assoc, hAB]
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hA3B : A ^ 3 * B = -(A * B) := by
    rw [pow_succ', Matrix.mul_assoc, hA2B, Matrix.mul_neg]
  have hC : ctrbMatrix A B = Matrix.of fun i (q : Fin 4 × Fin 1) =>
      (![![0, 1, 0, -1], ![1, 0, -1, 0], ![0, 1, 0, -1], ![1, 0, -1, 0]] : Fin 4 → Fin 4 → ℝ)
        i q.1 := by
    ext i ⟨k, j⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    fin_cases k
    · fin_cases i <;> simp [ctrbMatrix, B]
    · fin_cases i <;> simp [ctrbMatrix, hAB]
    · fin_cases i <;> simp [ctrbMatrix, hA2B, B]
    · fin_cases i <;> simp [ctrbMatrix, hA3B, hAB]
  -- the symmetric and antisymmetric subspaces
  have hSym : ∀ x : Fin 4 → ℝ, x ∈ Sym ↔ x 0 = x 2 ∧ x 1 = x 3 := by
    intro x
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨x 0, x 1, ?_⟩
      ext i
      fin_cases i <;> simp [h0, h1]
  have hAnti : ∀ x : Fin 4 → ℝ, x ∈ Anti ↔ x 2 = -x 0 ∧ x 3 = -x 1 := by
    intro x
    rw [Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨x 0, x 1, ?_⟩
      ext i
      fin_cases i <;> simp [h0, h1]
  have hSym2 : Module.finrank ℝ Sym = 2 := by
    refine ch15c_finrank_span_pair _ _ fun s t h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  have hAnti2 : Module.finrank ℝ Anti = 2 := by
    refine ch15c_finrank_span_pair _ _ fun s t h => ?_
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  have hreach : reachSub A B = Sym := by
    ext x
    rw [hSym]
    simp only [reachSub, LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
    · rintro ⟨h0, h1⟩
      refine ⟨fun q => if q = (0, 0) then x 1 else if q = (1, 0) then x 0 else 0, ?_⟩
      ext i
      fin_cases i <;>
        simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, h0, h1]
  have hrank : (ctrbMatrix A B).rank = 2 := by
    rw [Matrix.rank]
    change Module.finrank ℝ (reachSub A B) = 2
    rw [hreach, hSym2]
  have hSymSet : (Sym : Set (Fin 4 → ℝ)) = {x | x 0 = x 2 ∧ x 1 = x 3} :=
    Set.ext fun x => hSym x
  -- the uncontrollable block, for every admissible basis
  have hblock : ∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsCtrbBasis A B P →
      spectrum ℂ (toℂ (blk (idxSet 2 4) (idxSet 2 4) (P⁻¹ * A * P))) =
        {Real.sqrt 3 * Complex.I, -(Real.sqrt 3 * Complex.I)} := by
    intro P ⟨hPdet, hcols⟩
    have hk : Module.finrank ℝ (reachSub A B) = 2 := by rw [hreach, hSym2]
    have hp : ∀ j : Fin 4, (j : ℕ) < 2 → P 0 j = P 2 j ∧ P 1 j = P 3 j := by
      intro j hj
      have := hcols j (by rw [hk]; exact hj)
      rw [hreach, hSym] at this
      exact this
    let T : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 1, 0, 1; 1, 0, -1, 0; 0, 1, 0, -1]
    let Ablk : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -3, 0]
    let Q := T * P
    let M := P⁻¹ * A * P
    have hQ : ∀ i j : Fin 4, Q i j = (T * P) i j := fun _ _ => rfl
    have hT2 : ∀ j, Q 2 j = P 0 j - P 2 j := by
      intro j; simp [hQ, T, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have hT3 : ∀ j, Q 3 j = P 1 j - P 3 j := by
      intro j; simp [hQ, T, Matrix.mul_apply, Fin.sum_univ_four]; ring
    have h20 : Q 2 0 = 0 := by rw [hT2, (hp 0 (by norm_num)).1, sub_self]
    have h21 : Q 2 1 = 0 := by rw [hT2, (hp 1 (by norm_num)).1, sub_self]
    have h30 : Q 3 0 = 0 := by rw [hT3, (hp 0 (by norm_num)).2, sub_self]
    have h31 : Q 3 1 = 0 := by rw [hT3, (hp 1 (by norm_num)).2, sub_self]
    have hdetT : T.det = 4 := by
      rw [ch15c_det_fin_four]
      simp [T]
      norm_num
    have hdetQ : Q.det ≠ 0 := by
      change (T * P).det ≠ 0
      rw [Matrix.det_mul, hdetT]
      exact mul_ne_zero (by norm_num) hPdet.ne_zero
    have hdetQ' : Q.det = (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) * (Q 2 2 * Q 3 3 - Q 2 3 * Q 3 2) := by
      rw [ch15c_det_fin_four, h20, h21, h30, h31]
      ring
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![Q 2 2, Q 2 3; Q 3 2, Q 3 3]
    have hR : R.det ≠ 0 := by
      rw [Matrix.det_fin_two_of]
      intro h0
      apply hdetQ
      rw [hdetQ', h0, mul_zero]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![M 2 2, M 2 3; M 3 2, M 3 3]
    let Aδ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -3, 0]
    have hTA : T * A = Ablk * T := by
      ext i j
      fin_cases i <;> fin_cases j
      all_goals simp [T, A, Ablk, Matrix.mul_apply, Fin.sum_univ_four]
      all_goals norm_num
    have hQM : Q * M = Ablk * Q := by
      change T * P * (P⁻¹ * A * P) = Ablk * (T * P)
      calc T * P * (P⁻¹ * A * P) = T * (P * P⁻¹) * A * P := by simp only [Matrix.mul_assoc]
        _ = T * A * P := by rw [Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one]
        _ = Ablk * (T * P) := by rw [hTA, Matrix.mul_assoc]
    have hRY : R * Y = Aδ * R := by
      have e : ∀ i j : Fin 4, (Q * M) i j = (Ablk * Q) i j := fun i j => by rw [hQM]
      have e22 := e 2 2
      have e23 := e 2 3
      have e32 := e 3 2
      have e33 := e 3 3
      simp only [Matrix.mul_apply, Fin.sum_univ_four, h20, h21, h30, h31] at e22 e23 e32 e33
      simp [Ablk] at e22 e23 e32 e33
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [R, Y, Aδ, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
    have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
    have hYeq : Y = R⁻¹ * (Aδ * R) := by
      rw [← hRY, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hRu, Matrix.one_mul]
    have htr : Y 0 0 + Y 1 1 = 0 := by
      have : Matrix.trace Y = Matrix.trace Aδ := by
        rw [hYeq, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRu,
          Matrix.mul_one]
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at this
      simp [Aδ] at this
      exact this
    have hdY : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 3 := by
      have h := congrArg Matrix.det hRY
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Aδ.det)] at h
      have h' := mul_left_cancel₀ hR h
      rw [Matrix.det_fin_two, Matrix.det_fin_two] at h'
      simp [Aδ] at h'
      exact h'
    -- the block `A₂₂` is `Y`, up to the indexing
    have h2 : (idxSet 2 4 : Finset (Fin 4)).card = 2 := by decide
    have he : ∀ a, (idxSet 2 4 : Finset (Fin 4)).orderEmbOfFin rfl a =
        ![(2 : Fin 4), 3] (Fin.cast h2 a) := by
      have hu := Finset.orderEmbOfFin_unique (s := (idxSet 2 4 : Finset (Fin 4))) rfl
        (f := fun a => ![(2 : Fin 4), 3] (Fin.cast h2 a)) ?_ ?_
      · intro a
        rw [← hu]
      · intro a
        obtain ⟨b, rfl⟩ : ∃ b : Fin 2, a = Fin.cast h2.symm b := ⟨Fin.cast h2 a, by simp⟩
        rw [Fin.cast_cast, Fin.cast_eq_self]
        fin_cases b <;> decide
      · intro a a' haa
        have hb : Fin.cast h2 a < Fin.cast h2 a' := haa
        change ![(2 : Fin 4), 3] (Fin.cast h2 a) < ![(2 : Fin 4), 3] (Fin.cast h2 a')
        generalize Fin.cast h2 a = b at hb ⊢
        generalize Fin.cast h2 a' = b' at hb ⊢
        fin_cases b <;> fin_cases b' <;> first | decide | exact absurd hb (by decide)
    have hreidx : (Matrix.reindexAlgEquiv ℂ ℂ (finCongr h2))
        (toℂ (blk (idxSet 2 4) (idxSet 2 4) (P⁻¹ * A * P))) = toℂ Y := by
      ext a b
      simp only [Matrix.coe_reindexAlgEquiv, reindex_apply, submatrix_apply, toℂ, map_apply,
        blk, he]
      fin_cases a <;> fin_cases b <;> rfl
    rw [← AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ (finCongr h2)), hreidx]
    ext μ
    rw [mem_spectrum_fin_two]
    have h1 : ((Y 0 0 : ℂ) + Y 1 1) = 0 := by exact_mod_cast htr
    have h3 : ((Y 0 0 : ℂ) * Y 1 1 - Y 0 1 * Y 1 0) = 3 := by exact_mod_cast hdY
    have hq : (μ - toℂ Y 0 0) * (μ - toℂ Y 1 1) - toℂ Y 0 1 * toℂ Y 1 0 = μ ^ 2 + 3 := by
      simp only [toℂ, map_apply]
      linear_combination (-μ) * h1 + h3
    rw [hq, ch15c_sq_add_three]
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  -- the hidden oscillation, whatever the input
  have hδ : ∀ (u : ℝ → Fin 1 → ℝ) (x₀ : Fin 4 → ℝ) (t : ℝ), 0 ≤ t → Admissible t u →
      (finalState A B t x₀ u 0 - finalState A B t x₀ u 2) / 2 =
        Real.cos (Real.sqrt 3 * t) * ((x₀ 0 - x₀ 2) / 2) +
          Real.sin (Real.sqrt 3 * t) / Real.sqrt 3 * ((x₀ 1 - x₀ 3) / 2) := by
    intro u x₀ t ht hu
    let ℓ : (Fin 4 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun y => (y 0 - y 2) / 2
        map_add' := fun y z => by
          simp only [Pi.add_apply]
          ring
        map_smul' := fun c y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hint := reachOp_integrable A B ht hu
    have hzero : ∀ τ, ℓ ((expm A (t - τ) * B) *ᵥ u τ) = 0 := by
      intro τ
      change (((expm A (t - τ) * B) *ᵥ u τ) 0 - ((expm A (t - τ) * B) *ᵥ u τ) 2) / 2 = 0
      rw [← mulVec_mulVec]
      exact (ch15c_osc_delta (B *ᵥ u τ) (t - τ)).trans (by simp [B, mulVec, dotProduct])
    have hfs : finalState A B t x₀ u =
        expm A t *ᵥ x₀ + ∫ τ in (0)..t, (expm A (t - τ) * B) *ᵥ u τ := by
      simp only [finalState, mulVec_mulVec]
    change ℓ (finalState A B t x₀ u) = _
    rw [hfs, map_add, ← ℓ.intervalIntegral_comp_comm hint]
    simp only [hzero, intervalIntegral.integral_zero, add_zero]
    exact ch15c_osc_delta x₀ t
  -- observability
  have hC1A : C₁ * A = !![0, 1, 0, 0] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [C₁, A, Matrix.mul_apply, Fin.sum_univ_four]
  have hC1A2 : C₁ * A ^ 2 = !![-2, 0, 1, 0] := by
    rw [pow_two, ← Matrix.mul_assoc, hC1A]
    ext i j
    fin_cases i; fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hC1A3 : C₁ * A ^ 3 = !![0, -2, 0, 1] := by
    rw [pow_succ, ← Matrix.mul_assoc, hC1A2]
    ext i j
    fin_cases i; fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hrank1 : (obsMatrix A C₁).rank = 4 := by
    rw [rank_eq_iff_mulVec]
    intro x hx
    have e0 := congrFun hx (0, 0)
    have e1 := congrFun hx (1, 0)
    have e2 := congrFun hx (2, 0)
    have e3 := congrFun hx (3, 0)
    simp [obsMatrix, mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
    simp [hC1A, hC1A2, hC1A3, C₁] at e0 e1 e2 e3
    ext i
    fin_cases i <;> simp <;> linarith
  have hobs1 : ∀ T : ℝ, 0 < T → ObservableOn A C₁ T := fun T hT =>
    (observableOn_iff_rank A C₁ hT).mpr hrank1
  have hC2A : C₂ * A = !![0, 1, 0, 1] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [C₂, A, Matrix.mul_apply, Fin.sum_univ_four]
  have hC2A2 : C₂ * A ^ 2 = !![-1, 0, -1, 0] := by
    rw [pow_two, ← Matrix.mul_assoc, hC2A]
    ext i j
    fin_cases i; fin_cases j
    all_goals simp [A, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals norm_num
  have hC2A3 : C₂ * A ^ 3 = !![0, -1, 0, -1] := by
    rw [pow_succ, ← Matrix.mul_assoc, hC2A2]
    ext i j
    fin_cases i; fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_four]
  have hunobs2 : unobsSub A C₂ = Anti := by
    ext x
    rw [hAnti]
    simp only [unobsSub, LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro hx
      have e0 := congrFun hx (0, 0)
      have e1 := congrFun hx (1, 0)
      simp [obsMatrix, mulVec, dotProduct, Fin.sum_univ_four] at e0 e1
      simp [hC2A, C₂] at e0 e1
      constructor <;> linarith
    · rintro ⟨h2, h3⟩
      ext ⟨k, j⟩
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      fin_cases k
      all_goals simp [obsMatrix, mulVec, dotProduct, Fin.sum_univ_four]
      all_goals simp [hC2A, hC2A2, hC2A3, C₂, h2, h3]
  have hrank2 : (obsMatrix A C₂).rank = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C₂).mulVecLin
    change Module.finrank ℝ (LinearMap.range (obsMatrix A C₂).mulVecLin) +
      Module.finrank ℝ (unobsSub A C₂) = _ at h
    rw [hunobs2, hAnti2, Module.finrank_fin_fun] at h
    rw [Matrix.rank]
    omega
  -- the Kalman subspaces
  have hinf : Sym ⊓ Anti = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rw [SetLike.mem_coe, hSym] at h1
    rw [SetLike.mem_coe, hAnti] at h2
    rw [Submodule.mem_bot]
    ext i
    fin_cases i <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hsup : Sym ⊔ Anti = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    let s : Fin 4 → ℝ := ![(x 0 + x 2) / 2, (x 1 + x 3) / 2, (x 0 + x 2) / 2, (x 1 + x 3) / 2]
    refine ⟨s, (hSym s).mpr ⟨rfl, rfl⟩, x - s, (hAnti _).mpr ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · simp [s]
      ring
    · simp [s]
      ring
  have hZ0 : kalZ A B C₂ 0 = Sym := by
    change reachSub A B ⊓ dotPerp (reachSub A B ⊓ unobsSub A C₂) = Sym
    rw [hreach, hunobs2, hinf, ch15c_dotPerp_bot, inf_top_eq]
  have hZ3 : kalZ A B C₂ 3 = Anti := by
    change unobsSub A C₂ ⊓ dotPerp (reachSub A B ⊓ unobsSub A C₂) = Anti
    rw [hreach, hunobs2, hinf, ch15c_dotPerp_bot, inf_top_eq]
  have hZ1 : kalZ A B C₂ 1 = ⊥ := by
    change reachSub A B ⊓ unobsSub A C₂ = ⊥
    rw [hreach, hunobs2, hinf]
  have hZ2 : kalZ A B C₂ 2 = ⊥ := by
    change dotPerp (reachSub A B ⊔ unobsSub A C₂) = ⊥
    rw [hreach, hunobs2, hsup, ch15c_dotPerp_top]
  exact ⟨hdec, hspec, hAB, hA2B, hrank, hreach, hSymSet, hblock, hδ, hrank1, hobs1, hrank2,
    hunobs2, hZ0, hZ3, hZ1, hZ2⟩

/-! ### Input–output behavior -/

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
      ∀ t : ℝ, 0 ≤ t → forcedOutput A B C D 0 u t = forcedOutput A₁₁ B₁ C₁ D 0 u t :=
  LinearSystems.io_map A B C P hP

/-- `l15:cor:bibo` BIBO stability and hidden modes. `ẋ = Ax + Bu`, `y = Cx + Du` is BIBO stable
iff `A₁₁` (of a Kalman basis) is Hurwitz; in particular, if `(A, B)` is controllable and
`(A, C)` observable, it is BIBO stable iff `A` is Hurwitz.
Proved in the library as `LinearSystems.isBIBOStable_iff_isHurwitz_kalman`; the proof goes
through the integrability of the impulse response (`l12:thm:bibo`). DECISION: BIBO stability is the
`IsBIBOStable` (l12:def:bibo, LTI form). -/
theorem bibo_iff_hurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsKalmanBasis A B C P →
      (IsBIBOStable A B C D ↔
        IsHurwitz (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P)))) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) → (∀ T : ℝ, 0 < T → ObservableOn A C T) →
      (IsBIBOStable A B C D ↔ IsHurwitz A)) :=
  LinearSystems.isBIBOStable_iff_isHurwitz_kalman A B C D

set_option linter.flexible false in
/-- `l15:ex:hidden` The realization of `ÿ + ẏ - 2y = u̇ - u` decomposed. `𝒞 = [0, 1; 1, -1]`
invertible, `𝒱_r = ℝ²`; `𝒪 = [-1, 1; 2, -2]` of rank `1`, `𝒱_uo = span{(1, 1)}`;
`Z₂ = span{(1, 1)}`, `Z₃ = Z₄ = {0}`, the natural `Z₁ = Z₂^⊥ = span{(1, -1)}`; any other
complement of `Z₂` will do as well; with `P = [1, 1; 0, 1]`: `P⁻¹`, `z₁ = x₁ - x₂`, `z₂ = x₂`,
`Â = [-2, 0; 2, 1]`, `B̂ = (-1, 1)ᵀ`, `Ĉ = [-1, 0]`; the input–output map is that of
`ż₁ = -2z₁ - u`, `y = -z₁`, with impulse response `C₁e^{A₁₁t}B₁ = e^{-2t}` (equal to
`Ce^{At}B`); the missing mode `1` is the eigenvalue of `A₂₂`; from any start off the eigenvector
line `z₂ = -(2/3)z₁` of `-2`, `z₂` grows like `eᵗ`, while `y` stays bounded; for the four-state
system of `l15:ex:kalman` the impulse
response is `e^{-t}`.
DECISION: "any other complement will do as well" is the zero pattern (`A₁₂ = 0`, `C₂ = 0`) for
every invertible `Q` whose second column spans `Z₂`. DECISION: "grows like `eᵗ` … while `y` stays
bounded" is read for the free response (`u = 0`):
`e^{-t}z₂(t)` tends to a nonzero limit, and `y` is bounded on `[0, ∞)`.
DECISION: "from any nonzero start" is read as every start with
`z₂(0) + 2z₁(0)/3 ≠ 0`; on the eigenvector line of `-2` the free response decays. -/
theorem hidden_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, -1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A₁₁ : Matrix (Fin 1) (Fin 1) ℝ := !![-2]
    let B₁ : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
    let A₄ : Matrix (Fin 4) (Fin 4) ℝ := !![-1, 0, 2, 2; 1, -2, 0, 0; 0, 0, -3, 0; 0, 0, 1, 1]
    let B₄ : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]
    let C₄ : Matrix (Fin 1) (Fin 4) ℝ := !![1, 0, 1, -1]
    let 𝒞 := (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1)))
    𝒞 = !![0, 1; 1, -1] ∧ IsUnit 𝒞.det ∧ reachSub A B = ⊤ ∧
    (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![-1, 1; 2, -2] ∧
    (obsMatrix A C).rank = 1 ∧
    unobsSub A C = Submodule.span ℝ {![1, 1]} ∧
    kalZ A B C 1 = Submodule.span ℝ {![1, 1]} ∧ kalZ A B C 2 = ⊥ ∧ kalZ A B C 3 = ⊥ ∧
    kalZ A B C 0 = Submodule.span ℝ {![1, -1]} ∧
    dotPerp (kalZ A B C 1) = Submodule.span ℝ {![1, -1]} ∧
    (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Q.det → (fun i => Q i 1) ∈ kalZ A B C 1 →
      (Q⁻¹ * A * Q) 0 1 = 0 ∧ (C * Q) 0 1 = 0) ∧
    P⁻¹ = !![1, -1; 0, 1] ∧
    (∀ x : Fin 2 → ℝ, P⁻¹ *ᵥ x = ![x 0 - x 1, x 1]) ∧
    P⁻¹ * A * P = !![-2, 0; 2, 1] ∧ P⁻¹ * B = !![-1; 1] ∧ C * P = !![-1, 0] ∧
    (∀ t : ℝ, 0 ≤ t → C₁ * expm A₁₁ t * B₁ = !![Real.exp (-2 * t)]) ∧
    (∀ t : ℝ, 0 ≤ t → C * expm A t * B = C₁ * expm A₁₁ t * B₁) ∧
    (P⁻¹ * A * P) 1 1 = 1 ∧
    (∀ x₀ : Fin 2 → ℝ, (P⁻¹ *ᵥ x₀) 1 + 2 / 3 * (P⁻¹ *ᵥ x₀) 0 ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun t => Real.exp (-t) * (P⁻¹ *ᵥ (expm A t *ᵥ x₀)) 1) atTop (𝓝 c)) ∧
    (∀ x₀ : Fin 2 → ℝ, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖C *ᵥ (expm A t *ᵥ x₀)‖ ≤ M) ∧
    (∀ t : ℝ, 0 ≤ t → C₄ * expm A₄ t * B₄ = !![Real.exp (-t)]) := by
  intro A B C P A₁₁ B₁ C₁ A₄ B₄ C₄ 𝒞
  -- controllability matrix
  have hctrb : 𝒞 = !![0, 1; 1, -1] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [𝒞, ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : IsUnit 𝒞.det := by
    rw [hctrb]
    simp [det_fin_two]
  have hreach : reachSub A B = ⊤ := by
    have hc := (controllableOn_iff_det_ctrb A B one_pos).mpr hdet.ne_zero
    exact (rank_eq_iff_range_eq_top _).mp ((controllableOn_iff_rank_ctrb A B one_pos).mp hc)
  -- observability matrix
  have hO : obsMatrix A C =
      Matrix.of fun q j => (if q.1 = 0 then 1 else -2) * (if j = 0 then -1 else 1) := by
    ext ⟨k, i⟩ j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hobs : (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id =
      !![-1, 1; 2, -2] := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [hO]
  have hrank : (obsMatrix A C).rank = 1 := by
    rw [← rank_transpose]
    refine rank_eq_one_of_two_rows _ (fun _ => 1) ?_ ![1, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [hO, mulVec, dotProduct, Fintype.sum_prod_type] at this
      norm_num at this
    · ext q
      simp [hO, vecMul, dotProduct, Fin.sum_univ_two]
  have hU : unobsSub A C = Submodule.span ℝ {![1, 1]} := by
    ext x
    rw [ch15c_mem_span_fin_two _ _ (by simp)]
    simp only [unobsSub, LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      have := congrFun h (0, 0)
      simp [hO, mulVec, dotProduct] at this
      simp
      linarith
    · intro h
      ext ⟨k, i⟩
      simp at h
      fin_cases k <;> fin_cases i <;> simp [hO, mulVec, dotProduct, Fin.sum_univ_two, h]
  have hZ1 : kalZ A B C 1 = Submodule.span ℝ {![1, 1]} := by
    change reachSub A B ⊓ unobsSub A C = _
    rw [hreach, hU, top_inf_eq]
  have hZ2 : kalZ A B C 2 = ⊥ := by
    change dotPerp (reachSub A B ⊔ unobsSub A C) = ⊥
    rw [hreach, top_sup_eq, ch15c_dotPerp_top]
  have hZ3 : kalZ A B C 3 = ⊥ := by
    change unobsSub A C ⊓ dotPerp (reachSub A B ⊓ unobsSub A C) = ⊥
    rw [hreach, top_inf_eq, ch15c_inf_dotPerp_self]
  have hperp : dotPerp (kalZ A B C 1) = Submodule.span ℝ {![1, -1]} := by
    rw [hZ1]
    ext x
    rw [ch15c_mem_dotPerp_span, ch15c_mem_span_fin_two _ _ (by simp)]
    simp [dotProduct, Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  have hZ0 : kalZ A B C 0 = Submodule.span ℝ {![1, -1]} := by
    change reachSub A B ⊓ dotPerp (reachSub A B ⊓ unobsSub A C) = _
    rw [hreach, top_inf_eq, top_inf_eq, ← hperp, hZ1, hU]
  have hQ : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, IsUnit Q.det → (fun i => Q i 1) ∈ kalZ A B C 1 →
      (Q⁻¹ * A * Q) 0 1 = 0 ∧ (C * Q) 0 1 = 0 := by
    intro Q hQ hq
    rw [hZ1, ch15c_mem_span_fin_two _ _ (by simp)] at hq
    simp at hq
    have hAQ : ∀ i, (A * Q) i 1 = Q i 1 := by
      intro i
      fin_cases i
      all_goals simp [A, Matrix.mul_apply, Fin.sum_univ_two, hq]
      ring
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp_rw [hAQ]
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hQ]
      simp
    · simp [C, Matrix.mul_apply, Fin.sum_univ_two, hq]
  have hPinv : P⁻¹ = !![1, -1; 0, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  have hPx : ∀ x : Fin 2 → ℝ, P⁻¹ *ᵥ x = ![x 0 - x 1, x 1] := by
    intro x
    rw [hPinv]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hAhat : P⁻¹ * A * P = !![-2, 0; 2, 1] := by
    rw [hPinv]
    simp only [A, P, Matrix.mul_fin_two]
    norm_num
  have hBhat : P⁻¹ * B = !![-1; 1] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hChat : C * P = !![-1, 0] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [C, P, Matrix.mul_apply, Fin.sum_univ_two]
  -- the exponentials
  have hexpA : ∀ t : ℝ, expm A t =
      !![(2 * Real.exp t + Real.exp (-2 * t)) / 3, (Real.exp t - Real.exp (-2 * t)) / 3;
        (2 * Real.exp t - 2 * Real.exp (-2 * t)) / 3,
          (Real.exp t + 2 * Real.exp (-2 * t)) / 3] := by
    intro t
    rw [ch15c_expm_of_diag A !![1, 1; 1, -2] !![2 / 3, 1 / 3; 1 / 3, -1 / 3] ![1, -2]
      (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num)
      (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal] <;> norm_num) t]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal] <;> ring_nf
  have hexp11 : ∀ t : ℝ, C₁ * expm A₁₁ t * B₁ = !![Real.exp (-2 * t)] := by
    intro t
    have h : A₁₁ = Matrix.diagonal ![-2] := by
      ext i j; fin_cases i; fin_cases j; rfl
    rw [h, Ch13.expm_diagonal]
    ext i j
    fin_cases i; fin_cases j
    simp [C₁, B₁, Matrix.mul_apply]
    ring_nf
  have hio : ∀ t : ℝ, 0 ≤ t → C * expm A t * B = C₁ * expm A₁₁ t * B₁ := by
    intro t _
    rw [hexp11, hexpA]
    ext i j
    fin_cases i; fin_cases j
    simp [C, B, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hfree : ∀ x₀ : Fin 2 → ℝ, (P⁻¹ *ᵥ x₀) 1 + 2 / 3 * (P⁻¹ *ᵥ x₀) 0 ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun t => Real.exp (-t) * (P⁻¹ *ᵥ (expm A t *ᵥ x₀)) 1) atTop (𝓝 c) := by
    intro x₀ hx
    refine ⟨_, hx, ?_⟩
    have hf : (fun t => Real.exp (-t) * (P⁻¹ *ᵥ (expm A t *ᵥ x₀)) 1) = fun t =>
        ((P⁻¹ *ᵥ x₀) 1 + 2 / 3 * (P⁻¹ *ᵥ x₀) 0) +
          (2 * (x₀ 1 - x₀ 0) / 3) * Real.exp (-(3 * t)) := by
      funext t
      have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
      have h2 : Real.exp (-t) * Real.exp (-(2 * t)) = Real.exp (-(3 * t)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hPx, hPx, hexpA]
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination ((2 * x₀ 0 + x₀ 1) / 3) * h1 + ((2 * x₀ 1 - 2 * x₀ 0) / 3) * h2
    rw [hf]
    have hlim : Tendsto (fun t : ℝ => Real.exp (-(3 * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)))
    have := tendsto_const_nhds (x := (P⁻¹ *ᵥ x₀) 1 + 2 / 3 * (P⁻¹ *ᵥ x₀) 0) |>.add
      (hlim.const_mul (2 * (x₀ 1 - x₀ 0) / 3))
    simpa using this
  have hbdd : ∀ x₀ : Fin 2 → ℝ, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖C *ᵥ (expm A t *ᵥ x₀)‖ ≤ M := by
    intro x₀
    refine ⟨|x₀ 0 - x₀ 1|, fun t ht => ?_⟩
    have hy : C *ᵥ (expm A t *ᵥ x₀) = fun _ => Real.exp (-2 * t) * (x₀ 1 - x₀ 0) := by
      rw [hexpA]
      ext i
      fin_cases i
      simp [C, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hy]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun _ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm]
    have : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_le_of_le_one_left (abs_nonneg _) this
  have h4 : ∀ t : ℝ, 0 ≤ t → C₄ * expm A₄ t * B₄ = !![Real.exp (-t)] := by
    intro t _
    let V : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, -3, 3; 1, 1, 3, 1; 0, 0, 4, 0; 0, 0, -1, 3]
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 1 / 2, -1; -1, 1, -4 / 3, 2 / 3; 0, 0, 1 / 4, 0; 0, 0, 1 / 12, 1 / 3]
    have hWV : W * V = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [V, W, Matrix.mul_apply, Fin.sum_univ_four] <;>
        norm_num
    have hA4 : A₄ = V * Matrix.diagonal ![-1, -2, -3, 1] * W := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A₄, V, W, Matrix.mul_apply, Fin.sum_univ_four, vecMul_diagonal] <;>
        norm_num
    rw [ch15c_expm_of_diag A₄ V W _ hWV hA4 t, show ∀ D : Matrix (Fin 4) (Fin 4) ℝ,
      C₄ * (V * D * W) * B₄ = C₄ * V * D * (W * B₄) from fun D => by simp only [Matrix.mul_assoc]]
    have hCV : C₄ * V = !![1, 0, 2, 0] := by
      ext i j
      fin_cases i; fin_cases j
      all_goals simp [C₄, V, Matrix.mul_apply, Fin.sum_univ_four]
      norm_num
    have hWB : W * B₄ = !![1; -1; 0; 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B₄, W, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hCV, hWB]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_four, vecMul_diagonal]
  exact ⟨hctrb, hdet, hreach, hobs, hrank, hU, hZ1, hZ2, hZ3, hZ0, hperp, hQ, hPinv, hPx,
    hAhat, hBhat, hChat, fun t _ => hexp11 t, hio, by rw [hAhat]; rfl, hfree, hbdd, h4⟩

/-! ### Stabilizability and detectability -/

/-- `l15:def:stabilizable` `(A, B)` is stabilizable iff, in every controllability
decomposition, `A₂₂` is Hurwitz (`IsStabilizable`, unfolded); when `B = 0` this says
`A` is Hurwitz; a controllable pair is stabilizable. -/
theorem stabilizable_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      IsHurwitz (blk (idxSet (Module.finrank ℝ (reachSub A B)) n)
        (idxSet (Module.finrank ℝ (reachSub A B)) n) (P⁻¹ * A * P))) ∧
    (B = 0 → (IsStabilizable A B ↔ IsHurwitz A)) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) → IsStabilizable A B) :=
  LinearSystems.stabilizable_spec A B

/-- `l15:def:detectable` `(A, C)` is detectable iff, in every observability decomposition,
`A₂₂` is Hurwitz (`IsDetectable`, unfolded); when `C = 0` this says `A` is Hurwitz; an
observable pair is detectable. -/
theorem detectable_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsDetectable A C ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      IsHurwitz (blk (idxSet (obsMatrix A C).rank n) (idxSet (obsMatrix A C).rank n)
        (P⁻¹ * A * P))) ∧
    (C = 0 → (IsDetectable A C ↔ IsHurwitz A)) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) → IsDetectable A C) :=
  LinearSystems.detectable_spec A C

/-- `l15:thm:pbhstab` (part: i) `(A, B)` is stabilizable iff `rank [sI - A, B] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no left eigenvector `ηᵀA = ληᵀ` with `Re λ ≥ 0` has `ηᵀB = 0`. -/
theorem pbh_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n) ∧
    (IsStabilizable A B ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ η ᵥ* toℂ A = μ • η ∧ 0 ≤ μ.re ∧ η ᵥ* toℂ B = 0) :=
  LinearSystems.pbh_stabilizable A B

/-- `l15:thm:pbhstab` (part: ii) `(A, C)` is detectable iff `rank [sI - A; C] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no eigenvector `Aη = λη` with `Re λ ≥ 0` has `Cη = 0`. -/
theorem pbh_detectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsDetectable A C ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) ∧
    (IsDetectable A C ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ toℂ A *ᵥ η = μ • η ∧ 0 ≤ μ.re ∧ toℂ C *ᵥ η = 0) :=
  LinearSystems.pbh_detectable A C

/-- `l15:thm:pbhstab` (part: iii) `(A, C)` is detectable iff `(Aᵀ, Cᵀ)` is stabilizable. -/
theorem detectable_iff_stabilizable_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectable A C ↔ IsStabilizable Aᵀ Cᵀ :=
  LinearSystems.detectable_iff_stabilizable_transpose A C

/-- `l15:pro:feedback` (part: i) For every `K ∈ ℝ^{m×n}`, in the coordinates of
`l15:thm:ctrb`, `P⁻¹(A + BK)P` is block upper triangular with the same lower block `A₂₂`; the
uncontrollable modes are eigenvalues of `A + BK`. -/
theorem feedback_keeps_uncontrollable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (hk : Module.finrank ℝ (reachSub A B) = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsCtrbBasis A B P)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    let F := P⁻¹ * (A + B * K) * P
    (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → F i j = 0) ∧
    blk (idxSet k n) (idxSet k n) F = blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P) ∧
    spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) ⊆
      spectrum ℂ (toℂ (A + B * K)) :=
  LinearSystems.feedback_keeps_uncontrollable A B k hk hk0 hkn P hP K

/-- `l15:pro:feedback` (part: ii) For every `L ∈ ℝ^{n×p}`, in the coordinates of
`l15:thm:obsv`, `P⁻¹(A - LC)P` is block lower triangular with the same block `A₂₂`; the
unobservable modes are eigenvalues of `A - LC`. -/
theorem injection_keeps_unobservable (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) (hk : (obsMatrix A C).rank = k)
    (hk0 : 0 < k) (hkn : k < n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsObsvBasis A C P)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let F := P⁻¹ * (A - L * C) * P
    (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → F i j = 0) ∧
    blk (idxSet k n) (idxSet k n) F = blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P) ∧
    spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) ⊆
      spectrum ℂ (toℂ (A - L * C)) :=
  LinearSystems.injection_keeps_unobservable A C k hk hk0 hkn P hP L

set_option linter.flexible false in
/-- `l15:ex:stab` (part: a) `A = diag(1, -1)`. With `B = (1, 0)ᵀ`: `𝒞 = [1, 1; 0, 0]`, not
controllable, the uncontrollable mode is `-1` (PBH rank `1` at `s = -1`, `2` at `s = 1`, with
the displayed matrices), stabilizable. With `B = (0, 1)ᵀ`: the uncontrollable mode is `+1`, not
stabilizable, and `A + BK = [1, 0; k₁, -1 + k₂]` has the eigenvalue `1` for every `K`. -/
theorem stab_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let B₂ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    (ctrbMatrix A B₁).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, 1; 0, 0] ∧
    (∀ T : ℝ, 0 < T → ¬ ControllableOn A B₁ T) ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℝ, IsCtrbBasis A B₁ P →
      spectrum ℂ (toℂ (blk (idxSet 1 2) (idxSet 1 2) (P⁻¹ * A * P))) = {-1}) ∧
    (fromCols ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) B₁).submatrix id
      finSumFinEquiv.symm = !![-2, 0, 1; 0, 0, 0] ∧
    (fromCols ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B₁)).rank = 1 ∧
    (fromCols ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A) B₁).submatrix id
      finSumFinEquiv.symm = !![0, 0, 1; 0, 2, 0] ∧
    (fromCols ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B₁)).rank = 2 ∧
    IsStabilizable A B₁ ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℝ, IsCtrbBasis A B₂ P →
      spectrum ℂ (toℂ (blk (idxSet 1 2) (idxSet 1 2) (P⁻¹ * A * P))) = {1}) ∧
    ¬ IsStabilizable A B₂ ∧
    ∀ K : Matrix (Fin 1) (Fin 2) ℝ,
      A + B₂ * K = !![1, 0; K 0 0, -1 + K 0 1] ∧ (1 : ℂ) ∈ spectrum ℂ (toℂ (A + B₂ * K)) := by
  intro A B₁ B₂
  have hC1 : ctrbMatrix A B₁ = Matrix.of fun i _ => if i = 0 then 1 else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hC2 : ctrbMatrix A B₂ =
      Matrix.of fun i p => if i = 1 then (if p.1 = 0 then 1 else -1) else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hk1 : Module.finrank ℝ (reachSub A B₁) = 1 := by
    refine rank_eq_one_of_two_rows _ (Pi.single (0, 0) 1) ?_ ![0, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [hC1, mulVec, dotProduct, Pi.single_apply] at this
    · ext p
      simp [hC1, vecMul, dotProduct]
  have hk2 : Module.finrank ℝ (reachSub A B₂) = 1 := by
    refine rank_eq_one_of_two_rows _ (Pi.single (0, 0) 1) ?_ ![1, 0] (by simp) ?_
    · intro h
      have := congrFun h 1
      simp [hC2, mulVec, dotProduct, Pi.single_apply] at this
    · ext p
      simp [hC2, vecMul, dotProduct]
  have e0 : (finSumFinEquiv.symm (0 : Fin 3) : Fin 2 ⊕ Fin 1) = Sum.inl 0 := rfl
  have e1 : (finSumFinEquiv.symm (1 : Fin 3) : Fin 2 ⊕ Fin 1) = Sum.inl 1 := rfl
  have e2 : (finSumFinEquiv.symm (2 : Fin 3) : Fin 2 ⊕ Fin 1) = Sum.inr 0 := rfl
  have hle : ∀ (M : Matrix (Fin 2) (Fin 2 ⊕ Fin 1) ℂ), M.rank ≤ 2 := fun M =>
    (rank_le_card_height M).trans_eq (Fintype.card_fin 2)
  have hpbh1 : ∀ μ : ℂ,
      (fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B₁)).rank = 2 ↔ μ ≠ -1 := by
    intro μ
    rw [rank_pbh_iff]
    constructor
    · intro H hμ
      have := H ![0, 1]
        (by ext j; fin_cases j <;> simp [A, vecMul, dotProduct, toℂ, Fin.sum_univ_two, hμ])
        (by ext j; fin_cases j; simp [B₁, vecMul, dotProduct, toℂ, Fin.sum_univ_two])
      simpa using congrFun this 1
    · intro hμ η hA hB
      have h1 := congrFun hA 1
      have hb := congrFun hB 0
      simp [A, B₁, vecMul, dotProduct, toℂ, Fin.sum_univ_two] at h1 hb
      have h1' : (μ + 1) * η 1 = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h1' with h | h
      · exact absurd (eq_neg_of_add_eq_zero_left h) hμ
      · ext j
        fin_cases j
        · simpa using hb
        · simpa using h
  have hpbh2 : ∀ μ : ℂ,
      (fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B₂)).rank = 2 ↔ μ ≠ 1 := by
    intro μ
    rw [rank_pbh_iff]
    constructor
    · intro H hμ
      have := H ![1, 0]
        (by ext j; fin_cases j <;> simp [A, vecMul, dotProduct, toℂ, Fin.sum_univ_two, hμ])
        (by ext j; fin_cases j; simp [B₂, vecMul, dotProduct, toℂ, Fin.sum_univ_two])
      simpa using congrFun this 0
    · intro hμ η hA hB
      have h0 := congrFun hA 0
      have hb := congrFun hB 0
      simp [A, B₂, vecMul, dotProduct, toℂ, Fin.sum_univ_two] at h0 hb
      have h0' : (μ - 1) * η 0 = 0 := by linear_combination -h0
      rcases mul_eq_zero.1 h0' with h | h
      · exact absurd (sub_eq_zero.1 h) hμ
      · ext j
        fin_cases j
        · simpa using h
        · simpa using hb
  refine ⟨?_, fun T hT h => ?_, fun P hP => ?_, ?_, ?_, ?_, (hpbh1 1).2 (by norm_num), ?_,
    fun P hP => ?_, ?_, fun K => ⟨?_, ?_⟩⟩
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hC1]
  · rw [controllableOn_iff_rank_ctrb A B₁ hT] at h
    have : (ctrbMatrix A B₁).rank = 1 := hk1
    omega
  · ext μ
    rw [← ((ctrb_modes A B₁ 1 hk1 one_pos (by norm_num) P hP).2.1 μ), Set.mem_singleton_iff]
    have h1 := hpbh1 μ
    have h2 := hle (fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B₁))
    constructor
    · intro h
      by_contra hne
      have := h1.2 hne
      omega
    · intro h
      have := mt h1.1 (not_not.2 h)
      omega
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B₁, e0, e1, e2]
  · refine rank_eq_one_of_two_rows _ (Pi.single (Sum.inr 0) 1) ?_ ![0, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [B₁, toℂ, mulVec, dotProduct, Pi.single_apply] at this
    · ext (j | j) <;> fin_cases j <;> simp [A, B₁, toℂ, vecMul, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B₁, e0, e1, e2]
  · rw [(pbh_stabilizable A B₁).1]
    intro s hs
    refine (hpbh1 s).2 fun h => ?_
    rw [h] at hs
    norm_num at hs
  · ext μ
    rw [← ((ctrb_modes A B₂ 1 hk2 one_pos (by norm_num) P hP).2.1 μ), Set.mem_singleton_iff]
    have h1 := hpbh2 μ
    have h2 := hle (fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B₂))
    constructor
    · intro h
      by_contra hne
      have := h1.2 hne
      omega
    · intro h
      have := mt h1.1 (not_not.2 h)
      omega
  · rw [(pbh_stabilizable A B₂).1]
    intro H
    exact (hpbh2 1).1 (H 1 (by norm_num)) rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B₂, vecMul, dotProduct]
  · apply mem_spectrum_of_left_eigvec (η := ![1, 0]) (by simp)
    ext j
    fin_cases j <;> simp [A, B₂, toℂ, vecMul, dotProduct, Fin.sum_univ_two, vecHead, vecTail]

/-- `l15:ex:stab` (part: b) The tanks of `l15:ex:ctrb` are stabilizable, their uncontrollable
mode being `-1`; `A` is Hurwitz and `K = 0` already works. -/
theorem stab_example_b :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 1, 1, -2]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 0]
    IsStabilizable A B ∧
    (∀ P : Matrix (Fin 3) (Fin 3) ℝ, IsCtrbBasis A B P →
      spectrum ℂ (toℂ (blk (idxSet 2 3) (idxSet 2 3) (P⁻¹ * A * P))) = {-1}) ∧
    IsHurwitz A ∧ IsHurwitz (A + B * (0 : Matrix (Fin 1) (Fin 3) ℝ)) := by
  intro A B
  obtain ⟨-, -, -, hrank, -, hspec, -, -, -, -, -, -, -, -, -, -, -, -, hP', -⟩ := tanks_example
  have hk : Module.finrank ℝ (reachSub A B) = 2 := hrank
  have hH : IsHurwitz A := by
    intro μ hμ
    have : μ ∈ ({-1, -2} : Set ℂ) := by
      rw [← hspec]
      exact hμ
    rcases this with h | h
    · rw [h]
      norm_num
    · rw [Set.mem_singleton_iff.1 h]
      norm_num
  refine ⟨fun P hP => ?_, hP', hH, by simpa using hH⟩
  intro μ hμ
  rw [hk, hP' P hP] at hμ
  rw [Set.mem_singleton_iff.1 hμ]
  norm_num

set_option linter.flexible false in
/-- `l15:ex:stab` (part: c) The realization of `l15:ex:hidden` is controllable, hence
stabilizable, but not detectable: its unobservable mode is `+1`. -/
theorem stab_example_c :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, -1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
    (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ IsStabilizable A B ∧ ¬ IsDetectable A C ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℝ, IsObsvBasis A C P →
      spectrum ℂ (toℂ (blk (idxSet 1 2) (idxSet 1 2) (P⁻¹ * A * P))) = {1}) := by
  intro A B C
  have hc : ∀ T : ℝ, 0 < T → ControllableOn A B T := by
    intro T hT
    rw [controllableOn_iff_det_ctrb A B hT]
    simp [ctrbMatrix, A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hO : obsMatrix A C =
      Matrix.of fun q j => if q.1 = 0 then (if j = 0 then -1 else 1) else
        (if j = 0 then 2 else -2) := by
    ext ⟨k, l⟩ j
    fin_cases k <;> fin_cases l <;> fin_cases j <;>
      norm_num [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hk : (obsMatrix A C).rank = 1 := by
    rw [← rank_transpose]
    refine rank_eq_one_of_two_rows _ (Pi.single (0, 0) 1) ?_ ![1, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [hO, mulVec, dotProduct, Pi.single_apply] at this
    · ext ⟨k, l⟩
      fin_cases k <;> fin_cases l <;> simp [hO, vecMul, dotProduct]
  have hpbh : ∀ μ : ℂ,
      (fromRows (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 2 ↔ μ ≠ 1 := by
    intro μ
    rw [rank_fromRows_eq, rank_pbh_iff]
    simp only [toℂ_transpose, vecMul_transpose]
    constructor
    · intro H hμ
      have := H ![1, 1]
        (by ext j; fin_cases j <;> norm_num [A, toℂ, mulVec, dotProduct, Fin.sum_univ_two, hμ])
        (by ext j; fin_cases j; simp [C, toℂ, mulVec, dotProduct, Fin.sum_univ_two])
      simpa using congrFun this 0
    · intro hμ η hA hC
      have h0 := congrFun hA 0
      have hc0 := congrFun hC 0
      simp [A, C, toℂ, mulVec, dotProduct, Fin.sum_univ_two] at h0 hc0
      have h' : (μ - 1) * η 0 = 0 := by linear_combination -h0 + hc0
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd (sub_eq_zero.1 h) hμ
      · ext j
        fin_cases j
        · simpa using h
        · simp only [Fin.mk_one, Pi.zero_apply]
          linear_combination hc0 + h
  refine ⟨hc, (stabilizable_spec A B).2.2 hc, ?_, fun P hP => ?_⟩
  · rw [(pbh_detectable A C).1]
    intro H
    exact (hpbh 1).1 (H 1 (by norm_num)) rfl
  · ext μ
    rw [← ((obsv_modes A C 1 hk one_pos (by norm_num) P hP).2.1 μ), Set.mem_singleton_iff]
    have h1 := hpbh μ
    have h2 : (fromRows (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank ≤ 2 :=
      (rank_le_card_width _).trans_eq (Fintype.card_fin 2)
    constructor
    · intro h
      by_contra hne
      have := h1.2 hne
      omega
    · intro h
      have := mt h1.1 (not_not.2 h)
      omega

set_option linter.flexible false in
/-- `l15:ex:stab` (part: d) The four-state system of `l15:ex:kalman` is neither stabilizable nor
detectable: the mode `+1` of `A₄₄` is both uncontrollable and unobservable; no state feedback
and no output injection stabilizes it.
DECISION: "no feedback of any kind, from the state or from the output" is: `A + BK` is not
Hurwitz for any `K` (static output feedback `K = FC` included) and `A - LC` is not Hurwitz for
any `L`; dynamic feedback is not formalized (remark). -/
theorem stab_example_d :
    let A : Matrix (Fin 4) (Fin 4) ℝ := !![-1, 0, 2, 2; 1, -2, 0, 0; 0, 0, -3, 0; 0, 0, 1, 1]
    let B : Matrix (Fin 4) (Fin 1) ℝ := !![1; 0; 0; 0]
    let C : Matrix (Fin 1) (Fin 4) ℝ := !![1, 0, 1, -1]
    ¬ IsStabilizable A B ∧ ¬ IsDetectable A C ∧
    (∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsKalmanBasis A B C P →
      blk (kalIdx A B C 3) (kalIdx A B C 3) (P⁻¹ * A * P) = Matrix.of fun _ _ => 1) ∧
    (∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsCtrbBasis A B P →
      (1 : ℂ) ∈ spectrum ℂ (toℂ (blk (idxSet 2 4) (idxSet 2 4) (P⁻¹ * A * P)))) ∧
    (∀ P : Matrix (Fin 4) (Fin 4) ℝ, IsObsvBasis A C P →
      (1 : ℂ) ∈ spectrum ℂ (toℂ (blk (idxSet 2 4) (idxSet 2 4) (P⁻¹ * A * P)))) ∧
    (∀ K : Matrix (Fin 1) (Fin 4) ℝ, ¬ IsHurwitz (A + B * K)) ∧
    (∀ L : Matrix (Fin 4) (Fin 1) ℝ, ¬ IsHurwitz (A - L * C)) := by
  intro A B C
  obtain ⟨-, -, hr𝒞, -, -, hr𝒪, -, -, -, hZ1, -, hZ3, -, -, -, hI, -⟩ := fourState_example
  have hI' : ∀ r, kalIdx A B C r = {r} := hI
  have hZ1' : kalZ A B C 1 = Submodule.span ℝ {![0, 1, 0, 0]} := hZ1
  have hZ3' : kalZ A B C 3 = Submodule.span ℝ {![1, 0, 0, 1]} := hZ3
  have hk𝒞 : Module.finrank ℝ (reachSub A B) = 2 := hr𝒞
  have hk𝒪 : (obsMatrix A C).rank = 2 := hr𝒪
  have hηl : (![0, 0, 1, 4] : Fin 4 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 2
  have hηr : (![3, 1, 0, 3] : Fin 4 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 1
  have hlA : (![0, 0, 1, 4] : Fin 4 → ℂ) ᵥ* toℂ A = (1 : ℂ) • ![0, 0, 1, 4] := by
    ext j
    fin_cases j <;> simp [A, toℂ, vecMul, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
    norm_num
  have hlB : (![0, 0, 1, 4] : Fin 4 → ℂ) ᵥ* toℂ B = 0 := by
    ext j
    fin_cases j
    simp [B, toℂ, vecMul, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  have hrA : toℂ A *ᵥ (![3, 1, 0, 3] : Fin 4 → ℂ) = (1 : ℂ) • ![3, 1, 0, 3] := by
    ext j
    fin_cases j <;> simp [A, toℂ, mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val] <;>
      norm_num
  have hrC : toℂ C *ᵥ (![3, 1, 0, 3] : Fin 4 → ℂ) = 0 := by
    ext j
    fin_cases j
    simp [C, toℂ, mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
  have hrk1 : (fromCols ((1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) (toℂ B)).rank < 4 := by
    have h1 : (fromCols ((1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) (toℂ B)).rank ≠ 4 :=
      fun h => hηl ((rank_pbh_iff A B 1).1 h _ hlA hlB)
    have h2 := (rank_le_card_height
      (fromCols ((1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) (toℂ B))).trans_eq
      (Fintype.card_fin 4)
    omega
  have hrk2 : (fromRows ((1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) (toℂ C)).rank < 4 := by
    have h1 : (fromRows ((1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) (toℂ C)).rank ≠ 4 := by
      intro h
      rw [rank_fromRows_eq, rank_pbh_iff] at h
      refine hηr (h _ ?_ ?_)
      · rw [toℂ_transpose, vecMul_transpose, hrA]
      · rw [toℂ_transpose, vecMul_transpose, hrC]
    have h2 := (rank_le_card_width
      (fromRows ((1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - toℂ A) (toℂ C))).trans_eq
      (Fintype.card_fin 4)
    omega
  refine ⟨?_, ?_, fun P hP => ?_, fun P hP => ?_, fun P hP => ?_, fun K hK => ?_, fun L hL => ?_⟩
  · rw [(pbh_stabilizable A B).2]
    intro H
    exact H ⟨_, 1, hηl, hlA, by norm_num, hlB⟩
  · rw [(pbh_detectable A C).2]
    intro H
    exact H ⟨_, 1, hηr, hrA, by norm_num, hrC⟩
  · obtain ⟨hdet, hcol⟩ := hP
    have h3 := hcol 3 3 (by rw [hI']; simp)
    have h1 := hcol 1 1 (by rw [hI']; simp)
    rw [hZ3', Submodule.mem_span_singleton] at h3
    rw [hZ1', Submodule.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h3
    obtain ⟨d, hd⟩ := h1
    have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hdet
    have hd0 : d ≠ 0 := by
      rintro rfl
      have h11 : (P⁻¹ * P) 1 1 = 1 := by rw [hPP]; simp
      rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by
        rw [show P k 1 = 0 from by simpa using (congrFun hd k).symm, mul_zero])] at h11
      exact zero_ne_one h11
    have hAp : A *ᵥ (fun i => P i 3) = (fun i => P i 3) + (c / d) • (fun i => P i 1) := by
      rw [← hc, ← hd]
      ext i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val]
      · ring
      · field_simp
    have key : (P⁻¹ * A * P) 3 3 = 1 := by
      rw [mul_mul_apply_eq_mulVec_mulVec_col, hAp, mulVec_add, mulVec_smul]
      change (P⁻¹ * P) 3 3 + (c / d) * (P⁻¹ * P) 3 1 = 1
      rw [hPP]
      simp
    have he : ∀ a, (kalIdx A B C 3).orderEmbOfFin rfl a = 3 := by
      intro a
      have := Finset.orderEmbOfFin_mem (kalIdx A B C 3) rfl a
      have hmem : ∀ x : Fin 4, x ∈ kalIdx A B C 3 → x = 3 := by
        intro x hx
        rw [hI'] at hx
        simpa using hx
      exact hmem _ this
    ext a b
    simp only [blk, submatrix_apply, of_apply, he]
    exact key
  · exact ((ctrb_modes A B 2 hk𝒞 (by norm_num) (by norm_num) P hP).2.1 1).1 hrk1
  · exact ((obsv_modes A C 2 hk𝒪 (by norm_num) (by norm_num) P hP).2.1 1).1 hrk2
  · have hsum : toℂ (A + B * K) = toℂ A + toℂ B * toℂ K := by
      rw [← toℂ_mul]
      ext i j
      simp [toℂ]
    have hmem : (1 : ℂ) ∈ spectrum ℂ (toℂ (A + B * K)) := by
      apply mem_spectrum_of_left_eigvec hηl
      rw [hsum, vecMul_add, ← vecMul_vecMul, hlB, zero_vecMul, add_zero, hlA]
    have := hK 1 hmem
    norm_num at this
  · have hsub : toℂ (A - L * C) = toℂ A - toℂ L * toℂ C := by
      rw [← toℂ_mul]
      ext i j
      simp [toℂ]
    have hmem : (1 : ℂ) ∈ spectrum ℂ (toℂ (A - L * C)) := by
      rw [← spectrum_toℂ_transpose]
      apply mem_spectrum_of_left_eigvec hηr
      rw [toℂ_transpose, vecMul_transpose, hsub, sub_mulVec, ← mulVec_mulVec, hrC, mulVec_zero,
        sub_zero, hrA]
    have := hL 1 hmem
    norm_num at this

/-! ### Discrete time -/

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
      (∃ N : ℕ, ObservableIn (blk (I 0) (I 0) (P⁻¹ * A * P)) (colsOf (I 0) (C * P)) N)) :=
  LinearSystems.dt_verbatim A B C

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
      C *ᵥ dtState A B 0 u t = C₁ *ᵥ dtState A₁₁ B₁ 0 u t :=
  LinearSystems.dt_io A B C P hP

/-- `l15:thm:dt` (part: iii) Discrete-time stabilizability (every uncontrollable mode has
`|λ| < 1`) holds iff `rank [λI - A, B] = n` for every `λ ∈ ℂ` with `|λ| ≥ 1`; detectability
iff `rank [λI - A; C] = n` for every such `λ` (`IsStabilizableDT`, `IsDetectableDT`). -/
theorem dt_pbh (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsStabilizableDT A B ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n) ∧
    (IsDetectableDT A C ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) :=
  LinearSystems.dt_pbh A B C

set_option linter.flexible false in
/-- `l15:ex:dt` (part: a) The forward-Euler cart with the input on the position,
`A = [1, 1; 0, 1]`, `B = (1, 0)ᵀ`: `AB = B`, `𝒞 = [1, 1; 0, 0]`, `ℛ(𝒞) = span{e₁}`, `P = I`
gives the decomposition with `A₁₁ = A₁₂ = A₂₂ = B₁ = 1`; the uncontrollable mode is `λ = 1`,
not stabilizable; the velocity `x₂(t) = x₂(0)` whatever the input. -/
theorem dt_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    A * B = B ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, 1; 0, 0] ∧
    reachSub A B = Submodule.span ℝ {![1, 0]} ∧
    IsCtrbBasis A B 1 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * A * 1 = A ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * B = B ∧
    A 0 0 = 1 ∧ A 0 1 = 1 ∧ A 1 1 = 1 ∧ B 0 0 = 1 ∧
    (∀ P : Matrix (Fin 2) (Fin 2) ℝ, IsCtrbBasis A B P →
      spectrum ℂ (toℂ (blk (idxSet 1 2) (idxSet 1 2) (P⁻¹ * A * P))) = {1}) ∧
    ¬ IsStabilizableDT A B ∧
    ∀ (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ) (t : ℕ), dtState A B x₀ u t 1 = x₀ 1 := by
  intro A B
  have hC : ctrbMatrix A B = Matrix.of fun i _ => if i = 0 then 1 else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hspan : reachSub A B = Submodule.span ℝ {![1, 0]} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(ctrbMatrix A B *ᵥ v) 0, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single (0, 0) 1, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Pi.single_apply]
  have hk : Module.finrank ℝ (reachSub A B) = 1 := by
    rw [hspan, finrank_span_singleton]
    intro h
    simpa using congrFun h 0
  have hb : IsCtrbBasis A B 1 := by
    refine ⟨by simp, fun j hj => ?_⟩
    rw [hk] at hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rw [hspan]
    convert Submodule.mem_span_singleton_self (R := ℝ) (![1, 0] : Fin 2 → ℝ) using 1
    ext i
    fin_cases i <;> simp [Matrix.one_apply]
  have hpbh : ∀ μ : ℂ,
      (fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank = 2 ↔ μ ≠ 1 := by
    intro μ
    rw [rank_pbh_iff]
    constructor
    · intro H hμ
      have := H ![0, 1]
        (by ext j; fin_cases j <;> simp [A, vecMul, dotProduct, toℂ, Fin.sum_univ_two, hμ])
        (by ext j; fin_cases j; simp [B, vecMul, dotProduct, toℂ, Fin.sum_univ_two])
      simpa using congrFun this 1
    · intro hμ η hA hB
      have h1 := congrFun hA 1
      have hb0 := congrFun hB 0
      simp [A, B, vecMul, dotProduct, toℂ, Fin.sum_univ_two] at h1 hb0
      rw [hb0, zero_add] at h1
      have h1' : (μ - 1) * η 1 = 0 := by linear_combination -h1
      rcases mul_eq_zero.1 h1' with h | h
      · exact absurd (sub_eq_zero.1 h) hμ
      · ext j
        fin_cases j
        · simpa using hb0
        · simpa using h
  have hspec : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, IsCtrbBasis A B P →
      spectrum ℂ (toℂ (blk (idxSet 1 2) (idxSet 1 2) (P⁻¹ * A * P))) = {1} := by
    intro P hP
    ext μ
    rw [← ((ctrb_modes A B 1 hk one_pos (by norm_num) P hP).2.1 μ), Set.mem_singleton_iff]
    have h1 := hpbh μ
    have h2 : (fromCols (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank ≤ 2 :=
      (rank_le_card_height _).trans_eq (Fintype.card_fin 2)
    constructor
    · intro h
      by_contra hne
      have := h1.2 hne
      omega
    · intro h
      have := mt h1.1 (not_not.2 h)
      omega
  refine ⟨?_, ?_, hspan, hb, by simp, by simp, by simp [A], by simp [A], by simp [A], by simp [B],
    hspec, fun H => ?_, fun x₀ u t => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hC]
  · have hmem : (1 : ℂ) ∈ spectrum ℂ (toℂ (blk (idxSet (Module.finrank ℝ (reachSub A B)) 2)
        (idxSet (Module.finrank ℝ (reachSub A B)) 2) (1⁻¹ * A * 1))) := by
      rw [hk, hspec 1 hb]
      rfl
    have := H 1 hb 1 hmem
    norm_num at this
  · induction t with
    | zero => rfl
    | succ t ih => simp [dtState, A, B, dotProduct, Fin.sum_univ_two, ih]

set_option linter.flexible false in
/-- `l15:ex:dt` (part: b) `A = [2, 1, 0; 0, 0, 1; 0, 0, 0]`, `B = e₁`: `AB = 2B`,
`ℛ(𝒞) = span{e₁}`, `P = I`: `A₁₁ = 2`, `B₁ = 1`, `A₂₂ = [0, 1; 0, 0]` (nilpotent, both modes
`0`); stabilizable; at `λ = 2` the PBH matrix is as displayed, of rank `3`; the rank is `3` for
every `λ ≠ 0` and drops only at `λ = 0`; whatever the input, `x₂(t) = x₃(t) = 0` for `t ≥ 2`. -/
theorem dt_example_b :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 0, 1; 0, 0, 0]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 0; 0]
    A * B = 2 • B ∧
    reachSub A B = Submodule.span ℝ {![1, 0, 0]} ∧
    IsCtrbBasis A B 1 ∧
    A 0 0 = 2 ∧ B 0 0 = 1 ∧
    A.submatrix (fun i : Fin 2 => i.succ) (fun j : Fin 2 => j.succ) = !![0, 1; 0, 0] ∧
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 0 ∧
    spectrum ℂ (toℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = {0} ∧
    IsStabilizableDT A B ∧
    (fromCols ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) B).submatrix id
      finSumFinEquiv.symm = !![0, -1, 0, 1; 0, 2, -1, 0; 0, 0, 2, 0] ∧
    (fromCols ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 3 ∧
    (∀ μ : ℂ, μ ≠ 0 →
      (fromCols (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 3) ∧
    (fromCols ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank < 3 ∧
    ∀ (x₀ : Fin 3 → ℝ) (u : ℕ → Fin 1 → ℝ) (t : ℕ), 2 ≤ t →
      dtState A B x₀ u t 1 = 0 ∧ dtState A B x₀ u t 2 = 0 := by
  intro A B
  have hC : ctrbMatrix A B = Matrix.of fun i p => if i = 0 then (2 : ℝ) ^ (p.1 : ℕ) else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_three, sq, Matrix.cons_val]
  have hspan : reachSub A B = Submodule.span ℝ {![1, 0, 0]} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨(ctrbMatrix A B *ᵥ v) 0, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single (0, 0) 1, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Pi.single_apply]
  have hk : Module.finrank ℝ (reachSub A B) = 1 := by
    rw [hspan, finrank_span_singleton]
    intro h
    simpa using congrFun h 0
  have hb : IsCtrbBasis A B 1 := by
    refine ⟨by simp, fun j hj => ?_⟩
    rw [hk] at hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rw [hspan]
    convert Submodule.mem_span_singleton_self (R := ℝ) (![1, 0, 0] : Fin 3 → ℝ) using 1
    ext i
    fin_cases i <;> simp [Matrix.one_apply]
  have hne0 : ∀ μ : ℂ, μ ≠ 0 →
      (fromCols (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank = 3 := by
    intro μ hμ
    rw [rank_pbh_iff]
    intro η hA hB
    have h1 := congrFun hA 1
    have h2 := congrFun hA 2
    have hb0 := congrFun hB 0
    simp [A, B, vecMul, dotProduct, toℂ, Fin.sum_univ_three] at h1 h2 hb0
    rw [hb0] at h1
    have e1 : η 1 = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact absurd h hμ
      · exact h
    rw [e1] at h2
    have e2 : η 2 = 0 := by
      rcases mul_eq_zero.1 h2.symm with h | h
      · exact absurd h hμ
      · exact h
    ext j
    fin_cases j
    · simpa using hb0
    · simpa using e1
    · simpa using e2
  have f0 : (finSumFinEquiv.symm (0 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inl 0 := rfl
  have f1 : (finSumFinEquiv.symm (1 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inl 1 := rfl
  have f2 : (finSumFinEquiv.symm (2 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inl 2 := rfl
  have f3 : (finSumFinEquiv.symm (3 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inr 0 := rfl
  refine ⟨?_, hspan, hb, by simp [A], by simp [B], ?_, ?_, ?_, ?_, ?_, hne0 2 (by norm_num),
    hne0, ?_, fun x₀ u t ht => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext μ
    rw [mem_spectrum_fin_two]
    simp [toℂ]
  · rw [(dt_pbh A B (0 : Matrix (Fin 1) (Fin 3) ℝ)).1]
    intro μ hμ
    refine hne0 μ fun h => ?_
    rw [h, norm_zero] at hμ
    norm_num at hμ
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, f0, f1, f2, f3, Matrix.cons_val]
  · have h1 : (fromCols ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B)).rank ≠ 3 := by
      intro h
      have := (rank_pbh_iff A B 0).1 h ![0, 0, 1]
        (by ext j; fin_cases j <;> simp [A, vecMul, dotProduct, toℂ, Fin.sum_univ_three])
        (by ext j; fin_cases j; simp [B, vecMul, dotProduct, toℂ, Fin.sum_univ_three])
      simpa using congrFun this 2
    have h2 := (rank_le_card_height
      (fromCols ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A) (toℂ B))).trans_eq
      (Fintype.card_fin 3)
    omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
    simp [dtState, A, B, dotProduct, Fin.sum_univ_three]

end LinearSystemsBook.Ch15

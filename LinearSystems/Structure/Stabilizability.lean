/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Spectrum
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability
import LinearSystems.Structure.Kalman

/-!
# Stabilizability and detectability

Stabilizability and detectability, and their eigenvalue (PBH) tests.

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

/-- Dictionary entry `isStabilizable` (book l15:def:stabilizable): `(A, B)` is stabilizable: in
the
controllability decomposition `P⁻¹AP` of l15:thm:ctrb, the block `A₂₂` (rows and columns
`k, …, n-1`, `k = dim ℛ(𝒞)`) is Hurwitz.
DECISION: for EVERY admissible basis `P` (l15:cor:ctrbmodes makes the choice irrelevant).
For `k = n` the block is empty (Hurwitz); for `k = 0` it is all of `P⁻¹AP` (the book's
"when `B = 0`, `A₂₂ = A`"). -/
def IsStabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
    IsHurwitz (blk (idxSet (Module.finrank ℝ (reachSub A B)) n)
      (idxSet (Module.finrank ℝ (reachSub A B)) n) (P⁻¹ * A * P))

/-- Dictionary entry `isDetectable` (book l15:def:detectable): `(A, C)` is detectable: in the
observability decomposition `P⁻¹AP` of l15:thm:obsv, the block `A₂₂` (rows and columns
`k, …, n-1`, `k = rank 𝒪`) is Hurwitz. DECISION: for EVERY admissible basis `P`. -/
def IsDetectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
    IsHurwitz (blk (idxSet (obsMatrix A C).rank n) (idxSet (obsMatrix A C).rank n)
      (P⁻¹ * A * P))

/-- Dictionary entry `isStabilizableDT` (book l15:thm:dt (iii)): discrete-time stabilizability:
every
eigenvalue of the uncontrollable block `A₂₂` satisfies `|λ| < 1`. DECISION: every admissible
`P`, as `IsStabilizable`. -/
def IsStabilizableDT (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
    ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (Module.finrank ℝ (reachSub A B)) n)
      (idxSet (Module.finrank ℝ (reachSub A B)) n) (P⁻¹ * A * P))), ‖μ‖ < 1

/-- Dictionary entry `isDetectableDT` (book l15:thm:dt (iii)): discrete-time detectability:
every
eigenvalue of the unobservable block `A₂₂` satisfies `|λ| < 1`. DECISION: every admissible
`P`. -/
def IsDetectableDT (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) : Prop :=
  ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
    ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (obsMatrix A C).rank n) (idxSet (obsMatrix A C).rank n)
      (P⁻¹ * A * P))), ‖μ‖ < 1

/-- Helper (no book label, l15:def:stabilizable): when `ℛ(𝒞) = 0`, a property of every
uncontrollable block `A₂₂` is that property of the spectrum of `A`. -/
lemma uncontrollable_block_spectrum_of_reachSub_trivial (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix
    (Fin n) (Fin m) ℝ)
    (h : Module.finrank ℝ (reachSub A B) = 0) (Q : ℂ → Prop) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (Module.finrank ℝ (reachSub A B)) n)
        (idxSet (Module.finrank ℝ (reachSub A B)) n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ μ ∈ spectrum ℂ (toℂ A), Q μ := by
  have h1 : IsCtrbBasis A B 1 := ⟨by simp, fun j hj => by rw [h] at hj; omega⟩
  rw [h]
  constructor
  · intro H μ hμ
    apply H 1 h1
    rw [spectrum_toℂ_blk_univ, spectrum_toℂ_conj A 1 (by simp)]
    exact hμ
  · intro H P hP μ hμ
    rw [spectrum_toℂ_blk_univ, spectrum_toℂ_conj A P hP.1] at hμ
    exact H μ hμ

/-- Helper (no book label, l15:def:detectable): if `rank 𝒪 = 0` then `C = 0`. -/
lemma eq_zero_of_rank_obsMatrix_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ)
    (h : (obsMatrix A C).rank = 0) : C = 0 := by
  ext l j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hmem : obsMatrix A C *ᵥ Pi.single j 1 ∈ LinearMap.range (obsMatrix A C).mulVecLin :=
    ⟨Pi.single j 1, rfl⟩
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h
  rw [h] at hmem
  have := congrFun ((Submodule.mem_bot ℝ).mp hmem) (⟨0, hn⟩, l)
  simpa [obsMatrix, Function.swap] using this

/-- Helper (no book label, l15:def:detectable): when `rank 𝒪 = 0`, a property of every
unobservable block `A₂₂` is that property of the spectrum of `A`. -/
lemma unobservable_block_spectrum_of_obsMatrix_rank_zero (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix
    (Fin p) (Fin n) ℝ)
    (h : (obsMatrix A C).rank = 0) (Q : ℂ → Prop) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (obsMatrix A C).rank n)
        (idxSet (obsMatrix A C).rank n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ μ ∈ spectrum ℂ (toℂ A), Q μ := by
  have hO : obsMatrix A C = 0 := by
    rw [eq_zero_of_rank_obsMatrix_eq_zero A C h]
    ext q j
    simp [obsMatrix]
  have h1 : IsObsvBasis A C 1 := ⟨by simp, fun j _ => by
    rw [unobsSub, LinearMap.mem_ker, mulVecLin_apply, hO, zero_mulVec]⟩
  rw [h]
  constructor
  · intro H μ hμ
    apply H 1 h1
    rw [spectrum_toℂ_blk_univ, spectrum_toℂ_conj A 1 (by simp)]
    exact hμ
  · intro H P hP μ hμ
    rw [spectrum_toℂ_blk_univ, spectrum_toℂ_conj A P hP.1] at hμ
    exact H μ hμ

/-- Helper (no book label, l15:thm:ctrb): every subspace `W` of `ℝⁿ` has a basis of `ℝⁿ` whose
first `dim W` vectors lie in `W` (a basis of `W` completed by a basis of a complement). -/
lemma exists_isUnit_det_first_cols_mem (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧
      ∀ j : Fin n, (j : ℕ) < Module.finrank ℝ W → (fun i => P i j) ∈ W := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hd : Module.finrank ℝ W + Module.finrank ℝ W' = n := by
    rw [Submodule.finrank_add_eq_of_isCompl hW', Module.finrank_fin_fun]
  let b := ((Module.finBasis ℝ W).prod (Module.finBasis ℝ W')).map
    (Submodule.prodEquivOfIsCompl W W' hW')
  let e : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ W') ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hd)
  let b' := b.reindex e
  refine ⟨(Pi.basisFun ℝ (Fin n)).toMatrix b', ?_, ?_⟩
  · have := (Pi.basisFun ℝ (Fin n)).invertibleToMatrix b'
    exact isUnit_det_of_invertible _
  · intro j hj
    have hj' : e.symm j = Sum.inl ⟨j, hj⟩ := by
      apply e.injective
      ext
      simp [e]
    have : (fun i => (Pi.basisFun ℝ (Fin n)).toMatrix b' i j) = b' j := by
      ext i
      simp [Module.Basis.toMatrix_apply]
    rw [this]
    simp [b', hj', b]

/-- Helper (no book label, l15:thm:ctrb): a basis as in the controllability decomposition
exists. -/
lemma exists_isCtrbBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∃ P, IsCtrbBasis A B P :=
  exists_isUnit_det_first_cols_mem (reachSub A B)

/-- Helper (no book label, l15:def:stabilizable): if `ℛ(𝒞) = 0` then `B = 0`. -/
lemma eq_zero_of_finrank_reachSub_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (h : Module.finrank ℝ (reachSub A B) = 0) : B = 0 := by
  ext i j
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hmem : (fun i => B i j) ∈ reachSub A B :=
    ⟨Pi.single (⟨0, hn⟩, j) 1, by ext i; simp [ctrbMatrix, Function.swap]⟩
  rw [Submodule.finrank_eq_zero.mp h] at hmem
  exact congrFun ((Submodule.mem_bot ℝ).mp hmem) i

/-- Helper (no book label, l15:thm:pbhstab): a complex eigenvalue has a left eigenvector. -/
lemma exists_left_eigenvector_of_mem_spectrum {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ M) : ∃ η : Fin n → ℂ, η ≠ 0 ∧ η ᵥ* M = μ • η := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_vecMul_eq_zero_iff] at h
  obtain ⟨η, hη, h0⟩ := h
  refine ⟨η, hη, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h0
  exact h0.symm

/-- Helper (no book label, l15:thm:pbhstab): with `B = 0` the PBH rank is full iff `s` is not
an eigenvalue. -/
lemma rank_fromCols_zero_eq_iff_not_mem_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A)
      (toℂ (0 : Matrix (Fin n) (Fin m) ℝ))).rank = n ↔ s ∉ spectrum ℂ (toℂ A) := by
  rw [rank_pbh_iff]
  constructor
  · intro H hs
    obtain ⟨η, hη, hηA⟩ := exists_left_eigenvector_of_mem_spectrum hs
    exact hη (H η hηA (by simp [toℂ]))
  · intro hs η hηA _
    by_contra hη
    exact hs (mem_spectrum_of_left_eigvec hη hηA)

/-- Helper (no book label, l15:thm:pbhstab): the uncontrollable modes lie in a region iff the
PBH rank is full outside it. The hypothesis `hmodes` is `l15:cor:ctrbmodes` (ii). -/
lemma uncontrollable_modes_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m)
    ℝ)
    (Q : ℂ → Prop)
    (hmodes : ∀ k : ℕ, Module.finrank ℝ (reachSub A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank < n ↔
          s ∈ spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)))) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (Module.finrank ℝ (reachSub A B)) n)
        (idxSet (Module.finrank ℝ (reachSub A B)) n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ s : ℂ, ¬ Q s →
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n := by
  have hle : Module.finrank ℝ (reachSub A B) ≤ n :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  have hrk : ∀ s : ℂ,
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank ≤ n :=
    fun s => (rank_le_card_height _).trans_eq (Fintype.card_fin n)
  rcases eq_or_lt_of_le hle with hn | hlt
  · have hc : ControllableOn A B 1 := (controllableOn_iff_rank_ctrb A B one_pos).2 hn
    constructor
    · intro _ s _
      exact (pbh_rank_all A B 1 one_pos).1 hc s
    · intro _ P _ μ hμ
      rw [spectrum_toℂ_blk_eq_empty _ _ hn.ge] at hμ
      exact absurd hμ (Set.notMem_empty μ)
  · rcases Nat.eq_zero_or_pos (Module.finrank ℝ (reachSub A B)) with h0 | hpos
    · rw [uncontrollable_block_spectrum_of_reachSub_trivial A B h0 Q,
        eq_zero_of_finrank_reachSub_eq_zero A B h0]
      simp only [rank_fromCols_zero_eq_iff_not_mem_spectrum]
      constructor
      · intro H s hQ hs
        exact hQ (H s hs)
      · intro H μ hμ
        by_contra hQ
        exact H μ hQ hμ
    · obtain ⟨P0, hP0⟩ := exists_isCtrbBasis A B
      have hm := hmodes _ rfl hpos hlt
      constructor
      · intro H s hQ
        by_contra hne
        exact hQ (H P0 hP0 s ((hm P0 hP0 s).1 (lt_of_le_of_ne (hrk s) hne)))
      · intro H P hP μ hμ
        by_contra hQ
        have h1 := H μ hQ
        have h2 := (hm P hP μ).2 hμ
        omega

/-- Helper (no book label, l15:thm:obsv): every subspace `W` of `ℝⁿ` has a basis of `ℝⁿ` whose
last `dim W` vectors lie in `W`. -/
lemma exists_isUnit_det_last_cols_mem (W : Submodule ℝ (Fin n → ℝ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧
      ∀ j : Fin n, n - Module.finrank ℝ W ≤ (j : ℕ) → (fun i => P i j) ∈ W := by
  obtain ⟨P, hP, hcol⟩ := exists_isUnit_det_first_cols_mem W
  have hle : Module.finrank ℝ W ≤ n :=
    (Submodule.finrank_le W).trans_eq (Module.finrank_fin_fun ℝ)
  refine ⟨P.submatrix id Fin.revPerm, ?_, fun j hj => ?_⟩
  · rw [Matrix.det_permute']
    refine IsUnit.mul ?_ hP
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
      simp [h]
  · have := hcol (Fin.rev j) (by rw [Fin.val_rev]; have := j.2; omega)
    simpa using this

/-- Helper (no book label, l15:thm:obsv): `dim 𝓝(𝒪) = n - rank 𝒪`. -/
lemma finrank_unobsSub_add_rank_obsMatrix (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n)
    ℝ) :
    Module.finrank ℝ (unobsSub A C) + (obsMatrix A C).rank = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  rw [unobsSub, Matrix.rank]
  omega

/-- Helper (no book label, l15:thm:obsv): a basis as in the observability decomposition
exists. -/
lemma exists_isObsvBasis (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∃ P, IsObsvBasis A C P := by
  obtain ⟨P, hP, h⟩ := exists_isUnit_det_last_cols_mem (unobsSub A C)
  have := finrank_unobsSub_add_rank_obsMatrix A C
  exact ⟨P, hP, fun j hj => h j (by omega)⟩

/-- Helper (no book label, l15:thm:pbhstab): with `C = 0` the PBH rank is full iff `s` is not
an eigenvalue. -/
lemma rank_fromRows_zero_eq_iff_not_mem_spectrum (A : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A)
      (toℂ (0 : Matrix (Fin p) (Fin n) ℝ))).rank = n ↔ s ∉ spectrum ℂ (toℂ A) := by
  rw [rank_fromRows_eq, transpose_zero, rank_fromCols_zero_eq_iff_not_mem_spectrum,
      spectrum_toℂ_transpose]

/-- Helper (no book label, l15:thm:pbhstab): the unobservable modes lie in a region iff the
PBH rank is full outside it. The hypothesis `hmodes` is `l15:cor:obsvmodes` (ii). -/
lemma unobservable_modes_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (Q : ℂ → Prop)
    (hmodes : ∀ k : ℕ, (obsMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n ↔
          s ∈ spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P)))) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      ∀ μ ∈ spectrum ℂ (toℂ (blk (idxSet (obsMatrix A C).rank n)
        (idxSet (obsMatrix A C).rank n) (P⁻¹ * A * P))), Q μ) ↔
      ∀ s : ℂ, ¬ Q s →
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n := by
  have hle : (obsMatrix A C).rank ≤ n :=
    (rank_le_card_width _).trans_eq (Fintype.card_fin n)
  have hrk : ∀ s : ℂ,
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank ≤ n :=
    fun s => (rank_le_card_width _).trans_eq (Fintype.card_fin n)
  rcases eq_or_lt_of_le hle with hn | hlt
  · have hc : ObservableOn A C 1 := (observableOn_iff_rank A C one_pos).2 hn
    constructor
    · intro _ s _
      exact (pbh_rank_obs A C 1 one_pos).1.1 hc s
    · intro _ P _ μ hμ
      rw [spectrum_toℂ_blk_eq_empty _ _ hn.ge] at hμ
      exact absurd hμ (Set.notMem_empty μ)
  · rcases Nat.eq_zero_or_pos (obsMatrix A C).rank with h0 | hpos
    · rw [unobservable_block_spectrum_of_obsMatrix_rank_zero A C h0 Q,
        eq_zero_of_rank_obsMatrix_eq_zero A C h0]
      simp only [rank_fromRows_zero_eq_iff_not_mem_spectrum]
      constructor
      · intro H s hQ hs
        exact hQ (H s hs)
      · intro H μ hμ
        by_contra hQ
        exact H μ hQ hμ
    · obtain ⟨P0, hP0⟩ := exists_isObsvBasis A C
      have hm := hmodes _ rfl hpos hlt
      constructor
      · intro H s hQ
        by_contra hne
        exact hQ (H P0 hP0 s ((hm P0 hP0 s).1 (lt_of_le_of_ne (hrk s) hne)))
      · intro H P hP μ hμ
        by_contra hQ
        have h1 := H μ hQ
        have h2 := (hm P hP μ).2 hμ
        omega

/-- `l15:def:stabilizable` `(A, B)` is stabilizable iff, in every controllability
decomposition, `A₂₂` is Hurwitz (`IsStabilizable`, unfolded); when `B = 0` this says
`A` is Hurwitz; a controllable pair is stabilizable. -/
theorem stabilizable_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      IsHurwitz (blk (idxSet (Module.finrank ℝ (reachSub A B)) n)
        (idxSet (Module.finrank ℝ (reachSub A B)) n) (P⁻¹ * A * P))) ∧
    (B = 0 → (IsStabilizable A B ↔ IsHurwitz A)) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) → IsStabilizable A B) := by
  refine ⟨Iff.rfl, fun hB => ?_, fun hc => ?_⟩
  · subst hB
    have h0 : Module.finrank ℝ (reachSub A (0 : Matrix (Fin n) (Fin m) ℝ)) = 0 := by
      have : ctrbMatrix A (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
        ext i q
        simp [ctrbMatrix]
      rw [reachSub, this]
      simp
    exact uncontrollable_block_spectrum_of_reachSub_trivial A 0 h0 (fun μ => μ.re < 0)
  · intro P _ μ hμ
    have hn : Module.finrank ℝ (reachSub A B) = n :=
      (controllableOn_iff_rank_ctrb A B one_pos).1 (hc 1 one_pos)
    rw [spectrum_toℂ_blk_eq_empty _ _ hn.ge] at hμ
    exact absurd hμ (Set.notMem_empty μ)

/-- `l15:def:detectable` `(A, C)` is detectable iff, in every observability decomposition,
`A₂₂` is Hurwitz (`IsDetectable`, unfolded); when `C = 0` this says `A` is Hurwitz; an
observable pair is detectable. -/
theorem detectable_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsDetectable A C ↔ ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      IsHurwitz (blk (idxSet (obsMatrix A C).rank n) (idxSet (obsMatrix A C).rank n)
        (P⁻¹ * A * P))) ∧
    (C = 0 → (IsDetectable A C ↔ IsHurwitz A)) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) → IsDetectable A C) := by
  refine ⟨Iff.rfl, fun hC => ?_, fun hc => ?_⟩
  · subst hC
    have h0 : (obsMatrix A (0 : Matrix (Fin p) (Fin n) ℝ)).rank = 0 := by
      have : obsMatrix A (0 : Matrix (Fin p) (Fin n) ℝ) = 0 := by
        ext q j
        simp [obsMatrix]
      rw [this, Matrix.rank_zero]
    exact unobservable_block_spectrum_of_obsMatrix_rank_zero A 0 h0 (fun μ => μ.re < 0)
  · intro P _ μ hμ
    have hn : (obsMatrix A C).rank = n := (observableOn_iff_rank A C one_pos).1 (hc 1 one_pos)
    rw [spectrum_toℂ_blk_eq_empty _ _ hn.ge] at hμ
    exact absurd hμ (Set.notMem_empty μ)

/-- `l15:thm:pbhstab` (part: i) `(A, B)` is stabilizable iff `rank [sI - A, B] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no left eigenvector `ηᵀA = ληᵀ` with `Re λ ≥ 0` has `ηᵀB = 0`. -/
theorem pbh_stabilizable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n) ∧
    (IsStabilizable A B ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ η ᵥ* toℂ A = μ • η ∧ 0 ≤ μ.re ∧ η ᵥ* toℂ B = 0) := by
  have hmodes : ∀ k : ℕ, Module.finrank ℝ (reachSub A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank < n ↔
          s ∈ spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (ctrb_modes A B k hk hk0 hkn P hP).2.1 s
  have e1 : IsStabilizable A B ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n :=
    (uncontrollable_modes_iff_pbh_rank A B (fun μ => μ.re < 0) hmodes).trans
      (forall_congr' fun s => by simp only [not_lt])
  refine ⟨e1, e1.trans ?_⟩
  simp only [rank_pbh_iff]
  constructor
  · rintro H ⟨η, μ, hη, hA, hre, hB⟩
    exact hη (H μ hre η hA hB)
  · intro H s hs η hA hB
    by_contra hη
    exact H ⟨η, s, hη, hA, hs, hB⟩

/-- `l15:thm:pbhstab` (part: ii) `(A, C)` is detectable iff `rank [sI - A; C] = n` for every
`s ∈ ℂ` with `Re s ≥ 0`, iff no eigenvector `Aη = λη` with `Re λ ≥ 0` has `Cη = 0`. -/
theorem pbh_detectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsDetectable A C ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) ∧
    (IsDetectable A C ↔ ¬ ∃ (η : Fin n → ℂ) (μ : ℂ),
      η ≠ 0 ∧ toℂ A *ᵥ η = μ • η ∧ 0 ≤ μ.re ∧ toℂ C *ᵥ η = 0) := by
  have hmodes : ∀ k : ℕ, (obsMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n ↔
          s ∈ spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (obsv_modes A C k hk hk0 hkn P hP).2.1 s
  have e1 : IsDetectable A C ↔ ∀ s : ℂ, 0 ≤ s.re →
      (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n :=
    (unobservable_modes_iff_pbh_rank A C (fun μ => μ.re < 0) hmodes).trans
      (forall_congr' fun s => by simp only [not_lt])
  refine ⟨e1, e1.trans ?_⟩
  simp only [rank_fromRows_eq, rank_pbh_iff]
  simp only [toℂ_transpose, vecMul_transpose]
  constructor
  · rintro H ⟨η, μ, hη, hA, hre, hC⟩
    exact hη (H μ hre η hA hC)
  · intro H s hs η hA hC
    by_contra hη
    exact H ⟨η, s, hη, hA, hs, hC⟩

/-- `l15:thm:pbhstab` (part: iii) `(A, C)` is detectable iff `(Aᵀ, Cᵀ)` is stabilizable. -/
theorem detectable_iff_stabilizable_transpose (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    IsDetectable A C ↔ IsStabilizable Aᵀ Cᵀ := by
  rw [(pbh_detectable A C).1, (pbh_stabilizable Aᵀ Cᵀ).1]
  simp only [rank_fromRows_eq]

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
      spectrum ℂ (toℂ (A + B * K)) := by
  intro F
  obtain ⟨-, -, -, hA21, hB2, -, -⟩ := ctrb_decomposition A B k hk hk0 hkn P hP
  have hsplit : F = P⁻¹ * A * P + (P⁻¹ * B) * (K * P) := by
    simp only [F, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hF : ∀ i j : Fin n, k ≤ (i : ℕ) → F i j = (P⁻¹ * A * P) i j := by
    intro i j hi
    rw [hsplit, Matrix.add_apply, Matrix.mul_apply (M := P⁻¹ * B),
      Finset.sum_eq_zero (fun l _ => by rw [hB2 i l hi, zero_mul]), add_zero]
  refine ⟨fun i j hi hj => by rw [hF i j hi]; exact hA21 i j hi hj, ?_, ?_⟩
  · ext a b
    simp only [blk, submatrix_apply]
    apply hF
    have := Finset.orderEmbOfFin_mem (idxSet k n : Finset (Fin n)) rfl a
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  · intro μ hμ
    have hlt := ((ctrb_modes A B k hk hk0 hkn P hP).2.1 μ).2 hμ
    have hr : (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank ≠ n := by
      omega
    rw [Ne, rank_pbh_iff] at hr
    simp only [not_forall] at hr
    obtain ⟨η, hA, hB, hη⟩ := hr
    have hsum : toℂ (A + B * K) = toℂ A + toℂ B * toℂ K := by
      rw [← toℂ_mul]
      ext i j
      simp [toℂ]
    apply mem_spectrum_of_left_eigvec hη
    rw [hsum, vecMul_add, ← vecMul_vecMul, hB, zero_vecMul, add_zero, hA]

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
      spectrum ℂ (toℂ (A - L * C)) := by
  intro F
  obtain ⟨-, -, -, -, hA12, hC2, -, -⟩ := obsv_decomposition A C k hk hk0 hkn P hP
  have hsplit : F = P⁻¹ * A * P - (P⁻¹ * L) * (C * P) := by
    simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hF : ∀ i j : Fin n, k ≤ (j : ℕ) → F i j = (P⁻¹ * A * P) i j := by
    intro i j hj
    rw [hsplit, Matrix.sub_apply, Matrix.mul_apply (M := P⁻¹ * L),
      Finset.sum_eq_zero (fun l _ => by rw [hC2 l j hj, mul_zero]), sub_zero]
  refine ⟨fun i j hi hj => by rw [hF i j hj]; exact hA12 i j hi hj, ?_, ?_⟩
  · ext a b
    simp only [blk, submatrix_apply]
    apply hF
    have := Finset.orderEmbOfFin_mem (idxSet k n : Finset (Fin n)) rfl b
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  · intro μ hμ
    have hlt := ((obsv_modes A C k hk hk0 hkn P hP).2.1 μ).2 hμ
    have hr : (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank ≠ n := by
      omega
    rw [rank_fromRows_eq, Ne, rank_pbh_iff] at hr
    simp only [not_forall] at hr
    obtain ⟨η, hA, hC, hη⟩ := hr
    have hsum : toℂ (A - L * C)ᵀ = toℂ Aᵀ - toℂ Cᵀ * toℂ Lᵀ := by
      rw [transpose_sub, transpose_mul, ← toℂ_mul]
      ext i j
      simp [toℂ]
    rw [← spectrum_toℂ_transpose]
    apply mem_spectrum_of_left_eigvec hη
    rw [hsum, vecMul_sub, ← vecMul_vecMul, hC, zero_vecMul, sub_zero, hA]

/-- `l15:thm:dt` (part: iii) Discrete-time stabilizability (every uncontrollable mode has
`|λ| < 1`) holds iff `rank [λI - A, B] = n` for every `λ ∈ ℂ` with `|λ| ≥ 1`; detectability
iff `rank [λI - A; C] = n` for every such `λ` (`IsStabilizableDT`, `IsDetectableDT`). -/
theorem dt_pbh (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsStabilizableDT A B ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n) ∧
    (IsDetectableDT A C ↔ ∀ μ : ℂ, 1 ≤ ‖μ‖ →
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) := by
  have hm1 : ∀ k : ℕ, Module.finrank ℝ (reachSub A B) = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P → ∀ s : ℂ,
        (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank < n ↔
          s ∈ spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (ctrb_modes A B k hk hk0 hkn P hP).2.1 s
  have hm2 : ∀ k : ℕ, (obsMatrix A C).rank = k → 0 < k → k < n →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P → ∀ s : ℂ,
        (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n ↔
          s ∈ spectrum ℂ (toℂ (blk (idxSet k n) (idxSet k n) (P⁻¹ * A * P))) :=
    fun k hk hk0 hkn P hP s => (obsv_modes A C k hk hk0 hkn P hP).2.1 s
  exact ⟨(uncontrollable_modes_iff_pbh_rank A B (fun μ => ‖μ‖ < 1) hm1).trans
      (forall_congr' fun s => by simp only [not_lt]),
    (unobservable_modes_iff_pbh_rank A C (fun μ => ‖μ‖ < 1) hm2).trans
      (forall_congr' fun s => by simp only [not_lt])⟩

end LinearSystems

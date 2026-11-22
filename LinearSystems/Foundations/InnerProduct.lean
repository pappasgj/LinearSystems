/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Adjoints for inner products given as functions

Adjoints of linear maps for inner products given as plain functions, so weighted inner products and
the L₂ inner product on continuous functions work alongside Mathlib's.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 3 statements (`LinearSystemsBook/Ch03.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsAdjoint` (book l03:def:adjoint): `A' : Y → X` is an adjoint of
`A : X → Y` for the inner products `ipX` on `X` and `ipY` on `Y` (functions, as in
`Ch01.IsInnerProduct`): `ipY y (A x) = ipX (A' y) x` for all `x ∈ X`, `y ∈ Y`.
DECISION: inner products are explicit functions, so the weighted inner products of
l03:ex:adjweighted and the `L₂` inner product on `C([0,1])` (not a Mathlib `InnerProductSpace`) can
be used; on Mathlib finite-dimensional inner product spaces the adjoint is `LinearMap.adjoint`
(match: `Ch03.isAdjoint_iff_adjoint`). -/
def IsAdjoint {X Y : Type*} (ipX : X → X → ℝ) (ipY : Y → Y → ℝ) (A : X → Y) (A' : Y → X) :
    Prop :=
  ∀ x y, ipY y (A x) = ipX (A' y) x

/-- `l03:def:adjoint` (part: Mathlib's adjoint is the book's) For a linear map `A : X → Y` between
finite-dimensional inner product spaces, `A' : Y → X` is an adjoint of `A`
(`⟪y, A x⟫ = ⟪A' y, x⟫` for all `x`, `y`; `IsAdjoint`) iff `A' = LinearMap.adjoint A`.
DECISION: the book's definition is the approved `IsAdjoint` (inner products as functions); drafts
on finite-dimensional Mathlib spaces write `LinearMap.adjoint A` for `𝒜*`. -/
theorem isAdjoint_iff_adjoint {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (A' : Y → X) :
    (IsAdjoint (fun x x' : X => ⟪x, x'⟫_ℝ) (fun y y' : Y => ⟪y, y'⟫_ℝ) A A' ↔
      ∀ x y, ⟪y, A x⟫_ℝ = ⟪A' y, x⟫_ℝ) ∧
    (IsAdjoint (fun x x' : X => ⟪x, x'⟫_ℝ) (fun y y' : Y => ⟪y, y'⟫_ℝ) A A' ↔
      A' = ⇑(LinearMap.adjoint A)) := by
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · intro h
    funext y
    refine ext_inner_right ℝ fun v => ?_
    rw [LinearMap.adjoint_inner_left]
    exact (h v y).symm
  · rintro rfl x y
    exact (LinearMap.adjoint_inner_left A x y).symm

/-- `l03:pro:adjexists` A linear map between finite-dimensional inner product spaces has exactly
one adjoint, and the adjoint is linear. -/
theorem adjoint_exists_unique {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) :
    (∃! A' : Y → X, IsAdjoint (fun x x' : X => ⟪x, x'⟫_ℝ) (fun y y' : Y => ⟪y, y'⟫_ℝ) A A') ∧
    ∀ A' : Y → X, IsAdjoint (fun x x' : X => ⟪x, x'⟫_ℝ) (fun y y' : Y => ⟪y, y'⟫_ℝ) A A' →
      IsLinearMap ℝ A' := by
  refine ⟨⟨⇑(LinearMap.adjoint A), (isAdjoint_iff_adjoint A _).2.2 rfl,
    fun A' h => (isAdjoint_iff_adjoint A A').2.1 h⟩, fun A' h => ?_⟩
  rw [(isAdjoint_iff_adjoint A A').2.1 h]
  exact (LinearMap.adjoint A).isLinear

/-- `l03:pro:adjprops` For linear `A, B : X → Y`, `C : Y → Z` between finite-dimensional inner
product spaces and `α ∈ ℝ`: (i) `(A + B)* = A* + B*`; (ii) `(αA)* = αA*`; (iii) `(CA)* = A*C*`;
(iv) `(A*)* = A`.
DECISION: `𝒜*` is `LinearMap.adjoint` (`isAdjoint_iff_adjoint`). -/
theorem adjoint_props {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (A B : X →ₗ[ℝ] Y) (C : Y →ₗ[ℝ] Z) (α : ℝ) :
    LinearMap.adjoint (A + B) = LinearMap.adjoint A + LinearMap.adjoint B ∧
    LinearMap.adjoint (α • A) = α • LinearMap.adjoint A ∧
    LinearMap.adjoint (C ∘ₗ A) = LinearMap.adjoint A ∘ₗ LinearMap.adjoint C ∧
    LinearMap.adjoint (LinearMap.adjoint A) = A := by
  refine ⟨map_add _ _ _, ?_, LinearMap.adjoint_comp C A, LinearMap.adjoint_adjoint A⟩
  rw [LinearMap.adjoint.map_smulₛₗ]
  simp

/-- `l03:def:selfadjoint` A linear `A : X → X` on a finite-dimensional inner product space is
self-adjoint (`A* = A`) iff `⟪y, A x⟫ = ⟪A y, x⟫` for all `x`, `y`, iff Mathlib's
`LinearMap.IsSymmetric A`.
DECISION: drafts write self-adjoint as `LinearMap.IsSymmetric`; this theorem is the match. -/
theorem isSelfAdjoint_iff_book {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) :
    (LinearMap.adjoint A = A ↔ ∀ x y, ⟪y, A x⟫_ℝ = ⟪A y, x⟫_ℝ) ∧
    (A.IsSymmetric ↔ LinearMap.adjoint A = A) := by
  refine ⟨?_, ?_⟩
  · rw [← (isAdjoint_iff_adjoint A A).1, (isAdjoint_iff_adjoint A A).2]
    constructor
    · intro h
      rw [h]
    · intro h
      exact (DFunLike.coe_injective h).symm
  · rw [LinearMap.isSymmetric_iff_isSelfAdjoint, IsSelfAdjoint, LinearMap.star_eq_adjoint]

/-- `l03:def:orthcomp` For a subspace `M` of an inner product space, `x ∈ M^⊥` iff `⟪x, m⟫ = 0` for
all `m ∈ M`; subspaces `M`, `N` are orthogonal iff `⟪m, n⟫ = 0` for all `m ∈ M`, `n ∈ N`.
DECISION: drafts use Mathlib's `Mᗮ` (`Submodule.orthogonal`) and `M ⟂ N` (`Submodule.IsOrtho`);
this theorem is the match. -/
theorem orthogonal_eq_book {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) :
    (∀ x : X, x ∈ Mᗮ ↔ ∀ m ∈ M, ⟪x, m⟫_ℝ = 0) ∧
    ∀ N : Submodule ℝ X, M ⟂ N ↔ ∀ m ∈ M, ∀ n ∈ N, ⟪m, n⟫_ℝ = 0 :=
  ⟨fun x => Submodule.mem_orthogonal' M x, fun _ => Submodule.isOrtho_iff_inner_eq⟩

/-- Helper (no book label, l03:cor:rank): `toENat` of the rank of a finite-dimensional space is
its `finrank`. -/
theorem toENat_rank_eq_finrank_of_finiteDimensional (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    (Module.rank ℝ V).toENat = (Module.finrank ℝ V : ℕ∞) := by
  rw [← Module.finrank_eq_rank]
  simp

/-- `l03:pro:orthcomp` For a subspace `M` of a finite-dimensional inner product space `X`:
(i) `{x | ⟪x, m⟫ = 0 ∀ m ∈ M}` is a subspace; (ii) `M ∩ M^⊥ = {0}`; (iii) `X = M + M^⊥`, every `x`
being `m + m^⊥` with `m ∈ M`, `m^⊥ ∈ M^⊥` in exactly one way; (iv) `dim M + dim M^⊥ = dim X`;
(v) `(M^⊥)^⊥ = M`.
DECISION: (i) is stated for the book's set (in Mathlib `Mᗮ` is a subspace by construction). -/
theorem orthogonal_props {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (M : Submodule ℝ X) :
    (∃ S : Submodule ℝ X, (S : Set X) = {x | ∀ m ∈ M, ⟪x, m⟫_ℝ = 0}) ∧
    M ⊓ Mᗮ = ⊥ ∧
    M ⊔ Mᗮ = ⊤ ∧ (∀ x : X, ∃! p : M × Mᗮ, x = (p.1 : X) + (p.2 : X)) ∧
    (Module.rank ℝ M).toENat + (Module.rank ℝ Mᗮ).toENat = (Module.rank ℝ X).toENat ∧
    Mᗮᗮ = M := by
  refine ⟨⟨Mᗮ, ?_⟩, Submodule.inf_orthogonal_eq_bot M,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection, fun x => ?_, ?_,
    Submodule.orthogonal_orthogonal M⟩
  · ext x
    exact Submodule.mem_orthogonal' M x
  · obtain ⟨p, hp, hu⟩ :=
      (Submodule.prodEquivOfIsCompl M Mᗮ
        (Submodule.isCompl_orthogonal M)).bijective.existsUnique x
    exact ⟨p, hp.symm, fun q hq => hu q hq.symm⟩
  · rw [toENat_rank_eq_finrank_of_finiteDimensional, toENat_rank_eq_finrank_of_finiteDimensional,
      toENat_rank_eq_finrank_of_finiteDimensional, ← Nat.cast_add,
      Submodule.finrank_add_finrank_orthogonal]

/-- Helper (no book label, l03:thm:fsd): `ℛ(B)^⊥ = 𝒩(B*)`. -/
theorem orthogonal_range_eq_ker_adjoint {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (B : X →ₗ[ℝ] Y) : (LinearMap.range B)ᗮ = LinearMap.ker (LinearMap.adjoint B) := by
  ext y
  rw [Submodule.mem_orthogonal', LinearMap.mem_ker]
  constructor
  · intro h
    refine ext_inner_right ℝ fun v => ?_
    rw [LinearMap.adjoint_inner_left, inner_zero_left]
    exact h _ ⟨v, rfl⟩
  · rintro h _ ⟨v, rfl⟩
    rw [← LinearMap.adjoint_inner_left, h, inner_zero_left]

/-- Helper (no book label, l03:thm:fsd): `𝒩(B*B) = 𝒩(B)`. -/
theorem ker_adjoint_comp_self_eq_ker {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (B : X →ₗ[ℝ] Y) : LinearMap.ker (LinearMap.adjoint B ∘ₗ B) = LinearMap.ker B := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h
    have h2 : ⟪B x, B x⟫_ℝ = 0 := by
      rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]
    exact inner_self_eq_zero.mp h2
  · intro h
    rw [h, map_zero]

/-- Helper (no book label, l03:thm:fsd): `ℛ(B*B) = ℛ(B*)`. -/
theorem range_adjoint_comp_self_eq_range_adjoint {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (B : X →ₗ[ℝ] Y) :
    LinearMap.range (LinearMap.adjoint B ∘ₗ B) = LinearMap.range (LinearMap.adjoint B) := by
  have h : (LinearMap.range (LinearMap.adjoint B ∘ₗ B))ᗮ =
      (LinearMap.range (LinearMap.adjoint B))ᗮ := by
    rw [orthogonal_range_eq_ker_adjoint, orthogonal_range_eq_ker_adjoint, LinearMap.adjoint_comp,
      LinearMap.adjoint_adjoint, ker_adjoint_comp_self_eq_ker]
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (LinearMap.adjoint B ∘ₗ B)), h,
    Submodule.orthogonal_orthogonal]

/-- `l03:thm:fsd` For linear `A : X → Y` between finite-dimensional inner product spaces with
adjoint `A*`: (1) `AA*` and `A*A` are self-adjoint; (2) `𝒩(A)^⊥ = ℛ(A*)`, so
`X = 𝒩(A) ⊕ ℛ(A*)` with orthogonal summands; (3) `ℛ(A)^⊥ = 𝒩(A*)`, so `Y = 𝒩(A*) ⊕ ℛ(A)` with
orthogonal summands; (4) `𝒩(AA*) = 𝒩(A*)`; (5) `ℛ(AA*) = ℛ(A)`; (6) `𝒩(A*A) = 𝒩(A)`;
(7) `ℛ(A*A) = ℛ(A*)`.
DECISION: "`X = M ⊕ N` with orthogonal summands" is `IsCompl M N ∧ M ⟂ N`. -/
theorem fundamental_subspaces {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) :
    (A ∘ₗ LinearMap.adjoint A).IsSymmetric ∧ (LinearMap.adjoint A ∘ₗ A).IsSymmetric ∧
    (LinearMap.ker A)ᗮ = LinearMap.range (LinearMap.adjoint A) ∧
    IsCompl (LinearMap.ker A) (LinearMap.range (LinearMap.adjoint A)) ∧
    LinearMap.ker A ⟂ LinearMap.range (LinearMap.adjoint A) ∧
    (LinearMap.range A)ᗮ = LinearMap.ker (LinearMap.adjoint A) ∧
    IsCompl (LinearMap.ker (LinearMap.adjoint A)) (LinearMap.range A) ∧
    LinearMap.ker (LinearMap.adjoint A) ⟂ LinearMap.range A ∧
    LinearMap.ker (A ∘ₗ LinearMap.adjoint A) = LinearMap.ker (LinearMap.adjoint A) ∧
    LinearMap.range (A ∘ₗ LinearMap.adjoint A) = LinearMap.range A ∧
    LinearMap.ker (LinearMap.adjoint A ∘ₗ A) = LinearMap.ker A ∧
    LinearMap.range (LinearMap.adjoint A ∘ₗ A) = LinearMap.range (LinearMap.adjoint A) := by
  have hkA : (LinearMap.ker A)ᗮ = LinearMap.range (LinearMap.adjoint A) := by
    rw [← LinearMap.adjoint_adjoint A, ← orthogonal_range_eq_ker_adjoint, LinearMap.adjoint_adjoint,
      Submodule.orthogonal_orthogonal]
  have hrA := orthogonal_range_eq_ker_adjoint A
  have hAA := range_adjoint_comp_self_eq_range_adjoint (LinearMap.adjoint A)
  have hkAA := ker_adjoint_comp_self_eq_ker (LinearMap.adjoint A)
  rw [LinearMap.adjoint_adjoint] at hAA hkAA
  refine ⟨fun x y => ?_, fun x y => ?_, hkA, ?_, ?_, hrA, ?_, ?_, hkAA, hAA,
    ker_adjoint_comp_self_eq_ker A, range_adjoint_comp_self_eq_range_adjoint A⟩
  · simp only [LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  · simp only [LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
  · rw [← hkA]
    exact Submodule.isCompl_orthogonal _
  · rw [← hkA]
    exact Submodule.isOrtho_orthogonal_right _
  · rw [← hrA]
    exact (Submodule.isCompl_orthogonal _).symm
  · rw [← hrA]
    exact (Submodule.isOrtho_orthogonal_right _).symm

/-- `l03:cor:rank` For `A : X → Y` as in `l03:thm:fsd`: `rank A = rank A* = rank AA* = rank A*A`
(rank = dimension of the range), `dim 𝒩(A) + rank A = dim X`; `A` is surjective iff `AA*` is
invertible, and injective iff `A*A` is invertible. -/
theorem rank_adjoint {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) :
    (Module.rank ℝ (LinearMap.range A)).toENat =
      (Module.rank ℝ (LinearMap.range (LinearMap.adjoint A))).toENat ∧
    (Module.rank ℝ (LinearMap.range (LinearMap.adjoint A))).toENat =
      (Module.rank ℝ (LinearMap.range (A ∘ₗ LinearMap.adjoint A))).toENat ∧
    (Module.rank ℝ (LinearMap.range (A ∘ₗ LinearMap.adjoint A))).toENat =
      (Module.rank ℝ (LinearMap.range (LinearMap.adjoint A ∘ₗ A))).toENat ∧
    (Module.rank ℝ (LinearMap.ker A)).toENat + (Module.rank ℝ (LinearMap.range A)).toENat =
      (Module.rank ℝ X).toENat ∧
    (Function.Surjective A ↔ Function.Bijective (A ∘ₗ LinearMap.adjoint A)) ∧
    (Function.Injective A ↔ Function.Bijective (LinearMap.adjoint A ∘ₗ A)) := by
  obtain ⟨_, _, hkA, -, -, -, -, -, -, hAA, hkAA, hAAs⟩ := fundamental_subspaces A
  have hrn := LinearMap.finrank_range_add_finrank_ker A
  have hr : Module.finrank ℝ (LinearMap.range A) =
      Module.finrank ℝ (LinearMap.range (LinearMap.adjoint A)) := by
    have := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A)
    rw [hkA] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toENat_rank_eq_finrank_of_finiteDimensional, toENat_rank_eq_finrank_of_finiteDimensional,
      hr]
  · rw [hAA, toENat_rank_eq_finrank_of_finiteDimensional,
      toENat_rank_eq_finrank_of_finiteDimensional, hr]
  · rw [hAA, hAAs, toENat_rank_eq_finrank_of_finiteDimensional,
      toENat_rank_eq_finrank_of_finiteDimensional, hr]
  · rw [toENat_rank_eq_finrank_of_finiteDimensional, toENat_rank_eq_finrank_of_finiteDimensional,
      toENat_rank_eq_finrank_of_finiteDimensional, ← Nat.cast_add, add_comm, hrn]
  · rw [← LinearMap.range_eq_top, ← hAA, LinearMap.range_eq_top]
    constructor
    · intro h
      exact ⟨LinearMap.injective_iff_surjective.mpr h, h⟩
    · exact fun h => h.2
  · rw [← LinearMap.ker_eq_bot, ← hkAA, LinearMap.ker_eq_bot]
    constructor
    · intro h
      exact ⟨h, LinearMap.injective_iff_surjective.mp h⟩
    · exact fun h => h.1

/-- Helper (no book label, l03:thm:minnorm, l03:thm:ls): Pythagoras with squares. -/
theorem norm_add_sq_of_inner_eq_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {x
    y : X}
    (h : ⟪x, y⟫_ℝ = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real h

/-- `l03:thm:minnorm` For a surjective linear `A : X → Y` between finite-dimensional inner product
spaces, `AA* : Y → Y` is invertible, and for every `y` the vector `x* = A*(AA*)⁻¹(y)` solves
`A(x) = y`, and every other solution `x'` has `‖x'‖ > ‖x*‖`.
DECISION: `(AA*)⁻¹` is any two-sided inverse `G` of `AA*` (one exists by the first claim, and it
is unique), so no junk inverse can occur. -/
theorem min_norm_solution {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (hA : Function.Surjective A) :
    Function.Bijective (A ∘ₗ LinearMap.adjoint A) ∧
    ∀ G : Y → Y, (∀ y, (A ∘ₗ LinearMap.adjoint A) (G y) = y) →
      (∀ y, G ((A ∘ₗ LinearMap.adjoint A) y) = y) →
      ∀ y : Y, A (LinearMap.adjoint A (G y)) = y ∧
        ∀ x' : X, A x' = y → x' ≠ LinearMap.adjoint A (G y) →
          ‖LinearMap.adjoint A (G y)‖ < ‖x'‖ := by
  refine ⟨(rank_adjoint A).2.2.2.2.1.mp hA, fun G hG _ y => ⟨hG y, fun x' hx' hne => ?_⟩⟩
  set xs := LinearMap.adjoint A (G y)
  have hd : x' - xs ∈ LinearMap.ker A := by
    rw [LinearMap.mem_ker, map_sub, hx']
    exact sub_eq_zero.mpr (hG y).symm
  have horth : ⟪xs, x' - xs⟫_ℝ = 0 := by
    rw [LinearMap.adjoint_inner_left]
    rw [LinearMap.mem_ker] at hd
    rw [hd, inner_zero_right]
  have hpy := norm_add_sq_of_inner_eq_zero horth
  rw [add_sub_cancel] at hpy
  have hpos : 0 < ‖x' - xs‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : ‖xs‖ ^ 2 < ‖x'‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt

/-- Helper (no book label, l03:cor:rightinv, l03:cor:leftinv): a square real matrix of full rank
has a unit determinant. -/
theorem isUnit_det_of_rank_eq {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (h : B.rank = k) :
    IsUnit B.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  have htop : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, h, Module.finrank_fin_fun]
  intro y
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp htop y
  exact ⟨x, hx⟩

/-- Helper (no book label, l03:cor:rightinv, l03:cor:leftinv): `u ⬝ (A v) = (Aᵀ u) ⬝ v`. -/
theorem dotProduct_mulVec_eq_transpose_mulVec_dotProduct {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ)
    (u : Fin k → ℝ)
    (v : Fin l → ℝ) : u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Helper (no book label, l03:cor:rightinv, l03:cor:leftinv): `v ⬝ v > 0` for `v ≠ 0`. -/
theorem dotProduct_self_pos_of_ne_zero {k : ℕ} {v : Fin k → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact lt_of_le_of_ne hnn (Ne.symm fun h => hv (dotProduct_self_eq_zero.mp h))

/-- `l03:cor:rightinv` For `A ∈ ℝ^{m×n}`, `m ≤ n`, of full row rank (`rank A = m`): `AAᵀ` is
invertible; with `A⁺ = Aᵀ(AAᵀ)⁻¹ ∈ ℝ^{n×m}`, for every `y` the vector
`x* = Aᵀ(AAᵀ)⁻¹y = A⁺y` solves `Ax = y` and is its minimum-norm solution (every other solution has
larger Euclidean norm); and `AA⁺ = I_m`. -/
theorem right_inverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hmn : m ≤ n) (hA : A.rank = m) :
    let Ap : Matrix (Fin n) (Fin m) ℝ := Aᵀ * (A * Aᵀ)⁻¹
    IsUnit (A * Aᵀ).det ∧
    (∀ y : Fin m → ℝ, Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y) = Ap *ᵥ y ∧ A *ᵥ (Ap *ᵥ y) = y ∧
      ∀ x' : Fin n → ℝ, A *ᵥ x' = y → x' ≠ Ap *ᵥ y →
        Real.sqrt ((Ap *ᵥ y) ⬝ᵥ (Ap *ᵥ y)) < Real.sqrt (x' ⬝ᵥ x')) ∧
    A * Ap = 1 := by
  -- `hmn` is implied by `hA`; kept as in the approved statement.
  have _ := hmn
  intro Ap
  have hdet : IsUnit (A * Aᵀ).det :=
    isUnit_det_of_rank_eq _ (by rw [Matrix.rank_self_mul_transpose, hA])
  have hAAp : A * Ap = 1 := by
    simp only [Ap]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  refine ⟨hdet, fun y => ⟨?_, ?_, fun x' hx' hne => ?_⟩, hAAp⟩
  · simp only [Ap]
    rw [Matrix.mulVec_mulVec]
  · rw [Matrix.mulVec_mulVec, hAAp, Matrix.one_mulVec]
  · set xs := Ap *ᵥ y
    have hsol : A *ᵥ xs = y := by
      rw [Matrix.mulVec_mulVec, hAAp, Matrix.one_mulVec]
    have horth : xs ⬝ᵥ (x' - xs) = 0 := by
      have hxs : xs = Aᵀ *ᵥ ((A * Aᵀ)⁻¹ *ᵥ y) := by
        simp only [xs, Ap]
        rw [Matrix.mulVec_mulVec]
      rw [hxs, ← dotProduct_mulVec_eq_transpose_mulVec_dotProduct, ← hxs, Matrix.mulVec_sub, hx',
          hsol, sub_self,
        dotProduct_zero]
    have hpos := dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hexp : x' ⬝ᵥ x' = xs ⬝ᵥ xs + (x' - xs) ⬝ᵥ (x' - xs) := by
      have hx : x' = xs + (x' - xs) := by abel
      conv_lhs => rw [hx]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (x' - xs) xs, horth]
      ring
    apply Real.sqrt_lt_sqrt
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (xs i)
    · linarith

/-- Helper (no book label, l03:thm:proj): if `p ∈ M` and `x - p ∈ M^⊥` then
`‖x - m‖² = ‖x - p‖² + ‖p - m‖²` for `m ∈ M`. -/
theorem norm_sub_sq_eq_add_of_sub_mem_orthogonal {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) {x p m : X} (hp : p ∈ M) (hxp : x - p ∈ Mᗮ) (hm : m ∈ M) :
    ‖x - m‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - m‖ ^ 2 := by
  have h : ⟪x - p, p - m⟫_ℝ = 0 := (Submodule.mem_orthogonal' M _).mp hxp _ (M.sub_mem hp hm)
  have := norm_add_sq_of_inner_eq_zero h
  rwa [sub_add_sub_cancel] at this

/-- `l03:thm:proj` For a finite-dimensional subspace `M` of an inner product space `X` and `x ∈ X`:
there is a unique `m* ∈ M` with `‖x - m*‖ ≤ ‖x - m‖` for all `m ∈ M`; a point `m* ∈ M` is this
minimizer iff `x - m* ∈ M^⊥`; and for any orthonormal basis `q₁, …, q_k` of `M`,
`m* = ∑ᵢ ⟪x, qᵢ⟫ qᵢ`.
DECISION: `X` need not be finite-dimensional (only `M` is); "an orthonormal basis of `M`" is an
orthonormal family `q : Fin k → X` spanning `M`. -/
theorem orthogonal_projection {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) [FiniteDimensional ℝ M] (x : X) :
    (∃! ms : X, ms ∈ M ∧ ∀ m ∈ M, ‖x - ms‖ ≤ ‖x - m‖) ∧
    (∀ ms ∈ M, (∀ m ∈ M, ‖x - ms‖ ≤ ‖x - m‖) ↔ x - ms ∈ Mᗮ) ∧
    ∀ (k : ℕ) (q : Fin k → X), Orthonormal ℝ q → Submodule.span ℝ (Set.range q) = M →
      ∀ ms ∈ M, (∀ m ∈ M, ‖x - ms‖ ≤ ‖x - m‖) → ms = ∑ i, ⟪x, q i⟫_ℝ • q i := by
  set p := M.starProjection x
  have hp : p ∈ M := M.starProjection_apply_mem x
  have hxp : x - p ∈ Mᗮ := M.sub_starProjection_mem_orthogonal x
  -- every minimizer is `p`
  have huniq : ∀ ms ∈ M, (∀ m ∈ M, ‖x - ms‖ ≤ ‖x - m‖) → ms = p := by
    intro ms hms hmin
    have h1 := norm_sub_sq_eq_add_of_sub_mem_orthogonal M hp hxp hms
    have h2 := hmin p hp
    have h3 : ‖x - ms‖ ^ 2 ≤ ‖x - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 : ‖p - ms‖ = 0 := by nlinarith [norm_nonneg (p - ms)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp h4)).symm
  have hchar : ∀ ms ∈ M, (∀ m ∈ M, ‖x - ms‖ ≤ ‖x - m‖) ↔ x - ms ∈ Mᗮ := by
    intro ms hms
    constructor
    · intro hmin
      rw [huniq ms hms hmin]
      exact hxp
    · intro hxms m hm
      have h1 := norm_sub_sq_eq_add_of_sub_mem_orthogonal M hms hxms hm
      have h2 : ‖x - ms‖ ^ 2 ≤ ‖x - m‖ ^ 2 := by nlinarith [norm_nonneg (ms - m)]
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2
  refine ⟨⟨p, ⟨hp, (hchar p hp).mpr hxp⟩, fun ms h => huniq ms h.1 h.2⟩, hchar, ?_⟩
  intro k q hq hspan ms hms hmin
  set s := ∑ i, ⟪x, q i⟫_ℝ • q i
  have hsM : s ∈ M := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxs : x - s ∈ Mᗮ := by
    rw [Submodule.mem_orthogonal']
    intro m hm
    rw [← hspan] at hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [inner_sub_left, sum_inner]
      simp only [inner_smul_left, conj_trivial, orthonormal_iff_ite.mp hq, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    | zero => exact inner_zero_right _
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
  rw [huniq ms hms hmin, huniq s hsM ((hchar s hsM).mpr hxs)]

/-- `l03:thm:ls` For an injective linear `A : X → Y` between finite-dimensional inner product
spaces, `A*A : X → X` is invertible, and for every `y` the vector `x* = (A*A)⁻¹A*(y)` is the unique
minimizer of `‖y - A(x)‖²`; `A(x*)` is the orthogonal projection of `y` onto `ℛ(A)` (the point of
`ℛ(A)` closest to `y`); and the residual `y - A(x*)` lies in `ℛ(A)^⊥ = 𝒩(A*)`.
DECISION: `(A*A)⁻¹` is any two-sided inverse `G` of `A*A`, as in `min_norm_solution`; "unique
minimizer" is a strict inequality at every other `x`. -/
theorem least_squares {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) (hA : Function.Injective A) :
    Function.Bijective (LinearMap.adjoint A ∘ₗ A) ∧
    ∀ G : X → X, (∀ x, (LinearMap.adjoint A ∘ₗ A) (G x) = x) →
      (∀ x, G ((LinearMap.adjoint A ∘ₗ A) x) = x) →
      ∀ y : Y,
        (∀ x : X, x ≠ G (LinearMap.adjoint A y) →
          ‖y - A (G (LinearMap.adjoint A y))‖ ^ 2 < ‖y - A x‖ ^ 2) ∧
        (∀ m ∈ LinearMap.range A, ‖y - A (G (LinearMap.adjoint A y))‖ ≤ ‖y - m‖) ∧
        y - A (G (LinearMap.adjoint A y)) ∈ (LinearMap.range A)ᗮ ∧
        (LinearMap.range A)ᗮ = LinearMap.ker (LinearMap.adjoint A) := by
  refine ⟨(rank_adjoint A).2.2.2.2.2.mp hA, fun G hG _ y => ?_⟩
  set xs := G (LinearMap.adjoint A y)
  have hrA := orthogonal_range_eq_ker_adjoint A
  have hres : y - A xs ∈ (LinearMap.range A)ᗮ := by
    rw [hrA, LinearMap.mem_ker, map_sub]
    have := hG (LinearMap.adjoint A y)
    rw [LinearMap.comp_apply] at this
    rw [this, sub_self]
  have hsq : ∀ x : X, ‖y - A x‖ ^ 2 = ‖y - A xs‖ ^ 2 + ‖A xs - A x‖ ^ 2 :=
    fun x => norm_sub_sq_eq_add_of_sub_mem_orthogonal (LinearMap.range A) (LinearMap.mem_range_self
        A xs) hres
      (LinearMap.mem_range_self A x)
  refine ⟨fun x hx => ?_, ?_, hres, hrA⟩
  · rw [hsq x]
    have : A xs - A x ≠ 0 := sub_ne_zero.mpr fun h => hx (hA h).symm
    have := norm_pos_iff.mpr this
    nlinarith
  · rintro _ ⟨x, rfl⟩
    have h2 : ‖y - A xs‖ ^ 2 ≤ ‖y - A x‖ ^ 2 := by
      rw [hsq x]
      nlinarith [norm_nonneg (A xs - A x)]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h2

/-- `l03:cor:leftinv` For `A ∈ ℝ^{m×n}`, `m ≥ n`, of full column rank (`rank A = n`): `AᵀA` is
invertible; with `A⁺ = (AᵀA)⁻¹Aᵀ ∈ ℝ^{n×m}`, for every `y` the vector `x* = (AᵀA)⁻¹Aᵀy = A⁺y` is the
least-squares solution of `Ax = y` (the unique minimizer of the Euclidean residual norm);
`A⁺A = I_n`; and `P = AA⁺ = A(AᵀA)⁻¹Aᵀ` maps each `y` to `Ax*`, its orthogonal projection onto
`ℛ(A)` (`Py ∈ ℛ(A)` and `y - Py ⊥ ℛ(A)`).
DECISION: "orthogonal projection onto `ℛ(A)`" is stated through the characterization of
`l03:thm:proj` (membership and orthogonality of the residual). -/
theorem left_inverse {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hmn : n ≤ m) (hA : A.rank = n) :
    let Ap : Matrix (Fin n) (Fin m) ℝ := (Aᵀ * A)⁻¹ * Aᵀ
    let P : Matrix (Fin m) (Fin m) ℝ := A * Ap
    IsUnit (Aᵀ * A).det ∧
    (∀ y : Fin m → ℝ, (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) = Ap *ᵥ y ∧
      ∀ x : Fin n → ℝ, x ≠ Ap *ᵥ y →
        Real.sqrt ((y - A *ᵥ (Ap *ᵥ y)) ⬝ᵥ (y - A *ᵥ (Ap *ᵥ y))) <
          Real.sqrt ((y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x))) ∧
    Ap * A = 1 ∧ P = A * (Aᵀ * A)⁻¹ * Aᵀ ∧
    ∀ y : Fin m → ℝ, P *ᵥ y = A *ᵥ (Ap *ᵥ y) ∧ P *ᵥ y ∈ LinearMap.range A.mulVecLin ∧
      ∀ w ∈ LinearMap.range A.mulVecLin, (y - P *ᵥ y) ⬝ᵥ w = 0 := by
  -- `hmn` is implied by `hA`; kept as in the approved statement.
  have _ := hmn
  intro Ap P
  have hdet : IsUnit (Aᵀ * A).det :=
    isUnit_det_of_rank_eq _ (by rw [Matrix.rank_transpose_mul_self, hA])
  have hApA : Ap * A = 1 := by
    simp only [Ap]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  have hPy : ∀ y, P *ᵥ y = A *ᵥ (Ap *ᵥ y) := fun y => by
    simp only [P]
    rw [Matrix.mulVec_mulVec]
  -- the residual is annihilated by `Aᵀ`
  have hres : ∀ y, Aᵀ *ᵥ (y - A *ᵥ (Ap *ᵥ y)) = 0 := fun y => by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Ap]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      sub_self]
  have horth : ∀ y v, (y - A *ᵥ (Ap *ᵥ y)) ⬝ᵥ (A *ᵥ v) = 0 := fun y v => by
    rw [dotProduct_mulVec_eq_transpose_mulVec_dotProduct, hres, zero_dotProduct]
  refine ⟨hdet, fun y => ⟨?_, fun x hx => ?_⟩, hApA, ?_, fun y => ⟨hPy y, ?_, ?_⟩⟩
  · simp only [Ap]
    rw [Matrix.mulVec_mulVec]
  · set r := y - A *ᵥ (Ap *ᵥ y)
    set d := A *ᵥ (Ap *ᵥ y - x)
    have hd : d ≠ 0 := by
      intro h
      apply hx
      have h2 : Ap *ᵥ d = 0 := by rw [h, Matrix.mulVec_zero]
      simp only [d] at h2
      rw [Matrix.mulVec_mulVec, hApA, Matrix.one_mulVec, sub_eq_zero] at h2
      exact h2.symm
    have hdecomp : y - A *ᵥ x = r + d := by
      simp only [r, d]
      rw [Matrix.mulVec_sub]
      abel
    have hrd : r ⬝ᵥ d = 0 := horth y _
    have hexp : (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x) = r ⬝ᵥ r + d ⬝ᵥ d := by
      rw [hdecomp, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm d r, hrd]
      ring
    have hpos := dotProduct_self_pos_of_ne_zero hd
    apply Real.sqrt_lt_sqrt
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
    · linarith
  · simp only [P, Ap]
    rw [Matrix.mul_assoc]
  · rw [hPy y]
    exact ⟨Ap *ᵥ y, rfl⟩
  · rintro _ ⟨v, rfl⟩
    rw [hPy y]
    exact horth y v

/-! ### Bridge: the dot-product adjoint of `x ↦ Ax` is `y ↦ Aᵀy` (l03:def:adjoint) -/

/-- Library lemma (bridge between l03:def:adjoint and matrix transposition): for the dot product
on `ℝᵏ` and `ℝᵐ`, `y ↦ Aᵀy` is an adjoint of `x ↦ Ax` (`IsAdjoint`): `yᵀ(Ax) = (Aᵀy)ᵀx`. -/
theorem isAdjoint_mulVec_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    IsAdjoint (fun x x' : Fin k → ℝ => x ⬝ᵥ x') (fun y y' : Fin m → ℝ => y ⬝ᵥ y')
      (fun x => A *ᵥ x) (fun y => Aᵀ *ᵥ y) := fun x y => by
  simp only
  rw [dotProduct_mulVec, mulVec_transpose]

/-- Library lemma (bridge, l03:def:adjoint): for the dot product the adjoint of `x ↦ Ax` is
unique: every adjoint `A'` (`IsAdjoint`) is `y ↦ Aᵀy`. -/
theorem isAdjoint_mulVec_iff {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (A' : (Fin m → ℝ) → Fin k → ℝ) :
    IsAdjoint (fun x x' : Fin k → ℝ => x ⬝ᵥ x') (fun y y' : Fin m → ℝ => y ⬝ᵥ y')
      (fun x => A *ᵥ x) A' ↔ A' = fun y => Aᵀ *ᵥ y := by
  constructor
  · intro h
    funext y
    ext j
    have h1 := h (Pi.single j 1) y
    have h2 := isAdjoint_mulVec_transpose A (Pi.single j 1) y
    simp only at h1 h2
    rw [h2, dotProduct_single, dotProduct_single, mul_one, mul_one] at h1
    exact h1.symm
  · rintro rfl
    exact isAdjoint_mulVec_transpose A

end LinearSystems

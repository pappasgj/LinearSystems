/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Linear maps: linearity, null space and range, rank–nullity, matrix representations

Linear maps between finite-dimensional spaces: null space and range, rank–nullity, and matrix
representations.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). General results of the book's Ch. 2
(`LinearSystemsBook/Ch02.lean`), stated as approved there; the book theorems call these.
Mostly bridges between the book's formulations and Mathlib's (`IsLinearMap`, `LinearMap.ker`,
`LinearMap.range`, `LinearMap.toMatrix`, `LinearMap.finrank_range_add_finrank_ker`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Polynomial ENNReal

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l02:def:linear` A map `f : X → Y` is linear iff it is additive (L1) and homogeneous (L2);
Mathlib's `IsLinearMap ℝ f` is exactly this, and a linear map is the same as a bundled
`X →ₗ[ℝ] Y` with underlying function `f`.
DECISION: later statements write a linear map as a bundled `L : X →ₗ[ℝ] Y`, and use a function
with `IsLinearMap ℝ f` only where linearity is what is claimed. -/
theorem isLinearMap_iff_additive_homogeneous {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X → Y) :
    (IsLinearMap ℝ f ↔ (∀ x y : X, f (x + y) = f x + f y) ∧ ∀ (α : ℝ) (x : X), f (α • x) = α • f x)
      ∧ (IsLinearMap ℝ f ↔ ∃ L : X →ₗ[ℝ] Y, ⇑L = f) := by
  refine ⟨⟨fun h => ⟨h.map_add, h.map_smul⟩, fun h => ⟨h.1, h.2⟩⟩,
    ⟨fun h => ⟨h.mk' f, rfl⟩, ?_⟩⟩
  rintro ⟨L, rfl⟩
  exact L.isLinear

/-- `l02:pro:superposition` (part: characterization) `f` is linear iff
`f(α₁x + α₂y) = α₁f(x) + α₂f(y)` for all `x, y` and all real `α₁, α₂`. -/
theorem isLinearMap_iff_superposition {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (f : X → Y) :
    IsLinearMap ℝ f ↔
      ∀ (x y : X) (α₁ α₂ : ℝ), f (α₁ • x + α₂ • y) = α₁ • f x + α₂ • f y := by
  constructor
  · intro h x y α₁ α₂
    rw [h.map_add, h.map_smul, h.map_smul]
  · intro h
    exact ⟨fun x y => by simpa using h x y 1 1, fun a x => by simpa using h x 0 a 0⟩

/-- `l02:pro:superposition` (part: finite sums) A linear map commutes with every finite linear
combination: `f(∑ᵢ αᵢxᵢ) = ∑ᵢ αᵢf(xᵢ)`. -/
theorem superposition_sum {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : X → Y) (hf : IsLinearMap ℝ f) (k : ℕ) (x : Fin k → X)
    (α : Fin k → ℝ) :
    f (∑ i, α i • x i) = ∑ i, α i • f (x i) := by
  change hf.mk' f (∑ i, α i • x i) = ∑ i, α i • hf.mk' f (x i)
  simp only [map_sum, map_smul]

/-- `l02:pro:composition` The composition of linear maps is linear. -/
theorem isLinearMap_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (f : X → Y) (g : Y → Z) (hf : IsLinearMap ℝ f)
    (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ (g ∘ f) :=
  ((hg.mk' g).comp (hf.mk' f)).isLinear

/-- `l02:def:nullrange` The null space of a linear map is `{x | L x = 0}` and its range is
`{y | ∃ x, L x = y}` (Mathlib's `LinearMap.ker`, `LinearMap.range`). -/
theorem ker_range_eq_book {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) :
    (LinearMap.ker L : Set X) = {x | L x = 0} ∧ (LinearMap.range L : Set Y) = {y | ∃ x, L x = y} :=
  by
  constructor <;> ext <;> simp

/-- `l02:pro:nullrange` For a linear `f`, `{x | f x = 0}` is a subspace of `X` and
`{y | ∃ x, f x = y}` is a subspace of `Y`. -/
theorem nullspace_range_isSubspace {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (f : X → Y) (hf : IsLinearMap ℝ f) :
    (∃ S : Submodule ℝ X, (S : Set X) = {x | f x = 0}) ∧
      ∃ S : Submodule ℝ Y, (S : Set Y) = {y | ∃ x, f x = y} :=
  ⟨⟨LinearMap.ker (hf.mk' f), (ker_range_eq_book (hf.mk' f)).1⟩,
    ⟨LinearMap.range (hf.mk' f), (ker_range_eq_book (hf.mk' f)).2⟩⟩

/-- `l02:def:injective` `L` is injective iff `L x₁ = L x₂ → x₁ = x₂` for all `x₁, x₂`
(Mathlib's `Function.Injective`). -/
theorem injective_iff_book {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) :
    Function.Injective L ↔ ∀ x₁ x₂ : X, L x₁ = L x₂ → x₁ = x₂ :=
  Iff.rfl

/-- `l02:def:surjective` `L` is surjective iff `ℛ(L) = Y` (Mathlib's `Function.Surjective`). -/
theorem surjective_iff_book {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (L : X →ₗ[ℝ] Y) :
    Function.Surjective L ↔ (LinearMap.range L : Set Y) = Set.univ := by
  rw [LinearMap.coe_range, Set.range_eq_univ]

/-- `l02:def:invertible` `L` is invertible (bijective) iff injective and surjective; then every `y`
is the image of exactly one `x`, and the inverse map `L⁻¹ : Y → X` (sending `y` to that `x`)
satisfies `L⁻¹L = id_X` and `LL⁻¹ = id_Y`.
DECISION: "invertible" is Mathlib's `Function.Bijective`; the inverse is stated to exist as a
function (its linearity is not claimed here). -/
theorem invertible_spec {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) :
    (Function.Bijective L ↔ Function.Injective L ∧ Function.Surjective L) ∧
    (Function.Injective L ∧ Function.Surjective L →
      (∀ y : Y, ∃! x : X, L x = y) ∧
      ∃ Linv : Y → X, (∀ y, L (Linv y) = y) ∧ ∀ x, Linv (L x) = x) := by
  refine ⟨Iff.rfl, fun h => ⟨(Function.bijective_iff_existsUnique _).1 h, ?_⟩⟩
  exact ⟨Function.surjInv h.2, Function.surjInv_eq h.2, Function.leftInverse_surjInv h⟩

/-- `l02:thm:injective` A linear map is injective iff its null space is `{0}`. -/
theorem injective_iff_ker_eq_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (L : X →ₗ[ℝ] Y) :
    Function.Injective L ↔ (LinearMap.ker L : Set X) = {0} := by
  rw [← LinearMap.ker_eq_bot, ← Submodule.bot_coe (R := ℝ) (M := X), SetLike.coe_set_eq]

/-- Helper (no book label, `l02:lem:extend`): `(Module.rank ℝ X).toENat = n` gives a
finite-dimensional space of `finrank` `n`. -/
theorem finite_and_finrank_eq_of_toENat_rank {X : Type*} [AddCommGroup X] [Module ℝ X] (n : ℕ)
    (hX : (Module.rank ℝ X).toENat = n) :
    Module.Finite ℝ X ∧ Module.finrank ℝ X = n := by
  have h : Module.rank ℝ X = n := Cardinal.toENat_eq_natCast.1 hX
  exact ⟨Module.finite_of_rank_eq_nat h, Module.finrank_eq_of_rank_eq h⟩

/-- `l02:lem:extend` In a space of dimension `n < ∞`, independent `u₁, …, u_k` extend by some
`v₁, …, v_{n-k}` to a basis `u₁, …, u_k, v₁, …, v_{n-k}`.
DECISION: the extended list is `Fin.append u v`; `n - k` is natural subtraction (`k ≤ n` follows
from independence). -/
theorem exists_extend_to_basis {X : Type*} [AddCommGroup X] [Module ℝ X] (n : ℕ)
    (hX : (Module.rank ℝ X).toENat = n) {k : ℕ}
    (u : Fin k → X) (hu : LinearIndependent ℝ u) :
    ∃ v : Fin (n - k) → X, LinearIndependent ℝ (Fin.append u v) ∧
      Submodule.span ℝ (Set.range (Fin.append u v)) = ⊤ := by
  obtain ⟨hfin, hn⟩ := finite_and_finrank_eq_of_toENat_rank n hX
  have hk : k ≤ n := by simpa [hn] using hu.fintype_card_le_finrank
  set W := Submodule.span ℝ (Set.range u)
  obtain ⟨C, hC⟩ := W.exists_isCompl
  have hW : Module.finrank ℝ W = k := by
    rw [finrank_span_eq_card hu, Fintype.card_fin]
  have hCdim : Module.finrank ℝ C = n - k := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let b := Module.finBasisOfFinrankEq ℝ C hCdim
  refine ⟨fun i => (b i : X), ?_⟩
  have hspan : Submodule.span ℝ (Set.range (Fin.append u fun i => (b i : X))) = ⊤ := by
    rw [eq_top_iff, ← hC.codisjoint.eq_top, sup_le_iff]
    constructor
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩
    · intro x hx
      have hx' : (⟨x, hx⟩ : C) ∈ Submodule.span ℝ (Set.range b) := by
        rw [b.span_eq]; trivial
      have := Submodule.apply_mem_span_image_of_mem_span C.subtype hx'
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Fin.natAdd _ i, Fin.append_right _ _ _⟩
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_, hspan⟩
  rw [Fintype.card_fin, hn]
  omega

/-- Helper (no book label, `l02:thm:ranknullity`): in a finite-dimensional space, the `toENat`
dimension is the `finrank`. -/
theorem toENat_rank_eq_finrank (X : Type*) [AddCommGroup X] [Module ℝ X]
    [Module.Finite ℝ X] : (Module.rank ℝ X).toENat = (Module.finrank ℝ X : ℕ∞) :=
  Cardinal.toENat_eq_natCast.2 (Module.finrank_eq_rank ℝ X).symm

/-- `l02:thm:ranknullity` If `dim X < ∞`, then
`rank L + nullity L = dim ℛ(L) + dim 𝒩(L) = dim X`. -/
theorem rank_add_nullity {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) (hX : (Module.rank ℝ X).toENat < ⊤) :
    (Module.rank ℝ (LinearMap.range L)).toENat + (Module.rank ℝ (LinearMap.ker L)).toENat =
      (Module.rank ℝ X).toENat := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hX.ne
  have := (finite_and_finrank_eq_of_toENat_rank n hn.symm).1
  rw [toENat_rank_eq_finrank, toENat_rank_eq_finrank,
    toENat_rank_eq_finrank, ← L.finrank_range_add_finrank_ker]
  norm_cast

/-- `l02:cor:ranknullity` (part: (i)–(iii)) For `A ∈ ℝ^{m×n}` as a map `ℝⁿ → ℝᵐ`:
`rank A ≤ min{m, n}`; if `n > m` then `𝒩(A) ≠ {0}` and `A` is not injective; if `m > n` then
`ℛ(A) ≠ ℝᵐ` and `A` is not surjective. -/
theorem matrix_rank_consequences {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank ≤ min m n ∧
    (m < n → (LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) ≠ {0} ∧
      ¬Function.Injective (fun x : Fin n → ℝ => A *ᵥ x)) ∧
    (n < m → (LinearMap.range A.mulVecLin : Set (Fin m → ℝ)) ≠ Set.univ ∧
      ¬Function.Surjective (fun x : Fin n → ℝ => A *ᵥ x)) := by
  have hm : A.rank ≤ m := by simpa using A.rank_le_card_height
  have hn : A.rank ≤ n := by simpa using A.rank_le_card_width
  have hrn := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn
  have hr : A.rank = Module.finrank ℝ (LinearMap.range A.mulVecLin) := rfl
  refine ⟨le_min hm hn, fun hmn => ?_, fun hnm => ?_⟩
  · have hinj : ¬Function.Injective (fun x : Fin n → ℝ => A *ᵥ x) := by
      intro h
      have hk : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 h
      rw [hk, finrank_bot] at hrn
      omega
    refine ⟨fun h => hinj ?_, hinj⟩
    exact (injective_iff_ker_eq_zero A.mulVecLin).2 h
  · have hsurj : ¬Function.Surjective (fun x : Fin n → ℝ => A *ᵥ x) := by
      intro h
      have hk : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.2 h
      rw [hk, finrank_top, Module.finrank_fin_fun] at hr
      omega
    refine ⟨fun h => hsurj ?_, hsurj⟩
    exact (surjective_iff_book A.mulVecLin).2 h

/-- `l02:cor:ranknullity` (part: (iv)) A square matrix is injective iff it is surjective.
DECISION: `m = n` is stated for a square `A ∈ ℝ^{n×n}` (the types `Fin m`, `Fin n` must agree). -/
theorem square_injective_iff_surjective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (fun x : Fin n → ℝ => A *ᵥ x) ↔
      Function.Surjective (fun x : Fin n → ℝ => A *ᵥ x) :=
  A.mulVecLin.injective_iff_surjective

/-- Helper (no book label, l02:thm:matrixrep): coordinates in a linearly independent family are
unique. -/
theorem eq_of_sum_smul_eq_of_linearIndependent {V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    {v : Fin k → V}
    (hv : LinearIndependent ℝ v) {β γ : Fin k → ℝ} (h : ∑ i, β i • v i = ∑ i, γ i • v i) :
    β = γ := by
  have h0 := Fintype.linearIndependent_iff.mp hv (β - γ)
    (by simp [sub_smul, Finset.sum_sub_distrib, h])
  funext i
  simpa [sub_eq_zero] using h0 i

/-- Helper (no book label, l02:thm:matrixrep): if `T` represents the family `v` in the family
`w` (`vᵢ = ∑ₖ Tₖᵢwₖ`), the vector with coordinates `α` in `v` has coordinates `Tα` in `w`. -/
theorem sum_smul_eq_sum_mulVec_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (v : Fin k → V) (w : Fin l → V) (T : Matrix (Fin l) (Fin k) ℝ)
    (h : ∀ i, v i = ∑ j, T j i • w j) (α : Fin k → ℝ) :
    ∑ i, α i • v i = ∑ j, (T *ᵥ α) j • w j := by
  simp_rw [h, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

/-- Helper (no book label, l02:thm:matrixrep): if `A` represents `L` in `x`, `y`, then
`L(∑ⱼ αⱼxⱼ) = ∑ᵢ (Aα)ᵢyᵢ`. -/
theorem map_sum_smul_eq_sum_mulVec_smul {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] {m n : ℕ} (L : X →ₗ[ℝ] Y) (x : Fin n → X) (y : Fin m → Y)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • y i) (α : Fin n → ℝ) :
    L (∑ j, α j • x j) = ∑ i, (A *ᵥ α) i • y i := by
  rw [map_sum]
  simp_rw [map_smul]
  exact sum_smul_eq_sum_mulVec_smul (fun j => L (x j)) y A hA α

/-- `l02:thm:matrixrep` Let `x₁, …, xₙ` be a basis of `X`, `y₁, …, y_m` a basis of `Y`, and `A`
the matrix whose `j`-th column holds the coordinates of `L(xⱼ)` in the basis `y`. If `x` has
coordinates `α` and `L(x)` has coordinates `β`, then `β = Aα`.
DECISION: "`x` has coordinates `α`" is `x = ∑ⱼ αⱼxⱼ`; "the `j`-th column holds the coordinates of
`L(xⱼ)`" is `L(xⱼ) = ∑ᵢ Aᵢⱼyᵢ`. -/
theorem matrix_representation {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] {m n : ℕ} (L : X →ₗ[ℝ] Y) (x : Fin n → X) (y : Fin m → Y)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hy : LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • y i)
    (α : Fin n → ℝ) (β : Fin m → ℝ) (hβ : L (∑ j, α j • x j) = ∑ i, β i • y i) :
    β = A *ᵥ α := by
  -- the hypothesis that `x` is a basis is not needed
  have _ := hx
  rw [map_sum_smul_eq_sum_mulVec_smul L x y A hA α] at hβ
  exact (eq_of_sum_smul_eq_of_linearIndependent hy.1 hβ).symm

/-- Helper (no book label, l02:pro:matprod): representations compose: if `uᵢ = ∑ₖ Pₖᵢvₖ` and
`vₖ = ∑ₗ Qₗₖwₗ`, then `uᵢ = ∑ₗ (QP)ₗᵢwₗ`. -/
theorem representation_trans {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c : ℕ}
    (u : Fin a → V) (v : Fin b → V) (w : Fin c → V) (P : Matrix (Fin b) (Fin a) ℝ)
    (Q : Matrix (Fin c) (Fin b) ℝ) (hP : ∀ i, u i = ∑ k, P k i • v k)
    (hQ : ∀ k, v k = ∑ l, Q l k • w l) (i : Fin a) :
    u i = ∑ l, (Q * P) l i • w l := by
  rw [hP i, sum_smul_eq_sum_mulVec_smul v w Q hQ]
  congr 1

/-- Helper (no book label, l02:pro:matprod): applying a linear map to a representation. -/
theorem representation_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {a b : ℕ} (L : V →ₗ[ℝ] W) (u : Fin a → V) (v : Fin b → V) (P : Matrix (Fin b) (Fin a) ℝ)
    (hP : ∀ i, u i = ∑ k, P k i • v k) (i : Fin a) :
    L (u i) = ∑ k, P k i • L (v k) := by
  simp [hP i, map_sum, map_smul]

/-- `l02:pro:matprod` If `A` represents `L : X → Y` (bases `x`, `y`) and `B` represents
`M : Y → Z` (bases `y`, `z`), then `BA` represents `M ∘ L` in the bases `x`, `z`, and it is the
only matrix that does. -/
theorem matrix_representation_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] {m n p : ℕ} (L : X →ₗ[ℝ] Y) (M : Y →ₗ[ℝ] Z)
    (x : Fin n → X)
    (y : Fin m → Y) (z : Fin p → Z)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hy : LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤)
    (hz : LinearIndependent ℝ z ∧ Submodule.span ℝ (Set.range z) = ⊤)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • y i)
    (B : Matrix (Fin p) (Fin m) ℝ) (hB : ∀ j, M (y j) = ∑ i, B i j • z i) :
    (∀ j, (M ∘ₗ L) (x j) = ∑ i, (B * A) i j • z i) ∧
      ∀ C : Matrix (Fin p) (Fin n) ℝ, (∀ j, (M ∘ₗ L) (x j) = ∑ i, C i j • z i) → C = B * A := by
  -- the hypotheses that `x`, `y` are bases are not needed
  have _ := hx
  have _ := hy
  have hML : ∀ j, (M ∘ₗ L) (x j) = ∑ i, (B * A) i j • z i := fun j =>
    representation_trans (fun j => (M ∘ₗ L) (x j)) (fun i => M (y i)) z A B
      (fun j => representation_map M (fun j => L (x j)) y A hA j) hB j
  refine ⟨hML, fun C hC => ?_⟩
  ext i j
  have := eq_of_sum_smul_eq_of_linearIndependent hz.1 ((hC j).symm.trans (hML j))
  exact congrFun this i

/-- Helper (no book label, l02:thm:cob): every family is represented in itself by `1`. -/
theorem representation_one {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℕ} (u : Fin a → V)
    (i : Fin a) : u i = ∑ k, (1 : Matrix (Fin a) (Fin a) ℝ) k i • u k := by
  simp [Matrix.one_apply]

/-- Helper (no book label, l02:thm:cob): if `x` is a basis and `xh` is a family with
`xᵢ = ∑ₖ Tₖᵢ xhₖ`, then some `T'` with `T'T = 1` represents `xh` in `x`. -/
theorem exists_representation_left_inv {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℕ} (x xh : Fin
    a → V)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (T : Matrix (Fin a) (Fin a) ℝ) (hT : ∀ i, x i = ∑ k, T k i • xh k) :
    ∃ T' : Matrix (Fin a) (Fin a) ℝ, (∀ k, xh k = ∑ l, T' l k • x l) ∧ T' * T = 1 := by
  have hmem : ∀ k, ∃ c : Fin a → ℝ, ∑ l, c l • x l = xh k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hx.2 ▸ Submodule.mem_top)
  choose c hc using hmem
  refine ⟨Matrix.of fun l k => c k l, fun k => by simp [hc], ?_⟩
  have hT' : ∀ k, xh k = ∑ l, (Matrix.of fun l k => c k l) l k • x l := fun k => by simp [hc]
  ext l i
  have h1 := representation_trans x xh x T _ hT hT' i
  have h2 := eq_of_sum_smul_eq_of_linearIndependent hx.1 (h1.symm.trans (representation_one x i))
  exact congrFun h2 l

/-- `l02:thm:cob` (part: general) Keep `L` and change bases `x → x̂` in `X`, `y → ŷ` in `Y`, with
`T`, `S` converting old coordinates to new (`i`-th column of `T` = new coordinates of `xᵢ`, of `S`
= new coordinates of `yᵢ`; so `α̂ = Tα`, `β̂ = Sβ`). Then `T`, `S` are invertible and the
representation of `L` in the new bases is `Â = SAT⁻¹`.
DECISION: the setup ("the notation above", §2.4 prose) is part of the hypotheses: `xᵢ = ∑ₖ Tₖᵢx̂ₖ`,
`yᵢ = ∑ₖ Sₖᵢŷₖ`; invertibility of `T` and `S` (stated in the prose) is a claim, which also guards
`T⁻¹` against Mathlib's junk inverse. -/
theorem change_of_basis {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {m n : ℕ} (L : X →ₗ[ℝ] Y) (x xh : Fin n → X) (y yh : Fin m → Y)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hxh : LinearIndependent ℝ xh ∧ Submodule.span ℝ (Set.range xh) = ⊤)
    (hy : LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤)
    (hyh : LinearIndependent ℝ yh ∧ Submodule.span ℝ (Set.range yh) = ⊤)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • y i)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : ∀ i, x i = ∑ k, T k i • xh k)
    (S : Matrix (Fin m) (Fin m) ℝ) (hS : ∀ i, y i = ∑ k, S k i • yh k) :
    IsUnit T.det ∧ IsUnit S.det ∧
    (∀ α : Fin n → ℝ, ∑ j, α j • x j = ∑ k, (T *ᵥ α) k • xh k) ∧
    (∀ β : Fin m → ℝ, ∑ i, β i • y i = ∑ k, (S *ᵥ β) k • yh k) ∧
    ∀ j, L (xh j) = ∑ i, (S * A * T⁻¹) i j • yh i := by
  -- the hypotheses that `xh`, `yh` are bases are not needed (they follow)
  have _ := hxh
  have _ := hyh
  obtain ⟨T', hT', hT'T⟩ := exists_representation_left_inv x xh hx T hT
  obtain ⟨S', -, hS'S⟩ := exists_representation_left_inv y yh hy S hS
  have hinv : T⁻¹ = T' := Matrix.inv_eq_left_inv hT'T
  refine ⟨Matrix.isUnit_det_of_left_inverse hT'T, Matrix.isUnit_det_of_left_inverse hS'S,
    sum_smul_eq_sum_mulVec_smul x xh T hT, sum_smul_eq_sum_mulVec_smul y yh S hS, fun j => ?_⟩
  rw [hinv]
  have h3 := representation_trans (fun j => L (xh j)) y yh (A * T') S
    (fun j => representation_trans (fun j => L (xh j)) (fun l => L (x l)) y T' A
      (representation_map L xh x T' hT') hA j) hS j
  simpa [Matrix.mul_assoc] using h3

/-- `l02:thm:cob` (part: similarity) For `L : X → X` with the same basis on both sides (`S = T`),
the new representation is the similarity transformation `Â = TAT⁻¹` (`T` invertible, as in the
general part). -/
theorem similarity_transformation {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ} (L : X →ₗ[ℝ] X)
    (x xh : Fin n → X)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hxh : LinearIndependent ℝ xh ∧ Submodule.span ℝ (Set.range xh) = ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • x i)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : ∀ i, x i = ∑ k, T k i • xh k) :
    IsUnit T.det ∧ ∀ j, L (xh j) = ∑ i, (T * A * T⁻¹) i j • xh i := by
  obtain ⟨h1, -, -, -, h5⟩ := change_of_basis L x xh x xh hx hxh hx hxh A hA T hT T hT
  exact ⟨h1, h5⟩

/-- Helper (no book label, l02:pro:rankinvariant): the basis `x` as a coordinate equivalence
`ℝⁿ ≃ X`, `α ↦ ∑ⱼ αⱼxⱼ`. -/
noncomputable def coordEquiv {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℕ}
    (x : Fin a → V) (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤) :
    (Fin a → ℝ) ≃ₗ[ℝ] V :=
  (Module.Basis.mk hx.1 hx.2.ge).equivFun.symm

/-- Helper (no book label, l02:pro:rankinvariant): `coordEquiv x hx α = ∑ⱼ αⱼxⱼ`. -/
theorem coordEquiv_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℕ}
    (x : Fin a → V) (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (α : Fin a → ℝ) : coordEquiv x hx α = ∑ j, α j • x j := by
  simp [coordEquiv, Module.Basis.equivFun_symm_apply]

/-- Helper (no book label, l02:pro:rankinvariant): if `A` represents `L` in the bases `x`, `y`,
then `L = ey ∘ A ∘ ex⁻¹` for the coordinate equivalences. -/
theorem eq_coordEquiv_comp_mulVecLin_comp_symm {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y]
    [Module ℝ Y] {m n : ℕ} (L : X →ₗ[ℝ] Y) (x : Fin n → X) (y : Fin m → Y)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hy : LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • y i) :
    L = (coordEquiv y hy : (Fin m → ℝ) →ₗ[ℝ] Y) ∘ₗ A.mulVecLin ∘ₗ
      ((coordEquiv x hx).symm : X →ₗ[ℝ] (Fin n → ℝ)) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨α, rfl⟩ := (coordEquiv x hx).surjective v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Matrix.mulVecLin_apply]
  rw [coordEquiv_apply, coordEquiv_apply, map_sum_smul_eq_sum_mulVec_smul L x y A hA]

/-- Helper (no book label, l02:pro:rankinvariant): a linear equivalence preserves the dimension
(`toENat` of the rank) of a submodule. -/
theorem toENat_rank_map_linearEquiv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (e : V ≃ₗ[ℝ] W) (q : Submodule ℝ V) :
    (Module.rank ℝ (q.map (e : V →ₗ[ℝ] W))).toENat = (Module.rank ℝ q).toENat := by
  have h := congrArg Cardinal.toENat
    (Submodule.equivMapOfInjective (e : V →ₗ[ℝ] W) e.injective q).lift_rank_eq
  simpa only [Cardinal.toENat_lift] using h.symm

/-- Helper (no book label, l02:pro:rankinvariant): `rank` of a matrix as a `toENat` rank of its
range. -/
theorem toENat_rank_range_mulVecLin {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    (Module.rank ℝ (LinearMap.range A.mulVecLin)).toENat = A.rank := by
  rw [Matrix.rank, ← Module.finrank_eq_rank, Cardinal.toENat_nat]

/-- `l02:pro:rankinvariant` (part: representation) If `A` represents `L` in the bases `x`, `y`, the
coordinate maps carry `𝒩(L)` onto `𝒩(A)` and `ℛ(L)` onto `ℛ(A)`, so `rank L = rank A` and
`nullity L = nullity A`.
DECISION: "the coordinate map carries `𝒩(L)` onto `𝒩(A)`" is: `∑ⱼ αⱼxⱼ ∈ 𝒩(L) ↔ α ∈ 𝒩(A)` for
every `α` (the coordinate map is the inverse of `α ↦ ∑ⱼ αⱼxⱼ`, a bijection for a basis);
likewise for the range with the basis `y`. -/
theorem rank_nullity_basis_independent {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] {m n : ℕ} (L : X →ₗ[ℝ] Y) (x : Fin n → X) (y : Fin m → Y)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hy : LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • y i) :
    (∀ α : Fin n → ℝ, ∑ j, α j • x j ∈ LinearMap.ker L ↔ α ∈ LinearMap.ker A.mulVecLin) ∧
    (∀ β : Fin m → ℝ, ∑ i, β i • y i ∈ LinearMap.range L ↔ β ∈ LinearMap.range A.mulVecLin) ∧
    (Module.rank ℝ (LinearMap.range L)).toENat = A.rank ∧
    (Module.rank ℝ (LinearMap.ker L)).toENat =
      (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat := by
  set ex := coordEquiv x hx
  set ey := coordEquiv y hy
  have hL := eq_coordEquiv_comp_mulVecLin_comp_symm L x y hx hy A hA
  have hrange : LinearMap.range L = (LinearMap.range A.mulVecLin).map (ey : _ →ₗ[ℝ] Y) := by
    rw [hL, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearEquiv.range ex.symm)]
  have hker : LinearMap.ker L = (LinearMap.ker A.mulVecLin).map (ex : _ →ₗ[ℝ] X) := by
    rw [hL, LinearEquiv.ker_comp, LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm,
      LinearEquiv.symm_symm]
  refine ⟨fun α => ?_, fun β => ?_, ?_, ?_⟩
  · rw [← coordEquiv_apply x hx α, hker, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
  · rw [← coordEquiv_apply y hy β, hrange, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply]
  · rw [hrange, toENat_rank_map_linearEquiv, toENat_rank_range_mulVecLin]
  · rw [hker, toENat_rank_map_linearEquiv]

/-- Helper (no book label, l02:pro:rankinvariant): rank–nullity for a matrix,
`nullity A = n - rank A`. -/
theorem toENat_rank_ker_mulVecLin {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat = ((b - A.rank : ℕ) : ℕ∞) := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h
  rw [← Module.finrank_eq_rank, Cardinal.toENat_nat, Matrix.rank]
  congr 1
  omega

/-- `l02:pro:rankinvariant` (part: invertible `S`, `T`) `rank(SAT⁻¹) = rank A` and
`nullity(SAT⁻¹) = nullity A`. -/
theorem rank_nullity_equiv_invariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S.det)
    (hT : IsUnit T.det) :
    (S * A * T⁻¹).rank = A.rank ∧
    (Module.rank ℝ (LinearMap.ker (S * A * T⁻¹).mulVecLin)).toENat =
      (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat := by
  have hr : (S * A * T⁻¹).rank = A.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det T hT),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hS]
  exact ⟨hr, by rw [toENat_rank_ker_mulVecLin, toENat_rank_ker_mulVecLin, hr]⟩

/-- `l02:thm:fundamental` For `y = L(x)`: (i) a solution exists iff `y ∈ ℛ(L)`; (ii) if `x₀` is a
solution, the solutions are `x₀ + 𝒩(L)`; (iii) a solution, when one exists, is unique iff
`𝒩(L) = {0}`; (iv) if `𝒩(L) ≠ {0}` and a solution exists, there are infinitely many. -/
theorem fundamental_linear_equation {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (L : X →ₗ[ℝ] Y) (y : Y) :
    ((∃ x, L x = y) ↔ y ∈ LinearMap.range L) ∧
    (∀ x₀ : X, L x₀ = y → {x | L x = y} = {x | ∃ z ∈ LinearMap.ker L, x = x₀ + z}) ∧
    ((∃ x, L x = y) → ((∃! x, L x = y) ↔ (LinearMap.ker L : Set X) = {0})) ∧
    ((LinearMap.ker L : Set X) ≠ {0} → (∃ x, L x = y) → {x | L x = y}.Infinite) := by
  refine ⟨LinearMap.mem_range.symm, fun x₀ hx₀ => ?_, fun ⟨x₀, hx₀⟩ => ⟨fun h => ?_, fun h => ?_⟩,
    fun hker ⟨x₀, hx₀⟩ => ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, LinearMap.mem_ker]
    constructor
    · intro hx
      exact ⟨x - x₀, by simp [hx, hx₀], by abel⟩
    · rintro ⟨z, hz, rfl⟩
      simp [hz, hx₀]
  · ext z
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_singleton_iff]
    refine ⟨fun hz => ?_, fun hz => by simp [hz]⟩
    have h1 := h.unique (show L (x₀ + z) = y by simp [hz, hx₀]) hx₀
    simpa using h1
  · refine ⟨x₀, hx₀, fun x hx => ?_⟩
    have : x - x₀ ∈ (LinearMap.ker L : Set X) := by simp [hx, hx₀]
    rw [h, Set.mem_singleton_iff, sub_eq_zero] at this
    exact this
  · obtain ⟨z, hz, hz0⟩ : ∃ z ∈ (LinearMap.ker L : Set X), z ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hker (Set.eq_singleton_iff_unique_mem.mpr ⟨by simp, hcon⟩)
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℝ => x₀ + t • z) ?_ ?_
    · intro a b hab
      exact smul_left_injective ℝ hz0 (add_left_cancel hab)
    · intro t
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hz
      simp [hz, hx₀]

end LinearSystems

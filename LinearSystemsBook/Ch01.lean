/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystemsBook.Ch13
import LinearSystems.Model.LTI
import LinearSystems.Foundations.OperatorNorm

/-!
# Chapter 1 — Introduction to Vector Spaces

Every mathematical assertion inside a labeled result
of Ch. 1 has a Lean statement. `dims_ode` (l01:ex:dims (e)) uses `l07:thm:zi` and
`l07:thm:forced`, proved in Ch. 7.

Every result is proved. Every declaration carries its book label, a part note where one result maps
to several declarations, and its DECISIONs.

Where a book definition matches a Mathlib notion the statements use Mathlib's notion, and the
definition's own declaration states the match:
vector space = `[AddCommGroup X] [Module ℝ X]`, subspace = carrier of a `Submodule`,
linear independence = `LinearIndependent`, span = `Submodule.span`, dimension =
`(Module.rank ℝ X).toENat`, basis = independent and spanning (`Module.Basis`),
complementary = `IsCompl`, norm = `Seminorm` vanishing only at `0`,
inner product = `InnerProductSpace.Core` (and `InnerProductSpace` for the theorems),
orthonormal = `Orthonormal`, Gram–Schmidt = `gramSchmidt`.
Standing assumption of the chapter (from l01:ex:subR2 on): `X` is the ambient vector space and
`Y` the candidate subspace.

The dictionary definitions these use (`IsVectorSpace`, `IsSubspace`, `IsNorm`,
`IsInnerProduct`, `odeSolutions`) were approved with them; `IsNorm` is in the library
(`Foundations/OperatorNorm`), the others are defined in this file.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Polynomial InnerProductSpace

namespace LinearSystemsBook.Ch01

open LinearSystemsBook.Ch13 LinearSystems

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Dictionary definitions -/

section Definitions

variable {n : ℕ}

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

/-- Dictionary entry `isVectorSpace` (book l01:def:vs): the book's axioms (A1)–(A8) for an
addition `add`, a real scalar multiplication `smul` and a zero vector `zero` on a type `X`.
Closure is built into the types of `add` and `smul`, as in the book.
DECISION: drafts use Mathlib's `[AddCommGroup X] [Module ℝ X]` for "a vector space"; this
predicate exists only to state the book's definition and its match with Mathlib
(`Ch01.isVectorSpace_of_module`, `Ch01.module_of_isVectorSpace`). -/
def IsVectorSpace {X : Type*} (add : X → X → X) (smul : ℝ → X → X) (zero : X) : Prop :=
  (∀ x y, add x y = add y x) ∧
  (∀ x y z, add (add x y) z = add x (add y z)) ∧
  (∀ x, add zero x = x) ∧
  (∀ x, ∃ y, add x y = zero) ∧
  (∀ (a b : ℝ) x, smul (a * b) x = smul a (smul b x)) ∧
  (∀ (a : ℝ) x y, smul a (add x y) = add (smul a x) (smul a y)) ∧
  (∀ (a b : ℝ) x, smul (a + b) x = add (smul a x) (smul b x)) ∧
  (∀ x, smul 1 x = x)

/-- Dictionary entry `isSubspace` (book l01:def:subspace): `Y ⊆ X` is itself a vector space
under the operations of `X`: the operations of `X` map `Y` into `Y`, and with them (and the
zero of `X`) `Y` satisfies (A1)–(A8).
DECISION: the zero vector of `Y` is the zero of `X` (any additive identity of `Y` equals it, by
cancellation in `X`). Drafts use Mathlib's `∃ S : Submodule ℝ X, (S : Set X) = Y`; the match is
`Ch01.isSubspace_iff_submodule`. -/
def IsSubspace {X : Type*} [AddCommGroup X] [Module ℝ X] (Y : Set X) : Prop :=
  ∃ (hadd : ∀ y ∈ Y, ∀ z ∈ Y, y + z ∈ Y) (hsmul : ∀ (a : ℝ), ∀ y ∈ Y, a • y ∈ Y)
    (h0 : (0 : X) ∈ Y),
    IsVectorSpace (fun y z : Y => (⟨y + z, hadd y y.2 z z.2⟩ : Y))
      (fun a y => (⟨a • (y : X), hsmul a y y.2⟩ : Y)) ⟨0, h0⟩

-- `IsNorm` (l01:def:norm) moved verbatim to the library, `LinearSystems.IsNorm` in
-- `LinearSystems/Foundations/OperatorNorm.lean` (library results use it).

/-- Dictionary entry `isInnerProduct` (book l01:def:ip): the axioms (I1)–(I5) for a function
`B : X → X → ℝ`. The match with Mathlib (`InnerProductSpace.Core ℝ X`) is
`Ch01.isInnerProduct_iff_core`. -/
def IsInnerProduct {X : Type*} [AddCommGroup X] [Module ℝ X] (B : X → X → ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧ (∀ x, B x x = 0 ↔ x = 0) ∧
  (∀ x y (a : ℝ), B x (a • y) = a * B x y) ∧ ∀ x y z, B x (y + z) = B x y + B x z

/-- Dictionary entry `odeSolutions` (book l01:ex:ode): the solutions `x : [0, ∞) → ℝⁿ` of
`ẋ = Ax`: differentiable, with `ẋ(t) = Ax(t)` for every `t ≥ 0`.
DECISION: `[0, ∞)` is the subtype `Set.Ici 0`, so two solutions are equal iff they agree on
`[0, ∞)`; the derivative is that of the extension `Set.IciExtend x` within `[0, ∞)` (one-sided
at `t = 0`, two-sided for `t > 0`). -/
def odeSolutions (A : Matrix (Fin n) (Fin n) ℝ) : Set (Set.Ici (0 : ℝ) → Fin n → ℝ) :=
  {x | ∀ t : Set.Ici (0 : ℝ), HasDerivWithinAt (Set.IciExtend x) (A *ᵥ x t) (Set.Ici 0) t}

end Definitions

/-- Helper (no book label, l01:ex:subR2): the line `span{v}` is `{tv | t ∈ ℝ}`. -/
lemma ch01_coe_span_singleton {k : ℕ} (v : Fin k → ℝ) :
    ((Submodule.span ℝ {v} : Submodule ℝ (Fin k → ℝ)) : Set (Fin k → ℝ)) =
      {x | ∃ t : ℝ, x = t • v} := by
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_ofPred_eq, eq_comm]

/-- Helper (no book label, l01:ex:subR2): a subspace of `ℝᵏ` of dimension `1` is a line
`{tv | t ∈ ℝ}` with `v ≠ 0`. -/
lemma ch01_line_of_finrank_one {k : ℕ} (S : Submodule ℝ (Fin k → ℝ))
    (h : Module.finrank ℝ S = 1) :
    ∃ v : Fin k → ℝ, v ≠ 0 ∧ (S : Set (Fin k → ℝ)) = {x | ∃ t : ℝ, x = t • v} := by
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp h
  refine ⟨v, fun h0 => hv (Subtype.ext h0), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hspan ⟨x, hx⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · rintro ⟨t, rfl⟩
    exact S.smul_mem t v.2

/-- Helper (no book label, l01:ex:subR2): the plane `span{v, w}` is `{sv + tw | s, t ∈ ℝ}`. -/
lemma ch01_coe_span_pair {k : ℕ} (v w : Fin k → ℝ) :
    ((Submodule.span ℝ {v, w} : Submodule ℝ (Fin k → ℝ)) : Set (Fin k → ℝ)) =
      {x | ∃ s t : ℝ, x = s • v + t • w} := by
  ext x
  simp only [SetLike.mem_coe, Submodule.mem_span_pair, Set.mem_ofPred_eq, eq_comm]

/-- Helper (no book label, l01:ex:subR2): a subspace of `ℝᵏ` of dimension `2` is a plane
`{sv + tw | s, t ∈ ℝ}` with `v, w` linearly independent. -/
lemma ch01_plane_of_finrank_two {k : ℕ} (S : Submodule ℝ (Fin k → ℝ))
    (h : Module.finrank ℝ S = 2) :
    ∃ v w : Fin k → ℝ, LinearIndependent ℝ ![v, w] ∧
      (S : Set (Fin k → ℝ)) = {x | ∃ s t : ℝ, x = s • v + t • w} := by
  let b := Module.finBasisOfFinrankEq ℝ S h
  refine ⟨b 0, b 1, ?_, ?_⟩
  · have he : ![(b 0 : Fin k → ℝ), b 1] = S.subtype ∘ b := by
      ext i : 1
      fin_cases i <;> rfl
    rw [he]
    exact b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  · ext x
    constructor
    · intro hx
      refine ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, ?_⟩
      have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      rw [Fin.sum_univ_two] at h
      exact h.symm
    · rintro ⟨s, t, rfl⟩
      exact S.add_mem (S.smul_mem s (b 0).2) (S.smul_mem t (b 1).2)

/-- Helper (no book label, l01:pro:sumint): the book's sum `Y₁ + Y₂ = {y₁ + y₂}` is the carrier
of Mathlib's `Y₁ ⊔ Y₂`. -/
lemma sumSet_eq_sup {X : Type*} [AddCommGroup X] [Module ℝ X] (Y₁ Y₂ : Submodule ℝ X) :
    {x | ∃ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, x = y₁ + y₂} = ((Y₁ ⊔ Y₂ : Submodule ℝ X) : Set X) := by
  ext x
  rw [SetLike.mem_coe, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h.symm⟩,
    fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h.symm⟩⟩

/-- Helper (no book label, l01:ex:dims (d)): for `v ≠ 0`, the functions `t ↦ tʲ v`
(`j < m`) on `[0, 1]` are linearly independent. -/
lemma ch01_linearIndependent_pow_smul {n : ℕ} (m : ℕ) (v : Fin n → ℝ) (hv : v ≠ 0) :
    LinearIndependent ℝ (fun j : Fin m => fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ (j : ℕ) • v) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let p : ℝ[X] := ∑ j : Fin m, Polynomial.C (g j) * Polynomial.X ^ (j : ℕ)
  have hroot : ∀ t ∈ Set.Icc (0 : ℝ) 1, p.IsRoot t := by
    intro t ht
    have h := congrFun (congrFun hg ⟨t, ht⟩) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have h' : (∑ j : Fin m, g j * t ^ (j : ℕ)) * v i = 0 := by
      rw [Finset.sum_mul]
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp [p, Polynomial.IsRoot, Polynomial.eval_finsetSum, (mul_eq_zero.mp h').resolve_right hi]
  have hp : p = 0 := p.eq_zero_of_infinite_isRoot
    ((Set.Icc_infinite (zero_lt_one' ℝ)).mono fun t ht => hroot t ht)
  intro j
  have h := congrArg (fun q : Polynomial ℝ => q.coeff (j : ℕ)) hp
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Fin.val_inj] using h

/-- Helper (no book label, l01:ex:normsRn): the dot-product 2-norm `√(x ⬝ᵥ x)` is the norm of
`x` in `EuclideanSpace ℝ (Fin n)`. -/
lemma l01_sqrt_dot_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    Real.sqrt (x ⬝ᵥ x) = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

/-- Helper (no book label, l01:ex:ipfun): a continuous nonnegative function with zero integral
over `[0, 1]` vanishes on `[0, 1]`. -/
lemma l01_eq_zero_of_integral_eq_zero {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
    (hI : ∫ t in (0 : ℝ)..1, g t = 0) : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
  intro t ht
  by_contra hne
  have hopen : IsOpen (Function.support g) := hg.isOpen_support
  have hmem : t ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
  obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 hmem _ hopen (Function.mem_support.2 hne)
  have hm : 0 < volume (Function.support g ∩ Set.Ioc 0 1) := by
    have : 0 < volume (Function.support g ∩ Set.Ioo 0 1) :=
      (hopen.inter isOpen_Ioo).measure_pos volume ⟨s, hs1, hs2⟩
    exact this.trans_le (measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  have := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall h0) (hg.intervalIntegrable 0 1)).2 ⟨zero_lt_one, hm⟩
  linarith

/-- Helper (no book label, l01:ex:normsfun): a norm on `ℝⁿ` (axioms (N1)–(N4)) is continuous;
it is Lipschitz for the sup norm with constant `∑ᵢ N(eᵢ)`. -/
lemma l01_isNorm_continuous {n : ℕ} (N : (Fin n → ℝ) → ℝ) (hN : IsNorm N) : Continuous N := by
  obtain ⟨h0, hdef, hsm, htri⟩ := hN
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ),
      N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [(hdef 0).2 rfl]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (htri _ _).trans (by linarith)
  have hb : ∀ z : Fin n → ℝ, N z ≤ (∑ i, N (Pi.single i 1)) * ‖z‖ := by
    intro z
    have hz : ∑ i, z i • (Pi.single i 1 : Fin n → ℝ) = z := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc N z = N (∑ i, z i • (Pi.single i 1 : Fin n → ℝ)) := by rw [hz]
      _ ≤ ∑ i, N (z i • (Pi.single i 1 : Fin n → ℝ)) := hsum _ _
      _ = ∑ i, |z i| * N (Pi.single i 1) := by simp only [hsm]
      _ ≤ ∑ i, ‖z‖ * N (Pi.single i 1) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm z i) (h0 _)
      _ = (∑ i, N (Pi.single i 1)) * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
  have hneg : ∀ z, N (-z) = N z := fun z => by
    rw [show -z = (-1 : ℝ) • z by simp, hsm]; simp
  refine (LipschitzWith.of_dist_le' (K := ∑ i, N (Pi.single i 1)) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  refine (abs_sub_le_iff.2 ⟨?_, ?_⟩).trans (hb (x - y))
  · have := htri (x - y) y; simp only [sub_add_cancel] at this; linarith
  · have := htri (y - x) x; simp only [sub_add_cancel] at this
    rw [← neg_sub, hneg] at this; linarith

/-- Helper (no book label, l01:ex:normsfun): Minkowski's inequality on `[0, 1]` for continuous
real functions, `√(∫(a + b)²) ≤ √(∫a²) + √(∫b²)` (from Cauchy–Schwarz by the discriminant). -/
lemma l01_minkowski {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Real.sqrt (∫ t in (0 : ℝ)..1, (a t + b t) ^ 2) ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, a t ^ 2) + Real.sqrt (∫ t in (0 : ℝ)..1, b t ^ 2) := by
  set A := ∫ t in (0 : ℝ)..1, a t ^ 2
  set B := ∫ t in (0 : ℝ)..1, b t ^ 2
  set C := ∫ t in (0 : ℝ)..1, a t * b t
  have hI : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume 0 1 :=
    fun hg => hg.intervalIntegrable 0 1
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hexp : ∀ c : ℝ, ∫ t in (0 : ℝ)..1, (a t + c * b t) ^ 2 = A + 2 * c * C + c ^ 2 * B := by
    intro c
    rw [intervalIntegral.integral_congr (g := fun t => (a t ^ 2 + (2 * c) * (a t * b t)) +
      c ^ 2 * b t ^ 2) (fun t _ => by ring),
      intervalIntegral.integral_add (hI (by fun_prop)) (hI (by fun_prop)),
      intervalIntegral.integral_add (hI (by fun_prop)) (hI (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hCS : C ^ 2 ≤ A * B := by
    have h := discrim_le_zero (a := B) (b := 2 * C) (c := A) fun x => by
      have := intervalIntegral.integral_nonneg (a := 0) (b := 1) (μ := volume) zero_le_one
        fun t _ => sq_nonneg (a t + x * b t)
      rw [hexp] at this
      linarith [show B * (x * x) + 2 * C * x + A = A + 2 * x * C + x ^ 2 * B by ring]
    unfold discrim at h; nlinarith
  have hC : C ≤ Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul hA]
    exact (le_abs_self C).trans (Real.abs_le_sqrt hCS)
  have h1 := hexp 1
  simp only [one_mul, mul_one, one_pow] at h1
  rw [h1, Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- Helper (no book label, l01:thm:gs): Mathlib's `gramSchmidt` satisfies the book's recursion
`uⱼ = vⱼ - ∑_{i<j} ⟨vⱼ, qᵢ⟩qᵢ` with `qᵢ = gramSchmidtNormed`. -/
lemma gramSchmidt_book_rec {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k : ℕ}
    (v : Fin k → X) (j : Fin k) :
    InnerProductSpace.gramSchmidt ℝ v j =
      v j - ∑ i ∈ Finset.Iio j, ⟪v j, InnerProductSpace.gramSchmidtNormed ℝ v i⟫_ℝ •
        InnerProductSpace.gramSchmidtNormed ℝ v i := by
  conv_lhs => rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ v j).symm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [InnerProductSpace.gramSchmidtNormed, real_inner_smul_right, smul_smul,
    RCLike.ofReal_real_eq_id, id, real_inner_comm (v j)]
  congr 1
  ring

/-! ### Vector spaces -/

/-- `l01:def:vs` (part: Mathlib's vector spaces satisfy (A1)–(A8)) The addition, real scalar
multiplication and zero of a Mathlib real vector space satisfy the book's axioms (A1)–(A8).
DECISION: the book's "vector space over `ℝ`" is Mathlib's `[AddCommGroup X] [Module ℝ X]`; the
match is this theorem and `module_of_isVectorSpace`. DECISION: the book's "set" `X` is a type. -/
theorem isVectorSpace_of_module {X : Type*} [AddCommGroup X] [Module ℝ X] :
    IsVectorSpace (fun x y : X => x + y) (fun (a : ℝ) (x : X) => a • x) 0 := by
  exact ⟨add_comm, add_assoc, zero_add, fun x => ⟨-x, add_neg_cancel x⟩, mul_smul, smul_add,
    add_smul, one_smul ℝ⟩

/-- `l01:def:vs` (part: (A1)–(A8) give a Mathlib vector space) Any addition, real scalar
multiplication and zero vector on a type `X` satisfying (A1)–(A8) are the addition, scalar
multiplication and zero of a Mathlib `AddCommGroup` and `Module ℝ` structure on `X`. -/
theorem module_of_isVectorSpace {X : Type*} (add : X → X → X) (smul : ℝ → X → X) (zero : X)
    (h : IsVectorSpace add smul zero) :
    ∃ (G : AddCommGroup X) (M : letI := G; Module ℝ X),
      (letI := G; ∀ x y : X, x + y = add x y) ∧ (letI := G; (0 : X) = zero) ∧
      (letI := G; letI := M; ∀ (a : ℝ) (x : X), a • x = smul a x) := by
  obtain ⟨hc, ha, h0, hinv, hm, hd1, hd2, h1⟩ := h
  have hcancel : ∀ s, add s s = s → s = zero := by
    intro s hs
    obtain ⟨w, hw⟩ := hinv s
    calc s = add zero s := (h0 s).symm
      _ = add (add s w) s := by rw [hw]
      _ = add s (add w s) := ha _ _ _
      _ = add s (add s w) := by rw [hc w s]
      _ = add (add s s) w := (ha _ _ _).symm
      _ = zero := by rw [hs, hw]
  let neg : X → X := fun x => Classical.choose (hinv x)
  have hneg : ∀ x, add x (neg x) = zero := fun x => Classical.choose_spec (hinv x)
  let _ : Add X := ⟨add⟩
  let _ : Zero X := ⟨zero⟩
  let _ : Neg X := ⟨neg⟩
  let G : AddCommGroup X :=
    { add := add, zero := zero, neg := neg,
      add_assoc := ha, zero_add := h0,
      add_zero := fun x => (hc x zero).trans (h0 x),
      add_comm := hc,
      neg_add_cancel := fun x => (hc (neg x) x).trans (hneg x),
      nsmul := nsmulRec, zsmul := zsmulRec }
  let _ := G
  let M : Module ℝ X :=
    { smul := smul, one_smul := h1, mul_smul := hm,
      smul_zero := fun a => hcancel (smul a zero) (by rw [← hd1, h0]),
      smul_add := hd1, add_smul := hd2,
      zero_smul := fun x => hcancel (smul 0 x) (by rw [← hd2, add_zero]) }
  exact ⟨G, M, fun _ _ => rfl, rfl, fun _ _ => rfl⟩

/-- `l01:pro:consequences` From the axioms (A1)–(A8) alone: (i) the zero vector is unique (any
`z` with `z + x = x` for all `x` is `0`); (ii) additive inverses are unique; (iii) `0 · x = 0`;
(iv) `(-1) · x = -x`, i.e. `(-1) · x` is the additive inverse of `x`.
DECISION: stated for the book's raw axioms (`IsVectorSpace`), not for Mathlib's `Module`, whose
fields already include (iii). -/
theorem vs_consequences {X : Type*} (add : X → X → X) (smul : ℝ → X → X) (zero : X)
    (h : IsVectorSpace add smul zero) :
    (∀ z : X, (∀ x, add z x = x) → z = zero) ∧
    (∀ x y y' : X, add x y = zero → add x y' = zero → y = y') ∧
    (∀ x : X, smul 0 x = zero) ∧
    (∀ x y : X, add x y = zero → smul (-1) x = y) := by
  obtain ⟨hc, ha, h0, hinv, -, -, hd2, h1⟩ := h
  have huniq : ∀ x y y' : X, add x y = zero → add x y' = zero → y = y' := by
    intro x y y' hy hy'
    calc y = add zero y := (h0 y).symm
      _ = add (add x y') y := by rw [hy']
      _ = add (add y' x) y := by rw [hc x y']
      _ = add y' (add x y) := ha _ _ _
      _ = add y' zero := by rw [hy]
      _ = add zero y' := hc _ _
      _ = y' := h0 y'
  have hcancel : ∀ s, add s s = s → s = zero := by
    intro s hs
    obtain ⟨w, hw⟩ := hinv s
    calc s = add zero s := (h0 s).symm
      _ = add (add s w) s := by rw [hw]
      _ = add s (add w s) := ha _ _ _
      _ = add s (add s w) := by rw [hc w s]
      _ = add (add s s) w := (ha _ _ _).symm
      _ = zero := by rw [hs, hw]
  have h00 : ∀ x : X, smul 0 x = zero := fun x => hcancel _ (by rw [← hd2, add_zero])
  refine ⟨fun z hz => ?_, huniq, h00, fun x y hxy => huniq x _ _ ?_ hxy⟩
  · calc z = add zero z := (h0 z).symm
      _ = add z zero := hc _ _
      _ = zero := hz zero
  · calc add x (smul (-1) x) = add (smul 1 x) (smul (-1) x) := by rw [h1]
      _ = smul (1 + -1) x := (hd2 _ _ _).symm
      _ = zero := by rw [add_neg_cancel]; exact h00 x

/-- `l01:ex:Rn` `ℝⁿ` with componentwise addition and scalar multiplication and zero vector
`(0, …, 0)` is a vector space. -/
theorem Rn_isVectorSpace (n : ℕ) :
    IsVectorSpace (fun x y : Fin n → ℝ => fun i => x i + y i)
      (fun (a : ℝ) (x : Fin n → ℝ) => fun i => a * x i) (fun _ => 0) := by
  exact ⟨fun x y => funext fun i => add_comm _ _, fun x y z => funext fun i => add_assoc _ _ _,
    fun x => funext fun i => zero_add _, fun x => ⟨fun i => -x i, funext fun i => add_neg_cancel _⟩,
    fun a b x => funext fun i => mul_assoc _ _ _, fun a x y => funext fun i => mul_add _ _ _,
    fun a b x => funext fun i => add_mul _ _ _, fun x => funext fun i => one_mul _⟩

/-- `l01:ex:matrices` `ℝ^{m×n}` (in particular `ℝ^{n×n}`) with entrywise addition and scalar
multiplication and the zero matrix is a vector space. -/
theorem matrices_isVectorSpace (m n : ℕ) :
    IsVectorSpace (fun A B : Matrix (Fin n) (Fin n) ℝ => Matrix.of fun i j => A i j + B i j)
      (fun (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) => Matrix.of fun i j => a * A i j)
      (Matrix.of fun _ _ => 0) ∧
    IsVectorSpace (fun A B : Matrix (Fin m) (Fin n) ℝ => Matrix.of fun i j => A i j + B i j)
      (fun (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) => Matrix.of fun i j => a * A i j)
      (Matrix.of fun _ _ => 0) := by
  refine ⟨⟨?_, ?_, ?_, fun A => ⟨Matrix.of fun i j => -A i j, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, fun A => ⟨Matrix.of fun i j => -A i j, ?_⟩, ?_, ?_, ?_, ?_⟩⟩ <;>
    intros <;> ext <;> simp only [of_apply] <;> ring

/-- `l01:unlabeled:example:119` The trivial space `{0}` is a vector space, the smallest possible
one: every vector space has at least one element, and `{0}` has exactly one.
DECISION: `{0}` is the one-point type `Unit` with its only possible operations. DECISION:
"smallest possible" is: every type carrying operations that satisfy (A1)–(A8) is nonempty. -/
theorem trivial_isVectorSpace :
    IsVectorSpace (fun _ _ : Unit => ()) (fun (_ : ℝ) _ => ()) () ∧ Fintype.card Unit = 1 ∧
    ∀ (Z : Type) (add : Z → Z → Z) (smul : ℝ → Z → Z) (zero : Z),
      IsVectorSpace add smul zero → Nonempty Z := by
  exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => ⟨(), rfl⟩, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩, Fintype.card_unit,
    fun _ _ _ zero _ => ⟨zero⟩⟩

/-- `l01:ex:poly` (part: degree `≤ n`) The polynomials of degree at most `n` form a vector space:
sums and scalar multiples of polynomials of degree `≤ n` have degree `≤ n`, and the zero
polynomial belongs to the set.
DECISION: polynomials are Mathlib's `ℝ[X]` with `Polynomial.degree` (the zero polynomial has
degree `⊥`, the book's "no degree"); "is a vector space" (with the operations of `ℝ[X]`) is: the
set is the carrier of a `Submodule ℝ ℝ[X]`. -/
theorem polyLE_isVectorSpace (n : ℕ) :
    (∃ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = {p | p.degree ≤ (n : WithBot ℕ)}) ∧
    (∀ p q : ℝ[X], p.degree ≤ (n : WithBot ℕ) → q.degree ≤ (n : WithBot ℕ) →
      (p + q).degree ≤ (n : WithBot ℕ)) ∧
    (∀ (a : ℝ) (p : ℝ[X]), p.degree ≤ (n : WithBot ℕ) → (a • p).degree ≤ (n : WithBot ℕ)) ∧
    (0 : ℝ[X]).degree ≤ (n : WithBot ℕ) := by
  refine ⟨⟨Polynomial.degreeLE ℝ (n : WithBot ℕ), ?_⟩,
    fun p q hp hq => (Polynomial.degree_add_le p q).trans (max_le hp hq),
    fun a p hp => (Polynomial.degree_smul_le a p).trans hp, by simp⟩
  ext p
  exact Polynomial.mem_degreeLE

/-- `l01:ex:poly` (part: degree exactly `n`) For `n ≥ 1` the polynomials of degree exactly `n`
do not form a vector space: the zero polynomial (which has no degree) is not in the set, and
`xⁿ`, `-xⁿ` have degree exactly `n` while their sum `0` does not. -/
theorem polyEq_not_vectorSpace (n : ℕ) (hn : 1 ≤ n) :
    let Pn : Set ℝ[X] := {p | p.degree = (n : WithBot ℕ)}
    (¬∃ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = Pn) ∧
    (0 : ℝ[X]).degree = ⊥ ∧ (0 : ℝ[X]) ∉ Pn ∧
    Polynomial.X ^ n ∈ Pn ∧ -Polynomial.X ^ n ∈ Pn ∧
    Polynomial.X ^ n + -Polynomial.X ^ n = (0 : ℝ[X]) ∧
    Polynomial.X ^ n + -Polynomial.X ^ n ∉ Pn := by
  have _ := hn -- `1 ≤ n` is not needed
  intro Pn
  have h0 : (0 : ℝ[X]) ∉ Pn := by simp [Pn]
  refine ⟨?_, Polynomial.degree_zero, h0, by simp [Pn], by simp [Pn], add_neg_cancel _, ?_⟩
  · rintro ⟨S, hS⟩
    apply h0
    rw [← hS]
    exact S.zero_mem
  · rw [add_neg_cancel]
    exact h0

/-- `l01:ex:cont` The continuous functions `f : [0, 1] → ℝⁿ` form a vector space with
`(f + g)(t) = f(t) + g(t)` and `(αf)(t) = αf(t)`: sums and scalar multiples of continuous
functions are continuous, and the zero vector is the identically zero function.
DECISION: functions on `[0, 1]` are functions on the subtype `Set.Icc 0 1`, with Mathlib's
pointwise operations; "is a vector space" is: the set is the carrier of a `Submodule` of all
functions `[0, 1] → ℝⁿ`. -/
theorem continuous_isVectorSpace (n : ℕ) :
    (∃ S : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ),
      (S : Set (Set.Icc (0 : ℝ) 1 → Fin n → ℝ)) = {f | Continuous f}) ∧
    (∀ f g : Set.Icc (0 : ℝ) 1 → Fin n → ℝ, Continuous f → Continuous g →
      Continuous (fun t => f t + g t)) ∧
    (∀ (a : ℝ) (f : Set.Icc (0 : ℝ) 1 → Fin n → ℝ), Continuous f → Continuous (fun t => a • f t)) ∧
    Continuous (fun _ : Set.Icc (0 : ℝ) 1 => (0 : Fin n → ℝ)) := by
  let S : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ) :=
    { carrier := {f | Continuous f}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := continuous_const
      smul_mem' := fun c _ hf => hf.const_smul c }
  exact ⟨⟨S, rfl⟩, fun _ _ hf hg => hf.add hg, fun a _ hf => hf.const_smul a, continuous_const⟩

/-- `l01:ex:ode` For a fixed `A ∈ ℝ^{n×n}`, the solutions `x : [0, ∞) → ℝⁿ` of `ẋ = Ax` form a
vector space: sums and real multiples of solutions are solutions, and the identically zero
function is a solution.
DECISION: solutions are the `odeSolutions A` (functions on the subtype `[0, ∞)`,
differentiable with `ẋ(t) = Ax(t)` for all `t ≥ 0`, one-sided at `0`); "is a vector space" is:
the set is the carrier of a `Submodule` of all functions `[0, ∞) → ℝⁿ`. -/
theorem ode_isVectorSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∃ S : Submodule ℝ (Set.Ici (0 : ℝ) → Fin n → ℝ),
      (S : Set (Set.Ici (0 : ℝ) → Fin n → ℝ)) = odeSolutions A) ∧
    (∀ x ∈ odeSolutions A, ∀ z ∈ odeSolutions A, x + z ∈ odeSolutions A) ∧
    (∀ x ∈ odeSolutions A, ∀ a : ℝ, a • x ∈ odeSolutions A) ∧
    (0 : Set.Ici (0 : ℝ) → Fin n → ℝ) ∈ odeSolutions A := by
  have hadd : ∀ x ∈ odeSolutions A, ∀ z ∈ odeSolutions A, x + z ∈ odeSolutions A :=
    fun x hx z hz t => ((hx t).add (hz t)).congr_deriv (mulVec_add A (x t) (z t)).symm
  have hsmul : ∀ x ∈ odeSolutions A, ∀ a : ℝ, a • x ∈ odeSolutions A :=
    fun x hx a t => ((hx t).const_smul a).congr_deriv (mulVec_smul A a (x t)).symm
  have hzero : (0 : Set.Ici (0 : ℝ) → Fin n → ℝ) ∈ odeSolutions A :=
    fun t => (hasDerivWithinAt_const (t : ℝ) (Set.Ici (0 : ℝ)) (0 : Fin n → ℝ)).congr_deriv
      (mulVec_zero A).symm
  let S : Submodule ℝ (Set.Ici (0 : ℝ) → Fin n → ℝ) :=
    { carrier := odeSolutions A
      add_mem' := fun hx hz => hadd _ hx _ hz
      zero_mem' := hzero
      smul_mem' := fun a x hx => hsmul x hx a }
  exact ⟨⟨S, rfl⟩, hadd, hsmul, hzero⟩

/-- `l01:ex:nonexamples` (part: (a)) The nonnegative orthant `ℝ²_{≥0}` is closed under addition
but not under scalar multiplication (`(-1)·(1, 1) = (-1, -1) ∉ ℝ²_{≥0}`); its nonzero elements
have no additive inverse in the set; it is not a vector space.
DECISION: `ℝ²` is `Fin 2 → ℝ`, with `x₁, x₂` the coordinates `x 0, x 1`; "not a vector space"
(with the operations of `ℝ²`) is: not the carrier of a `Submodule`. -/
theorem orthant_nonexample :
    let O : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
    (∀ x ∈ O, ∀ y ∈ O, x + y ∈ O) ∧
    ¬(∀ (a : ℝ), ∀ x ∈ O, a • x ∈ O) ∧
    ![1, 1] ∈ O ∧ (-1 : ℝ) • (![1, 1] : Fin 2 → ℝ) = ![-1, -1] ∧ ![-1, -1] ∉ O ∧
    (∀ x ∈ O, x ≠ 0 → ∀ y ∈ O, x + y ≠ 0) ∧
    ¬∃ S : Submodule ℝ (Fin 2 → ℝ), (S : Set (Fin 2 → ℝ)) = O := by
  intro O
  have hneg : ![-1, -1] ∉ O := by simp [O]
  have h11 : (![1, 1] : Fin 2 → ℝ) ∈ O := by simp [O]
  have hsm : (-1 : ℝ) • (![1, 1] : Fin 2 → ℝ) = ![-1, -1] := by
    ext i; fin_cases i <;> simp
  refine ⟨fun x hx y hy => ?_, fun h => ?_, h11, hsm, hneg, ?_, ?_⟩
  · obtain ⟨hx0, hx1⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
    obtain ⟨hy0, hy1⟩ : 0 ≤ y 0 ∧ 0 ≤ y 1 := hy
    exact ⟨by simpa using add_nonneg hx0 hy0, by simpa using add_nonneg hx1 hy1⟩
  · have := h (-1) _ h11
    rw [hsm] at this
    exact hneg this
  · intro x hx hx0 y hy hxy
    obtain ⟨hx0', hx1'⟩ : 0 ≤ x 0 ∧ 0 ≤ x 1 := hx
    obtain ⟨hy0, hy1⟩ : 0 ≤ y 0 ∧ 0 ≤ y 1 := hy
    apply hx0
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp only [Pi.add_apply, Pi.zero_apply] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨S, hS⟩
    have h11S : (![1, 1] : Fin 2 → ℝ) ∈ S := by rw [← SetLike.mem_coe, hS]; exact h11
    have := S.smul_mem (-1) h11S
    rw [← SetLike.mem_coe, hS, hsm] at this
    exact hneg this

/-- `l01:ex:nonexamples` (part: (b)) The line `L = {x₂ = x₁ + 1}` contains no zero vector,
`(0, 1) + (1, 2) = (1, 3) ∉ L` although `(0, 1), (1, 2) ∈ L`, it is not a vector space, and it is
affine: a translate of a vector space.
DECISION: "a translate of a vector space" is: `L = {x | x - v ∈ S}` for some `v ∈ ℝ²` and some
subspace `S`. -/
theorem line_nonexample :
    let L : Set (Fin 2 → ℝ) := {x | x 1 = x 0 + 1}
    (0 : Fin 2 → ℝ) ∉ L ∧ ![0, 1] ∈ L ∧ ![1, 2] ∈ L ∧
    (![0, 1] : Fin 2 → ℝ) + ![1, 2] = ![1, 3] ∧ ![1, 3] ∉ L ∧
    (¬∃ S : Submodule ℝ (Fin 2 → ℝ), (S : Set (Fin 2 → ℝ)) = L) ∧
    ∃ (S : Submodule ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ), L = {x | x - v ∈ S} := by
  intro L
  have h0 : (0 : Fin 2 → ℝ) ∉ L := by simp [L]
  refine ⟨h0, by simp [L], by simp [L]; norm_num, ?_, by simp [L]; norm_num, ?_, ?_⟩
  · ext i; fin_cases i <;> simp; norm_num
  · rintro ⟨S, hS⟩
    apply h0
    rw [← hS]
    exact S.zero_mem
  · refine ⟨Submodule.span ℝ {![1, 1]}, ![0, 1], ?_⟩
    ext x
    simp only [L, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [h]
    · rintro ⟨a, ha⟩
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      simp at h0 h1
      linarith

/-- `l01:ex:nonexamples` (part: (c)) The unit circle `{x₁² + x₂² = 1}` is closed under neither
operation, does not contain `0`, and doubling a unit vector leaves the circle; it is not a vector
space. -/
theorem circle_nonexample :
    let K : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}
    (¬∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) ∧ (¬∀ (a : ℝ), ∀ x ∈ K, a • x ∈ K) ∧
    (0 : Fin 2 → ℝ) ∉ K ∧ (∀ x ∈ K, (2 : ℝ) • x ∉ K) ∧
    ¬∃ S : Submodule ℝ (Fin 2 → ℝ), (S : Set (Fin 2 → ℝ)) = K := by
  intro K
  have he : (![1, 0] : Fin 2 → ℝ) ∈ K := by simp [K]
  have h2 : ∀ x ∈ K, (2 : ℝ) • x ∉ K := by
    intro x hx h
    have hx' : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
    have h' : ((2 : ℝ) • x) 0 ^ 2 + ((2 : ℝ) • x) 1 ^ 2 = 1 := h
    simp only [Pi.smul_apply, smul_eq_mul] at h'
    nlinarith
  have h0 : (0 : Fin 2 → ℝ) ∉ K := by simp [K]
  refine ⟨fun h => h2 _ he ?_, fun h => h2 _ he (h 2 _ he), h0, h2, ?_⟩
  · rw [two_smul]
    exact h _ he _ he
  · rintro ⟨S, hS⟩
    apply h0
    rw [← hS]
    exact S.zero_mem

/-! ### Subspaces -/

/-- `l01:def:subspace` The book's subspace (`Y ⊆ X` is itself a vector space under the operations
of `X`, `IsSubspace`) is exactly the carrier of a Mathlib `Submodule ℝ X`.
DECISION: drafts write "`Y` is a subspace of `X`" as `∃ S : Submodule ℝ X, (S : Set X) = Y`;
this theorem is the match. -/
theorem isSubspace_iff_submodule {X : Type*} [AddCommGroup X] [Module ℝ X] (Y : Set X) :
    IsSubspace Y ↔ ∃ S : Submodule ℝ X, (S : Set X) = Y := by
  constructor
  · rintro ⟨hadd, hsmul, h0, -⟩
    let S : Submodule ℝ X :=
      { carrier := Y
        add_mem' := fun hy hz => hadd _ hy _ hz
        zero_mem' := h0
        smul_mem' := fun a y hy => hsmul a y hy }
    exact ⟨S, rfl⟩
  · rintro ⟨S, rfl⟩
    refine ⟨fun y hy z hz => S.add_mem hy hz, fun a y hy => S.smul_mem a hy, S.zero_mem,
      fun x y => Subtype.ext (add_comm _ _), fun x y z => Subtype.ext (add_assoc _ _ _),
      fun x => Subtype.ext (zero_add _),
      fun x => ⟨⟨-x, S.neg_mem x.2⟩, Subtype.ext (add_neg_cancel _)⟩,
      fun a b x => Subtype.ext (mul_smul _ _ _), fun a x y => Subtype.ext (smul_add _ _ _),
      fun a b x => Subtype.ext (add_smul _ _ _), fun x => Subtype.ext (one_smul _ _)⟩

/-- `l01:thm:subspace` Subspace test: a nonempty `Y ⊆ X` is a subspace iff it is closed under
addition and under scaling.
DECISION: "subspace" is the book's definition (`IsSubspace`). -/
theorem subspace_test {X : Type*} [AddCommGroup X] [Module ℝ X] (Y : Set X) (hY : Y.Nonempty) :
    IsSubspace Y ↔ (∀ y ∈ Y, ∀ z ∈ Y, y + z ∈ Y) ∧ (∀ y ∈ Y, ∀ a : ℝ, a • y ∈ Y) := by
  rw [isSubspace_iff_submodule]
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨fun y hy z hz => S.add_mem hy hz, fun y hy a => S.smul_mem a hy⟩
  · rintro ⟨hadd, hsmul⟩
    obtain ⟨y₀, hy₀⟩ := hY
    have h0 : (0 : X) ∈ Y := by simpa using hsmul y₀ hy₀ 0
    let S : Submodule ℝ X :=
      { carrier := Y
        add_mem' := fun hy hz => hadd _ hy _ hz
        zero_mem' := h0
        smul_mem' := fun a y hy => hsmul y hy a }
    exact ⟨S, rfl⟩

/-- `l01:ex:subR2` (part: `ℝ²`) The subspaces of `ℝ²` are precisely `{0}`, `ℝ²` and the lines
`{tv | t ∈ ℝ}` through the origin with `v ≠ 0`. -/
theorem subspaces_R2 (Y : Set (Fin 2 → ℝ)) :
    (∃ S : Submodule ℝ (Fin 2 → ℝ), (S : Set (Fin 2 → ℝ)) = Y) ↔
      Y = {0} ∨ Y = Set.univ ∨ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ Y = {x | ∃ t : ℝ, x = t • v} := by
  constructor
  · rintro ⟨S, rfl⟩
    have hle : Module.finrank ℝ S ≤ 2 := by
      simpa using Submodule.finrank_le S
    interval_cases hd : Module.finrank ℝ S
    · left
      rw [Submodule.finrank_eq_zero.mp hd, Submodule.bot_coe]
    · exact Or.inr (Or.inr (ch01_line_of_finrank_one S hd))
    · right; left
      rw [Submodule.eq_top_of_finrank_eq (S := S) (by simpa using hd), Submodule.top_coe]
  · rintro (rfl | rfl | ⟨v, -, rfl⟩)
    · exact ⟨⊥, Submodule.bot_coe⟩
    · exact ⟨⊤, Submodule.top_coe⟩
    · exact ⟨_, ch01_coe_span_singleton v⟩

/-- `l01:ex:subR2` (part: `ℝ³`) The subspaces of `ℝ³` are precisely `{0}`, the lines through the
origin, the planes through the origin and `ℝ³`.
DECISION: a plane through the origin is `{sv + tw | s, t ∈ ℝ}` with `v, w` linearly
independent. -/
theorem subspaces_R3 (Y : Set (Fin 3 → ℝ)) :
    (∃ S : Submodule ℝ (Fin 3 → ℝ), (S : Set (Fin 3 → ℝ)) = Y) ↔
      Y = {0} ∨ (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ Y = {x | ∃ t : ℝ, x = t • v}) ∨
      (∃ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] ∧
        Y = {x | ∃ s t : ℝ, x = s • v + t • w}) ∨
      Y = Set.univ := by
  constructor
  · rintro ⟨S, rfl⟩
    have hle : Module.finrank ℝ S ≤ 3 := by
      simpa using Submodule.finrank_le S
    interval_cases hd : Module.finrank ℝ S
    · left
      rw [Submodule.finrank_eq_zero.mp hd, Submodule.bot_coe]
    · exact Or.inr (Or.inl (ch01_line_of_finrank_one S hd))
    · exact Or.inr (Or.inr (Or.inl (ch01_plane_of_finrank_two S hd)))
    · right; right; right
      rw [Submodule.eq_top_of_finrank_eq (S := S) (by simpa using hd), Submodule.top_coe]
  · rintro (rfl | ⟨v, -, rfl⟩ | ⟨v, w, -, rfl⟩ | rfl)
    · exact ⟨⊥, Submodule.bot_coe⟩
    · exact ⟨_, ch01_coe_span_singleton v⟩
    · exact ⟨_, ch01_coe_span_pair v w⟩
    · exact ⟨⊤, Submodule.top_coe⟩

/-- `l01:ex:subpoly` For `n ≥ 3`, the polynomials of degree `≤ 3` form a subspace of the
polynomials of degree `≤ n`.
DECISION: since `X = {deg ≤ n}` is itself a subspace of `ℝ[X]` (`polyLE_isVectorSpace`), "`Y` is a
subspace of `X`" is: `Y ⊆ X` and `Y` is the carrier of a `Submodule ℝ ℝ[X]`. -/
theorem subpoly_example (n : ℕ) (hn : 3 ≤ n) :
    {p : ℝ[X] | p.degree ≤ 3} ⊆ {p : ℝ[X] | p.degree ≤ (n : WithBot ℕ)} ∧
    ∃ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = {p | p.degree ≤ 3} := by
  refine ⟨fun p (hp : p.degree ≤ 3) => hp.trans (by exact_mod_cast hn),
    ⟨Polynomial.degreeLE ℝ 3, ?_⟩⟩
  ext p
  exact Polynomial.mem_degreeLE

/-- `l01:ex:subsmooth` The continuously differentiable functions `[0, 1] → ℝⁿ` are continuous and
form a subspace of the continuous functions.
DECISION: `f : [0, 1] → ℝⁿ` (on the subtype) is continuously differentiable iff its constant
extension `Set.IccExtend` is `C¹` on `[0, 1]` (`ContDiffOn ℝ 1`, one-sided at the endpoints).
"Subspace of `X`" as in `subpoly_example`. -/
theorem subsmooth_example (n : ℕ) :
    let C1 : Set (Set.Icc (0 : ℝ) 1 → Fin n → ℝ) :=
      {f | ContDiffOn ℝ 1 (Set.IccExtend (zero_le_one' ℝ) f) (Set.Icc 0 1)}
    C1 ⊆ {f | Continuous f} ∧
    ∃ S : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ),
      (S : Set (Set.Icc (0 : ℝ) 1 → Fin n → ℝ)) = C1 := by
  intro C1
  refine ⟨fun f hf => ?_, ?_⟩
  · have h := (hf : ContDiffOn ℝ 1 (Set.IccExtend (zero_le_one' ℝ) f) (Set.Icc 0 1)).continuousOn
      |>.comp_continuous continuous_subtype_val (fun t => t.2)
    simpa [Function.comp_def] using h
  · let S : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ) :=
      { carrier := C1
        add_mem' := fun hf hg => ContDiffOn.add hf hg
        zero_mem' := contDiffOn_const
        smul_mem' := fun c _ hf => ContDiffOn.const_smul c hf }
    exact ⟨S, rfl⟩

set_option linter.flexible false in
/-- `l01:ex:workedsub` (part: the example) `Y = {x₁ + 2x₂ - x₃ = 0}` is closed under addition and
scaling, hence a subspace of `ℝ³`, and it is a plane through the origin; `Z = {x₁ + 2x₂ - x₃ = 5}`
does not contain `0` and is not a subspace.
DECISION: `x₁, x₂, x₃` are `x 0, x 1, x 2`; a plane through the origin as in `subspaces_R3`. -/
theorem workedsub_example :
    let Y : Set (Fin 3 → ℝ) := {x | x 0 + 2 * x 1 - x 2 = 0}
    let Z : Set (Fin 3 → ℝ) := {x | x 0 + 2 * x 1 - x 2 = 5}
    (∀ y ∈ Y, ∀ z ∈ Y, y + z ∈ Y) ∧ (∀ y ∈ Y, ∀ a : ℝ, a • y ∈ Y) ∧
    (∃ S : Submodule ℝ (Fin 3 → ℝ), (S : Set (Fin 3 → ℝ)) = Y) ∧
    (∃ v w : Fin 3 → ℝ, LinearIndependent ℝ ![v, w] ∧ Y = {x | ∃ s t : ℝ, x = s • v + t • w}) ∧
    (0 : Fin 3 → ℝ) ∉ Z ∧ ¬∃ S : Submodule ℝ (Fin 3 → ℝ), (S : Set (Fin 3 → ℝ)) = Z := by
  intro Y Z
  have hadd : ∀ y ∈ Y, ∀ z ∈ Y, y + z ∈ Y := by
    intro y (hy : y 0 + 2 * y 1 - y 2 = 0) z (hz : z 0 + 2 * z 1 - z 2 = 0)
    change (y + z) 0 + 2 * (y + z) 1 - (y + z) 2 = 0
    simp only [Pi.add_apply]
    linarith
  have hsmul : ∀ y ∈ Y, ∀ a : ℝ, a • y ∈ Y := by
    intro y (hy : y 0 + 2 * y 1 - y 2 = 0) a
    change (a • y) 0 + 2 * (a • y) 1 - (a • y) 2 = 0
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination a * hy
  have h0 : (0 : Fin 3 → ℝ) ∉ Z := by simp [Z]
  let S : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := Y
      add_mem' := fun hy hz => hadd _ hy _ hz
      zero_mem' := by simp [Y]
      smul_mem' := fun a y hy => hsmul y hy a }
  refine ⟨hadd, hsmul, ⟨S, rfl⟩, ⟨![1, 0, 1], ![0, 1, 2], ?_, ?_⟩, h0, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · ext x
    change x 0 + 2 * x 1 - x 2 = 0 ↔ ∃ s t : ℝ, x = s • ![1, 0, 1] + t • ![0, 1, 2]
    constructor
    · intro h
      refine ⟨x 0, x 1, ?_⟩
      ext i; fin_cases i <;> simp
      linarith
    · rintro ⟨s, t, rfl⟩
      simp
      ring
  · rintro ⟨S, hS⟩
    apply h0
    rw [← hS]
    exact S.zero_mem

/-- `l01:ex:workedsub` (part: more generally) The solution set of a homogeneous linear system
`Ax = 0` is a subspace of `ℝⁿ`, the null space of `A`; the solution set of `Ax = b` with `b ≠ 0`
never is. -/
theorem homogeneous_subspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ S : Submodule ℝ (Fin n → ℝ), (S : Set (Fin n → ℝ)) = {x | A *ᵥ x = 0}) ∧
    {x | A *ᵥ x = 0} = (LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) ∧
    ∀ b : Fin m → ℝ, b ≠ 0 →
      ¬∃ S : Submodule ℝ (Fin n → ℝ), (S : Set (Fin n → ℝ)) = {x | A *ᵥ x = b} := by
  refine ⟨⟨LinearMap.ker A.mulVecLin, ?_⟩, ?_, fun b hb => ?_⟩
  · ext x; simp
  · ext x; simp
  · rintro ⟨S, hS⟩
    have h0 : (0 : Fin n → ℝ) ∈ (S : Set (Fin n → ℝ)) := S.zero_mem
    rw [hS] at h0
    have h0' : A *ᵥ 0 = b := h0
    rw [mulVec_zero] at h0'
    exact hb h0'.symm

/-- `l01:pro:sumint` For subspaces `Y₁, Y₂` of `X`, the sum `Y₁ + Y₂ = {y₁ + y₂}` and the
intersection `Y₁ ∩ Y₂` are subspaces of `X`. -/
theorem sum_inter_subspace {X : Type*} [AddCommGroup X] [Module ℝ X] (Y₁ Y₂ : Submodule ℝ X) :
    (∃ S : Submodule ℝ X, (S : Set X) = {x | ∃ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, x = y₁ + y₂}) ∧
    (∃ S : Submodule ℝ X, (S : Set X) = (Y₁ : Set X) ∩ Y₂) := by
  exact ⟨⟨Y₁ ⊔ Y₂, (sumSet_eq_sup Y₁ Y₂).symm⟩, ⟨Y₁ ⊓ Y₂, Submodule.coe_inf⟩⟩

/-- `l01:ex:union` (part: the axes) In `ℝ²`, with `Y₁ = span{e₁}` and `Y₂ = span{e₂}`:
`e₁, e₂ ∈ Y₁ ∪ Y₂` but `e₁ + e₂ = (1, 1) ∉ Y₁ ∪ Y₂`, so the union is not a subspace; and
`Y₁ + Y₂ = ℝ²`. -/
theorem union_example :
    let e₁ : Fin 2 → ℝ := ![1, 0]
    let e₂ : Fin 2 → ℝ := ![0, 1]
    let Y₁ : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e₁}
    let Y₂ : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e₂}
    e₁ ∈ (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂ ∧ e₂ ∈ (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂ ∧
    e₁ + e₂ = ![1, 1] ∧ ![1, 1] ∉ (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂ ∧
    (¬∃ S : Submodule ℝ (Fin 2 → ℝ), (S : Set (Fin 2 → ℝ)) = (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂) ∧
    {x | ∃ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, x = y₁ + y₂} = Set.univ := by
  intro e₁ e₂ Y₁ Y₂
  have hn : ![1, 1] ∉ (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂ := by
    rintro (h | h)
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      have := congrFun ha 1
      simp [e₁] at this
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
      have := congrFun ha 0
      simp [e₂] at this
  have hs : e₁ + e₂ = ![1, 1] := by ext i; fin_cases i <;> simp [e₁, e₂]
  have h1 : e₁ ∈ (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂ := Or.inl (Submodule.mem_span_singleton_self e₁)
  have h2 : e₂ ∈ (Y₁ : Set (Fin 2 → ℝ)) ∪ Y₂ := Or.inr (Submodule.mem_span_singleton_self e₂)
  refine ⟨h1, h2, hs, hn, ?_, ?_⟩
  · rintro ⟨S, hS⟩
    have h1S : e₁ ∈ S := by rw [← SetLike.mem_coe, hS]; exact h1
    have h2S : e₂ ∈ S := by rw [← SetLike.mem_coe, hS]; exact h2
    have := S.add_mem h1S h2S
    rw [← SetLike.mem_coe, hS, hs] at this
    exact hn this
  · ext x
    simp only [Set.mem_univ, iff_true]
    change ∃ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, x = y₁ + y₂
    refine ⟨x 0 • e₁, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₁),
      x 1 • e₂, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₂), ?_⟩
    ext i; fin_cases i <;> simp [e₁, e₂]

/-- `l01:ex:union` (part: in fact) For subspaces `Y₁, Y₂` of `X`, `Y₁ ∪ Y₂` is a subspace iff
`Y₁ ⊆ Y₂` or `Y₂ ⊆ Y₁`. -/
theorem union_subspace_iff {X : Type*} [AddCommGroup X] [Module ℝ X] (Y₁ Y₂ : Submodule ℝ X) :
    (∃ S : Submodule ℝ X, (S : Set X) = (Y₁ : Set X) ∪ Y₂) ↔ Y₁ ≤ Y₂ ∨ Y₂ ≤ Y₁ := by
  constructor
  · rintro ⟨S, hS⟩
    by_contra h
    obtain ⟨h12, h21⟩ := not_or.mp h
    obtain ⟨a, ha1, ha2⟩ := IsConcreteLE.not_le_iff_exists.mp h12
    obtain ⟨b, hb2, hb1⟩ := IsConcreteLE.not_le_iff_exists.mp h21
    have hmem : ∀ x, x ∈ S ↔ x ∈ Y₁ ∨ x ∈ Y₂ := fun x => by rw [← SetLike.mem_coe, hS]; rfl
    have hab : a + b ∈ S := S.add_mem ((hmem a).2 (Or.inl ha1)) ((hmem b).2 (Or.inr hb2))
    rcases (hmem _).1 hab with h | h
    · exact hb1 (by simpa using Y₁.sub_mem h ha1)
    · exact ha2 (by simpa using Y₂.sub_mem h hb2)
  · rintro (h | h)
    · exact ⟨Y₂, (Set.union_eq_right.mpr h).symm⟩
    · exact ⟨Y₁, (Set.union_eq_left.mpr h).symm⟩

/-- `l01:ex:union` (part: the sum is the smallest subspace containing the union) `Y₁ + Y₂` is a
subspace containing `Y₁ ∪ Y₂`, and it is contained in every subspace that contains
`Y₁ ∪ Y₂`. -/
theorem sum_smallest {X : Type*} [AddCommGroup X] [Module ℝ X] (Y₁ Y₂ : Submodule ℝ X) :
    let Ys : Set X := {x | ∃ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, x = y₁ + y₂}
    (∃ S : Submodule ℝ X, (S : Set X) = Ys) ∧ (Y₁ : Set X) ∪ Y₂ ⊆ Ys ∧
    ∀ S : Submodule ℝ X, (Y₁ : Set X) ∪ Y₂ ⊆ S → Ys ⊆ S := by
  intro Ys
  have hY : Ys = ((Y₁ ⊔ Y₂ : Submodule ℝ X) : Set X) := sumSet_eq_sup Y₁ Y₂
  refine ⟨⟨Y₁ ⊔ Y₂, hY.symm⟩, ?_, fun S hS => ?_⟩
  · rw [hY]
    exact Set.union_subset (SetLike.coe_subset_coe.2 le_sup_left)
      (SetLike.coe_subset_coe.2 le_sup_right)
  · rw [hY]
    exact SetLike.coe_subset_coe.2
      (sup_le (fun x hx => hS (Or.inl hx)) (fun x hx => hS (Or.inr hx)))

/-- `l01:def:complement` Complementary subspaces (`Y₁ + Y₂ = X` and `Y₁ ∩ Y₂ = {0}`, written
`X = Y₁ ⊕ Y₂`) are exactly Mathlib's `IsCompl Y₁ Y₂`.
DECISION: drafts write "complementary" / "`X = Y₁ ⊕ Y₂`" as `IsCompl Y₁ Y₂`; this theorem is the
match. -/
theorem isCompl_iff_complementary {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Y₁ Y₂ : Submodule ℝ X) :
    IsCompl Y₁ Y₂ ↔
      {x | ∃ y₁ ∈ Y₁, ∃ y₂ ∈ Y₂, x = y₁ + y₂} = Set.univ ∧ (Y₁ : Set X) ∩ Y₂ = {0} := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, sumSet_eq_sup, ← Submodule.coe_inf,
    ← Submodule.bot_coe (R := ℝ) (M := X), ← Submodule.top_coe (R := ℝ) (M := X),
    SetLike.coe_set_eq, SetLike.coe_set_eq, and_comm]

/-! ### Linear independence and span -/

/-- `l01:def:li` A list `x₁, …, x_k` is linearly independent (Mathlib `LinearIndependent`) iff it
is not linearly dependent (no vanishing combination with some coefficient nonzero), equivalently
iff `∑ αᵢxᵢ = 0` forces every `αᵢ = 0`.
DECISION: a list of vectors is a family `x : Fin k → X` (repetitions allowed); the book's
"linearly independent" is Mathlib's `LinearIndependent ℝ x`; this theorem is the match. -/
theorem linearIndependent_iff_book {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ}
    (x : Fin k → X) :
    (LinearIndependent ℝ x ↔ ¬∃ α : Fin k → ℝ, (∃ i, α i ≠ 0) ∧ ∑ i, α i • x i = 0) ∧
    (LinearIndependent ℝ x ↔ ∀ α : Fin k → ℝ, ∑ i, α i • x i = 0 → ∀ i, α i = 0) := by
  have h := Fintype.linearIndependent_iff (R := ℝ) (v := x)
  refine ⟨?_, h⟩
  rw [h]
  constructor
  · rintro hx ⟨α, ⟨i, hi⟩, hs⟩
    exact hi (hx α hs i)
  · intro hx α hs i
    by_contra hi
    exact hx ⟨α, ⟨i, hi⟩, hs⟩

set_option linter.flexible false in
/-- `l01:ex:liR3` (part: the example) For `x₁ = (1, 2, 1)`, `x₂ = (1, 0, -1)`, `x₃ = (3, 2, -1)`,
the solutions of `α₁x₁ + α₂x₂ + α₃x₃ = 0` are exactly `α₁ = -α₃`, `α₂ = -2α₃` (any `α₃`); with
`α₃ = 1`, `-x₁ - 2x₂ + x₃ = 0`, i.e. `x₃ = x₁ + 2x₂`; the vectors are linearly dependent. -/
theorem liR3_example :
    let x₁ : Fin 3 → ℝ := ![1, 2, 1]
    let x₂ : Fin 3 → ℝ := ![1, 0, -1]
    let x₃ : Fin 3 → ℝ := ![3, 2, -1]
    (∀ α₁ α₂ α₃ : ℝ, α₁ • x₁ + α₂ • x₂ + α₃ • x₃ = 0 ↔ α₁ = -α₃ ∧ α₂ = -2 * α₃) ∧
    -x₁ - (2 : ℝ) • x₂ + x₃ = 0 ∧ x₃ = x₁ + (2 : ℝ) • x₂ ∧
    ¬LinearIndependent ℝ ![x₁, x₂, x₃] := by
  intro x₁ x₂ x₃
  have hsol : ∀ α₁ α₂ α₃ : ℝ, α₁ • x₁ + α₂ • x₂ + α₃ • x₃ = 0 ↔ α₁ = -α₃ ∧ α₂ = -2 * α₃ := by
    intro a b c
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [x₁, x₂, x₃] at h0 h1 h2
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      ext i; fin_cases i <;> simp [x₁, x₂, x₃] <;> ring
  have hdep : -x₁ - (2 : ℝ) • x₂ + x₃ = 0 := by
    ext i; fin_cases i <;> simp [x₁, x₂, x₃] <;> norm_num
  refine ⟨hsol, hdep, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [x₁, x₂, x₃] <;> norm_num
  · rw [Fintype.linearIndependent_iff]
    intro h
    have := h ![-1, -2, 1] (by
      simpa [Fin.sum_univ_three] using (hsol (-1) (-2) 1).2 ⟨by norm_num, by norm_num⟩)
    have h2 := this 2
    simp at h2

/-- `l01:ex:liR3` (part: the general pattern) `x₁, …, x_k ∈ ℝⁿ` are linearly independent iff
`Vα = 0` has only the trivial solution, where `V = [x₁ ⋯ x_k]` has the vectors as columns. -/
theorem linearIndependent_iff_cols {n k : ℕ} (x : Fin k → Fin n → ℝ) :
    LinearIndependent ℝ x ↔
      ∀ α : Fin k → ℝ, (Matrix.of fun i j => x j i : Matrix (Fin n) (Fin k) ℝ) *ᵥ α = 0 →
        α = 0 := by
  have hV : ∀ α : Fin k → ℝ,
      (Matrix.of fun i j => x j i : Matrix (Fin n) (Fin k) ℝ) *ᵥ α = ∑ j, α j • x j := by
    intro α; ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [Fintype.linearIndependent_iff]
  simp only [hV]
  exact ⟨fun h α hα => funext (h α hα), fun h α hα i => congrFun (h α hα) i⟩

/-- `l01:ex:lifun` `eᵗ` and `e^{2t}` are linearly independent on `[0, 1]`: if
`α₁eᵗ + α₂e^{2t} = 0` for all `t ∈ [0, 1]` then `α₁ = α₂ = 0`.
DECISION: independence is computed among all functions `[0, 1] → ℝ` (subtype domain); it is the
same in the subspace of continuous functions. -/
theorem lifun_example :
    LinearIndependent ℝ
      ![fun t : Set.Icc (0 : ℝ) 1 => Real.exp t, fun t : Set.Icc (0 : ℝ) 1 => Real.exp (2 * t)] ∧
    ∀ α₁ α₂ : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, α₁ * Real.exp t + α₂ * Real.exp (2 * t) = 0) →
      α₁ = 0 ∧ α₂ = 0 := by
  have key : ∀ α₁ α₂ : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1,
      α₁ * Real.exp t + α₂ * Real.exp (2 * t) = 0) → α₁ = 0 ∧ α₂ = 0 := by
    intro a b h
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    simp only [Real.exp_zero, mul_zero, mul_one] at h0 h1
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpos : 0 < (Real.exp 1 - 1) * Real.exp 1 := by nlinarith [Real.exp_pos 1]
    have hb : b * ((Real.exp 1 - 1) * Real.exp 1) = 0 := by
      rw [he] at h1; linear_combination h1 - Real.exp 1 * h0
    have hb0 : b = 0 := (mul_eq_zero.1 hb).resolve_right hpos.ne'
    exact ⟨by linarith, hb0⟩
  refine ⟨?_, key⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have := key (g 0) (g 1) (fun t ht => by simpa [Fin.sum_univ_two] using congrFun hg ⟨t, ht⟩)
  intro i
  fin_cases i
  · exact this.1
  · exact this.2

set_option linter.flexible false in
/-- `l01:ex:lipoly` In the polynomials of degree `≤ 2`, `1`, `1 + x`, `1 + x + x²` are linearly
independent. -/
theorem lipoly_example :
    let p : Fin 3 → ℝ[X] := ![1, 1 + Polynomial.X, 1 + Polynomial.X + Polynomial.X ^ 2]
    (∀ i, (p i).degree ≤ 2) ∧ LinearIndependent ℝ p := by
  intro p
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [p] <;> compute_degree!
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrArg (fun q : Polynomial ℝ => q.coeff 0) hg
    have h1 := congrArg (fun q : Polynomial ℝ => q.coeff 1) hg
    have h2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) hg
    simp [p, Fin.sum_univ_three, Polynomial.coeff_one, Polynomial.coeff_X] at h0 h1 h2
    intro i; fin_cases i <;> simp <;> linarith

/-- `l01:def:span` `span{x₁, …, x_k}` (Mathlib `Submodule.span ℝ (Set.range x)`) is the set of
all linear combinations `α₁x₁ + ⋯ + α_kx_k`.
DECISION: the book's span is Mathlib's `Submodule.span`; this theorem is the match. -/
theorem span_eq_book {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} (x : Fin k → X) :
    (Submodule.span ℝ (Set.range x) : Set X) = {y | ∃ α : Fin k → ℝ, y = ∑ i, α i • x i} := by
  ext y
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨α, h⟩ => ⟨α, h.symm⟩, fun ⟨α, h⟩ => ⟨α, h.symm⟩⟩

/-- `l01:pro:span` The set of linear combinations of `x₁, …, x_k` is a subspace of `X` containing
each `xᵢ`, and it is contained in every subspace containing `x₁, …, x_k` (the smallest one). -/
theorem span_smallest {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} (x : Fin k → X) :
    let Sp : Set X := {y | ∃ α : Fin k → ℝ, y = ∑ i, α i • x i}
    (∃ S : Submodule ℝ X, (S : Set X) = Sp) ∧ (∀ i, x i ∈ Sp) ∧
    ∀ S : Submodule ℝ X, (∀ i, x i ∈ S) → Sp ⊆ S := by
  intro Sp
  have hSp : Sp = (Submodule.span ℝ (Set.range x) : Set X) := (span_eq_book x).symm
  refine ⟨⟨_, hSp.symm⟩, fun i => ?_, fun S hS => ?_⟩
  · rw [hSp]; exact Submodule.subset_span (Set.mem_range_self i)
  · rw [hSp]
    exact SetLike.coe_subset_coe.2 (Submodule.span_le.2 (Set.range_subset_iff.2 hS))

set_option linter.flexible false in
/-- `l01:unlabeled:example:513` (part: the example) In `ℝ³`, `span{e₁, e₂}` is the `x₁x₂`-plane;
for the vectors of `liR3_example`, `span{x₁, x₂, x₃} = span{x₁, x₂}`.
DECISION: the `x₁x₂`-plane is `{x | x₃ = 0}` (`x 2 = 0`). -/
theorem span_example :
    let x₁ : Fin 3 → ℝ := ![1, 2, 1]
    let x₂ : Fin 3 → ℝ := ![1, 0, -1]
    let x₃ : Fin 3 → ℝ := ![3, 2, -1]
    (Submodule.span ℝ {(![1, 0, 0] : Fin 3 → ℝ), ![0, 1, 0]} : Set (Fin 3 → ℝ)) = {x | x 2 = 0} ∧
    Submodule.span ℝ (Set.range ![x₁, x₂, x₃]) = Submodule.span ℝ (Set.range ![x₁, x₂]) := by
  intro x₁ x₂ x₃
  have hx3 : x₃ = x₁ + (2 : ℝ) • x₂ := by
    ext i; fin_cases i <;> simp [x₁, x₂, x₃] <;> norm_num
  refine ⟨?_, le_antisymm ?_ (Submodule.span_mono ?_)⟩
  · ext x
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
    change _ ↔ x 2 = 0
    constructor
    · rintro ⟨s, t, rfl⟩
      simp
    · intro h
      refine ⟨x 0, x 1, ?_⟩
      ext i; fin_cases i <;> simp [h]
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · change x₃ ∈ Submodule.span ℝ (Set.range ![x₁, x₂])
      rw [hx3]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- `l01:unlabeled:example:513` (part: removing a dependent vector) Removing a vector that is a
linear combination of the others never shrinks the span.
DECISION: stated for a set `s` of vectors and a vector `v ∈ span s`. -/
theorem span_insert_dependent {X : Type*} [AddCommGroup X] [Module ℝ X] (s : Set X) (v : X)
    (hv : v ∈ Submodule.span ℝ s) :
    Submodule.span ℝ (insert v s) = Submodule.span ℝ s := by
  exact Submodule.span_insert_eq_span hv

/-! ### Dimension -/

/-- `l01:def:dim` The dimension of `X` (largest number of linearly independent vectors in `X`,
finite or infinite) is `(Module.rank ℝ X).toENat`.
DECISION: dimension is valued in `ℕ∞` (`⊤` = infinite) and drafts write `dim X` as
`(Module.rank ℝ X).toENat` (Mathlib's rank, infinite cardinals sent to `⊤`); this theorem is the
match. `Module.finrank` is not used (its junk value `0` on infinite-dimensional spaces). -/
theorem rank_eq_book (X : Type*) [AddCommGroup X] [Module ℝ X] :
    (Module.rank ℝ X).toENat =
      ⨆ (k : ℕ) (_ : ∃ x : Fin k → X, LinearIndependent ℝ x), (k : ℕ∞) := by
  set b := Module.Basis.ofVectorSpace ℝ X
  apply le_antisymm
  · refine ENat.forall_natCast_le_iff_le.mp fun k hk => ?_
    rw [Cardinal.natCast_le_toENat, ← b.mk_eq_rank''] at hk
    obtain ⟨f⟩ : Nonempty (Fin k ↪ Module.Basis.ofVectorSpaceIndex ℝ X) :=
      Cardinal.lift_mk_le'.mp (by simpa using hk)
    exact le_iSup₂_of_le (f := fun (k : ℕ) (_ : ∃ x : Fin k → X, LinearIndependent ℝ x) =>
      (k : ℕ∞)) k ⟨b ∘ f, b.linearIndependent.comp f f.injective⟩ le_rfl
  · refine iSup₂_le fun k ⟨x, hx⟩ => ?_
    rw [Cardinal.natCast_le_toENat]
    simpa using hx.cardinal_lift_le_rank

/-- `l01:lem:exchange` If `X = span{x₁, …, x_m}`, any `m + 1` vectors in `X` are linearly
dependent. -/
theorem exchange {X : Type*} [AddCommGroup X] [Module ℝ X] {m : ℕ} (x : Fin m → X)
    (hx : Submodule.span ℝ (Set.range x) = ⊤) (z : Fin (m + 1) → X) :
    ¬LinearIndependent ℝ z := by
  classical
  intro hz
  have : Module.Finite ℝ X :=
    ⟨⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hx⟩⟩
  have h1 := hz.fintype_card_le_finrank
  have h2 : Module.finrank ℝ X ≤ m := by
    rw [← finrank_top ℝ X, ← hx]
    exact (finrank_range_le_card x).trans (by simp)
  simp only [Fintype.card_fin] at h1
  omega

/-- `l01:cor:basis` If `X` is spanned by finitely many vectors: (i) `dim X` is finite, and every
linearly independent list spanning `X` has exactly `dim X` elements; (ii) any `dim X` linearly
independent vectors in `X` span `X`. -/
theorem spanning_bounds_dim {X : Type*} [AddCommGroup X] [Module ℝ X]
    (h : ∃ (m : ℕ) (x : Fin m → X), Submodule.span ℝ (Set.range x) = ⊤) :
    (Module.rank ℝ X).toENat ≠ ⊤ ∧
    (∀ (k : ℕ) (y : Fin k → X), LinearIndependent ℝ y → Submodule.span ℝ (Set.range y) = ⊤ →
      (k : ℕ∞) = (Module.rank ℝ X).toENat) ∧
    ∀ (k : ℕ) (z : Fin k → X), (k : ℕ∞) = (Module.rank ℝ X).toENat → LinearIndependent ℝ z →
      Submodule.span ℝ (Set.range z) = ⊤ := by
  obtain ⟨m, x, hx⟩ := h
  have : Module.Finite ℝ X := by
    rw [Module.finite_def, Submodule.fg_def]
    exact ⟨Set.range x, Set.finite_range x, hx⟩
  have hr : (Module.rank ℝ X).toENat = Module.finrank ℝ X := by
    rw [← Module.finrank_eq_rank]; simp
  refine ⟨by rw [hr]; exact ENat.natCast_ne_top _, fun k y hy hsp => ?_, fun k z hk hz => ?_⟩
  · rw [hr, Module.finrank_eq_card_basis (Module.Basis.mk hy hsp.ge), Fintype.card_fin]
  · rw [hr, Nat.cast_inj] at hk
    exact hz.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hk])

/-- `l01:ex:dims` (part: (a)) `dim ℝⁿ = n`: the standard basis vectors `e₁, …, eₙ` are independent
and span `ℝⁿ`, and any `n + 1` vectors in `ℝⁿ` are dependent. -/
theorem dims_Rn (n : ℕ) :
    (Module.rank ℝ (Fin n → ℝ)).toENat = n ∧
    LinearIndependent ℝ (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) ∧
    Submodule.span ℝ (Set.range fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) = ⊤ ∧
    ∀ z : Fin (n + 1) → Fin n → ℝ, ¬LinearIndependent ℝ z := by
  have hb : (fun i : Fin n => (Pi.single i 1 : Fin n → ℝ)) = ⇑(Pi.basisFun ℝ (Fin n)) :=
    funext fun i => by simp
  refine ⟨by simp, by rw [hb]; exact (Pi.basisFun ℝ (Fin n)).linearIndependent,
    by rw [hb]; exact (Pi.basisFun ℝ (Fin n)).span_eq, fun z hz => ?_⟩
  have := hz.fintype_card_le_finrank
  simp at this

/-- `l01:ex:dims` (part: (b)) `X = {a₀ + a₁x + a₂x²}` has dimension `3`: `1, x, x²` are independent
and span `X`, and no four polynomials in `X` are independent; and in general the polynomials of
degree `≤ n` have dimension `n + 1`.
DECISION: `dim` of a subspace given as a set: a `Submodule` with that carrier exists, and every such
`Submodule` has that dimension. -/
theorem dims_poly :
    let P2 : Set ℝ[X] := {p | ∃ a₀ a₁ a₂ : ℝ,
      p = Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2}
    let b : Fin 3 → ℝ[X] := ![1, Polynomial.X, Polynomial.X ^ 2]
    (∃ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = P2) ∧
    (∀ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = P2 → (Module.rank ℝ S).toENat = 3) ∧
    LinearIndependent ℝ b ∧ (Submodule.span ℝ (Set.range b) : Set ℝ[X]) = P2 ∧
    (∀ p : Fin 4 → ℝ[X], (∀ i, p i ∈ P2) → ¬LinearIndependent ℝ p) ∧
    ∀ n : ℕ, (∃ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = {p | p.degree ≤ (n : WithBot ℕ)}) ∧
      ∀ S : Submodule ℝ ℝ[X], (S : Set ℝ[X]) = {p | p.degree ≤ (n : WithBot ℕ)} →
        (Module.rank ℝ S).toENat = n + 1 := by
  intro P2 b
  have hb : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_three, b] at hg
    have h0 := congrArg (fun q : Polynomial ℝ => q.coeff 0) hg
    have h1 := congrArg (fun q : Polynomial ℝ => q.coeff 1) hg
    have h2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) hg
    simp [Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_X_pow] at h0 h1 h2
    fin_cases i <;> assumption
  have hspan : (Submodule.span ℝ (Set.range b) : Set ℝ[X]) = P2 := by
    ext p
    simp only [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun, Fin.sum_univ_three, P2,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c 0, c 1, c 2, by simp [b, Polynomial.smul_eq_C_mul]⟩
    · rintro ⟨a₀, a₁, a₂, rfl⟩
      exact ⟨![a₀, a₁, a₂], by simp [b, Polynomial.smul_eq_C_mul]⟩
  have hrank : (Module.rank ℝ (Submodule.span ℝ (Set.range b))).toENat = 3 := by
    rw [rank_span hb, Cardinal.mk_range_eq b hb.injective]
    simp
  refine ⟨⟨_, hspan⟩, fun S hS => ?_, hb, hspan, fun p hp hli => ?_, fun n => ?_⟩
  · obtain rfl : S = Submodule.span ℝ (Set.range b) := SetLike.coe_injective (hS.trans hspan.symm)
    exact hrank
  · have : Module.Finite ℝ (Submodule.span ℝ (Set.range b)) :=
      Module.Finite.span_of_finite ℝ (Set.finite_range b)
    let p' : Fin 4 → Submodule.span ℝ (Set.range b) := fun i =>
      ⟨p i, by rw [← SetLike.mem_coe, hspan]; exact hp i⟩
    have hli' : LinearIndependent ℝ p' :=
      LinearIndependent.of_comp (Submodule.span ℝ (Set.range b)).subtype hli
    have := hli'.fintype_card_le_finrank
    rw [finrank_span_eq_card hb] at this
    simp at this
  · have hc : (Polynomial.degreeLE ℝ (n : WithBot ℕ) : Set ℝ[X]) =
        {p | p.degree ≤ (n : WithBot ℕ)} := by
      ext p; simp [Polynomial.mem_degreeLE]
    refine ⟨⟨_, hc⟩, fun S hS => ?_⟩
    obtain rfl : S = Polynomial.degreeLE ℝ (n : WithBot ℕ) :=
      SetLike.coe_injective (hS.trans hc.symm)
    rw [← Polynomial.degreeLT_succ_eq_degreeLE, (Polynomial.degreeLTEquiv ℝ (n + 1)).rank_eq,
      rank_fin_fun]
    simp

/-- `l01:ex:dims` (part: (c)) `dim ℝ^{m×n} = mn`: the matrices `E_{ij}` with a single unit entry
are independent and span `ℝ^{m×n}`. -/
theorem dims_matrix (m n : ℕ) :
    (Module.rank ℝ (Matrix (Fin m) (Fin n) ℝ)).toENat = (m * n : ℕ) ∧
    LinearIndependent ℝ (fun ij : Fin m × Fin n => Matrix.single ij.1 ij.2 (1 : ℝ)) ∧
    Submodule.span ℝ (Set.range fun ij : Fin m × Fin n => Matrix.single ij.1 ij.2 (1 : ℝ)) =
      ⊤ := by
  have hb : (fun ij : Fin m × Fin n => Matrix.single ij.1 ij.2 (1 : ℝ)) =
      ⇑(Matrix.stdBasis ℝ (Fin m) (Fin n)) :=
    funext fun ij => by obtain ⟨i, j⟩ := ij; simp [Matrix.stdBasis_eq_single]
  refine ⟨?_, by rw [hb]; exact (Matrix.stdBasis ℝ (Fin m) (Fin n)).linearIndependent,
    by rw [hb]; exact (Matrix.stdBasis ℝ (Fin m) (Fin n)).span_eq⟩
  rw [← Module.finrank_eq_rank, Module.finrank_matrix]
  simp

/-- `l01:ex:dims` (part: (d)) The continuous functions `[0, 1] → ℝⁿ` have infinite dimension: for
every `k` and every nonzero `v ∈ ℝⁿ`, `v, tv, …, tᵏv` are linearly independent.
DECISION: `n ≥ 1` by convention (for `n = 0` the
space is `{0}`), as the book intends. Functions on the subtype `[0, 1]`, as in
`continuous_isVectorSpace`. -/
theorem dims_continuous (n : ℕ) (hn : 1 ≤ n) :
    (∃ S : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ),
      (S : Set (Set.Icc (0 : ℝ) 1 → Fin n → ℝ)) = {f | Continuous f}) ∧
    (∀ S : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ),
      (S : Set (Set.Icc (0 : ℝ) 1 → Fin n → ℝ)) = {f | Continuous f} →
        (Module.rank ℝ S).toENat = ⊤) ∧
    ∀ (k : ℕ) (v : Fin n → ℝ), v ≠ 0 →
      LinearIndependent ℝ
        (fun j : Fin (k + 1) => fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ (j : ℕ) • v) := by
  let C0 : Submodule ℝ (Set.Icc (0 : ℝ) 1 → Fin n → ℝ) :=
    { carrier := {f | Continuous f}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := continuous_const
      smul_mem' := fun c _ hf => hf.const_smul c }
  have hcont : ∀ (j : ℕ) (v : Fin n → ℝ),
      Continuous fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ j • v := fun j v => by fun_prop
  refine ⟨⟨C0, rfl⟩, fun S hS => ?_, fun k v hv => ch01_linearIndependent_pow_smul (k + 1) v hv⟩
  rw [Cardinal.toENat_eq_top, Cardinal.aleph0_le]
  intro k
  set v : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1 with hv_def
  have hv : v ≠ 0 := fun h => by simpa [hv_def] using congrFun h ⟨0, hn⟩
  let p' : Fin k → S := fun j => ⟨fun t => (t : ℝ) ^ (j : ℕ) • v, by
    rw [← SetLike.mem_coe, hS]; exact hcont j v⟩
  have hli : LinearIndependent ℝ p' :=
    LinearIndependent.of_comp S.subtype (ch01_linearIndependent_pow_smul k v hv)
  simpa using hli.cardinal_lift_le_rank

/-- Helper (no book label, l01:ex:dims): the zero input is piecewise continuous. -/
lemma ch07e_isPiecewiseContinuous_zero : IsPiecewiseContinuous 0 (0 : ℝ → Fin 1 → ℝ) :=
  fun _ => ⟨∅, fun _ _ _ => continuousWithinAt_const, fun _ hs => absurd hs (by simp)⟩

/-- Helper (no book label, l01:ex:dims): every solution in `odeSolutions A` is
`x(t) = e^{At}x(0)` (from `l07:thm:forced` with `u = 0`). -/
lemma ch07e_odeSolutions_eq (A : Matrix (Fin n) (Fin n) ℝ) (x : Set.Ici (0 : ℝ) → Fin n → ℝ)
    (hx : x ∈ odeSolutions A) (t : Set.Ici (0 : ℝ)) :
    x t = expm A t *ᵥ x ⟨0, Set.mem_Ici.mpr le_rfl⟩ := by
  have hX : IsCTSolutionOn A (0 : Matrix (Fin n) (Fin 1) ℝ) 0 0 (Set.IciExtend x) := by
    refine ⟨fun s hs => (hx ⟨s, hs⟩).continuousWithinAt, fun s hs _ => ?_⟩
    have h := hx ⟨s, hs⟩
    rwa [zero_mulVec, add_zero, Set.IciExtend_of_mem x hs]
  have h := (LinearSystems.variation_of_constants A 0 (Set.IciExtend x 0) 0
    ch07e_isPiecewiseContinuous_zero).2 _ hX rfl t t.2
  rw [Set.IciExtend_of_mem x t.2, Set.IciExtend_of_mem x (Set.mem_Ici.mpr le_rfl)] at h
  rw [h]
  simp [finalState]

/-- Helper (no book label, l01:ex:dims): `x(t) = e^{At}x₀` is in `odeSolutions A`. -/
lemma ch07e_expm_mem_odeSolutions (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    (fun t : Set.Ici (0 : ℝ) => expm A t *ᵥ x₀) ∈ odeSolutions A := by
  intro t
  refine ((expm_deriv A).2.2.2.2 x₀).1 t |>.hasDerivWithinAt.congr (fun s hs => ?_) ?_
  · exact Set.IciExtend_of_mem _ hs
  · exact Set.IciExtend_of_mem _ t.2

/-- Helper (no book label, l01:ex:dims): the linear map `x₀ ↦ (t ↦ e^{At}x₀)` on `[0, ∞)`. -/
noncomputable def ch07e_solMap (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Set.Ici (0 : ℝ) → Fin n → ℝ) where
  toFun x₀ := fun t => expm A t *ᵥ x₀
  map_add' x y := by ext t i; simp [mulVec_add]
  map_smul' c x := by ext t i; simp [mulVec_smul]

/-- `l01:ex:dims` (part: (e)) The solution space of `ẋ = Ax` has dimension `n`: each solution is
determined by `x(0)`, every `x(0)` produces a solution, the solution is `x(t) = e^{At}x(0)`, the
map `x(0) ↦ x(·)` is linear, and the solutions with `x(0) = e₁, …, eₙ` are independent and span the
solution space.
Uses `l07:thm:zi` and `l07:thm:forced` (existence and uniqueness of the zero-input solution,
on `ℝ` and, with `u = 0`, on `[0, ∞)`; proved in the book in Ch. 7).
DECISION: solutions are `odeSolutions A` (as in `ode_isVectorSpace`); "`x(0) ↦ x(·)` is linear" is:
the solution from `a x(0) + b z(0)` is `a x + b z`. -/
theorem dims_ode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let t₀ : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    (∃ S : Submodule ℝ (Set.Ici (0 : ℝ) → Fin n → ℝ),
      (S : Set (Set.Ici (0 : ℝ) → Fin n → ℝ)) = odeSolutions A) ∧
    (∀ S : Submodule ℝ (Set.Ici (0 : ℝ) → Fin n → ℝ),
      (S : Set (Set.Ici (0 : ℝ) → Fin n → ℝ)) = odeSolutions A → (Module.rank ℝ S).toENat = n) ∧
    (∀ x ∈ odeSolutions A, ∀ z ∈ odeSolutions A, x t₀ = z t₀ → x = z) ∧
    (∀ x₀ : Fin n → ℝ, ∃ x ∈ odeSolutions A, x t₀ = x₀) ∧
    (∀ x ∈ odeSolutions A, ∀ t : Set.Ici (0 : ℝ), x t = expm A t *ᵥ x t₀) ∧
    (∀ x ∈ odeSolutions A, ∀ z ∈ odeSolutions A, ∀ w ∈ odeSolutions A, ∀ a b : ℝ,
      w t₀ = a • x t₀ + b • z t₀ → w = a • x + b • z) ∧
    ∀ φ : Fin n → Set.Ici (0 : ℝ) → Fin n → ℝ,
      (∀ i, φ i ∈ odeSolutions A ∧ φ i t₀ = Pi.single i 1) →
        LinearIndependent ℝ φ ∧ ∀ x ∈ odeSolutions A, x ∈ Submodule.span ℝ (Set.range φ) := by
  intro t₀
  let L := ch07e_solMap A
  have hL : ∀ x₀, L x₀ = fun t : Set.Ici (0 : ℝ) => expm A t *ᵥ x₀ := fun _ => rfl
  have hK : ∀ x ∈ odeSolutions A, x = L (x t₀) := fun x hx => by
    rw [hL]; exact funext (ch07e_odeSolutions_eq A x hx)
  have hinj : Function.Injective L := fun x y h => by
    have := congrFun h t₀
    simpa [hL, t₀, expm_zero] using this
  have hrange : (LinearMap.range L : Set (Set.Ici (0 : ℝ) → Fin n → ℝ)) = odeSolutions A := by
    ext x
    refine ⟨fun ⟨x₀, hx₀⟩ => hx₀ ▸ ch07e_expm_mem_odeSolutions A x₀, fun hx => ⟨x t₀, ?_⟩⟩
    exact (hK x hx).symm
  refine ⟨⟨_, hrange⟩, fun S hS => ?_, fun x hx z hz h => ?_, fun x₀ => ?_,
    fun x hx t => congrFun (hK x hx) t, fun x hx z hz w hw a b h => ?_, fun φ hφ => ?_⟩
  · obtain rfl : S = LinearMap.range L := SetLike.coe_injective (hS.trans hrange.symm)
    rw [rank_range_of_injective L hinj, rank_fin_fun]
    simp
  · rw [hK x hx, hK z hz, h]
  · exact ⟨L x₀, ch07e_expm_mem_odeSolutions A x₀, by simp [hL, t₀, expm_zero]⟩
  · rw [hK w hw, h, map_add, map_smul, map_smul, ← hK x hx, ← hK z hz]
  · have hφe : φ = L ∘ Pi.basisFun ℝ (Fin n) := funext fun i => by
      rw [hK (φ i) (hφ i).1, (hφ i).2, Function.comp_apply, Pi.basisFun_apply]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [hφe]
      exact (Pi.basisFun ℝ (Fin n)).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hinj)
    · have hspan : Submodule.span ℝ (Set.range φ) = LinearMap.range L := by
        rw [hφe, Set.range_comp, Submodule.span_image, (Pi.basisFun ℝ (Fin n)).span_eq,
          Submodule.map_top]
      rw [hspan, hK x hx]
      exact LinearMap.mem_range_self L _

/-- `l01:thm:dimsub` If `Y` is a subspace of `X`, then `dim Y ≤ dim X` (in `ℕ∞`, finite or
not). -/
theorem dim_submodule_le {X : Type*} [AddCommGroup X] [Module ℝ X] (Y : Submodule ℝ X) :
    (Module.rank ℝ Y).toENat ≤ (Module.rank ℝ X).toENat := by
  exact OrderHomClass.mono _ (Submodule.rank_le Y)

/-! ### Basis and coordinates -/

/-- `l01:def:basis` `x₁, …, x_k` is a basis of `X` (independent, and `X = span{x₁, …, x_k}`) iff
it is a Mathlib `Basis` of `X`.
DECISION: drafts write "basis" as `LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤`
(the book's definition); this theorem is the match with Mathlib's `Basis`. A "set" of basis
vectors is a family `Fin k → X`. -/
theorem basis_iff_book {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} (x : Fin k → X) :
    (∃ b : Module.Basis (Fin k) ℝ X, ⇑b = x) ↔
      LinearIndependent ℝ x ∧ (Submodule.span ℝ (Set.range x) : Set X) = Set.univ := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.linearIndependent, by rw [b.span_eq, Submodule.top_coe]⟩
  · rintro ⟨hli, hsp⟩
    have htop : Submodule.span ℝ (Set.range x) = ⊤ := by
      rw [← SetLike.coe_set_eq, hsp, Submodule.top_coe]
    exact ⟨Module.Basis.mk hli htop.ge, Module.Basis.coe_mk hli htop.ge⟩

/-- `l01:pro:unique` If `x₁, …, x_k` is a basis of `X`, every `x ∈ X` is `α₁x₁ + ⋯ + α_kx_k` for a
unique choice of scalars `α₁, …, α_k`. -/
theorem unique_representation {X : Type*} [AddCommGroup X] [Module ℝ X] {k : ℕ} (x : Fin k → X)
    (hli : LinearIndependent ℝ x) (hsp : Submodule.span ℝ (Set.range x) = ⊤) (v : X) :
    ∃! α : Fin k → ℝ, v = ∑ i, α i • x i := by
  have hv : v ∈ Submodule.span ℝ (Set.range x) := by rw [hsp]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨α, hα⟩ := hv
  refine ⟨α, hα.symm, fun β hβ => ?_⟩
  have h := Fintype.linearIndependent_iff.1 hli (β - α) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [← hβ, hα, sub_self])
  funext i
  exact sub_eq_zero.1 (h i)

set_option linter.flexible false in
/-- `l01:ex:polycoord` In `X = {deg ≤ 2}`, the monomials `1, x, x²` form a basis, and
`α₀ + α₁x + α₂x²` has coordinates `(α₀, α₁, α₂)`; `3 - x²` has coordinates `(3, 0, -1)`. In the
basis `1, 1 + x, 1 + x + x²`, `3 - x² = 3·1 + 1·(1 + x) - 1·(1 + x + x²)`, so its coordinates
are `(3, 1, -1)`.
DECISION: "has coordinates `c`" is: `c` is the unique coefficient vector representing it. -/
theorem polycoord_example :
    let P2 : Set ℝ[X] := {p | p.degree ≤ 2}
    let b : Fin 3 → ℝ[X] := ![1, Polynomial.X, Polynomial.X ^ 2]
    let b' : Fin 3 → ℝ[X] := ![1, 1 + Polynomial.X, 1 + Polynomial.X + Polynomial.X ^ 2]
    let p : ℝ[X] := 3 - Polynomial.X ^ 2
    (LinearIndependent ℝ b ∧ (Submodule.span ℝ (Set.range b) : Set ℝ[X]) = P2) ∧
    (∀ (a₀ a₁ a₂ : ℝ) (α : Fin 3 → ℝ),
      Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2 =
        ∑ i, α i • b i ↔ α = ![a₀, a₁, a₂]) ∧
    (∀ α : Fin 3 → ℝ, p = ∑ i, α i • b i ↔ α = ![3, 0, -1]) ∧
    (LinearIndependent ℝ b' ∧ (Submodule.span ℝ (Set.range b') : Set ℝ[X]) = P2) ∧
    p = (3 : ℝ) • b' 0 + (1 : ℝ) • b' 1 - (1 : ℝ) • b' 2 ∧
    (∀ α : Fin 3 → ℝ, p = ∑ i, α i • b' i ↔ α = ![3, 1, -1]) := by
  intro P2 b b' p
  open Polynomial in
  have hq : ∀ q : ℝ[X], q.degree ≤ 2 →
      q = C (q.coeff 0) + C (q.coeff 1) * X + C (q.coeff 2) * X ^ 2 := by
    intro q hq
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp [coeff_C]
    · simp [coeff_X_pow]
    · have : q.coeff (n + 3) = 0 := by
        apply coeff_eq_zero_of_degree_lt
        refine lt_of_le_of_lt hq ?_
        exact_mod_cast (show (2 : ℕ) < n + 3 by omega)
      simp [this]
  open Polynomial in
  have hcoef : ∀ a₀ a₁ a₂ c₀ c₁ c₂ : ℝ, C a₀ + C a₁ * X + C a₂ * X ^ 2 =
      C c₀ + C c₁ * X + C c₂ * X ^ 2 ↔ a₀ = c₀ ∧ a₁ = c₁ ∧ a₂ = c₂ := by
    intro a₀ a₁ a₂ c₀ c₁ c₂
    constructor
    · intro h
      have h0 := congrArg (fun q : Polynomial ℝ => q.coeff 0) h
      have h1 := congrArg (fun q : Polynomial ℝ => q.coeff 1) h
      have h2 := congrArg (fun q : Polynomial ℝ => q.coeff 2) h
      simp [coeff_X, coeff_C, coeff_X_pow] at h0 h1 h2
      exact ⟨h0, h1, h2⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  open Polynomial in
  have hdeg : ∀ c₀ c₁ c₂ : ℝ, (C c₀ + C c₁ * X + C c₂ * X ^ 2).degree ≤ 2 := by
    intro c₀ c₁ c₂
    compute_degree
  have hvec : ∀ (α : Fin 3 → ℝ) (c₀ c₁ c₂ : ℝ),
      α = ![c₀, c₁, c₂] ↔ α 0 = c₀ ∧ α 1 = c₁ ∧ α 2 = c₂ := by
    intro α c₀ c₁ c₂
    constructor
    · rintro rfl
      simp
    · rintro ⟨h0, h1, h2⟩
      ext i; fin_cases i <;> simp [h0, h1, h2]
  open Polynomial in
  have hsb : ∀ α : Fin 3 → ℝ, ∑ i, α i • b i = C (α 0) + C (α 1) * X + C (α 2) * X ^ 2 := by
    intro α
    simp [b, Fin.sum_univ_three, Polynomial.smul_eq_C_mul]
  open Polynomial in
  have hsb' : ∀ α : Fin 3 → ℝ, ∑ i, α i • b' i =
      C (α 0 + α 1 + α 2) + C (α 1 + α 2) * X + C (α 2) * X ^ 2 := by
    intro α
    simp only [b', Fin.sum_univ_three, Polynomial.smul_eq_C_mul, map_add]
    simp
    ring
  open Polynomial in
  have hp : p = C 3 + C 0 * X + C (-1) * X ^ 2 := by
    simp [p, sub_eq_add_neg]
    exact (map_ofNat C 3).symm
  refine ⟨⟨?_, ?_⟩, fun a₀ a₁ a₂ α => ?_, fun α => ?_, ⟨?_, ?_⟩, ?_, fun α => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [hsb] at hg
    have := (hcoef (g 0) (g 1) (g 2) 0 0 0).1 (by rw [hg]; simp)
    intro i; fin_cases i
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  · ext q
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    change _ ↔ q.degree ≤ 2
    constructor
    · rintro ⟨c, rfl⟩
      rw [hsb]
      exact hdeg _ _ _
    · intro h
      refine ⟨![q.coeff 0, q.coeff 1, q.coeff 2], ?_⟩
      rw [hsb]
      exact (hq q h).symm
  · rw [hsb, hcoef, hvec]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0.symm, h1.symm, h2.symm⟩
  · rw [hp, hsb, hcoef, hvec]
    constructor <;> rintro ⟨h0, h1, h2⟩ <;> exact ⟨h0.symm, h1.symm, h2.symm⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [hsb'] at hg
    have := (hcoef _ _ _ 0 0 0).1 (by rw [hg]; simp)
    obtain ⟨h0, h1, h2⟩ := this
    intro i; fin_cases i
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
    · exact h2
  · ext q
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    change _ ↔ q.degree ≤ 2
    constructor
    · rintro ⟨c, rfl⟩
      rw [hsb']
      exact hdeg _ _ _
    · intro h
      refine ⟨![q.coeff 0 - q.coeff 1, q.coeff 1 - q.coeff 2, q.coeff 2], ?_⟩
      rw [hsb']
      conv_rhs => rw [hq q h]
      rw [hcoef]
      simp
  · simp [p, b', Polynomial.smul_eq_C_mul]
    rw [map_ofNat C 3]
    ring
  · rw [hp, hsb', hcoef, hvec]
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨by linarith, by linarith, by linarith⟩

/-- `l01:ex:standard` In `ℝⁿ` the standard basis `e₁, …, eₙ` is a basis, every
`x = (ξ₁, …, ξₙ)` equals `ξ₁e₁ + ⋯ + ξₙeₙ`, so its coordinates are its entries; in particular
`e₁` has coordinates `(1, 0, …, 0)`.
DECISION: `eᵢ = Pi.single i 1`; the claim about `e₁` needs `n ≥ 1` (hypothesis of that conjunct). -/
theorem standard_basis_example (n : ℕ) :
    let e : Fin n → Fin n → ℝ := fun i => Pi.single i 1
    (LinearIndependent ℝ e ∧ Submodule.span ℝ (Set.range e) = ⊤) ∧
    (∀ x : Fin n → ℝ, x = ∑ i, x i • e i) ∧
    (∀ x α : Fin n → ℝ, x = ∑ i, α i • e i ↔ α = x) ∧
    ∀ h : 0 < n, ∀ α : Fin n → ℝ, e ⟨0, h⟩ = ∑ i, α i • e i ↔ α = Pi.single ⟨0, h⟩ 1 := by
  intro e
  have hb : e = ⇑(Pi.basisFun ℝ (Fin n)) := funext fun i => by simp [e]
  have hrep : ∀ x α : Fin n → ℝ, x = ∑ i, α i • e i ↔ α = x := by
    intro x α
    have : ∑ i, α i • e i = α := by ext j; simp [e, Pi.single_apply]
    rw [this]
    exact eq_comm
  exact ⟨⟨by rw [hb]; exact (Pi.basisFun ℝ (Fin n)).linearIndependent,
    by rw [hb]; exact (Pi.basisFun ℝ (Fin n)).span_eq⟩, fun x => (hrep x x).2 rfl, hrep,
    fun _ α => hrep _ α⟩

set_option linter.flexible false in
/-- `l01:ex:cobnum` (part: the computation) In `ℝ²`, old basis `e₁, e₂`, new basis `y₁ = (1, 1)`,
`y₂ = (1, -1)`: `e₁ = ½y₁ + ½y₂` and `e₂ = ½y₁ - ½y₂` (the only such coefficients), so
`T = [½, ½; ½, -½]`; `x = (3, 1)` has new coordinates `Tα = (2, 1)`, and indeed
`2y₁ + y₂ = (3, 1)`; `T = [y₁ y₂]⁻¹`. -/
theorem cobnum_example :
    let e₁ : Fin 2 → ℝ := ![1, 0]
    let e₂ : Fin 2 → ℝ := ![0, 1]
    let y₁ : Fin 2 → ℝ := ![1, 1]
    let y₂ : Fin 2 → ℝ := ![1, -1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    (LinearIndependent ℝ ![y₁, y₂] ∧ Submodule.span ℝ (Set.range ![y₁, y₂]) = ⊤) ∧
    (∀ a b : ℝ, e₁ = a • y₁ + b • y₂ ↔ a = 1 / 2 ∧ b = 1 / 2) ∧
    (∀ a b : ℝ, e₂ = a • y₁ + b • y₂ ↔ a = 1 / 2 ∧ b = -1 / 2) ∧
    T *ᵥ ![3, 1] = ![2, 1] ∧
    (∀ β₁ β₂ : ℝ, ![3, 1] = β₁ • y₁ + β₂ • y₂ ↔ β₁ = 2 ∧ β₂ = 1) ∧
    (2 : ℝ) • y₁ + (1 : ℝ) • y₂ = ![3, 1] ∧
    T = Y⁻¹ := by
  intro e₁ e₂ y₁ y₂ T Y
  refine ⟨⟨?_, ?_⟩, fun a b => ?_, fun a b => ?_, ?_, fun a b => ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [y₁, y₂] at h0 h1
    constructor <;> linarith
  · refine eq_top_iff.2 fun v _ => ?_
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![(v 0 + v 1) / 2, (v 0 - v 1) / 2], ?_⟩
    ext i; fin_cases i <;> simp [Fin.sum_univ_two, y₁, y₂] <;> ring
  · constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [e₁, y₁, y₂] at h0 h1
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      ext i; fin_cases i <;> norm_num [e₁, y₁, y₂]
  · constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [e₂, y₁, y₂] at h0 h1
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      ext i; fin_cases i <;> norm_num [e₂, y₁, y₂]
  · ext i; fin_cases i <;> norm_num [T, mulVec, dotProduct, Fin.sum_univ_two]
  · constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [y₁, y₂] at h0 h1
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      ext i; fin_cases i <;> norm_num [y₁, y₂]
  · ext i; fin_cases i <;> norm_num [y₁, y₂]
  · refine (Matrix.inv_eq_right_inv ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [T, Y, Matrix.mul_apply, Fin.sum_univ_two]

/-- `l01:ex:cobnum` (part: the general fact) When the old basis is the standard one and the new
basis `y₁, …, yₙ` are the columns of `Y`, the change of basis matrix `T` (whose `i`-th column holds
the new coordinates of `eᵢ`) is `Y⁻¹`.
DECISION: "the `i`-th column of `T` holds the new coordinates of `eᵢ`" is `Y (T·ᵢ) = eᵢ`. -/
theorem cob_standard_inverse {n : ℕ} (Y T : Matrix (Fin n) (Fin n) ℝ)
    (hY : LinearIndependent ℝ (fun j i => Y i j))
    (hT : ∀ i : Fin n, Y *ᵥ (fun j => T j i) = Pi.single i 1) :
    T = Y⁻¹ := by
  have _ := hY -- independence of the columns is not needed: `Y * T = 1` forces `T = Y⁻¹`
  have h : Y * T = 1 := by
    ext i j
    have := congrFun (hT j) i
    simp only [mulVec, dotProduct] at this
    rw [Matrix.mul_apply, this, Matrix.one_apply, Pi.single_apply]
  exact (Matrix.inv_eq_right_inv h).symm

/-! ### Norms -/

/-- `l01:def:norm` (part: the book's norms are Mathlib's) A function `N : X → ℝ` satisfies
(N1)–(N4) iff it is a Mathlib `Seminorm ℝ X` vanishing only at `0`.
DECISION: the book's norm is the `IsNorm` (a function on a given vector space, not a
Mathlib `Norm` instance); this theorem is the match. -/
theorem isNorm_iff_seminorm {X : Type*} [AddCommGroup X] [Module ℝ X] (N : X → ℝ) :
    IsNorm N ↔ ∃ p : Seminorm ℝ X, ⇑p = N ∧ ∀ x, p x = 0 → x = 0 := by
  constructor
  · rintro ⟨-, hdef, hsmul, htri⟩
    let p : Seminorm ℝ X :=
      { toFun := N
        map_zero' := (hdef 0).2 rfl
        add_le' := htri
        neg' := fun x => by simpa using hsmul (-1) x
        smul' := fun a x => by rw [hsmul, Real.norm_eq_abs] }
    exact ⟨p, rfl, fun x hx => (hdef x).1 hx⟩
  · rintro ⟨p, rfl, hp⟩
    refine ⟨apply_nonneg p, fun x => ⟨hp x, fun h => by rw [h]; exact map_zero p⟩,
      fun a x => by rw [map_smul_eq_mul, Real.norm_eq_abs], map_add_le_add p⟩

/-- `l01:def:norm` (part: Mathlib's norms are norms) The norm of a Mathlib normed real vector space
satisfies (N1)–(N4). -/
theorem isNorm_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsNorm (fun x : X => ‖x‖) := by
  exact ⟨norm_nonneg, fun _ => norm_eq_zero,
    fun a x => by rw [← Real.norm_eq_abs]; exact norm_smul a x, norm_add_le⟩

/-- `l01:ex:normsRn` (part: the three norms) On `ℝⁿ`, the 1-norm `∑ |ξᵢ|`, the 2-norm
`√(∑ ξᵢ²)` and the ∞-norm `maxᵢ |ξᵢ|` are norms, and `‖x‖_∞ ≤ ‖x‖₂ ≤ ‖x‖₁` for every `x`.
DECISION: the 2-norm is `√(x ⬝ᵥ x)` (dot product convention); the ∞-norm is `⨆ i, |x i|` (for
`n = 0` the empty supremum is `0`); Mathlib's `‖·‖` on `Fin n → ℝ` is not used. -/
theorem normsRn_example (n : ℕ) :
    let n₁ : (Fin n → ℝ) → ℝ := fun x => ∑ i, |x i|
    let n₂ : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
    let nInf : (Fin n → ℝ) → ℝ := fun x => ⨆ i, |x i|
    IsNorm n₁ ∧ IsNorm n₂ ∧ IsNorm nInf ∧ ∀ x, nInf x ≤ n₂ x ∧ n₂ x ≤ n₁ x := by
  intro n₁ n₂ nInf
  have hbdd : ∀ x : Fin n → ℝ, BddAbove (Set.range fun i => |x i|) :=
    fun x => (Set.finite_range _).bddAbove
  have hInf0 : ∀ x : Fin n → ℝ, 0 ≤ nInf x := fun x => Real.iSup_nonneg fun i => abs_nonneg _
  refine ⟨⟨fun x => Finset.sum_nonneg fun i _ => abs_nonneg _, fun x => ?_, fun a x => ?_,
      fun x y => ?_⟩, ⟨fun x => Real.sqrt_nonneg _, fun x => ?_, fun a x => ?_, fun x y => ?_⟩,
      ⟨hInf0, fun x => ?_, fun a x => ?_, fun x y => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · constructor
    · intro h
      ext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (x i)).1 h i
        (Finset.mem_univ _)
      simpa using this
    · rintro rfl; simp [n₁]
  · simp only [n₁, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  · simp only [n₁, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le _ _
  · simp only [n₂]
    rw [Real.sqrt_eq_zero (show 0 ≤ x ⬝ᵥ x from
      Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))]
    exact dotProduct_self_eq_zero
  · simp only [n₂, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
    rw [Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs]
  · simp only [n₂, l01_sqrt_dot_eq_norm, WithLp.toLp_add]
    exact norm_add_le _ _
  · constructor
    · intro h
      ext i
      have := le_ciSup (hbdd x) i
      have h2 : |x i| ≤ 0 := by simpa [nInf, h] using this
      simpa using abs_nonpos_iff.1 h2
    · rintro rfl; simp [nInf]
  · simp only [nInf, Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [Real.mul_iSup_of_nonneg (abs_nonneg a)]
  · refine Real.iSup_le (fun i => ?_) (add_nonneg (hInf0 x) (hInf0 y))
    exact (abs_add_le _ _).trans (add_le_add (le_ciSup (hbdd x) i) (le_ciSup (hbdd y) i))
  · refine Real.iSup_le (fun i => Real.abs_le_sqrt ?_) (Real.sqrt_nonneg _)
    simp only [dotProduct, sq]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  · have hs : x ⬝ᵥ x = ∑ i, |x i| ^ 2 := by simp [dotProduct, sq]
    simp only [n₂, n₁]
    rw [hs, Real.sqrt_le_left (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- `l01:ex:normsRn` (part: the values at `(3, -4)`) `‖(3, -4)‖₁ = 7`, `‖(3, -4)‖₂ = 5`,
`‖(3, -4)‖_∞ = 4`. -/
theorem normsRn_values :
    let x : Fin 2 → ℝ := ![3, -4]
    ∑ i, |x i| = 7 ∧ Real.sqrt (x ⬝ᵥ x) = 5 ∧ (⨆ i, |x i|) = 4 := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · simp [x, Fin.sum_univ_two]
    norm_num
  · rw [show x ⬝ᵥ x = 5 ^ 2 by simp [x, dotProduct, Fin.sum_univ_two]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  · apply le_antisymm
    · exact ciSup_le fun i => by fin_cases i <;> norm_num [x]
    · have := le_ciSup (Set.finite_range (fun i => |x i|)).bddAbove 1
      simpa [x] using this

/-- `l01:ex:normsfun` (part: the three norms) On `C([0, 1], ℝⁿ)`, for any norm `‖·‖` on `ℝⁿ`,
`L₁: ∫₀¹ ‖f(t)‖ dt`, `L₂: √(∫₀¹ ‖f(t)‖² dt)` and `L_∞: max_{t∈[0,1]} ‖f(t)‖` are norms.
DECISION: `C([0, 1], ℝⁿ)` is Mathlib's `C(Set.Icc 0 1, Fin n → ℝ)`; integrals are interval
integrals of the constant extension `Set.IccExtend`; the maximum is the supremum over `[0, 1]`
(attained, by compactness). -/
theorem normsfun_example (n : ℕ) (N : (Fin n → ℝ) → ℝ) (hN : IsNorm N) :
    let ext : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) → ℝ → Fin n → ℝ :=
      fun f => Set.IccExtend (zero_le_one' ℝ) f
    IsNorm (fun f => ∫ t in (0 : ℝ)..1, N (ext f t)) ∧
    IsNorm (fun f => Real.sqrt (∫ t in (0 : ℝ)..1, N (ext f t) ^ 2)) ∧
    IsNorm (fun f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) => ⨆ t : Set.Icc (0 : ℝ) 1, N (f t)) := by
  intro ext
  have hNc := l01_isNorm_continuous N hN
  obtain ⟨h0, hdef, hsm, htri⟩ := hN
  have hext : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ), Continuous (ext f) :=
    fun f => f.continuous.Icc_extend'
  have hc : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ), Continuous fun t => N (ext f t) :=
    fun f => hNc.comp (hext f)
  have hadd : ∀ f g : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ), ∀ t, ext (f + g) t = ext f t + ext g t :=
    fun f g t => by simp [ext, Set.IccExtend_apply]
  have hsmul : ∀ (a : ℝ) (f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ)), ∀ t, ext (a • f) t = a • ext f t :=
    fun a f t => by simp [ext, Set.IccExtend_apply]
  have hzero : ∀ t, ext 0 t = 0 := fun t => by simp [ext, Set.IccExtend_apply]
  have hval : ∀ (f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ)) (t : Set.Icc (0 : ℝ) 1), ext f t = f t :=
    fun f t => Set.IccExtend_val _ _ t
  -- a continuous map whose values have norm zero on `[0, 1]` is zero
  have hz : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, N (ext f t) = 0) → f = 0 := by
    intro f h
    ext t i
    have := (hdef _).1 (h t t.2)
    rw [hval] at this
    simp [this]
  have hN0 : N 0 = 0 := (hdef 0).2 rfl
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hbdd : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ),
      BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => N (f t)) :=
    fun f => (isCompact_range (hNc.comp f.continuous)).bddAbove
  have hS0 : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ), 0 ≤ ⨆ t : Set.Icc (0 : ℝ) 1, N (f t) :=
    fun f => Real.iSup_nonneg fun t => h0 _
  refine ⟨⟨fun f => ?_, fun f => ⟨fun h => ?_, ?_⟩, fun a f => ?_, fun f g => ?_⟩,
    ⟨fun f => Real.sqrt_nonneg _, fun f => ⟨fun h => ?_, ?_⟩, fun a f => ?_, fun f g => ?_⟩,
    ⟨hS0, fun f => ⟨fun h => ?_, ?_⟩, fun a f => ?_, fun f g => ?_⟩⟩
  -- L₁
  · exact intervalIntegral.integral_nonneg zero_le_one fun t _ => h0 _
  · exact hz f (l01_eq_zero_of_integral_eq_zero (hc f) (fun t => h0 _) h)
  · rintro rfl; simp [hzero, hN0]
  · simp only [hsmul, hsm]
    exact intervalIntegral.integral_const_mul _ _
  · simp only [hadd]
    rw [← intervalIntegral.integral_add ((hc f).intervalIntegrable 0 1)
      ((hc g).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((hNc.comp ((hext f).add (hext g))).intervalIntegrable 0 1)
      (((hc f).add (hc g)).intervalIntegrable 0 1) fun t _ => htri _ _
  -- L₂
  · have h2 : ∫ t in (0 : ℝ)..1, N (ext f t) ^ 2 = 0 := by
      rwa [Real.sqrt_eq_zero (intervalIntegral.integral_nonneg zero_le_one
        fun t _ => sq_nonneg _)] at h
    have := l01_eq_zero_of_integral_eq_zero ((hc f).pow 2) (fun t => sq_nonneg _) h2
    exact hz f fun t ht => pow_eq_zero_iff (two_ne_zero) |>.1 (this t ht)
  · rintro rfl; simp [hzero, hN0]
  · simp only [hsmul, hsm, mul_pow, sq_abs]
    rw [intervalIntegral.integral_const_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  · simp only [hadd]
    refine le_trans (Real.sqrt_le_sqrt (intervalIntegral.integral_mono_on zero_le_one
      (((hNc.comp ((hext f).add (hext g))).pow 2).intervalIntegrable 0 1)
      ((((hc f).add (hc g))).pow 2 |>.intervalIntegrable 0 1) fun t _ => ?_))
      (l01_minkowski (hc f) (hc g))
    exact pow_le_pow_left₀ (h0 _) (htri _ _) 2
  -- L_∞
  · apply hz f
    intro t ht
    have h1 := le_ciSup (hbdd f) ⟨t, ht⟩
    beta_reduce at h
    rw [h] at h1
    rw [show ext f t = f ⟨t, ht⟩ from hval f ⟨t, ht⟩]
    exact le_antisymm h1 (h0 _)
  · rintro rfl; simp [hN0]
  · simp only [ContinuousMap.smul_apply, hsm]
    rw [Real.mul_iSup_of_nonneg (abs_nonneg a)]
  · refine Real.iSup_le (fun t => ?_) (add_nonneg (hS0 f) (hS0 g))
    exact (htri _ _).trans (add_le_add (le_ciSup (hbdd f) t) (le_ciSup (hbdd g) t))

/-- `l01:ex:normsfun` (part: the values for `f(t) = t`) For the scalar signal `f(t) = t` on
`[0, 1]`: `‖f‖₁ = ∫₀¹ t dt = ½`, `‖f‖₂ = (∫₀¹ t² dt)^{1/2} = 1/√3`, `‖f‖_∞ = 1`.
DECISION: on `ℝ` the fixed norm is `|·|`. -/
theorem normsfun_values :
    (∫ t in (0 : ℝ)..1, |t|) = 1 / 2 ∧ Real.sqrt (∫ t in (0 : ℝ)..1, |t| ^ 2) = 1 / Real.sqrt 3 ∧
    (⨆ t : Set.Icc (0 : ℝ) 1, |(t : ℝ)|) = 1 := by
  have h1 : Set.EqOn (fun t : ℝ => |t|) (fun t => t) (Set.uIcc 0 1) := fun t ht => by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact abs_of_nonneg ht.1
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr h1, integral_id]
    norm_num
  · have h2 : (∫ t in (0 : ℝ)..1, t ^ 2) = 3⁻¹ := by norm_num [integral_pow]
    simp only [sq_abs]
    rw [h2, Real.sqrt_inv, one_div]
  · have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 => |(t : ℝ)|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (abs_of_nonneg t.2.1).trans_le t.2.2
    apply le_antisymm
    · exact ciSup_le fun t => (abs_of_nonneg t.2.1).trans_le t.2.2
    · have := le_ciSup hb ⟨1, zero_le_one, le_rfl⟩
      simpa using this

/-! ### Inner products -/

/-- `l01:def:ip` (part: the book's inner products are Mathlib's) A function `B : X × X → ℝ`
satisfies (I1)–(I5) iff it is the inner product of a Mathlib `InnerProductSpace.Core ℝ X`.
DECISION: the book's inner product is the `IsInnerProduct`; theorems "in an inner product
space" use Mathlib's `[NormedAddCommGroup X] [InnerProductSpace ℝ X]`, with `⟪x, y⟫_ℝ` and the
induced norm `‖x‖ = √⟪x, x⟫` as the book's `‖x‖₂` (`isInnerProduct_inner`). -/
theorem isInnerProduct_iff_core {X : Type*} [AddCommGroup X] [Module ℝ X] (B : X → X → ℝ) :
    IsInnerProduct B ↔ ∃ c : InnerProductSpace.Core ℝ X, ∀ x y, c.inner x y = B x y := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨{ inner := B
              conj_inner_symm := fun x y => by simp [h1 x y]
              re_inner_nonneg := fun x => by simpa using h2 x
              add_left := fun x y z => by rw [h1, h5, h1 z, h1 z]
              smul_left := fun x y r => by simp [h1 _ y, h4]
              definite := fun x hx => (h3 x).1 hx }, fun x y => rfl⟩
  · rintro ⟨c, hc⟩
    have hsymm : ∀ x y, B x y = B y x := fun x y => by
      rw [← hc, ← hc, ← c.conj_inner_symm]; simp
    refine ⟨hsymm, fun x => ?_, fun x => ⟨fun hx => c.definite x (by rw [hc]; exact hx), ?_⟩,
      fun x y a => ?_, fun x y z => ?_⟩
    · simpa [hc] using c.re_inner_nonneg x
    · rintro rfl
      have := c.smul_left 0 0 0
      simpa [hc] using this
    · rw [hsymm, ← hc, c.smul_left, hc, hsymm]; simp
    · rw [hsymm, ← hc, c.add_left, hc, hc, hsymm, hsymm z]

/-- `l01:def:ip` (part: Mathlib's inner products are inner products) The inner product of a Mathlib
real inner product space satisfies (I1)–(I5), and its norm is `‖x‖ = √⟪x, x⟫`. -/
theorem isInnerProduct_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    IsInnerProduct (fun x y : X => ⟪x, y⟫_ℝ) ∧ ∀ x : X, ‖x‖ = Real.sqrt ⟪x, x⟫_ℝ := by
  exact ⟨⟨fun x y => real_inner_comm y x, fun x => real_inner_self_nonneg,
    fun _ => inner_self_eq_zero, fun x y a => real_inner_smul_right x y a,
    fun x y z => inner_add_right x y z⟩, fun x => norm_eq_sqrt_real_inner x⟩

/-- `l01:ex:ipRn` On `ℝⁿ`, `⟨x, y⟩ = ∑ αᵢβᵢ = xᵀy` is an inner product; `(1, 2)` and `(2, -1)` are
orthogonal. -/
theorem ipRn_example (n : ℕ) :
    IsInnerProduct (fun x y : Fin n → ℝ => x ⬝ᵥ y) ∧
    (∀ x y : Fin n → ℝ, x ⬝ᵥ y = ∑ i, x i * y i) ∧
    (![1, 2] : Fin 2 → ℝ) ⬝ᵥ ![2, -1] = 0 := by
  refine ⟨⟨dotProduct_comm, fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i),
    fun _ => dotProduct_self_eq_zero, fun x y a => (dotProduct_smul a x y).trans (smul_eq_mul _ _),
    fun x y z => dotProduct_add x y z⟩, fun _ _ => rfl, ?_⟩
  simp [dotProduct, Fin.sum_univ_two]

/-- `l01:ex:ipfun` (part: the inner product) On `C([0, 1], ℝⁿ)`, `⟨f, g⟩ = ∫₀¹ f(t)ᵀg(t) dt` is an
inner product; in particular (definiteness, by continuity) `∫₀¹ ‖f(t)‖₂² dt = 0` forces `f ≡ 0`.
DECISION: as in `normsfun_example` (`C(Set.Icc 0 1, Fin n → ℝ)`, `Set.IccExtend`). -/
theorem ipfun_example (n : ℕ) :
    let ext : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ) → ℝ → Fin n → ℝ :=
      fun f => Set.IccExtend (zero_le_one' ℝ) f
    IsInnerProduct (fun f g => ∫ t in (0 : ℝ)..1, ext f t ⬝ᵥ ext g t) ∧
    ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ), ∫ t in (0 : ℝ)..1, ext f t ⬝ᵥ ext f t = 0 → f = 0 := by
  intro ext
  have hext : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ), Continuous (ext f) :=
    fun f => f.continuous.Icc_extend'
  have hcont : ∀ f g : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ),
      Continuous fun t => ext f t ⬝ᵥ ext g t := fun f g => (hext f).dotProduct (hext g)
  have hdef : ∀ f : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ),
      ∫ t in (0 : ℝ)..1, ext f t ⬝ᵥ ext f t = 0 → f = 0 := by
    intro f hf
    have h := l01_eq_zero_of_integral_eq_zero (hcont f f)
      (fun t => Finset.sum_nonneg fun i _ => mul_self_nonneg _) hf
    ext t i
    have ht := dotProduct_self_eq_zero.1 (h t t.2)
    have : ext f t = f t := Set.IccExtend_val _ _ t
    rw [this] at ht
    simp [ht]
  refine ⟨⟨fun f g => ?_, fun f => ?_, fun f => ⟨hdef f, ?_⟩, fun f g a => ?_,
    fun f g k => ?_⟩, hdef⟩
  · simp only [dotProduct_comm]
  · exact intervalIntegral.integral_nonneg zero_le_one
      fun t _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · rintro rfl
    simp [ext, Set.IccExtend_apply]
  · have : ∀ t, ext (a • g) t = a • ext g t := fun t => by simp [ext, Set.IccExtend_apply]
    simp only [this, dotProduct_smul, smul_eq_mul]
    exact intervalIntegral.integral_const_mul a _
  · have : ∀ t, ext (g + k) t = ext g t + ext k t := fun t => by simp [ext, Set.IccExtend_apply]
    simp only [this, dotProduct_add]
    exact intervalIntegral.integral_add ((hcont f g).intervalIntegrable 0 1)
      ((hcont f k).intervalIntegrable 0 1)

/-- `l01:ex:ipfun` (part: the value) `f(t) = 1` and `g(t) = t - ½` are orthogonal:
`⟨f, g⟩ = ∫₀¹ (t - ½) dt = ½ - ½ = 0`. -/
theorem ipfun_values :
    (∫ t in (0 : ℝ)..1, (1 : ℝ) * (t - 1 / 2)) = 0 ∧
      (∫ t in (0 : ℝ)..1, (t - 1 / 2)) = 1 / 2 - 1 / 2 := by
  have h : (∫ t in (0 : ℝ)..1, (t - 1 / 2)) = 1 / 2 - 1 / 2 := by
    rw [intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    norm_num
  refine ⟨?_, h⟩
  simp only [one_mul]
  rw [h]
  norm_num

/-- `l01:thm:cs` Cauchy–Schwarz: `|⟨x, y⟩| ≤ ‖x‖₂‖y‖₂`, with equality iff `x` and `y` are linearly
dependent.
DECISION: in a Mathlib real inner product space (`isInnerProduct_inner`). -/
theorem cauchy_schwarz {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (x y : X) :
    |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ ∧ (|⟪x, y⟫_ℝ| = ‖x‖ * ‖y‖ ↔ ¬LinearIndependent ℝ ![x, y]) := by
  refine ⟨abs_real_inner_le_norm x y, ?_⟩
  have h : ‖⟪x, y⟫_ℝ‖ = ‖x‖ * ‖y‖ ↔ x = 0 ∨ ∃ r : ℝ, y = r • x :=
    (norm_inner_eq_norm_tfae ℝ x y).out 1 3
  rw [← Real.norm_eq_abs, h]
  by_cases hx : x = 0
  · subst hx
    simp only [true_or, true_iff]
    exact fun h => h.ne_zero 0 (by simp)
  · rw [LinearIndependent.pair_iff' hx]
    simp only [hx, false_or, not_forall, not_not]
    exact ⟨fun ⟨r, h⟩ => ⟨r, h.symm⟩, fun ⟨r, h⟩ => ⟨r, h.symm⟩⟩

/-! ### Orthonormal vectors and Gram–Schmidt -/

/-- `l01:def:orthonormal` `x₁, …, x_k` are orthonormal (`⟨xᵢ, xⱼ⟩ = 0` for `i ≠ j` and
`‖xᵢ‖₂ = √⟨xᵢ, xᵢ⟩ = 1`) iff Mathlib's `Orthonormal ℝ x`.
DECISION: drafts use Mathlib's `Orthonormal`; this theorem is the match. -/
theorem orthonormal_iff_book {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k : ℕ}
    (x : Fin k → X) :
    Orthonormal ℝ x ↔ (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ = 0) ∧ ∀ i, Real.sqrt ⟪x i, x i⟫_ℝ = 1 := by
  unfold Orthonormal
  simp only [← norm_eq_sqrt_real_inner]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun i j hij => h2 hij, h1⟩,
    fun ⟨h2, h1⟩ => ⟨h1, fun i j hij => h2 i j hij⟩⟩

/-- `l01:pro:orthind` Orthonormal vectors are linearly independent. -/
theorem orthonormal_linearIndependent {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {k : ℕ} (x : Fin k → X) (hx : Orthonormal ℝ x) :
    LinearIndependent ℝ x := by
  exact hx.linearIndependent

/-- `l01:thm:gs` (part: the theorem) Gram–Schmidt: for linearly independent `v₁, …, v_k` and
`uⱼ = vⱼ - ∑_{i<j} ⟨vⱼ, qᵢ⟩qᵢ`, `qⱼ = uⱼ/‖uⱼ‖₂`: every `uⱼ ≠ 0`, `q₁, …, q_k` are orthonormal, and
`span{q₁, …, qⱼ} = span{v₁, …, vⱼ}` for every `j`.
DECISION: the recursion is stated for any `u, q` satisfying it (it determines them); `qⱼ` is
`‖uⱼ‖⁻¹ • uⱼ`, well defined because `uⱼ ≠ 0` is claimed. -/
theorem gram_schmidt {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k : ℕ}
    (v : Fin k → X) (hv : LinearIndependent ℝ v) (u q : Fin k → X)
    (hu : ∀ j, u j = v j - ∑ i ∈ Finset.Iio j, ⟪v j, q i⟫_ℝ • q i)
    (hq : ∀ j, q j = ‖u j‖⁻¹ • u j) :
    (∀ j, u j ≠ 0) ∧ Orthonormal ℝ q ∧
    ∀ j, Submodule.span ℝ (q '' Set.Iic j) = Submodule.span ℝ (v '' Set.Iic j) := by
  have hug : u = InnerProductSpace.gramSchmidt ℝ v := by
    funext j
    induction j using WellFoundedLT.induction with
    | _ j ih =>
      rw [hu, gramSchmidt_book_rec]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hqi : q i = InnerProductSpace.gramSchmidtNormed ℝ v i := by
        rw [hq, ih i (Finset.mem_Iio.mp hi)]
        simp [InnerProductSpace.gramSchmidtNormed]
      rw [hqi]
  have hqg : q = InnerProductSpace.gramSchmidtNormed ℝ v := by
    funext j
    rw [hq, hug]
    simp [InnerProductSpace.gramSchmidtNormed]
  refine ⟨fun j => hug ▸ InnerProductSpace.gramSchmidt_ne_zero j hv,
    hqg ▸ InnerProductSpace.gramSchmidtNormed_orthonormal hv, fun j => ?_⟩
  rw [hqg, InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iic]

/-- `l01:thm:gs` (part: Mathlib's Gram–Schmidt is the book's) For linearly independent `v`,
Mathlib's `gramSchmidt` and `gramSchmidtNormed` satisfy the book's recursion. -/
theorem gramSchmidt_eq_book {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {k : ℕ}
    (v : Fin k → X) (hv : LinearIndependent ℝ v) (j : Fin k) :
    InnerProductSpace.gramSchmidt ℝ v j =
      v j - ∑ i ∈ Finset.Iio j, ⟪v j, InnerProductSpace.gramSchmidtNormed ℝ v i⟫_ℝ •
        InnerProductSpace.gramSchmidtNormed ℝ v i ∧
    InnerProductSpace.gramSchmidtNormed ℝ v j =
      ‖InnerProductSpace.gramSchmidt ℝ v j‖⁻¹ • InnerProductSpace.gramSchmidt ℝ v j := by
  have _ := hv -- linear independence is not needed for the recursion
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ v j).symm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [InnerProductSpace.gramSchmidtNormed, real_inner_smul_right, smul_smul,
      RCLike.ofReal_real_eq_id, id, real_inner_comm (v j)]
    congr 1
    ring
  · simp [InnerProductSpace.gramSchmidtNormed]

set_option linter.flexible false in
/-- `l01:ex:gs` Gram–Schmidt on `v₁ = (1, 1, 0)`, `v₂ = (1, 0, 1)`, `v₃ = (0, 1, 1)` (a basis of
`ℝ³`): every step of the book's computation, the orthonormality check, `QᵀQ = I` for
`Q = [q₁ q₂ q₃]`, and `V = QR` with `R` upper triangular.
DECISION: Euclidean quantities as dot products (`‖x‖₂ = √(x ⬝ᵥ x)`). -/
theorem gs_example :
    let v₁ : Fin 3 → ℝ := ![1, 1, 0]
    let v₂ : Fin 3 → ℝ := ![1, 0, 1]
    let v₃ : Fin 3 → ℝ := ![0, 1, 1]
    let q₁ : Fin 3 → ℝ := (1 / Real.sqrt 2) • ![1, 1, 0]
    let u₂ : Fin 3 → ℝ := ![1 / 2, -1 / 2, 1]
    let q₂ : Fin 3 → ℝ := (1 / Real.sqrt 6) • ![1, -1, 2]
    let u₃ : Fin 3 → ℝ := ![-2 / 3, 2 / 3, 2 / 3]
    let q₃ : Fin 3 → ℝ := (1 / Real.sqrt 3) • ![-1, 1, 1]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![q₁, q₂, q₃] j i
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![v₁, v₂, v₃] j i
    (LinearIndependent ℝ ![v₁, v₂, v₃] ∧ Submodule.span ℝ (Set.range ![v₁, v₂, v₃]) = ⊤) ∧
    Real.sqrt (v₁ ⬝ᵥ v₁) = Real.sqrt 2 ∧ q₁ = (1 / Real.sqrt (v₁ ⬝ᵥ v₁)) • v₁ ∧
    v₂ ⬝ᵥ q₁ = 1 / Real.sqrt 2 ∧ v₂ - (1 / Real.sqrt 2) • q₁ = u₂ ∧
    v₂ - (1 / 2 : ℝ) • ![1, 1, 0] = u₂ ∧
    Real.sqrt (u₂ ⬝ᵥ u₂) = Real.sqrt (3 / 2) ∧ q₂ = (1 / Real.sqrt (u₂ ⬝ᵥ u₂)) • u₂ ∧
    v₃ ⬝ᵥ q₁ = 1 / Real.sqrt 2 ∧ v₃ ⬝ᵥ q₂ = 1 / Real.sqrt 6 ∧
    v₃ - (1 / Real.sqrt 2) • q₁ - (1 / Real.sqrt 6) • q₂ = u₃ ∧
    v₃ - (1 / 2 : ℝ) • ![1, 1, 0] - (1 / 6 : ℝ) • ![1, -1, 2] = u₃ ∧
    Real.sqrt (u₃ ⬝ᵥ u₃) = 2 / Real.sqrt 3 ∧ q₃ = (1 / Real.sqrt (u₃ ⬝ᵥ u₃)) • u₃ ∧
    q₁ ⬝ᵥ q₂ = 0 ∧ q₁ ⬝ᵥ q₃ = 0 ∧ q₂ ⬝ᵥ q₃ = 0 ∧
    Real.sqrt (q₁ ⬝ᵥ q₁) = 1 ∧ Real.sqrt (q₂ ⬝ᵥ q₂) = 1 ∧ Real.sqrt (q₃ ⬝ᵥ q₃) = 1 ∧
    Qᵀ * Q = 1 ∧
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j : Fin 3, j < i → R i j = 0) ∧ V = Q * R := by
  intro v₁ v₂ v₃ q₁ u₂ q₂ u₃ q₃ Q V
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hv1 : v₁ ⬝ᵥ v₁ = 2 := by simp [v₁, dotProduct, Fin.sum_univ_three]; norm_num
  have hu2 : u₂ ⬝ᵥ u₂ = 3 / 2 := by simp [u₂, dotProduct, Fin.sum_univ_three]; norm_num
  have hu3 : u₃ ⬝ᵥ u₃ = 4 / 3 := by simp [u₃, dotProduct, Fin.sum_univ_three]; norm_num
  have hs32 : Real.sqrt (3 / 2) = Real.sqrt 2 * Real.sqrt 3 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    nlinarith
  have hs43 : Real.sqrt (4 / 3) = 2 / Real.sqrt 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    nlinarith
  have hq1 : q₁ ⬝ᵥ q₁ = 1 := by
    simp [q₁, dotProduct, Fin.sum_univ_three]; field_simp; simp only [h2]; norm_num
  have hq2 : q₂ ⬝ᵥ q₂ = 1 := by
    simp [q₂, dotProduct, Fin.sum_univ_three, h6]; field_simp; simp only [h2, h3]; norm_num
  have hq3 : q₃ ⬝ᵥ q₃ = 1 := by
    simp [q₃, dotProduct, Fin.sum_univ_three]; field_simp; simp only [h3]; norm_num
  have h12 : q₁ ⬝ᵥ q₂ = 0 := by simp [q₁, q₂, dotProduct, Fin.sum_univ_three]
  have h13 : q₁ ⬝ᵥ q₃ = 0 := by simp [q₁, q₃, dotProduct, Fin.sum_univ_three]
  have h23 : q₂ ⬝ᵥ q₃ = 0 := by
    simp [q₂, q₃, dotProduct, Fin.sum_univ_three]; field_simp; norm_num
  have hQ : Qᵀ * Q = 1 := by
    have hQd : ∀ i j, (Qᵀ * Q) i j = ![q₁, q₂, q₃] i ⬝ᵥ ![q₁, q₂, q₃] j := by
      intro i j; simp [Matrix.mul_apply, dotProduct, Q]
    ext i j; rw [hQd]
    fin_cases i <;> fin_cases j <;>
      simp [hq1, hq2, hq3, h12, h13, h23, dotProduct_comm q₂ q₁, dotProduct_comm q₃ q₁,
        dotProduct_comm q₃ q₂]
  refine ⟨?_, by rw [hv1], by rw [hv1], ?_, ?_, ?_, by rw [hu2], ?_, ?_, ?_, ?_, ?_,
    by rw [hu3, hs43], ?_, h12, h13, h23, by rw [hq1, Real.sqrt_one],
    by rw [hq2, Real.sqrt_one], by rw [hq3, Real.sqrt_one], hQ, ?_⟩
  · have hli : LinearIndependent ℝ ![v₁, v₂, v₃] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have e0 := congrFun hg 0
      have e1 := congrFun hg 1
      have e2 := congrFun hg 2
      simp [Fin.sum_univ_three, v₁, v₂, v₃] at e0 e1 e2
      intro i; fin_cases i <;> simp <;> linarith
    exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩
  · simp [v₂, q₁, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [v₂, q₁, u₂] <;> field_simp <;> simp only [h2]
    norm_num
  · ext i; fin_cases i <;> simp [v₂, u₂] <;> norm_num
  · rw [hu2, hs32]
    ext i; fin_cases i <;> simp [q₂, u₂, h6] <;> field_simp
  · simp [v₃, q₁, dotProduct, Fin.sum_univ_three]
  · simp [v₃, q₂, dotProduct, Fin.sum_univ_three]; ring
  · ext i; fin_cases i <;> simp [v₃, q₁, q₂, u₃, h6] <;> field_simp <;> simp only [h2, h3] <;>
      norm_num
  · ext i; fin_cases i <;> simp [v₃, u₃] <;> norm_num
  · rw [hu3, hs43]
    ext i; fin_cases i <;> simp [q₃, u₃] <;> field_simp <;> norm_num
  · have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    refine ⟨Qᵀ * V, fun i j hij => ?_, by rw [← Matrix.mul_assoc, hQQ, Matrix.one_mul]⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Q, V, q₁, q₂, q₃, v₁, v₂, v₃, Function.swap]

end LinearSystemsBook.Ch01

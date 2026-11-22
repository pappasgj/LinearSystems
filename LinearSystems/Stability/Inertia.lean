/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Stability.Lyapunov
import LinearSystems.Structure.BalancedTruncation

/-!
# The inertia theorem

The Ostrowski–Schneider inertia theorem for the Lyapunov equation `AᵀP + PA = -Q` (Ch. 10,
`l10:ex:detect`): the real stable/antistable splitting of a matrix with no imaginary-axis
eigenvalue, Sylvester's count of the eigenvalues of `P` from definite subspaces, and the theorem.
-/

open Matrix Polynomial
open scoped Matrix ComplexConjugate

namespace LinearSystems

variable {n : ℕ}

/-- Helper (no book label, l10:ex:detect): `∏ᵢ (X - μᵢ)` as a multiset product. -/
lemma inertia_prod_eq_multiset (f : Fin n → ℂ) :
    ∏ i, (X - C (f i)) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
  rw [Multiset.map_map]; rfl

/-- Helper (no book label, l10:ex:detect): the eigenvalues of a real matrix, listed with
multiplicity, are closed under conjugation. -/
lemma inertia_multiset_conj (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) :
    (Finset.univ.val.map mu).map (starRingEnd ℂ) = Finset.univ.val.map mu := by
  have hA : (toℂ A).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map]; rfl
  have h1 : (∏ i, (X - C (mu i))).map (starRingEnd ℂ) = ∏ i, (X - C (mu i)) := by
    rw [← hmu, hA, Polynomial.map_map]
    congr 1
  rw [Polynomial.map_prod] at h1
  simp only [Polynomial.map_sub, map_X, map_C] at h1
  have h2 := congrArg Polynomial.roots h1
  rw [inertia_prod_eq_multiset, inertia_prod_eq_multiset, roots_multiset_prod_X_sub_C,
    roots_multiset_prod_X_sub_C] at h2
  simpa [Multiset.map_map, Function.comp_def] using h2

/-- Helper (no book label, l10:ex:detect): a conjugation-closed multiset of complex numbers is the
root multiset of a real polynomial. -/
lemma inertia_exists_real_poly (s : Multiset ℂ) (hs : s.map (starRingEnd ℂ) = s) :
    ∃ p : ℝ[X], p.map (algebraMap ℝ ℂ) = (s.map fun a => X - C a).prod := by
  set pc : ℂ[X] := (s.map fun a => X - C a).prod with hpc
  have hconj : pc.map (starRingEnd ℂ) = pc := by
    rw [hpc, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_rhs => rw [← hs, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hc : ∀ k, (pc.coeff k : ℂ) = ((pc.coeff k).re : ℂ) := by
    intro k
    have := congrArg (fun q => q.coeff k) hconj
    simp only [coeff_map] at this
    exact (Complex.conj_eq_iff_re.mp this).symm
  have hl : pc ∈ Polynomial.lifts (algebraMap ℝ ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    exact ⟨(pc.coeff k).re, by rw [hc k]; rfl⟩
  obtain ⟨p, hp⟩ := hl
  exact ⟨p, by rw [← hp]; rfl⟩

/-- Helper (no book label, l10:ex:detect): `eval a ∏_{b ∈ s} (X - b) = 0` iff `a ∈ s`. -/
lemma inertia_eval_prod_eq_zero (s : Multiset ℂ) (a : ℂ) :
    ((s.map fun b => X - C b).prod).eval a = 0 ↔ a ∈ s := by
  rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
  simp [sub_eq_zero]

/-- Helper (no book label, l10:ex:detect): the characteristic polynomial of an endomorphism that
leaves two complementary subspaces invariant is the product of those of its restrictions. -/
lemma inertia_charpoly_split {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : Module.End ℝ E) (V W : Submodule ℝ E) (h : IsCompl V W) (hV : ∀ x ∈ V, f x ∈ V)
    (hW : ∀ x ∈ W, f x ∈ W) :
    f.charpoly = (f.restrict hV).charpoly * (f.restrict hW).charpoly := by
  let e := Submodule.prodEquivOfIsCompl V W h
  have hψ : (f.restrict hV).prodMap (f.restrict hW) = e.symm.conj f := by
    apply LinearMap.prod_ext
    · ext x
      · simp [e, LinearEquiv.conj_apply, Submodule.projection_apply_of_mem_left h (hV x x.2)]
      · simp [e, LinearEquiv.conj_apply,
          (Submodule.projection_apply_eq_zero_iff h.symm).mpr (hV x x.2)]
    · ext x
      · simp [e, LinearEquiv.conj_apply, (Submodule.projection_apply_eq_zero_iff h).mpr (hW x x.2)]
      · simp [e, LinearEquiv.conj_apply,
          Submodule.projection_apply_of_mem_left h.symm (hW x x.2)]
  rw [← e.symm.charpoly_conj f, ← hψ, LinearMap.charpoly_prodMap]

/-- Helper (no book label, l10:ex:detect): `AM = MB` gives `p(A)M = Mp(B)` for every polynomial. -/
lemma inertia_aeval_mul_of_mul_eq {k l : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin l) (Fin l) ℝ) (M : Matrix (Fin k) (Fin l) ℝ) (h : A * M = M * B) (p : ℝ[X]) :
    aeval A p * M = M * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial j a =>
    have hpow : A ^ j * M = M * B ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hpow]

/-- Helper (no book label, l10:ex:detect): if `p(B) = 0` then every complex eigenvalue of `B` is a
root of `p`. -/
lemma inertia_root_of_aeval_eq_zero {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) (p : ℝ[X])
    (hB : aeval B p = 0) (μ : ℂ) (hμ : μ ∈ spectrum ℂ (toℂ B)) :
    (p.map (algebraMap ℝ ℂ)).eval μ = 0 := by
  have h := spectrum.subset_polynomial_aeval (toℂ B) (p.map (algebraMap ℝ ℂ)) ⟨μ, hμ, rfl⟩
  have h0 : aeval (toℂ B) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [aeval_map_algebraMap]
    have : toℂ B = ((Algebra.ofId ℝ ℂ).mapMatrix : Matrix (Fin k) (Fin k) ℝ →ₐ[ℝ] _) B := rfl
    rw [this, aeval_algHom_apply, hB, map_zero]
  rw [h0] at h
  rcases subsingleton_or_nontrivial (Matrix (Fin k) (Fin k) ℂ) with hs | hs
  · rw [spectrum.of_subsingleton] at hμ; exact absurd hμ (Set.notMem_empty μ)
  · rw [spectrum.zero_eq] at h; exact h

/-- Helper (no book label, l10:ex:detect): counting indices by a predicate on their values. -/
lemma inertia_card_filter (mu : Fin n → ℂ) (P : ℂ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i => P (mu i)).card = ((Finset.univ.val.map mu).filter P).card := by
  rw [Multiset.filter_map, Multiset.card_map]; rfl

/-- Helper (no book label, l10:ex:detect): the real spectral splitting of a matrix with no
eigenvalue on the imaginary axis: `ℝⁿ = V₋ ⊕ V₊`, with `A M = M B`, `A M' = M' B'` in bases
`M`, `M'` of the two invariant subspaces, `L`, `L'` the coordinate maps of the splitting, `B`
and `-B'` Hurwitz, and `dim V₋`, `dim V₊` the numbers of eigenvalues with negative and positive
real part. -/
lemma inertia_split (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) (him : ∀ i, (mu i).re ≠ 0) :
    ∃ (k k' : ℕ) (M : Matrix (Fin n) (Fin k) ℝ) (M' : Matrix (Fin n) (Fin k') ℝ)
      (L : Matrix (Fin k) (Fin n) ℝ) (L' : Matrix (Fin k') (Fin n) ℝ)
      (B : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k') (Fin k') ℝ),
      L * M = 1 ∧ L * M' = 0 ∧ L' * M = 0 ∧ L' * M' = 1 ∧ M * L + M' * L' = 1 ∧
      A * M = M * B ∧ A * M' = M' * B' ∧ IsHurwitz B ∧ IsHurwitz (-B') ∧
      k = (Finset.univ.filter fun i => (mu i).re < 0).card ∧
      k' = (Finset.univ.filter fun i => 0 < (mu i).re).card := by
  set s := Finset.univ.val.map mu with hs
  have hsc : s.map (starRingEnd ℂ) = s := inertia_multiset_conj A mu hmu
  have hcf : ∀ (P : ℂ → Prop) [DecidablePred P], (∀ z, P (starRingEnd ℂ z) ↔ P z) →
      (s.filter P).map (starRingEnd ℂ) = s.filter P := by
    intro P _ hP
    conv_rhs => rw [← hsc, Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun z _ => (hP z).symm
  set sm := s.filter fun z => z.re < 0 with hsm
  set sp := s.filter fun z => 0 < z.re with hsp
  obtain ⟨p, hp⟩ := inertia_exists_real_poly sm (hcf _ fun z => by simp)
  obtain ⟨q, hq⟩ := inertia_exists_real_poly sp (hcf _ fun z => by simp)
  have hsplit : sm + sp = s := by
    conv_rhs => rw [← Multiset.filter_add_not (fun z : ℂ => z.re < 0) s]
    congr 1
    apply Multiset.filter_congr
    intro z hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hz
    have := him i
    constructor
    · intro h; exact not_lt.mpr h.le
    · intro h; exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm this)
  have hAmap : (toℂ A).charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    rw [← Matrix.charpoly_map]; rfl
  have hpq : A.charpoly = p * q := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
    rw [Polynomial.map_mul, hp, hq, ← hAmap, hmu, inertia_prod_eq_multiset, ← hs, ← hsplit,
      Multiset.map_add, Multiset.prod_add]
  have hrp : ∀ a : ℂ, (p.map (algebraMap ℝ ℂ)).eval a = 0 ↔ a ∈ sm := fun a => by
    rw [hp]; exact inertia_eval_prod_eq_zero sm a
  have hrq : ∀ a : ℂ, (q.map (algebraMap ℝ ℂ)).eval a = 0 ↔ a ∈ sp := fun a => by
    rw [hq]; exact inertia_eval_prod_eq_zero sp a
  have hcop : IsCoprime p q := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ]
    intro a
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    rw [← eval_map_algebraMap, hrp, hsm, Multiset.mem_filter] at h1
    rw [← eval_map_algebraMap, hrq, hsp, Multiset.mem_filter] at h2
    linarith [h1.2, h2.2]
  set f := Matrix.toLin' A with hf
  have haeval : ∀ r : ℝ[X], aeval f r = Matrix.toLin' (aeval A r) := fun r =>
    aeval_algHom_apply (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] _) A r
  have hCH : aeval f (p * q) = 0 := by
    rw [← hpq, haeval, Matrix.aeval_self_charpoly, map_zero]
  set V := LinearMap.ker (aeval f p) with hV
  set W := LinearMap.ker (aeval f q) with hW
  have hcompl : IsCompl V W :=
    ⟨Polynomial.disjoint_ker_aeval_of_isCoprime f hcop, by
      rw [codisjoint_iff, Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcop, hCH,
        LinearMap.ker_zero]⟩
  have hinv : ∀ r : ℝ[X], ∀ x ∈ LinearMap.ker (aeval f r), f x ∈ LinearMap.ker (aeval f r) := by
    intro r x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hc : aeval f r * f = f * aeval f r := by
      calc aeval f r * f = aeval f (r * X) := by rw [aeval_mul, aeval_X]
        _ = aeval f (X * r) := by rw [mul_comm]
        _ = f * aeval f r := by rw [aeval_mul, aeval_X]
    rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, hx, map_zero]
  set F := f.restrict (hinv p) with hF
  set G := f.restrict (hinv q) with hG
  set k := Module.finrank ℝ V
  set k' := Module.finrank ℝ W
  let eV := (Module.finBasisOfFinrankEq ℝ V rfl).equivFun
  let eW := (Module.finBasisOfFinrankEq ℝ W rfl).equivFun
  let mV : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) := V.subtype ∘ₗ eV.symm.toLinearMap
  let mW : (Fin k' → ℝ) →ₗ[ℝ] (Fin n → ℝ) := W.subtype ∘ₗ eW.symm.toLinearMap
  let lV : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) := eV.toLinearMap ∘ₗ V.projectionOnto W hcompl
  let lW : (Fin n → ℝ) →ₗ[ℝ] (Fin k' → ℝ) := eW.toLinearMap ∘ₗ W.projectionOnto V hcompl.symm
  let bF : Module.End ℝ (Fin k → ℝ) := eV.conj F
  let bG : Module.End ℝ (Fin k' → ℝ) := eW.conj G
  have hLM : LinearMap.toMatrix' lV * LinearMap.toMatrix' mV = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext y i
    simp [lV, mV, Submodule.projectionOnto_apply_left]
  have hLM' : LinearMap.toMatrix' lV * LinearMap.toMatrix' mW = 0 := by
    rw [← LinearMap.toMatrix'_comp, ← map_zero LinearMap.toMatrix']
    congr 1
    ext y i
    simp [lV, mW, Submodule.projectionOnto_apply_right]
  have hL'M : LinearMap.toMatrix' lW * LinearMap.toMatrix' mV = 0 := by
    rw [← LinearMap.toMatrix'_comp, ← map_zero LinearMap.toMatrix']
    congr 1
    ext y i
    simp [lW, mV, Submodule.projectionOnto_apply_right]
  have hL'M' : LinearMap.toMatrix' lW * LinearMap.toMatrix' mW = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext y i
    simp [lW, mW, Submodule.projectionOnto_apply_left]
  have hML : LinearMap.toMatrix' mV * LinearMap.toMatrix' lV +
      LinearMap.toMatrix' mW * LinearMap.toMatrix' lW = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add,
      ← LinearMap.toMatrix'_id]
    congr 1
    rw [← Submodule.subtype_comp_projectionOnto_add_eq_id hcompl]
    ext y i
    simp [lV, lW, mV, mW]
  have hAM : A * LinearMap.toMatrix' mV = LinearMap.toMatrix' mV * LinearMap.toMatrix' bF := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' A]
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    ext y i
    simp [mV, bF, LinearEquiv.conj_apply, F, f]
  have hAM' : A * LinearMap.toMatrix' mW = LinearMap.toMatrix' mW * LinearMap.toMatrix' bG := by
    conv_lhs => rw [← LinearMap.toMatrix'_toLin' A]
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    ext y i
    simp [mW, bG, LinearEquiv.conj_apply, G, f]
  set B := LinearMap.toMatrix' bF with hBdef
  set B' := LinearMap.toMatrix' bG with hB'def
  have hcharA : A.charpoly = B.charpoly * B'.charpoly := by
    rw [← Matrix.charpoly_toLin' A, ← Matrix.charpoly_toLin' B, ← Matrix.charpoly_toLin' B',
      hBdef, hB'def, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', LinearEquiv.charpoly_conj,
      LinearEquiv.charpoly_conj]
    exact inertia_charpoly_split f V W hcompl (hinv p) (hinv q)
  have hpB : aeval B p = 0 := by
    have h1 := inertia_aeval_mul_of_mul_eq A _ _ hAM p
    have h2 : aeval A p * LinearMap.toMatrix' mV = 0 := by
      rw [← LinearMap.toMatrix'_toLin' (aeval A p), ← LinearMap.toMatrix'_comp,
        ← map_zero LinearMap.toMatrix', ← haeval]
      congr 1
      refine LinearMap.ext fun y => ?_
      exact LinearMap.mem_ker.mp (eV.symm y).2
    rw [← Matrix.one_mul (aeval B p), ← hLM, Matrix.mul_assoc, ← h1, h2, Matrix.mul_zero]
  have hqB : aeval B' q = 0 := by
    have h1 := inertia_aeval_mul_of_mul_eq A _ _ hAM' q
    have h2 : aeval A q * LinearMap.toMatrix' mW = 0 := by
      rw [← LinearMap.toMatrix'_toLin' (aeval A q), ← LinearMap.toMatrix'_comp,
        ← map_zero LinearMap.toMatrix', ← haeval]
      congr 1
      refine LinearMap.ext fun y => ?_
      exact LinearMap.mem_ker.mp (eW.symm y).2
    rw [← Matrix.one_mul (aeval B' q), ← hL'M', Matrix.mul_assoc, ← h1, h2, Matrix.mul_zero]
  have hBs : ∀ μ ∈ spectrum ℂ (toℂ B), μ ∈ sm := fun μ hμ =>
    (hrp μ).mp (inertia_root_of_aeval_eq_zero B p hpB μ hμ)
  have hB's : ∀ μ ∈ spectrum ℂ (toℂ B'), μ ∈ sp := fun μ hμ =>
    (hrq μ).mp (inertia_root_of_aeval_eq_zero B' q hqB μ hμ)
  have hm : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℝ),
      (toℂ Z).charpoly = Z.charpoly.map (algebraMap ℝ ℂ) := fun Z => by
    rw [← Matrix.charpoly_map]; rfl
  have hne : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ), Z.charpoly ≠ 0 := fun Z =>
    (Matrix.charpoly_monic Z).ne_zero
  have hroots : s = (toℂ B).charpoly.roots + (toℂ B').charpoly.roots := by
    have h1 : (∏ i, (X - C (mu i))).roots = s := by
      rw [inertia_prod_eq_multiset, roots_multiset_prod_X_sub_C]
    rw [← h1, ← hmu, hm, hcharA, Polynomial.map_mul, ← hm, ← hm, roots_mul]
    exact mul_ne_zero (hne _) (hne _)
  have hmemB : ∀ μ ∈ (toℂ B).charpoly.roots, μ ∈ sm := fun μ hμ =>
    hBs μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ))
  have hmemB' : ∀ μ ∈ (toℂ B').charpoly.roots, μ ∈ sp := fun μ hμ =>
    hB's μ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ))
  have hcard : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℝ), (toℂ Z).charpoly.roots.card = r :=
    fun Z => by
      rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  refine ⟨k, k', LinearMap.toMatrix' mV, LinearMap.toMatrix' mW, LinearMap.toMatrix' lV,
    LinearMap.toMatrix' lW, B, B', hLM, hLM', hL'M, hL'M', hML, hAM, hAM', ?_, ?_, ?_, ?_⟩
  · intro μ hμ
    exact (Multiset.mem_filter.mp (hBs μ hμ)).2
  · intro μ hμ
    have e : toℂ (-B') = -toℂ B' := Matrix.map_neg _ (fun x => Complex.ofReal_neg x) B'
    rw [e, ← spectrum.neg_eq, Set.mem_neg] at hμ
    have := (Multiset.mem_filter.mp (hB's _ hμ)).2
    rw [Complex.neg_re] at this
    linarith
  · rw [inertia_card_filter mu (fun z => z.re < 0), ← hs, hroots, Multiset.filter_add,
      Multiset.filter_eq_self.mpr fun a ha => (Multiset.mem_filter.mp (hmemB a ha)).2,
      Multiset.filter_eq_nil.mpr fun a ha => not_lt.mpr (Multiset.mem_filter.mp (hmemB' a ha)).2.le,
      add_zero, hcard]
  · rw [inertia_card_filter mu (fun z => 0 < z.re), ← hs, hroots, Multiset.filter_add,
      Multiset.filter_eq_self.mpr fun a ha => (Multiset.mem_filter.mp (hmemB' a ha)).2,
      Multiset.filter_eq_nil.mpr fun a ha => not_lt.mpr (Multiset.mem_filter.mp (hmemB a ha)).2.le,
      zero_add, hcard]

/-- Helper (no book label, l10:ex:detect): for symmetric `P`,
`zᵀ(AᵀP + PA)z = 2 (Pz)ᵀ(Az)`. -/
lemma inertia_quad (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (z : Fin n → ℝ) :
    z ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ z) = 2 * ((P *ᵥ z) ⬝ᵥ (A *ᵥ z)) := by
  have h1 : z ⬝ᵥ ((Aᵀ * P) *ᵥ z) = (P *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm]
  have h2 : z ⬝ᵥ ((P * A) *ᵥ z) = (P *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
  ring

/-- Helper (no book label, l10:ex:detect): if `AᵀP + PA = -Q` with `P = Pᵀ` and `Q > 0`, no
eigenvalue of `A` lies on the imaginary axis. -/
lemma inertia_re_ne_zero (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (hQ : Q.PosDef)
    (h : Aᵀ * P + P * A = -Q) (μ : ℂ) (hμ : μ ∈ spectrum ℂ (toℂ A)) : μ.re ≠ 0 := by
  intro hre
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  set x : Fin n → ℝ := fun i => (v i).re with hx
  set y : Fin n → ℝ := fun i => (v i).im with hy
  have hAx : A *ᵥ x = (-μ.im) • y := by
    ext i
    have := congrArg Complex.re (congrFun hv i)
    simp [Matrix.mulVec, dotProduct, toℂ, Complex.re_sum, hre] at this
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, x, y]
    linarith
  have hAy : A *ᵥ y = μ.im • x := by
    ext i
    have := congrArg Complex.im (congrFun hv i)
    simp [Matrix.mulVec, dotProduct, toℂ, Complex.im_sum, hre] at this
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, x, y]
    linarith
  have hsym : (P *ᵥ x) ⬝ᵥ y = (P *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hP,
      dotProduct_comm]
  have hsum : x ⬝ᵥ (Q *ᵥ x) + y ⬝ᵥ (Q *ᵥ y) = 0 := by
    have ex := inertia_quad A P hP x
    have ey := inertia_quad A P hP y
    rw [h, Matrix.neg_mulVec, dotProduct_neg] at ex ey
    rw [hAx, dotProduct_smul, smul_eq_mul] at ex
    rw [hAy, dotProduct_smul, smul_eq_mul] at ey
    rw [hsym] at ex
    linear_combination -ex - ey
  have hQx : ∀ z : Fin n → ℝ, 0 ≤ z ⬝ᵥ (Q *ᵥ z) := fun z => by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg z
  have hx0 : x = 0 := by
    by_contra hne
    have := hQ.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith [hQx y]
  have hy0 : y = 0 := by
    by_contra hne
    have := hQ.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith [hQx x]
  apply hv0
  ext i
  apply Complex.ext
  · exact congrFun hx0 i
  · exact congrFun hy0 i

/-- Helper (no book label, l10:ex:detect): a symmetric real matrix with positive quadratic form is
positive definite. -/
lemma inertia_posDef_of_quad {k : ℕ} (N : Matrix (Fin k) (Fin k) ℝ) (hs : Nᵀ = N)
    (h : ∀ y, y ≠ 0 → 0 < y ⬝ᵥ (N *ᵥ y)) : N.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hs])
    (fun y hy => by simpa using h y hy)

/-- Helper (no book label, l10:ex:detect): `(My)ᵀP(My) = yᵀ(MᵀPM)y`. -/
lemma inertia_quad_conj {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin k → ℝ) : (M *ᵥ y) ⬝ᵥ (P *ᵥ (M *ᵥ y)) = y ⬝ᵥ ((Mᵀ * P * M) *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Mᵀ,
    Matrix.vecMul_transpose]

/-- Helper (no book label, l10:ex:detect): if `AM = MB` and `LM = 1`, `LM' = 0`,
`ML + M'L' = 1`, `AM' = M'B'`, then `LA = BL`. -/
lemma inertia_left_intertwine {k k' : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin k) ℝ) (M' : Matrix (Fin n) (Fin k') ℝ)
    (L : Matrix (Fin k) (Fin n) ℝ) (L' : Matrix (Fin k') (Fin n) ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k') (Fin k') ℝ)
    (hLM : L * M = 1) (hLM' : L * M' = 0) (hML : M * L + M' * L' = 1)
    (hAM : A * M = M * B) (hAM' : A * M' = M' * B') : L * A = B * L := by
  calc L * A = L * A * (M * L + M' * L') := by rw [hML, Matrix.mul_one]
    _ = L * (A * M) * L + L * (A * M') * L' := by
      simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = (L * M) * B * L + (L * M') * B' * L' := by
      rw [hAM, hAM']; simp only [Matrix.mul_assoc]
    _ = B * L := by rw [hLM, hLM', Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Helper (no book label, l10:ex:detect): if no eigenvalue of `A` lies on the imaginary axis,
some symmetric `P` has `AᵀP + PA < 0`. -/
lemma inertia_exists (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) (him : ∀ i, (mu i).re ≠ 0) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ (-(Aᵀ * P + P * A)).PosDef := by
  obtain ⟨k, k', M, M', L, L', B, B', hLM, hLM', hL'M, hL'M', hML, hAM, hAM', hB, hB', -, -⟩ :=
    inertia_split A mu hmu him
  have hLA := inertia_left_intertwine A M M' L L' B B' hLM hLM' hML hAM hAM'
  have hML' : M' * L' + M * L = 1 := by rw [add_comm, hML]
  have hL'A := inertia_left_intertwine A M' M L' L B' B hL'M' hL'M hML' hAM' hAM
  have hex : ∀ {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℝ), IsHurwitz Z →
      ∃ X : Matrix (Fin r) (Fin r) ℝ, Xᵀ = X ∧ Zᵀ * X + X * Z = -1 := fun Z hZ =>
    ⟨_, (lyapunov_integral_aux Z 1 hZ Matrix.transpose_one).2.1,
      (lyapunov_integral_aux Z 1 hZ Matrix.transpose_one).2.2⟩
  obtain ⟨X1, hX1s, hX1⟩ := hex B hB
  obtain ⟨X2, hX2s, hX2⟩ := hex (-B') hB'
  have hX2' : B'ᵀ * X2 + X2 * B' = 1 := by
    have := congrArg Neg.neg hX2
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_add, neg_neg] at this
    exact this
  refine ⟨Lᵀ * X1 * L - L'ᵀ * X2 * L', ?_, ?_⟩
  · simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hX1s,
      hX2s, Matrix.mul_assoc]
  have e1 : Aᵀ * (Lᵀ * X1 * L) + (Lᵀ * X1 * L) * A = Lᵀ * (Bᵀ * X1 + X1 * B) * L := by
    calc Aᵀ * (Lᵀ * X1 * L) + (Lᵀ * X1 * L) * A = (L * A)ᵀ * X1 * L + Lᵀ * X1 * (L * A) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Lᵀ * (Bᵀ * X1 + X1 * B) * L := by
          rw [hLA]
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have e2 : Aᵀ * (L'ᵀ * X2 * L') + (L'ᵀ * X2 * L') * A = L'ᵀ * (B'ᵀ * X2 + X2 * B') * L' := by
    calc Aᵀ * (L'ᵀ * X2 * L') + (L'ᵀ * X2 * L') * A
          = (L' * A)ᵀ * X2 * L' + L'ᵀ * X2 * (L' * A) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L'ᵀ * (B'ᵀ * X2 + X2 * B') * L' := by
          rw [hL'A]
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hsum : -(Aᵀ * (Lᵀ * X1 * L - L'ᵀ * X2 * L') + (Lᵀ * X1 * L - L'ᵀ * X2 * L') * A) =
      Lᵀ * L + L'ᵀ * L' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, e1, e2, hX1, hX2']
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one]
    abel
  rw [hsum]
  apply inertia_posDef_of_quad
  · simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
  intro x hx
  have hq : x ⬝ᵥ ((Lᵀ * L + L'ᵀ * L') *ᵥ x) = (L *ᵥ x) ⬝ᵥ (L *ᵥ x) + (L' *ᵥ x) ⬝ᵥ (L' *ᵥ x) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Lᵀ, Matrix.dotProduct_mulVec x L'ᵀ, Matrix.vecMul_transpose,
      Matrix.vecMul_transpose]
  rw [hq]
  have h1 := dotProduct_self_star_nonneg (L *ᵥ x)
  have h2 := dotProduct_self_star_nonneg (L' *ᵥ x)
  simp only [star_trivial] at h1 h2
  by_contra hle
  have z1 : (L *ᵥ x) ⬝ᵥ (L *ᵥ x) = 0 := by linarith
  have z2 : (L' *ᵥ x) ⬝ᵥ (L' *ᵥ x) = 0 := by linarith
  rw [dotProduct_self_eq_zero] at z1 z2
  apply hx
  rw [← Matrix.one_mulVec x, ← hML, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, z1, z2, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Helper (no book label, l10:ex:detect): orthonormal vectors are linearly independent. -/
lemma linearIndependent_of_orthonormal_dot (q : Fin n → Fin n → ℝ)
    (hqo : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) : LinearIndependent ℝ q := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (q i ⬝ᵥ ·) hg
  simpa [dotProduct_sum, dotProduct_smul, hqo] using h

/-- Helper (no book label, l10:ex:detect): if `xᵀPx > 0` on `V \ {0}` and `s` indexes orthonormal
eigenvectors of `P` with eigenvalues `≤ 0`, then `dim V + |s| ≤ n`. -/
lemma finrank_add_card_le_of_posForm (P : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → Fin n → ℝ)
    (e : Fin n → ℝ) (hqo : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (heig : ∀ i, P *ᵥ q i = e i • q i) (V : Submodule ℝ (Fin n → ℝ))
    (hV : ∀ x ∈ V, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) (s : Finset (Fin n)) (hs : ∀ j ∈ s, e j ≤ 0) :
    Module.finrank ℝ V + s.card ≤ n := by
  set U : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range (fun j : s => q j)) with hU
  have hli : LinearIndependent ℝ (fun j : s => q j) :=
    (linearIndependent_of_orthonormal_dot q hqo).comp _ Subtype.val_injective
  have hUdim : Module.finrank ℝ U = s.card := by
    rw [hU, finrank_span_eq_card hli, Fintype.card_coe]
  have horth : ∀ x ∈ U, ∀ j ∉ s, q j ⬝ᵥ x = 0 := by
    intro x hx j hj
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    rw [dotProduct_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hji : j ≠ (i : Fin n) := fun h => hj (h ▸ i.2)
    simp [dotProduct_smul, hqo, hji]
  have hform := dotProduct_mulVec_eq_sum_eigen P q e hqo heig
  have hdisj : V ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have h1 := hV x (Submodule.mem_inf.mp hx).1 hx0
    have h2 : x ⬝ᵥ (P *ᵥ x) ≤ 0 := by
      rw [hform]
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hj : j ∈ s
      · exact mul_nonpos_of_nonpos_of_nonneg (hs j hj) (sq_nonneg _)
      · rw [horth x (Submodule.mem_inf.mp hx).2 j hj]
        simp
    linarith
  have h := Submodule.finrank_sup_add_finrank_inf_eq V U
  rw [hdisj, finrank_bot, add_zero, hUdim] at h
  have hle : Module.finrank ℝ ↥(V ⊔ U) ≤ n := by
    simpa using Submodule.finrank_le (V ⊔ U)
  omega

/-- Helper (no book label, l10:ex:detect): if `∏ (X - λᵢ) = ∏ (X - μᵢ)`, then `λ` and `μ` have the
same number of entries satisfying any predicate. -/
lemma card_filter_eq_of_prod_X_sub_C_eq (a b : Fin n → ℝ)
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (b i))) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (a i))).card =
      (Finset.univ.filter (fun i => p (b i))).card := by
  have hm : ∀ c : Fin n → ℝ,
      (∏ i, (X - C (c i))).roots = (Finset.univ.val.map c) := fun c => by
    rw [Finset.prod_eq_multiset_prod, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map c),
      Multiset.map_map]
    rfl
  have hab : Finset.univ.val.map a = Finset.univ.val.map b := by rw [← hm, ← hm, h]
  have hc : ∀ c : Fin n → ℝ, (Finset.univ.filter (fun i => p (c i))).card =
      ((Finset.univ.val.map c).filter p).card := fun c => by
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  rw [hc, hc, hab]

lemma card_pos_eigs_of_definite_subspaces {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (lamP : Fin n → ℝ) (hchar : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lamP i)))
    (V W : Submodule ℝ (Fin n → ℝ))
    (hV : ∀ x ∈ V, x ≠ 0 → 0 < x ⬝ᵥ (P *ᵥ x)) (hW : ∀ x ∈ W, x ≠ 0 → x ⬝ᵥ (P *ᵥ x) < 0)
    (hdim : Module.finrank ℝ V + Module.finrank ℝ W = n) :
    (∀ i, lamP i ≠ 0) ∧
    (Finset.univ.filter (fun i => 0 < lamP i)).card = Module.finrank ℝ V ∧
    (Finset.univ.filter (fun i => lamP i < 0)).card = Module.finrank ℝ W := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm P hP
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hPM : P = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose P q e hqo heig
  have hPc : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    rw [hPM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  have hpe := hchar.symm.trans hPc
  have hr := exists_eq_iff_of_prod_X_sub_C_eq lamP e hpe
  have hcard := card_filter_eq_of_prod_X_sub_C_eq lamP e hpe
  -- the bounds from the two definite subspaces
  have hVb := finrank_add_card_le_of_posForm P q e hqo heig V hV
    (Finset.univ.filter (fun j => e j ≤ 0)) (fun j hj => (Finset.mem_filter.mp hj).2)
  have heig' : ∀ i, (-P) *ᵥ q i = (-e) i • q i := fun i => by
    rw [neg_mulVec, heig, Pi.neg_apply, neg_smul]
  have hW' : ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ ((-P) *ᵥ x) := fun x hx hx0 => by
    rw [neg_mulVec, dotProduct_neg]
    exact neg_pos.mpr (hW x hx hx0)
  have hWb := finrank_add_card_le_of_posForm (-P) q (-e) hqo heig' W hW'
    (Finset.univ.filter (fun j => 0 ≤ e j))
    (fun j hj => by simpa using (Finset.mem_filter.mp hj).2)
  -- no zero eigenvalue
  have hU := Finset.card_union_add_card_inter (Finset.univ.filter (fun j => e j ≤ 0))
    (Finset.univ.filter (fun j => 0 ≤ e j))
  have hun : Finset.univ.filter (fun j => e j ≤ 0) ∪ Finset.univ.filter (fun j => 0 ≤ e j) =
      Finset.univ := by
    ext j
    simp [le_total]
  rw [hun, Finset.card_univ, Fintype.card_fin] at hU
  have hinter : (Finset.univ.filter (fun j => e j ≤ 0) ∩
      Finset.univ.filter (fun j => 0 ≤ e j)).card = 0 := by omega
  have hne : ∀ j, e j ≠ 0 := fun j hj => by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hinter
    exact hinter j (by simp [hj])
  have hle : Finset.univ.filter (fun j => e j ≤ 0) = Finset.univ.filter (fun j => e j < 0) :=
    Finset.filter_congr fun j _ => ⟨fun h => lt_of_le_of_ne h (hne j), le_of_lt⟩
  have hge : Finset.univ.filter (fun j => 0 ≤ e j) = Finset.univ.filter (fun j => 0 < e j) :=
    Finset.filter_congr fun j _ => ⟨fun h => lt_of_le_of_ne h (hne j).symm, le_of_lt⟩
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun j => 0 < e j)
  have hneg : Finset.univ.filter (fun j => ¬ 0 < e j) = Finset.univ.filter (fun j => e j < 0) :=
    by rw [← hle]; exact Finset.filter_congr fun j _ => not_lt
  rw [hneg, Finset.card_univ, Fintype.card_fin] at htot
  rw [hle] at hVb
  rw [hge] at hWb
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := (hr 0).mp ⟨i, hi⟩
    exact hne j hj
  · rw [hcard (fun c => 0 < c)]
    omega
  · rw [hcard (fun c => c < 0)]
    omega


/-- Helper (no book label, l10:ex:detect): the inertia count. If `AᵀP + PA = -Q` with `P = Pᵀ` and
`Q > 0`, then `P` is nonsingular, `A` has as many eigenvalues with positive real part as `P` has
negative eigenvalues, and as many with negative real part as `P` has positive eigenvalues. -/
lemma inertia_count (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) (P Q : Matrix (Fin n) (Fin n) ℝ)
    (lamP : Fin n → ℝ) (hP : Pᵀ = P) (hQ : Q.PosDef) (h : Aᵀ * P + P * A = -Q)
    (hchar : P.charpoly = ∏ i, (X - C (lamP i))) :
    (∀ i, lamP i ≠ 0) ∧
    (Finset.univ.filter (fun i => 0 < (mu i).re)).card =
      (Finset.univ.filter (fun i => lamP i < 0)).card ∧
    (Finset.univ.filter (fun i => (mu i).re < 0)).card =
      (Finset.univ.filter (fun i => 0 < lamP i)).card := by
  have hspec : ∀ i, mu i ∈ spectrum ℂ (toℂ A) := fun i => by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hmu, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have him : ∀ i, (mu i).re ≠ 0 := fun i => inertia_re_ne_zero A P Q hP hQ h (mu i) (hspec i)
  obtain ⟨k, k', M, M', L, L', B, B', hLM, -, -, hL'M', -, hAM, hAM', hB, hB', hk, hk'⟩ :=
    inertia_split A mu hmu him
  have hQs : Qᵀ = Q := by
    have := hQ.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hQx : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < z ⬝ᵥ (Q *ᵥ z) := fun z hz => by
    simpa using hQ.dotProduct_mulVec_pos hz
  -- restricted Lyapunov equations
  have hrestr : ∀ {r : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (Z : Matrix (Fin r) (Fin r) ℝ),
      A * N = N * Z → Zᵀ * (Nᵀ * P * N) + (Nᵀ * P * N) * Z = -(Nᵀ * Q * N) := by
    intro r N Z hN
    calc Zᵀ * (Nᵀ * P * N) + (Nᵀ * P * N) * Z = (N * Z)ᵀ * P * N + Nᵀ * P * (N * Z) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Nᵀ * (Aᵀ * P + P * A) * N := by
          rw [← hN]
          simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = -(Nᵀ * Q * N) := by rw [h, Matrix.mul_neg, Matrix.neg_mul]
  have hinj : ∀ {r : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (K : Matrix (Fin r) (Fin n) ℝ),
      K * N = 1 → ∀ y, N *ᵥ y = 0 → y = 0 := by
    intro r N K hKN y hy
    rw [← Matrix.one_mulVec y, ← hKN, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
  have hQN : ∀ {r : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (K : Matrix (Fin r) (Fin n) ℝ),
      K * N = 1 → (Nᵀ * Q * N).PosDef := by
    intro r N K hKN
    apply inertia_posDef_of_quad
    · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQs, Matrix.mul_assoc]
    intro y hy
    rw [← inertia_quad_conj]
    exact hQx _ fun h0 => hy (hinj N K hKN y h0)
  have hP1 : (Mᵀ * P * M).PosDef :=
    posDef_of_lyapunov_aux B _ _ hB
      (by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc])
      (hQN M L hLM) (hrestr M B hAM)
  have hP2 : (-(M'ᵀ * P * M')).PosDef := by
    refine posDef_of_lyapunov_aux (-B') _ _ hB'
      (by simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, hP,
        Matrix.mul_assoc]) (hQN M' L' hL'M') ?_
    rw [← hrestr M' B' hAM']
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  set V := LinearMap.range (Matrix.toLin' M)
  set W := LinearMap.range (Matrix.toLin' M')
  have hfr : ∀ {r : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (K : Matrix (Fin r) (Fin n) ℝ),
      K * N = 1 → Module.finrank ℝ (LinearMap.range (Matrix.toLin' N)) = r := by
    intro r N K hKN
    rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
    intro y z hyz
    have := hinj N K hKN (y - z) (by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hyz)
    exact sub_eq_zero.mp this
  have hcards := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i : Fin n => (mu i).re < 0)
  have hneg : (Finset.univ.filter fun i : Fin n => ¬ (mu i).re < 0) =
      Finset.univ.filter fun i => 0 < (mu i).re :=
    Finset.filter_congr fun i _ =>
      ⟨fun h1 => lt_of_le_of_ne (not_lt.mp h1) (him i).symm, fun h1 => not_lt.mpr h1.le⟩
  rw [hneg, Finset.card_univ, Fintype.card_fin] at hcards
  have key := card_pos_eigs_of_definite_subspaces P hP lamP hchar V W
    (by
      rintro x ⟨y, rfl⟩ hx
      have hy : y ≠ 0 := by rintro rfl; exact hx (map_zero _)
      rw [Matrix.toLin'_apply, inertia_quad_conj]
      exact (by simpa using hP1.dotProduct_mulVec_pos hy))
    (by
      rintro x ⟨y, rfl⟩ hx
      have hy : y ≠ 0 := by rintro rfl; exact hx (map_zero _)
      rw [Matrix.toLin'_apply, inertia_quad_conj]
      have := hP2.dotProduct_mulVec_pos hy
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at this
      linarith)
    (by rw [hfr M L hLM, hfr M' L' hL'M', hk, hk', hcards])
  refine ⟨key.1, ?_, ?_⟩
  · rw [key.2.2, hfr M' L' hL'M', hk']
  · rw [key.2.1, hfr M L hLM, hk]

/-- Helper (no book label, l10:ex:detect): the Ostrowski–Schneider inertia theorem. For real `A`
with eigenvalues `μ₁, …, μₙ`, some symmetric `P` has `AᵀP + PA < 0` iff no `μᵢ` is on the imaginary
axis; and if `P = Pᵀ`, `AᵀP + PA = -Q` with `Q > 0`, then `P` is nonsingular and the inertia of `P`
mirrors that of `A`. -/
lemma inertia_theorem (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (X - C (mu i))) :
    ((∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ (-(Aᵀ * P + P * A)).PosDef) ↔
      ∀ i, (mu i).re ≠ 0) ∧
    ∀ (P Q : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), Pᵀ = P → Q.PosDef →
      Aᵀ * P + P * A = -Q → P.charpoly = ∏ i, (X - C (lamP i)) →
        (∀ i, lamP i ≠ 0) ∧
        (Finset.univ.filter (fun i => 0 < (mu i).re)).card =
          (Finset.univ.filter (fun i => lamP i < 0)).card ∧
        (Finset.univ.filter (fun i => (mu i).re < 0)).card =
          (Finset.univ.filter (fun i => 0 < lamP i)).card := by
  refine ⟨⟨fun ⟨P, hP, hpd⟩ i => ?_, inertia_exists A mu hmu⟩,
    fun P Q lamP hP hQ h hc => inertia_count A mu hmu P Q lamP hP hQ h hc⟩
  refine inertia_re_ne_zero A P _ hP hpd (by rw [neg_neg]) (mu i) ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hmu, IsRoot, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Spectrum

/-!
# Jordan forms

What it means for a matrix to be in Jordan form, generalized eigenvectors and Jordan chains, and
the Jordan canonical form theorem, proved here:
- Jordan chains are linearly independent (`jordan_chain`, `l04:lem:chain`);
- `ℂⁿ` is the direct sum of the generalized eigenspaces (`gen_eigenspace_decomposition`,
  `l04:thm:gendecomp`);
- a nilpotent map has a basis of chains (`nilpotent_chain_basis`, `l04:thm:nilpotent`);
- every complex matrix is similar to a Jordan matrix (`jordan_form`, `l04:thm:jordan`, from
  `exists_jordanMatrix_conj_of_chains` and the chain lemmas), with block counts and sizes given
  by ranks of `(A - λI)ᵏ`, and the block sizes are unique (`jordan_form_unique`).

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`, `Ch14.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry (`isJordanForm`, book l13:thm:modal): `J` is in Jordan form: upper
bidiagonal, every superdiagonal entry is `0` or `1`, and a `1` at `(i, i+1)` joins two
equal diagonal entries (so the `1`s delimit the Jordan blocks). -/
def IsJordanForm (J : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 → J i j = 0) ∧
  ∀ i j : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0 ∨ (J i j = 1 ∧ J i i = J j j)

/-- Dictionary entry (`jordanLastRows`, book l13:thm:modal): the indices of the *last* rows of
the Jordan blocks of `J` for the eigenvalue `μ`: `J i i = μ` and the superdiagonal entry
to the right of `(i, i)` (if any) is `0`. Meaningful when `IsJordanForm J`. -/
noncomputable def jordanLastRows (J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => J i i = μ ∧ ∀ j : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0

/-- Dictionary entry `jordanFirstCols` (book l14:thm:modal): the indices of the *first* columns
of the
Jordan blocks of `J` for the eigenvalue `μ`: `J j j = μ` and the superdiagonal entry above
`(j, j)` (if any) is `0`. Meaningful when `IsJordanForm J` (the dual of `jordanLastRows`). -/
noncomputable def jordanFirstCols (J : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => J j j = μ ∧ ∀ i : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0

/-- Dictionary entry `genEigenspace` (book l04:def:geneig; module `Foundations/JordanForm`): the
generalized eigenspace `G_μ = 𝒩((A - μI)ⁿ)`. -/
def genEigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    Submodule K (Fin n → K) :=
  LinearMap.ker ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ n).mulVecLin

/-- Dictionary entry `IsGenEigenvector` (book l04:def:geneig; module `Foundations/JordanForm`):
`x` is a generalized eigenvector for `μ`: `x ≠ 0` and `(A - μI)^k x = 0` for some integer `k ≥ 1`.
-/
def IsGenEigenvector {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (μ : K)
    (x : Fin n → K) : Prop :=
  x ≠ 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ k) *ᵥ x = 0

/-- Dictionary entry `jordanBlock` (book l04:lem:chain; module `Foundations/JordanForm`): the `k
× k` Jordan block `J_k(μ)`: `μ` on the diagonal, `1` on the superdiagonal, `0` elsewhere. -/
def jordanBlock {R : Type*} [Zero R] [One R] (k : ℕ) (μ : R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => if i = j then μ else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- Dictionary entry `IsJordanChain` (book l04:def:geneig; module `Foundations/JordanForm`): the
list `x₁, …, x_k` (indexed `0, …, k-1`) is a Jordan chain of length `k ≥ 1` for `μ`: `x₁ ≠ 0`, `(A -
μI)x₁ = 0` and `(A - μI)x_j = x_{j-1}` for `j = 2, …, k`. -/
def IsJordanChain {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ}
    (x : Fin k → Fin n → K) : Prop :=
  0 < k ∧
  (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ (A - μ • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ x i = 0) ∧
  ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → (A - μ • (1 : Matrix (Fin n) (Fin n) K)) *ᵥ x j = x i

/-- Dictionary entry `jordanIdx` (book l04:thm:jordan; module `Foundations/JordanForm`): blocks
`b = 0, …, q-1` of sizes `k b` laid out consecutively in `Fin n` (`∑ k b = n`); the position of
the `j`-th row/column of block `b`. -/
def jordanIdx {q : ℕ} (k : Fin q → ℕ) (h : ∑ b, k b = n) (b : Fin q) (j : Fin (k b)) : Fin n :=
  finCongr h (finSigmaFinEquiv ⟨b, j⟩)

/-- Dictionary entry `jordanMatrix` (book l04:thm:jordan; module `Foundations/JordanForm`): the
block diagonal matrix `diag(J_{k 0}(μ 0), …, J_{k (q-1)}(μ (q-1)))`, blocks in this order, as an `n
× n` matrix (`∑ k b = n`). -/
def jordanMatrix {R : Type*} [Zero R] [One R] {q : ℕ} (μ : Fin q → R) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) : Matrix (Fin n) (Fin n) R :=
  Matrix.reindex (finSigmaFinEquiv.trans (finCongr h)) (finSigmaFinEquiv.trans (finCongr h))
    (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b))

/-- `l04:def:geneig` The generalized eigenspace is `G_λ = 𝒩((A - λI)ⁿ)`; a Jordan chain of length
`k` is `x₁ ≠ 0` with `Ax₁ = λx₁`, `Axⱼ = λxⱼ + xⱼ₋₁` (`j = 2, …, k`), equivalently
`(A - λI)x₁ = 0`, `(A - λI)xⱼ = xⱼ₋₁`; a generalized eigenvector is `x ≠ 0` with
`(A - λI)^k x = 0` for some `k ≥ 1`.
DECISION: `IsGenEigenvector`, `genEigenspace`, `IsJordanChain` (defined by the
`(A - λI)` form, chain indexed `0, …, k-1`); the definitions do not require `λ` to be an
eigenvalue (each is empty/trivial otherwise). -/
theorem geneig_spec (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) {k : ℕ} (x : Fin k → Fin n → ℂ)
    (y : Fin n → ℂ) :
    (IsGenEigenvector A μ y ↔
      y ≠ 0 ∧ ∃ j : ℕ, 1 ≤ j ∧ ((A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j) *ᵥ y = 0) ∧
    genEigenspace A μ =
      LinearMap.ker ((A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n).mulVecLin ∧
    (IsJordanChain A μ x ↔ 0 < k ∧
      (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ A *ᵥ x i = μ • x i) ∧
      ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → A *ᵥ x j = μ • x j + x i) := by
  have key : ∀ v : Fin n → ℂ,
      (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v = A *ᵥ v - μ • v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨Iff.rfl, rfl, ?_⟩
  unfold IsJordanChain
  simp only [key, sub_eq_iff_eq_add', add_zero]

/-- Helper (no book label, l04:thm:gendecomp): for a square matrix, `mulVecLin` is the algebra
equivalence `Matrix.toLinAlgEquiv'`. -/
theorem mulVecLin_eq_toLinAlgEquiv' {K : Type*} [Field K] (M : Matrix (Fin n) (Fin n) K) :
    M.mulVecLin = Matrix.toLinAlgEquiv' M := by
  ext v i
  simp [Matrix.toLinAlgEquiv'_apply]

/-- Helper (no book label, l04:lem:powers): `mulVecLin` of a matrix power is the power of
`mulVecLin`. -/
theorem mulVecLin_pow {K : Type*} [Field K] (B : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (B ^ k).mulVecLin = B.mulVecLin ^ k := by
  rw [mulVecLin_eq_toLinAlgEquiv', mulVecLin_eq_toLinAlgEquiv', map_pow]

/-- `l04:lem:powers` `{0} = 𝒩(B⁰) ⊆ 𝒩(B) ⊆ 𝒩(B²) ⊆ ⋯`; once two consecutive null spaces coincide
all later ones coincide with them; hence `𝒩(Bᵏ) ⊆ 𝒩(Bⁿ)` for every `k`. -/
theorem ker_pow_chain (B : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.ker (B ^ 0).mulVecLin = ⊥ ∧
    (∀ k : ℕ, LinearMap.ker (B ^ k).mulVecLin ≤ LinearMap.ker (B ^ (k + 1)).mulVecLin) ∧
    (∀ k : ℕ, LinearMap.ker (B ^ k).mulVecLin = LinearMap.ker (B ^ (k + 1)).mulVecLin →
      ∀ j : ℕ, k ≤ j → LinearMap.ker (B ^ j).mulVecLin = LinearMap.ker (B ^ k).mulVecLin) ∧
    ∀ k : ℕ, LinearMap.ker (B ^ k).mulVecLin ≤ LinearMap.ker (B ^ n).mulVecLin := by
  simp only [mulVecLin_pow]
  refine ⟨by rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id], fun k x hx => ?_,
    fun k hk j hj => ?_, fun k => ?_⟩
  · rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ', mul_apply_eq_comp, hx, map_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact (Module.End.ker_pow_constant hk m).symm
  · have h := Module.End.ker_pow_le_ker_pow_finrank B.mulVecLin k
    rwa [Module.finrank_fin_fun] at h

/-- Helper (no book label, l04:lem:chain): along a chain `N x₀ = 0`, `N x_{j+1} = x_j`, one has
`N^j x_j = x₀`. -/
theorem pow_apply_chain_eq_head {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (N : V →ₗ[K]
    V)
    {k : ℕ} (x : Fin k → V) (hx : ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i)
    (m : ℕ) (hm : m < k) : (N ^ m) (x ⟨m, hm⟩) = x ⟨0, by omega⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, hx ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl, ih]

/-- Helper (no book label, l04:lem:chain): a chain `x₀ ≠ 0`, `N x₀ = 0`, `N x_{j+1} = x_j` is
linearly independent. -/
theorem linearIndependent_of_chain {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N : V →ₗ[K] V) : ∀ {k : ℕ} (x : Fin k → V),
    (∀ i : Fin k, (i : ℕ) = 0 → x i ≠ 0 ∧ N (x i) = 0) →
    (∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → N (x j) = x i) → LinearIndependent K x := by
  intro k
  induction k with
  | zero => intro x _ _; exact linearIndependent_empty_type
  | succ k ih =>
    intro x h0 hs
    rw [← Fin.snoc_init_self x, linearIndependent_finSnoc]
    refine ⟨ih _ (fun i hi => h0 _ hi) (fun i j hij => hs _ _ hij), fun hmem => ?_⟩
    have hle : Submodule.span K (Set.range (Fin.init x)) ≤ LinearMap.ker (N ^ k) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (N ^ k) (x ⟨i, by omega⟩) = 0
      have hpow : N ^ k = N ^ (k - (i + 1)) * N * N ^ (i : ℕ) := by
        rw [mul_assoc, ← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hpow, mul_apply_eq_comp, mul_apply_eq_comp, pow_apply_chain_eq_head N x hs i (by
          omega),
        (h0 ⟨0, by omega⟩ rfl).2, map_zero]
    have h1 := hle hmem
    rw [LinearMap.mem_ker] at h1
    change (N ^ k) (x ⟨k, by omega⟩) = 0 at h1
    rw [pow_apply_chain_eq_head N x hs k (by omega)] at h1
    exact (h0 ⟨0, by omega⟩ rfl).1 h1

/-- `l04:lem:chain` A Jordan chain `x₁, …, x_k` is linearly independent, its span is
`A`-invariant, and `A[x₁ ⋯ x_k] = [x₁ ⋯ x_k] J_k(λ)`.
DECISION: "the representation of `A|_{span}` in the basis `x₁, …, x_k` is `J_k(λ)`" is the matrix
identity the book gives after "that is". -/
theorem jordan_chain (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) {k : ℕ} (x : Fin k → Fin n → ℂ)
    (hx : IsJordanChain A μ x) :
    LinearIndependent ℂ x ∧ IsInvariant A.mulVecLin (Submodule.span ℂ (Set.range x)) ∧
    A * Matrix.of (fun r j => x j r) = Matrix.of (fun r j => x j r) * jordanBlock k μ := by
  obtain ⟨-, h0, hs⟩ := hx
  have key : ∀ v : Fin n → ℂ,
      A *ᵥ v = μ • v + (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  refine ⟨linearIndependent_of_chain (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin x
    (fun i hi => h0 i hi) (fun i j hij => hs i j hij), ?_, ?_⟩
  · have hgen : ∀ j, A *ᵥ x j ∈ Submodule.span ℂ (Set.range x) := by
      intro j
      have hN : (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x j ∈
          Submodule.span ℂ (Set.range x) := by
        by_cases hj : (j : ℕ) = 0
        · rw [(h0 j hj).2]
          exact zero_mem _
        · rw [hs ⟨j - 1, by omega⟩ j (by change (j : ℕ) = j - 1 + 1; omega)]
          exact Submodule.subset_span ⟨_, rfl⟩
      rw [key]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)) hN
    have hle : Submodule.span ℂ (Set.range x) ≤
        (Submodule.span ℂ (Set.range x)).comap A.mulVecLin :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgen j)
    exact fun y hy => hle hy
  · ext r j
    have hsplit : ∀ l : Fin k, x l r * jordanBlock k μ l j =
        (if l = j then x l r * μ else 0) + (if (j : ℕ) = (l : ℕ) + 1 then x l r else 0) := by
      intro l
      simp only [jordanBlock, Matrix.of_apply]
      by_cases h1 : l = j
      · subst h1
        simp
      · by_cases h2 : (j : ℕ) = l + 1 <;> simp [h1, h2]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    change (A *ᵥ x j) r = _
    rw [key]
    by_cases hj : (j : ℕ) = 0
    · rw [(h0 j hj).2, Finset.sum_eq_zero (fun l _ => ite_eq_right (by omega))]
      simp [mul_comm]
    · rw [hs ⟨j - 1, by omega⟩ j (by change (j : ℕ) = j - 1 + 1; omega),
        Finset.sum_eq_single ⟨j - 1, by omega⟩
          (fun l _ hl => ite_eq_right (fun h => hl (Fin.ext (by simp; omega)))) (by simp),
        ite_eq_left (by change (j : ℕ) = j - 1 + 1; omega)]
      simp [mul_comm]

/-- Helper (no book label, l04:thm:gendecomp): `G_μ = 𝒩((A - μI)ⁿ)` is Mathlib's maximal generalized
eigenspace of `A` (as the linear map `Matrix.toLinAlgEquiv' A`). -/
theorem genEigenspace_eq_maxGenEigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ :
    K) :
    genEigenspace A μ = Module.End.maxGenEigenspace (Matrix.toLinAlgEquiv' A) μ := by
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun,
    Module.End.genEigenspace_nat, genEigenspace, mulVecLin_eq_toLinAlgEquiv', map_pow, map_sub,
        map_smul,
    map_one]

/-- Helper (no book label, l04:thm:gendecomp): `(A - λI)^j x = (μ - λ)^j x` when `Ax = μx`. -/
theorem sub_smul_one_pow_mulVec_of_mulVec_eq_smul {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n)
    K) (lam μ : K)
    (x : Fin n → K) (hx : A *ᵥ x = μ • x) (j : ℕ) :
    ((A - lam • (1 : Matrix (Fin n) (Fin n) K)) ^ j) *ᵥ x = (μ - lam) ^ j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, hx, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← sub_smul, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

/-- `l04:thm:gendecomp` Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`, `Gᵢ = G_{λᵢ}`.
(i) `Gᵢ` is `A`-invariant and `(A - λᵢI)ⁿ = 0` on `Gᵢ`; (ii) the only eigenvalue of `A|_{Gᵢ}` is
`λᵢ`; (iii) `dim Gᵢ = mᵢ`; (iv) every `x ∈ ℂⁿ` is uniquely `x₁ + ⋯ + x_s` with `xᵢ ∈ Gᵢ`.
DECISION: "the only eigenvalue of `A|_{Gᵢ}` is `λᵢ`" is: `λᵢ` has an eigenvector in `Gᵢ`, and
every eigenvector in `Gᵢ` has eigenvalue `λᵢ`. -/
theorem gen_eigenspace_decomposition (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    (∀ i, IsInvariant A.mulVecLin (genEigenspace A (lam i)) ∧
      ∀ x ∈ genEigenspace A (lam i), (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n *ᵥ x = 0) ∧
    (∀ i, (∃ x ∈ genEigenspace A (lam i), x ≠ 0 ∧ A *ᵥ x = lam i • x) ∧
      ∀ (μ : ℂ) (x : Fin n → ℂ), x ∈ genEigenspace A (lam i) → x ≠ 0 → A *ᵥ x = μ • x →
        μ = lam i) ∧
    (∀ i, Module.finrank ℂ (genEigenspace A (lam i)) = algMult A (lam i)) ∧
    ∀ x : Fin n → ℂ, ∃! y : Fin s → Fin n → ℂ,
      (∀ i, y i ∈ genEigenspace A (lam i)) ∧ ∑ i, y i = x := by
  set f : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' A with hf
  have hfx : ∀ v, f v = A *ᵥ v := fun v => Matrix.toLinAlgEquiv'_apply A v
  have hspec : ∀ μ, μ ∈ spectrum ℂ A ↔ f.HasEigenvalue μ := fun μ => by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, hf, AlgEquiv.spectrum_eq]
  refine ⟨fun i => ⟨fun x hx => ?_, fun x hx => hx⟩, fun i => ⟨?_, fun μ x hx hx0 hAx => ?_⟩,
    fun i => ?_, fun x => ?_⟩
  · -- invariance
    have hc : Commute ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) A :=
      ((Commute.refl A).sub_left ((Commute.one_left A).smul_left (lam i))).pow_left n
    change ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec]
    change A *ᵥ (((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n).mulVecLin x) = 0
    rw [hx, Matrix.mulVec_zero]
  · obtain ⟨x, hx⟩ := ((hspec _).mp (hσ ▸ Set.mem_range_self i)).exists_hasEigenvector
    refine ⟨x, ?_, hx.2, ?_⟩
    · rw [genEigenspace_eq_maxGenEigenspace, ← hf]
      exact Module.End.eigenspace_le_maxGenEigenspace hx.1
    · rw [← hfx]
      exact Module.End.mem_eigenspace_iff.mp hx.1
  · have h1 : ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ n) *ᵥ x = 0 := hx
    rw [sub_smul_one_pow_mulVec_of_mulVec_eq_smul A (lam i) μ x hAx, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact sub_eq_zero.mp (pow_eq_zero_iff'.mp h1).1
    · exact absurd h1 hx0
  · rw [genEigenspace_eq_maxGenEigenspace, ← hf, LinearMap.finrank_maxGenEigenspace_eq, algMult, hf,
      ← Matrix.charpoly_toLin']
    rfl
  · have hG : ∀ i, genEigenspace A (lam i) = f.maxGenEigenspace (lam i) := fun i => by
      rw [genEigenspace_eq_maxGenEigenspace, hf]
    have hind : iSupIndep fun i => genEigenspace A (lam i) := by
      simp only [hG]
      exact f.independent_maxGenEigenspace.comp hlam
    have htop : ⨆ i, genEigenspace A (lam i) = ⊤ := by
      rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top f]
      refine iSup_le fun μ => ?_
      by_cases hμ : μ ∈ spectrum ℂ A
      · rw [← hσ] at hμ
        obtain ⟨i, rfl⟩ := hμ
        rw [← hG]
        exact le_iSup (fun i => genEigenspace A (lam i)) i
      · have h0 : f.maxGenEigenspace μ = ⊥ := by
          by_contra h
          rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_fin_fun] at h
          exact hμ ((hspec μ).mpr (Module.End.hasEigenvalue_of_hasGenEigenvalue (k := n) h))
        rw [h0]
        exact bot_le
    have hx : x ∈ ⨆ i ∈ (Finset.univ : Finset (Fin s)), genEigenspace A (lam i) := by
      simp [htop]
    obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hx
    refine ⟨fun i => (y i : Fin n → ℂ), ⟨fun i => (y i).2, hy⟩, fun y' hy' => ?_⟩
    funext i
    exact (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hind Finset.univ y' (fun i => (y i : Fin n → ℂ))
      (fun i _ => ⟨hy'.1 i, (y i).2⟩) (by rw [hy'.2, hy]) i (Finset.mem_univ i)

/-- Helper (no book label, l04:thm:nilpotent): the powers of an endomorphism map an invariant
submodule into itself. -/
theorem pow_apply_mem_of_invariant {K W : Type*} [Field K] [AddCommGroup W] [Module K W] (N : W
    →ₗ[K] W)
    (U : Submodule K W) (hU : ∀ x ∈ U, N x ∈ U) (e : ℕ) {x : W} (hx : x ∈ U) :
    (N ^ e) x ∈ U := by
  induction e generalizing x with
  | zero => simpa using hx
  | succ e ih => rw [pow_succ, mul_apply_eq_comp]; exact ih (hU x hx)

/-- Helper (no book label, l04:thm:nilpotent): every invariant subspace `U` of a nilpotent `N`
is spanned by chains `w, Nw, …, N^{k-1}w` (`N^k w = 0`) whose total length is `dim U`. -/
theorem exists_chains_span_of_nilpotent {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (N : W →ₗ[K] W) (q : ℕ) (hN : N ^ q = 0) :
    ∀ (d : ℕ) (U : Submodule K W), Module.finrank K U = d → (∀ x ∈ U, N x ∈ U) →
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → W) (k : ι → ℕ),
      (∀ b, w b ∈ U ∧ 1 ≤ k b ∧ (N ^ k b) (w b) = 0) ∧
      Submodule.span K (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) = U ∧
      ∑ b, k b = Module.finrank K U := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro U hd hU
  by_cases hU0 : U = ⊥
  · subst hU0
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun b => b.elim, ?_, ?_⟩
    · rw [Set.range_eq_empty, Submodule.span_empty]
    · simp
  set U' := U.map N with hU'def
  have hU'le : U' ≤ U := Submodule.map_le_iff_le_comap.mpr (fun x hx => hU x hx)
  have hU'inv : ∀ x ∈ U', N x ∈ U' := fun x hx => Submodule.mem_map_of_mem (hU'le hx)
  have hlt : Module.finrank K U' < d := by
    rw [← hd]
    refine lt_of_le_of_ne (Submodule.finrank_mono hU'le) fun heq => hU0 ?_
    have hEq : U' = U := Submodule.eq_of_le_of_finrank_eq hU'le heq
    have hpow : ∀ j, U.map (N ^ j) = U := by
      intro j
      induction j with
      | zero => rw [pow_zero, Module.End.one_eq_id, Submodule.map_id]
      | succ j ihj => rw [pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, ← hU'def, hEq, ihj]
    rw [← hpow q, hN, Submodule.map_zero]
  obtain ⟨ι', _, w', k', hw', hspan', hcard'⟩ := ih _ hlt U' rfl hU'inv
  have hli' : LinearIndependent K fun c : (Σ b, Fin (k' b)) => (N ^ (c.2 : ℕ)) (w' c.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan', Fintype.card_sigma]
    simpa using hcard'
  have hv : ∀ b, ∃ v, v ∈ U ∧ N v = w' b := fun b => Submodule.mem_map.mp (hw' b).1
  choose v hvU hvN using hv
  set g : ι' → W := fun b => (N ^ (k' b - 1)) (w' b) with hg
  have hgli : LinearIndependent K g :=
    hli'.comp (fun b => ⟨b, ⟨k' b - 1, by have := (hw' b).2.1; omega⟩⟩)
      (fun a b h => congrArg Sigma.fst h)
  set S := Submodule.span K (Set.range g) with hS
  set K0 := U ⊓ LinearMap.ker N with hK0
  have hSK0 : S ≤ K0 := by
    rw [hS, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨pow_apply_mem_of_invariant N U hU _ (hU'le (hw' b).1), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hg]
    simp only
    rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (hw' b).2.1, (hw' b).2.2]
  obtain ⟨C', hC'⟩ := S.exists_isCompl
  set C := C' ⊓ K0 with hC
  have hSC : S ⊔ C = K0 := by
    rw [hC, ← sup_inf_assoc_of_le C' hSK0, hC'.sup_eq_top, top_inf_eq]
  have hSCbot : S ⊓ C = ⊥ :=
    eq_bot_iff.mpr (le_trans (inf_le_inf_left _ inf_le_left) hC'.inf_eq_bot.le)
  have hK0rank : Module.finrank K K0 = Fintype.card ι' + Module.finrank K C := by
    have := Submodule.finrank_sup_add_finrank_inf_eq S C
    rw [hSC, hSCbot, finrank_bot, add_zero, hS, finrank_span_eq_card hgli] at this
    exact this
  have hrn : Module.finrank K U' + Module.finrank K K0 = Module.finrank K U := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (N.domRestrict U)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
    rw [← h1, hK0, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  let z : Fin (Module.finrank K C) → W := fun i => (Module.finBasis K C i : W)
  have hzspan : Submodule.span K (Set.range z) = C := by
    have h1 : Set.range z = C.subtype '' Set.range (Module.finBasis K C) := by
      rw [← Set.range_comp]; rfl
    rw [h1, Submodule.span_image, (Module.finBasis K C).span_eq, Submodule.map_subtype_top]
  have hzK0 : ∀ i, z i ∈ K0 := fun i => (Module.finBasis K C i).2.2
  let w : ι' ⊕ Fin (Module.finrank K C) → W := Sum.elim v z
  let k : ι' ⊕ Fin (Module.finrank K C) → ℕ := Sum.elim (fun b => k' b + 1) fun _ => 1
  have hwU : ∀ b, w b ∈ U := by
    rintro (b | i)
    · exact hvU b
    · exact (hzK0 i).1
  refine ⟨ι' ⊕ Fin (Module.finrank K C), inferInstance, w, k, ?_, ?_, ?_⟩
  · rintro (b | i)
    · refine ⟨hvU b, Nat.le_add_left 1 _, ?_⟩
      change (N ^ (k' b + 1)) (v b) = 0
      rw [pow_succ, mul_apply_eq_comp, hvN, (hw' b).2.2]
    · refine ⟨(hzK0 i).1, le_rfl, ?_⟩
      change (N ^ 1) (z i) = 0
      rw [pow_one]
      exact (hzK0 i).2
  · set T := Submodule.span K
      (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) with hT
    have hTU : T ≤ U := by
      rw [hT, Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      exact pow_apply_mem_of_invariant N U hU _ (hwU c.1)
    refine le_antisymm hTU fun x hx => ?_
    have hold : U' ≤ T.map N := by
      rw [← hspan', Submodule.span_le]
      rintro _ ⟨⟨b, e⟩, rfl⟩
      refine ⟨(N ^ (e : ℕ)) (v b), Submodule.subset_span
        ⟨⟨Sum.inl b, (⟨e, Nat.lt_succ_of_lt e.2⟩ : Fin (k' b + 1))⟩, rfl⟩, ?_⟩
      simp only
      rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp, hvN]
    obtain ⟨y, hy, hNy⟩ := hold (Submodule.mem_map_of_mem hx)
    have hK0T : K0 ≤ T := by
      rw [← hSC]
      refine sup_le ?_ ?_
      · rw [hS, Submodule.span_le]
        rintro _ ⟨b, rfl⟩
        refine Submodule.subset_span
          ⟨⟨Sum.inl b, (⟨k' b, Nat.lt_succ_self _⟩ : Fin (k' b + 1))⟩, ?_⟩
        change (N ^ k' b) (v b) = (N ^ (k' b - 1)) (w' b)
        rw [← hvN, ← mul_apply_eq_comp, ← pow_succ, Nat.sub_add_cancel (hw' b).2.1]
      · rw [← hzspan, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine Submodule.subset_span ⟨⟨Sum.inr i, (0 : Fin 1)⟩, ?_⟩
        change (N ^ 0) (z i) = z i
        rw [pow_zero, one_apply_eq_self]
    have hxy : x - y ∈ K0 := ⟨U.sub_mem hx (hTU hy), by simp [LinearMap.mem_ker, hNy]⟩
    simpa using T.add_mem (hK0T hxy) hy
  · rw [Fintype.sum_sum_type]
    simp only [k, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_add_distrib, hcard', ← hrn, hK0rank]
    simp
    omega

/-- `l04:thm:nilpotent` If `W` is finite-dimensional and `N^q = 0` for some `q ≥ 1`, `W` has a basis
that is a union of Jordan chains `N^{k-1}w, …, Nw, w` of `N` for the eigenvalue `0`, with
`Nᵏw = 0` and `N^{k-1}w ≠ 0`.
DECISION: scalars in any field `K`; the basis is the family `(b, j) ↦ N^{k_b - 1 - j} w_b`,
`j < k_b`, indexed by `Σ b, Fin (k b)`, written as linearly independent and spanning
(approved `conv-basis`). -/
theorem nilpotent_chain_basis {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (N : W →ₗ[K] W) (q : ℕ) (hq : 1 ≤ q) (hN : N ^ q = 0) :
    ∃ (p : ℕ) (w : Fin p → W) (k : Fin p → ℕ),
      (∀ b, 1 ≤ k b ∧ (N ^ k b) (w b) = 0 ∧ (N ^ (k b - 1)) (w b) ≠ 0) ∧
      LinearIndependent K (fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) ∧
      Submodule.span K
        (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) = ⊤ := by
  -- `hq` is not needed: `N ^ 0 = 0` only happens on the zero space, where the result holds too.
  have _ := hq
  obtain ⟨ι, _, w, k, hw, hspan, hcard⟩ :=
    exists_chains_span_of_nilpotent N q hN _ ⊤ rfl (fun _ _ => Submodule.mem_top)
  have hli : LinearIndependent K fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, Fintype.card_sigma]
    simpa using hcard
  let e := Fintype.equivFin ι
  let σ : (Σ b : Fin (Fintype.card ι), Fin (k (e.symm b))) ≃ Σ b : ι, Fin (k b) :=
    (Equiv.sigmaCongrRight fun b => Fin.revPerm).trans
      (Equiv.sigmaCongrLeft (β := fun b => Fin (k b)) e.symm)
  have hfam : (fun c : (Σ b : Fin (Fintype.card ι), Fin (k (e.symm b))) =>
      (N ^ (k (e.symm c.1) - 1 - c.2)) (w (e.symm c.1))) =
      (fun c : (Σ b, Fin (k b)) => (N ^ (c.2 : ℕ)) (w c.1)) ∘ σ := by
    funext c
    change (N ^ (k (e.symm c.1) - 1 - c.2)) (w (e.symm c.1)) =
      (N ^ ((Fin.rev c.2 : Fin _) : ℕ)) (w (e.symm c.1))
    rw [Fin.val_rev]
    congr 2
    omega
  refine ⟨Fintype.card ι, fun b => w (e.symm b), fun b => k (e.symm b), fun b => ?_, ?_, ?_⟩
  · refine ⟨(hw (e.symm b)).2.1, (hw (e.symm b)).2.2, ?_⟩
    have h1 := (hw (e.symm b)).2.1
    exact hli.ne_zero ⟨e.symm b, ⟨k (e.symm b) - 1, by omega⟩⟩
  · rw [hfam]
    exact hli.comp σ σ.injective
  · rw [hfam, σ.surjective.range_comp, hspan]

/-- Helper (no book label, l04:thm:jordan): a sum over `Fin K` of a function supported where the
index equals the natural number `i`. -/
theorem sum_ite_val_eq_dite {K : ℕ} (i : ℕ) (f : Fin K → ℂ) :
    ∑ t : Fin K, (if (t : ℕ) = i then f t else 0) = if h : i < K then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro t _ ht
      rw [ite_eq_right]
      exact fun h' => ht (Fin.ext h')
    · simp
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    omega

/-- Helper (no book label, l04:thm:jordan): a matrix `S = EF` factoring through `κ` with
`GSH = 1` (on `κ`) has rank `card κ`. -/
theorem rank_eq_card_of_eq_mul_of_mul_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Matrix ι ι ℂ) (E : Matrix ι κ ℂ) (F : Matrix κ ι ℂ) (G : Matrix κ ι ℂ)
    (H : Matrix ι κ ℂ) (hEF : S = E * F) (hGH : G * S * H = 1) : S.rank = Fintype.card κ := by
  apply le_antisymm
  · rw [hEF]
    exact (rank_mul_le_left E F).trans (rank_le_card_width E)
  · calc Fintype.card κ = (1 : Matrix κ κ ℂ).rank := rank_one.symm
      _ = (G * S * H).rank := by rw [hGH]
      _ ≤ (G * S).rank := rank_mul_le_left _ _
      _ ≤ S.rank := rank_mul_le_right _ _

/-- Helper (no book label, l04:thm:jordan): the powers of the nilpotent Jordan block are shifts:
`(J_K(0)^j)_{rc} = 1` iff `c = r + j`. -/
theorem jordanBlock_zero_pow_complex (K j : ℕ) :
    (jordanBlock K (0 : ℂ)) ^ j =
      Matrix.of fun r c : Fin K => if (c : ℕ) = r + j then 1 else 0 := by
  induction j with
  | zero =>
    ext r c
    simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ j ih =>
    ext r c
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [of_apply, jordanBlock, ite_mul, one_mul, zero_mul]
    have : ∀ t : Fin K, (if (t : ℕ) = r + j then
        (if t = c then (0 : ℂ) else if (c : ℕ) = t + 1 then 1 else 0) else 0) =
        if (t : ℕ) = r + j then (if (c : ℕ) = r + j + 1 then 1 else 0) else 0 := by
      intro t
      split_ifs <;> first | rfl | (exfalso; simp_all [Fin.ext_iff])
    rw [Finset.sum_congr rfl fun t _ => this t, sum_ite_val_eq_dite]
    split_ifs <;> first | rfl | omega

/-- Helper (no book label, l04:thm:jordan): `J_K(a)^j` factors as in
    `rank_eq_card_of_eq_mul_of_mul_mul_eq_one`
through `Fin r`, `r = K - j` if `a = 0` and `r = K` otherwise. -/
theorem exists_factor_jordanBlock_pow (K j : ℕ) (a : ℂ) :
    ∃ (E : Matrix (Fin K) (Fin (if a = 0 then K - j else K)) ℂ)
      (F : Matrix (Fin (if a = 0 then K - j else K)) (Fin K) ℂ)
      (G : Matrix (Fin (if a = 0 then K - j else K)) (Fin K) ℂ)
      (H : Matrix (Fin K) (Fin (if a = 0 then K - j else K)) ℂ),
      jordanBlock K a ^ j = E * F ∧ G * jordanBlock K a ^ j * H = 1 := by
  by_cases ha : a = 0
  · rw [ite_eq_left ha]
    subst ha
    rw [jordanBlock_zero_pow_complex]
    refine ⟨Matrix.of fun r t => if (r : ℕ) = t then 1 else 0,
      Matrix.of fun t c => if (c : ℕ) = t + j then 1 else 0,
      Matrix.of fun t r => if (r : ℕ) = t then 1 else 0,
      Matrix.of fun c t => if (c : ℕ) = t + j then 1 else 0, ?_, ?_⟩
    · ext r c
      rw [Matrix.mul_apply]
      simp only [of_apply, ite_mul, one_mul, zero_mul]
      have : ∀ t : Fin (K - j), (if (r : ℕ) = t then
          (if (c : ℕ) = t + j then (1 : ℂ) else 0) else 0) =
          if (t : ℕ) = r then (if (c : ℕ) = r + j then 1 else 0) else 0 := by
        intro t
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [Finset.sum_congr rfl fun t _ => this t, sum_ite_val_eq_dite]
      split_ifs <;> first | rfl | omega
    · ext t t'
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul]
      have h1 : ∀ c : Fin K, (∑ r : Fin K, if (r : ℕ) = t then
          (if (c : ℕ) = r + j then (1 : ℂ) else 0) else 0) =
          if (c : ℕ) = t + j then 1 else 0 := by
        intro c
        rw [sum_ite_val_eq_dite, dite_eq_left (by omega)]
      simp only [h1, ite_mul, one_mul, zero_mul]
      rw [sum_ite_val_eq_dite, Matrix.one_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
      omega
  · rw [ite_eq_right ha]
    have hdet : IsUnit (jordanBlock K a ^ j).det := by
      rw [det_pow, det_of_isUpperTriangular]
      · simp [jordanBlock, ha]
      · intro r c hrc
        simp only [jordanBlock, of_apply]
        rw [ite_eq_right (by rintro rfl; exact lt_irrefl _ hrc), ite_eq_right (by
          intro h; have : (r : ℕ) < c := by omega
          exact absurd hrc (not_lt.2 (Fin.le_iff_val_le_val.2 this.le)))]
    refine ⟨jordanBlock K a ^ j, 1, (jordanBlock K a ^ j)⁻¹, 1, (mul_one _).symm, ?_⟩
    rw [mul_one, nonsing_inv_mul _ hdet]

/-- Helper (no book label, l04:thm:jordan): `J_K(a) - cI = J_K(a - c)`. -/
theorem jordanBlock_sub_smul_one (K : ℕ) (a c : ℂ) :
    jordanBlock K a - c • (1 : Matrix (Fin K) (Fin K) ℂ) = jordanBlock K (a - c) := by
  ext r t
  simp only [jordanBlock, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
      smul_eq_mul]
  split_ifs <;> simp_all

/-- Helper (no book label, l04:thm:jordan): `(J - cI)^j` is the block diagonal matrix of the
`J_{k b}(μ b - c)^j`, reindexed. -/
theorem jordanMatrix_sub_smul_one_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (h : ∑ b, k b = n)
    (c : ℂ) (j : ℕ) :
    (jordanMatrix μ k h - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j =
      Matrix.reindex (finSigmaFinEquiv.trans (finCongr h)) (finSigmaFinEquiv.trans (finCongr h))
        (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b - c) ^ j) := by
  have e1 : jordanMatrix μ k h - c • (1 : Matrix (Fin n) (Fin n) ℂ) =
      reindexAlgEquiv ℂ ℂ (finSigmaFinEquiv.trans (finCongr h))
        (Matrix.blockDiagonal' fun b => jordanBlock (k b) (μ b - c)) := by
    simp_rw [← jordanBlock_sub_smul_one]
    have : (fun b => jordanBlock (k b) (μ b) - c • (1 : Matrix (Fin (k b)) (Fin (k b)) ℂ)) =
        (fun b => jordanBlock (k b) (μ b)) - c • 1 := rfl
    rw [this, blockDiagonal'_sub, blockDiagonal'_smul, blockDiagonal'_one, map_sub, map_smul,
      map_one]
    rfl
  rw [e1, ← map_pow, ← blockDiagonal'_pow]
  rfl

/-- Helper (no book label, l04:thm:jordan): rank of a block diagonal matrix whose blocks factor
through `Fin (r b)` as in `rank_eq_card_of_eq_mul_of_mul_mul_eq_one`. -/
theorem rank_blockDiagonal'_of_factor {q : ℕ} (k r : Fin q → ℕ)
    (S : ∀ b, Matrix (Fin (k b)) (Fin (k b)) ℂ)
    (hS : ∀ b, ∃ (E : Matrix (Fin (k b)) (Fin (r b)) ℂ) (F : Matrix (Fin (r b)) (Fin (k b)) ℂ)
      (G : Matrix (Fin (r b)) (Fin (k b)) ℂ) (H : Matrix (Fin (k b)) (Fin (r b)) ℂ),
      S b = E * F ∧ G * S b * H = 1) :
    (Matrix.blockDiagonal' S).rank = ∑ b, r b := by
  choose E F G H hEF hGH using hS
  rw [rank_eq_card_of_eq_mul_of_mul_mul_eq_one (Matrix.blockDiagonal' S) (Matrix.blockDiagonal' E)
    (Matrix.blockDiagonal' F) (Matrix.blockDiagonal' G) (Matrix.blockDiagonal' H)]
  · simp
  · rw [← blockDiagonal'_mul]
    exact congrArg _ (funext hEF)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext hGH)

/-- Helper (no book label, l04:thm:jordan): `rank (J - cI)^j = ∑_b r_b`, where a block with
eigenvalue `c` of size `k_b` contributes `k_b - j` and any other block contributes `k_b`. -/
theorem rank_jordanMatrix_sub_smul_one_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) (c : ℂ) (j : ℕ) :
    ((jordanMatrix μ k h - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
      ∑ b, if μ b = c then k b - j else k b := by
  rw [jordanMatrix_sub_smul_one_pow, rank_reindex,
    rank_blockDiagonal'_of_factor k (fun b => if μ b - c = 0 then k b - j else k b)]
  · simp [sub_eq_zero]
  · exact fun b => exists_factor_jordanBlock_pow (k b) j (μ b - c)

/-- Helper (no book label, l04:thm:jordan): for `j ≥ 1`, the number of blocks of `J` with
eigenvalue `c` and size `≥ j` plus `rank (J - cI)^j` is `rank (J - cI)^{j-1}`. -/
theorem card_jordanBlocks_add_rank_pow {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) (c : ℂ) (j : ℕ) (hj : 1 ≤ j) :
    (Finset.univ.filter fun b => μ b = c ∧ j ≤ k b).card +
        ((jordanMatrix μ k h - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
      ((jordanMatrix μ k h - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
  rw [rank_jordanMatrix_sub_smul_one_pow, rank_jordanMatrix_sub_smul_one_pow, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all <;> omega

/-- Helper (no book label, l04:thm:jordan): similarity preserves `rank (· - cI)^j`. -/
theorem rank_sub_smul_one_pow_of_conj (A M J : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : M⁻¹ * A * M = J) (c : ℂ) (j : ℕ) :
    ((J - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
      ((A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank := by
  have hconj : ∀ i : ℕ, (J - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ i =
      M⁻¹ * (A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ i * M := by
    intro i
    induction i with
    | zero => simp [nonsing_inv_mul _ hM]
    | succ i ih =>
      rw [pow_succ, ih, pow_succ, ← hJ]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hM]
  rw [hconj, rank_mul_eq_left_of_isUnit_det _ _ hM,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hM)]

/-- Helper (no book label, l04:thm:jordan): blocks with eigenvalue `c` and size exactly `m`, plus
those of size `≥ m + 1`, are those of size `≥ m`. -/
theorem card_blocks_eq_add_card_ge_succ {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ) (c : ℂ) (m : ℕ) :
    (Finset.univ.filter fun b => (c, m) = (μ b, k b)).card +
        (Finset.univ.filter fun b => μ b = c ∧ m + 1 ≤ k b).card =
      (Finset.univ.filter fun b => μ b = c ∧ m ≤ k b).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : μ b = c
  · simp only [hc, Prod.mk.injEq, true_and]
    split_ifs <;> omega
  · simp [hc, Ne.symm hc]

/-- `l04:thm:jordan` (part: uniqueness) The block sizes are determined by `A`, so `J` is unique up
to the order of its blocks: two Jordan forms `M⁻¹AM`, `M'⁻¹AM'` have the same multiset of
(eigenvalue, block size) pairs.
DECISION: a Jordan form is any `jordanMatrix μ k h` with all `k b ≥ 1`, similar to `A`. -/
theorem jordan_form_unique (A : Matrix (Fin n) (Fin n) ℂ) {q q' : ℕ} (μ : Fin q → ℂ)
    (μ' : Fin q' → ℂ) (k : Fin q → ℕ) (k' : Fin q' → ℕ) (h : ∑ b, k b = n)
    (h' : ∑ b, k' b = n) (hk : ∀ b, 0 < k b) (hk' : ∀ b, 0 < k' b)
    (M M' : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    (hJ : M⁻¹ * A * M = jordanMatrix μ k h) (hJ' : M'⁻¹ * A * M' = jordanMatrix μ' k' h') :
    Multiset.map (fun b => (μ b, k b)) Finset.univ.val =
      Multiset.map (fun b => (μ' b, k' b)) Finset.univ.val := by
  have hcnt : ∀ (c : ℂ) (j : ℕ), 1 ≤ j →
      (Finset.univ.filter fun b => μ b = c ∧ j ≤ k b).card =
        (Finset.univ.filter fun b => μ' b = c ∧ j ≤ k' b).card := by
    intro c j hj
    have h1 := card_jordanBlocks_add_rank_pow μ k h c j hj
    have h2 := card_jordanBlocks_add_rank_pow μ' k' h' c j hj
    rw [rank_sub_smul_one_pow_of_conj A M _ hM hJ, rank_sub_smul_one_pow_of_conj A M _ hM hJ] at h1
    rw [rank_sub_smul_one_pow_of_conj A M' _ hM' hJ', rank_sub_smul_one_pow_of_conj A M' _ hM' hJ']
        at h2
    omega
  ext ⟨c, m⟩
  simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.card_eq_zero.2, Finset.card_eq_zero.2]
    · exact Finset.filter_eq_empty_iff.2 fun b _ hb => (hk' b).ne (congrArg Prod.snd hb)
    · exact Finset.filter_eq_empty_iff.2 fun b _ hb => (hk b).ne (congrArg Prod.snd hb)
  · have e1 := card_blocks_eq_add_card_ge_succ μ k c m
    have e2 := card_blocks_eq_add_card_ge_succ μ' k' c m
    rw [hcnt c m hm, hcnt c (m + 1) (by omega)] at e1
    omega

/-- Helper (no book label, l04:thm:jordan): `geoMult A μ + rank (A - μI) = n` (rank–nullity). -/
theorem geoMult_add_rank_sub_smul_one (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    geoMult A μ + (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).rank = n := by
  rw [geoMult, Matrix.rank, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

/-- Helper (no book label, l04:thm:jordan): the block counts (i) and (iii) of a Jordan form
`M⁻¹AM = J` whose block `b` has eigenvalue `lam (ev b)`, `lam` injective. -/
theorem card_jordanBlocks_of_conj (A M : Matrix (Fin n) (Fin n) ℂ) {s q : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (ev : Fin q → Fin s) (k : Fin q → ℕ) (h : ∑ b, k b = n)
    (hk : ∀ b, 0 < k b) (hM : IsUnit M.det)
    (hJ : M⁻¹ * A * M = jordanMatrix (fun b => lam (ev b)) k h) (i : Fin s) :
    (Finset.univ.filter fun b => ev b = i).card = geoMult A (lam i) ∧
      ∀ j : ℕ, 1 ≤ j →
        (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
            ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
          ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
  have hiii : ∀ j : ℕ, 1 ≤ j →
      (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
          ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
        ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
    intro j hj
    have h1 := card_jordanBlocks_add_rank_pow (fun b => lam (ev b)) k h (lam i) j hj
    rw [rank_sub_smul_one_pow_of_conj A M _ hM hJ, rank_sub_smul_one_pow_of_conj A M _ hM hJ] at h1
    simpa only [hlam.eq_iff] using h1
  refine ⟨?_, hiii⟩
  have h1 := hiii 1 le_rfl
  have hf : (Finset.univ.filter fun b => ev b = i ∧ 1 ≤ k b) =
      Finset.univ.filter fun b => ev b = i :=
    Finset.filter_congr fun b _ => and_iff_left (hk b)
  rw [hf, pow_one, Nat.sub_self, pow_zero, rank_one, Fintype.card_fin] at h1
  have h2 := geoMult_add_rank_sub_smul_one A (lam i)
  omega

/-- Helper (no book label, l04:thm:jordan): the block index of `finSigmaFinEquiv` is monotone. -/
theorem monotone_finSigmaFinEquiv_symm_fst {s : ℕ} (p : Fin s → ℕ) :
    Monotone fun b : Fin (∑ i, p i) => (finSigmaFinEquiv.symm b).1 := by
  intro b b' hbb'
  by_contra hlt
  rw [not_le] at hlt
  set f : ℕ → ℕ := fun i => if h : i < s then p ⟨i, h⟩ else 0 with hf
  have hpart : ∀ (a : ℕ) (ha : a ≤ s),
      ∑ i : Fin a, p (Fin.castLE ha i) = ∑ i ∈ Finset.range a, f i := by
    intro a ha
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf, dite_eq_left (lt_of_lt_of_le i.2 ha)]
    rfl
  have key : ∀ x x' : (Σ i : Fin s, Fin (p i)), x'.1 < x.1 →
      (finSigmaFinEquiv x' : ℕ) < finSigmaFinEquiv x := by
    intro x x' hx
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hpart, hpart]
    have h2 : (x'.2 : ℕ) < f x'.1 := by simp only [hf, dite_eq_left x'.1.2]; exact x'.2.2
    have h3 : ∑ i ∈ Finset.range (x'.1 + 1), f i ≤ ∑ i ∈ Finset.range x.1, f i :=
      Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    rw [Finset.sum_range_succ] at h3
    omega
  have := key (finSigmaFinEquiv.symm b) (finSigmaFinEquiv.symm b') hlt
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact absurd hbb' (not_le.2 this)

/-- Helper (no book label, l04:thm:jordan): a nilpotent restriction `N` of `A - μI` to a submodule
gives Jordan chains `N^{K-1}w, …, Nw, w`. -/
theorem isJordanChain_of_nilpotent_restrict (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (W : Submodule ℂ (Fin n → ℂ)) (N : W →ₗ[ℂ] W)
    (hN : ∀ y : W, ((N y : W) : Fin n → ℂ) = (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y)
    (w : W) (K : ℕ) (hK : 1 ≤ K) (h0 : (N ^ K) w = 0) (h1 : (N ^ (K - 1)) w ≠ 0) :
    IsJordanChain A μ (fun j : Fin K => (((N ^ (K - 1 - j)) w : W) : Fin n → ℂ)) := by
  have step : ∀ m : ℕ, (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (((N ^ m) w : W) : Fin n → ℂ) =
      (((N ^ (m + 1)) w : W) : Fin n → ℂ) := by
    intro m
    rw [← hN, pow_succ', mul_apply_eq_comp]
  refine ⟨by omega, fun j hj => ⟨?_, ?_⟩, fun j j' hj => ?_⟩
  · simp only [hj, Nat.sub_zero, ne_eq, Submodule.coe_eq_zero]
    exact h1
  · rw [step, hj, Nat.sub_zero, Nat.sub_add_cancel hK, h0]
    rfl
  · rw [step]
    congr 3
    have := j'.2
    omega

/-- Helper (no book label, l04:thm:jordan): Jordan chains `X b` of lengths `k b` (eigenvalues
`μ b`) whose vectors span `ℂⁿ` (`∑ k b = n`) are the columns of an invertible `M` with
`M⁻¹AM = jordanMatrix μ k h`. -/
theorem exists_jordanMatrix_conj_of_chains (A : Matrix (Fin n) (Fin n) ℂ) {q : ℕ} (μ : Fin q → ℂ)
    (k : Fin q → ℕ) (h : ∑ b, k b = n) (X : Fin q → ℕ → Fin n → ℂ)
    (hX : ∀ b, IsJordanChain A (μ b) (fun j : Fin (k b) => X b j))
    (hspan : ⊤ ≤ Submodule.span ℂ (Set.range fun y : (Σ b, Fin (k b)) => X y.1 y.2)) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧
      (∀ b, IsJordanChain A (μ b) (fun j r => M r (jordanIdx k h b j))) ∧
      M⁻¹ * A * M = jordanMatrix μ k h ∧ A = M * jordanMatrix μ k h * M⁻¹ := by
  let e : (Σ b, Fin (k b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c => X (e.symm c).1 (e.symm c).2 r
  have hMe : ∀ y r, M r (e y) = X y.1 y.2 r := by
    intro y r
    simp only [M, of_apply]
    rw [Equiv.symm_apply_apply]
  have hli : LinearIndependent ℂ M.col := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have : M.col = (fun y : (Σ b, Fin (k b)) => X y.1 y.2) ∘ e.symm := rfl
      rw [this, EquivLike.range_comp]
      exact hspan
    · simp
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).1 (linearIndependent_col_iff_isUnit.1 hli)
  have hAM : A * M = M * jordanMatrix μ k h := by
    ext r c
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective c
    have hc := congrFun (congrFun (jordan_chain A (μ b) _ (hX b)).2.2 r) j
    simp only [Matrix.mul_apply, of_apply] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hMe]
    rw [hc, ← e.sum_comp]
    simp only [hMe]
    rw [Fintype.sum_sigma, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      simp [jordanMatrix, e, blockDiagonal'_apply]
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun j' _ => ?_
      simp [jordanMatrix, e, blockDiagonal'_apply, hb']
    · simp
  refine ⟨M, hdet, fun b => ?_, ?_, ?_⟩
  · have : (fun (j : Fin (k b)) r => M r (jordanIdx k h b j)) = fun j : Fin (k b) => X b j := by
      funext j r
      exact hMe ⟨b, j⟩ r
    rw [this]
    exact hX b
  · rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  · rw [← hAM, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- `l04:thm:jordan` Let `λ₁, …, λ_s` be the distinct eigenvalues of `A`. There is an invertible
`M` whose columns are Jordan chains of `A` with `A = MJM⁻¹`,
`J = M⁻¹AM = diag(J^{(1)}, …, J^{(s)})`,
`J^{(i)}` collecting the Jordan blocks of `λᵢ`. For each `λᵢ`: (i) the number of blocks is
`rᵢ`; (ii) the block sizes add up to `mᵢ`; (iii) for every `k ≥ 1`, the number of blocks of size
`≥ k` is `rank (A - λᵢI)^{k-1} - rank (A - λᵢI)^k`.
DECISION: the blocks are `b = 0, …, q-1` with sizes `k b ≥ 1` and eigenvalues `lam (ev b)`;
`ev` monotone puts the blocks of `λ₁` first, then those of `λ₂`, … (the grouping `J^{(i)}`);
`J = jordanMatrix`; the columns of `M` at the positions of block `b` (`jordanIdx`) form a Jordan
chain for `lam (ev b)`. (iii) is stated additively (`#blocks + rank Nᵏ = rank N^{k-1}`), avoiding
truncated subtraction. Uniqueness is `jordan_form_unique`. A book theorem; proved here. -/
theorem jordan_form (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∃ (q : ℕ) (ev : Fin q → Fin s) (k : Fin q → ℕ) (h : ∑ b, k b = n)
      (M : Matrix (Fin n) (Fin n) ℂ),
      Monotone ev ∧ (∀ b, 0 < k b) ∧ IsUnit M.det ∧
      (∀ b, IsJordanChain A (lam (ev b)) (fun j r => M r (jordanIdx k h b j))) ∧
      M⁻¹ * A * M = jordanMatrix (fun b => lam (ev b)) k h ∧
      A = M * jordanMatrix (fun b => lam (ev b)) k h * M⁻¹ ∧
      ∀ i : Fin s,
        (Finset.univ.filter fun b => ev b = i).card = geoMult A (lam i) ∧
        ∑ b ∈ Finset.univ.filter (fun b => ev b = i), k b = algMult A (lam i) ∧
        ∀ j : ℕ, 1 ≤ j →
          (Finset.univ.filter fun b => ev b = i ∧ j ≤ k b).card +
              ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ j).rank =
            ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank := by
  classical
  obtain ⟨-, -, hdim, huniq⟩ :=
    gen_eigenspace_decomposition A lam hlam hσ
  -- the nilpotent parts `N i = (A - λᵢI)|_{Gᵢ}`
  have hinv : ∀ i, ∀ y ∈ genEigenspace A (lam i),
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin y ∈ genEigenspace A (lam i) := by
    intro i y hy
    simp only [genEigenspace, LinearMap.mem_ker, mulVecLin_apply] at hy ⊢
    rw [mulVec_mulVec, ← pow_succ, pow_succ', ← mulVec_mulVec, hy, mulVec_zero]
  let N : ∀ i, genEigenspace A (lam i) →ₗ[ℂ] genEigenspace A (lam i) := fun i =>
    (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin.restrict (hinv i)
  have hN : ∀ i (y : genEigenspace A (lam i)), ((N i y : genEigenspace A (lam i)) : Fin n → ℂ) =
      (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ y := fun i y => rfl
  have hNpow : ∀ i (m : ℕ) (y : genEigenspace A (lam i)),
      (((N i ^ m) y : genEigenspace A (lam i)) : Fin n → ℂ) =
        ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ m) *ᵥ y := by
    intro i m y
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp, hN, ih, mulVec_mulVec, ← pow_succ']
  have hnil : ∀ i, N i ^ (n + 1) = 0 := by
    intro i
    ext y
    have hy := y.2
    simp only [genEigenspace, LinearMap.mem_ker, mulVecLin_apply] at hy
    rw [hNpow, pow_succ', ← mulVec_mulVec, hy, mulVec_zero]
    rfl
  have hcb := fun i => nilpotent_chain_basis (N i) (n + 1) (by omega)
    (hnil i)
  choose p w kk hprop hli hsp using hcb
  -- dimension count
  have hfr : ∀ i, Module.finrank ℂ (genEigenspace A (lam i)) = ∑ t, kk i t := by
    intro i
    have := finrank_span_eq_card (hli i)
    rw [hsp i, finrank_top] at this
    rw [this, Fintype.card_sigma]
    simp
  have htot : ∑ i, ∑ t, kk i t = n := by
    let L : (∀ i, genEigenspace A (lam i)) →ₗ[ℂ] (Fin n → ℂ) :=
      ∑ i, (genEigenspace A (lam i)).subtype ∘ₗ LinearMap.proj i
    have hL : ∀ y, L y = ∑ i, ((y i : genEigenspace A (lam i)) : Fin n → ℂ) := by
      intro y
      simp [L]
    have hbij : Function.Bijective L := by
      constructor
      · intro y y' hyy
        rw [hL, hL] at hyy
        obtain ⟨z, -, hz⟩ := huniq (∑ i, ((y i : genEigenspace A (lam i)) : Fin n → ℂ))
        have e1 := hz (fun i => y i) ⟨fun i => (y i).2, rfl⟩
        have e2 := hz (fun i => y' i) ⟨fun i => (y' i).2, hyy.symm⟩
        funext i
        exact Subtype.ext (congrFun (e1.trans e2.symm) i)
      · intro x
        obtain ⟨z, ⟨hz, hsum⟩, -⟩ := huniq x
        exact ⟨fun i => ⟨z i, hz i⟩, by rw [hL]; exact hsum⟩
    have := (LinearEquiv.ofBijective L hbij).finrank_eq
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at this
    simp_rw [hfr] at this
    exact this
  -- the blocks
  let σ : (Σ i, Fin (p i)) ≃ Fin (∑ i, p i) := finSigmaFinEquiv
  let ev : Fin (∑ i, p i) → Fin s := fun b => (σ.symm b).1
  let kb : Fin (∑ i, p i) → ℕ := fun b => kk (σ.symm b).1 (σ.symm b).2
  have h : ∑ b, kb b = n := by
    rw [← htot]
    exact (σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => kk x.1 x.2)).trans
      (Fintype.sum_sigma _)
  let V : (Σ i, Fin (p i)) → ℕ → Fin n → ℂ := fun x j =>
    (((N x.1 ^ (kk x.1 x.2 - 1 - j)) (w x.1 x.2) : genEigenspace A (lam x.1)) : Fin n → ℂ)
  have hchain : ∀ b, IsJordanChain A (lam (ev b)) (fun j : Fin (kb b) => V (σ.symm b) j) :=
    fun b => isJordanChain_of_nilpotent_restrict A _ _ (N (σ.symm b).1) (hN _) _ _
      (hprop _ _).1 (hprop _ _).2.1 (hprop _ _).2.2
  have hspan : ⊤ ≤ Submodule.span ℂ
      (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
    intro x _
    obtain ⟨z, ⟨hz, hsum⟩, -⟩ := huniq x
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hWi : genEigenspace A (lam i) ≤ Submodule.span ℂ
        (Set.range fun y : (Σ b, Fin (kb b)) => V (σ.symm y.1) y.2) := by
      rw [← Submodule.map_subtype_top (genEigenspace A (lam i)), ← hsp i, Submodule.map_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨⟨t, j⟩, rfl⟩, rfl⟩
      have hkb : kb (σ ⟨i, t⟩) = kk i t := by
        simp only [kb]
        rw [Equiv.symm_apply_apply]
      refine ⟨⟨σ ⟨i, t⟩, ⟨j, by rw [hkb]; exact j.2⟩⟩, ?_⟩
      simp only [V]
      rw [Equiv.symm_apply_apply]
      rfl
    exact hWi (hz i)
  obtain ⟨M, hdet, hMch, hJ, hA⟩ :=
    exists_jordanMatrix_conj_of_chains A (fun b => lam (ev b)) kb h (fun b j => V (σ.symm b) j)
        hchain hspan
  have hkpos : ∀ b, 0 < kb b := fun b => (hprop _ _).1
  refine ⟨∑ i, p i, ev, kb, h, M, monotone_finSigmaFinEquiv_symm_fst p, hkpos, hdet, hMch,
    hJ, hA, fun i => ?_⟩
  obtain ⟨hi, hiii⟩ := card_jordanBlocks_of_conj A M lam hlam ev kb h hkpos hdet hJ i
  refine ⟨hi, ?_, hiii⟩
  rw [← hdim i, hfr i, Finset.sum_filter]
  rw [σ.symm.sum_comp (fun x : (Σ i, Fin (p i)) => if x.1 = i then kk x.1 x.2 else 0),
    Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

end LinearSystems

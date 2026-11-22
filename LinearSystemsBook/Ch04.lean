/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 4 (Eigenvalues, Jordan Form, Spectral Theorem, SVD)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label.

Conventions (DICTIONARY.md):
- `A ∈ ℂ^{n×n}` is `Matrix (Fin n) (Fin n) ℂ`; a real matrix enters through `toℂ`; the spectrum
  is `spectrum ℂ A` (approved `conv-eigenvalues` for real `A`);
- the eigenspace `E_λ` is `LinearMap.ker (A - λ • 1).mulVecLin`;
- `M = [x₁ ⋯ xₙ]` is `Matrix.of fun r j => x j r` (column `j` is `x j`);
- block matrices are stated by index ranges (`(T⁻¹AT) i j = 0` for `i ≥ k`, `j < k`);
- "distinct eigenvalues `λ₁, …, λ_s`" is an injective `lam : Fin s → ℂ` with range `σ(A)`;
  "eigenvalues `λ₁, …, λₙ` listed with repetition" is `χ_A = ∏ᵢ (X - λᵢ)`;
- orthogonal is `UᵀU = 1`, unitary is `UᴴU = 1`, symmetric is `Qᵀ = Q`;
- `xᵀQx` is `x ⬝ᵥ (Q *ᵥ x)`; `Q > 0`, `Q ≥ 0` are Mathlib `PosDef`, `PosSemidef` (approved);
  `Q < 0`, `Q ≤ 0` are `(-Q).PosDef`, `(-Q).PosSemidef`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch04

open LinearSystems

variable {n : ℕ}

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

/-! ### 4.1 Invariant subspaces -/

/-- `l04:def:invariant` A subspace `M` is `𝒜`-invariant if `x ∈ M ⇒ 𝒜(x) ∈ M`; Mathlib's form
is `M ≤ M.comap 𝒜`.
DECISION: scalars in any semiring `K` (the chapter uses `ℝ` and `ℂ`); for a matrix `A`,
"`A`-invariant" is `IsInvariant A.mulVecLin M`. -/
theorem isInvariant_iff {K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    (L : X →ₗ[K] X) (M : Submodule K X) :
    (IsInvariant L M ↔ ∀ x, x ∈ M → L x ∈ M) ∧ (IsInvariant L M ↔ M ≤ M.comap L) :=
  LinearSystems.isInvariant_iff L M

/-- `l04:ex:invtrivial` `{0}`, `X`, `𝒩(𝒜)`, `ℛ(𝒜)` and `𝒩(𝒜 - λI)` (every scalar `λ`) are
`𝒜`-invariant; `(𝒜 - λI)x = 0` gives `𝒜x = λx` and `(𝒜 - λI)(λx) = 0`.
DECISION: `X` a real vector space (Ch. 1 convention), `I = LinearMap.id`. -/
theorem invtrivial_example {X : Type*} [AddCommGroup X] [Module ℝ X] (L : X →ₗ[ℝ] X) :
    IsInvariant L ⊥ ∧ IsInvariant L ⊤ ∧ IsInvariant L (LinearMap.ker L) ∧
    IsInvariant L (LinearMap.range L) ∧
    ∀ c : ℝ, IsInvariant L (LinearMap.ker (L - c • LinearMap.id)) ∧
      ∀ x : X, (L - c • LinearMap.id : X →ₗ[ℝ] X) x = 0 →
        L x = c • x ∧ (L - c • LinearMap.id : X →ₗ[ℝ] X) (c • x) = 0 := by
  refine ⟨fun x hx => ?_, fun x _ => Submodule.mem_top, fun x hx => ?_,
    fun x _ => LinearMap.mem_range_self L x, fun c => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [Submodule.mem_bot] at hx ⊢
    simp [hx]
  · rw [LinearMap.mem_ker] at hx ⊢
    simp [hx]
  · rw [LinearMap.mem_ker] at hx ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    rw [← map_smul, ← map_sub, hx, map_zero]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hx ⊢
    refine ⟨sub_eq_zero.mp hx, ?_⟩
    rw [map_smul, ← smul_sub, hx, smul_zero]

/-- `l04:ex:invplane` For `A = [1 2 0; 0 3 0; 4 5 6]` and `M = span{e₁, e₃}`: `Ae₁ = (1,0,4) ∈ M`,
`Ae₃ = (0,0,6) ∈ M`, `A(αe₁ + γe₃) = αAe₁ + γAe₃`, so `M` is `A`-invariant; `Ae₁` has a nonzero
third component and `span{e₁, e₂}` is not invariant. -/
theorem invplane_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 0; 0, 3, 0; 4, 5, 6]
    let e₁ : Fin 3 → ℝ := Pi.single 0 1
    let e₂ : Fin 3 → ℝ := Pi.single 1 1
    let e₃ : Fin 3 → ℝ := Pi.single 2 1
    let M : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₁, e₃}
    A *ᵥ e₁ = ![1, 0, 4] ∧ A *ᵥ e₁ ∈ M ∧ A *ᵥ e₃ = ![0, 0, 6] ∧ A *ᵥ e₃ ∈ M ∧
    (∀ α γ : ℝ, A *ᵥ (α • e₁ + γ • e₃) = α • (A *ᵥ e₁) + γ • (A *ᵥ e₃)) ∧
    IsInvariant A.mulVecLin M ∧
    (A *ᵥ e₁) 2 ≠ 0 ∧ ¬ IsInvariant A.mulVecLin (Submodule.span ℝ {e₁, e₂}) := by
  intro A e₁ e₂ e₃ M
  have h1 : A *ᵥ e₁ = ![1, 0, 4] := by
    ext i; fin_cases i <;> simp [A, e₁, mulVec, dotProduct, Fin.sum_univ_three]
  have h3 : A *ᵥ e₃ = ![0, 0, 6] := by
    ext i; fin_cases i <;> simp [A, e₃, mulVec, dotProduct, Fin.sum_univ_three]
  have m1 : A *ᵥ e₁ ∈ M := by
    rw [h1]; refine Submodule.mem_span_pair.mpr ⟨1, 4, ?_⟩
    ext i; fin_cases i <;> simp [e₁, e₃]
  have m3 : A *ᵥ e₃ ∈ M := by
    rw [h3]; refine Submodule.mem_span_pair.mpr ⟨0, 6, ?_⟩
    ext i; fin_cases i <;> simp [e₁, e₃]
  have hlin : ∀ α γ : ℝ, A *ᵥ (α • e₁ + γ • e₃) = α • (A *ᵥ e₁) + γ • (A *ᵥ e₃) := by
    intro α γ; rw [mulVec_add, mulVec_smul, mulVec_smul]
  refine ⟨h1, m1, h3, m3, hlin, ?_, by rw [h1]; simp, ?_⟩
  · intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [Matrix.mulVecLin_apply, hlin]
    exact M.add_mem (M.smul_mem a m1) (M.smul_mem b m3)
  · intro h
    have hm := h e₁ (Submodule.subset_span (by simp))
    rw [Matrix.mulVecLin_apply] at hm
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
    have := congrFun hab 2
    rw [h1] at this
    simp [e₁, e₂] at this

/-- `l04:thm:blocktri` If `M` is `A`-invariant of dimension `k` and `x₁, …, xₙ` is a basis whose
first `k` vectors lie in `M` (so they are a basis of `M`), then `T = [x₁ ⋯ xₙ]` is invertible and
`T⁻¹AT` is block upper triangular (its lower-left `(n-k) × k` block is `0`). Conversely, if
`T⁻¹AT` has this form for an invertible `T`, the span of the first `k` columns of `T` is
`A`-invariant.
DECISION: `ℝⁿ` "or `ℂⁿ`" is any field `K`; the blocks are stated by index ranges
(`k ≤ i`, `j < k`), not as `Fin k ⊕ Fin (n-k)` matrices. -/
theorem block_triangular {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    (∀ (k : ℕ) (M : Submodule K (Fin n → K)), IsInvariant A.mulVecLin M →
      Module.finrank K M = k →
      ∀ x : Fin n → Fin n → K, LinearIndependent K x → Submodule.span K (Set.range x) = ⊤ →
        (∀ i : Fin n, (i : ℕ) < k → x i ∈ M) →
        IsUnit (Matrix.of fun r j => x j r).det ∧
        ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k →
          ((Matrix.of fun r j => x j r)⁻¹ * A * Matrix.of fun r j => x j r) i j = 0) ∧
    ∀ (k : ℕ) (T : Matrix (Fin n) (Fin n) K), IsUnit T.det →
      (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → (T⁻¹ * A * T) i j = 0) →
      IsInvariant A.mulVecLin
        (Submodule.span K ((fun j r => T r j) '' {j : Fin n | (j : ℕ) < k})) :=
  LinearSystems.block_triangular A

/-- `l04:thm:blockdiag` Let `X = M₁ ⊕ M₂`, `dim X = n`, `dim M₁ = k`, and let `x₁, …, xₙ` be a basis
of `X` whose first `k` vectors lie in `M₁` and the rest in `M₂`; `Ã` represents `𝒜` in it.
(i) If `M₁` is invariant, `Ã` is block upper triangular. (ii) If `M₁` and `M₂` are invariant, `Ã`
is block diagonal, and its diagonal blocks represent the restrictions `𝒜|_{M₁}`, `𝒜|_{M₂}` in
the bases `x₁, …, x_k` and `x_{k+1}, …, xₙ`.
DECISION: any field `K`; "`Ã` represents `𝒜`" is the approved Ch. 2 `conv-matrix-rep`
(`𝒜 xⱼ = ∑ᵢ Ãᵢⱼ xᵢ`); "`A₁₁` is the matrix of `𝒜|_{M₁}`" is `𝒜 xⱼ = ∑_{i<k} Ãᵢⱼ xᵢ` for
`j < k`. -/
theorem block_diagonal {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X) (hc : IsCompl M₁ M₂) (k : ℕ) (hk : Module.finrank K M₁ = k)
    (x : Fin n → X) (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁) (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K) (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i) :
    (IsInvariant L M₁ → ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0) ∧
    (IsInvariant L M₁ → IsInvariant L M₂ →
      (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0) ∧
      (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) ∧
      (∀ j : Fin n, (j : ℕ) < k →
        L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), Ã i j • x i) ∧
      ∀ j : Fin n, k ≤ (j : ℕ) →
        L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), Ã i j • x i) :=
  LinearSystems.block_diagonal hn L M₁ M₂ hc k hk x hx hx₁ hx₂ Ã hÃ

/-- `l04:thm:blockdiag` (part: converse) If `𝒜` has a block diagonal representation `Ã` in a
basis `x₁, …, xₙ`, then the spans of `x₁, …, x_k` and of `x_{k+1}, …, xₙ` are complementary
`𝒜`-invariant subspaces.
DECISION: as in `block_diagonal`. -/
theorem block_diagonal_converse {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (L : X →ₗ[K] X) (k : ℕ) (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (Ã : Matrix (Fin n) (Fin n) K) (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (h₂₁ : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0)
    (h₁₂ : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) :
    IsCompl (Submodule.span K (x '' {i | (i : ℕ) < k}))
      (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) ∧
    IsInvariant L (Submodule.span K (x '' {i | (i : ℕ) < k})) ∧
    IsInvariant L (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) :=
  LinearSystems.block_diagonal_converse L k x hx Ã hÃ h₂₁ h₁₂

/-- Helper (no book label, l04:ex:quick): a spectrum computed from `det(μI - A)`. -/
lemma ch04c_spectrum_of_det {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (s : Set K)
    (h : ∀ μ : K, (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det = 0 ↔ μ ∈ s) :
    spectrum K A = s := by
  ext μ
  rw [mem_spectrum_iff_det, h]

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- many concrete 3 × 3 matrix computations by `simp`
/-- `l04:ex:invcomplement` With `A`, `M` of `l04:ex:invplane` and `T = [e₁ e₃ e₂]`:
`Ae₁ = e₁ + 4e₃`, `Ae₃ = 6e₃`, `Ae₂ = 2e₁ + 5e₃ + 3e₂`, `T⁻¹AT = [1 0 2; 4 6 5; 0 0 3]`
(`A₁₂ = (2, 5) ≠ 0`), and `span{e₂}` is not invariant. `A - 3I = [-2 2 0; 0 0 0; 4 5 3]`, its
null space is the line through `v = (1, 1, -3)`, `Av = 3v`, `v ∉ M`, `ℝ³ = M ⊕ span{v}`, and for
`T' = [e₁ e₃ v]`, `T'⁻¹AT' = [1 0 0; 4 6 0; 0 0 3]`. The eigenvalues `{1, 6}` of `A₁₁` and `{3}` of
`A₂₂` together give those of `A`. -/
theorem invcomplement_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 0; 0, 3, 0; 4, 5, 6]
    let e₁ : Fin 3 → ℝ := Pi.single 0 1
    let e₂ : Fin 3 → ℝ := Pi.single 1 1
    let e₃ : Fin 3 → ℝ := Pi.single 2 1
    let M : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₁, e₃}
    let T : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
    let v : Fin 3 → ℝ := ![1, 1, -3]
    let T' : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 0, 1; 0, 1, -3]
    A *ᵥ e₁ = e₁ + (4 : ℝ) • e₃ ∧ A *ᵥ e₃ = (6 : ℝ) • e₃ ∧
    A *ᵥ e₂ = (2 : ℝ) • e₁ + (5 : ℝ) • e₃ + (3 : ℝ) • e₂ ∧
    T = Matrix.of (fun r j => ![e₁, e₃, e₂] j r) ∧ IsUnit T.det ∧
    T⁻¹ * A * T = !![1, 0, 2; 4, 6, 5; 0, 0, 3] ∧ ![(2 : ℝ), 5] ≠ 0 ∧
    A *ᵥ e₂ ∉ Submodule.span ℝ {e₂} ∧ ¬ IsInvariant A.mulVecLin (Submodule.span ℝ {e₂}) ∧
    A - (3 : ℝ) • 1 = !![-2, 2, 0; 0, 0, 0; 4, 5, 3] ∧
    LinearMap.ker (A - (3 : ℝ) • 1).mulVecLin = Submodule.span ℝ {v} ∧ A *ᵥ v = (3 : ℝ) • v ∧
    v 1 ≠ 0 ∧ v ∉ M ∧ IsCompl M (Submodule.span ℝ {v}) ∧
    T' = Matrix.of (fun r j => ![e₁, e₃, v] j r) ∧ IsUnit T'.det ∧
    T'⁻¹ * A * T' = !![1, 0, 0; 4, 6, 0; 0, 0, 3] ∧
    spectrum ℂ (toℂ !![(1 : ℝ), 0; 4, 6]) = {1, 6} ∧ spectrum ℂ (toℂ !![(3 : ℝ)]) = {3} ∧
    spectrum ℂ (toℂ A) = {1, 6} ∪ {3} := by
  intro A e₁ e₂ e₃ M T v T'
  have hAe₂ : A *ᵥ e₂ = ![2, 3, 5] := by
    ext i; fin_cases i <;> simp [A, e₂, mulVec, dotProduct, Fin.sum_univ_three]
  have hM1 : ∀ x ∈ M, x 1 = 0 := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    simp [e₁, e₃]
  have hAe₂n : A *ᵥ e₂ ∉ Submodule.span ℝ {e₂} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have := congrFun ha 0
    rw [hAe₂] at this
    simp [e₂] at this
  have hTinv : T⁻¹ = T := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_three]
  have hT'inv : T'⁻¹ = !![1, -1, 0; 0, 3, 1; 0, 1, 0] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [T', Matrix.mul_apply, Fin.sum_univ_three]
  have hm3 : A - (3 : ℝ) • 1 = !![-2, 2, 0; 0, 0, 0; 4, 5, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hvM : v ∉ M := fun h => by have := hM1 v h; simp [v] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hAe₂n, ?_, hm3, ?_, ?_, by simp [v], hvM, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [A, e₁, e₃, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [A, e₃, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hAe₂]; ext i; fin_cases i <;> simp [e₁, e₂, e₃]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T, e₁, e₂, e₃]
  · rw [isUnit_iff_ne_zero, det_fin_three]; simp [T]
  · rw [hTinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, T, Matrix.mul_apply, Fin.sum_univ_three]
  · intro h; have := congrFun h 0; simp at this
  · intro h
    exact hAe₂n (h e₂ (Submodule.mem_span_singleton_self e₂))
  · ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, hm3, Submodule.mem_span_singleton]
    constructor
    · intro h
      have e0 := congrFun h 0
      have e2 := congrFun h 2
      simp [mulVec, dotProduct, Fin.sum_univ_three] at e0 e2
      refine ⟨ξ 0, ?_⟩
      ext i; fin_cases i
      · simp [v]
      · simp [v]; linear_combination (-1 / 2 : ℝ) * e0
      · simp [v]; linear_combination (5 / 6 : ℝ) * e0 - (1 / 3 : ℝ) * e2
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_three]
      ring
  · ext i; fin_cases i <;> simp [A, v, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro x hx
      obtain ⟨hxM, hxv⟩ := Submodule.mem_inf.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have := hM1 _ hxM
      simp [v] at this
      simp [this]
    · rw [eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(x 0 - x 1) • e₁ + (x 2 + 3 * x 1) • e₃,
        Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩, x 1 • v,
        Submodule.mem_span_singleton.mpr ⟨_, rfl⟩, ?_⟩
      ext i; fin_cases i <;> simp [e₁, e₃, v]
      ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T', e₁, e₃, v]
  · rw [isUnit_iff_ne_zero, det_fin_three]; simp [T']
  · rw [hT'inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, T', Matrix.mul_apply, Fin.sum_univ_three] <;>
      norm_num
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ !![(1 : ℝ), 0; 4, 6] =
        !![μ - 1, 0; -4, μ - 6] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]
    rw [this, det_fin_two_of]
    simp [sub_eq_zero]
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    rw [det_unique]
    simp [toℂ, sub_eq_zero]
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A =
        !![μ - 1, -2, 0; 0, μ - 3, 0; -4, -5, μ - 6] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, toℂ]
    have hd : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A).det = (μ - 1) * (μ - 6) * (μ - 3) := by
      rw [this, det_fin_three]; simp; ring
    rw [hd]
    simp [sub_eq_zero, or_assoc]
    tauto

/-! ### 4.2 Eigenvalues and eigenvectors -/

/-- `l04:def:eig` `λ ∈ σ(A)` iff `Ax = λx` for some `x ≠ 0`, and the eigenspace
`E_λ = 𝒩(A - λI)` is `{x | Ax = λx}`.
DECISION: `A ∈ ℂ^{n×n}` (a real `A` enters as `toℂ A`, approved `conv-eigenvalues`); `σ(A)` is
Mathlib's `spectrum ℂ A`, so the first claim is the bridge to the book's definition. -/
theorem eigenvalue_spec (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (μ ∈ spectrum ℂ A ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ A *ᵥ x = μ • x) ∧
    ((LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin : Set (Fin n → ℂ)) =
      {x | A *ᵥ x = μ • x}) :=
  LinearSystems.eigenvalue_spec A μ

/-- `l04:pro:charpoly` `λ` is an eigenvalue iff `χ_A(λ) = det(λI - A) = 0`; `χ_A` is a monic
polynomial of degree `n` (Mathlib `charpoly`, evaluating to `det(λI - A)`), with real
coefficients when `A` is real.
DECISION: "real coefficients" is `χ_{toℂ A'} = χ_{A'}` mapped from `ℝ[X]` to `ℂ[X]`. -/
theorem charpoly_spec (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ μ : ℂ, (∃ x : Fin n → ℂ, x ≠ 0 ∧ A *ᵥ x = μ • x) ↔
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0) ∧
    (∀ μ : ℂ, A.charpoly.eval μ = (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det) ∧
    A.charpoly.Monic ∧ A.charpoly.natDegree = n ∧
    ∀ A' : Matrix (Fin n) (Fin n) ℝ, A = toℂ A' →
      A.charpoly = A'.charpoly.map (algebraMap ℝ ℂ) :=
  LinearSystems.charpoly_spec A

/-- Helper (no book label, l04:ex:quick): a characteristic polynomial computed from
`det(μI - A)` over an infinite field. -/
lemma ch04c_charpoly_of_det {K : Type*} [Field K] [Infinite K] (A : Matrix (Fin n) (Fin n) K)
    (p : Polynomial K) (h : ∀ μ : K, (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det = p.eval μ) :
    A.charpoly = p :=
  Polynomial.funext fun μ => by
    rw [eval_charpoly, ← h, smul_one_eq_diagonal, scalar_apply]

/-- Helper (no book label, l04:ex:quick): membership in the line spanned by `(a, b) ≠ 0`. -/
lemma ch04c_mem_span_fin_two {K : Type*} [Field K] (a b : K) (hab : a ≠ 0 ∨ b ≠ 0)
    (ξ : Fin 2 → K) : ξ ∈ Submodule.span K {![a, b]} ↔ b * ξ 0 = a * ξ 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  · intro h
    rcases hab with ha | hb
    · refine ⟨ξ 0 / a, ?_⟩
      ext i; fin_cases i
      · simp [ha]
      · simp only [Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          smul_eq_mul]
        field_simp
        linear_combination h
    · refine ⟨ξ 1 / b, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        field_simp
        linear_combination -h
      · simp [hb]

/-- `l04:ex:quick` For `A = [3 -2; -1 4]`: `χ_A(λ) = det[λ-3 2; 1 λ-4] = (λ-3)(λ-4) - 2 =
λ² - 7λ + 10 = (λ-2)(λ-5)`, so `σ(A) = {2, 5}`; `(A - 2I)ξ = 0 ⇔ ξ₁ = 2ξ₂`,
`E₂ = span{(2, 1)}`; `(A - 5I)ξ = 0 ⇔ ξ₁ = -ξ₂`, `E₅ = span{(1, -1)}`; check
`A(2,1) = (4,2) = 2(2,1)`, `A(1,-1) = (5,-5) = 5(1,-1)`.
DECISION: eigenspaces over `ℂ` (as in `l04:def:eig`), on `toℂ A`. -/
theorem quick_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, -2; -1, 4]
    (∀ μ : ℂ, μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A = !![μ - 3, 2; 1, μ - 4]) ∧
    (∀ μ : ℂ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A).det = (μ - 3) * (μ - 4) - 2) ∧
    (∀ μ : ℂ, (μ - 3) * (μ - 4) - 2 = μ ^ 2 - 7 * μ + 10) ∧
    (∀ μ : ℂ, μ ^ 2 - 7 * μ + 10 = (μ - 2) * (μ - 5)) ∧
    (toℂ A).charpoly = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5) ∧
      spectrum ℂ (toℂ A) = {2, 5} ∧
    toℂ A - (2 : ℂ) • 1 = !![1, -2; -1, 2] ∧
    (∀ ξ : Fin 2 → ℂ, (toℂ A - (2 : ℂ) • 1) *ᵥ ξ = 0 ↔ ξ 0 = 2 * ξ 1) ∧
    LinearMap.ker (toℂ A - (2 : ℂ) • 1).mulVecLin = Submodule.span ℂ {![2, 1]} ∧
    toℂ A - (5 : ℂ) • 1 = !![-2, -2; -1, -1] ∧
    (∀ ξ : Fin 2 → ℂ, (toℂ A - (5 : ℂ) • 1) *ᵥ ξ = 0 ↔ ξ 0 = -ξ 1) ∧
    LinearMap.ker (toℂ A - (5 : ℂ) • 1).mulVecLin = Submodule.span ℂ {![1, -1]} ∧
    A *ᵥ ![2, 1] = ![4, 2] ∧ ![(4 : ℝ), 2] = (2 : ℝ) • ![2, 1] ∧
    A *ᵥ ![1, -1] = ![5, -5] ∧ ![(5 : ℝ), -5] = (5 : ℝ) • ![1, -1] := by
  intro A
  have h1 : ∀ μ : ℂ, μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A = !![μ - 3, 2; 1, μ - 4] := by
    intro μ; ext i j; fin_cases i <;> fin_cases j <;> simp [A, toℂ]
  have h2 : ∀ μ : ℂ,
      (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A).det = (μ - 3) * (μ - 4) - 2 := by
    intro μ; rw [h1, det_fin_two_of]; ring
  have hc : (toℂ A).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 5) :=
    ch04c_charpoly_of_det _ _ fun μ => by rw [h2]; simp; ring
  have hm2 : toℂ A - (2 : ℂ) • 1 = !![1, -2; -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, toℂ]
  have hm5 : toℂ A - (5 : ℂ) • 1 = !![-2, -2; -1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, toℂ]
  have hk2 : ∀ ξ : Fin 2 → ℂ, (toℂ A - (2 : ℂ) • 1) *ᵥ ξ = 0 ↔ ξ 0 = 2 * ξ 1 := by
    intro ξ
    rw [hm2, funext_iff, Fin.forall_fin_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Pi.zero_apply]
    constructor
    · rintro ⟨h, -⟩; linear_combination h
    · intro h; exact ⟨by linear_combination h, by linear_combination -h⟩
  have hk5 : ∀ ξ : Fin 2 → ℂ, (toℂ A - (5 : ℂ) • 1) *ᵥ ξ = 0 ↔ ξ 0 = -ξ 1 := by
    intro ξ
    rw [hm5, funext_iff, Fin.forall_fin_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Pi.zero_apply]
    constructor
    · rintro ⟨-, h⟩; linear_combination -h
    · intro h; exact ⟨by linear_combination (-2 : ℂ) * h, by linear_combination -h⟩
  refine ⟨h1, h2, fun μ => by ring, fun μ => by ring, hc, ?_, hm2, hk2, ?_, hm5, hk5, ?_,
    ?_, ?_, ?_, ?_⟩
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    rw [h2, show (μ - 3) * (μ - 4) - 2 = (μ - 2) * (μ - 5) by ring]
    simp [sub_eq_zero]
  · ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, hk2, ch04c_mem_span_fin_two _ _ (by norm_num)]
    constructor <;> intro h <;> linear_combination h
  · ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, hk5, ch04c_mem_span_fin_two _ _ (by norm_num)]
    constructor <;> intro h <;> linear_combination -h
  all_goals ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]

/-- `l04:ex:rotation` `R = [0 -1; 1 0]` has `χ_R = λ² + 1`, eigenvalues `±i`, no real eigenvector
and no invariant line; over `ℂ`, `𝒩(R - iI) = span{(1, -i)}`, and the conjugate `(1, i)` is an
eigenvector for `-i`. The rotation by `θ` has eigenvalues `e^{±iθ}`. `Rᵀ = [0 1; -1 0]` has the
same eigenvalues with the eigenvectors exchanged.
DECISION: "the rotation by `θ`" is `[cos θ  -sin θ; sin θ  cos θ]`. -/
theorem rotation_example :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    R.charpoly = Polynomial.X ^ 2 + 1 ∧ spectrum ℂ (toℂ R) = {Complex.I, -Complex.I} ∧
    (∀ (c : ℝ) (x : Fin 2 → ℝ), R *ᵥ x = c • x → x = 0) ∧
    (∀ x : Fin 2 → ℝ, x ≠ 0 → ¬ IsInvariant R.mulVecLin (Submodule.span ℝ {x})) ∧
    LinearMap.ker (toℂ R - Complex.I • 1).mulVecLin = Submodule.span ℂ {![1, -Complex.I]} ∧
    toℂ R *ᵥ ![1, -Complex.I] = Complex.I • ![1, -Complex.I] ∧
    (fun i => star (![1, -Complex.I] i)) = ![1, Complex.I] ∧
    toℂ R *ᵥ ![1, Complex.I] = (-Complex.I) • ![1, Complex.I] ∧
    (∀ θ : ℝ, spectrum ℂ (toℂ !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) =
      {Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))}) ∧
    Rᵀ = !![0, 1; -1, 0] ∧ spectrum ℂ (toℂ Rᵀ) = spectrum ℂ (toℂ R) ∧
    toℂ Rᵀ *ᵥ ![1, Complex.I] = Complex.I • ![1, Complex.I] ∧
    toℂ Rᵀ *ᵥ ![1, -Complex.I] = (-Complex.I) • ![1, -Complex.I] := by
  intro R
  have heig : ∀ (c : ℝ) (x : Fin 2 → ℝ), R *ᵥ x = c • x → x = 0 := by
    intro c x h
    have h0 : -x 1 = c * x 0 := by
      simpa [R, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    have h1 : x 0 = c * x 1 := by
      simpa [R, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    have hx0 : x 0 * (1 + c ^ 2) = 0 := by linear_combination h1 - c * h0
    have hx0' : x 0 = 0 := by
      rcases mul_eq_zero.mp hx0 with h | h
      · exact h
      · nlinarith [sq_nonneg c]
    ext i; fin_cases i
    · exact hx0'
    · simp only [Fin.mk_one, Pi.zero_apply]; linear_combination -h0 - c * hx0'
  refine ⟨?_, ?_, heig, ?_, ?_, ?_, ?_, ?_, ?_, ?_, spectrum_toℂ_transpose R, ?_, ?_⟩
  · refine ch04c_charpoly_of_det _ _ fun μ => ?_
    rw [det_fin_two]; simp [R]; ring
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have hm : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ R = !![μ, 1; -1, μ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, toℂ]
    rw [hm, det_fin_two_of, show μ * μ - 1 * -1 = (μ - Complex.I) * (μ - -Complex.I) by
      ring_nf; rw [Complex.I_sq]; ring, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp
  · intro x hx h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h x (Submodule.mem_span_singleton_self x))
    exact hx (heig a x (by rw [← mulVecLin_apply, ← ha]))
  · ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, ch04c_mem_span_fin_two _ _ (by norm_num),
      funext_iff, Fin.forall_fin_two]
    have hm : toℂ R - Complex.I • 1 = !![-Complex.I, -1; 1, -Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, toℂ]
    rw [hm]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Pi.zero_apply]
    constructor
    · rintro ⟨h, -⟩; linear_combination h
    · intro h; constructor
      · linear_combination h
      · linear_combination Complex.I * h + ξ 0 * Complex.I_sq
  · ext i; fin_cases i <;> simp [R, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [R, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · intro θ
    refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have hm : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        toℂ !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] =
        !![μ - Complex.cos θ, Complex.sin θ; -Complex.sin θ, μ - Complex.cos θ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]
    rw [hm, det_fin_two_of]
    have e1 : Complex.exp (θ * Complex.I) = Complex.cos θ + Complex.sin θ * Complex.I :=
      Complex.exp_mul_I _
    have e2 : Complex.exp (-(θ * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [e1, e2, Set.mem_insert_iff, Set.mem_singleton_iff, ← sub_eq_zero (a := μ),
      ← sub_eq_zero (a := μ), ← mul_eq_zero]
    constructor <;> intro h
    · linear_combination h - Complex.sin θ ^ 2 * Complex.I_sq
    · linear_combination h + Complex.sin θ ^ 2 * Complex.I_sq
  · ext i j; fin_cases i <;> fin_cases j <;> simp [R]
  · ext i; fin_cases i <;> simp [R, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [R, toℂ, mulVec, dotProduct, Fin.sum_univ_two]

/-- `l04:lem:triangular` If `T` is upper or lower triangular, `χ_T = ∏ᵢ (λ - tᵢᵢ)`, so the
eigenvalues are the diagonal entries, with repetition (`λ` has algebraic multiplicity
`#{i | tᵢᵢ = λ}`), and `T` is invertible iff every `tᵢᵢ ≠ 0`. -/
theorem triangular_eigenvalues (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : (∀ i j, j < i → T i j = 0) ∨ (∀ i j, i < j → T i j = 0)) :
    T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (T i i)) ∧
      spectrum ℂ T = Set.range (fun i => T i i) ∧
    (∀ μ : ℂ, algMult T μ = (Finset.univ.filter fun i => T i i = μ).card) ∧
    (IsUnit T.det ↔ ∀ i, T i i ≠ 0) :=
  LinearSystems.triangular_eigenvalues T hT

/-- `l04:lem:triangular` (part: block triangular) For `[A₁₁ A₁₂; 0 A₂₂]` with square diagonal
blocks, `χ = χ_{A₁₁} χ_{A₂₂}`, and its eigenvalues are those of `A₁₁` and `A₂₂`. -/
theorem block_triangular_charpoly {k l : ℕ} (A₁₁ : Matrix (Fin k) (Fin k) ℂ)
    (A₁₂ : Matrix (Fin k) (Fin l) ℂ) (A₂₂ : Matrix (Fin l) (Fin l) ℂ) :
    (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂).charpoly = A₁₁.charpoly * A₂₂.charpoly ∧
    spectrum ℂ (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) = spectrum ℂ A₁₁ ∪ spectrum ℂ A₂₂ :=
  LinearSystems.block_triangular_charpoly A₁₁ A₁₂ A₂₂

/-- `l04:thm:distinct` For distinct eigenvalues `λ₁, …, λ_k` and `xᵢ ∈ E_{λᵢ}`,
`x₁ + ⋯ + x_k = 0` forces every `xᵢ = 0`; eigenvectors for distinct eigenvalues are linearly
independent. -/
theorem distinct_eigenvalues (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (lam : Fin k → ℂ)
    (hlam : Function.Injective lam) (hσ : ∀ i, lam i ∈ spectrum ℂ A) :
    (∀ x : Fin k → Fin n → ℂ,
      (∀ i, x i ∈ LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) →
      ∑ i, x i = 0 → ∀ i, x i = 0) ∧
    ∀ x : Fin k → Fin n → ℂ, (∀ i, x i ≠ 0 ∧ A *ᵥ x i = lam i • x i) →
      LinearIndependent ℂ x :=
  LinearSystems.distinct_eigenvalues A lam hlam hσ

/-- `l04:cor:eigbasis` If `A` has `n` distinct eigenvalues, any choice of one eigenvector per
eigenvalue is a basis of `ℂⁿ`. -/
theorem eigenbasis_of_distinct (A : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hσ : ∀ i, lam i ∈ spectrum ℂ A) (x : Fin n → Fin n → ℂ)
    (hx : ∀ i, x i ≠ 0 ∧ A *ᵥ x i = lam i • x i) :
    LinearIndependent ℂ x ∧ Submodule.span ℂ (Set.range x) = ⊤ :=
  LinearSystems.eigenbasis_of_distinct A lam hlam hσ x hx

/-- `l04:thm:diag` If `x₁, …, xₙ` are linearly independent eigenvectors with eigenvalues
`λ₁, …, λₙ` and `M = [x₁ ⋯ xₙ]`, then `M` is invertible, `A = MΛM⁻¹` and `M⁻¹AM = Λ =
diag(λ₁, …, λₙ)`. Conversely, if `A = MΛM⁻¹` with `M` invertible and `Λ` diagonal, the columns of
`M` are `n` linearly independent eigenvectors with the diagonal entries of `Λ` as eigenvalues. -/
theorem diagonalization (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ (x : Fin n → Fin n → ℂ) (lam : Fin n → ℂ), LinearIndependent ℂ x →
      (∀ i, A *ᵥ x i = lam i • x i) →
      IsUnit (Matrix.of fun r j => x j r).det ∧
      A = (Matrix.of fun r j => x j r) * diagonal lam * (Matrix.of fun r j => x j r)⁻¹ ∧
      (Matrix.of fun r j => x j r)⁻¹ * A * (Matrix.of fun r j => x j r) = diagonal lam) ∧
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), IsUnit M.det →
      A = M * diagonal d * M⁻¹ →
      LinearIndependent ℂ (fun j r => M r j) ∧
      ∀ j, (fun r => M r j) ≠ 0 ∧ A *ᵥ (fun r => M r j) = d j • (fun r => M r j) :=
  LinearSystems.diagonalization A

/-- `l04:ex:diag2` For `A = [3 -2; -1 4]`, `M = [2 1; 1 -1]`: `det M = -3`,
`M⁻¹ = (1/(-3))[-1 -1; -1 2] = [1/3 1/3; 1/3 -2/3]`, `AM = [4 5; 2 -5]`, `M⁻¹AM = diag(2, 5) = Λ`,
`A^k = MΛ^kM⁻¹` with `Λ^k = diag(2^k, 5^k)`, and
`A^k = (1/3)[2·2^k + 5^k, 2·2^k - 2·5^k; 2^k - 5^k, 2^k + 2·5^k]`, which is `A` for `k = 1` and `I`
for `k = 0`. -/
theorem diag2_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, -2; -1, 4]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, -1]
    M.det = -3 ∧ M⁻¹ = (1 / (-3 : ℝ)) • !![-1, -1; -1, 2] ∧
    M⁻¹ = !![1 / 3, 1 / 3; 1 / 3, -2 / 3] ∧ A * M = !![4, 5; 2, -5] ∧
    M⁻¹ * A * M = diagonal ![2, 5] ∧
    (∀ k : ℕ, A ^ k = M * (diagonal ![(2 : ℝ), 5]) ^ k * M⁻¹) ∧
    (∀ k : ℕ, (diagonal ![(2 : ℝ), 5]) ^ k = diagonal ![2 ^ k, 5 ^ k]) ∧
    (∀ k : ℕ, A ^ k = (1 / 3 : ℝ) •
      !![2 * 2 ^ k + 5 ^ k, 2 * 2 ^ k - 2 * 5 ^ k; 2 ^ k - 5 ^ k, 2 ^ k + 2 * 5 ^ k]) ∧
    (1 / 3 : ℝ) • !![2 * 2 ^ 1 + 5 ^ 1, 2 * 2 ^ 1 - 2 * 5 ^ 1; 2 ^ 1 - 5 ^ 1, 2 ^ 1 + 2 * 5 ^ 1]
      = A ∧
    (1 / 3 : ℝ) • !![2 * 2 ^ 0 + 5 ^ 0, 2 * 2 ^ 0 - 2 * 5 ^ 0; 2 ^ 0 - 5 ^ 0, 2 ^ 0 + 2 * 5 ^ 0]
      = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro A M
  have hdet : M.det = -3 := by rw [det_fin_two_of]; norm_num
  have hinv : M⁻¹ = !![1 / 3, 1 / 3; 1 / 3, -2 / 3] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hD : M⁻¹ * A * M = diagonal ![2, 5] := by
    rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, M, Matrix.mul_apply, Fin.sum_univ_two]
  have hMM : M⁻¹ * M = 1 := nonsing_inv_mul M (by rw [hdet]; norm_num)
  have hAeq : A = M * diagonal ![(2 : ℝ), 5] * M⁻¹ := by
    rw [← hD, ← mul_assoc, ← mul_assoc, mul_nonsing_inv M (by rw [hdet]; norm_num), one_mul,
      mul_assoc, mul_nonsing_inv M (by rw [hdet]; norm_num), mul_one]
  have hpow : ∀ k : ℕ, A ^ k = M * (diagonal ![(2 : ℝ), 5]) ^ k * M⁻¹ := by
    intro k
    induction k with
    | zero => simp [mul_nonsing_inv M (by rw [hdet]; norm_num : IsUnit M.det)]
    | succ k ih =>
      rw [pow_succ, ih, hAeq, pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc M⁻¹ M, hMM, one_mul]
  have hdp : ∀ k : ℕ, (diagonal ![(2 : ℝ), 5]) ^ k = diagonal ![2 ^ k, 5 ^ k] := by
    intro k
    rw [diagonal_pow]
    congr 1
    ext i; fin_cases i <;> simp
  refine ⟨hdet, ?_, hinv, ?_, hD, hpow, hdp, ?_, ?_, ?_⟩
  · rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, M, Matrix.mul_apply, Fin.sum_univ_two]
  · intro k
    rw [hpow, hdp, hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `l04:ex:identity` `I ∈ ℝ^{n×n}` has the single eigenvalue `1`, repeated `n` times
(`χ_I = (λ - 1)ⁿ`), every nonzero vector is an eigenvector, `E₁ = ℝⁿ`, and `I = MIM⁻¹` for
every invertible `M`.
DECISION: `n ≥ 1` (for `n = 0` the spectrum is empty), implied by the text. -/
theorem identity_example (hn : 0 < n) :
    spectrum ℂ (toℂ (1 : Matrix (Fin n) (Fin n) ℝ)) = {1} ∧
    (1 : Matrix (Fin n) (Fin n) ℝ).charpoly = (Polynomial.X - Polynomial.C 1) ^ n ∧
    (∀ x : Fin n → ℝ, x ≠ 0 → (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = (1 : ℝ) • x) ∧
    LinearMap.ker ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 : ℝ) • 1).mulVecLin = ⊤ ∧
    ∀ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M.det →
      (1 : Matrix (Fin n) (Fin n) ℝ) = M * 1 * M⁻¹ := by
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨?_, ?_, fun x _ => by simp, by simp, fun M hM => by rw [mul_one, mul_nonsing_inv M hM]⟩
  · rw [toℂ_one]; exact spectrum.one_eq
  · rw [charpoly_one, Fintype.card_fin, map_one]

/-! ### 4.3 Multiplicities -/

/-- `l04:def:mult` The algebraic multiplicity `mᵢ` is the multiplicity of `λᵢ` as a root of
`χ_A`; the geometric multiplicity is `rᵢ = dim E_{λᵢ} = dim 𝒩(A - λᵢI)`.
DECISION: definitions `algMult`, `geoMult` (any field; used on complex matrices). -/
theorem mult_spec (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    algMult A μ = A.charpoly.rootMultiplicity μ ∧
    geoMult A μ =
      Module.finrank ℂ (LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) :=
  LinearSystems.mult_spec A μ

/-- Helper (no book label, l04:ex:twocases): the characteristic polynomial of `toℂ A`. -/
lemma ch04c_charpoly_toℂ (A : Matrix (Fin n) (Fin n) ℝ) :
    (toℂ A).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
  charpoly_map A (algebraMap ℝ ℂ)

/-- Helper (no book label, l04:ex:schur): a matrix with a single eigenvalue `μ` that is not
`μI` is not diagonalizable. -/
lemma ch04c_not_diag (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hσ : spectrum ℂ A = {μ})
    (hA : A ≠ μ • 1) : ¬ IsDiagonalizable A := by
  rintro ⟨M, d, hM, hMd⟩
  have hc := (LinearSystems.diagonalization A).2 M d hM hMd
  have hd : ∀ j, d j = μ := by
    intro j
    have : d j ∈ spectrum ℂ A := (LinearSystems.eigenvalue_spec A (d j)).1.2 ⟨_, hc.2 j⟩
    rw [hσ] at this
    exact this
  have hD : diagonal d = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [show d = fun _ => μ from funext hd, smul_one_eq_diagonal]
  apply hA
  rw [hMd, hD, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_nonsing_inv _ hM]

/-- Helper (no book label, l04:ex:twocases): a non-diagonalizable matrix has no basis of
eigenvectors. -/
lemma ch04c_not_eigenbasis (A : Matrix (Fin n) (Fin n) ℂ) (h : ¬ IsDiagonalizable A) :
    ¬ (∃ x : Fin n → Fin n → ℂ, LinearIndependent ℂ x ∧ ∀ i, ∃ μ : ℂ, A *ᵥ x i = μ • x i) := by
  rintro ⟨x, hx, hμ⟩
  choose μ hμ using hμ
  have := (LinearSystems.diagonalization A).1 x μ hx hμ
  exact h ⟨_, μ, this.1, this.2.1⟩

/-- `l04:ex:twocases` `A₁ = 2I` and `A₂ = [2 1; 0 2]` have `χ = (λ - 2)²`, the single eigenvalue
`2` with `m = 2`; `A₁ - 2I = 0`, `𝒩 = ℝ²`, `r = 2`; `A₂ - 2I = [0 1; 0 0]`, `𝒩 = span{e₁}`,
`r = 1`; `A₂` has no basis of eigenvectors and is not diagonalizable.
DECISION: multiplicities and diagonalizability over `ℂ` (on `toℂ`), null spaces as in the book
over `ℝ`. -/
theorem twocases_example :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 2]
    A₁.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 ∧
      A₂.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 ∧
    spectrum ℂ (toℂ A₁) = {2} ∧ spectrum ℂ (toℂ A₂) = {2} ∧
    algMult (toℂ A₁) 2 = 2 ∧ algMult (toℂ A₂) 2 = 2 ∧
    A₁ - (2 : ℝ) • 1 = 0 ∧ LinearMap.ker (A₁ - (2 : ℝ) • 1).mulVecLin = ⊤ ∧
    geoMult (toℂ A₁) 2 = 2 ∧
    A₂ - (2 : ℝ) • 1 = !![0, 1; 0, 0] ∧
    LinearMap.ker (A₂ - (2 : ℝ) • 1).mulVecLin = Submodule.span ℝ {Pi.single 0 1} ∧
    geoMult (toℂ A₂) 2 = 1 ∧
    ¬ (∃ x : Fin 2 → Fin 2 → ℂ, LinearIndependent ℂ x ∧
        ∀ i, ∃ μ : ℂ, toℂ A₂ *ᵥ x i = μ • x i) ∧
    ¬ IsDiagonalizable (toℂ A₂) := by
  intro A₁ A₂
  have hc1 : A₁.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 := by
    refine ch04c_charpoly_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₁ = !![μ - 2, 0; 0, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
    rw [this, det_fin_two_of]; simp; ring
  have hc2 : A₂.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 := by
    refine ch04c_charpoly_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A₂ = !![μ - 2, -1; 0, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
    rw [this, det_fin_two_of]; simp; ring
  have hs1 : spectrum ℂ (toℂ A₁) = {2} := by
    refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A₁ = !![μ - 2, 0; 0, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, toℂ]
    rw [this, det_fin_two_of, Set.mem_singleton_iff, ← sub_eq_zero (a := μ)]
    simp
  have hs2 : spectrum ℂ (toℂ A₂) = {2} := by
    refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A₂ = !![μ - 2, -1; 0, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, toℂ]
    rw [this, det_fin_two_of, Set.mem_singleton_iff, ← sub_eq_zero (a := μ)]
    simp
  have hz1 : A₁ - (2 : ℝ) • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁]
  have hz2 : A₂ - (2 : ℝ) • 1 = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₂]
  have hnd : ¬ IsDiagonalizable (toℂ A₂) := by
    refine ch04c_not_diag _ 2 hs2 fun h => ?_
    have := congrFun (congrFun h 0) 1
    simp [A₂, toℂ] at this
  refine ⟨hc1, hc2, hs1, hs2, ?_, ?_, hz1, by rw [hz1]; simp, ?_, hz2, ?_, ?_,
    ch04c_not_eigenbasis _ hnd, hnd⟩
  · rw [algMult, ch04c_charpoly_toℂ, hc1]
    simp [Polynomial.rootMultiplicity_X_sub_C_pow]
  · rw [algMult, ch04c_charpoly_toℂ, hc2]
    simp [Polynomial.rootMultiplicity_X_sub_C_pow]
  · have : toℂ A₁ - (2 : ℂ) • 1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₁, toℂ]
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ).mulVecLin = 0 := LinearMap.ext fun x => by simp
    rw [geoMult, this, h0, LinearMap.ker_zero, finrank_top]
    simp
  · rw [show (Pi.single 0 1 : Fin 2 → ℝ) = ![1, 0] by ext i; fin_cases i <;> simp]
    ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, hz2, ch04c_mem_span_fin_two _ _ (by norm_num),
      funext_iff, Fin.forall_fin_two]
    simp [mulVec, dotProduct, Fin.sum_univ_two, eq_comm]
  · have hm : toℂ A₂ - (2 : ℂ) • 1 = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₂, toℂ]
    have : LinearMap.ker (toℂ A₂ - (2 : ℂ) • 1).mulVecLin = Submodule.span ℂ {![1, 0]} := by
      ext ξ
      rw [LinearMap.mem_ker, mulVecLin_apply, hm, ch04c_mem_span_fin_two _ _ (by norm_num),
        funext_iff, Fin.forall_fin_two]
      simp [mulVec, dotProduct, Fin.sum_univ_two, eq_comm]
    rw [geoMult, this, finrank_span_singleton (by simp)]

/-- `l04:thm:multbound` For every eigenvalue, `1 ≤ rᵢ ≤ mᵢ`. -/
theorem mult_bound (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ μ ∈ spectrum ℂ A, 1 ≤ geoMult A μ ∧ geoMult A μ ≤ algMult A μ :=
  LinearSystems.mult_bound A

/-- `l04:thm:diagcrit` `A` is diagonalizable iff `rᵢ = mᵢ` for every eigenvalue, iff the
geometric multiplicities add up to `n`.
DECISION: diagonalizable = `IsDiagonalizable` (`A = MΛM⁻¹`, book prose after
`l04:thm:diag`); the distinct eigenvalues are an injective `lam : Fin s → ℂ` with range
`σ(A)`. -/
theorem diagonalizable_iff (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    (IsDiagonalizable A ↔ ∀ i, geoMult A (lam i) = algMult A (lam i)) ∧
    (IsDiagonalizable A ↔ ∑ i, geoMult A (lam i) = n) :=
  LinearSystems.diagonalizable_iff A lam hlam hσ

/-! ### 4.4 Schur triangularization -/

/-- `l04:thm:schur` If `λ₁, …, λₙ` are the eigenvalues of `A`, with repetition, in any order,
there is a unitary `U` (`UᴴU = I`) with `UᴴAU` upper triangular with diagonal `λ₁, …, λₙ` in that
order.
DECISION: "the eigenvalues listed with repetition" is `χ_A = ∏ᵢ (X - λᵢ)`. -/
theorem schur (A : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧
      (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i :=
  LinearSystems.schur A lam hlam

/-- `l04:thm:schur` (part: real) If `A` is real with all eigenvalues real, `U` can be chosen real
orthogonal (`UᵀU = I`).
DECISION: "all eigenvalues real, listed with repetition" is `χ_A = ∏ᵢ (X - λᵢ)` in `ℝ[X]`. -/
theorem schur_real (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧
      (∀ i j, j < i → (Uᵀ * A * U) i j = 0) ∧ ∀ i, (Uᵀ * A * U) i i = lam i :=
  LinearSystems.schur_real A lam hlam

/-- Helper (no book label, l04:ex:jordan3): the rank of a matrix whose column space is spanned
by `r` linearly independent vectors, each of which is attained. -/
lemma ch04c_rank_eq {K : Type*} [Field K] {m k r : ℕ} (A : Matrix (Fin m) (Fin k) K)
    (v : Fin r → Fin m → K) (hv : LinearIndependent K v)
    (hcol : ∀ j, ∃ c : Fin r → K, (fun i => A i j) = ∑ l, c l • v l)
    (hv' : ∀ l, ∃ x, A *ᵥ x = v l) : A.rank = r := by
  have hR : LinearMap.range A.mulVecLin = Submodule.span K (Set.range v) := by
    apply le_antisymm
    · rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := hcol j
      have : A.col j = ∑ l, c l • v l := by rw [← hc]; rfl
      rw [this]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      obtain ⟨x, hx⟩ := hv' l
      exact ⟨x, hx⟩
  rw [Matrix.rank, hR, finrank_span_eq_card hv, Fintype.card_fin]

/-- Helper (no book label, l04:ex:schur): `∑ᵢ∑ⱼ bᵢⱼ² = tr(BᵀB)`. -/
lemma ch04c_sum_sq_eq_trace {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ) :
    ∑ i, ∑ j, B i j ^ 2 = (Bᵀ * B).trace := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

/-- Helper (no book label, l04:ex:schur): the Frobenius norm is invariant under orthogonal
similarity. -/
lemma ch04c_frobNorm_conj {k : ℕ} (B V : Matrix (Fin k) (Fin k) ℝ) (hV : Vᵀ * V = 1) :
    frobNorm (Vᵀ * B * V) = frobNorm B := by
  have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  unfold frobNorm
  rw [ch04c_sum_sq_eq_trace, ch04c_sum_sq_eq_trace]
  congr 1
  have : (Vᵀ * B * V)ᵀ * (Vᵀ * B * V) = Vᵀ * (Bᵀ * B) * V := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᵀ, hVV, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]

/-- `l04:ex:schur` For `A = [1 1; -1 3]`: `χ_A(λ) = (λ-1)(λ-3) + 1 = (λ-2)²`, the only eigenvalue
is `2`, `A - 2I = [-1 1; -1 1]` has rank one, the eigenspace is `span{(1,1)}`, `A` is not
diagonalizable. `q₁ = (1,1)/√2`, `q₂ = (1,-1)/√2` are orthonormal, `U = [q₁ q₂]`,
`AU = (1/√2)[2 0; 2 -4]`, `UᵀAU = [2 -2; 0 2]`. `‖VᵀBV‖_F = ‖B‖_F` for orthogonal `V`,
`‖A‖_F² = 12 > 8 = 2² + 2²`, so no orthogonal `V` triangularizing `A` removes the off-diagonal
entry.
DECISION: "the `-2` cannot be removed by any orthogonal change of basis" is: every orthogonal `V`
with `(VᵀAV)₂₁ = 0` has `(VᵀAV)₁₂ ≠ 0`. -/
theorem schur_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 3]
    let q₁ : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, 1]
    let q₂ : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, -1]
    let U : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
    (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det = (μ - 1) * (μ - 3) + 1) ∧
    (∀ μ : ℝ, (μ - 1) * (μ - 3) + 1 = (μ - 2) ^ 2) ∧
    A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 2 ∧ spectrum ℂ (toℂ A) = {2} ∧
    A - (2 : ℝ) • 1 = !![-1, 1; -1, 1] ∧ (A - (2 : ℝ) • 1).rank = 1 ∧
    LinearMap.ker (toℂ A - (2 : ℂ) • 1).mulVecLin = Submodule.span ℂ {![1, 1]} ∧
    ¬ IsDiagonalizable (toℂ A) ∧
    A *ᵥ q₁ = (2 : ℝ) • q₁ ∧ q₁ ⬝ᵥ q₁ = 1 ∧ q₂ ⬝ᵥ q₂ = 1 ∧ q₁ ⬝ᵥ q₂ = 0 ∧
    U = Matrix.of (fun r j => ![q₁, q₂] j r) ∧ Uᵀ * U = 1 ∧
    A * U = (1 / Real.sqrt 2) • !![2, 0; 2, -4] ∧ Uᵀ * A * U = !![2, -2; 0, 2] ∧
    (∀ (k : ℕ) (B V : Matrix (Fin k) (Fin k) ℝ), Vᵀ * V = 1 →
      frobNorm (Vᵀ * B * V) = frobNorm B) ∧
    frobNorm A ^ 2 = 12 ∧ (12 : ℝ) > 8 ∧ (8 : ℝ) = 2 ^ 2 + 2 ^ 2 ∧
    ∀ V : Matrix (Fin 2) (Fin 2) ℝ, Vᵀ * V = 1 → (Vᵀ * A * V) 1 0 = 0 →
      (Vᵀ * A * V) 0 1 ≠ 0 := by
  intro A q₁ q₂ U
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  have hdet : ∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A).det = (μ - 1) * (μ - 3) + 1 := by
    intro μ
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A = !![μ - 1, -1; 1, μ - 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [this, det_fin_two_of]; ring
  have hs : spectrum ℂ (toℂ A) = {2} := by
    refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A = !![μ - 1, -1; 1, μ - 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, toℂ]
    rw [this, det_fin_two_of, Set.mem_singleton_iff, ← sub_eq_zero (a := μ),
      show (μ - 1) * (μ - 3) - -1 * 1 = (μ - 2) ^ 2 by ring]
    simp
  have hm : A - (2 : ℝ) • 1 = !![-1, 1; -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have hfro : frobNorm A ^ 2 = 12 := by
    rw [frobNorm, Real.sq_sqrt (by positivity)]
    simp [A, Fin.sum_univ_two]; norm_num
  refine ⟨hdet, fun μ => by ring, ?_, hs, hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun k B V hV => ch04c_frobNorm_conj B V hV, hfro, by norm_num, by norm_num, ?_⟩
  · exact ch04c_charpoly_of_det _ _ fun μ => by rw [hdet]; simp; ring
  · rw [hm]
    refine ch04c_rank_eq _ ![![1, 1]] (by simp) (fun j => ?_)
      (fun l => ⟨![0, 1], ?_⟩)
    · fin_cases j
      · exact ⟨![-1], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![1], by ext i; fin_cases i <;> simp⟩
    · fin_cases l; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · have hm' : toℂ A - (2 : ℂ) • 1 = !![-1, 1; -1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, toℂ]
    ext ξ
    rw [LinearMap.mem_ker, mulVecLin_apply, hm', ch04c_mem_span_fin_two _ _ (by norm_num),
      funext_iff, Fin.forall_fin_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Pi.zero_apply]
    constructor
    · rintro ⟨h, -⟩; linear_combination -h
    · intro h; constructor <;> linear_combination -h
  · refine ch04c_not_diag _ 2 hs fun h => ?_
    have := congrFun (congrFun h 0) 1
    simp [A, toℂ] at this
  · ext i; fin_cases i <;> simp [A, q₁, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [q₁, dotProduct, Fin.sum_univ_two]; field_simp; nlinarith [h2]
  · simp [q₂, dotProduct, Fin.sum_univ_two]; field_simp; nlinarith [h2]
  · simp [q₁, q₂, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U, q₁, q₂]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [h2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [h2]
  · intro V hV h10 h01
    set C := Vᵀ * A * V with hC
    have hVV : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    have htr : C.trace = 4 := by
      rw [hC, trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul, trace_fin_two]
      simp [A]; norm_num
    have hdC : C.det = 4 := by
      have hd : V.det * V.det = 1 := by
        have := congrArg det hV
        rwa [det_mul, det_transpose, det_one] at this
      have hAd : A.det = 4 := by rw [det_fin_two]; simp [A]; norm_num
      rw [hC, det_mul, det_mul, det_transpose]
      linear_combination 4 * hd + V.det * V.det * hAd
    have hfC : frobNorm C ^ 2 = 12 := by rw [hC, ch04c_frobNorm_conj A V hV, hfro]
    rw [frobNorm, Real.sq_sqrt (by positivity)] at hfC
    rw [trace_fin_two] at htr
    rw [det_fin_two] at hdC
    simp only [Fin.sum_univ_two] at hfC
    rw [h10, h01] at hfC hdC
    nlinarith

/-! ### 4.5 Generalized eigenvectors and the Jordan form -/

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
      ∀ i j : Fin k, (j : ℕ) = (i : ℕ) + 1 → A *ᵥ x j = μ • x j + x i) :=
  LinearSystems.geneig_spec A μ x y

/-- `l04:lem:powers` `{0} = 𝒩(B⁰) ⊆ 𝒩(B) ⊆ 𝒩(B²) ⊆ ⋯`; once two consecutive null spaces coincide
all later ones coincide with them; hence `𝒩(Bᵏ) ⊆ 𝒩(Bⁿ)` for every `k`. -/
theorem ker_pow_chain (B : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.ker (B ^ 0).mulVecLin = ⊥ ∧
    (∀ k : ℕ, LinearMap.ker (B ^ k).mulVecLin ≤ LinearMap.ker (B ^ (k + 1)).mulVecLin) ∧
    (∀ k : ℕ, LinearMap.ker (B ^ k).mulVecLin = LinearMap.ker (B ^ (k + 1)).mulVecLin →
      ∀ j : ℕ, k ≤ j → LinearMap.ker (B ^ j).mulVecLin = LinearMap.ker (B ^ k).mulVecLin) ∧
    ∀ k : ℕ, LinearMap.ker (B ^ k).mulVecLin ≤ LinearMap.ker (B ^ n).mulVecLin :=
  LinearSystems.ker_pow_chain B

/-- `l04:lem:chain` A Jordan chain `x₁, …, x_k` is linearly independent, its span is
`A`-invariant, and `A[x₁ ⋯ x_k] = [x₁ ⋯ x_k] J_k(λ)`.
DECISION: "the representation of `A|_{span}` in the basis `x₁, …, x_k` is `J_k(λ)`" is the matrix
identity the book gives after "that is". -/
theorem jordan_chain (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) {k : ℕ} (x : Fin k → Fin n → ℂ)
    (hx : IsJordanChain A μ x) :
    LinearIndependent ℂ x ∧ IsInvariant A.mulVecLin (Submodule.span ℂ (Set.range x)) ∧
    A * Matrix.of (fun r j => x j r) = Matrix.of (fun r j => x j r) * jordanBlock k μ :=
  LinearSystems.jordan_chain A μ x hx

/-- Helper (no book label, l04:ex:twocases): an eigenvector of `[2 1; 0 2]` has second
component `0`. -/
lemma ch04c_eig_jordan2 (μ : ℂ) (x : Fin 2 → ℂ)
    (h : toℂ !![(2 : ℝ), 1; 0, 2] *ᵥ x = μ • x) : x 1 = 0 := by
  have h0 : 2 * x 0 + x 1 = μ * x 0 := by
    simpa [toℂ, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have h1 : 2 * x 1 = μ * x 1 := by
    simpa [toℂ, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  by_contra hx
  have hμ : μ = 2 := (mul_right_cancel₀ hx h1).symm
  apply hx
  linear_combination h0 + x 0 * hμ

/-- `l04:ex:jordan2` For `A₂ = [2 1; 0 2]`, `N = A₂ - 2I = [0 1; 0 0]`, `N² = 0`, `G₂` is the whole
space, every nonzero vector is a generalized eigenvector, only multiples of `e₁` are
eigenvectors; `e₁, e₂` is a Jordan chain (`Ne₁ = 0`, `Ne₂ = e₁`), `A₂ = J₂(2)`, and
`A₂e₂ = 2e₂ + e₁` is not an eigen-relation.
DECISION: over `ℂ` (`toℂ`), as `l04:def:geneig` is; the book writes `G₂ = ℝ²`. -/
theorem jordan2_example :
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := toℂ !![2, 1; 0, 2]
    let N : Matrix (Fin 2) (Fin 2) ℂ := A₂ - (2 : ℂ) • 1
    let e₁ : Fin 2 → ℂ := Pi.single 0 1
    let e₂ : Fin 2 → ℂ := Pi.single 1 1
    N = !![0, 1; 0, 0] ∧ N ^ 2 = 0 ∧ genEigenspace A₂ 2 = ⊤ ∧
    (∀ x : Fin 2 → ℂ, x ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ N ^ k *ᵥ x = 0) ∧
    (∀ (μ : ℂ) (x : Fin 2 → ℂ), x ≠ 0 → A₂ *ᵥ x = μ • x → ∃ c : ℂ, x = c • e₁) ∧
    IsJordanChain A₂ 2 ![e₁, e₂] ∧ N *ᵥ e₁ = 0 ∧ N *ᵥ e₂ = e₁ ∧
    A₂ = jordanBlock 2 2 ∧ A₂ *ᵥ e₂ = (2 : ℂ) • e₂ + e₁ ∧ ∀ c : ℂ, A₂ *ᵥ e₂ ≠ c • e₂ := by
  intro A₂ N e₁ e₂
  have hN : N = !![0, 1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [N, A₂, toℂ]
  have hN2 : N ^ 2 = 0 := by
    rw [hN, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hNe₁ : N *ᵥ e₁ = 0 := by
    rw [hN]; ext i; fin_cases i <;> simp [e₁, mulVec, dotProduct, Fin.sum_univ_two]
  have hNe₂ : N *ᵥ e₂ = e₁ := by
    rw [hN]; ext i; fin_cases i <;> simp [e₁, e₂, mulVec, dotProduct, Fin.sum_univ_two]
  have hAe₂ : A₂ *ᵥ e₂ = (2 : ℂ) • e₂ + e₁ := by
    ext i; fin_cases i <;> simp [A₂, toℂ, e₁, e₂, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hN, hN2, ?_, fun x _ => ⟨2, by norm_num, by rw [hN2, zero_mulVec]⟩, ?_, ?_, hNe₁,
    hNe₂, ?_, hAe₂, ?_⟩
  · change LinearMap.ker (N ^ 2).mulVecLin = ⊤
    rw [hN2, eq_top_iff]
    intro x _
    simp
  · intro μ x _ h
    have h1 := ch04c_eig_jordan2 μ x h
    refine ⟨x 0, ?_⟩
    ext i; fin_cases i
    · simp [e₁]
    · simp [e₁, h1]
  · refine ⟨by norm_num, fun i hi => ?_, fun i j hij => ?_⟩
    · have : i = 0 := Fin.ext hi
      subst this
      refine ⟨by simp [e₁], ?_⟩
      exact hNe₁
    · fin_cases i <;> fin_cases j <;> simp at hij
      exact hNe₂
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, toℂ, jordanBlock]
  · intro c h
    have := congrFun h 0
    rw [hAe₂] at this
    simp [e₁, e₂] at this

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
            ((A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (j - 1)).rank :=
  LinearSystems.jordan_form A lam hlam hσ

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
      Multiset.map (fun b => (μ' b, k' b)) Finset.univ.val :=
  LinearSystems.jordan_form_unique A μ μ' k k' h h' hk hk' M M' hM hM' hJ hJ'

set_option linter.flexible false in
/-- `l04:ex:jordan4` `J = [λ 0 0 0; 0 λ 1 0; 0 0 λ 1; 0 0 0 λ] = diag(J₁(λ), J₃(λ))` is in Jordan
form; `m = 1 + 3 = 4`, `r = 2` (the number of blocks): `N = J - λI` has exactly two nonzero
rows, rank `2`, null space of dimension `4 - 2 = 2`; `rank N⁰ = 4`, `rank N = 2`, `rank N² = 1`,
`rank N³ = 0` (and `rank N⁴ = 0`), and the differences `2, 1, 1, 0` are the numbers of blocks of
size `≥ 1, ≥ 2, ≥ 3, ≥ 4`. -/
theorem jordan4_example (μ : ℂ) :
    let J : Matrix (Fin 4) (Fin 4) ℂ := !![μ, 0, 0, 0; 0, μ, 1, 0; 0, 0, μ, 1; 0, 0, 0, μ]
    let N : Matrix (Fin 4) (Fin 4) ℂ := J - μ • 1
    let sizes : Fin 2 → ℕ := ![1, 3]
    ∃ h : ∑ b, sizes b = 4,
      J = jordanMatrix ![μ, μ] sizes h ∧ IsJordanForm J ∧ spectrum ℂ J = {μ} ∧
      algMult J μ = 1 + 3 ∧ (1 + 3 : ℕ) = 4 ∧ geoMult J μ = 2 ∧
      (Finset.univ.filter fun i => (fun j => N i j) ≠ 0).card = 2 ∧ N.rank = 2 ∧
      Module.finrank ℂ (LinearMap.ker N.mulVecLin) = 4 - 2 ∧
      (N ^ 0).rank = 4 ∧ (N ^ 1).rank = 2 ∧ (N ^ 2).rank = 1 ∧ (N ^ 3).rank = 0 ∧
      (N ^ 4).rank = 0 ∧
      (Finset.univ.filter fun b => 1 ≤ sizes b).card = 4 - 2 ∧
      (Finset.univ.filter fun b => 2 ≤ sizes b).card = 2 - 1 ∧
      (Finset.univ.filter fun b => 3 ≤ sizes b).card = 1 - 0 ∧
      (Finset.univ.filter fun b => 4 ≤ sizes b).card = 0 - 0 := by
  intro J N sizes
  have h : ∑ b, sizes b = 4 := by simp [sizes]
  refine ⟨h, ?_⟩
  have hT : ∀ i j : Fin 4, j < i → J i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [J] at hij ⊢
  have htri := LinearSystems.triangular_eigenvalues J (Or.inl hT)
  have hN : N = !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, J]
  have hN2 : N ^ 2 = !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [hN, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hN3 : N ^ 3 = 0 := by
    rw [pow_succ, hN2, hN]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hrank : N.rank = 2 := by
    rw [hN]
    refine ch04c_rank_eq _ ![![0, 1, 0, 0], ![0, 0, 1, 0]] ?_ (fun j => ?_) (fun l => ?_)
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp at h1 h2
      exact ⟨h1, h2⟩
    · fin_cases j
      · exact ⟨![0, 0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![0, 0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![1, 0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![0, 1], by ext i; fin_cases i <;> simp⟩
    · fin_cases l
      · exact ⟨![0, 0, 1, 0], by
          ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]⟩
      · exact ⟨![0, 0, 0, 1], by
          ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]⟩
  have hker : Module.finrank ℂ (LinearMap.ker N.mulVecLin) = 4 - 2 := by
    have := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [← Matrix.rank, hrank, Module.finrank_fin_fun] at this
    omega
  have k0 : (finSigmaFinEquiv.trans (finCongr h)).symm 0 =
      ⟨0, ⟨0, by simp [sizes]⟩⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  have k1 : (finSigmaFinEquiv.trans (finCongr h)).symm 1 =
      ⟨1, ⟨0, by simp [sizes]⟩⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  have k2 : (finSigmaFinEquiv.trans (finCongr h)).symm 2 =
      ⟨1, ⟨1, by simp [sizes]⟩⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  have k3 : (finSigmaFinEquiv.trans (finCongr h)).symm 3 =
      ⟨1, ⟨2, by simp [sizes]⟩⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_, by norm_num, hker, ?_, hrank, hker, by rw [pow_zero, rank_one,
    Fintype.card_fin], by rw [pow_one, hrank], ?_, by rw [hN3, rank_zero], by rw [pow_succ, hN3,
    zero_mul, rank_zero], by decide, by decide, by decide, by decide⟩
  · ext i j
    rw [jordanMatrix, reindex_apply, submatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, k0, k1, k2, k3] <;>
      simp [J, blockDiagonal'_apply, jordanBlock]
  · constructor
    · intro i j h1 h2; fin_cases i <;> fin_cases j <;> simp [J] at h1 h2 ⊢
    · intro i j h1; fin_cases i <;> fin_cases j <;> simp [J] at h1 ⊢
  · rw [htri.2.1]
    ext ν
    simp [J, Fin.exists_fin_succ, eq_comm]
  · rw [htri.2.2.1, Finset.filter_true_of_mem]
    · simp
    · intro i _; fin_cases i <;> simp [J]
  · rw [hN]
    rw [Finset.card_eq_two]
    refine ⟨1, 2, by decide, ?_⟩
    ext i; fin_cases i <;> simp [funext_iff, Fin.forall_fin_succ]
  · rw [hN2]
    refine ch04c_rank_eq _ ![![0, 1, 0, 0]] (by simp) (fun j => ?_) (fun l => ?_)
    · fin_cases j
      · exact ⟨![0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![1], by ext i; fin_cases i <;> simp⟩
    · fin_cases l
      exact ⟨![0, 0, 0, 1], by
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]⟩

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
      (∀ i, y i ∈ genEigenspace A (lam i)) ∧ ∑ i, y i = x :=
  LinearSystems.gen_eigenspace_decomposition A lam hlam hσ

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
        (Set.range fun c : (Σ b, Fin (k b)) => (N ^ (k c.1 - 1 - c.2)) (w c.1)) = ⊤ :=
  LinearSystems.nilpotent_chain_basis N q hq hN

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- many concrete 3 × 3 matrix computations by `simp`
/-- `l04:ex:jordan3` `A = [0 1 1; -3 3 2; -2 1 3]`: `χ_A = λ³ - 6λ² + 12λ - 8 = (λ - 2)³`,
`σ = {2}`, `m = 3`. With `N = A - 2I`: `N = [-2 1 1; -3 1 2; -2 1 1]`,
`N² = [-1 0 1; -1 0 1; -1 0 1]`, `N³ = 0`;
rows 1 and 3 of `N` coincide and row 2 is not a multiple of them, `rank N = 2`; the rows of `N²`
coincide, `rank N² = 1`; `rank N³ = 0`; block counts `3 - 2 = 1`, `2 - 1 = 1`, `1 - 0 = 1`: a single
block `J₃(2)`, `r = 1`, not diagonalizable. The first column of `N²` is nonzero, `w = -e₁`,
`x₃ = w = (-1,0,0)`, `x₂ = Nw = (2,3,2)`, `x₁ = N²w = (1,1,1)`, `Nx₁ = 0`. `M = [x₁ x₂ x₃] =
[1 2 -1; 1 3 0; 1 2 0]`, `M⁻¹ = [0 -2 3; 0 1 -1; -1 0 1]`, `M⁻¹AM = J₃(2)`; `Ax₁ = 2x₁`,
`Ax₂ = (5,7,5) = 2x₂ + x₁`, `Ax₃ = (0,3,2) = 2x₃ + x₂`.
DECISION: spectrum, multiplicities and diagonalizability over `ℂ` (on `toℂ`). -/
theorem jordan3_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; -3, 3, 2; -2, 1, 3]
    let N : Matrix (Fin 3) (Fin 3) ℝ := A - (2 : ℝ) • 1
    let w : Fin 3 → ℝ := -Pi.single 0 1
    let x₁ : Fin 3 → ℝ := ![1, 1, 1]
    let x₂ : Fin 3 → ℝ := ![2, 3, 2]
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, -1; 1, 3, 0; 1, 2, 0]
    (∀ μ : ℝ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det =
      μ ^ 3 - 6 * μ ^ 2 + 12 * μ - 8) ∧
    A.charpoly = Polynomial.X ^ 3 - Polynomial.C 6 * Polynomial.X ^ 2 +
      Polynomial.C 12 * Polynomial.X - Polynomial.C 8 ∧
    A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 3 ∧
    spectrum ℂ (toℂ A) = {2} ∧ algMult (toℂ A) 2 = 3 ∧
    N = !![-2, 1, 1; -3, 1, 2; -2, 1, 1] ∧ N ^ 2 = !![-1, 0, 1; -1, 0, 1; -1, 0, 1] ∧ N ^ 3 = 0 ∧
    N 0 = N 2 ∧ (∀ c : ℝ, N 1 ≠ c • N 0) ∧ N.rank = 2 ∧
    (N ^ 2) 0 = (N ^ 2) 1 ∧ (N ^ 2) 1 = (N ^ 2) 2 ∧ (N ^ 2).rank = 1 ∧ (N ^ 3).rank = 0 ∧
    (N ^ 0).rank = 3 ∧ (3 - 2 : ℕ) = 1 ∧ (2 - 1 : ℕ) = 1 ∧ (1 - 0 : ℕ) = 1 ∧
    geoMult (toℂ A) 2 = 1 ∧ ¬ IsDiagonalizable (toℂ A) ∧
    (fun i => (N ^ 2) i 0) ≠ 0 ∧ N ^ 2 *ᵥ w ≠ 0 ∧ w = ![-1, 0, 0] ∧
    N *ᵥ w = x₂ ∧ N ^ 2 *ᵥ w = x₁ ∧ N *ᵥ x₁ = 0 ∧
    M = Matrix.of (fun r j => ![x₁, x₂, w] j r) ∧ IsUnit M.det ∧
    M⁻¹ = !![0, -2, 3; 0, 1, -1; -1, 0, 1] ∧ M⁻¹ * A * M = jordanBlock 3 2 ∧
    A *ᵥ x₁ = (2 : ℝ) • x₁ ∧ A *ᵥ x₂ = ![5, 7, 5] ∧ ![(5 : ℝ), 7, 5] = (2 : ℝ) • x₂ + x₁ ∧
    A *ᵥ w = ![0, 3, 2] ∧ ![(0 : ℝ), 3, 2] = (2 : ℝ) • w + x₂ := by
  intro A N w x₁ x₂ M
  have hdet : ∀ μ : ℝ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det =
      μ ^ 3 - 6 * μ ^ 2 + 12 * μ - 8 := by
    intro μ
    have : μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A = !![μ, -1, -1; 3, μ - 3, -2; 2, -1, μ - 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [this, det_fin_three]; simp; ring
  have hc' : A.charpoly = (Polynomial.X - Polynomial.C 2) ^ 3 :=
    ch04c_charpoly_of_det _ _ fun μ => by rw [hdet]; simp; ring
  have hs : spectrum ℂ (toℂ A) = {2} := by
    refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A =
        !![μ, -1, -1; 3, μ - 3, -2; 2, -1, μ - 3] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, toℂ]
    have hd : (μ • (1 : Matrix (Fin 3) (Fin 3) ℂ) - toℂ A).det = (μ - 2) ^ 3 := by
      rw [this, det_fin_three]; simp; ring
    rw [hd, pow_eq_zero_iff (by norm_num), sub_eq_zero, Set.mem_singleton_iff]
  have hN : N = !![-2, 1, 1; -3, 1, 2; -2, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [N, A]
  have hN2 : N ^ 2 = !![-1, 0, 1; -1, 0, 1; -1, 0, 1] := by
    rw [hN, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,
        Fin.sum_univ_three] <;>
      norm_num
  have hN3 : N ^ 3 = 0 := by
    rw [pow_succ, hN2, hN]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hMinv : M⁻¹ = !![0, -2, 3; 0, 1, -1; -1, 0, 1] := by
    apply inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num
  refine ⟨hdet, ch04c_charpoly_of_det _ _ fun μ => by rw [hdet]; simp, hc', hs, ?_, hN, hN2,
    hN3, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hN3, rank_zero], by rw [pow_zero, rank_one,
    Fintype.card_fin], by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hMinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [algMult, ch04c_charpoly_toℂ, hc']
    simp [Polynomial.rootMultiplicity_X_sub_C_pow]
  · rw [hN]; ext j; fin_cases j <;> simp
  · intro c h
    rw [hN] at h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    linarith
  · rw [hN]
    refine ch04c_rank_eq _ ![![-2, -3, -2], ![1, 1, 1]] ?_ (fun j => ?_) (fun l => ?_)
    · rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      constructor <;> linarith
    · fin_cases j
      · exact ⟨![1, 0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![0, 1], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![-1, -1], by ext i; fin_cases i <;> simp <;> norm_num⟩
    · fin_cases l
      · exact ⟨![1, 0, 0], by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]⟩
      · exact ⟨![0, 1, 0], by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]⟩
  · rw [hN2]; ext j; fin_cases j <;> simp
  · rw [hN2]; ext j; fin_cases j <;> simp
  · rw [hN2]
    refine ch04c_rank_eq _ ![![-1, -1, -1]] (by simp) (fun j => ?_) (fun l => ?_)
    · fin_cases j
      · exact ⟨![1], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![0], by ext i; fin_cases i <;> simp⟩
      · exact ⟨![-1], by ext i; fin_cases i <;> simp⟩
    · fin_cases l
      exact ⟨![1, 0, 0], by ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]⟩
  · have hm : toℂ A - (2 : ℂ) • 1 = !![-2, 1, 1; -3, 1, 2; -2, 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, toℂ]
    have hk : LinearMap.ker (toℂ A - (2 : ℂ) • 1).mulVecLin =
        Submodule.span ℂ {![1, 1, 1]} := by
      ext ξ
      rw [LinearMap.mem_ker, mulVecLin_apply, hm, Submodule.mem_span_singleton]
      constructor
      · intro h
        have e0 := congrFun h 0
        have e1 := congrFun h 1
        simp [mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
        refine ⟨ξ 0, ?_⟩
        ext i; fin_cases i
        · simp
        · simp; linear_combination -2 * e0 + e1
        · simp; linear_combination e0 - e1
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [geoMult, hk, finrank_span_singleton (by simp)]
  · refine ch04c_not_diag _ 2 hs fun h => ?_
    have := congrFun (congrFun h 0) 1
    simp [A, toℂ] at this
  · rw [hN2]; intro h; have := congrFun h 0; simp at this
  · rw [hN2]; intro h; have := congrFun h 0
    simp [w, mulVec, dotProduct, Fin.sum_univ_three] at this
  · ext i; fin_cases i <;> simp [w]
  · rw [hN]; ext i; fin_cases i <;> simp [w, x₂, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hN2]; ext i; fin_cases i <;> simp [w, x₁, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hN]; ext i; fin_cases i <;> simp [x₁, mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M, x₁, x₂, w]
  · rw [isUnit_iff_ne_zero, det_fin_three]; simp [M]; norm_num
  · rw [hMinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, M, jordanBlock, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;> simp [A, x₁, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;> simp [A, x₂, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · ext i; fin_cases i <;> simp [x₁, x₂] <;> norm_num
  · ext i; fin_cases i <;> simp [A, w, mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [w, x₂]

/-! ### 4.6 Symmetric matrices and quadratic forms -/

/-- `l04:thm:spectral` Let `Q` be real symmetric. (i) Every eigenvalue is real and has a real
eigenvector. (ii) Eigenvectors for distinct eigenvalues are orthogonal. (iii) There is an
orthonormal basis `q₁, …, qₙ` of `ℝⁿ` of eigenvectors; equivalently `Q = MΛMᵀ`, `MᵀM = I`,
`Λ = diag(λ₁, …, λₙ)`, `M = [q₁ ⋯ qₙ]`. In particular `Q` is diagonalizable with `M⁻¹ = Mᵀ`.
DECISION: (ii) is stated for real eigenvectors (`xᵀy = 0`) and for complex ones (`x̄ᵀy = 0`);
"equivalently" is an iff for given `q`, `λ`. -/
theorem spectral (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (∀ μ ∈ spectrum ℂ (toℂ Q), μ.im = 0 ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ Q *ᵥ x = μ.re • x) ∧
    (∀ (x y : Fin n → ℝ) (a b : ℝ), Q *ᵥ x = a • x → Q *ᵥ y = b • y → a ≠ b → x ⬝ᵥ y = 0) ∧
    (∀ (x y : Fin n → ℂ) (a b : ℂ), toℂ Q *ᵥ x = a • x → toℂ Q *ᵥ y = b • y → a ≠ b →
      star x ⬝ᵥ y = 0) ∧
    (∃ (q : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) ∧ Submodule.span ℝ (Set.range q) = ⊤ ∧
      ∀ i, Q *ᵥ q i = lam i • q i) ∧
    (∀ (q : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      ((∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) ∧ Submodule.span ℝ (Set.range q) = ⊤ ∧
        ∀ i, Q *ᵥ q i = lam i • q i) ↔
      ((Matrix.of fun r j => q j r)ᵀ * (Matrix.of fun r j => q j r) = 1 ∧
        Q = (Matrix.of fun r j => q j r) * diagonal lam * (Matrix.of fun r j => q j r)ᵀ)) ∧
    IsDiagonalizable (toℂ Q) ∧
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), Mᵀ * M = 1 ∧ M⁻¹ = Mᵀ ∧
      Q = M * diagonal lam * M⁻¹ :=
  LinearSystems.spectral Q hQ

set_option linter.flexible false in
/-- `l04:ex:sym2` `Q = [2 1; 1 2]`: `χ_Q(λ) = (λ-2)² - 1 = (λ-1)(λ-3)`, eigenvalues `3, 1` with
eigenvectors `(1,1)`, `(1,-1)` (`Q(1,1) = (3,3)`, `Q(1,-1) = (1,-1)`), orthogonal;
`M = (1/√2)[1 1; 1 -1]`, `MᵀQM = diag(3, 1)`, `Q = 3q₁q₁ᵀ + 1q₂q₂ᵀ`. -/
theorem sym2_example :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let q₁ : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, 1]
    let q₂ : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, -1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
    (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Q).det = (μ - 2) ^ 2 - 1) ∧
    (∀ μ : ℝ, (μ - 2) ^ 2 - 1 = (μ - 1) * (μ - 3)) ∧
      Q.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ∧
    spectrum ℂ (toℂ Q) = {3, 1} ∧
    Q *ᵥ ![1, 1] = ![3, 3] ∧ ![(3 : ℝ), 3] = (3 : ℝ) • ![1, 1] ∧ Q *ᵥ ![1, -1] = ![1, -1] ∧
    ![(1 : ℝ), 1] ⬝ᵥ ![1, -1] = 0 ∧ q₁ ⬝ᵥ q₁ = 1 ∧ q₂ ⬝ᵥ q₂ = 1 ∧
    M = Matrix.of (fun r j => ![q₁, q₂] j r) ∧ Mᵀ * Q * M = !![3, 0; 0, 1] ∧
    Q = (3 : ℝ) • vecMulVec q₁ q₁ + (1 : ℝ) • vecMulVec q₂ q₂ := by
  intro Q q₁ q₂ M
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  have hdet : ∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Q).det = (μ - 2) ^ 2 - 1 := by
    intro μ
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Q = !![μ - 2, -1; -1, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    rw [this, det_fin_two_of]; ring
  refine ⟨hdet, fun μ => by ring, ch04c_charpoly_of_det _ _ fun μ => by rw [hdet]; simp; ring,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ Q = !![μ - 2, -1; -1, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, toℂ]
    rw [this, det_fin_two_of, show (μ - 2) * (μ - 2) - -1 * -1 = (μ - 3) * (μ - 1) by ring]
    simp [sub_eq_zero]
  · ext i; fin_cases i <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [q₁, dotProduct, Fin.sum_univ_two]; field_simp; nlinarith [h2]
  · simp [q₂, dotProduct, Fin.sum_univ_two]; field_simp; nlinarith [h2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [M, q₁, q₂]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, M, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [h2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, q₁, q₂, vecMulVec] <;>
      field_simp <;> nlinarith [h2]

/-- `l04:ex:sym2` (part: spectral decomposition) For symmetric `Q` with orthonormal eigenvectors
`q₁, …, qₙ` and eigenvalues `λᵢ`, `Q = ∑ᵢ λᵢ qᵢqᵢᵀ`, and each `qᵢqᵢᵀ` is an orthogonal projection
(`P² = P = Pᵀ`). -/
theorem spectral_decomposition (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q)
    (q : Fin n → Fin n → ℝ) (lam : Fin n → ℝ)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (heig : ∀ i, Q *ᵥ q i = lam i • q i) :
    Q = ∑ i, lam i • vecMulVec (q i) (q i) ∧
    ∀ i, vecMulVec (q i) (q i) * vecMulVec (q i) (q i) = vecMulVec (q i) (q i) ∧
      (vecMulVec (q i) (q i))ᵀ = vecMulVec (q i) (q i) :=
  LinearSystems.spectral_decomposition Q hQ q lam hq heig

/-- `l04:def:qform` The quadratic form of `Q` is `x ↦ xᵀQx = ∑ᵢ ∑ⱼ qᵢⱼ ξᵢ ξⱼ`.
DECISION: `xᵀQx` is `x ⬝ᵥ (Q *ᵥ x)` (no new definition). -/
theorem qform_spec (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) = ∑ i, ∑ j, Q i j * x i * x j :=
  LinearSystems.qform_spec Q x

set_option linter.flexible false in
/-- `l04:ex:qforms` `ξᵀdiag(1,2)ξ = ξ₁² + 2ξ₂²`, `ξᵀdiag(1,-2)ξ = ξ₁² - 2ξ₂²`,
`ξᵀ[0 -1; 1 0]ξ = -ξ₁ξ₂ + ξ₂ξ₁ = 0`; the first is positive except at `0`, the second takes both
signs, the third vanishes identically though the matrix is not zero. -/
theorem qforms_example :
    (∀ ξ : Fin 2 → ℝ, ξ ⬝ᵥ (!![1, 0; 0, 2] *ᵥ ξ) = ξ 0 ^ 2 + 2 * ξ 1 ^ 2) ∧
    (∀ ξ : Fin 2 → ℝ, ξ ⬝ᵥ (!![1, 0; 0, -2] *ᵥ ξ) = ξ 0 ^ 2 - 2 * ξ 1 ^ 2) ∧
    (∀ ξ : Fin 2 → ℝ, ξ ⬝ᵥ (!![0, -1; 1, 0] *ᵥ ξ) = -(ξ 0 * ξ 1) + ξ 1 * ξ 0 ∧
      -(ξ 0 * ξ 1) + ξ 1 * ξ 0 = 0) ∧
    (∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ξ 0 ^ 2 + 2 * ξ 1 ^ 2) ∧
    (∃ ξ : Fin 2 → ℝ, 0 < ξ 0 ^ 2 - 2 * ξ 1 ^ 2) ∧ (∃ ξ : Fin 2 → ℝ, ξ 0 ^ 2 - 2 * ξ 1 ^ 2 < 0) ∧
    !![(0 : ℝ), -1; 1, 0] ≠ 0 := by
  refine ⟨fun ξ => ?_, fun ξ => ?_, fun ξ => ⟨?_, by ring⟩, fun ξ hξ => ?_,
    ⟨![1, 0], by norm_num⟩, ⟨![0, 1], by norm_num⟩, fun h => ?_⟩
  · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · by_contra hc
    have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    exact hξ (by ext i; fin_cases i <;> simp [h0, h1])
  · have := congrFun (congrFun h 0) 1
    simp at this

/-- `l04:pro:sympart` `Q = Q_S + Q_A` uniquely with `Q_S` symmetric and `Q_A` antisymmetric, namely
`Q_S = ½(Q + Qᵀ)`, `Q_A = ½(Q - Qᵀ)`, and `xᵀQx = xᵀQ_Sx`. -/
theorem symmetric_part (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      P.1ᵀ = P.1 ∧ P.2ᵀ = -P.2 ∧ Q = P.1 + P.2) ∧
    ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) ∧
    ((1 / 2 : ℝ) • (Q - Qᵀ))ᵀ = -((1 / 2 : ℝ) • (Q - Qᵀ)) ∧
    Q = (1 / 2 : ℝ) • (Q + Qᵀ) + (1 / 2 : ℝ) • (Q - Qᵀ) ∧
    ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) :=
  LinearSystems.symmetric_part Q

/-- `l04:def:pd` For symmetric `Q`: `Q > 0` iff `xᵀQx > 0` for `x ≠ 0`; `Q ≥ 0` iff `xᵀQx ≥ 0`;
`Q < 0` iff `xᵀQx < 0` for `x ≠ 0`; `Q ≤ 0` iff `xᵀQx ≤ 0`; indefinite iff `xᵀQx` takes both
strictly positive and strictly negative values.
DECISION: `Q > 0`, `Q ≥ 0` are Mathlib `PosDef`, `PosSemidef` (approved, include symmetry);
`Q < 0`, `Q ≤ 0` are `(-Q).PosDef`, `(-Q).PosSemidef`; indefinite is `IsIndefinite`. -/
theorem definite_spec (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (Q.PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x)) ∧
    (Q.PosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x)) ∧
    ((-Q).PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → x ⬝ᵥ (Q *ᵥ x) < 0) ∧
    ((-Q).PosSemidef ↔ ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) ≤ 0) ∧
    (IsIndefinite Q ↔ (∃ x : Fin n → ℝ, 0 < x ⬝ᵥ (Q *ᵥ x)) ∧
      ∃ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) < 0) :=
  LinearSystems.definite_spec Q hQ

/-- `l04:thm:pdtest` For symmetric `Q` with eigenvalues `λ₁, …, λₙ`: `Q > 0` iff all `λᵢ > 0`;
`Q ≥ 0` iff all `λᵢ ≥ 0`; `Q < 0` iff all `λᵢ < 0`; `Q ≤ 0` iff all `λᵢ ≤ 0`; `Q` is indefinite
iff it has a positive and a negative eigenvalue.
DECISION: "eigenvalues `λ₁, …, λₙ`" (with repetition) is `χ_Q = ∏ᵢ (X - λᵢ)` in `ℝ[X]`, which
`l04:thm:spectral` (i) makes available. -/
theorem definite_eigenvalue_test (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q)
    (lam : Fin n → ℝ) (hlam : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    (Q.PosDef ↔ ∀ i, 0 < lam i) ∧ (Q.PosSemidef ↔ ∀ i, 0 ≤ lam i) ∧
    ((-Q).PosDef ↔ ∀ i, lam i < 0) ∧ ((-Q).PosSemidef ↔ ∀ i, lam i ≤ 0) ∧
    (IsIndefinite Q ↔ (∃ i, 0 < lam i) ∧ ∃ i, lam i < 0) :=
  LinearSystems.definite_eigenvalue_test Q hQ lam hlam

set_option linter.flexible false in
/-- `l04:ex:pd2` For `Q = [2 1; 1 2]`, `xᵀQx = 2ξ₁² + 2ξ₁ξ₂ + 2ξ₂²`; with `z = Mᵀx`,
`z₁ = (ξ₁+ξ₂)/√2`, `z₂ = (ξ₁-ξ₂)/√2` and `xᵀQx = 3z₁² + z₂² = (3/2)(ξ₁+ξ₂)² + (1/2)(ξ₁-ξ₂)²`;
both eigenvalues are positive, `Q > 0`; for `c > 0` the level set `xᵀQx = c` is the ellipse
with axes along `(1,1)`, `(1,-1)` and semi-axes `√(c/3)`, `√c`.
DECISION: `c > 0`, implied by the semi-axes `√(c/3)`, `√c`. "Ellipse
with these axes and semi-axis lengths" is stated as: the level set equals
`{s q₁ + t q₂ : s²/(c/3) + t²/c = 1}` (`q₁, q₂` the unit eigenvectors), and the axis endpoints
`√(c/3) q₁`, `√c q₂` lie on it; "inversely proportional to the square roots of the eigenvalues"
is the displayed values `√(c/3)`, `√(c/1)`. -/
theorem pd2_example :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
    (∀ x : Fin 2 → ℝ, x ⬝ᵥ (Q *ᵥ x) = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2) ∧
    (∀ x : Fin 2 → ℝ, (Mᵀ *ᵥ x) 0 = (x 0 + x 1) / Real.sqrt 2 ∧
      (Mᵀ *ᵥ x) 1 = (x 0 - x 1) / Real.sqrt 2 ∧
      x ⬝ᵥ (Q *ᵥ x) = 3 * (Mᵀ *ᵥ x) 0 ^ 2 + (Mᵀ *ᵥ x) 1 ^ 2) ∧
    (∀ x : Fin 2 → ℝ,
      3 * ((x 0 + x 1) / Real.sqrt 2) ^ 2 + ((x 0 - x 1) / Real.sqrt 2) ^ 2 =
        3 / 2 * (x 0 + x 1) ^ 2 + 1 / 2 * (x 0 - x 1) ^ 2 ∧
      3 / 2 * (x 0 + x 1) ^ 2 + 1 / 2 * (x 0 - x 1) ^ 2 =
        2 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2) ∧
    spectrum ℂ (toℂ Q) = {3, 1} ∧ Q.PosDef ∧
    ∀ c : ℝ, 0 < c →
      (Real.sqrt (c / 3) • (1 / Real.sqrt 2) • ![(1 : ℝ), 1]) ⬝ᵥ
          (Q *ᵥ (Real.sqrt (c / 3) • (1 / Real.sqrt 2) • ![(1 : ℝ), 1])) = c ∧
      (Real.sqrt c • (1 / Real.sqrt 2) • ![(1 : ℝ), -1]) ⬝ᵥ
          (Q *ᵥ (Real.sqrt c • (1 / Real.sqrt 2) • ![(1 : ℝ), -1])) = c ∧
      {x : Fin 2 → ℝ | x ⬝ᵥ (Q *ᵥ x) = c} =
        {x | ∃ s t : ℝ, x = s • (1 / Real.sqrt 2) • ![(1 : ℝ), 1] +
            t • (1 / Real.sqrt 2) • ![(1 : ℝ), -1] ∧
          s ^ 2 / (c / 3) + t ^ 2 / c = 1} := by
  intro Q M
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  have hq : ∀ x : Fin 2 → ℝ, x ⬝ᵥ (Q *ᵥ x) = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
    intro x; simp [Q, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hsq : ∀ x : Fin 2 → ℝ,
      3 * ((x 0 + x 1) / Real.sqrt 2) ^ 2 + ((x 0 - x 1) / Real.sqrt 2) ^ 2 =
        3 / 2 * (x 0 + x 1) ^ 2 + 1 / 2 * (x 0 - x 1) ^ 2 := by
    intro x; rw [div_pow, div_pow, h2]; ring
  have hM0 : ∀ x : Fin 2 → ℝ, (Mᵀ *ᵥ x) 0 = (x 0 + x 1) / Real.sqrt 2 := by
    intro x; simp [M, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hM1 : ∀ x : Fin 2 → ℝ, (Mᵀ *ᵥ x) 1 = (x 0 - x 1) / Real.sqrt 2 := by
    intro x; simp [M, mulVec, dotProduct, Fin.sum_univ_two]; ring
  -- the quadratic form at `s q₁ + t q₂`
  have hst : ∀ s t : ℝ, (s • (1 / Real.sqrt 2) • ![(1 : ℝ), 1] +
      t • (1 / Real.sqrt 2) • ![(1 : ℝ), -1]) ⬝ᵥ (Q *ᵥ (s • (1 / Real.sqrt 2) • ![(1 : ℝ), 1] +
      t • (1 / Real.sqrt 2) • ![(1 : ℝ), -1])) = 3 * s ^ 2 + t ^ 2 := by
    intro s t
    rw [hq]
    simp
    field_simp
    linear_combination (-(3 * s ^ 2 + t ^ 2)) * h2
  refine ⟨hq, fun x => ⟨hM0 x, hM1 x, by rw [hM0, hM1, hsq, hq]; ring⟩,
    fun x => ⟨hsq x, by ring⟩, ?_, ?_, fun c hc => ⟨?_, ?_, ?_⟩⟩
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ Q = !![μ - 2, -1; -1, μ - 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, toℂ]
    rw [this, det_fin_two_of, show (μ - 2) * (μ - 2) - -1 * -1 = (μ - 3) * (μ - 1) by ring]
    simp [sub_eq_zero]
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    · rw [star_trivial, hq]
      have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])
      rcases this with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]
  · have e := hst (Real.sqrt (c / 3)) 0
    simp only [zero_smul, add_zero] at e
    rw [e, Real.sq_sqrt (by positivity)]
    ring
  · have e := hst 0 (Real.sqrt c)
    simp only [zero_smul, zero_add] at e
    rw [e, Real.sq_sqrt hc.le]
    ring
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨(x 0 + x 1) / Real.sqrt 2, (x 0 - x 1) / Real.sqrt 2, ?_, ?_⟩
      · ext i; fin_cases i
        · simp; field_simp; linear_combination x 0 * h2
        · simp; field_simp; linear_combination x 1 * h2
      · rw [hq] at hx
        rw [div_pow, div_pow, h2]
        field_simp
        linear_combination 2 * hx
    · rintro ⟨s, t, rfl, h⟩
      rw [hst]
      field_simp at h
      linear_combination h

set_option linter.flexible false in
/-- `l04:ex:nonsym` `Q = [1 -3; 0 1]` has both eigenvalues `1`, yet `x = (1,1)` gives
`xᵀQx = 1 - 3 + 1 = -1 < 0` and `x = (1,0)` gives `1 > 0`: the form is indefinite. Its symmetric
part `Q_S = [1 -3/2; -3/2 1]` has eigenvalues `5/2`, `-1/2` and is indefinite. -/
theorem nonsym_example :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -3; 0, 1]
    let QS : Matrix (Fin 2) (Fin 2) ℝ := !![1, -3 / 2; -3 / 2, 1]
    Q.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 ∧ spectrum ℂ (toℂ Q) = {1} ∧
    ![(1 : ℝ), 1] ⬝ᵥ (Q *ᵥ ![1, 1]) = 1 - 3 + 1 ∧ (1 - 3 + 1 : ℝ) = -1 ∧ (-1 : ℝ) < 0 ∧
    ![(1 : ℝ), 0] ⬝ᵥ (Q *ᵥ ![1, 0]) = 1 ∧ IsIndefinite Q ∧
    QS = (1 / 2 : ℝ) • (Q + Qᵀ) ∧
      QS.charpoly = (Polynomial.X - Polynomial.C (5 / 2)) * (Polynomial.X - Polynomial.C (-1 / 2)) ∧
    spectrum ℂ (toℂ QS) = {5 / 2, -1 / 2} ∧ IsIndefinite QS := by
  intro Q QS
  have e1 : ![(1 : ℝ), 1] ⬝ᵥ (Q *ᵥ ![1, 1]) = 1 - 3 + 1 := by
    norm_num [Q, mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : ![(1 : ℝ), 0] ⬝ᵥ (Q *ᵥ ![1, 0]) = 1 := by
    simp [Q, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, e1, by norm_num, by norm_num, e2, ⟨⟨_, by rw [e2]; norm_num⟩,
    ⟨_, by rw [e1]; norm_num⟩⟩, ?_, ?_, ?_, ⟨⟨![1, -1], ?_⟩, ⟨![1, 1], ?_⟩⟩⟩
  · refine ch04c_charpoly_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Q = !![μ - 1, 3; 0, μ - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    rw [this, det_fin_two_of]; simp; ring
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ Q = !![μ - 1, 3; 0, μ - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, toℂ]
    rw [this, det_fin_two_of]
    simp [sub_eq_zero]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Q, QS] <;> norm_num
  · refine ch04c_charpoly_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - QS = !![μ - 1, 3 / 2; 3 / 2, μ - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [QS] <;> norm_num
    rw [this, det_fin_two_of]; simp; ring
  · refine ch04c_spectrum_of_det _ _ fun μ => ?_
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ QS = !![μ - 1, 3 / 2; 3 / 2, μ - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [QS, toℂ] <;> norm_num
    rw [this, det_fin_two_of, show (μ - 1) * (μ - 1) - 3 / 2 * (3 / 2) =
      (μ - 5 / 2) * (μ - -1 / 2) by ring]
    simp [sub_eq_zero]
  · simp [QS, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  · simp [QS, mulVec, dotProduct, Fin.sum_univ_two]; norm_num

/-! ### 4.7 The singular value decomposition -/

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
        (V' : Matrix (Fin n) (Fin n) ℝ), IsSVD A U' σ' V' → σ' = σ :=
  LinearSystems.svd A

/-- Helper (no book label, l04:ex:svd): the `2 × 2` matrix `rectDiag (a, b)`. -/
lemma ch04c_rectDiag_two (a b : ℝ) :
    rectDiag (m := 2) (k := 2) (fun i => ![a, b] (Fin.cast (by decide) i)) = !![a, 0; 0, b] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Helper (no book label, l04:ex:svd): `(a, b) ↦ (a, b)` on `Fin (min 2 2)` is antitone when
`b ≤ a`. -/
lemma ch04c_antitone_two (a b : ℝ) (hab : b ≤ a) :
    Antitone (fun i : Fin (min 2 2) => ![a, b] (Fin.cast (by decide) i)) := by
  intro i j hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hi' : i < 2 := by simpa using hi
  have hj' : j < 2 := by simpa using hj
  have hij' : i ≤ j := hij
  interval_cases i <;> interval_cases j <;> simp [hab]

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- many concrete matrix computations with square roots
/-- `l04:ex:svd` `A = [3 0; 4 5]`: `AᵀA = [25 20; 20 25]`,
`χ(μ) = (μ - 25)² - 400 = (μ - 45)(μ - 5)`,
`σ₁ = √45 = 3√5`, `σ₂ = √5`; eigenvectors `(1,1)` (`45`), `(1,-1)` (`5`); `v₁ = (1,1)/√2`,
`v₂ = (1,-1)/√2`; `u₁ = Av₁/σ₁ = (1,3)/√10`, `u₂ = Av₂/σ₂ = (3,-1)/√10`; `u₁ᵀu₂ = 0`, both unit;
`UΣ = (1/√2)[3 3; 9 -1]`, `UΣVᵀ = (1/2)[3 3; 9 -1][1 1; 1 -1] = A`; `σ₁σ₂ = 15 = |det A|`. -/
theorem svd_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 4, 5]
    let σ₁ : ℝ := Real.sqrt 45
    let σ₂ : ℝ := Real.sqrt 5
    let v₁ : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, 1]
    let v₂ : Fin 2 → ℝ := (1 / Real.sqrt 2) • ![1, -1]
    let u₁ : Fin 2 → ℝ := (1 / Real.sqrt 10) • ![1, 3]
    let u₂ : Fin 2 → ℝ := (1 / Real.sqrt 10) • ![3, -1]
    let U : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 10) • !![1, 3; 3, -1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
    let σ : Fin (min 2 2) → ℝ := fun i => ![σ₁, σ₂] (Fin.cast (by decide) i)
    Aᵀ = !![3, 4; 0, 5] ∧ Aᵀ * A = !![25, 20; 20, 25] ∧
    (∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Aᵀ * A).det = (μ - 25) ^ 2 - 400) ∧
    (∀ μ : ℝ, (μ - 25) ^ 2 - 400 = (μ - 45) * (μ - 5)) ∧
    (Aᵀ * A).charpoly = (Polynomial.X - Polynomial.C 45) * (Polynomial.X - Polynomial.C 5) ∧
    σ₁ = 3 * Real.sqrt 5 ∧
    (Aᵀ * A) *ᵥ ![1, 1] = (45 : ℝ) • ![1, 1] ∧ (Aᵀ * A) *ᵥ ![1, -1] = (5 : ℝ) • ![1, -1] ∧
    A *ᵥ v₁ = (1 / Real.sqrt 2) • ![3, 9] ∧ u₁ = (1 / σ₁) • (A *ᵥ v₁) ∧
    A *ᵥ v₂ = (1 / Real.sqrt 2) • ![3, -1] ∧ u₂ = (1 / σ₂) • (A *ᵥ v₂) ∧
    u₁ ⬝ᵥ u₂ = 0 ∧ u₁ ⬝ᵥ u₁ = 1 ∧ u₂ ⬝ᵥ u₂ = 1 ∧
    U = Matrix.of (fun r j => ![u₁, u₂] j r) ∧ V = Matrix.of (fun r j => ![v₁, v₂] j r) ∧
    Vᵀ = (1 / Real.sqrt 2) • !![1, 1; 1, -1] ∧
    U * rectDiag σ = (1 / Real.sqrt 2) • !![3, 3; 9, -1] ∧
    (1 / 2 : ℝ) • (!![3, 3; 9, -1] * !![(1 : ℝ), 1; 1, -1]) = A ∧
    U * rectDiag σ * Vᵀ = A ∧ IsSVD A U σ V ∧
    σ₁ * σ₂ = 15 ∧ |A.det| = 15 := by
  intro A σ₁ σ₂ v₁ v₂ u₁ u₂ U V σ
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : Real.sqrt 5 ≠ 0 := by positivity
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h45 : σ₁ = 3 * Real.sqrt 5 := by
    simp only [σ₁]
    rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hAtA : Aᵀ * A = !![25, 20; 20, 25] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
  have hdet : ∀ μ : ℝ, (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Aᵀ * A).det = (μ - 25) ^ 2 - 400 := by
    intro μ
    rw [hAtA]
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![25, 20; 20, 25] =
        !![μ - 25, -20; -20, μ - 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, det_fin_two_of]; ring
  have hS : rectDiag σ = !![3 * Real.sqrt 5, 0; 0, Real.sqrt 5] := by
    rw [ch04c_rectDiag_two, h45]
  have hUS : U * rectDiag σ = (1 / Real.sqrt 2) • !![3, 3; 9, -1] := by
    rw [hS]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, h10] <;>
      field_simp
    ring
  have hVt : Vᵀ = (1 / Real.sqrt 2) • !![1, 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hUSV : U * rectDiag σ * Vᵀ = A := by
    rw [hUS, hVt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [h2]
  have hUU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two, h10] <;>
      field_simp <;> nlinarith [h2, h5]
  have hVV : Vᵀ * V = 1 := by
    rw [hVt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [h2]
  have hσ5 : σ₂ ≤ σ₁ := by
    rw [h45]
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    simp only [σ₂]; linarith
  refine ⟨?_, hAtA, hdet, fun μ => by ring, ch04c_charpoly_of_det _ _ fun μ => by
    rw [hdet]; simp; ring, h45, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hVt, hUS, ?_, hUSV,
    ⟨hUU, hVV, ch04c_antitone_two _ _ hσ5, ?_, hUSV.symm⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · rw [hAtA]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [hAtA]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp [A, v₁, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [h45]
    ext i; fin_cases i <;> simp [A, u₁, v₁, h10] <;>
      field_simp
    ring
  · ext i; fin_cases i <;> simp [A, v₂, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [A, u₂, v₂, σ₂, h10] <;>
      field_simp
    ring
  · simp [u₁, u₂, dotProduct, Fin.sum_univ_two]; ring
  · simp [u₁, dotProduct, Fin.sum_univ_two, h10]; field_simp; nlinarith [h2, h5]
  · simp [u₂, dotProduct, Fin.sum_univ_two, h10]; field_simp; nlinarith [h2, h5]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U, u₁, u₂]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V, v₁, v₂]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  · intro i
    rcases i with ⟨i, hi⟩
    have hi' : i < 2 := by simpa using hi
    interval_cases i
    · simp [σ, σ₁]
    · simp [σ, σ₂]
  · rw [h45]; simp only [σ₂]; nlinarith [h5]
  · rw [det_fin_two_of]; norm_num

/-- `l04:ex:svd` (part: general) For square `A` with an SVD, `|det A| = ∏ᵢ σᵢ`, since
`det U = ±1` and `det V = ±1` for orthogonal matrices. -/
theorem abs_det_eq_prod_sigma (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin (min n n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V) :
    |A.det| = ∏ i, σ i ∧ (U.det = 1 ∨ U.det = -1) ∧ (V.det = 1 ∨ V.det = -1) :=
  LinearSystems.abs_det_eq_prod_sigma A U σ V h

set_option linter.flexible false in
set_option maxHeartbeats 1000000 in
-- many concrete matrix computations with square roots
/-- `l04:ex:svdrank1` `A = [1 2; 2 4]`: the second column is twice the first, `r = 1`;
`AᵀA = [5 10; 10 20]`, trace `25`, determinant `0`, eigenvalues `25`, `0`, `σ₁ = 5`, `σ₂ = 0`;
`v₁ = (1,2)/√5`, `v₂ = (2,-1)/√5`, `u₁ = Av₁/5 = (1/(5√5))(5,10) = (1,2)/√5`; `Av₂ = 0`;
`u₂ = (2,-1)/√5` is a unit vector orthogonal to `u₁`; `Σ = diag(5, 0)`, `A = UΣVᵀ = 5u₁v₁ᵀ`;
`𝒩(A) = span{v₂}`, `ℛ(A) = span{u₁}`. -/
theorem svdrank1_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]
    let v₁ : Fin 2 → ℝ := (1 / Real.sqrt 5) • ![1, 2]
    let v₂ : Fin 2 → ℝ := (1 / Real.sqrt 5) • ![2, -1]
    let u₁ : Fin 2 → ℝ := (1 / Real.sqrt 5) • ![1, 2]
    let u₂ : Fin 2 → ℝ := (1 / Real.sqrt 5) • ![2, -1]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r j => ![u₁, u₂] j r
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r j => ![v₁, v₂] j r
    let σ : Fin (min 2 2) → ℝ := fun i => ![5, 0] (Fin.cast (by decide) i)
    (fun i => A i 1) = (2 : ℝ) • (fun i => A i 0) ∧ A.rank = 1 ∧
    Aᵀ * A = !![5, 10; 10, 20] ∧ (Aᵀ * A).trace = 25 ∧ (Aᵀ * A).det = 0 ∧
    (Aᵀ * A).charpoly = (Polynomial.X - Polynomial.C 25) * (Polynomial.X - Polynomial.C 0) ∧
      Real.sqrt 25 = 5 ∧ Real.sqrt 0 = 0 ∧
    (Aᵀ * A) *ᵥ v₁ = (25 : ℝ) • v₁ ∧ (Aᵀ * A) *ᵥ v₂ = (0 : ℝ) • v₂ ∧
    A *ᵥ v₁ = (1 / Real.sqrt 5) • ![5, 10] ∧ u₁ = (1 / 5 : ℝ) • (A *ᵥ v₁) ∧
    (1 / 5 : ℝ) • (A *ᵥ v₁) = (1 / (5 * Real.sqrt 5)) • ![5, 10] ∧ A *ᵥ v₂ = 0 ∧
    u₂ ⬝ᵥ u₂ = 1 ∧ u₁ ⬝ᵥ u₂ = 0 ∧ rectDiag σ = !![5, 0; 0, 0] ∧ IsSVD A U σ V ∧
    A = U * rectDiag σ * Vᵀ ∧ A = (5 : ℝ) • vecMulVec u₁ v₁ ∧
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {v₂} ∧
    LinearMap.range A.mulVecLin = Submodule.span ℝ {u₁} := by
  intro A v₁ v₂ u₁ u₂ U V σ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : Real.sqrt 5 ≠ 0 := by positivity
  have hAtA : Aᵀ * A = !![5, 10; 10, 20] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
  have hS : rectDiag σ = !![5, 0; 0, 0] := ch04c_rectDiag_two 5 0
  have hA : A = U * rectDiag σ * Vᵀ := by
    rw [hS]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, U, V, u₁, u₂, v₁, v₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> nlinarith [h5]
  refine ⟨?_, ?_, hAtA, ?_, ?_, ?_, ?_, Real.sqrt_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hS,
    ⟨?_, ?_, ch04c_antitone_two 5 0 (by norm_num), ?_, hA⟩, hA, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [A]
    norm_num
  · refine ch04c_rank_eq _ ![![1, 2]] (by simp) (fun j => ?_) (fun l => ⟨![1, 0], ?_⟩)
    · fin_cases j
      · exact ⟨![1], by ext i; fin_cases i <;> simp [A]⟩
      · exact ⟨![2], by ext i; fin_cases i <;> simp [A]; norm_num⟩
    · fin_cases l; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hAtA, trace_fin_two]; simp; norm_num
  · rw [hAtA, det_fin_two_of]; norm_num
  · refine ch04c_charpoly_of_det _ _ fun μ => ?_
    rw [hAtA]
    have : μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![5, 10; 10, 20] =
        !![μ - 5, -10; -10, μ - 20] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [this, det_fin_two_of]; simp; ring
  · rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [hAtA]; ext i; fin_cases i <;> simp [v₁, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [hAtA]; ext i; fin_cases i <;> simp [v₂, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [A, v₁, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [A, u₁, v₁] <;> ring
  · ext i; fin_cases i <;> simp [A, v₁] <;>
      field_simp <;> ring
  · ext i; fin_cases i <;> simp [A, v₂, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [u₂, dotProduct, Fin.sum_univ_two]; field_simp; nlinarith [h5]
  · simp [u₁, u₂, dotProduct, Fin.sum_univ_two]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U, u₁, u₂, Matrix.mul_apply, Fin.sum_univ_two]
      <;>
      field_simp <;> nlinarith [h5]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [V, v₁, v₂, Matrix.mul_apply, Fin.sum_univ_two]
      <;>
      field_simp <;> nlinarith [h5]
  · intro i
    rcases i with ⟨i, hi⟩
    have hi' : i < 2 := by simpa using hi
    interval_cases i <;> simp [σ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, u₁, v₁, vecMulVec] <;>
      field_simp <;> nlinarith [h5]
  · ext x
    rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have e0 : x 0 + 2 * x 1 = 0 := by
        simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
      refine ⟨-(Real.sqrt 5 * x 1), ?_⟩
      ext i; fin_cases i
      · simp [v₂]; field_simp; linarith
      · simp [v₂]; field_simp
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [A, v₂, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext y
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Real.sqrt 5 * (x 0 + 2 * x 1), ?_⟩
      ext i; fin_cases i <;> simp [A, u₁, mulVec, dotProduct, Fin.sum_univ_two] <;>
        field_simp
      ring
    · rintro ⟨c, rfl⟩
      refine ⟨![c / Real.sqrt 5, 0], ?_⟩
      ext i; fin_cases i <;> simp [A, u₁, mulVec, dotProduct, Fin.sum_univ_two] <;>
        field_simp

/-- `l04:ex:svdrank1` (part: general) A rank-one matrix is an outer product, exhibited by its SVD:
`A = σ₁u₁v₁ᵀ`. -/
theorem rank_one_svd {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin m) ℝ)
    (σ : Fin (min m n) → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (h : IsSVD A U σ V)
    (hr : A.rank = 1) (h0 : 0 < min m n) :
    A = σ ⟨0, h0⟩ • vecMulVec (fun r => U r ⟨0, (lt_min_iff.mp h0).1⟩)
      (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩) :=
  LinearSystems.rank_one_svd A U σ V h hr h0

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
      Submodule.span ℝ ((fun j r' => V r' j) '' {j : Fin n | r ≤ (j : ℕ)}) :=
  LinearSystems.svd_rank A U σ V h r hrle hr

/-- `l04:def:matnorm` `‖A‖₂ = sup_{x ≠ 0} ‖Ax‖₂/‖x‖₂ = sup_{‖x‖₂ = 1} ‖Ax‖₂` and
`‖A‖_F = (∑ᵢ ∑ⱼ aᵢⱼ²)^{1/2}`.
DECISION: `matNorm2`, `frobNorm`; Euclidean norms as dot products (real `⨆`). -/
theorem matnorm_spec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matNorm2 A = (⨆ x : {x : Fin n → ℝ // x ≠ 0},
      Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1)) / Real.sqrt (x.1 ⬝ᵥ x.1)) ∧
    matNorm2 A = (⨆ x : {x : Fin n → ℝ // x ⬝ᵥ x = 1}, Real.sqrt ((A *ᵥ x.1) ⬝ᵥ (A *ᵥ x.1))) ∧
    frobNorm A = Real.sqrt (∑ i, ∑ j, A i j ^ 2) :=
  LinearSystems.matnorm_spec A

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
        (fun r => V r ⟨0, (lt_min_iff.mp h0).2⟩)) = matNorm2 A :=
  LinearSystems.svd_norms A U σ V h h0

end LinearSystemsBook.Ch04

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems
import LinearSystemsBook.Ch01

/-!
# Chapter 3 (Least Squares Theory)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label.

Conventions (approved for Ch. 1): a vector space is `[AddCommGroup X] [Module ℝ X]`; theorems
"in an inner product space" use Mathlib's `[NormedAddCommGroup X] [InnerProductSpace ℝ X]` with
`⟪x, y⟫_ℝ` and the induced norm `‖x‖ = √⟪x, x⟫` (`Ch01.isInnerProduct_inner`); on `ℝⁿ` the
Euclidean inner product and norm are written as dot products (`x ⬝ᵥ y`, `√(x ⬝ᵥ x)`); dimension is
`(Module.rank ℝ ·).toENat`; orthonormal is `Orthonormal ℝ q`; `C([0,1])` is
`C(Set.Icc 0 1, ℝ)` with integrals of the extension `Set.IccExtend`.

Conventions from Ch. 2: a linear map is a
bundled `X →ₗ[ℝ] Y`; `𝒩`, `ℛ` are `LinearMap.ker`, `LinearMap.range`; rank of a map is
`(Module.rank ℝ (LinearMap.range L)).toENat`, of a matrix `Matrix.rank`; invertible is
`Function.Bijective`.

Conventions added here (DICTIONARY.md):
- on finite-dimensional Mathlib inner product spaces the adjoint `𝒜*` is `LinearMap.adjoint A`
  (the unique adjoint, `adjoint_exists_unique`); self-adjoint is `LinearMap.IsSymmetric`;
- `M^⊥` is `Submodule.orthogonal M` (`Mᗮ`), `M ⊥ N` is `Submodule.IsOrtho M N` (`M ⟂ N`), and
  "`X = M ⊕ N`" is `IsCompl M N`;
- `(𝒜𝒜*)⁻¹` in a formula: any two-sided inverse `G` of the (claimed bijective) map.

Definition added here (library module
`LinearSystems/Foundations/InnerProduct.lean`): `IsAdjoint` (the adjoint relation for inner
products given as functions).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace LinearSystemsBook.Ch03

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

open LinearSystems LinearSystemsBook.Ch01

/-! ### Beyond exact solutions -/

/-- `l03:ex:planar` Too many solutions: the solutions of `x₁ + x₂ = 2` are `(t, 2 - t)`, the squared
norm along the line is `2t² - 4t + 4`, minimized (only) at `t = 1`; `x* = (1, 1)` is the
minimum-norm solution and is orthogonal to the null space `{(t, -t)}` of `x ↦ x₁ + x₂`.
No solution: `x = 1`, `x = 3` has no solution; the residual is `(1 - x)² + (3 - x)² =
2x² - 8x + 10`, minimized (only) at `x* = 2 = (1 + 3)/2`; the residual `(-1, 1)` is orthogonal to
the range `{(x, x)}` of `x ↦ (x, x)`.
DECISION: Euclidean norms as dot products; "minimized at" is stated as a strict inequality away
from the minimizer (minimizer and uniqueness together). -/
theorem planar_example :
    {x : Fin 2 → ℝ | x 0 + x 1 = 2} = Set.range (fun t : ℝ => ![t, 2 - t]) ∧
    (∀ t : ℝ, ![t, 2 - t] ⬝ᵥ ![t, 2 - t] = 2 * t ^ 2 - 4 * t + 4) ∧
    (∀ t : ℝ, t ≠ 1 → 2 * (1 : ℝ) ^ 2 - 4 * 1 + 4 < 2 * t ^ 2 - 4 * t + 4) ∧
    (∀ x : Fin 2 → ℝ, x 0 + x 1 = 2 → x ≠ ![1, 1] →
      (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![1, 1] < x ⬝ᵥ x) ∧
    {x : Fin 2 → ℝ | x 0 + x 1 = 0} = Set.range (fun t : ℝ => ![t, -t]) ∧
    (∀ t : ℝ, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ ![t, -t] = 0) ∧
    (¬∃ x : ℝ, x = 1 ∧ x = 3) ∧
    (∀ x : ℝ, (![1, 3] - ![x, x] : Fin 2 → ℝ) ⬝ᵥ (![1, 3] - ![x, x]) = (1 - x) ^ 2 + (3 - x) ^ 2 ∧
      (1 - x) ^ 2 + (3 - x) ^ 2 = 2 * x ^ 2 - 8 * x + 10) ∧
    (∀ x : ℝ, x ≠ 2 → 2 * (2 : ℝ) ^ 2 - 8 * 2 + 10 < 2 * x ^ 2 - 8 * x + 10) ∧
    (2 : ℝ) = (1 + 3) / 2 ∧
    (![1, 3] - ![2, 2] : Fin 2 → ℝ) = ![-1, 1] ∧
    ∀ x : ℝ, (![-1, 1] : Fin 2 → ℝ) ⬝ᵥ ![x, x] = 0 := by
  refine ⟨?_, fun t => ?_, fun t ht => ?_, fun x hx hne => ?_, ?_, fun t => ?_, ?_,
    fun x => ⟨?_, ?_⟩, fun x hx => ?_, by norm_num, ?_, fun x => ?_⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp
        linarith
    · rintro ⟨t, rfl⟩
      simp
  · simp [dotProduct, Fin.sum_univ_two]
    ring
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 ht)
    nlinarith
  · have h0 : x 0 ≠ 1 := by
      intro h0
      apply hne
      ext i
      fin_cases i
      · simp [h0]
      · simp
        linarith
    have := sq_pos_of_ne_zero (sub_ne_zero.2 h0)
    simp [dotProduct, Fin.sum_univ_two]
    nlinarith
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp
        linarith
    · rintro ⟨t, rfl⟩
      simp
  · simp [dotProduct, Fin.sum_univ_two]
  · rintro ⟨x, h1, h3⟩
    linarith
  · simp [dotProduct, Fin.sum_univ_two]
    ring
  · ring
  · have := sq_pos_of_ne_zero (sub_ne_zero.2 hx)
    nlinarith
  · ext i
    fin_cases i <;> norm_num
  · simp [dotProduct, Fin.sum_univ_two]

/-! ### Adjoint maps -/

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
      A' = ⇑(LinearMap.adjoint A)) :=
  LinearSystems.isAdjoint_iff_adjoint A A'

/-- `l03:pro:adjexists` A linear map between finite-dimensional inner product spaces has exactly
one adjoint, and the adjoint is linear. -/
theorem adjoint_exists_unique {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : X →ₗ[ℝ] Y) :
    (∃! A' : Y → X, IsAdjoint (fun x x' : X => ⟪x, x'⟫_ℝ) (fun y y' : Y => ⟪y, y'⟫_ℝ) A A') ∧
    ∀ A' : Y → X, IsAdjoint (fun x x' : X => ⟪x, x'⟫_ℝ) (fun y y' : Y => ⟪y, y'⟫_ℝ) A A' →
      IsLinearMap ℝ A' :=
  LinearSystems.adjoint_exists_unique A

/-- `l03:ex:adjmatrix` For `A ∈ ℝ^{m×n}` and the Euclidean inner products, `yᵀ(Ax) = (Aᵀy)ᵀx` for
all `x`, `y`, and a map `A' : ℝᵐ → ℝⁿ` is an adjoint of `x ↦ Ax` iff `A'(y) = Aᵀy`: the adjoint
of a matrix is its transpose. -/
theorem adjmatrix_example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ), y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x) ∧
    ∀ A' : (Fin m → ℝ) → Fin n → ℝ,
      IsAdjoint (fun x x' : Fin n → ℝ => x ⬝ᵥ x') (fun y y' : Fin m → ℝ => y ⬝ᵥ y')
        (fun x => A *ᵥ x) A' ↔ A' = fun y => Aᵀ *ᵥ y := by
  have h1 : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ), y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    intro x y
    rw [dotProduct_mulVec, mulVec_transpose]
  refine ⟨h1, fun A' => ⟨fun h => ?_, ?_⟩⟩
  · funext y
    have : ∀ x, (A' y - Aᵀ *ᵥ y) ⬝ᵥ x = 0 := by
      intro x
      have hxy := h x y
      simp only at hxy
      rw [sub_dotProduct, ← hxy, h1]
      ring
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (this _))
  · rintro rfl x y
    exact h1 x y

/-- Helper (no book label, l03:ex:adjweighted): moving a matrix across the dot product,
`(M y) ⬝ z = y ⬝ (Mᵀ z)`. -/
lemma ch03b_mulVec_dotProduct {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ)
    (z : Fin n → ℝ) : (M *ᵥ y) ⬝ᵥ z = y ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Helper (no book label, l03:ex:adjweighted): a symmetric positive definite matrix `W` gives
the inner product `x₁ᵀWx₂`. -/
lemma ch03b_isInnerProduct_weighted {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W)
    (hWpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x)) :
    IsInnerProduct (fun x₁ x₂ : Fin n → ℝ => x₁ ⬝ᵥ (W *ᵥ x₂)) := by
  have hnn : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (W *ᵥ x) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · exact (hWpos x hx).le
  refine ⟨fun x y => ?_, hnn, fun x => ⟨fun h => ?_, ?_⟩, fun x y a => ?_, fun x y z => ?_⟩
  · simp only
    rw [dotProduct_comm, ch03b_mulVec_dotProduct, hW]
  · by_contra hx
    exact (hWpos x hx).ne' h
  · rintro rfl
    simp
  · simp [mulVec_smul, dotProduct_smul]
  · simp [mulVec_add, dotProduct_add]

/-- Helper (no book label, l03:ex:adjweighted): a symmetric positive definite matrix has a unit
determinant. -/
lemma ch03b_isUnit_det_of_pos {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hWpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x)) : IsUnit W.det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨v, hv, hWv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have := hWpos v hv
  simp [hWv] at this

/-- `l03:ex:adjweighted` (part: general) For symmetric `W ∈ ℝ^{n×n}`, `V ∈ ℝ^{m×m}` with
`xᵀWx > 0` (`x ≠ 0`) and `yᵀVy > 0` (`y ≠ 0`): `⟨x₁, x₂⟩_W = x₁ᵀWx₂` and `⟨y₁, y₂⟩_V = y₁ᵀVy₂` are
inner products, `W` is invertible, `⟨y, Ax⟩_V = yᵀVAx = ⟨W⁻¹AᵀVy, x⟩_W`, and the adjoint of
`x ↦ Ax` between the weighted spaces is `y ↦ W⁻¹AᵀVy`.
DECISION: "`W⁻¹`" is guarded by the claim `IsUnit W.det` (it follows from positivity). -/
theorem adjweighted_example {m n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin m) ℝ) (hW : Wᵀ = W) (hV : Vᵀ = V)
    (hWpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (W *ᵥ x))
    (hVpos : ∀ y : Fin m → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (V *ᵥ y)) (A : Matrix (Fin m) (Fin n) ℝ) :
    IsInnerProduct (fun x₁ x₂ : Fin n → ℝ => x₁ ⬝ᵥ (W *ᵥ x₂)) ∧
    IsInnerProduct (fun y₁ y₂ : Fin m → ℝ => y₁ ⬝ᵥ (V *ᵥ y₂)) ∧
    IsUnit W.det ∧
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ), y ⬝ᵥ (V *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((V * A) *ᵥ x)) ∧
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      ((W⁻¹ * Aᵀ * V) *ᵥ y) ⬝ᵥ (W *ᵥ x) = y ⬝ᵥ ((V * A) *ᵥ x)) ∧
    ∀ A' : (Fin m → ℝ) → Fin n → ℝ,
      IsAdjoint (fun x₁ x₂ : Fin n → ℝ => x₁ ⬝ᵥ (W *ᵥ x₂))
        (fun y₁ y₂ : Fin m → ℝ => y₁ ⬝ᵥ (V *ᵥ y₂)) (fun x => A *ᵥ x) A' ↔
      A' = fun y => (W⁻¹ * Aᵀ * V) *ᵥ y := by
  have hdet := ch03b_isUnit_det_of_pos W hWpos
  have hVA : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ), y ⬝ᵥ (V *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((V * A) *ᵥ x) :=
    fun x y => by rw [mulVec_mulVec]
  have hkey : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      ((W⁻¹ * Aᵀ * V) *ᵥ y) ⬝ᵥ (W *ᵥ x) = y ⬝ᵥ ((V * A) *ᵥ x) := by
    intro x y
    rw [ch03b_mulVec_dotProduct, mulVec_mulVec]
    congr 2
    rw [transpose_mul, transpose_mul, transpose_nonsing_inv, hW, hV, transpose_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  refine ⟨ch03b_isInnerProduct_weighted W hW hWpos, ch03b_isInnerProduct_weighted V hV hVpos,
    hdet, hVA, hkey, fun A' => ⟨fun h => ?_, ?_⟩⟩
  · funext y
    set d := A' y - (W⁻¹ * Aᵀ * V) *ᵥ y
    have hd : ∀ x, d ⬝ᵥ (W *ᵥ x) = 0 := by
      intro x
      have hxy := h x y
      simp only at hxy
      rw [sub_dotProduct, ← hxy, hkey, hVA]
      ring
    by_contra hne
    exact (hWpos d (sub_ne_zero.2 hne)).ne' (hd d)
  · rintro rfl x y
    simp only
    rw [hVA, hkey]

/-- `l03:ex:adjweighted` (part: the instance) For `A = [1 2; 0 1]`, `W = diag(2, 1)`,
`V = diag(1, 3)`: `W⁻¹ = diag(½, 1)`, `W⁻¹AᵀV = [½ 0; 2 3]`, which is not `Aᵀ = [1 0; 2 1]`; the
adjoint of `x ↦ Ax` for these weights is multiplication by it; the check
`VA = [1 2; 0 3] = (W⁻¹AᵀV)ᵀW` with `(W⁻¹AᵀV)ᵀ = [½ 2; 0 3]`, so
`yᵀVAx = yᵀ(W⁻¹AᵀV)ᵀWx` for all `x`, `y`. -/
theorem adjweighted_values :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 3]
    W⁻¹ = !![1 / 2, 0; 0, 1] ∧
    W⁻¹ * Aᵀ * V = !![1 / 2, 0; 2, 3] ∧
    Aᵀ = !![1, 0; 2, 1] ∧ W⁻¹ * Aᵀ * V ≠ Aᵀ ∧
    (∀ A' : (Fin 2 → ℝ) → Fin 2 → ℝ,
      IsAdjoint (fun x₁ x₂ : Fin 2 → ℝ => x₁ ⬝ᵥ (W *ᵥ x₂))
        (fun y₁ y₂ : Fin 2 → ℝ => y₁ ⬝ᵥ (V *ᵥ y₂)) (fun x => A *ᵥ x) A' ↔
      A' = fun y => !![1 / 2, 0; 2, 3] *ᵥ y) ∧
    V * A = !![1, 2; 0, 3] ∧
    (W⁻¹ * Aᵀ * V)ᵀ = !![1 / 2, 2; 0, 3] ∧
    (W⁻¹ * Aᵀ * V)ᵀ * W = !![1, 2; 0, 3] ∧
    ∀ x y : Fin 2 → ℝ, y ⬝ᵥ ((V * A) *ᵥ x) = y ⬝ᵥ (((W⁻¹ * Aᵀ * V)ᵀ * W) *ᵥ x) := by
  intro A W V
  have hWi : W⁻¹ = !![1 / 2, 0; 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hB : W⁻¹ * Aᵀ * V = !![1 / 2, 0; 2, 3] := by
    rw [hWi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, V, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hpos : ∀ (a b : ℝ), 0 < a → 0 < b → ∀ x : Fin 2 → ℝ, x ≠ 0 →
      0 < x ⬝ᵥ (!![a, 0; 0, b] *ᵥ x) := by
    intro a b ha hb x hx
    have h2 : x ⬝ᵥ (!![a, 0; 0, b] *ᵥ x) = a * x 0 ^ 2 + b * x 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, mulVec]
      ring
    rw [h2]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i <;> simp [h0, h1]
      have := sq_pos_of_ne_zero h1
      have := sq_nonneg (x 0)
      positivity
    · have := sq_pos_of_ne_zero h0
      have := sq_nonneg (x 1)
      positivity
  have hadj := (adjweighted_example W V (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (hpos 2 1 (by norm_num) (by norm_num))
    (hpos 1 3 (by norm_num) (by norm_num)) A).2.2.2.2.2
  have hBt : (W⁻¹ * Aᵀ * V)ᵀ = !![1 / 2, 2; 0, 3] := by
    rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hBW : (W⁻¹ * Aᵀ * V)ᵀ * W = !![1, 2; 0, 3] := by
    rw [hBt]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [W, Matrix.mul_apply, Fin.sum_univ_two]
  have hVA : V * A = !![1, 2; 0, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hAt : Aᵀ = !![1, 0; 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨hWi, hB, hAt, ?_, fun A' => ?_, hVA, hBt, hBW, fun x y => by rw [hVA, hBW]⟩
  · rw [hB, hAt]
    intro h
    have := congrFun (congrFun h 0) 0
    norm_num at this
  · rw [hadj A', hB]

/-- Helper (no book label, l03:ex:adjint): two integrands that agree on `[0, 1]` have the same
integral over `[0, 1]`. -/
lemma ch03b_integral_congr_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f h : ℝ → E}
    (hfh : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = h t) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in (0 : ℝ)..1, h t :=
  intervalIntegral.integral_congr fun t ht => hfh t (by rwa [Set.uIcc_of_le zero_le_one] at ht)

/-- Helper (no book label, l03:ex:adjint): the `i`-th component of an integral of a continuous
`ℝᵏ`-valued function is the integral of its `i`-th component. -/
lemma ch03b_integral_apply {k : ℕ} {f : ℝ → Fin k → ℝ} (hf : Continuous f) (a b : ℝ)
    (i : Fin k) : (∫ t in a..b, f t) i = ∫ t in a..b, f t i :=
  ((ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
    (hf.intervalIntegrable a b)).symm

/-- Helper (no book label, l03:ex:adjint): a dot product commutes with the integral of a
continuous `ℝᵏ`-valued function. -/
lemma ch03b_dotProduct_integral {k : ℕ} (z : Fin k → ℝ) {f : ℝ → Fin k → ℝ} (hf : Continuous f)
    (a b : ℝ) : z ⬝ᵥ (∫ t in a..b, f t) = ∫ t in a..b, z ⬝ᵥ f t := by
  simp only [dotProduct, ch03b_integral_apply hf]
  rw [intervalIntegral.integral_finsetSum]
  · simp [intervalIntegral.integral_const_mul]
  · intro i _
    exact (continuous_const.mul ((continuous_apply i).comp hf)).intervalIntegrable a b

/-- `l03:ex:adjint` For `X = C([0,1], ℝ)` with `⟨u, v⟩ = ∫₀¹ u v`, `Y = ℝⁿ` (Euclidean) and a
continuous `g : [0,1] → ℝⁿ`: `𝓛(u) = ∫₀¹ g(t)u(t) dt` is linear; `zᵀ𝓛(u) = ∫₀¹ (g(t)ᵀz) u(t) dt`;
the signal `t ↦ g(t)ᵀz` is continuous; a map `𝓛' : ℝⁿ → C([0,1])` is an adjoint of `𝓛` iff
`𝓛'(z)(t) = g(t)ᵀz`; and then `𝓛𝓛'(z) = (∫₀¹ g(t)g(t)ᵀ dt) z`.
DECISION: `C([0,1])` and its `L₂` inner product as in `Ch01.ipfun_example` (`C(Set.Icc 0 1, ℝ)`,
`Set.IccExtend`); `g` is `C(Set.Icc 0 1, ℝⁿ)`; the matrix `∫ g gᵀ` is written entrywise. -/
theorem adjint_example (n : ℕ) (g : C(Set.Icc (0 : ℝ) 1, Fin n → ℝ)) :
    let ext : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun f => Set.IccExtend (zero_le_one' ℝ) f
    let gx : ℝ → Fin n → ℝ := Set.IccExtend (zero_le_one' ℝ) g
    let ipX : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ :=
      fun u v => ∫ t in (0 : ℝ)..1, ext u t * ext v t
    let L : C(Set.Icc (0 : ℝ) 1, ℝ) → Fin n → ℝ := fun u => ∫ t in (0 : ℝ)..1, ext u t • gx t
    IsLinearMap ℝ L ∧
    (∀ (z : Fin n → ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)),
      z ⬝ᵥ L u = ∫ t in (0 : ℝ)..1, (gx t ⬝ᵥ z) * ext u t) ∧
    (∀ z : Fin n → ℝ, ∃ v : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ t, v t = g t ⬝ᵥ z) ∧
    (∀ L' : (Fin n → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ),
      IsAdjoint ipX (fun z z' : Fin n → ℝ => z ⬝ᵥ z') L L' ↔ ∀ z t, L' z t = g t ⬝ᵥ z) ∧
    ∀ L' : (Fin n → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ),
      IsAdjoint ipX (fun z z' : Fin n → ℝ => z ⬝ᵥ z') L L' →
      ∀ z, L (L' z) = (Matrix.of fun i j => ∫ t in (0 : ℝ)..1, gx t i * gx t j) *ᵥ z := by
  intro ext gx ipX L
  have hext : ∀ u, Continuous (ext u) := fun u => u.continuous.Icc_extend'
  have hgx : Continuous gx := g.continuous.Icc_extend'
  have hcont : ∀ u, Continuous fun t => ext u t • gx t := fun u => (hext u).smul hgx
  have hii : ∀ u v, IntervalIntegrable (fun t => ext u t * ext v t) volume 0 1 :=
    fun u v => ((hext u).mul (hext v)).intervalIntegrable 0 1
  have hextv : ∀ u (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), ext u t = u ⟨t, ht⟩ :=
    fun u t ht => Set.IccExtend_of_mem _ _ ht
  have hgxv : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), gx t = g ⟨t, ht⟩ :=
    fun t ht => Set.IccExtend_of_mem _ _ ht
  have hadd : ∀ u v t, ext (u + v) t = ext u t + ext v t := fun u v t => by
    simp [ext, Set.IccExtend_apply]
  have hsub : ∀ u v t, ext (u - v) t = ext u t - ext v t := fun u v t => by
    simp [ext, Set.IccExtend_apply]
  have hsmul : ∀ (c : ℝ) u t, ext (c • u) t = c * ext u t := fun c u t => by
    simp [ext, Set.IccExtend_apply]
  have hdot : ∀ (z : Fin n → ℝ) (u : C(Set.Icc (0 : ℝ) 1, ℝ)),
      z ⬝ᵥ L u = ∫ t in (0 : ℝ)..1, (gx t ⬝ᵥ z) * ext u t := by
    intro z u
    simp only [L]
    rw [ch03b_dotProduct_integral z (hcont u)]
    congr 1
    funext t
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring
  let V : (Fin n → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) := fun z =>
    ⟨fun t => g t ⬝ᵥ z, g.continuous.dotProduct continuous_const⟩
  have key : ∀ L' : (Fin n → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ), (∀ z t, L' z t = g t ⬝ᵥ z) →
      ∀ z u, ipX (L' z) u = z ⬝ᵥ L u := by
    intro L' hL' z u
    rw [hdot]
    refine ch03b_integral_congr_Icc fun t ht => ?_
    rw [hextv _ t ht, hL', hgxv t ht]
  have hiff : ∀ L' : (Fin n → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ),
      IsAdjoint ipX (fun z z' : Fin n → ℝ => z ⬝ᵥ z') L L' ↔ ∀ z t, L' z t = g t ⬝ᵥ z := by
    intro L'
    constructor
    · intro hadj z t
      set w := L' z - V z with hw
      have hw0 : ipX w w = 0 := by
        have h1 : ipX w w = ipX (L' z) w - ipX (V z) w := by
          simp only [ipX]
          rw [← intervalIntegral.integral_sub (hii _ _) (hii _ _)]
          congr 1
          funext s
          rw [hw, hsub]
          ring
        have h2 := hadj w z
        simp only at h2
        rw [h1, ← h2, key V (fun _ _ => rfl)]
        ring
      have h0 := l01_eq_zero_of_integral_eq_zero ((hext w).mul (hext w))
        (fun t => mul_self_nonneg _) hw0 t t.2
      have h3 : w t = 0 := by
        rw [Pi.mul_apply, hextv w t t.2] at h0
        exact mul_self_eq_zero.1 h0
      rw [hw, ContinuousMap.sub_apply, sub_eq_zero] at h3
      exact h3
    · intro hL' u z
      exact (key L' hL' z u).symm
  refine ⟨⟨fun u v => ?_, fun c u => ?_⟩, hdot, fun z => ⟨V z, fun t => rfl⟩, hiff,
    fun L' hadj z => ?_⟩
  · simp only [L, hadd, add_smul]
    exact intervalIntegral.integral_add ((hcont u).intervalIntegrable 0 1)
      ((hcont v).intervalIntegrable 0 1)
  · simp only [L, hsmul, mul_smul]
    exact intervalIntegral.integral_smul c _
  · have hL' := (hiff L').1 hadj
    ext i
    simp only [L]
    rw [ch03b_integral_apply (hcont _)]
    simp only [mulVec, dotProduct, Matrix.of_apply, ← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum]
    · refine ch03b_integral_congr_Icc fun t ht => ?_
      rw [Pi.smul_apply, smul_eq_mul, hextv _ t ht, hL', ← hgxv t ht, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro j _
      exact ((((continuous_apply i).comp hgx).mul ((continuous_apply j).comp hgx)).mul
        continuous_const).intervalIntegrable 0 1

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
    LinearMap.adjoint (LinearMap.adjoint A) = A :=
  LinearSystems.adjoint_props A B C α

/-- `l03:def:selfadjoint` A linear `A : X → X` on a finite-dimensional inner product space is
self-adjoint (`A* = A`) iff `⟪y, A x⟫ = ⟪A y, x⟫` for all `x`, `y`, iff Mathlib's
`LinearMap.IsSymmetric A`.
DECISION: drafts write self-adjoint as `LinearMap.IsSymmetric`; this theorem is the match. -/
theorem isSelfAdjoint_iff_book {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) :
    (LinearMap.adjoint A = A ↔ ∀ x y, ⟪y, A x⟫_ℝ = ⟪A y, x⟫_ℝ) ∧
    (A.IsSymmetric ↔ LinearMap.adjoint A = A) :=
  LinearSystems.isSelfAdjoint_iff_book A

/-! ### The four fundamental subspaces -/

/-- `l03:def:orthcomp` For a subspace `M` of an inner product space, `x ∈ M^⊥` iff `⟪x, m⟫ = 0` for
all `m ∈ M`; subspaces `M`, `N` are orthogonal iff `⟪m, n⟫ = 0` for all `m ∈ M`, `n ∈ N`.
DECISION: drafts use Mathlib's `Mᗮ` (`Submodule.orthogonal`) and `M ⟂ N` (`Submodule.IsOrtho`);
this theorem is the match. -/
theorem orthogonal_eq_book {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (M : Submodule ℝ X) :
    (∀ x : X, x ∈ Mᗮ ↔ ∀ m ∈ M, ⟪x, m⟫_ℝ = 0) ∧
    ∀ N : Submodule ℝ X, M ⟂ N ↔ ∀ m ∈ M, ∀ n ∈ N, ⟪m, n⟫_ℝ = 0 :=
  LinearSystems.orthogonal_eq_book M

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
    Mᗮᗮ = M :=
  LinearSystems.orthogonal_props M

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
    LinearMap.range (LinearMap.adjoint A ∘ₗ A) = LinearMap.range (LinearMap.adjoint A) :=
  LinearSystems.fundamental_subspaces A

/-- Helper (no book label, l03:ex:foursub): the `ℕ∞`-dimension of a subspace of `ℝᵏ` is its
`finrank`. -/
lemma ch03b_toENat_rank {k : ℕ} (S : Submodule ℝ (Fin k → ℝ)) :
    (Module.rank ℝ S).toENat = Module.finrank ℝ S := by
  rw [← Module.finrank_eq_rank]
  simp

/-- `l03:ex:foursub` For `A = [1 1 0; 0 1 1] : ℝ³ → ℝ²`: `Aᵀ = [1 0; 1 1; 0 1]`;
`𝒩(A) = span{(1, -1, 1)}`, `ℛ(Aᵀ) = span{(1, 1, 0), (0, 1, 1)}`, of dimensions `1 + 2 = 3`, with
`(1, -1, 1)` orthogonal to both columns of `Aᵀ`; `ℛ(A) = ℝ²` and `𝒩(Aᵀ) = {0}`;
`AAᵀ = [2 1; 1 2]` and `AᵀA = [1 1 0; 1 2 1; 0 1 1]`, both symmetric; `det(AAᵀ) = 3`,
`𝒩(AAᵀ) = {0}`, `ℛ(AAᵀ) = ℝ²`; `AᵀA` annihilates `(1, -1, 1)`, has rank 2, `𝒩(AᵀA) = 𝒩(A)` and
`ℛ(AᵀA) = ℛ(Aᵀ)`. -/
theorem foursub_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1]
    Aᵀ = !![1, 0; 1, 1; 0, 1] ∧
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {![1, -1, 1]} ∧
    LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ {![1, 1, 0], ![0, 1, 1]} ∧
    (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat = 1 ∧
    (Module.rank ℝ (LinearMap.range Aᵀ.mulVecLin)).toENat = 2 ∧
    (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat +
      (Module.rank ℝ (LinearMap.range Aᵀ.mulVecLin)).toENat = 3 ∧
    (![1, -1, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 1, 0] = 0 ∧ (![1, -1, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 1] = 0 ∧
    LinearMap.range A.mulVecLin = ⊤ ∧ LinearMap.ker Aᵀ.mulVecLin = ⊥ ∧
    A * Aᵀ = !![2, 1; 1, 2] ∧ Aᵀ * A = !![1, 1, 0; 1, 2, 1; 0, 1, 1] ∧
    (A * Aᵀ)ᵀ = A * Aᵀ ∧ (Aᵀ * A)ᵀ = Aᵀ * A ∧
    (A * Aᵀ).det = 3 ∧ LinearMap.ker (A * Aᵀ).mulVecLin = ⊥ ∧
    LinearMap.range (A * Aᵀ).mulVecLin = ⊤ ∧
    (Aᵀ * A) *ᵥ ![1, -1, 1] = 0 ∧ (Aᵀ * A).rank = 2 ∧
    LinearMap.ker (Aᵀ * A).mulVecLin = LinearMap.ker A.mulVecLin ∧
    LinearMap.range (Aᵀ * A).mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
  intro A
  have hAx : ∀ x : Fin 3 → ℝ, A *ᵥ x = ![x 0 + x 1, x 1 + x 2] := by
    intro x
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
  have hAt : Aᵀ = !![1, 0; 1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hAtc : ∀ c : Fin 2 → ℝ, Aᵀ *ᵥ c = c 0 • ![1, 1, 0] + c 1 • ![0, 1, 1] := by
    intro c
    rw [hAt]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hAAt : A * Aᵀ = !![2, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two, tail_cons, head_cons]
  have hdet : (A * Aᵀ).det = 3 := by
    rw [hAAt, Matrix.det_fin_two_of]
    norm_num
  have hdetu : IsUnit (A * Aᵀ).det := by
    rw [hdet]
    norm_num
  have hrankA : A.rank = 2 := by
    rw [← Matrix.rank_self_mul_transpose]
    simp [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 hdetu)]
  have hker : LinearMap.ker A.mulVecLin = Submodule.span ℝ {![1, -1, 1]} := by
    ext x
    rw [LinearMap.mem_ker, mulVecLin_apply, hAx, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp
        linarith
      · simp [cons_val_two, tail_cons, head_cons]
        linarith
    · rintro ⟨a, rfl⟩
      ext i
      fin_cases i <;> simp [cons_val_two, tail_cons, head_cons]
  have hrange : LinearMap.range Aᵀ.mulVecLin = Submodule.span ℝ {![1, 1, 0], ![0, 1, 1]} := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_span_pair]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c 0, c 1, by rw [mulVecLin_apply, hAtc]⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨![a, b], ?_⟩
      rw [mulVecLin_apply, hAtc]
      simp
  have hrk1 : (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat = 1 := by
    rw [ch03b_toENat_rank, hker, finrank_span_singleton]
    · rfl
    · intro h
      have := congrFun h 0
      simp at this
  have hrk2 : (Module.rank ℝ (LinearMap.range Aᵀ.mulVecLin)).toENat = 2 := by
    rw [ch03b_toENat_rank]
    have : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = Aᵀ.rank := rfl
    rw [this, Matrix.rank_transpose, hrankA]
    rfl
  have hAtA : Aᵀ * A = !![1, 1, 0; 1, 2, 1; 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hrankAtA : (Aᵀ * A).rank = 2 := by
    rw [Matrix.rank_transpose_mul_self, hrankA]
  refine ⟨hAt, hker, hrange, hrk1, hrk2, by rw [hrk1, hrk2]; rfl, ?_, ?_, ?_, ?_, hAAt, hAtA,
    by rw [transpose_mul, transpose_transpose], by rw [transpose_mul, transpose_transpose], hdet,
    ?_, ?_, ?_, hrankAtA, Matrix.ker_mulVecLin_transpose_mul_self A, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · refine LinearMap.range_eq_top.2 fun y => ⟨![y 0, 0, y 1], ?_⟩
    rw [mulVecLin_apply, hAx]
    ext i
    fin_cases i <;> simp [cons_val_two, tail_cons, head_cons]
  · refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    rw [mulVecLin_apply, hAtc] at hc
    have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    ext i
    fin_cases i
    · simpa using h0
    · simpa [cons_val_two, tail_cons, head_cons] using h2
  · refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    by_contra hne
    have := (Matrix.exists_mulVec_eq_zero_iff (M := A * Aᵀ)).1
      ⟨c, hne, by rwa [Matrix.mulVecLin_apply] at hc⟩
    rw [hdet] at this
    norm_num at this
  · refine LinearMap.range_eq_top.2 fun y => ⟨(A * Aᵀ)⁻¹ *ᵥ y, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetu, one_mulVec]
  · rw [hAtA]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, cons_val_two, tail_cons,
      head_cons]
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro x ⟨c, rfl⟩
      refine ⟨A *ᵥ c, ?_⟩
      simp
    · change (Aᵀ * A).rank = Aᵀ.rank
      rw [hrankAtA, Matrix.rank_transpose, hrankA]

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
    (Function.Injective A ↔ Function.Bijective (LinearMap.adjoint A ∘ₗ A)) :=
  LinearSystems.rank_adjoint A

/-! ### Minimum-norm solutions -/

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
          ‖LinearMap.adjoint A (G y)‖ < ‖x'‖ :=
  LinearSystems.min_norm_solution A hA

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
    A * Ap = 1 :=
  LinearSystems.right_inverse A hmn hA

/-- `l03:ex:minnormnum` For `A = [1 1 0; 0 1 1]` and `y = (1, 2)`: `A` has full row rank;
`AAᵀ = [2 1; 1 2]`, `(AAᵀ)⁻¹ = ⅓[2 -1; -1 2]`; `z = (AAᵀ)⁻¹y = (0, 1)`; `x* = Aᵀz = (0, 1, 1)`,
`Ax* = y`, `‖x*‖² = 2`. The solutions are exactly `x* + t(1, -1, 1)`, with
`‖x‖² = t² + (1 - t)² + (1 + t)² = 3t² + 2`, minimized (only) at `t = 0` with value 2;
`x* ⊥ (1, -1, 1)`; so every other solution has larger norm. -/
theorem minnormnum_example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1]
    let y : Fin 2 → ℝ := ![1, 2]
    let xs : Fin 3 → ℝ := ![0, 1, 1]
    let v : Fin 3 → ℝ := ![1, -1, 1]
    A.rank = 2 ∧ A * Aᵀ = !![2, 1; 1, 2] ∧ (A * Aᵀ)⁻¹ = (1 / 3 : ℝ) • !![2, -1; -1, 2] ∧
    (A * Aᵀ)⁻¹ *ᵥ y = ![0, 1] ∧ Aᵀ *ᵥ ![0, 1] = xs ∧ A *ᵥ xs = y ∧ xs ⬝ᵥ xs = 2 ∧
    (∀ x : Fin 3 → ℝ, A *ᵥ x = y ↔ ∃ t : ℝ, x = xs + t • v) ∧
    (∀ t : ℝ, (xs + t • v) ⬝ᵥ (xs + t • v) = t ^ 2 + (1 - t) ^ 2 + (1 + t) ^ 2 ∧
      t ^ 2 + (1 - t) ^ 2 + (1 + t) ^ 2 = 3 * t ^ 2 + 2) ∧
    (∀ t : ℝ, t ≠ 0 → (2 : ℝ) < 3 * t ^ 2 + 2) ∧
    xs ⬝ᵥ v = 0 ∧
    ∀ x : Fin 3 → ℝ, A *ᵥ x = y → x ≠ xs → xs ⬝ᵥ xs < x ⬝ᵥ x := by
  intro A y xs v
  have hAx : ∀ x : Fin 3 → ℝ, A *ᵥ x = ![x 0 + x 1, x 1 + x 2] := by
    intro x
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three]
  have hAAt : A * Aᵀ = !![2, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, cons_val_two, tail_cons, head_cons]
  have hinv : (A * Aᵀ)⁻¹ = (1 / 3 : ℝ) • !![2, -1; -1, 2] := by
    rw [hAAt]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : A.rank = 2 := by
    rw [← Matrix.rank_self_mul_transpose, hAAt]
    have hu : IsUnit (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
      norm_num
    simp [Matrix.rank_of_isUnit _ hu]
  have hsol : ∀ x : Fin 3 → ℝ, A *ᵥ x = y ↔ ∃ t : ℝ, x = xs + t • v := by
    intro x
    rw [hAx]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [y] at h0 h1
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i
      · simp [xs, v]
      · simp [xs, v]
        linarith
      · simp [xs, v]
        linarith
    · rintro ⟨t, rfl⟩
      ext i
      fin_cases i
      · norm_num [xs, v, y]
      · norm_num [xs, v, y, cons_val_two, tail_cons, head_cons]
        ring
  have hnorm : ∀ t : ℝ, (xs + t • v) ⬝ᵥ (xs + t • v) = t ^ 2 + (1 - t) ^ 2 + (1 + t) ^ 2 := by
    intro t
    simp [xs, v, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨hrank, hAAt, hinv, ?_, ?_, ?_, ?_, hsol, fun t => ⟨hnorm t, by ring⟩, fun t ht => ?_,
    ?_, fun x hx hne => ?_⟩
  · rw [hinv]
    ext i
    fin_cases i <;> norm_num [y, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i
    fin_cases i <;> simp [A, xs, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hAx]
    ext i
    fin_cases i <;> norm_num [xs, y, cons_val_two, tail_cons, head_cons]
  · simp [xs, dotProduct, Fin.sum_univ_three]
    norm_num
  · have := sq_pos_of_ne_zero ht
    linarith
  · simp [xs, v, dotProduct, Fin.sum_univ_three]
  · obtain ⟨t, rfl⟩ := (hsol x).1 hx
    have ht : t ≠ 0 := by
      rintro rfl
      simp at hne
    have h2 : xs ⬝ᵥ xs = 2 := by
      simp [xs, dotProduct, Fin.sum_univ_three]
      norm_num
    rw [hnorm, h2]
    have := sq_pos_of_ne_zero ht
    nlinarith

/-- Helper (no book label, l03:ex:minenergy, l03:ex:lsfun): the integral over `[0, 1]` of a
polynomial of degree at most four. -/
lemma ch03b_integral_poly4 (a b c d e : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) =
      a + b / 2 + c / 3 + d / 4 + e / 5 := by
  have hi : ∀ (k : ℕ) (r : ℝ), IntervalIntegrable (fun t : ℝ => r * t ^ k) volume 0 1 :=
    fun k r => (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun t : ℝ => b * t) volume 0 1 := by simpa using hi 1 b
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  all_goals first
    | exact hi _ _
    | exact h1
    | exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

/-- Helper (no book label, l03:ex:minenergy, l03:ex:lsfun): the integral over `[0, 1]` of a
function that agrees on `[0, 1]` with a polynomial of degree at most four. -/
lemma ch03b_integral_eq_poly4 {f : ℝ → ℝ} (a b c d e : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4) :
    ∫ t in (0 : ℝ)..1, f t = a + b / 2 + c / 3 + d / 4 + e / 5 := by
  rw [ch03b_integral_congr_Icc hf, ch03b_integral_poly4]

/-- `l03:ex:minenergy` A unit-mass cart `q̈ = u` on `[0, 1]` from rest at the origin has
`q̇(1) = ∫₀¹ u` and `q(1) = ∫₀¹ q̇(s) ds = ∫₀¹ ∫₀ˢ u(t) dt ds = ∫₀¹ (1 - t)u(t) dt`, so
`(q(1), q̇(1)) = 𝓛(u)` for `g(t) = (1 - t, 1)`. Infinitely many inputs reach `(1, 0)`. The adjoint
`𝓛*(z)(t) = g(t)ᵀz` (`l03:ex:adjint`) gives `𝓛𝓛* = ∫₀¹ g gᵀ = [⅓ ½; ½ 1]`, `det = ⅓ - ¼ = 1/12`,
`(𝓛𝓛*)⁻¹ = [12 -6; -6 4]`;
`z = (𝓛𝓛*)⁻¹(1, 0) = (12, -6)`; `u* = 𝓛*(z)`, `u*(t) = g(t)ᵀz = 6 - 12t`; the constraints
`∫₀¹ (1 - t)(6 - 12t) = 1`, `∫₀¹ (6 - 12t) = 0` hold; the energy `∫₀¹ (6 - 12t)² = 12` equals
`zᵀ(𝓛𝓛*)z = (1, 0)(𝓛𝓛*)⁻¹(1, 0)ᵀ`; and `u*` is the minimum-energy input: every other continuous
input with `𝓛(u) = (1, 0)` has larger energy.
DECISION: inputs `u ∈ C([0,1])` as in `l03:ex:adjint`; the cart is any `q`, `q̇` on `[0, 1]` with
the one-sided derivatives `q' = q̇`, `q̇' = u` within `[0, 1]` (no ODE existence is needed);
`𝓛𝓛*` is the matrix `∫ g gᵀ` of `adjint_example`. -/
theorem minenergy_example :
    let ext : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun f => Set.IccExtend (zero_le_one' ℝ) f
    let g : ℝ → Fin 2 → ℝ := fun t => ![1 - t, 1]
    let L : C(Set.Icc (0 : ℝ) 1, ℝ) → Fin 2 → ℝ := fun u => ∫ t in (0 : ℝ)..1, ext u t • g t
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => ∫ t in (0 : ℝ)..1, g t i * g t j
    (∀ (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (q qd : ℝ → ℝ), q 0 = 0 → qd 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (qd t) (Set.Icc 0 1) t ∧
        HasDerivWithinAt qd (ext u t) (Set.Icc 0 1) t) →
      qd 1 = (∫ t in (0 : ℝ)..1, ext u t) ∧ q 1 = (∫ t in (0 : ℝ)..1, qd t) ∧
      (∫ t in (0 : ℝ)..1, qd t) = (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ext u t) ∧
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ext u t) = (∫ t in (0 : ℝ)..1, (1 - t) * ext u t) ∧
      ![q 1, qd 1] = L u) ∧
    {u : C(Set.Icc (0 : ℝ) 1, ℝ) | L u = ![1, 0]}.Infinite ∧
    (∀ L' : (Fin 2 → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ), (∀ z t, L' z t = g t ⬝ᵥ z) →
      IsAdjoint (fun u v : C(Set.Icc (0 : ℝ) 1, ℝ) => ∫ t in (0 : ℝ)..1, ext u t * ext v t)
        (fun z z' : Fin 2 → ℝ => z ⬝ᵥ z') L L' ∧
      (∀ z, L (L' z) = G *ᵥ z) ∧ ∀ t, L' ![12, -6] t = 6 - 12 * (t : ℝ)) ∧
    G = !![1 / 3, 1 / 2; 1 / 2, 1] ∧ G.det = 1 / 3 - 1 / 4 ∧ G.det = 1 / 12 ∧
    G⁻¹ = !![12, -6; -6, 4] ∧ G⁻¹ *ᵥ ![1, 0] = ![12, -6] ∧
    (∀ t : ℝ, g t ⬝ᵥ ![12, -6] = 6 - 12 * t) ∧
    (∫ t in (0 : ℝ)..1, (1 - t) * (6 - 12 * t)) = 1 ∧ (∫ t in (0 : ℝ)..1, (6 - 12 * t)) = 0 ∧
    (∫ t in (0 : ℝ)..1, (6 - 12 * t) ^ 2) = 12 ∧
    (![12, -6] : Fin 2 → ℝ) ⬝ᵥ (G *ᵥ ![12, -6]) = 12 ∧
    (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (G⁻¹ *ᵥ ![1, 0]) = 12 ∧
    ∀ us : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t, us t = 6 - 12 * (t : ℝ)) →
      L us = ![1, 0] ∧
      ∀ u : C(Set.Icc (0 : ℝ) 1, ℝ), L u = ![1, 0] → u ≠ us →
        (∫ t in (0 : ℝ)..1, ext us t ^ 2) < ∫ t in (0 : ℝ)..1, ext u t ^ 2 := by
  intro ext g L G
  have hext : ∀ u, Continuous (ext u) := fun u => u.continuous.Icc_extend'
  have hextv : ∀ u (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), ext u t = u ⟨t, ht⟩ :=
    fun u t ht => Set.IccExtend_of_mem _ _ ht
  have hg : Continuous g := by fun_prop
  have hcont : ∀ u, Continuous fun t => ext u t • g t := fun u => (hext u).smul hg
  have hL : ∀ u, L u = ![∫ t in (0 : ℝ)..1, (1 - t) * ext u t, ∫ t in (0 : ℝ)..1, ext u t] := by
    intro u
    ext i
    simp only [L]
    rw [ch03b_integral_apply (hcont u)]
    fin_cases i
    · simp [g, mul_comm]
    · simp [g]
  -- the integrals of `(1 - t) u` and `u` determine `L u`
  have hL0 : ∀ u, L u = ![1, 0] →
      (∫ t in (0 : ℝ)..1, (1 - t) * ext u t) = 1 ∧ ∫ t in (0 : ℝ)..1, ext u t = 0 := by
    intro u hu
    rw [hL] at hu
    exact ⟨by simpa using congrFun hu 0, by simpa using congrFun hu 1⟩
  have hLof : ∀ u, (∫ t in (0 : ℝ)..1, (1 - t) * ext u t) = 1 → ∫ t in (0 : ℝ)..1, ext u t = 0 →
      L u = ![1, 0] := by
    intro u h1 h0
    rw [hL, h1, h0]
  -- the cart
  have hcart : ∀ (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (q qd : ℝ → ℝ), q 0 = 0 → qd 0 = 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q (qd t) (Set.Icc 0 1) t ∧
        HasDerivWithinAt qd (ext u t) (Set.Icc 0 1) t) →
      qd 1 = (∫ t in (0 : ℝ)..1, ext u t) ∧ q 1 = (∫ t in (0 : ℝ)..1, qd t) ∧
      (∫ t in (0 : ℝ)..1, qd t) = (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ext u t) ∧
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ext u t) = (∫ t in (0 : ℝ)..1, (1 - t) * ext u t) ∧
      ![q 1, qd 1] = L u := by
    intro u q qd hq0 hqd0 hder
    have hqdc : ContinuousOn qd (Set.Icc 0 1) := fun t ht => (hder t ht).2.continuousWithinAt
    have hqc : ContinuousOn q (Set.Icc 0 1) := fun t ht => (hder t ht).1.continuousWithinAt
    have hqd_s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..s, ext u t = qd s := by
      intro s hs
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hqdc.mono (Set.Icc_subset_Icc le_rfl hs.2))
        (fun x hx => (hder x ⟨hx.1.le, hx.2.le.trans hs.2⟩).2.hasDerivAt
          (Icc_mem_nhds hx.1 (hx.2.trans_le hs.2)))
        ((hext u).intervalIntegrable 0 s), hqd0, sub_zero]
    have h1 : qd 1 = ∫ t in (0 : ℝ)..1, ext u t :=
      (hqd_s 1 (Set.right_mem_Icc.2 zero_le_one)).symm
    have h2 : q 1 = ∫ t in (0 : ℝ)..1, qd t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hqc
        (fun x hx => (hder x (Set.Ioo_subset_Icc_self hx)).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
        (hqdc.intervalIntegrable_of_Icc zero_le_one), hq0, sub_zero]
    have h3 : (∫ t in (0 : ℝ)..1, qd t) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ext u t :=
      ch03b_integral_congr_Icc fun s hs => (hqd_s s hs).symm
    have h4 : (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, ext u t) =
        ∫ t in (0 : ℝ)..1, (1 - t) * ext u t := by
      set F : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, ext u t with hFdef
      have hF : ∀ s, HasDerivAt F (ext u s) s :=
        fun s => ((hext u).integral_hasStrictDerivAt 0 s).hasDerivAt
      have hFc : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
      have hH : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s => (s - 1) * F s) (1 * F s + (s - 1) * ext u s) s :=
        fun s _ => ((hasDerivAt_id s).sub_const 1).mul (hF s)
      have hI1 : IntervalIntegrable (fun s => 1 * F s + (s - 1) * ext u s) volume 0 1 :=
        ((continuous_const.mul hFc).add
          ((continuous_id.sub continuous_const).mul (hext u))).intervalIntegrable 0 1
      have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hI1
      have hF0 : F 0 = 0 := intervalIntegral.integral_same
      simp only [hF0] at hsum
      have hIF : IntervalIntegrable F volume 0 1 := hFc.intervalIntegrable 0 1
      have hrw : (∫ t in (0 : ℝ)..1, (1 - t) * ext u t) =
          ∫ t in (0 : ℝ)..1, (F t - (1 * F t + (t - 1) * ext u t)) :=
        ch03b_integral_congr_Icc fun t _ => by ring
      rw [hrw, intervalIntegral.integral_sub hIF hI1, hsum]
      ring
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [hL, h2, h3, h4, h1]
  -- integrals of polynomials
  have e1 : (∫ t in (0 : ℝ)..1, (1 - t) * (6 - 12 * t)) = 1 := by
    rw [ch03b_integral_eq_poly4 6 (-18) 12 0 0 (fun t _ => by ring)]
    norm_num
  have e0 : (∫ t in (0 : ℝ)..1, (6 - 12 * t)) = 0 := by
    rw [ch03b_integral_eq_poly4 6 (-12) 0 0 0 (fun t _ => by ring)]
    norm_num
  have e2 : (∫ t in (0 : ℝ)..1, (6 - 12 * t) ^ 2) = 12 := by
    rw [ch03b_integral_eq_poly4 36 (-144) 144 0 0 (fun t _ => by ring)]
    norm_num
  have hG : G = !![1 / 3, 1 / 2; 1 / 2, 1] := by
    have g1 : (∫ t in (0 : ℝ)..1, (1 - t) * (1 - t)) = 1 / 3 := by
      rw [ch03b_integral_eq_poly4 1 (-2) 1 0 0 (fun t _ => by ring)]
      norm_num
    have g2 : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
      rw [ch03b_integral_eq_poly4 1 (-1) 0 0 0 (fun t _ => by ring)]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, g, g1, g2]
  have hdet : G.det = 1 / 12 := by
    rw [hG, Matrix.det_fin_two_of]
    norm_num
  have hGi : G⁻¹ = !![12, -6; -6, 4] := by
    rw [hG]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  -- the adjoint, from `adjint_example`
  let gC : C(Set.Icc (0 : ℝ) 1, Fin 2 → ℝ) := ⟨fun t => g t, hg.comp continuous_subtype_val⟩
  have hgC : ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.IccExtend (zero_le_one' ℝ) gC t = g t :=
    fun t ht => Set.IccExtend_of_mem _ _ ht
  have hA := adjint_example 2 gC
  simp only at hA
  obtain ⟨-, -, -, hiff, hLL⟩ := hA
  have hLeq : L = fun u : C(Set.Icc (0 : ℝ) 1, ℝ) => ∫ t in (0 : ℝ)..1,
      Set.IccExtend (zero_le_one' ℝ) u t • Set.IccExtend (zero_le_one' ℝ) gC t := by
    funext u
    exact ch03b_integral_congr_Icc fun t ht => by rw [hgC t ht]
  have hGeq : G = Matrix.of fun i j => ∫ t in (0 : ℝ)..1,
      Set.IccExtend (zero_le_one' ℝ) gC t i * Set.IccExtend (zero_le_one' ℝ) gC t j := by
    ext i j
    exact ch03b_integral_congr_Icc fun t ht => by rw [hgC t ht]
  have hadj : ∀ L' : (Fin 2 → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ), (∀ z t, L' z t = g t ⬝ᵥ z) →
      IsAdjoint (fun u v : C(Set.Icc (0 : ℝ) 1, ℝ) => ∫ t in (0 : ℝ)..1, ext u t * ext v t)
        (fun z z' : Fin 2 → ℝ => z ⬝ᵥ z') L L' := by
    intro L' hL'
    rw [hLeq]
    exact (hiff L').2 hL'
  -- the minimum-energy input
  have hmin : ∀ us : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t, us t = 6 - 12 * (t : ℝ)) →
      L us = ![1, 0] ∧
      ∀ u : C(Set.Icc (0 : ℝ) 1, ℝ), L u = ![1, 0] → u ≠ us →
        (∫ t in (0 : ℝ)..1, ext us t ^ 2) < ∫ t in (0 : ℝ)..1, ext u t ^ 2 := by
    intro us hus
    have husv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ext us t = 6 - 12 * t :=
      fun t ht => by rw [hextv _ t ht, hus]
    have hLus : L us = ![1, 0] := by
      refine hLof us ?_ ?_
      · have h : (∫ t in (0 : ℝ)..1, (1 - t) * ext us t) =
            ∫ t in (0 : ℝ)..1, (1 - t) * (6 - 12 * t) :=
          ch03b_integral_congr_Icc fun t ht => by rw [husv t ht]
        rw [h, e1]
      · have h : (∫ t in (0 : ℝ)..1, ext us t) = ∫ t in (0 : ℝ)..1, (6 - 12 * t) :=
          ch03b_integral_congr_Icc fun t ht => by rw [husv t ht]
        rw [h, e0]
    have hcross : ∀ v, (∫ t in (0 : ℝ)..1, ext us t * ext v t) =
        12 * (∫ t in (0 : ℝ)..1, (1 - t) * ext v t) - 6 * ∫ t in (0 : ℝ)..1, ext v t := by
      intro v
      have hi1 : IntervalIntegrable (fun t => 12 * ((1 - t) * ext v t)) volume 0 1 :=
        (continuous_const.mul
          ((continuous_const.sub continuous_id).mul (hext v))).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t => 6 * ext v t) volume 0 1 :=
        (continuous_const.mul (hext v)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi1 hi2]
      exact ch03b_integral_congr_Icc fun t ht => by rw [husv t ht]; ring
    refine ⟨hLus, fun u hu hne => ?_⟩
    obtain ⟨hu1, hu0⟩ := hL0 u hu
    obtain ⟨hus1, hus0⟩ := hL0 us hLus
    have hcu := hcross u
    have hcus := hcross us
    rw [hu1, hu0] at hcu
    rw [hus1, hus0] at hcus
    have hdc : Continuous fun t => (ext u t - ext us t) ^ 2 := ((hext u).sub (hext us)).pow 2
    have hpos : 0 < ∫ t in (0 : ℝ)..1, (ext u t - ext us t) ^ 2 := by
      rcases (intervalIntegral.integral_nonneg zero_le_one
        (fun t _ => sq_nonneg (ext u t - ext us t))).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hne
        ext t
        have := l01_eq_zero_of_integral_eq_zero hdc (fun s => sq_nonneg _) h.symm t t.2
        rw [hextv u t t.2, hextv us t t.2] at this
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hsplit : (∫ t in (0 : ℝ)..1, ext u t ^ 2) =
        (∫ t in (0 : ℝ)..1, (ext u t - ext us t) ^ 2) +
          2 * (∫ t in (0 : ℝ)..1, ext us t * ext u t) - ∫ t in (0 : ℝ)..1, ext us t * ext us t := by
      have hB : Continuous fun t => 2 * (ext us t * ext u t) :=
        continuous_const.mul ((hext us).mul (hext u))
      have hiA : IntervalIntegrable (fun t => (ext u t - ext us t) ^ 2) volume 0 1 :=
        hdc.intervalIntegrable 0 1
      have hiB : IntervalIntegrable (fun t => 2 * (ext us t * ext u t)) volume 0 1 :=
        hB.intervalIntegrable 0 1
      have hiC : IntervalIntegrable
          (fun t => (ext u t - ext us t) ^ 2 + 2 * (ext us t * ext u t)) volume 0 1 :=
        (hdc.add hB).intervalIntegrable 0 1
      have hiD : IntervalIntegrable (fun t => ext us t * ext us t) volume 0 1 :=
        ((hext us).mul (hext us)).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiA hiB,
        ← intervalIntegral.integral_sub hiC hiD]
      congr 1
      funext t
      ring
    have hsq : (∫ t in (0 : ℝ)..1, ext us t ^ 2) = ∫ t in (0 : ℝ)..1, ext us t * ext us t := by
      congr 1
      funext t
      ring
    rw [hsplit, hsq, hcu, hcus]
    linarith
  -- the set of inputs reaching `(1, 0)` is infinite
  have hinf : {u : C(Set.Icc (0 : ℝ) 1, ℝ) | L u = ![1, 0]}.Infinite := by
    let us0 : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => 6 - 12 * (t : ℝ), by fun_prop⟩
    let w0 : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ) ^ 2 - t + 1 / 6, by fun_prop⟩
    refine Set.infinite_of_injective_forall_mem (f := fun c : ℝ => us0 + c • w0) ?_ ?_
    · intro c d hcd
      have := congrArg (fun f => f ⟨0, Set.left_mem_Icc.2 zero_le_one⟩) hcd
      simp [us0, w0] at this
      linarith
    · intro c
      have hv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ext (us0 + c • w0) t = 6 - 12 * t + c * (t ^ 2 - t + 1 / 6) := fun t ht => by
        rw [hextv _ t ht]
        simp [us0, w0]
      refine hLof _ ?_ ?_
      · rw [ch03b_integral_eq_poly4 (6 + c / 6) (-18 - 7 * c / 6) (12 + 2 * c) (-c) 0
          (fun t ht => by rw [hv t ht]; ring)]
        ring
      · rw [ch03b_integral_eq_poly4 (6 + c / 6) (-12 - c) c 0 0
          (fun t ht => by rw [hv t ht]; ring)]
        ring
  refine ⟨hcart, hinf, fun L' hL' => ⟨hadj L' hL', fun z => ?_, fun t => ?_⟩, hG, ?_, hdet, hGi,
    ?_, fun t => ?_, e1, e0, e2, ?_, ?_, hmin⟩
  · rw [hGeq]
    have := hLL L' ((hiff L').2 hL') z
    rw [← this, hLeq]
  · rw [hL']
    simp [g, dotProduct, Fin.sum_univ_two]
    ring
  · rw [hdet]
    norm_num
  · rw [hGi]
    ext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [g, dotProduct, Fin.sum_univ_two]
    ring
  · rw [hG]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hGi]
    norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Least-squares solutions -/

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
      ∀ ms ∈ M, (∀ m ∈ M, ‖x - ms‖ ≤ ‖x - m‖) → ms = ∑ i, ⟪x, q i⟫_ℝ • q i :=
  LinearSystems.orthogonal_projection M x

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
        (LinearMap.range A)ᗮ = LinearMap.ker (LinearMap.adjoint A) :=
  LinearSystems.least_squares A hA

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
      ∀ w ∈ LinearMap.range A.mulVecLin, (y - P *ᵥ y) ⬝ᵥ w = 0 :=
  LinearSystems.left_inverse A hmn hA

/-- `l03:ex:linefit` Fitting `y = a + bt` to `(0, 1), (1, 2), (2, 2), (3, 4)`: `Ax = y` with
`A = [1 0; 1 1; 1 2; 1 3]`, `y = (1, 2, 2, 4)` has no solution; `‖y - Ax‖² = ∑ᵢ (yᵢ - a - btᵢ)²`;
the columns of `A` are independent (rank 2); `AᵀA = [4 6; 6 14]`, `Aᵀy = (9, 18)`,
`det(AᵀA) = 20`, `(AᵀA)⁻¹ = (1/20)[14 -6; -6 4]`, `(a, b) = (9/10, 9/10)` solves the normal
equations; fitted values `(0.9, 1.8, 2.7, 3.6)`, residual `r = (0.1, 0.2, -0.7, 0.4)`,
`‖r‖² = 0.7`, `Aᵀr = 0` (`∑ rᵢ = 0`, `∑ tᵢrᵢ = 0`); and `(9/10, 9/10)` is the unique least-squares
minimizer. -/
theorem linefit_example :
    let A : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 1, 1; 1, 2; 1, 3]
    let tt : Fin 4 → ℝ := ![0, 1, 2, 3]
    let y : Fin 4 → ℝ := ![1, 2, 2, 4]
    let xs : Fin 2 → ℝ := ![9 / 10, 9 / 10]
    let r : Fin 4 → ℝ := y - A *ᵥ xs
    (¬∃ x : Fin 2 → ℝ, A *ᵥ x = y) ∧
    (∀ x : Fin 2 → ℝ, (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x) = ∑ i, (y i - x 0 - x 1 * tt i) ^ 2) ∧
    A.rank = 2 ∧
    Aᵀ * A = !![4, 6; 6, 14] ∧ Aᵀ *ᵥ y = ![9, 18] ∧ (Aᵀ * A).det = 20 ∧
    (Aᵀ * A)⁻¹ = (1 / 20 : ℝ) • !![14, -6; -6, 4] ∧
    (Aᵀ * A) *ᵥ xs = Aᵀ *ᵥ y ∧ (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ y) = xs ∧
    A *ᵥ xs = ![9 / 10, 18 / 10, 27 / 10, 36 / 10] ∧
    r = ![1 / 10, 2 / 10, -7 / 10, 4 / 10] ∧ r ⬝ᵥ r = 7 / 10 ∧
    Aᵀ *ᵥ r = 0 ∧ ∑ i, r i = 0 ∧ ∑ i, tt i * r i = 0 ∧
    ∀ x : Fin 2 → ℝ, x ≠ xs → r ⬝ᵥ r < (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x) := by
  intro A tt y xs r
  have hAx : ∀ x : Fin 2 → ℝ, A *ᵥ x = ![x 0, x 0 + x 1, x 0 + 2 * x 1, x 0 + 3 * x 1] := by
    intro x
    ext i
    fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hres : ∀ x : Fin 2 → ℝ, (y - A *ᵥ x) ⬝ᵥ (y - A *ᵥ x) =
      (1 - x 0) ^ 2 + (2 - x 0 - x 1) ^ 2 + (2 - x 0 - 2 * x 1) ^ 2 +
        (4 - x 0 - 3 * x 1) ^ 2 := by
    intro x
    rw [hAx]
    simp [y, dotProduct, Fin.sum_univ_four]
    ring
  have hAtA : Aᵀ * A = !![4, 6; 6, 14] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_four, cons_val_two, cons_val_three, tail_cons,
        head_cons]
  have hdet : (Aᵀ * A).det = 20 := by
    rw [hAtA, Matrix.det_fin_two_of]
    norm_num
  have hinv : (Aᵀ * A)⁻¹ = (1 / 20 : ℝ) • !![14, -6; -6, 4] := by
    rw [hAtA]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hAty : Aᵀ *ᵥ y = ![9, 18] := by
    ext i
    fin_cases i <;>
      norm_num [A, y, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three,
        tail_cons, head_cons]
  have hr : r = ![1 / 10, 2 / 10, -7 / 10, 4 / 10] := by
    simp only [r]
    rw [hAx]
    ext i
    fin_cases i <;> norm_num [xs, y]
  have hrr : r ⬝ᵥ r = 7 / 10 := by
    rw [hr]
    simp [dotProduct, Fin.sum_univ_four]
    norm_num
  refine ⟨?_, fun x => ?_, ?_, hAtA, hAty, hdet, hinv, ?_, ?_, ?_, hr, hrr, ?_, ?_, ?_,
    fun x hx => ?_⟩
  · rintro ⟨x, hx⟩
    rw [hAx] at hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp [y] at h0 h1 h2
    linarith
  · simp [dotProduct, Fin.sum_univ_four, hAx, y, tt]
    ring
  · rw [← Matrix.rank_transpose_mul_self, hAtA]
    have hu : IsUnit (!![4, 6; 6, 14] : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
      norm_num
    simp [Matrix.rank_of_isUnit _ hu]
  · rw [hAtA, hAty]
    ext i
    fin_cases i <;> norm_num [xs, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hinv, hAty]
    ext i
    fin_cases i <;> norm_num [xs, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hAx]
    ext i
    fin_cases i <;> norm_num [xs]
  · rw [hr]
    ext i
    fin_cases i <;>
      norm_num [A, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three,
        tail_cons, head_cons]
  · rw [hr]
    simp [Fin.sum_univ_four]
    norm_num
  · rw [hr]
    simp [Fin.sum_univ_four, tt]
    norm_num
  · rw [hrr, hres]
    have hne : x 0 ≠ 9 / 10 ∨ x 1 ≠ 9 / 10 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [xs, h.1, h.2]
    have key : (1 - x 0) ^ 2 + (2 - x 0 - x 1) ^ 2 + (2 - x 0 - 2 * x 1) ^ 2 +
        (4 - x 0 - 3 * x 1) ^ 2 - 7 / 10 =
        (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10)) ^ 2 + 5 * (x 1 - 9 / 10) ^ 2 := by ring
    rcases hne with h | h
    · by_cases h1 : x 1 = 9 / 10
      · have : (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10)) ^ 2 > 0 := by
          rw [h1]
          have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
          nlinarith
        nlinarith [sq_nonneg (x 1 - 9 / 10)]
      · have := sq_pos_of_ne_zero (sub_ne_zero.2 h1)
        nlinarith [sq_nonneg (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10))]
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
      nlinarith [sq_nonneg (2 * (x 0 - 9 / 10) + 3 * (x 1 - 9 / 10))]

/-- `l03:ex:lsfun` In `C([0,1])` with the `L₂` inner product, the best approximation of `t²` by
`a + bt`: for the map `A(a, b) = a + bt` from `ℝ²`, `A` is linear and injective, its range is the
span of `1` and `t`; `A* = 𝓛` with `𝓛(f) = (∫₀¹ f, ∫₀¹ t f)` (it is an adjoint, and the only one);
`A*A = [1 ½; ½ ⅓]`, `A*(t²) = (⅓, ¼)`; the normal equations `a + ½b = ⅓`, `½a + ⅓b = ¼` have the
unique solution `a = -1/6`, `b = 1`; `t - 1/6` is the unique closest such polynomial; the residual
`r(t) = t² - t + 1/6` satisfies `∫₀¹ r = 0` and `∫₀¹ t r = 0`; `t - 1/6` is not the tangent line
of `t²` at any point; `r` vanishes exactly at `t = ½ ± 1/(2√3)`, both in `(0, 1)`, and changes
sign there (negative strictly between them, positive outside).
DECISION: `A` is any map `ℝ² → C([0,1])` with `A(a, b)(t) = a + bt` (it exists and is unique);
"closest" is in the `L₂` inner product (squared distance), strictly at every other `(a, b)`. -/
theorem lsfun_example :
    let ext : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun f => Set.IccExtend (zero_le_one' ℝ) f
    let ipY : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ :=
      fun f h => ∫ t in (0 : ℝ)..1, ext f t * ext h t
    let Lf : C(Set.Icc (0 : ℝ) 1, ℝ) → Fin 2 → ℝ :=
      fun f => ![∫ t in (0 : ℝ)..1, ext f t, ∫ t in (0 : ℝ)..1, t * ext f t]
    ∀ Am : (Fin 2 → ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ),
      (∀ (c : Fin 2 → ℝ) (t : Set.Icc (0 : ℝ) 1), Am c t = c 0 + c 1 * t) →
    ∀ y : C(Set.Icc (0 : ℝ) 1, ℝ), (∀ t : Set.Icc (0 : ℝ) 1, y t = (t : ℝ) ^ 2) →
      IsLinearMap ℝ Am ∧ Function.Injective Am ∧
      Set.range Am = (Submodule.span ℝ {Am ![1, 0], Am ![0, 1]} : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ∧
      IsAdjoint (fun c c' : Fin 2 → ℝ => c ⬝ᵥ c') ipY Am Lf ∧
      (∀ As : C(Set.Icc (0 : ℝ) 1, ℝ) → Fin 2 → ℝ,
        IsAdjoint (fun c c' : Fin 2 → ℝ => c ⬝ᵥ c') ipY Am As → As = Lf) ∧
      Matrix.of (fun i j => Lf (Am (Pi.single j 1)) i) = !![1, 1 / 2; 1 / 2, 1 / 3] ∧
      Lf y = ![1 / 3, 1 / 4] ∧
      (∀ a b : ℝ, (a + 1 / 2 * b = 1 / 3 ∧ 1 / 2 * a + 1 / 3 * b = 1 / 4) ↔ (a = -1 / 6 ∧ b = 1)) ∧
      (∀ c : Fin 2 → ℝ, c ≠ ![-1 / 6, 1] →
        ipY (y - Am ![-1 / 6, 1]) (y - Am ![-1 / 6, 1]) < ipY (y - Am c) (y - Am c)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, (y - Am ![-1 / 6, 1]) t = (t : ℝ) ^ 2 - t + 1 / 6) ∧
      (∫ t in (0 : ℝ)..1, (t ^ 2 - t + 1 / 6)) = 0 ∧
      (∫ t in (0 : ℝ)..1, t * (t ^ 2 - t + 1 / 6)) = 0 ∧
      (∀ s : ℝ, ¬∀ t : ℝ, s ^ 2 + 2 * s * (t - s) = t - 1 / 6) ∧
      (∀ t : ℝ, t ^ 2 - t + 1 / 6 = 0 ↔
        t = 1 / 2 + 1 / (2 * Real.sqrt 3) ∨ t = 1 / 2 - 1 / (2 * Real.sqrt 3)) ∧
      (∀ t : ℝ, t ^ 2 - t + 1 / 6 < 0 ↔
        1 / 2 - 1 / (2 * Real.sqrt 3) < t ∧ t < 1 / 2 + 1 / (2 * Real.sqrt 3)) ∧
      0 < 1 / 2 - 1 / (2 * Real.sqrt 3) ∧ 1 / 2 + 1 / (2 * Real.sqrt 3) < 1 := by
  intro ext ipY Lf Am hAm y hy
  have hext : ∀ u, Continuous (ext u) := fun u => u.continuous.Icc_extend'
  have hextv : ∀ u (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1), ext u t = u ⟨t, ht⟩ :=
    fun u t ht => Set.IccExtend_of_mem _ _ ht
  have hAmext : ∀ c (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ext (Am c) t = c 0 + c 1 * t :=
    fun c t ht => by rw [hextv _ t ht, hAm]
  have hyext : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → ext y t = t ^ 2 :=
    fun t ht => by rw [hextv _ t ht, hy]
  have hsub : ∀ u v t, ext (u - v) t = ext u t - ext v t := fun u v t => by
    simp [ext, Set.IccExtend_apply]
  have hlin : ∀ (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (a b : ℝ),
      ∫ t in (0 : ℝ)..1, ext f t * (a + b * t) =
        a * (∫ t in (0 : ℝ)..1, ext f t) + b * ∫ t in (0 : ℝ)..1, t * ext f t := by
    intro f a b
    have hia : IntervalIntegrable (fun t => a * ext f t) volume 0 1 :=
      (continuous_const.mul (hext f)).intervalIntegrable 0 1
    have hib : IntervalIntegrable (fun t => b * (t * ext f t)) volume 0 1 :=
      (continuous_const.mul (continuous_id.mul (hext f))).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hia hib]
    congr 1
    funext t
    ring
  have hadjL : IsAdjoint (fun c c' : Fin 2 → ℝ => c ⬝ᵥ c') ipY Am Lf := by
    intro c f
    simp only [ipY, Lf]
    rw [ch03b_integral_congr_Icc (h := fun t => ext f t * (c 0 + c 1 * t))
      (fun t ht => by rw [hAmext c t ht]), hlin]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  have hLfAm : ∀ c, Lf (Am c) = ![c 0 + c 1 / 2, c 0 / 2 + c 1 / 3] := by
    intro c
    simp only [Lf]
    rw [ch03b_integral_eq_poly4 (c 0) (c 1) 0 0 0 (fun t ht => by rw [hAmext c t ht]; ring),
      ch03b_integral_eq_poly4 0 (c 0) (c 1) 0 0 (fun t ht => by rw [hAmext c t ht]; ring)]
    ext i
    fin_cases i <;> simp
  have hval : ∀ c : Fin 2 → ℝ, ipY (y - Am c) (y - Am c) =
      c 0 ^ 2 + c 0 * c 1 + (c 1 ^ 2 - 2 * c 0) / 3 - c 1 / 2 + 1 / 5 := by
    intro c
    simp only [ipY]
    rw [ch03b_integral_eq_poly4 (c 0 ^ 2) (2 * c 0 * c 1) (c 1 ^ 2 - 2 * c 0) (-2 * c 1) 1
      (fun t ht => by rw [hsub, hyext t ht, hAmext c t ht]; ring)]
    ring
  set r : ℝ := 1 / (2 * Real.sqrt 3) with hr
  have hr2 : r ^ 2 = 1 / 12 := by
    rw [hr, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hrpos : 0 < r := by positivity
  have hfac : ∀ t : ℝ, t ^ 2 - t + 1 / 6 = (t - (1 / 2 + r)) * (t - (1 / 2 - r)) := by
    intro t
    linear_combination hr2
  refine ⟨⟨fun c d => ?_, fun a c => ?_⟩, fun c d hcd => ?_, ?_, hadjL, fun As hAs => ?_, ?_,
    ?_, fun a b => ?_, fun c hc => ?_, fun t => ?_, ?_, ?_, fun s hs => ?_, fun t => ?_,
    fun t => ?_, by nlinarith, by nlinarith⟩
  · ext t
    simp [hAm]
    ring
  · ext t
    simp [hAm]
    ring
  · have h0 := congrArg (fun f => f ⟨0, Set.left_mem_Icc.2 zero_le_one⟩) hcd
    have h1 := congrArg (fun f => f ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) hcd
    simp only [hAm] at h0 h1
    ext i
    fin_cases i
    · simpa using h0
    · simp at h0 h1 ⊢
      linarith
  · ext f
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_span_pair]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c 0, c 1, by ext t; simp [hAm]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨![a, b], by ext t; simp [hAm]⟩
  · funext f
    have hc : ∀ c, As f ⬝ᵥ c = Lf f ⬝ᵥ c := fun c => by
      have h1 := hAs c f
      have h2 := hadjL c f
      simp only at h1 h2
      rw [← h1, ← h2]
    have := hc (As f - Lf f)
    rw [← sub_eq_zero, ← sub_dotProduct] at this
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hLfAm]
  · simp only [Lf]
    rw [ch03b_integral_eq_poly4 0 0 1 0 0 (fun t ht => by rw [hyext t ht]; ring),
      ch03b_integral_eq_poly4 0 0 0 1 0 (fun t ht => by rw [hyext t ht]; ring)]
    ext i
    fin_cases i <;> norm_num
  · constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [hval, hval]
    have hne : c 0 ≠ -1 / 6 ∨ c 1 ≠ 1 := by
      by_contra h
      push Not at h
      apply hc
      ext i
      fin_cases i <;> simp [h.1, h.2]
    have key : c 0 ^ 2 + c 0 * c 1 + (c 1 ^ 2 - 2 * c 0) / 3 - c 1 / 2 + 1 / 5 - 1 / 180 =
        (c 0 + 1 / 6 + (c 1 - 1) / 2) ^ 2 + (c 1 - 1) ^ 2 / 12 := by ring
    simp only [cons_val_zero, cons_val_one]
    rcases hne with h | h
    · by_cases h1 : c 1 = 1
      · have : (c 0 + 1 / 6 + (c 1 - 1) / 2) ^ 2 > 0 := by
          rw [h1]
          have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
          nlinarith
        nlinarith [sq_nonneg (c 1 - 1)]
      · have := sq_pos_of_ne_zero (sub_ne_zero.2 h1)
        nlinarith [sq_nonneg (c 0 + 1 / 6 + (c 1 - 1) / 2)]
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 h)
      nlinarith [sq_nonneg (c 0 + 1 / 6 + (c 1 - 1) / 2)]
  · simp [hy, hAm]
    ring
  · rw [ch03b_integral_eq_poly4 (1 / 6) (-1) 1 0 0 (fun t _ => by ring)]
    norm_num
  · rw [ch03b_integral_eq_poly4 0 (1 / 6) (-1) 1 0 (fun t _ => by ring)]
    norm_num
  · have h1 := hs s
    have h2 := hs (s + 1)
    nlinarith
  · rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · rw [hfac, mul_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso
        linarith
      · constructor <;> linarith
    · rintro ⟨h1, h2⟩
      right
      constructor <;> linarith

/-! ### Application: identifying a system from data -/

/-- `l03:ex:sysid` For the input `u = (1, 1, 0, 1)` and output `y = (0, 1, 3/2, 3/4)`: the Toeplitz
matrix `U` (`U i j = u(i - j)` for `j ≤ i`, else 0) is `[1 0 0 0; 1 1 0 0; 0 1 1 0; 1 0 1 1]`, with
`UᵀU = [3 1 1 1; 1 2 1 0; 1 1 2 1; 1 0 1 1]` and `Uᵀy = (7/4, 5/2, 9/4, 3/4)`; `U` is invertible, so
the least-squares estimate `Ĥ = (UᵀU)⁻¹Uᵀy` is the exact solution `U⁻¹y = (0, 1, ½, ¼)`, the only
`h` with `Uh = y`, obtained by forward substitution
(`h(0) = y(0)`, `h(1) = y(1) - h(0)u(1)`, …); this is the impulse response of
`x(t+1) = ½x(t) + u(t)`, `y(t) = x(t)` (`D = 0`, `CB = 1`, `h(k) = CA^{k-1}B = 2^{-(k-1)}` for every
`k ≥ 1`), and
simulating that system from `x(0) = 0` with the given input gives `x = (0, 1, 3/2, 3/4) = y`.
DECISION: the first-order system's matrices are the scalars `A = ½`, `B = C = 1`, `D = 0`; the
book's `h(k) = CA^{k-1}B` (`k ≥ 1`), `h(0) = D` is written out (it is shifted by one from
Ch. 16's `markov`). -/
theorem sysid_example :
    let u : Fin 4 → ℝ := ![1, 1, 0, 1]
    let y : Fin 4 → ℝ := ![0, 1, 3 / 2, 3 / 4]
    let U : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if j ≤ i then u (i - j) else 0
    let H : Fin 4 → ℝ := ![0, 1, 1 / 2, 1 / 4]
    U = !![1, 0, 0, 0; 1, 1, 0, 0; 0, 1, 1, 0; 1, 0, 1, 1] ∧
    Uᵀ * U = !![3, 1, 1, 1; 1, 2, 1, 0; 1, 1, 2, 1; 1, 0, 1, 1] ∧
    Uᵀ *ᵥ y = ![7 / 4, 5 / 2, 9 / 4, 3 / 4] ∧
    IsUnit U.det ∧ IsUnit (Uᵀ * U).det ∧
    (Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ y) = U⁻¹ *ᵥ y ∧ U⁻¹ *ᵥ y = H ∧
    (∀ h : Fin 4 → ℝ, U *ᵥ h = y ↔ h = H) ∧
    H 0 = y 0 ∧ H 1 = y 1 - H 0 * u 1 ∧ H 2 = y 2 - H 0 * u 2 - H 1 * u 1 ∧
    H 3 = y 3 - H 0 * u 3 - H 1 * u 2 - H 2 * u 1 ∧
    (let a : ℝ := 1 / 2; let b : ℝ := 1; let c : ℝ := 1; let d : ℝ := 0
      H 0 = d ∧ c * b = 1 ∧ (∀ k : Fin 4, 1 ≤ (k : ℕ) → H k = c * a ^ ((k : ℕ) - 1) * b) ∧
      ∀ k : ℕ, 1 ≤ k → c * a ^ (k - 1) * b = 2 ^ (-((k : ℤ) - 1))) ∧
    ∀ x : Fin 4 → ℝ, x 0 = 0 → x 1 = 1 / 2 * x 0 + u 0 → x 2 = 1 / 2 * x 1 + u 1 →
      x 3 = 1 / 2 * x 2 + u 2 → x = ![0, 1, 3 / 2, 3 / 4] ∧ x = y := by
  intro u y U H
  have hU : U = !![1, 0, 0, 0; 1, 1, 0, 0; 0, 1, 1, 0; 1, 0, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hUi : U⁻¹ = !![1, 0, 0, 0; -1, 1, 0, 0; 1, -1, 1, 0; -2, 1, -1, 1] := by
    rw [hU]
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, cons_val_two, cons_val_three, tail_cons,
        head_cons]
  have hdet : IsUnit U.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := !![1, 0, 0, 0; -1, 1, 0, 0; 1, -1, 1, 0;
      -2, 1, -1, 1])
    rw [← hUi]
    exact Matrix.nonsing_inv_mul U (by
      rw [hU, Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix])
  have hdetT : IsUnit Uᵀ.det := by rwa [Matrix.det_transpose]
  have hUy : U⁻¹ *ᵥ y = H := by
    rw [hUi]
    ext i
    fin_cases i <;>
      norm_num [y, H, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three,
        tail_cons, head_cons]
  refine ⟨hU, ?_, ?_, hdet, ?_, ?_, hUy, fun h => ⟨fun hh => ?_, ?_⟩, by norm_num [H, y],
    by norm_num [H, y, u], ?_, ?_, ?_, ?_⟩
  · rw [hU]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_four, cons_val_two, cons_val_three, tail_cons,
        head_cons]
  · rw [hU]
    ext i
    fin_cases i <;>
      norm_num [y, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three,
        tail_cons, head_cons]
  · rw [Matrix.det_mul]
    exact hdetT.mul hdet
  · rw [Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT,
      Matrix.mul_one]
  · rw [← hUy, ← hh, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  · rintro rfl
    rw [← hUy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  · norm_num [H, y, u, cons_val_two, tail_cons, head_cons]
  · norm_num [H, y, u, cons_val_two, cons_val_three, tail_cons, head_cons]
  · intro a b c d
    refine ⟨by norm_num [H, d], by norm_num [c, b], fun k hk => ?_, fun k hk => ?_⟩
    · fin_cases k
      · simp at hk
      all_goals norm_num [H, a, b, c]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [a, b, c]
      rw [Nat.add_sub_cancel_left]
      push_cast
      rw [add_sub_cancel_left, _root_.zpow_neg, zpow_natCast, one_div, inv_pow]
      ring
  · intro x h0 h1 h2 h3
    have hx : x = ![0, 1, 3 / 2, 3 / 4] := by
      have e1 : x 1 = 1 := by
        rw [h1, h0]
        norm_num [u]
      have e2 : x 2 = 3 / 2 := by
        rw [h2, e1]
        norm_num [u]
      have e3 : x 3 = 3 / 4 := by
        rw [h3, e2]
        norm_num [u, cons_val_two, tail_cons, head_cons]
      ext i
      fin_cases i
      exacts [h0, e1, e2, e3]
    exact ⟨hx, hx⟩

end LinearSystemsBook.Ch03

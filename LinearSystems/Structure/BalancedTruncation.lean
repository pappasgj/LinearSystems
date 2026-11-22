/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability
import LinearSystems.Structure.Realization
import LinearSystems.Structure.Duality

/-!
# Hankel singular values and balanced realizations

Hankel singular values, balanced realizations and model reduction by truncation.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch16.lean`) by the library refactor, in namespace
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

/-- Dictionary entry `isHSV` (book l16:def:hsv): `σ₁ ≥ ⋯ ≥ σₙ ≥ 0` are the Hankel singular
values of `(A, B, C)`, `A` Hurwitz: the square roots of the eigenvalues of `W_c W_o`, ordered
decreasingly, with multiplicity. DECISION: a predicate on the vector `σ` (index `i` counted from
`0` for the book's `σ_{i+1}`): `σ` is antitone and nonnegative and the characteristic polynomial
of `W_c W_o` is `∏ᵢ (s - σᵢ²)`, which fixes the eigenvalues with their algebraic multiplicities.
`W_c`, `W_o` are the infinite-horizon Gramians `gramianInf`, `obsGramianInf`. -/
def IsHSV (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (σ : Fin n → ℝ) : Prop :=
  IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
    (gramianInf A B * obsGramianInf A C).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i ^ 2))

/-- Dictionary entry `isBalanced` (book l16:def:balanced): `(A, B, C)`, `A` Hurwitz, is
balanced with Gramian `Σ = diag(σ₁, …, σₙ)`, `σ₁ ≥ ⋯ ≥ σₙ ≥ 0`: `W_c = W_o = Σ`. DECISION: `σ` is
an argument (the book's `Σ`); "balanced" without `Σ` is `∃ σ, IsBalanced A B C σ`. -/
def IsBalanced (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (σ : Fin n → ℝ) : Prop :=
  IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
    gramianInf A B = Matrix.diagonal σ ∧ obsGramianInf A C = Matrix.diagonal σ

/-- Dictionary entry `pastInput` (book l16:thm:hankelop): `u ∈ 𝒰₋`, an input on `(-∞, 0]` of
finite energy.
DECISION: square-integrable on `(-∞, 0]` (the book: piecewise continuous of finite energy; as
`Admissible` in Ch. 13); the values of `u` on `(0, ∞)` are ignored by `pastReachOp`. -/
def PastInput (u : ℝ → ι → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Iic 0))

/-- Dictionary entry `pastReachOp` (book l16:thm:hankelop): `𝓛_{r,∞} u = ∫_{-∞}^0
e^{-Aτ}Bu(τ) dτ`, the state at time `0` reached from rest at `-∞`. Junk value `0` for a
non-integrable integrand. -/
noncomputable def pastReachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (u : ℝ → ι → ℝ) : Fin n → ℝ :=
  ∫ τ in Set.Iic 0, expm A (-τ) *ᵥ (B *ᵥ u τ)

/-- Dictionary entry `pastReachAdj` (book l16:thm:hankelop): the adjoint
`(𝓛_{r,∞}^* x)(τ) = Bᵀe^{-Aᵀτ}x` for `τ ≤ 0`. DECISION: the formula is the definition (its
adjoint property is a claim of `hankel_operator`); the signal is `0` for `τ > 0`. -/
noncomputable def pastReachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (x : Fin n → ℝ) : ℝ → ι → ℝ :=
  (Set.Iic (0 : ℝ)).indicator fun τ => Bᵀ *ᵥ ((expm A (-τ))ᵀ *ᵥ x)

/-- Dictionary entry `obsInfAdj` (book l16:thm:hankelop): the adjoint of `𝓛_{o,∞} : ℝⁿ → 𝒴₊`,
`𝓛_{o,∞}^* y = ∫_0^∞ e^{Aᵀt}Cᵀy(t) dt` (`𝓛_{o,∞}` itself is Ch. 14's `obsOp`). DECISION: the
formula is the definition (its adjoint property is a claim of `hankel_operator`); junk value
`0` for a non-integrable integrand. -/
noncomputable def obsInfAdj (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (y : ℝ → κ → ℝ) : Fin n → ℝ :=
  ∫ t in Set.Ioi 0, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)

/-- Helper (no book label, l16:pro:transform): a similarity transform of a Hurwitz matrix is
Hurwitz. -/
theorem isHurwitz_similarity (A P : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hP : IsUnit P.det) : IsHurwitz (P⁻¹ * A * P) := by
  unfold IsHurwitz
  rw [spectrum_toℂ_conj A P hP]
  exact hA

/-- `l16:pro:transform` Gramians under a change of coordinates `x = Pz`: `Ŵ_c = P⁻¹W_cP⁻ᵀ`,
`Ŵ_o = PᵀW_oP`, `Ŵ_cŴ_o = P⁻¹W_cW_oP`; the eigenvalues of the product, with their
multiplicities (the characteristic polynomial), are the same in every coordinate system.
Standing assumption: `A` Hurwitz. -/
theorem gramians_transform (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Wc' := gramianInf (P⁻¹ * A * P) (P⁻¹ * B)
    let Wo' := obsGramianInf (P⁻¹ * A * P) (C * P)
    Wc' = P⁻¹ * Wc * (P⁻¹)ᵀ ∧ Wo' = Pᵀ * Wo * P ∧ Wc' * Wo' = P⁻¹ * (Wc * Wo) * P ∧
    (Wc' * Wo').charpoly = (Wc * Wo).charpoly := by
  intro Wc Wo Wc' Wo'
  have hA' := isHurwitz_similarity A P hA hP
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
  have h2 : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have hc : Wc' = P⁻¹ * Wc * (P⁻¹)ᵀ := by
    symm
    apply (gramianInf_spec _ _ hA').2.2.1
    have hL := (gramianInf_spec A B hA).2.1
    calc P⁻¹ * A * P * (P⁻¹ * Wc * P⁻¹ᵀ) + P⁻¹ * Wc * P⁻¹ᵀ * (P⁻¹ * A * P)ᵀ
        = P⁻¹ * A * (P * P⁻¹) * Wc * P⁻¹ᵀ + P⁻¹ * Wc * (P⁻¹ᵀ * Pᵀ) * Aᵀ * P⁻¹ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = P⁻¹ * (A * Wc + Wc * Aᵀ) * P⁻¹ᵀ := by
          rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = -(P⁻¹ * B * (P⁻¹ * B)ᵀ) := by
          rw [hL]; simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have ho : Wo' = Pᵀ * Wo * P := by
    symm
    apply (obsGramianInf_spec _ _ hA').2.2.2.2.1
    have hL := (obsGramianInf_spec A C hA).2.2.2.1
    calc (P⁻¹ * A * P)ᵀ * (Pᵀ * Wo * P) + Pᵀ * Wo * P * (P⁻¹ * A * P)
        = Pᵀ * Aᵀ * (P⁻¹ᵀ * Pᵀ) * Wo * P + Pᵀ * Wo * (P * P⁻¹) * A * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (Aᵀ * Wo + Wo * A) * P := by
          rw [h1, h2]; simp only [Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_assoc]
      _ = -((C * P)ᵀ * (C * P)) := by
          rw [hL]; simp only [transpose_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hprod : Wc' * Wo' = P⁻¹ * (Wc * Wo) * P := by
    rw [hc, ho]
    calc P⁻¹ * Wc * P⁻¹ᵀ * (Pᵀ * Wo * P) = P⁻¹ * Wc * (P⁻¹ᵀ * Pᵀ) * Wo * P := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  refine ⟨hc, ho, hprod, ?_⟩
  rw [hprod, charpoly_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- `l16:lem:xyyx` For `X, Y ∈ ℝ^{n×n}`, `det(sI - XY) = det(sI - YX)`; hence `XY` and `YX` have the
same eigenvalues with the same algebraic multiplicities. -/
theorem xy_yx_charpoly (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X * Y).charpoly = (Y * X).charpoly ∧
    spectrum ℂ (toℂ (X * Y)) = spectrum ℂ (toℂ (Y * X)) ∧
    ∀ μ : ℂ, (toℂ (X * Y)).charpoly.rootMultiplicity μ =
      (toℂ (Y * X)).charpoly.rootMultiplicity μ := by
  have h : (toℂ (X * Y)).charpoly = (toℂ (Y * X)).charpoly := by
    rw [toℂ_mul, toℂ_mul, charpoly_mul_comm]
  refine ⟨charpoly_mul_comm X Y, ?_, fun μ => by rw [h]⟩
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly, h]

/-- `l16:def:hsv` `σ` lists the Hankel singular values of `(A, B, C)`, `A` Hurwitz, iff
`σ₁ ≥ ⋯ ≥ σₙ ≥ 0` and the `σᵢ²` are the eigenvalues of `W_cW_o` with multiplicity
(`IsHSV`, unfolded). -/
theorem hsv_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) :
    IsHSV A B C σ ↔ IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      (gramianInf A B * obsGramianInf A C).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i ^ 2)) :=
  Iff.rfl

/-- `l16:def:balanced` `(A, B, C)`, `A` Hurwitz, is balanced with `Σ = diag(σ₁, …, σₙ)`,
`σ₁ ≥ ⋯ ≥ σₙ ≥ 0`, iff `W_c = W_o = Σ` (`IsBalanced`, unfolded). -/
theorem balanced_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) :
    IsBalanced A B C σ ↔ IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      gramianInf A B = diagonal σ ∧ obsGramianInf A C = diagonal σ :=
  Iff.rfl

/-- `l16:thm:truncation` (part: i) Let `(Â, B̂, Ĉ)` be balanced with `Σ = diag σ` (`Â` Hurwitz)
and minimal, partitioned after its `r`th coordinate, with `σ_r > σ_{r+1}`. The truncated model
`(A₁₁, B₁, C₁)` satisfies `A₁₁Σ₁ + Σ₁A₁₁ᵀ = -B₁B₁ᵀ` and `A₁₁ᵀΣ₁ + Σ₁A₁₁ = -C₁ᵀC₁`.
DECISION: "partitioned as above" = the first `r` coordinates (`Fin.castLE`); `σ_r > σ_{r+1}`
forces `0 < r < n`, written as hypotheses; the book's `σ_r`, `σ_{r+1}` are `σ (r-1)`, `σ r`. -/
theorem truncation_lyapunov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    let S₁ := diagonal (σ ∘ ι)
    A₁₁ * S₁ + S₁ * A₁₁ᵀ = -(B₁ * B₁ᵀ) ∧ A₁₁ᵀ * S₁ + S₁ * A₁₁ = -(C₁ᵀ * C₁) := by
  -- only the balanced Lyapunov equations are needed (minimality and the gap are not)
  have _ := hmin
  have _ := hr0
  have _ := hgap
  intro ι A₁₁ B₁ C₁ S₁
  obtain ⟨hA, -, -, hc, ho⟩ := hbal
  have hLc := (gramianInf_spec A B hA).2.1
  have hLo := (obsGramianInf_spec A C hA).2.2.2.1
  rw [hc] at hLc
  rw [ho] at hLo
  constructor
  · ext i j
    have := congrFun (congrFun hLc (ι i)) (ι j)
    simp only [A₁₁, B₁, S₁]
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this
  · ext i j
    have := congrFun (congrFun hLo (ι i)) (ι j)
    simp only [A₁₁, C₁, S₁]
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this

/-- Helper (no book label, l16:pro:product): two real matrices with the same columns and the
same kernel have the same rank. -/
theorem rank_eq_rank_of_mulVec_eq_zero_iff {ν κ κ' : Type*} [Fintype ν]
    (M : Matrix κ ν ℝ) (N : Matrix κ' ν ℝ) (h : ∀ x, M *ᵥ x = 0 ↔ N *ᵥ x = 0) :
    M.rank = N.rank := by
  have hk : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, h]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [hk] at h1
  unfold Matrix.rank
  omega

/-- Helper (no book label, l16:pro:product): for `A` Hurwitz, `W_c z = 0` iff `zᵀ𝒞 = 0`. -/
theorem gramianInf_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) (z : Fin n → ℝ) :
    gramianInf A B *ᵥ z = 0 ↔ z ᵥ* ctrbMatrix A B = 0 := by
  have hpsd := gramianInf_posSemidef A B hA
  have hpsd1 := gramian_posSemidef A B (zero_le_one' ℝ)
  constructor
  · intro hz
    have hq : z ⬝ᵥ (gramianInf A B *ᵥ z) = 0 := by rw [hz, dotProduct_zero]
    have hle := (gramian_le_gramianInf A B hA 1).dotProduct_mulVec_nonneg z
    have hge := hpsd1.dotProduct_mulVec_nonneg z
    rw [star_trivial, sub_mulVec, dotProduct_sub, hq] at hle
    rw [star_trivial] at hge
    have h0 : star z ⬝ᵥ (gramian A B 1 *ᵥ z) = 0 := by rw [star_trivial]; linarith
    rw [hpsd1.dotProduct_mulVec_zero_iff] at h0
    have hW1 : (gramian A B 1)ᵀ = gramian A B 1 := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact hpsd1.1
    have hrange := range_gramian_eq_range_ctrb A B one_pos
    have key : ∀ y, (z ᵥ* ctrbMatrix A B) ⬝ᵥ y = 0 := by
      intro y
      have hy : ctrbMatrix A B *ᵥ y ∈ LinearMap.range (ctrbMatrix A B).mulVecLin := ⟨y, rfl⟩
      rw [← hrange] at hy
      obtain ⟨y', hy'⟩ := hy
      rw [← dotProduct_mulVec, ← hy', mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose,
        hW1, h0, zero_dotProduct]
    exact dotProduct_self_eq_zero.1 (key _)
  · intro hz
    have hk := (vecMul_ctrbMatrix_eq_zero_iff A B z).1 hz
    have he := vecMul_expm_eq_zero A B z hk
    rw [← hpsd.dotProduct_mulVec_zero_iff, star_trivial, (gramianInf_quad A B hA z).2]
    simp [he]

/-- Helper (no book label, l16:pro:product): for `A` Hurwitz, `W_o z = 0` iff `𝒪z = 0`. -/
theorem obsGramianInf_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (z : Fin n → ℝ) :
    obsGramianInf A C *ᵥ z = 0 ↔ obsMatrix A C *ᵥ z = 0 := by
  rw [obsGramianInf_eq_gramianInf,
    gramianInf_mulVec_eq_zero_iff _ _ (isHurwitz_transpose A hA), ← (duality A C).1,
    vecMul_transpose]

/-- Helper (no book label, l16:pro:product): for `S` positive semidefinite, `Sx = 0` iff
`S²x = 0`. -/
theorem mulVec_eq_zero_iff_mul_self_mulVec_of_posSemidef {S : Matrix (Fin n) (Fin n) ℝ} (hS :
    S.PosSemidef)
    (x : Fin n → ℝ) : S *ᵥ x = 0 ↔ (S * S) *ᵥ x = 0 := by
  have hSt : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.1
  constructor
  · intro h
    rw [← mulVec_mulVec, h, mulVec_zero]
  · intro h
    have : (S *ᵥ x) ⬝ᵥ (S *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hSt, mulVec_mulVec, h, zero_dotProduct]
    exact dotProduct_self_eq_zero.1 this

/-- `l16:pro:product` Eigenvalues of the Gramian product (`A` Hurwitz, standing). For the
positive semidefinite square root `S = W_c^{1/2}`, `W_cW_o` and the symmetric positive
semidefinite `SW_oS` have the same characteristic polynomial; the eigenvalues of `W_cW_o` are
real and nonnegative; the number of nonzero ones, with multiplicity, is `n₁ = dim Z₁`; and all
`n` are positive iff the realization is minimal (for its own impulse response).
DECISION: "the PSD square root" is any `S ⪰ 0` with `S² = W_c` (unique, l04:thm:spectral); the
number of nonzero eigenvalues is `n` minus the multiplicity of the root `0`. -/
theorem gramian_product_eigs (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hS2 : S * S = gramianInf A B) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    (Wc * Wo).charpoly = (S * Wo * S).charpoly ∧ (S * Wo * S).PosSemidef ∧
    (∀ μ ∈ spectrum ℂ (toℂ (Wc * Wo)), μ.im = 0 ∧ 0 ≤ μ.re) ∧
    n - (Wc * Wo).charpoly.rootMultiplicity 0 = Module.finrank ℝ (kalZ A B C 0) ∧
    ((∀ μ ∈ spectrum ℂ (toℂ (Wc * Wo)), 0 < μ.re) ↔
      IsMinimalRealization A B C (fun t => C * expm A t * B)) := by
  intro Wc Wo
  have hWo := (obsGramianInf_spec A C hA).2.2.1
  have hSt : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.1
  have hcp : (Wc * Wo).charpoly = (S * Wo * S).charpoly := by
    change (gramianInf A B * Wo).charpoly = _
    rw [← hS2, Matrix.mul_assoc, charpoly_mul_comm]
  have hM : (S * Wo * S).PosSemidef := by
    have := hWo.conjTranspose_mul_mul_same S
    rwa [conjTranspose_eq_transpose_of_trivial, hSt] at this
  set M := S * Wo * S with hMdef
  have hH := hM.1
  set ev := hH.eigenvalues with hev
  have hev0 : ∀ i, 0 ≤ ev i := hM.eigenvalues_nonneg
  have hcharM : M.charpoly = ∏ i, (Polynomial.X - Polynomial.C (ev i)) := by
    simpa using hH.charpoly_eq
  have hC : (toℂ (Wc * Wo)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((ev i : ℂ))) := by
    rw [show toℂ (Wc * Wo) = (Wc * Wo).map Complex.ofRealHom from rfl, charpoly_map, hcp,
      hcharM, Polynomial.map_prod]
    simp
  have hspec : ∀ μ, μ ∈ spectrum ℂ (toℂ (Wc * Wo)) ↔ ∃ i, μ = (ev i : ℂ) := by
    intro μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hC, Polynomial.IsRoot, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  -- the rank of `M`
  have hroots : M.charpoly.roots = Finset.univ.val.map ev := by
    simpa using hH.roots_charpoly_eq_eigenvalues
  have hmult : (Wc * Wo).charpoly.rootMultiplicity 0 =
      (Finset.univ.filter fun i => 0 = ev i).card := by
    classical
    rw [hcp, ← Polynomial.count_roots, hroots, Multiset.count_map]
    rfl
  have hrankM : M.rank = Fintype.card {i // ev i ≠ 0} := hH.rank_eq_card_non_zero_eigs
  have hrank1 : M.rank = (obsMatrix A C * S).rank := by
    refine rank_eq_rank_of_mulVec_eq_zero_iff _ _ fun x => ?_
    rw [← hM.dotProduct_mulVec_zero_iff, star_trivial, hMdef, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, hSt]
    rw [show (S *ᵥ x) ⬝ᵥ (Wo *ᵥ (S *ᵥ x)) = star (S *ᵥ x) ⬝ᵥ (Wo *ᵥ (S *ᵥ x)) by
      rw [star_trivial], hWo.dotProduct_mulVec_zero_iff, ← mulVec_mulVec]
    exact obsGramianInf_mulVec_eq_zero_iff A C hA _
  have hrank2 : (obsMatrix A C * S).rank = (obsMatrix A C * ctrbMatrix A B).rank := by
    rw [← rank_transpose, ← rank_transpose (obsMatrix A C * ctrbMatrix A B), transpose_mul,
      transpose_mul, hSt]
    refine rank_eq_rank_of_mulVec_eq_zero_iff _ _ fun y => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_zero_iff_mul_self_mulVec_of_posSemidef hS, hS2,
      gramianInf_mulVec_eq_zero_iff A B hA, mulVec_transpose, mulVec_transpose]
  have hkal := hankelRank_kalman A B C
  have hcard : Fintype.card {i // ev i ≠ 0} + (Finset.univ.filter fun i => 0 = ev i).card = n := by
    have h1 : (Finset.univ.filter fun i => 0 = ev i) =
        Finset.univ.filter fun i => ¬ (ev i ≠ 0) := by
      ext i
      simp [eq_comm]
    rw [Fintype.card_subtype, h1, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  have hn1 : Fintype.card {i // ev i ≠ 0} = Module.finrank ℝ (kalZ A B C 0) := by
    rw [← hrankM, hrank1, hrank2, hkal.2.1]
  refine ⟨hcp, hM, fun μ hμ => ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (hspec μ).1 hμ
    exact ⟨Complex.ofReal_im _, by simpa using hev0 i⟩
  · rw [hmult, ← hn1]
    omega
  · rw [minimal_iff (fun t => C * expm A t * B) A B C (fun _ _ => rfl),
      ← hkal.2.2, (hankelRank_spec A B C).2.2.1, hkal.1, ← hrank2,
      ← hrank1, hrankM]
    constructor
    · intro h
      have hall : ∀ i, ev i ≠ 0 := fun i => by
        have := h _ ((hspec _).2 ⟨i, rfl⟩)
        simp only [Complex.ofReal_re] at this
        exact this.ne'
      rw [Fintype.card_subtype, Finset.filter_true_of_mem fun i _ => hall i, Finset.card_univ,
        Fintype.card_fin]
    · intro h μ hμ
      obtain ⟨i, rfl⟩ := (hspec μ).1 hμ
      simp only [Complex.ofReal_re]
      have hall : ∀ i, ev i ≠ 0 := by
        rw [Fintype.card_subtype] at h
        have h' : (Finset.univ.filter fun i => ev i ≠ 0) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [h, Fintype.card_fin])
        intro i
        have : i ∈ Finset.univ.filter fun i => ev i ≠ 0 := by rw [h']; exact Finset.mem_univ i
        exact (Finset.mem_filter.1 this).2
      exact lt_of_le_of_ne (hev0 i) (hall i).symm

/-- Helper (no book label, l16:thm:truncation): `toℂ` commutes with addition. -/
theorem toℂ_add {k l : ℕ} (X Y : Matrix (Fin k) (Fin l) ℝ) :
    toℂ (X + Y) = toℂ X + toℂ Y := by
  ext i j
  simp [toℂ]

/-- Helper (no book label, l16:thm:truncation): `toℂ` commutes with negation. -/
theorem toℂ_neg {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) : toℂ (-X) = -toℂ X := by
  ext i j
  simp [toℂ]

/-- Helper (no book label, l16:thm:truncation): `(toℂ X)ᴴ = toℂ Xᵀ`. -/
theorem toℂ_conjTranspose {k l : ℕ} (X : Matrix (Fin k) (Fin l) ℝ) :
    (toℂ X)ᴴ = toℂ Xᵀ := by
  ext i j
  simp [toℂ, conjTranspose_apply]

/-- Helper (no book label, l16:thm:truncation): `x⋆y = conj (y⋆x)` on `ℂⁿ`. -/
theorem star_dotProduct_eq_conj_swap (x y : Fin n → ℂ) :
    star x ⬝ᵥ y = starRingEnd ℂ (star y ⬝ᵥ x) := by
  simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Helper (no book label, l16:thm:truncation): the complexified Lyapunov equation
`A'ᵀΣ + ΣA' = -LᵀL`, `Σ = diag σ`, applied to a complex vector. -/
theorem lyapunov_diagonal_mulVec_toℂ {k : ℕ} (A' : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin k)
    (Fin n) ℝ)
    (σ : Fin n → ℝ) (hL : A'ᵀ * diagonal σ + diagonal σ * A' = -(Lᵀ * L)) (x : Fin n → ℂ) :
    toℂ A'ᵀ *ᵥ (fun i => (σ i : ℂ) * x i) + (fun i => (σ i : ℂ) * (toℂ A' *ᵥ x) i) =
      -(toℂ Lᵀ *ᵥ (toℂ L *ᵥ x)) := by
  have hD : toℂ (diagonal σ) = diagonal fun i => (σ i : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [toℂ, h]
  have h := congrArg (fun X => X *ᵥ x) (congrArg toℂ hL)
  simp only [toℂ_add, toℂ_neg, toℂ_mul, hD, add_mulVec, neg_mulVec,
    ← mulVec_mulVec] at h
  rw [← h]
  congr 1
  · congr 1
    funext i
    simp [mulVec_diagonal]
  · funext i
    simp [mulVec_diagonal]

/-- Helper (no book label, l16:thm:truncation): the Lyapunov step of Pernebo–Silverman. Let
`A'ᵀΣ + ΣA' = -LᵀL` with `σⱼ > 0` for `j < r`, and let `w` be supported on the first `r`
coordinates with `(A'w)ⱼ = μwⱼ` for `j < r`. Then `Re μ ≤ 0` if `w ≠ 0`; and if `Re μ = 0`,
then `Lw = 0` and `Σw` satisfies the same with `A'ᵀ` and `conj μ`. -/
theorem lyapunov_diagonal_eigvec_re_nonpos {k : ℕ} (A' : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin
    k) (Fin n) ℝ)
    (σ : Fin n → ℝ) (r : ℕ) (hL : A'ᵀ * diagonal σ + diagonal σ * A' = -(Lᵀ * L))
    (hd : ∀ j : Fin n, (j : ℕ) < r → 0 < σ j) (μ : ℂ) (w : Fin n → ℂ)
    (hsupp : ∀ j : Fin n, r ≤ (j : ℕ) → w j = 0)
    (heig : ∀ j : Fin n, (j : ℕ) < r → (toℂ A' *ᵥ w) j = μ * w j) :
    (w ≠ 0 → μ.re ≤ 0) ∧
    (μ.re = 0 → toℂ L *ᵥ w = 0 ∧ ∀ j : Fin n, (j : ℕ) < r →
      (toℂ A'ᵀ *ᵥ (fun i => (σ i : ℂ) * w i)) j = starRingEnd ℂ μ * ((σ j : ℂ) * w j)) := by
  have hE := lyapunov_diagonal_mulVec_toℂ A' L σ hL w
  set Dw : Fin n → ℂ := fun i => (σ i : ℂ) * w i with hDw
  set Lw := toℂ L *ᵥ w with hLw
  have hP1 : star Dw ⬝ᵥ (toℂ A' *ᵥ w) = μ * (star Dw ⬝ᵥ w) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (j : ℕ) < r
    · rw [heig j hj]; ring
    · simp [hDw, hsupp j (not_lt.1 hj)]
  have hT1 : star w ⬝ᵥ (toℂ A'ᵀ *ᵥ Dw) = starRingEnd ℂ (star Dw ⬝ᵥ (toℂ A' *ᵥ w)) := by
    rw [← toℂ_conjTranspose, dotProduct_mulVec, ← star_mulVec, star_dotProduct_eq_conj_swap]
  have hT2 : star w ⬝ᵥ (fun i => (σ i : ℂ) * (toℂ A' *ᵥ w) i) =
      star Dw ⬝ᵥ (toℂ A' *ᵥ w) := by
    simp only [dotProduct, hDw, Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : star w ⬝ᵥ (toℂ Lᵀ *ᵥ Lw) = star Lw ⬝ᵥ Lw := by
    rw [← toℂ_conjTranspose, dotProduct_mulVec, ← star_mulVec]
  set q : ℝ := ∑ j, σ j * Complex.normSq (w j) with hq
  set l : ℝ := ∑ i, Complex.normSq (Lw i) with hl
  have hqc : star Dw ⬝ᵥ w = (q : ℂ) := by
    simp only [dotProduct, hDw, hq, Pi.star_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlc : star Lw ⬝ᵥ Lw = (l : ℂ) := by
    simp only [dotProduct, hl, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self]
  have hmain : starRingEnd ℂ (μ * q) + μ * q = -(l : ℂ) := by
    have := congrArg (fun v => star w ⬝ᵥ v) hE
    simp only [dotProduct_add, dotProduct_neg] at this
    rw [hT1, hT2, hR, hP1, hqc, hlc] at this
    exact this
  have hre : μ.re * q + μ.re * q = -l := by
    have := congrArg Complex.re hmain
    simpa using this
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun j _ => by
    by_cases hj : (j : ℕ) < r
    · exact mul_nonneg (hd j hj).le (Complex.normSq_nonneg _)
    · simp [hsupp j (not_lt.1 hj)]
  have hl0 : 0 ≤ l := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  refine ⟨fun hw0 => ?_, fun hμ => ?_⟩
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have hjr : (j : ℕ) < r := by
      by_contra h
      exact hj (hsupp j (not_lt.1 h))
    have hqpos : 0 < q := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => σ j * Complex.normSq (w j))
        (fun i _ => ?_) (Finset.mem_univ j))
      · exact mul_pos (hd j hjr) (Complex.normSq_pos.2 hj)
      · by_cases hi : (i : ℕ) < r
        · exact mul_nonneg (hd i hi).le (Complex.normSq_nonneg _)
        · simp [hsupp i (not_lt.1 hi)]
    nlinarith
  · have hl00 : l = 0 := by rw [hμ] at hre; linarith
    have hLw0 : Lw = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (Lw i)).1
        hl00 i (Finset.mem_univ i)
      simpa using this
    refine ⟨hLw0, fun j hj => ?_⟩
    have h1 := congrFun hE j
    rw [hLw0, mulVec_zero, neg_zero] at h1
    simp only [Pi.add_apply, Pi.zero_apply, heig j hj] at h1
    have hconj : starRingEnd ℂ μ = -μ := by
      apply Complex.ext <;> simp [hμ]
    rw [hconj]
    linear_combination h1

/-- Helper (no book label, l16:thm:truncation): an eigenvector gives a point of the spectrum. -/
theorem mem_spectrum_of_mulVec_eq_smul_complex {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {x : Fin n →
    ℂ}
    (hx : x ≠ 0) (h : M *ᵥ x = μ • x) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x, hx, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]

/-- Helper (no book label, l16:thm:truncation): a point of the spectrum has an eigenvector. -/
theorem exists_mulVec_eq_smul_of_mem_spectrum {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} {μ : ℂ}
    (h : μ ∈ spectrum ℂ M) : ∃ x : Fin k → ℂ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨x, hx, hx0⟩ := h
  refine ⟨x, hx, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hx0
  exact hx0.symm

/-- `l16:thm:truncation` (part: ii) Under the hypotheses of `truncation_lyapunov`, `A₁₁` is
Hurwitz. -/
theorem truncation_hurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    IsHurwitz (A.submatrix (Fin.castLE hrn.le) (Fin.castLE hrn.le)) := by
  -- minimality is not needed: the gap and `A` Hurwitz suffice (Pernebo–Silverman)
  have _ := hmin
  obtain ⟨hA, hanti, hnn, hc, ho⟩ := hbal
  have hLo : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C) := by
    rw [← ho]; exact (obsGramianInf_spec A C hA).2.2.2.1
  have hLc : Aᵀᵀ * diagonal σ + diagonal σ * Aᵀ = -(Bᵀᵀ * Bᵀ) := by
    rw [transpose_transpose, transpose_transpose, ← hc]
    exact (gramianInf_spec A B hA).2.1
  have hd : ∀ j : Fin n, (j : ℕ) < r → σ ⟨r - 1, by omega⟩ ≤ σ j := fun j hj =>
    hanti (show (j : ℕ) ≤ r - 1 by omega)
  have hd' : ∀ j : Fin n, (j : ℕ) < r → 0 < σ j := fun j hj => by
    have := hd j hj
    have := hnn ⟨r, hrn⟩
    linarith
  have hlow : ∀ j : Fin n, r ≤ (j : ℕ) → σ j ≤ σ ⟨r, hrn⟩ := fun j hj =>
    hanti (show r ≤ (j : ℕ) from hj)
  intro μ hμ
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_smul_of_mem_spectrum hμ
  by_contra hneg
  set w : Fin n → ℂ := fun j => if h : (j : ℕ) < r then v ⟨j, h⟩ else 0 with hw
  have hwsupp : ∀ j : Fin n, r ≤ (j : ℕ) → w j = 0 := fun j hj => by
    simp [hw, not_lt.2 hj]
  have hweig : ∀ j : Fin n, (j : ℕ) < r → (toℂ A *ᵥ w) j = μ * w j := by
    intro j hj
    have h1 := congrFun hv ⟨j, hj⟩
    simp only [hw, dite_eq_left hj]
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    simp only [mulVec, dotProduct]
    symm
    refine Fintype.sum_of_injective (Fin.castLE hrn.le) (Fin.castLE_injective _) _ _
      (fun l hl => ?_) (fun k => ?_)
    · have : ¬ (l : ℕ) < r := fun h => hl ⟨⟨l, h⟩, rfl⟩
      simp [this]
    · simp [toℂ]
  have hw0 : w ≠ 0 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
    intro h
    apply hk
    have := congrFun h (Fin.castLE hrn.le k)
    simpa [hw] using this
  have hre : μ.re = 0 :=
    le_antisymm ((lyapunov_diagonal_eigvec_re_nonpos A C σ r hLo hd' μ w hwsupp hweig).1 hw0)
        (not_lt.1 hneg)
  have hre' : (starRingEnd ℂ μ).re = 0 := by simpa using hre
  -- the subspace `V` of such vectors, invariant under `Σ²`
  let V : Submodule ℂ (Fin n → ℂ) :=
    { carrier := {x | (∀ j : Fin n, r ≤ (j : ℕ) → x j = 0) ∧
        ∀ j : Fin n, (j : ℕ) < r → (toℂ A *ᵥ x) j = μ * x j}
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · simp [hx1 j hj, hy1 j hj]
        · simp [mulVec_add, hx2 j hj, hy2 j hj, mul_add]
      zero_mem' := ⟨fun _ _ => rfl, fun j _ => by simp⟩
      smul_mem' := by
        rintro c x ⟨hx1, hx2⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · simp [hx1 j hj]
        · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, hx2 j hj]
          ring }
  let D2 : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((σ i ^ 2 : ℝ) : ℂ)
  have hstep : ∀ x ∈ V, toℂ C *ᵥ x = 0 ∧ toℂ Bᵀ *ᵥ (fun i => (σ i : ℂ) * x i) = 0 ∧
      D2 *ᵥ x ∈ V := by
    rintro x ⟨hx1, hx2⟩
    obtain ⟨hCx, hx3⟩ := (lyapunov_diagonal_eigvec_re_nonpos A C σ r hLo hd' μ x hx1 hx2).2 hre
    have hx4 : ∀ j : Fin n, r ≤ (j : ℕ) → (fun i => (σ i : ℂ) * x i) j = 0 := fun j hj => by
      simp [hx1 j hj]
    obtain ⟨hBx, hx5⟩ := (lyapunov_diagonal_eigvec_re_nonpos Aᵀ Bᵀ σ r hLc hd' (starRingEnd ℂ μ) _
        hx4 hx3).2 hre'
    refine ⟨hCx, hBx, fun j hj => ?_, fun j hj => ?_⟩
    · simp [D2, mulVec_diagonal, hx1 j hj]
    · have h5 := hx5 j hj
      simp only [transpose_transpose, Complex.conj_conj] at h5
      have hD2x : D2 *ᵥ x = fun i => (σ i : ℂ) * ((σ i : ℂ) * x i) := by
        funext i
        simp [D2, mulVec_diagonal]
        ring
      rw [hD2x, h5]
  have hinv : ∀ x ∈ V, D2.mulVecLin x ∈ V := fun x hx => (hstep x hx).2.2
  let f : Module.End ℂ V := D2.mulVecLin.restrict hinv
  have : Nontrivial V := by
    refine nontrivial_of_ne (⟨w, hwsupp, hweig⟩ : V) 0 ?_
    intro h
    exact hw0 (congrArg Subtype.val h)
  obtain ⟨μ', hμ'⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨x, hxV⟩, hx⟩ := hμ'.exists_hasEigenvector
  have hfx : D2 *ᵥ x = μ' • x := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx.1)
    simpa [f] using this
  have hx0 : x ≠ 0 := fun h => hx.2 (Subtype.ext h)
  obtain ⟨hx1, hx2⟩ := hxV
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx0
  have hkr : (k : ℕ) < r := by
    by_contra h
    exact hk (hx1 k (not_lt.1 h))
  -- `x` is an eigenvector of `Σ` with eigenvalue `s = σ_k`
  set s := σ k with hs
  have hspos : 0 < s := hd' k hkr
  have hμ'k : μ' = ((σ k ^ 2 : ℝ) : ℂ) := by
    have := congrFun hfx k
    simp only [D2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hk this).symm
  have hDx : (fun i => (σ i : ℂ) * x i) = (s : ℂ) • x := by
    funext i
    have := congrFun hfx i
    simp only [D2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hμ'k] at this ⊢
    by_cases hxi : x i = 0
    · simp [hxi]
    · have h2 : σ i ^ 2 = σ k ^ 2 := by exact_mod_cast mul_right_cancel₀ hxi this
      have h3 : σ i = σ k := (sq_eq_sq₀ (hnn i) (hnn k)).1 h2
      rw [h3]
  obtain ⟨hCx, hBx, -⟩ := hstep x ⟨hx1, hx2⟩
  rw [hDx, mulVec_smul] at hBx
  have hBx' : toℂ Bᵀ *ᵥ x = 0 := by
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    exact (smul_eq_zero.1 hBx).resolve_left hs0
  have hO := lyapunov_diagonal_mulVec_toℂ A C σ hLo x
  have hK := lyapunov_diagonal_mulVec_toℂ Aᵀ Bᵀ σ hLc x
  rw [hDx, hCx, mulVec_zero, neg_zero, mulVec_smul] at hO
  rw [hDx, hBx', mulVec_zero, neg_zero, mulVec_smul, transpose_transpose] at hK
  -- the lower coordinates of `Ax` vanish, so `x` is an eigenvector of `A`
  have hAx : toℂ A *ᵥ x = μ • x := by
    funext j
    by_cases hj : (j : ℕ) < r
    · rw [hx2 j hj, Pi.smul_apply, smul_eq_mul]
    · have hj' := not_lt.1 hj
      rw [Pi.smul_apply, hx1 j hj', smul_zero]
      have hO' := congrFun hO j
      have hK' := congrFun hK j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hO' hK'
      have hlt : σ j < s := by
        have := hlow j hj'
        have := hd k hkr
        linarith
      have hne : ((s ^ 2 - σ j ^ 2 : ℝ) : ℂ) ≠ 0 := by
        have : σ j ^ 2 < s ^ 2 := by nlinarith [hnn j]
        exact_mod_cast (sub_pos.2 this).ne'
      have hkey : ((s ^ 2 - σ j ^ 2 : ℝ) : ℂ) * (toℂ A *ᵥ x) j = 0 := by
        push_cast
        linear_combination (s : ℂ) * hK' - (σ j : ℂ) * hO'
      exact (mul_eq_zero.1 hkey).resolve_left hne
  have hmem := mem_spectrum_of_mulVec_eq_smul_complex hx0 hAx
  have := hA μ hmem
  linarith

/-- Helper (no book label, l16:def:hsv): an antitone vector is determined by the polynomial
`∏ᵢ (X - σᵢ)`. -/
theorem antitone_eq_of_prod_X_sub_C_eq {σ τ : Fin n → ℝ} (hσ : Antitone σ) (hτ : Antitone τ)
    (h : ∏ i, (Polynomial.X - Polynomial.C (σ i)) = ∏ i, (Polynomial.X - Polynomial.C (τ i))) :
    σ = τ := by
  have hr : ∀ f : Fin n → ℝ,
      (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = (List.ofFn f : Multiset ℝ) := by
    intro f
    rw [Finset.prod_eq_multiset_prod]
    have : Finset.univ.val.map (fun i => Polynomial.X - Polynomial.C (f i)) =
        (Finset.univ.val.map f).map (fun a => Polynomial.X - Polynomial.C a) := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C, Fin.univ_val_map]
  have := congrArg Polynomial.roots h
  rw [hr, hr, Multiset.coe_eq_coe] at this
  exact List.ofFn_injective
    (this.eq_of_sortedGE (List.sortedGE_ofFn_iff.2 hσ) (List.sortedGE_ofFn_iff.2 hτ))

/-- Helper (no book label, l16:def:hsv): the squares of an antitone nonnegative vector are
antitone. -/
theorem antitone_sq_of_nonneg {σ : Fin n → ℝ} (hσ : Antitone σ) (h0 : ∀ i, 0 ≤ σ i) :
    Antitone fun i => σ i ^ 2 :=
  fun _ j hij => pow_le_pow_left₀ (h0 j) (hσ hij) 2

/-- `l16:def:hsv` (part: well defined) For `A` Hurwitz the Hankel singular values exist and are
unique: exactly one antitone nonnegative `σ` has `σᵢ²` as the eigenvalues of `W_cW_o`.
DECISION: the book's definition presupposes this (the eigenvalues are real and nonnegative by
l16:pro:product); it is stated so that "the Hankel singular values" names one vector. -/
theorem hsv_exists_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃! σ : Fin n → ℝ, IsHSV A B C σ := by
  obtain ⟨S, hS, hS2⟩ := exists_psd_sqrt (gramianInf_posSemidef A B hA)
  obtain ⟨hcp, hM, -⟩ := gramian_product_eigs A B C hA S hS hS2
  have hH := hM.1
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have h0 : ∀ j, 0 ≤ hH.eigenvalues₀ j := by
    intro j
    have := hM.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) j)
    simp only [IsHermitian.eigenvalues] at this
    rwa [Equiv.symm_apply_apply] at this
  set σ : Fin n → ℝ := fun i => Real.sqrt (hH.eigenvalues₀ (Fin.cast hcard.symm i)) with hσdef
  have hσa : Antitone σ := fun i j hij =>
    Real.sqrt_le_sqrt (hH.eigenvalues₀_antitone
      (show Fin.cast hcard.symm i ≤ Fin.cast hcard.symm j from hij))
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => Real.sqrt_nonneg _
  have hchar : (gramianInf A B * obsGramianInf A C).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
    rw [hcp, hH.charpoly_eq]
    simp only [hσdef, Real.sq_sqrt (h0 _), IsHermitian.eigenvalues, RCLike.ofReal_real_eq_id,
      id]
    rw [Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      (fun j => Polynomial.X - Polynomial.C (hH.eigenvalues₀ j))]
    exact (Equiv.prod_comp (finCongr hcard.symm)
      (fun j => Polynomial.X - Polynomial.C (hH.eigenvalues₀ j))).symm
  refine ⟨σ, ⟨hA, hσa, hσ0, hchar⟩, fun τ hτ => ?_⟩
  obtain ⟨-, hτa, hτ0, hτc⟩ := hτ
  have := antitone_eq_of_prod_X_sub_C_eq (antitone_sq_of_nonneg hτa hτ0) (antitone_sq_of_nonneg hσa
      hσ0)
    (hτc.symm.trans hchar)
  funext i
  exact (sq_eq_sq₀ (hτ0 i) (hσ0 i)).1 (congrFun this i)

/-- Helper (no book label, l16:def:hsv): `charpoly (diag d · diag d) = ∏ᵢ (X - dᵢ²)`. -/
theorem charpoly_diagonal_mul_diagonal {k : ℕ} (d : Fin k → ℝ) :
    (diagonal d * diagonal d).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i ^ 2)) := by
  rw [diagonal_mul_diagonal, charpoly_diagonal]
  simp [sq]

/-- `l16:thm:balanced` Balancing transformation. For a minimal realization with `A` Hurwitz:
`W_c > 0` and `W_o > 0`; for any `R` with `W_c = RᵀR` and any spectral decomposition
`RW_oRᵀ = UΣ²Uᵀ` (`U` orthogonal, `σ₁ ≥ ⋯ ≥ σₙ > 0`), `T = RᵀUΣ^{-1/2}` is invertible, the
realization `(T⁻¹AT, T⁻¹B, CT)` is balanced with Gramians `Σ`, and the `σᵢ` are the Hankel
singular values of `(A, B, C)`.
DECISION: "minimal" is minimal for its own impulse response `Ce^{At}B`. -/
theorem balancing (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B))
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : gramianInf A B = Rᵀ * R)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (σ : Fin n → ℝ) (hσ : Antitone σ)
    (hσpos : ∀ i, 0 < σ i)
    (hspec : R * obsGramianInf A C * Rᵀ = U * diagonal (fun i => σ i ^ 2) * Uᵀ) :
    let T := Rᵀ * U * diagonal (fun i => 1 / Real.sqrt (σ i))
    (gramianInf A B).PosDef ∧ (obsGramianInf A C).PosDef ∧
    IsUnit T.det ∧ IsBalanced (T⁻¹ * A * T) (T⁻¹ * B) (C * T) σ ∧
    gramianInf (T⁻¹ * A * T) (T⁻¹ * B) = diagonal σ ∧
    obsGramianInf (T⁻¹ * A * T) (C * T) = diagonal σ ∧
    IsHSV A B C σ := by
  intro T
  have hreal : IsRealization A B C (fun t => C * expm A t * B) := fun _ _ => rfl
  obtain ⟨hctrl, hobs⟩ := (minimal_iff _ A B C hreal).1 hmin
  have hWc : (gramianInf A B).PosDef := (gramianInf_spec A B hA).2.2.2.2 hctrl
  have hWo : (obsGramianInf A C).PosDef := by
    rw [obsGramianInf_eq_gramianInf]
    exact (gramianInf_spec _ _ (isHurwitz_transpose A hA)).2.2.2.2
      fun t ht => ((duality A C).2.2.2 t ht).1 (hobs t ht)
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => 1 / Real.sqrt (σ i)) with hDdef
  have hsq : ∀ i, Real.sqrt (σ i) * Real.sqrt (σ i) = σ i :=
    fun i => Real.mul_self_sqrt (hσpos i).le
  have hsqpos : ∀ i, 0 < Real.sqrt (σ i) := fun i => Real.sqrt_pos.2 (hσpos i)
  have hD1 : D * diagonal σ * D = 1 := by
    rw [hDdef, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have := hsqpos i
    field_simp
    rw [Real.sq_sqrt (hσpos i).le]
  have hD2 : D * diagonal (fun i => σ i ^ 2) * D = diagonal σ := by
    rw [hDdef, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    have := hsqpos i
    field_simp
    rw [Real.sq_sqrt (hσpos i).le]
    ring
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hTdet : IsUnit T.det := by
    have hR0 : R.det ≠ 0 := by
      intro h0
      have := hWc.det_pos
      rw [hR, det_mul, det_transpose, h0, mul_zero] at this
      exact lt_irrefl _ this
    have hU0 : U.det ≠ 0 := by
      intro h0
      have := congrArg det hU
      rw [det_mul, det_transpose, h0, mul_zero, det_one] at this
      exact zero_ne_one this
    have hD0 : D.det ≠ 0 := by
      rw [hDdef, det_diagonal, Finset.prod_ne_zero_iff]
      intro i _
      exact one_div_ne_zero (hsqpos i).ne'
    change IsUnit (Rᵀ * U * D).det
    rw [isUnit_iff_ne_zero, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hR0 hU0) hD0
  have hT1 : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul _ hTdet
  have hT2 : Tᵀ * T⁻¹ᵀ = 1 := by rw [← transpose_mul, hT1, transpose_one]
  have hTsig : T * diagonal σ * Tᵀ = gramianInf A B := by
    calc T * diagonal σ * Tᵀ = Rᵀ * U * (D * diagonal σ * D) * Uᵀ * R := by
          simp only [T, hDdef, transpose_mul, diagonal_transpose, transpose_transpose,
            Matrix.mul_assoc]
      _ = Rᵀ * (U * Uᵀ) * R := by rw [hD1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = gramianInf A B := by rw [hUUt, Matrix.mul_one, hR]
  have hTo : Tᵀ * obsGramianInf A C * T = diagonal σ := by
    calc Tᵀ * obsGramianInf A C * T = D * Uᵀ * (R * obsGramianInf A C * Rᵀ) * U * D := by
          simp only [T, hDdef, transpose_mul, diagonal_transpose, transpose_transpose,
            Matrix.mul_assoc]
      _ = D * (Uᵀ * U) * diagonal (fun i => σ i ^ 2) * (Uᵀ * U) * D := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = diagonal σ := by rw [hU, Matrix.mul_one, Matrix.mul_one, hD2]
  obtain ⟨hc, ho, -, hchar⟩ := gramians_transform A B C hA T hTdet
  have hc' : gramianInf (T⁻¹ * A * T) (T⁻¹ * B) = diagonal σ := by
    rw [hc, ← hTsig]
    calc T⁻¹ * (T * diagonal σ * Tᵀ) * T⁻¹ᵀ = (T⁻¹ * T) * diagonal σ * (Tᵀ * T⁻¹ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal σ := by rw [hT1, hT2, Matrix.one_mul, Matrix.mul_one]
  have ho' : obsGramianInf (T⁻¹ * A * T) (C * T) = diagonal σ := by rw [ho, hTo]
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => (hσpos i).le
  refine ⟨hWc, hWo, hTdet, ⟨isHurwitz_similarity A T hA hTdet, hσ, hσ0, hc', ho'⟩, hc', ho',
    hA, hσ, hσ0, ?_⟩
  rw [← hchar, hc', ho', charpoly_diagonal_mul_diagonal]

/-- `l16:thm:truncation` (part: iii) Under the hypotheses of `truncation_lyapunov`,
`(A₁₁, B₁, C₁)` is controllable and observable, hence minimal (for its own impulse response),
and balanced with Gramians `Σ₁`: its Hankel singular values are `σ₁, …, σ_r`. -/
theorem truncation_minimal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    (∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T) ∧ (∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T) ∧
    IsMinimalRealization A₁₁ B₁ C₁ (fun t => C₁ * expm A₁₁ t * B₁) ∧
    IsBalanced A₁₁ B₁ C₁ (σ ∘ ι) ∧ IsHSV A₁₁ B₁ C₁ (σ ∘ ι) := by
  intro ι A₁₁ B₁ C₁
  have hH : IsHurwitz A₁₁ := truncation_hurwitz A B C σ hbal hmin r hr0 hrn hgap
  obtain ⟨hL1, hL2⟩ := truncation_lyapunov A B C σ hbal hmin r hr0 hrn hgap
  obtain ⟨-, hanti, hnn, -, -⟩ := hbal
  have hpos : ∀ i, 0 < (σ ∘ ι) i := by
    intro i
    have h1 : σ ⟨r - 1, by omega⟩ ≤ σ (ι i) := hanti (by
      change ((ι i : Fin n) : ℕ) ≤ r - 1
      simp only [ι, Fin.val_castLE]
      omega)
    have h2 := hnn ⟨r, hrn⟩
    simp only [Function.comp_apply]
    linarith
  have hc : gramianInf A₁₁ B₁ = diagonal (σ ∘ ι) := ((gramianInf_spec _ _ hH).2.2.1 _ hL1).symm
  have ho : obsGramianInf A₁₁ C₁ = diagonal (σ ∘ ι) :=
    ((obsGramianInf_spec _ _ hH).2.2.2.2.1 _ hL2).symm
  have hPD : (diagonal (σ ∘ ι)).PosDef := PosDef.diagonal hpos
  have hctrl : ∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T :=
    (gramianInf_spec _ _ hH).2.2.2.1 (hc ▸ hPD)
  have hobs : ∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T := by
    have h := ho ▸ hPD
    rw [obsGramianInf_eq_gramianInf] at h
    intro T hT
    exact ((duality A₁₁ C₁).2.2.2 T hT).2
      ((gramianInf_spec _ _ (isHurwitz_transpose A₁₁ hH)).2.2.2.1 h T hT)
  have hmono : Antitone (σ ∘ ι) := fun a b hab => hanti (show ι a ≤ ι b from hab)
  refine ⟨hctrl, hobs, (minimal_iff _ A₁₁ B₁ C₁ fun _ _ => rfl).2
    ⟨hctrl, hobs⟩, ⟨hH, hmono, fun i => (hpos i).le, hc, ho⟩, hH, hmono, fun i => (hpos i).le, ?_⟩
  rw [hc, ho, charpoly_diagonal_mul_diagonal]

/-- Helper (no book label, l16:thm:hankelop): `‖v‖² ≤ v ⬝ v` for the sup norm. -/
theorem norm_sq_le_dotProduct_self {k : ℕ} (v : Fin k → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (v ⬝ᵥ v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h0

/-- Helper (no book label, l16:thm:hankelop): the dot product of two square-integrable vector
signals is integrable. -/
theorem integrable_dotProduct_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    {u w : α → Fin k → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) :
    Integrable (fun a => u a ⬝ᵥ w a) μ := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hw2 := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  refine Integrable.mono' ((hu2.add hw2).const_mul k) ?_ (Eventually.of_forall fun a => ?_)
  · exact continuous_dotProduct_fst_snd.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  · rw [Real.norm_eq_abs]
    have h1 : |u a ⬝ᵥ w a| ≤ ∑ _i : Fin k, ‖u a‖ * ‖w a‖ := by
      unfold dotProduct
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have e1 : |u a i| ≤ ‖u a‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (u a) i
      have e2 : |w a i| ≤ ‖w a‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (w a) i
      exact mul_le_mul e1 e2 (abs_nonneg _) (norm_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : ‖u a‖ * ‖w a‖ ≤ ‖u a‖ ^ 2 + ‖w a‖ ^ 2 := by
      nlinarith [norm_nonneg (u a), norm_nonneg (w a)]
    calc _ ≤ _ := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- Helper (no book label, l16:thm:hankelop): `(∫ g) ⬝ x = ∫ g ⬝ x` for integrable `g`. -/
theorem integral_dotProduct_const {α : Type*} [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    {g : α → Fin k → ℝ} (hg : Integrable g μ) (x : Fin k → ℝ) :
    (∫ a, g a ∂μ) ⬝ᵥ x = ∫ a, g a ⬝ᵥ x ∂μ := by
  have hgi := hg.eval
  simp only [dotProduct]
  rw [integral_finsetSum _ (fun i _ => (hgi i).mul_const (x i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_integral hgi, MeasureTheory.integral_mul_const]

/-- Helper (no book label, l16:thm:hankelop): `M (∫ g) = ∫ M g` for integrable `g`. -/
theorem mulVec_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {k l : ℕ}
    (M : Matrix (Fin k) (Fin l) ℝ) {g : α → Fin l → ℝ} (hg : Integrable g μ) :
    M *ᵥ (∫ a, g a ∂μ) = ∫ a, M *ᵥ g a ∂μ := by
  have hgi := hg.eval
  have hMg : ∀ i, Integrable (fun a => (M *ᵥ g a) i) μ := fun i => by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun j _ => (hgi j).const_mul _
  ext i
  rw [eval_integral hMg]
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ => (hgi j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_integral hgi, MeasureTheory.integral_const_mul]

/-- Helper (no book label, l16:thm:hankelop): an entrywise integral of a matrix function times
a vector is the integral of the product. -/
theorem of_setIntegral_apply_mulVec {s : Set ℝ} {k l : ℕ} (M : ℝ → Matrix (Fin k) (Fin l) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) s) (x : Fin l → ℝ) :
    (Matrix.of fun i j => ∫ t in s, M t i j) *ᵥ x = ∫ t in s, M t *ᵥ x := by
  have hMx : ∀ i, Integrable (fun t => (M t *ᵥ x) i) (volume.restrict s) := fun i => by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun j _ => (hM i j).mul_const _
  ext i
  rw [eval_integral hMx]
  simp only [mulVec, dotProduct, of_apply]
  rw [integral_finsetSum _ fun j _ => (hM i j).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const]

/-- Helper (no book label, l16:thm:hankelop): integrability on `(0, ∞)` transfers to
`τ ↦ f(-τ)` on `(-∞, 0]`. -/
theorem integrableOn_Iic_comp_neg_of_Ioi {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Set.Ioi 0)) : IntegrableOn (fun τ => f (-τ)) (Set.Iic 0) := by
  have h : IntegrableOn f (Set.Ici (-0)) := by
    rw [neg_zero]; exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  exact IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) h

/-- Helper (no book label, l16:thm:hankelop): a continuous signal whose squared Euclidean norm
is integrable on `s` is square-integrable on `s`. -/
theorem memLp_two_of_integrableOn_dotProduct_self {s : Set ℝ} {k : ℕ} {f : ℝ → Fin k → ℝ} (hf :
    Continuous f)
    (h : IntegrableOn (fun t => f t ⬝ᵥ f t) s) : MemLp f 2 (volume.restrict s) := by
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 ?_
  refine Integrable.mono' h (hf.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_sq_le_dotProduct_self (f t)

/-- Helper (no book label, l16:thm:hankelop): `(P Q v) ⬝ x = v ⬝ (Qᵀ Pᵀ x)`. -/
theorem mulVec_mulVec_dotProduct_eq_transpose {a b c : ℕ} (P : Matrix (Fin a) (Fin b) ℝ) (Q : Matrix
    (Fin b) (Fin c) ℝ)
    (v : Fin c → ℝ) (x : Fin a → ℝ) : (P *ᵥ (Q *ᵥ v)) ⬝ᵥ x = v ⬝ᵥ (Qᵀ *ᵥ (Pᵀ *ᵥ x)) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, dotProduct_comm, dotProduct_mulVec,
    mulVec_transpose, dotProduct_comm]

/-- Helper (no book label, l16:thm:hankelop, part 1): `𝓛_{r,∞}^* x` is a finite-energy past
input. -/
theorem pastInput_pastReachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) : PastInput (pastReachAdj A B x) := by
  have h7 := (obsGramianInf_spec Aᵀ Bᵀ (isHurwitz_transpose A hA)).2.2.2.2.2.2.1 x
  have hc : Continuous fun τ : ℝ => Bᵀ *ᵥ ((expm A (-τ))ᵀ *ᵥ x) :=
    continuous_const.matrix_mulVec
      ((((continuous_expm A).comp continuous_neg).matrix_transpose).matrix_mulVec
        continuous_const)
  have hint : IntegrableOn (fun τ => (Bᵀ *ᵥ ((expm A (-τ))ᵀ *ᵥ x)) ⬝ᵥ
      (Bᵀ *ᵥ ((expm A (-τ))ᵀ *ᵥ x))) (Set.Iic 0) := by
    simp only [expm_transpose]
    exact integrableOn_Iic_comp_neg_of_Ioi
      (f := fun t => (Bᵀ *ᵥ (expm Aᵀ t *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (expm Aᵀ t *ᵥ x))) h7.1
  unfold PastInput pastReachAdj
  exact (memLp_congr_ae (indicator_ae_eq_restrict measurableSet_Iic.nullMeasurableSet)).2
    (memLp_two_of_integrableOn_dotProduct_self hc hint)

/-- Helper (no book label, l16:thm:hankelop, part 2): for a past input `u`, the integrand of
`𝓛_{r,∞} u` is integrable on `(-∞, 0]`. -/
theorem integrableOn_pastReachOp_integrand (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin
    m) ℝ)
    (hA : IsHurwitz A) {u : ℝ → Fin m → ℝ} (hu : PastInput u) :
    IntegrableOn (fun τ => expm A (-τ) *ᵥ (B *ᵥ u τ)) (Set.Iic 0) := by
  refine Integrable.of_eval fun i => ?_
  have h := integrable_dotProduct_of_memLp_two hu (pastInput_pastReachAdj A B hA (Pi.single i 1))
  refine IntegrableOn.congr_fun h (fun τ hτ => ?_) measurableSet_Iic
  simp only [pastReachAdj, Set.indicator_of_mem hτ]
  rw [← mulVec_mulVec_dotProduct_eq_transpose, dotProduct_single_one]

/-- Helper (no book label, l16:thm:hankelop, part 2): `⟨𝓛_{r,∞} u, x⟩ = ⟨u, 𝓛_{r,∞}^* x⟩`. -/
theorem pastReachOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (u : ℝ → Fin m → ℝ) (hu : PastInput u) (x : Fin n → ℝ) :
    pastReachOp A B u ⬝ᵥ x = ∫ τ in Set.Iic 0, u τ ⬝ᵥ pastReachAdj A B x τ := by
  unfold pastReachOp
  rw [integral_dotProduct_const (integrableOn_pastReachOp_integrand A B hA hu) x]
  refine setIntegral_congr_fun measurableSet_Iic fun τ hτ => ?_
  simp only [pastReachAdj, Set.indicator_of_mem hτ]
  exact mulVec_mulVec_dotProduct_eq_transpose _ _ _ _

/-- Helper (no book label, l16:thm:hankelop, part 3): `𝓛_{r,∞} 𝓛_{r,∞}^* = W_c`. -/
theorem pastReachOp_pastReachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    pastReachOp A B (pastReachAdj A B x) = gramianInf A B *ᵥ x := by
  unfold pastReachOp
  have h : ∫ τ in Set.Iic 0, expm A (-τ) *ᵥ (B *ᵥ pastReachAdj A B x τ) =
      ∫ τ in Set.Iic 0, (fun t => (expm A t * B * Bᵀ * (expm A t)ᵀ) *ᵥ x) (-τ) :=
    setIntegral_congr_fun measurableSet_Iic fun τ hτ => by
      simp only [pastReachAdj, Set.indicator_of_mem hτ, mulVec_mulVec, Matrix.mul_assoc]
  rw [h, integral_comp_neg_Iic (0 : ℝ) (fun t => (expm A t * B * Bᵀ * (expm A t)ᵀ) *ᵥ x),
    neg_zero, gramianInf]
  exact (of_setIntegral_apply_mulVec (fun t => expm A t * B * Bᵀ * (expm A t)ᵀ)
    (gramianInf_spec A B hA).1 x).symm

/-- Helper (no book label, l16:thm:hankelop, part 4): `𝓛_{o,∞} x` is continuous and of finite
energy on `[0, ∞)`. -/
theorem continuousOn_and_memLp_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    ContinuousOn (obsOp A C x) (Set.Ici 0) ∧
      MemLp (obsOp A C x) 2 (volume.restrict (Set.Ioi 0)) := by
  have hc : Continuous (obsOp A C x) :=
    continuous_const.matrix_mulVec ((continuous_expm A).matrix_mulVec continuous_const)
  exact ⟨hc.continuousOn,
    memLp_two_of_integrableOn_dotProduct_self hc ((obsGramianInf_spec A C hA).2.2.2.2.2.2.1 x).1⟩

/-- Helper (no book label, l16:thm:hankelop, part 5): `⟨𝓛_{o,∞} x, y⟩ = ⟨x, 𝓛_{o,∞}^* y⟩`. -/
theorem integral_obsOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (y : ℝ → Fin p → ℝ) (hy : MemLp y 2 (volume.restrict (Set.Ioi 0)))
    (x : Fin n → ℝ) :
    ∫ t in Set.Ioi 0, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsInfAdj A C y := by
  have hint : IntegrableOn (fun t => (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)) (Set.Ioi 0) := by
    refine Integrable.of_eval fun i => ?_
    have h := integrable_dotProduct_of_memLp_two hy (continuousOn_and_memLp_obsOp A C hA (Pi.single
        i 1)).2
    refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
    rw [← dotProduct_single_one ((expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)), mulVec_mulVec_dotProduct_eq_transpose,
      transpose_transpose, transpose_transpose]
    rfl
  unfold obsInfAdj
  rw [dotProduct_comm, integral_dotProduct_const hint x]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [mulVec_mulVec_dotProduct_eq_transpose, transpose_transpose, transpose_transpose,
      dotProduct_comm]
  rfl

/-- Helper (no book label, l16:thm:hankelop, part 6): `𝓛_{o,∞}^* 𝓛_{o,∞} = W_o`. -/
theorem obsInfAdj_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    obsInfAdj A C (obsOp A C x) = obsGramianInf A C *ᵥ x := by
  unfold obsGramianInf
  rw [of_setIntegral_apply_mulVec (fun t => (expm A t)ᵀ * Cᵀ * C * expm A t)
    (obsGramianInf_spec A C hA).1 x]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [obsOp, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l16:thm:hankelop, part 7): the Hankel operator as a convolution. -/
theorem obsOp_pastReachOp_eq_integral (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (u : ℝ → Fin m → ℝ) (hu : PastInput u)
    (t : ℝ) :
    obsOp A C (pastReachOp A B u) t = ∫ τ in Set.Iic 0, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)) ∧
      obsOp A C (pastReachOp A B u) t = ∫ τ in Set.Iic 0, (C * expm A (t - τ) * B) *ᵥ u τ := by
  have h : obsOp A C (pastReachOp A B u) t =
      ∫ τ in Set.Iic 0, (C * expm A t) *ᵥ (expm A (-τ) *ᵥ (B *ᵥ u τ)) := by
    rw [obsOp, mulVec_mulVec, pastReachOp,
      mulVec_integral _ (integrableOn_pastReachOp_integrand A B hA hu)]
  have he : ∀ τ, expm A (t - τ) = expm A t * expm A (-τ) := fun τ => by
    rw [sub_eq_add_neg, expm_add]
  refine ⟨h.trans ?_, h.trans ?_⟩ <;> congr 1 <;> funext τ <;>
    simp only [he, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l16:thm:hankelop, part 8): membership in `ker (M - μI)`. -/
theorem mem_ker_sub_smul_one_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (μ : ℝ) (v : Fin k → ℝ) :
    v ∈ LinearMap.ker (M - μ • 1).mulVecLin ↔ M *ᵥ v = μ • v := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- Helper (no book label, l16:thm:hankelop, part 8): for `μ ≠ 0`, `XY` and `YX` have
eigenspaces of the same dimension. -/
theorem finrank_ker_mul_sub_smul_comm {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℝ) {μ : ℝ}
    (hμ : μ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (X * Y - μ • 1).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (Y * X - μ • 1).mulVecLin) := by
  have key : ∀ P Q : Matrix (Fin k) (Fin k) ℝ,
      Module.finrank ℝ (LinearMap.ker (P * Q - μ • 1).mulVecLin) ≤
        Module.finrank ℝ (LinearMap.ker (Q * P - μ • 1).mulVecLin) := by
    intro P Q
    let f := (Q.mulVecLin.domRestrict (LinearMap.ker (P * Q - μ • 1).mulVecLin)).codRestrict
      (LinearMap.ker (Q * P - μ • 1).mulVecLin) fun v => by
        have hv := (mem_ker_sub_smul_one_iff _ _ _).1 v.2
        rw [mem_ker_sub_smul_one_iff, LinearMap.domRestrict_apply, mulVecLin_apply, mulVec_mulVec,
          Matrix.mul_assoc, ← mulVec_mulVec, hv, mulVec_smul]
    refine LinearMap.finrank_le_finrank_of_injective (f := f) fun v w hvw => ?_
    have h1 : Q *ᵥ (v : Fin k → ℝ) = Q *ᵥ w := congrArg Subtype.val hvw
    have h2 := congrArg (P *ᵥ ·) h1
    simp only [mulVec_mulVec] at h2
    rw [(mem_ker_sub_smul_one_iff _ _ _).1 v.2, (mem_ker_sub_smul_one_iff _ _ _).1 w.2] at h2
    exact Subtype.ext (smul_right_injective _ hμ h2)
  exact le_antisymm (key X Y) (key Y X)

/-- Helper (no book label, l16:thm:hankelop, part 8): for a real symmetric matrix, the
dimension of the eigenspace of `μ` is the multiplicity of `μ` as a root of the characteristic
polynomial. -/
theorem finrank_ker_sub_smul_eq_rootMultiplicity {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (M - μ • 1).mulVecLin) = M.charpoly.rootMultiplicity μ := by
  set U : Matrix (Fin k) (Fin k) ℝ := (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hs : M = U * diagonal hM.eigenvalues * star U := by
    conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hM.eigenvectorUnitary).2
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hM.eigenvectorUnitary).2
  have hdet : IsUnit U.det := Matrix.isUnit_det_of_right_inverse hUU
  have hdet' : IsUnit (star U).det := Matrix.isUnit_det_of_right_inverse hUU'
  have hsub : M - μ • 1 = U * diagonal (fun i => hM.eigenvalues i - μ) * star U := by
    have hd : diagonal (fun i => hM.eigenvalues i - μ) = diagonal hM.eigenvalues - μ • 1 := by
      rw [smul_one_eq_diagonal, diagonal_sub]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hUU, ← hs]
  have hrank : (M - μ • 1).rank = Fintype.card {i // hM.eigenvalues i - μ ≠ 0} := by
    rw [hsub, rank_mul_eq_left_of_isUnit_det _ _ hdet', rank_mul_eq_right_of_isUnit_det _ _ hdet,
      rank_diagonal]
  have hnull := LinearMap.finrank_range_add_finrank_ker (M - μ • 1).mulVecLin
  rw [Module.finrank_fin_fun] at hnull
  change (M - μ • 1).rank + _ = k at hnull
  have hroot : M.charpoly.rootMultiplicity μ = Fintype.card {i // hM.eigenvalues i = μ} := by
    classical
    rw [← Polynomial.count_roots, hM.roots_charpoly_eq_eigenvalues, Multiset.count_map,
      Fintype.card_subtype]
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    simp only [eq_comm (a := μ)]
    rfl
  have hcard : Fintype.card {i // hM.eigenvalues i = μ} +
      Fintype.card {i // hM.eigenvalues i - μ ≠ 0} = k := by
    simp only [ne_eq, sub_eq_zero]
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := Fintype.card_subtype_le (fun i => hM.eigenvalues i = μ)
    rw [Fintype.card_fin] at this
    omega
  omega

/-- Helper (no book label, l16:thm:hankelop, part 8): a real PSD matrix has a PSD square
root. -/
theorem exists_posSemidef_mul_self_eq {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ} (hW : W.PosSemidef) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ, S.PosSemidef ∧ S * S = W := by
  set U : Matrix (Fin k) (Fin k) ℝ := (hW.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hs : W = U * diagonal hW.1.eigenvalues * star U := by
    conv_lhs => rw [hW.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hW.1.eigenvectorUnitary).2
  refine ⟨U * diagonal (fun i => Real.sqrt (hW.1.eigenvalues i)) * star U, ?_, ?_⟩
  · rw [star_eq_conjTranspose]
    exact (posSemidef_diagonal_iff.2 fun i => Real.sqrt_nonneg _).mul_mul_conjTranspose_same U
  · calc _ = U * (diagonal (fun i => Real.sqrt (hW.1.eigenvalues i)) * (star U * U) *
          diagonal (fun i => Real.sqrt (hW.1.eigenvalues i))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal hW.1.eigenvalues * star U := by
          rw [hUU', Matrix.mul_one, diagonal_mul_diagonal]
          rw [show (fun i => Real.sqrt (hW.1.eigenvalues i) * Real.sqrt (hW.1.eigenvalues i)) =
            hW.1.eigenvalues from funext fun i => Real.mul_self_sqrt (hW.eigenvalues_nonneg i)]
      _ = W := hs.symm

/-- Helper (no book label, l16:thm:hankelop, part 8): `𝓛_{r,∞}^*` is linear. -/
theorem pastReachAdj_add_smul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x y : Fin n → ℝ) (c : ℝ) :
    pastReachAdj A B (x + y) = pastReachAdj A B x + pastReachAdj A B y ∧
      pastReachAdj A B (c • x) = c • pastReachAdj A B x := by
  constructor <;> funext τ <;> by_cases hτ : τ ∈ Set.Iic (0 : ℝ) <;>
    simp [pastReachAdj, Set.indicator_of_mem, Set.indicator_of_notMem, hτ, mulVec_add,
      mulVec_smul]

/-- Helper (no book label, l16:thm:hankelop, part 8): `𝓛_{r,∞}(c u) = c 𝓛_{r,∞} u`. -/
theorem pastReachOp_smul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (c : ℝ) : pastReachOp A B (c • u) = c • pastReachOp A B u := by
  simp only [pastReachOp, Pi.smul_apply, mulVec_smul, MeasureTheory.integral_smul]

/-- Helper (no book label, l16:thm:hankelop, part 8): for `μ ≠ 0` the span of the
`μ`-eigenvectors of `Γ^*Γ` is finite-dimensional, of the dimension of `ker(W_cW_o - μI)`. -/
theorem finrank_hankel_eigenspace_eq_finrank_ker (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) {μ : ℝ} (hμ : μ ≠ 0) :
    FiniteDimensional ℝ (Submodule.span ℝ {u | PastInput u ∧
      pastReachAdj A B (obsInfAdj A C (obsOp A C (pastReachOp A B u))) = μ • u}) ∧
    Module.finrank ℝ (Submodule.span ℝ {u | PastInput u ∧
      pastReachAdj A B (obsInfAdj A C (obsOp A C (pastReachOp A B u))) = μ • u}) =
      Module.finrank ℝ
        (LinearMap.ker (gramianInf A B * obsGramianInf A C - μ • 1).mulVecLin) := by
  set Wc := gramianInf A B
  set Wo := obsGramianInf A C
  set E := LinearMap.ker (Wc * Wo - μ • 1).mulVecLin
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (ℝ → Fin m → ℝ) :=
    { toFun := fun v => pastReachAdj A B (Wo *ᵥ v)
      map_add' := fun v w => by
        rw [mulVec_add, (pastReachAdj_add_smul A B _ _ 0).1]
      map_smul' := fun c v => by
        rw [mulVec_smul, (pastReachAdj_add_smul A B _ 0 c).2]
        rfl }
  have hΦ : ∀ v, Φ v = pastReachAdj A B (Wo *ᵥ v) := fun _ => rfl
  have hspan : Submodule.span ℝ {u | PastInput u ∧
      pastReachAdj A B (obsInfAdj A C (obsOp A C (pastReachOp A B u))) = μ • u} =
      LinearMap.range (Φ.domRestrict E) := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro u ⟨-, heq⟩
      rw [obsInfAdj_obsOp A C hA] at heq
      refine ⟨μ⁻¹ • pastReachOp A B u, ?_, ?_⟩
      · have h1 : Wc *ᵥ (Wo *ᵥ pastReachOp A B u) = μ • pastReachOp A B u := by
          rw [← pastReachOp_pastReachAdj A B hA, heq, pastReachOp_smul]
        change _ ∈ E
        rw [mem_ker_sub_smul_one_iff, mulVec_smul, ← mulVec_mulVec, h1, smul_comm]
      · rw [hΦ, mulVec_smul, (pastReachAdj_add_smul A B _ 0 _).2, heq, smul_smul,
          inv_mul_cancel₀ hμ, one_smul]
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      have hv' : Wc *ᵥ (Wo *ᵥ v) = μ • v := by
        rw [mulVec_mulVec]; exact (mem_ker_sub_smul_one_iff _ _ _).1 hv
      apply Submodule.subset_span
      refine ⟨pastInput_pastReachAdj A B hA _, ?_⟩
      rw [hΦ, pastReachOp_pastReachAdj A B hA, obsInfAdj_obsOp A C hA, hv', mulVec_smul,
        (pastReachAdj_add_smul A B _ 0 _).2]
  have hinj : Function.Injective (Φ.domRestrict E) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : Φ v = 0 := hv
    have h1 := congrArg (pastReachOp A B) h0
    rw [hΦ, pastReachOp_pastReachAdj A B hA, mulVec_mulVec, (mem_ker_sub_smul_one_iff _ _ _).1 v.2,
      show (0 : ℝ → Fin m → ℝ) = (0 : ℝ) • 0 from (zero_smul ℝ _).symm,
      pastReachOp_smul, zero_smul] at h1
    exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left hμ)
  rw [hspan]
  exact ⟨inferInstance, LinearMap.finrank_range_of_inj hinj⟩

/-- `l16:thm:hankelop` The Hankel operator (`A` Hurwitz). With `𝓛_{r,∞}u = ∫_{-∞}^0 e^{-Aτ}Bu(τ)dτ`
on finite-energy past inputs (`PastInput`, `pastReachOp`) and `𝓛_{o,∞}x = Ce^{At}x` on
`t ≥ 0` (`obsOp`): `𝓛_{r,∞}^* x = Bᵀe^{-Aᵀτ}x` (`pastReachAdj`) is a finite-energy past input and
the adjoint of `𝓛_{r,∞}`, and `𝓛_{r,∞}𝓛_{r,∞}^* = W_c`; `𝓛_{o,∞}x` is continuous of finite
energy on `[0, ∞)`, `𝓛_{o,∞}^* y = ∫_0^∞ e^{Aᵀt}Cᵀy(t)dt` (`obsInfAdj`) is its adjoint, and
`𝓛_{o,∞}^*𝓛_{o,∞} = W_o`; `Γ = 𝓛_{o,∞}𝓛_{r,∞}` is
`(Γu)(t) = ∫_{-∞}^0 Ce^{A(t-τ)}Bu(τ)dτ = ∫_{-∞}^0 h(t-τ)u(τ)dτ`, `t ≥ 0`; and every nonzero real
`μ` is an eigenvalue of `Γ^*Γ` with multiplicity equal to its multiplicity as an eigenvalue of
`W_cW_o` (in particular `0` when it is not one).
DECISION: input class square-integrable on `(-∞, 0]` (the book: piecewise continuous of finite
energy), outputs continuous of finite energy on `[0, ∞)`, inner products `∫ u ⬝ v`; the adjoints
are given by their formulas, and the adjoint identities are claims; `Γ^* = 𝓛_{r,∞}^*𝓛_{o,∞}^*`;
the multiplicity of an eigenvalue `μ` of the self-adjoint `Γ^*Γ` is the dimension of its
eigenspace (claimed finite-dimensional), that of `W_cW_o` the root multiplicity in its
characteristic polynomial (the eigenvalues of `W_cW_o` are real: l16:pro:product). -/
theorem hankel_operator (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Γ : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun u => obsOp A C (pastReachOp A B u)
    let ΓsΓ : (ℝ → Fin m → ℝ) → ℝ → Fin m → ℝ :=
      fun u => pastReachAdj A B (obsInfAdj A C (Γ u))
    (∀ x : Fin n → ℝ, PastInput (pastReachAdj A B x)) ∧
    (∀ u : ℝ → Fin m → ℝ, PastInput u → ∀ x : Fin n → ℝ,
      pastReachOp A B u ⬝ᵥ x = ∫ τ in Set.Iic 0, u τ ⬝ᵥ pastReachAdj A B x τ) ∧
    (∀ x : Fin n → ℝ, pastReachOp A B (pastReachAdj A B x) = Wc *ᵥ x) ∧
    (∀ x : Fin n → ℝ, ContinuousOn (obsOp A C x) (Set.Ici 0) ∧
      MemLp (obsOp A C x) 2 (volume.restrict (Set.Ioi 0))) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Ici 0) →
      MemLp y 2 (volume.restrict (Set.Ioi 0)) → ∀ x : Fin n → ℝ,
        ∫ t in Set.Ioi 0, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsInfAdj A C y) ∧
    (∀ x : Fin n → ℝ, obsInfAdj A C (obsOp A C x) = Wo *ᵥ x) ∧
    (∀ u : ℝ → Fin m → ℝ, PastInput u → ∀ t : ℝ, 0 ≤ t →
      Γ u t = ∫ τ in Set.Iic 0, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)) ∧
      Γ u t = ∫ τ in Set.Iic 0, (C * expm A (t - τ) * B) *ᵥ u τ) ∧
    ∀ μ : ℝ, μ ≠ 0 →
      FiniteDimensional ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) ∧
      Module.finrank ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) =
        (Wc * Wo).charpoly.rootMultiplicity μ := by
  intro Wc Wo Γ ΓsΓ
  refine ⟨pastInput_pastReachAdj A B hA, pastReachOp_dot A B hA, pastReachOp_pastReachAdj A B hA,
    continuousOn_and_memLp_obsOp A C hA, fun y _ hy x => integral_obsOp_dot A C hA y hy x,
    obsInfAdj_obsOp A C hA, fun u hu t _ => obsOp_pastReachOp_eq_integral A B C hA u hu t,
    fun μ hμ => ?_⟩
  obtain ⟨hfd, hfr⟩ := finrank_hankel_eigenspace_eq_finrank_ker A B C hA hμ
  refine ⟨hfd, hfr.trans ?_⟩
  obtain ⟨S, hS, hS2⟩ := exists_posSemidef_mul_self_eq (gramianInf_posSemidef A B hA)
  have hGP := gramian_product_eigs A B C hA S hS hS2
  dsimp only at hGP
  obtain ⟨hchar, hpsd, -⟩ := hGP
  change _ = (gramianInf A B * obsGramianInf A C).charpoly.rootMultiplicity μ
  rw [hchar, ← finrank_ker_sub_smul_eq_rootMultiplicity hpsd.isHermitian, ← hS2, Matrix.mul_assoc,
    finrank_ker_mul_sub_smul_comm S (S * obsGramianInf A C) hμ]

/-! ## The lower bound of `l16:thm:errorbound`

A reduced model of order `r` cannot beat `σ_{r+1}`: inputs `u_y(t) = Bᵀe^{Aᵀ(T-t)}y` on `[0, T]`
reach `W_c(T) y` at cost `yᵀW_c(T)y`; choosing `y ≠ 0` on the first `r + 1` balanced
coordinates with the reduced state `0` at `T` (`r` linear conditions), the error after `T` is
the free response from `W_c(T) y`, of energy `(W_c y)ᵀ Σ (W_c y)`, and `W_c(T) → Σ`. -/

/-- Helper (no book label, l16:thm:errorbound): the input `u_y(t) = Bᵀe^{Aᵀ(T-t)}y`. -/
noncomputable def adjInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) : ℝ → Fin m → ℝ :=
  fun t => Bᵀ *ᵥ ((expm A (T - t))ᵀ *ᵥ y)

/-- Helper (no book label, l16:thm:errorbound): the cross Gramian
`∫₀ᵀ e^{A₁t}B₁Bᵀe^{Aᵀt} dt`, entrywise. -/
noncomputable def crossGramian {k : ℕ} (A₁ : Matrix (Fin k) (Fin k) ℝ)
    (B₁ : Matrix (Fin k) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in (0)..T, (expm A₁ t * B₁ * Bᵀ * (expm A t)ᵀ) i j

/-- Helper (no book label, l16:thm:errorbound): `u_y` is continuous. -/
theorem continuous_adjInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) : Continuous (adjInput A B T y) :=
  continuous_const.matrix_mulVec
    (((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose.matrix_mulVec
      continuous_const)

/-- Helper (no book label, l16:thm:errorbound): `𝓛_c(T) u_y = (cross Gramian) y` for any
system `(A₁, B₁)` driven by `u_y`. -/
theorem finalState_adjInput {k : ℕ} (A₁ : Matrix (Fin k) (Fin k) ℝ)
    (B₁ : Matrix (Fin k) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) :
    finalState A₁ B₁ T 0 (adjInput A B T y) = crossGramian A₁ B₁ A B T *ᵥ y := by
  have hF : Continuous fun t => expm A₁ t * B₁ * Bᵀ * (expm A t)ᵀ :=
    ((((continuous_expm A₁).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hg : Continuous fun t => (expm A₁ t * B₁ * Bᵀ * (expm A t)ᵀ) *ᵥ y :=
    hF.matrix_mulVec continuous_const
  have hM : crossGramian A₁ B₁ A B T *ᵥ y =
      ∫ t in (0)..T, (expm A₁ t * B₁ * Bᵀ * (expm A t)ᵀ) *ᵥ y := by
    ext i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ)
      i).intervalIntegral_comp_comm
      (hg.intervalIntegrable (μ := volume) 0 T)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]
    simp only [mulVec, dotProduct, crossGramian, of_apply]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_mul_const]
    · exact fun j _ => ((hF.matrix_elem i j).intervalIntegrable 0 T).mul_const _
  rw [hM, finalState, mulVec_zero, zero_add]
  have := intervalIntegral.integral_comp_sub_left
    (fun s => (expm A₁ s * B₁ * Bᵀ * (expm A s)ᵀ) *ᵥ y) (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at this
  rw [← this]
  congr 1; ext τ
  simp only [adjInput, mulVec_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l16:thm:errorbound): the cross Gramian of `(A, B)` with itself is
`W_c(T)`. -/
theorem crossGramian_self (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    crossGramian A B A B T = gramian A B T := rfl

/-- Helper (no book label, l16:thm:errorbound): the energy of `u_y` on `[0, T]` is `yᵀW_c(T)y`. -/
theorem energy_adjInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (y : Fin n → ℝ) :
    energy T (adjInput A B T y) = y ⬝ᵥ (gramian A B T *ᵥ y) := by
  have hg : Continuous fun τ => expm A (T - τ) *ᵥ (B *ᵥ adjInput A B T y τ) :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec (continuous_adjInput A B T y))
  rw [← crossGramian_self, ← finalState_adjInput, finalState, mulVec_zero, zero_add, energy,
    dotProduct_intervalIntegral y (hg.intervalIntegrable 0 T)]
  congr 1; ext τ
  simp only [adjInput]
  rw [dotProduct_mulVec, dotProduct_mulVec, vecMul_transpose, vecMul_transpose, dotProduct_comm]

/-- Helper (no book label, l16:thm:errorbound): an input cut off after `T`. -/
noncomputable def truncInput (T : ℝ) (u : ℝ → Fin m → ℝ) : ℝ → Fin m → ℝ :=
  (Set.Iic T).indicator u

/-- Helper (no book label): a constant matrix commutes with an interval integral. -/
theorem mulVec_intervalIntegral' {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) {f : ℝ → Fin l → ℝ}
    {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    M *ᵥ (∫ τ in a..b, f τ) = ∫ τ in a..b, M *ᵥ f τ := by
  have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).intervalIntegral_comp_comm hf
  simpa using this.symm

/-- Helper (no book label, l16:thm:errorbound): after the cut-off `T ≤ t`, the state of the
truncated input is the free evolution of the state at `T`. -/
theorem finalState_truncInput {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) {u : ℝ → Fin m → ℝ} (hu : Continuous u) :
    finalState A B t 0 (truncInput T u) = expm A (t - T) *ᵥ finalState A B T 0 u := by
  have hcg : Continuous fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ) :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec hu)
  have hcf : Continuous fun τ => expm A (T - τ) *ᵥ (B *ᵥ u τ) :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec hu)
  set g := fun τ => expm A (t - τ) *ᵥ (B *ᵥ truncInput T u τ) with hg
  have h1 : Set.EqOn g (fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ)) (Set.uIcc 0 T) := by
    intro τ hτ
    rw [Set.uIcc_of_le hT] at hτ
    simp only [hg, truncInput, Set.indicator_of_mem (Set.mem_Iic.2 hτ.2)]
  have h2 : Set.EqOn g (fun _ => 0) (Set.uIoc T t) := by
    intro τ hτ
    rw [Set.uIoc_of_le ht] at hτ
    simp only [hg, truncInput, Set.indicator_of_notMem (Set.notMem_Iic.2 hτ.1), mulVec_zero]
  have i1 : IntervalIntegrable g volume 0 T :=
    (hcg.intervalIntegrable 0 T).congr fun τ hτ => (h1 (Set.uIoc_subset_uIcc hτ)).symm
  have i2 : IntervalIntegrable g volume T t :=
    (intervalIntegrable_const (c := (0 : Fin k → ℝ))).congr fun τ hτ => (h2 hτ).symm
  rw [finalState, finalState, mulVec_zero, zero_add, mulVec_zero, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr h1,
    intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ => h2 hτ),
    intervalIntegral.integral_zero, add_zero,
    mulVec_intervalIntegral' _ (hcf.intervalIntegrable 0 T)]
  congr 1; ext1 τ
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, sub_add_sub_cancel]

/-- Helper (no book label, l16:thm:errorbound): a continuous input cut off after `T ≥ 0` has
finite energy on `(0, ∞)`, equal to its energy on `[0, T]`. -/
theorem truncInput_memLp_energy {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : Continuous u) :
    MemLp (truncInput T u) 2 (volume.restrict (Set.Ioi 0)) ∧
      ∫ t in Set.Ioi 0, truncInput T u t ⬝ᵥ truncInput T u t = energy T u := by
  have hset : Set.Iic T ∩ Set.Ioi 0 = Set.Ioc 0 T := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]; tauto
  refine ⟨?_, ?_⟩
  · rw [truncInput, memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Iic, hset]
    exact admissible_of_continuous hu T
  · have h : (fun t => truncInput T u t ⬝ᵥ truncInput T u t) =
        (Set.Iic T).indicator fun t => u t ⬝ᵥ u t := by
      ext t
      by_cases ht : t ∈ Set.Iic T
      · simp only [truncInput, Set.indicator_of_mem ht]
      · simp only [truncInput, Set.indicator_of_notMem ht, dotProduct_zero]
    rw [h, setIntegral_indicator measurableSet_Iic, Set.inter_comm, hset, energy,
      intervalIntegral.integral_of_le hT]

/-- Helper (no book label, l16:thm:errorbound): `∫_{(T,∞)} f(t - T) dt = ∫_{(0,∞)} f`. -/
theorem setIntegral_Ioi_comp_sub (f : ℝ → ℝ) (T : ℝ) :
    ∫ t in Set.Ioi T, f (t - T) = ∫ t in Set.Ioi 0, f t := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self ((Set.Ioi (0 : ℝ)).indicator f) T]
  congr 1; ext t
  by_cases ht : T < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 ht), Set.indicator_of_mem (by simpa using ht)]
  · rw [Set.indicator_of_notMem (by simpa using ht), Set.indicator_of_notMem (by simpa using ht)]

/-- Helper (no book label, l16:thm:errorbound): `|yᵀMy| ≤ (∑ᵢⱼ |Mᵢⱼ|) yᵀy`. -/
theorem abs_dotProduct_mulVec_self_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) :
    |y ⬝ᵥ (M *ᵥ y)| ≤ (∑ i, ∑ j, |M i j|) * (y ⬝ᵥ y) := by
  have hsq : ∀ i, y i * y i ≤ y ⬝ᵥ y := fun i => by
    rw [dotProduct]
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hij : ∀ i j, |y i| * |y j| ≤ y ⬝ᵥ y := fun i j => by
    nlinarith [hsq i, hsq j, abs_mul_abs_self (y i), abs_mul_abs_self (y j),
      sq_nonneg (|y i| - |y j|)]
  have h : y ⬝ᵥ (M *ᵥ y) = ∑ i, ∑ j, y i * (M i j * y j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |y i|, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hij i j) (abs_nonneg _)

/-- Helper (no book label, l16:thm:errorbound): pad `z : Fin (r+1) → ℝ` with zeros to `Fin n`. -/
noncomputable def padFirst (r n : ℕ) : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := if h : i.val < r + 1 then z ⟨i.val, h⟩ else 0
  map_add' z w := by
    ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c z := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- Helper (no book label, l16:thm:errorbound): the padded coordinates vanish. -/
theorem padFirst_apply_of_lt {r n : ℕ} (z : Fin (r + 1) → ℝ) {i : Fin n} (hi : r < i.val) :
    padFirst r n z i = 0 := by
  simp only [padFirst, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · omega
  · rfl

/-- Helper (no book label, l16:thm:errorbound): padding is injective. -/
theorem padFirst_ne_zero {r n : ℕ} (hrn : r < n) {z : Fin (r + 1) → ℝ} (hz : z ≠ 0) :
    padFirst r n z ≠ 0 := by
  intro h
  refine hz (funext fun k => ?_)
  have := congrFun h ⟨k.val, by omega⟩
  simpa only [padFirst, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, k.isLt, ↓reduceDIte]
    using this

/-- Helper (no book label, l16:thm:errorbound): the Hankel lower bound. For a balanced,
controllable `(A, B, C)` with Hankel singular values `σ`, and any `r`-state system
`(A', B', C')`, some finite-energy input makes the error energy at least `(σ_{r+1} - ε)²` times
the input energy. The input is `u_y(t) = Bᵀe^{Aᵀ(T-t)}y` on `[0, T]`, zero afterwards, with
`y ≠ 0` supported on the first `r + 1` coordinates and steering `(A', B')` to `0` at `T`.
The bound needs neither the gap `σ_{r+1} < σ_r` nor stability of the reduced model `(A', B', C')`
(nor `0 < r`); the book's `truncation_lower_bound` keeps those hypotheses, as approved. -/
theorem exists_input_error_ge {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ)
    (hbal : IsBalanced A B C σ) (hctrl : ∀ T : ℝ, 0 < T → ControllableOn A B T) (hrn : r < n)
    (A' : Matrix (Fin r) (Fin r) ℝ) (B' : Matrix (Fin r) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin r) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → Fin m → ℝ, MemLp u 2 (volume.restrict (Set.Ioi 0)) ∧
      0 < (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ∧
      let e : ℝ → Fin p → ℝ := fun t =>
        forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
      (¬ IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∨
        (σ ⟨r, hrn⟩ - ε) * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ≤
          Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t)) := by
  obtain ⟨hA, hanti, -, hWc, hWo⟩ := hbal
  set s := σ ⟨r, hrn⟩ with hs
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal σ with hS
  -- the Hankel singular values are positive
  have hSpd : S.PosDef := by
    have := ((controllableOn_iff_gramian_posDef A B one_pos).1 (hctrl 1 one_pos)).add_posSemidef
      (gramian_le_gramianInf A B hA 1)
    rwa [add_sub_cancel, hWc] at this
  have hσpos : ∀ i, 0 < σ i := fun i => by simpa [hS] using hSpd.diag_pos (i := i)
  have hs0 : 0 < s := hσpos _
  -- shrink `ε` to `ε' ≤ s`
  set ε' := min ε s with hε'
  have hε'0 : 0 < ε' := lt_min hε hs0
  have hε's : ε' ≤ s := min_le_right _ _
  set d := s - ε' with hd
  have hd0 : 0 ≤ d := sub_nonneg.2 hε's
  set c := ε' * (2 * s - ε') * s with hc
  have hc0 : 0 < c := mul_pos (mul_pos hε'0 (by linarith)) hs0
  -- convergence of the finite-horizon Gramian
  set K : ℝ → ℝ := fun T => ∑ i, ∑ j, |((gramian A B T)ᵀ * S * gramian A B T - S * S * S) i j|
  set K' : ℝ → ℝ := fun T => d ^ 2 * ∑ i, ∑ j, |(gramian A B T - S) i j|
  have hW := gramian_tendsto_gramianInf A B hA
  rw [hWc] at hW
  have hK : Tendsto K atTop (𝓝 0) := by
    have hg : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
        ∑ i, ∑ j, |(Mᵀ * S * M - S * S * S) i j| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (((((continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).matrix_transpose.matrix_mul
          continuous_const).matrix_mul continuous_id).sub continuous_const).matrix_elem i j).abs
    have h0 : (∑ i, ∑ j, |(Sᵀ * S * S - S * S * S) i j|) = 0 := by
      simp [hS, diagonal_transpose]
    have := (hg.tendsto S).comp hW
    rwa [h0] at this
  have hK' : Tendsto K' atTop (𝓝 0) := by
    have h1 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M - S :=
      (continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).sub continuous_const
    have h2 : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => ∑ i, ∑ j, |(M - S) i j| :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h1.matrix_elem i j).abs
    have hg : Continuous fun M : Matrix (Fin n) (Fin n) ℝ =>
        d ^ 2 * ∑ i, ∑ j, |(M - S) i j| := continuous_const.mul h2
    have h0 : d ^ 2 * (∑ i, ∑ j, |(S - S) i j|) = 0 := by simp
    have := (hg.tendsto S).comp hW
    rwa [h0] at this
  obtain ⟨T, hT0, hKT, hK'T⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_order.1 hK).2 (c / 2) (half_pos hc0)).and
      ((tendsto_order.1 hK').2 (c / 2) (half_pos hc0)))).exists
  set W := gramian A B T with hWdef
  -- a nonzero `y` on the first `r + 1` coordinates that steers `(A', B')` to `0`
  set L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    (crossGramian A' B' A B T).mulVecLin ∘ₗ padFirst r n
  obtain ⟨z, hzL, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
  set y := padFirst r n z with hydef
  have hy0 : y ≠ 0 := padFirst_ne_zero hrn hz0
  have hyr : ∀ i : Fin n, y i ≠ 0 → s ≤ σ i := fun i hi => by
    refine hanti (Fin.le_def.2 ?_)
    by_contra h
    exact hi (padFirst_apply_of_lt z (by simp only at h ⊢; omega))
  have hker : crossGramian A' B' A B T *ᵥ y = 0 := LinearMap.mem_ker.1 hzL
  -- the input and its energy
  set u := truncInput T (adjInput A B T y) with hudef
  obtain ⟨hmem, hEu⟩ := truncInput_memLp_energy hT0.le (continuous_adjInput A B T y)
  rw [energy_adjInput] at hEu
  have hWpd : W.PosDef := (controllableOn_iff_gramian_posDef A B hT0).1 (hctrl T hT0)
  have hb0 : 0 < y ⬝ᵥ (W *ᵥ y) := by simpa using hWpd.dotProduct_mulVec_pos hy0
  refine ⟨u, hmem, hEu ▸ hb0, ?_⟩
  intro e
  by_cases hint : IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0)
  swap
  · exact Or.inl hint
  right
  -- after `T`, the error is the free response from `W y`
  set x := W *ᵥ y with hxdef
  have he : ∀ t ∈ Set.Ioi T, e t = C *ᵥ (expm A (t - T) *ᵥ x) := fun t ht => by
    have h1 := finalState_truncInput A B hT0.le (le_of_lt ht) (continuous_adjInput A B T y)
    have h2 := finalState_truncInput A' B' hT0.le (le_of_lt ht) (continuous_adjInput A B T y)
    rw [finalState_adjInput, crossGramian_self] at h1
    rw [finalState_adjInput, hker, mulVec_zero] at h2
    simp only [e, forcedOutput, zero_mulVec, add_zero]
    rw [hudef, h1, h2, mulVec_zero, sub_zero]
  -- the error energy after `T` is `xᵀ Σ x`
  have hEe : x ⬝ᵥ (S *ᵥ x) ≤ ∫ t in Set.Ioi 0, e t ⬝ᵥ e t := by
    have hnn : ∀ t, 0 ≤ e t ⬝ᵥ e t := fun t =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 : ∫ t in Set.Ioi T, e t ⬝ᵥ e t ≤ ∫ t in Set.Ioi 0, e t ⬝ᵥ e t :=
      setIntegral_mono_set hint (ae_of_all _ fun t => hnn t)
        (ae_of_all _ fun t (ht : t ∈ Set.Ioi T) => (Set.Ioi_subset_Ioi hT0.le ht : t ∈ Set.Ioi 0))
    have h2 : ∫ t in Set.Ioi T, e t ⬝ᵥ e t =
        ∫ t in Set.Ioi T, (fun τ => (C *ᵥ (expm A τ *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A τ *ᵥ x))) (t - T) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [he t ht]
    rw [h2, setIntegral_Ioi_comp_sub
      (fun τ => (C *ᵥ (expm A τ *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A τ *ᵥ x))) T,
      ((obsGramianInf_spec A C hA).2.2.2.2.2.2.1 x).2,
      hWo] at h1
    exact h1
  -- the quadratic forms against `Σ`
  have hdiag : ∀ v : Fin n → ℝ, y ⬝ᵥ (Matrix.diagonal v *ᵥ y) = ∑ i, v i * (y i * y i) :=
    fun v => by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hSSS : S * S * S = Matrix.diagonal fun i => σ i * σ i * σ i := by
    simp only [hS, diagonal_mul_diagonal]
  set q := y ⬝ᵥ y with hq
  set yS := y ⬝ᵥ (S *ᵥ y) with hyS
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : s ^ 2 * yS ≤ y ⬝ᵥ ((S * S * S) *ᵥ y) := by
    rw [hyS, hS, hdiag, hSSS, hdiag, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : y i = 0
    · simp [hi]
    have h := hyr i hi
    have hσ := hσpos i
    have hyy : 0 ≤ y i * y i := mul_self_nonneg _
    have : s ^ 2 ≤ σ i * σ i := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hσ.le hyy)]
  have h4 : s * q ≤ yS := by
    rw [hyS, hS, hdiag, hq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : y i = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_right (hyr i hi) (mul_self_nonneg _)
  -- comparison with the finite-horizon Gramian
  have ha : y ⬝ᵥ ((S * S * S) *ᵥ y) - K T * q ≤ x ⬝ᵥ (S *ᵥ x) := by
    have hx : x ⬝ᵥ (S *ᵥ x) = y ⬝ᵥ ((Wᵀ * S * W) *ᵥ y) := by
      rw [hxdef, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y Wᵀ, vecMul_transpose]
    have := abs_dotProduct_mulVec_self_le (Wᵀ * S * W - S * S * S) y
    rw [sub_mulVec, dotProduct_sub, ← hx] at this
    linarith [(abs_le.1 this).1]
  have hb : y ⬝ᵥ (W *ᵥ y) ≤ yS + (∑ i, ∑ j, |(W - S) i j|) * q := by
    have := abs_dotProduct_mulVec_self_le (W - S) y
    rw [sub_mulVec, dotProduct_sub] at this
    linarith [(abs_le.1 this).2]
  have hKq : K T * q ≤ c / 2 * q := mul_le_mul_of_nonneg_right hKT.le hq0
  have hK'q : K' T * q ≤ c / 2 * q := mul_le_mul_of_nonneg_right hK'T.le hq0
  have hb' : d ^ 2 * y ⬝ᵥ (W *ᵥ y) ≤ d ^ 2 * yS + K' T * q := by
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg d)
    simp only [K'] at hK'q ⊢
    nlinarith
  have hgap : 0 ≤ s ^ 2 - d ^ 2 := by nlinarith
  have h5 : (s ^ 2 - d ^ 2) * (s * q) ≤ (s ^ 2 - d ^ 2) * yS :=
    mul_le_mul_of_nonneg_left h4 hgap
  have hcq : (s ^ 2 - d ^ 2) * (s * q) = c * q := by rw [hc, hd]; ring
  have hmain : d ^ 2 * y ⬝ᵥ (W *ᵥ y) ≤ ∫ t in Set.Ioi 0, e t ⬝ᵥ e t := by
    nlinarith
  -- take square roots
  rw [hEu]
  calc (s - ε) * Real.sqrt (y ⬝ᵥ (W *ᵥ y))
      ≤ d * Real.sqrt (y ⬝ᵥ (W *ᵥ y)) :=
        mul_le_mul_of_nonneg_right (by rw [hd]; linarith [min_le_left ε s]) (Real.sqrt_nonneg _)
    _ = Real.sqrt (d ^ 2 * y ⬝ᵥ (W *ᵥ y)) := by
        rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd0]
    _ ≤ Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) := Real.sqrt_le_sqrt hmain

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystemsBook.Ch13
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.JordanForm
import LinearSystems.Foundations.Integrals
import LinearSystems.Structure.Observability
import LinearSystems.Structure.Duality
import LinearSystems.Structure.CanonicalForms

/-!
# Chapter 14 — Observability

Every mathematical assertion inside a labeled result
of Ch. 14 has a Lean statement. The four
time-varying items (`l14:def:ltv`, `l14:thm:ltv`, `l14:ex:ltvrescue`, `l14:ex:ltvinterval`),
which waited for the state-transition matrix of Ch. 8, are at
the end of this file.

Every result is proved. Every declaration carries its book label, a part note where one result maps
to several declarations, and its DECISIONs. Standing assumptions of the chapter: `A ∈ ℝ^{n×n}`, `C ∈
ℝ^{p×n}`; from `l14:pro:knowninput` on, `u = 0` and `D = 0`; a fixed horizon `T > 0` (stated as `hT
: 0 < T`, or `∀ T, 0 < T → …`).

The dictionary definitions these use (`forcedOutput`, `ObservableOn`, `obsOp`, `obsAdj`,
`obsGramian`, `obsGramianInf`, `obsMatrix`, `obsMatrixN`, `ObservableIn`, `ReconstructibleIn`,
`ocfA`, `ocfC`, `jordanFirstCols`) were approved with them and are in the library
(DICTIONARY.md lists their modules).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystemsBook.Ch14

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

variable {n m p : ℕ}

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Dictionary definitions -/

/-! ### Helpers for the proofs -/

/-- Helper (no book label): a matrix with `n` columns over a field has rank `n` iff its
kernel is trivial. -/
lemma rank_eq_iff_mulVec_field {K : Type*} [Field K] {ι : Type} [Finite ι]
    (M : Matrix ι (Fin n) K) : M.rank = n ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  have := Fintype.ofFinite ι
  rw [← rank_transpose, rank_eq_iff_vecMul]
  simp only [vecMul_transpose]

/-- Helper (no book label, l14:ex:cartgramian): the cart with a position sensor has
`W_o(0, T) = [T, T²/2; T²/2, T³/3]` (from Ch. 13's `cart_gramian` through the swap `P`). -/
lemma cart_obsGramian (T : ℝ) :
    obsGramian !![0, 1; 0, 0] !![1, 0] T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] := by
  have hPP : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hPinv : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; 1, 0] :=
    inv_eq_left_inv hPP
  have hPdet : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simp [det_fin_two_of]
  have hA : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * !![0, 1; 0, 0] * !![0, 1; 1, 0] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hC : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [obsGramian_eq_gramian, hA, hC, gramian_similarity _ _ _ hPdet, cart_gramian, hPinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Helper (no book label, l14:ex:cartgramian): `W_o(0, T)⁻¹` for the cart with a position
sensor, `T > 0`. -/
lemma cart_obsGramian_inv {T : ℝ} (hT : 0 < T) :
    (obsGramian !![0, 1; 0, 0] !![1, 0] T)⁻¹ =
      !![4 / T, -6 / T ^ 2; -6 / T ^ 2, 12 / T ^ 3] := by
  rw [cart_obsGramian]
  apply Matrix.inv_eq_right_inv
  have hT0 : T ≠ 0 := hT.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Helper (no book label, l14:thm:kalman): with one output, for `T > 0`, observable on
`[0, T]` iff the square observability matrix `[C; CA; …; CA^{n-1}]` is nonsingular. -/
lemma observableOn_iff_det_single (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔
      ((obsMatrix A C).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id).det ≠ 0 := by
  rw [observableOn_iff_rank A C hT, rank_eq_iff_mulVec, Ne,
    ← Matrix.exists_mulVec_eq_zero_iff]
  have h : ∀ x : Fin n → ℝ, obsMatrix A C *ᵥ x = 0 ↔
      (obsMatrix A C).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id *ᵥ x = 0 := by
    intro x
    constructor
    · intro hx
      ext k
      exact congrFun hx (k, 0)
    · intro hx
      ext ⟨k, i⟩
      rw [Subsingleton.elim i 0]
      exact congrFun hx k
  simp only [h]
  constructor
  · rintro hx ⟨v, hv0, hv⟩
    exact hv0 (hx v hv)
  · intro hx v hv
    by_contra hv0
    exact hx ⟨v, hv0, hv⟩

/-! ### Observability, informally -/

/-- `l14:pro:knowninput` With a recorded input `u` on `[0, T]`, the signal
`ŷ(t) = y(t) - ∫₀ᵗ Ce^{A(t-τ)}Bu(τ) dτ - Du(t)` is the zero-input response `Ce^{At}x(0)`;
consequently `x(0)` is determined by `(u, y)` on `[0, T]` iff it is determined by the
zero-input response of `ẋ = Ax`, `y = Cx`.
DECISION: the output `y` is `forcedOutput` (variation of constants). DECISION: "`ŷ`
is computable from the record without knowledge of `x(0)`" is the displayed formula, which uses
only `u` and `y`. DECISION: "`x(0)` can be determined" is injectivity of `x(0) ↦` record on
`[0, T]`; for the zero-input response this is `ObservableOn`. The recorded input is
`Admissible T u` (approved input class). -/
theorem knownInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℝ) (hT : 0 < T)
    (u : ℝ → Fin m → ℝ) (hu : Admissible T u) :
    (∀ x₀ : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t - (∫ τ in (0)..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)))
        - D *ᵥ u t = C *ᵥ (expm A t *ᵥ x₀)) ∧
    ((∀ x₀ x₀' : Fin n → ℝ,
        (∀ t ∈ Set.Icc 0 T, forcedOutput A B C D x₀ u t = forcedOutput A B C D x₀' u t) →
          x₀ = x₀') ↔ ObservableOn A C T) :=
  LinearSystems.knownInput A B C D T hT u hu

/-- `l14:def:observable` Observability on `[0, T]`, unfolded: two initial states that produce
the same output `Ce^{At}x(0)` on `[0, T]` are equal.
DECISION: `ObservableOn` is defined for every real `T`; the book's `T > 0` is the
hypothesis `hT`. -/
theorem observableOn_iff_formula (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ x x' : Fin n → ℝ,
        (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) → x = x' :=
  LinearSystems.observableOn_iff_formula A C T hT

set_option linter.flexible false in
/-- `l14:ex:cart` The cart `A = [0, 1; 0, 0]` with a position sensor `C = [1, 0]`: coasting,
`q(t) = q(0) + q̇(0)t`, the output is the line `Ce^{At}x(0) = [1, t]x(0) = q(0) + q̇(0)t`; the
system is observable on every `[0, T]`, and any segment of the line, however short, determines
`x(0)`. With a velocity sensor `C = [0, 1]` the output is the constant `q̇(0)`; two carts with
the same speed produce the same record for ever, so it is not observable on any `[0, T]`. The
Gramian's invertibility is exactly what makes the intercept and slope recoverable.
The comparison with Example `l02:ex:observ` (another chapter) is excluded (remark).
DECISION: "any segment, however short" is: the output on any `[a, b]` with `0 ≤ a < b`
determines `x(0)`. DECISION: "for ever" is: for every `t ≥ 0`. DECISION: the last sentence is
stated as `ObservableOn A C T ↔ W_o(0, T)` invertible, for every `T > 0`. -/
theorem cart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Cv : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    (∀ (x : Fin 2 → ℝ) (t : ℝ), (expm A t *ᵥ x) 0 = x 0 + x 1 * t) ∧
    (∀ t : ℝ, C * expm A t = !![1, t]) ∧
    (∀ (x : Fin 2 → ℝ) (t : ℝ), C *ᵥ (expm A t *ᵥ x) = ![x 0 + x 1 * t]) ∧
    (∀ T : ℝ, 0 < T → ObservableOn A C T) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → ∀ x x' : Fin 2 → ℝ,
      (∀ t ∈ Set.Icc a b, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) → x = x') ∧
    (∀ (x : Fin 2 → ℝ) (t : ℝ), Cv *ᵥ (expm A t *ᵥ x) = ![x 1]) ∧
    (∀ x x' : Fin 2 → ℝ, x 1 = x' 1 →
      ∀ t : ℝ, 0 ≤ t → Cv *ᵥ (expm A t *ᵥ x) = Cv *ᵥ (expm A t *ᵥ x')) ∧
    (∀ T : ℝ, 0 < T → ¬ ObservableOn A Cv T) ∧
    (∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ IsUnit (obsGramian A C T).det)) := by
  intro A C Cv
  have hE : ∀ t, expm A t = !![1, t; 0, 1] := expm_cart
  have hy : ∀ (x : Fin 2 → ℝ) (t : ℝ), C *ᵥ (expm A t *ᵥ x) = ![x 0 + x 1 * t] := by
    intro x t
    rw [hE]
    ext i
    fin_cases i
    simp [C, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hyv : ∀ (x : Fin 2 → ℝ) (t : ℝ), Cv *ᵥ (expm A t *ᵥ x) = ![x 1] := by
    intro x t
    rw [hE]
    ext i
    fin_cases i
    simp [Cv, mulVec, dotProduct, Fin.sum_univ_two]
  have hseg : ∀ a b : ℝ, a < b → ∀ x x' : Fin 2 → ℝ,
      (∀ t ∈ Set.Icc a b, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) → x = x' := by
    intro a b hab x x' h
    have ha := congrFun (h a ⟨le_rfl, hab.le⟩) 0
    have hb := congrFun (h b ⟨hab.le, le_rfl⟩) 0
    simp only [hy] at ha hb
    simp at ha hb
    have h1 : x 1 = x' 1 := by
      have : (x 1 - x' 1) * (b - a) = 0 := by linear_combination hb - ha
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h (sub_ne_zero.2 hab.ne')
    have h0 : x 0 = x' 0 := by rw [h1] at ha; linarith
    ext i
    fin_cases i <;> simp [h0, h1]
  refine ⟨fun x t => ?_, fun t => ?_, hy, fun T hT x x' h => hseg 0 T hT x x' h,
    fun a b _ hab => hseg a b hab, hyv, fun x x' h t _ => by rw [hyv, hyv, h],
    fun T _ h => ?_, fun T hT => observableOn_iff_isUnit_obsGramian A C hT⟩
  · have := congrFun (hy x t) 0
    simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using this
  · rw [hE]
    ext i j
    fin_cases i
    fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  · have := h ![1, 0] 0 fun t _ => by rw [hyv, hyv]; simp
    simpa using congrFun this 0

/-! ### The observability operator -/

/-- `l14:def:operator` (part: the assertions inside the definition) The observability operator
`(𝓛_o x)(t) = Ce^{At}x` (`obsOp`): its formula; `𝒴_T`, the continuous signals on
`[0, T]`, is a vector space on which `⟨y, w⟩ = ∫₀ᵀ y(t)ᵀw(t) dt` is defined and is an inner
product (symmetric, linear in the first argument, `⟨y, y⟩ ≥ 0`, `⟨y, y⟩ = 0` only for
`y = 0` on `[0, T]`); `𝓛_o` maps `ℝⁿ` into `𝒴_T` and is linear.
DECISION: signals are functions `ℝ → Fin p → ℝ`; `𝒴_T` is the set of those continuous on
`[0, T]` (`ContinuousOn y (Set.Icc 0 T)`), two signals being equal in `𝒴_T` when they agree on
`[0, T]`.
Binder scope: the linearity clause parenthesizes the first integral, `a * (∫ …) + b * ∫ …`; without
the parentheses Lean read the second integral
inside the first, which made the clause false. -/
theorem obsOp_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ (x : Fin n → ℝ) (t : ℝ), obsOp A C x t = C *ᵥ (expm A t *ᵥ x)) ∧
    ContinuousOn (0 : ℝ → Fin p → ℝ) (Set.Icc 0 T) ∧
    (∀ (y w : ℝ → Fin p → ℝ) (a b : ℝ), ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → ContinuousOn (a • y + b • w) (Set.Icc 0 T)) ∧
    (∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
      IntervalIntegrable (fun t => y t ⬝ᵥ w t) volume 0 T) ∧
    (∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
      ∫ t in (0)..T, y t ⬝ᵥ w t = ∫ t in (0)..T, w t ⬝ᵥ y t) ∧
    (∀ (y w v : ℝ → Fin p → ℝ) (a b : ℝ), ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → ContinuousOn v (Set.Icc 0 T) →
      ∫ t in (0)..T, (a • y t + b • w t) ⬝ᵥ v t =
        a * (∫ t in (0)..T, y t ⬝ᵥ v t) + b * ∫ t in (0)..T, w t ⬝ᵥ v t) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      0 ≤ ∫ t in (0)..T, y t ⬝ᵥ y t ∧
      (∫ t in (0)..T, y t ⬝ᵥ y t = 0 ↔ ∀ t ∈ Set.Icc 0 T, y t = 0)) ∧
    (∀ x : Fin n → ℝ, ContinuousOn (obsOp A C x) (Set.Icc 0 T)) ∧
    (∀ (x x' : Fin n → ℝ) (a b : ℝ),
      obsOp A C (a • x + b • x') = a • obsOp A C x + b • obsOp A C x') :=
  LinearSystems.obsOp_spec A C T hT

/-- `l14:thm:injective` Observable on `[0, T]` iff `𝓛_o` is injective, i.e.
`𝓝(𝓛_o) = {x : Ce^{At}x = 0 for all t ∈ [0, T]} = {0}`; in general `𝓝(𝓛_o)` is the set of
initial states with zero output on `[0, T]`, and two initial states produce the same output iff
their difference lies in `𝓝(𝓛_o)`.
DECISION: `𝓝(𝓛_o)` is `{x | 𝓛_o x = 0 on [0, T]}` (equality in `𝒴_T`). -/
theorem observableOn_iff_injective (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0} ∧
    (ObservableOn A C T ↔ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} = {0}) ∧
    ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) ↔
      x - x' ∈ {z : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C z t = 0} :=
  LinearSystems.observableOn_iff_injective A C T hT

/-- `l14:pro:adjoint` The adjoint of `𝓛_o` is `𝓛_o^* y = ∫₀ᵀ e^{Aᵀt}Cᵀy(t) dt`
(`obsAdj`): `⟨𝓛_o x, y⟩_{𝒴_T} = x ⬝ 𝓛_o^* y` for every `x` and every `y ∈ 𝒴_T`; consequently
`𝓛_o^*𝓛_o` is multiplication by the matrix `∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt`.
DECISION: "is the adjoint" is stated as the defining identity of the adjoint. -/
theorem obsAdj_adjoint (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ y : ℝ → Fin p → ℝ, obsAdj A C T y = ∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)) ∧
    (∀ (x : Fin n → ℝ) (y : ℝ → Fin p → ℝ), ContinuousOn y (Set.Icc 0 T) →
      ∫ t in (0)..T, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsAdj A C T y) ∧
    ∀ x : Fin n → ℝ, obsAdj A C T (obsOp A C x) =
      (Matrix.of fun i j => ∫ t in (0)..T, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j) *ᵥ x :=
  LinearSystems.obsAdj_adjoint A C T hT

/-- `l14:pro:nullspace` `𝓝(𝓛_o) = 𝓝(𝓛_o^*𝓛_o)` and `𝓡(𝓛_o^*) = 𝓝(𝓛_o)^⊥`; in particular
`𝓛_o` is injective iff the `n × n` matrix `𝓛_o^*𝓛_o` is invertible.
DECISION: `𝓡(𝓛_o^*)` is the image of `𝒴_T` (signals continuous on `[0, T]`); `⊥` is with
respect to the dot product; invertibility of `𝓛_o^*𝓛_o` is bijectivity of
`x ↦ 𝓛_o^*(𝓛_o x)` (as in Ch. 13's `range_reachOp`). -/
theorem obs_nullspace (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | obsAdj A C T (obsOp A C x) = 0} ∧
    {v : Fin n → ℝ | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} =
      {v | ∀ x ∈ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0}, x ⬝ᵥ v = 0} ∧
    ((∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ↔
      Function.Bijective (fun x => obsAdj A C T (obsOp A C x))) :=
  LinearSystems.obs_nullspace A C T hT

/-! ### The observability Gramian -/

/-- `l14:def:gramian` (part: the two forms) `W_o(0, T) = ∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt =
∫₀ᵀ e^{Aᵀ(T-τ)}CᵀCe^{A(T-τ)} dτ` (`obsGramian` is the first form).
DECISION: for every real `T` (the substitution holds for every `T`); entrywise. -/
theorem obsGramian_eq_shifted (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) :
    obsGramian A C T =
      Matrix.of fun i j => ∫ τ in (0)..T, ((expm A (T - τ))ᵀ * Cᵀ * C * expm A (T - τ)) i j :=
  LinearSystems.obsGramian_eq_shifted A C T

/-- `l14:thm:gramian` Observable on `[0, T]` iff `W_o(0, T)` is invertible, equivalently
`W_o(0, T) > 0`; the unobservable subspace `𝓝(𝓛_o) = 𝓝(W_o(0, T)) = {x : Ce^{At}x = 0 on
[0, T]}`, and its orthogonal complement is `𝓡(W_o(0, T)) = 𝓡(𝓛_o^*)`.
DECISION: invertible = `IsUnit det`; `> 0` = `PosDef`; `𝓡(𝓛_o^*)` is the image of `𝒴_T`;
`⊥` is with respect to the dot product. -/
theorem observableOn_iff_obsGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔ IsUnit (obsGramian A C T).det) ∧
    (ObservableOn A C T ↔ (obsGramian A C T).PosDef) ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0} ∧
    {z : Fin n → ℝ | ∀ x ∈ (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)),
      x ⬝ᵥ z = 0} = (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {v | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} :=
  LinearSystems.observableOn_iff_obsGramian A C T hT

set_option linter.flexible false in
/-- `l14:ex:cartgramian` (part: the computation) The cart with position sensor:
`e^{At} = [1, t; 0, 1]`, `Ce^{At} = [1, t]`, the integrand `[1, t; t, t²]`, `W_o(0, T) =
[T, T²/2; T²/2, T³/3]`, `det W_o(0, T) = T⁴/3 - T⁴/4 = T⁴/12 > 0` for every `T > 0`, observable
on every interval, `W_o(0, T)⁻¹ = (12/T⁴)[T³/3, -T²/2; -T²/2, T] = [4/T, -6/T²; -6/T², 12/T³]`,
`W_o(0, 1) = [1, 1/2; 1/2, 1/3]`; the controllability Gramian of the cart
(`B = (0, 1)ᵀ`, Example `l13:ex:cartgramian`) is `[T³/3, T²/2; T²/2, T]`, the same matrix with
its rows and columns reversed.
"This is not a coincidence, and Section duality will explain it" is excluded (remark).
DECISION: "rows and columns reversed" is reindexing both by `Fin.rev`. -/
theorem cartGramian_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    (∀ t : ℝ, expm A t = !![1, t; 0, 1]) ∧
    (∀ t : ℝ, C * expm A t = !![1, t]) ∧
    (∀ t : ℝ, (expm A t)ᵀ * Cᵀ * C * expm A t = !![1, t; t, t ^ 2]) ∧
    obsGramian A C 1 = !![1, 1 / 2; 1 / 2, 1 / 3] ∧
    ∀ T : ℝ, 0 < T →
      obsGramian A C T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] ∧
      (obsGramian A C T).det = T ^ 4 / 3 - T ^ 4 / 4 ∧
      (obsGramian A C T).det = T ^ 4 / 12 ∧
      0 < (obsGramian A C T).det ∧
      ObservableOn A C T ∧
      (obsGramian A C T)⁻¹ = (12 / T ^ 4) • !![T ^ 3 / 3, -T ^ 2 / 2; -T ^ 2 / 2, T] ∧
      (obsGramian A C T)⁻¹ = !![4 / T, -6 / T ^ 2; -6 / T ^ 2, 12 / T ^ 3] ∧
      gramian A !![0; 1] T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] ∧
      gramian A !![0; 1] T = (obsGramian A C T).submatrix Fin.rev Fin.rev := by
  intro A C
  have hE : ∀ t, expm A t = !![1, t; 0, 1] := expm_cart
  have hW : ∀ T, obsGramian A C T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] := cart_obsGramian
  have hWc : ∀ T, gramian A !![0; 1] T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := cart_gramian
  refine ⟨hE, fun t => ?_, fun t => ?_, ?_, fun T hT => ?_⟩
  · rw [hE]
    ext i j
    fin_cases i
    fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hE]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · rw [hW]
    norm_num
  · have hT0 : T ≠ 0 := hT.ne'
    have hdet : (obsGramian A C T).det = T ^ 4 / 3 - T ^ 4 / 4 := by
      rw [hW, det_fin_two_of]; ring
    have hdet' : (obsGramian A C T).det = T ^ 4 / 12 := by rw [hdet]; ring
    have hpos : 0 < (obsGramian A C T).det := by rw [hdet']; positivity
    have hinv := cart_obsGramian_inv hT
    refine ⟨hW T, hdet, hdet', hpos, (observableOn_iff_isUnit_obsGramian A C hT).2
      (isUnit_iff_ne_zero.2 hpos.ne'), ?_, hinv, hWc T, ?_⟩
    · rw [hinv]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    · rw [hWc, hW]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Fin.rev]

set_option linter.flexible false in
/-- `l14:ex:cartgramian` (part: scaling as `T → 0`) "as `T → 0` the entries of `W_o(0, T)`
vanish like `T`, `T²` and `T³`, and those of the inverse blow up correspondingly. The Gramian
never becomes singular". "But it becomes badly conditioned, and Section energy will show that
this is the statement that short records determine the state only with great sensitivity to
measurement error" is excluded (remark).
DECISION (as Ch. 13's `cartGramian_scaling`): "vanish like `Tᵏ`" is: the entry tends to `0`
and the entry divided by `Tᵏ` has a nonzero limit, as `T → 0⁺`; "blow up correspondingly" is:
the inverse's entry times `Tᵏ` has a nonzero limit and its absolute value tends to `∞`;
`k = 1` for the `(1,1)` entry, `2` off the diagonal, `3` for the `(2,2)` entry. "Never becomes
singular" is `det ≠ 0` for every `T > 0`. -/
theorem cartObsGramian_scaling :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun T => obsGramian !![0, 1; 0, 0] !![1, 0] T
    (∀ i j : Fin 2, Tendsto (fun T => W T i j) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun T => W T 0 0 / T) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun T => W T 0 1 / T ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun T => W T 1 0 / T ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun T => W T 1 1 / T ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun T => T * (W T)⁻¹ 0 0) (𝓝[>] 0) (𝓝 4) ∧
    Tendsto (fun T => T ^ 2 * (W T)⁻¹ 0 1) (𝓝[>] 0) (𝓝 (-6)) ∧
    Tendsto (fun T => T ^ 2 * (W T)⁻¹ 1 0) (𝓝[>] 0) (𝓝 (-6)) ∧
    Tendsto (fun T => T ^ 3 * (W T)⁻¹ 1 1) (𝓝[>] 0) (𝓝 12) ∧
    (∀ i j : Fin 2, Tendsto (fun T => |(W T)⁻¹ i j|) (𝓝[>] 0) atTop) ∧
    ∀ T : ℝ, 0 < T → (W T).det ≠ 0 := by
  intro W
  have hW : ∀ T, W T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] := fun T => cart_obsGramian T
  have hpos : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T := self_mem_nhdsWithin
  have hinv : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T ∧
      (W T)⁻¹ = !![4 / T, -6 / T ^ 2; -6 / T ^ 2, 12 / T ^ 3] :=
    hpos.mono fun T hT => ⟨hT, cart_obsGramian_inv hT⟩
  have key : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) :=
    fun f hf h0 => tendsto_nhdsWithin_of_tendsto_nhds (by simpa [h0] using hf.tendsto 0)
  refine ⟨fun i j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun T hT => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [hW] <;> exact key _ (by fun_prop) (by simp)
  all_goals try
    refine tendsto_const_nhds.congr' (hpos.mono fun T (hT : 0 < T) => ?_)
    simp [hW]
    field_simp
    done
  all_goals try
    refine tendsto_const_nhds.congr' (hinv.mono fun T ⟨hT, h⟩ => ?_)
    beta_reduce; rw [h]
    simp
    field_simp
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (tendsto_abs_div_pow_nhdsGT (c := 4) (k := 1) (by norm_num) (by norm_num)).congr'
        (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
    · exact (tendsto_abs_div_pow_nhdsGT (c := -6) (k := 2) (by norm_num) (by norm_num)).congr'
        (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
    · exact (tendsto_abs_div_pow_nhdsGT (c := -6) (k := 2) (by norm_num) (by norm_num)).congr'
        (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
    · exact (tendsto_abs_div_pow_nhdsGT (c := 12) (k := 3) (by norm_num) (by norm_num)).congr'
        (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
  · rw [hW, det_fin_two_of]
    have : 0 < T ^ 4 := by positivity
    nlinarith

set_option linter.flexible false in
/-- `l14:ex:decoupled` `A = [0, 0; 0, 1]`, `C = [1, 0]`: `ẋ₁ = 0`, `ẋ₂ = x₂`, `y = x₁`, so
`x₂(t) = eᵗx₂(0)` and the sensor reads the constant `x₁(0)`; `e^{At} = diag(1, eᵗ)`,
`Ce^{At} = [1, 0]`, and for every `T > 0`: `W_o(0, T) = [T, 0; 0, 0]` is singular,
`𝓝(W_o) = span{e₂}`, `𝓡(W_o) = span{e₁}`, not observable, the output determines `x₁(0)` and
nothing about `x₂(0)`; `x = e₂` has `Ce^{At}x = 0` for all `t`. The cart with a velocity sensor
`C = [0, 1]`: `Ce^{At} = [0, 1]`, `W_o(0, T) = [0, 0; 0, T]`, unobservable subspace
`span{e₁}`. "As Example cart predicted" is excluded (remark).
DECISION: "determines `x₁(0)` and says nothing about `x₂(0)`" is: two initial states have the
same output on `[0, T]` iff their first components agree. -/
theorem decoupled_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Ac : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let Cv : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    (∀ (x : Fin 2 → ℝ) (t : ℝ), expm A t *ᵥ x = ![x 0, Real.exp t * x 1]) ∧
    (∀ (x : Fin 2 → ℝ) (t : ℝ), C *ᵥ (expm A t *ᵥ x) = ![x 0]) ∧
    (∀ t : ℝ, expm A t = Matrix.diagonal ![1, Real.exp t]) ∧
    (∀ t : ℝ, C * expm A t = !![1, 0]) ∧
    (∀ t : ℝ, C *ᵥ (expm A t *ᵥ ![0, 1]) = 0) ∧
    (∀ t : ℝ, Cv * expm Ac t = !![0, 1]) ∧
    ∀ T : ℝ, 0 < T →
      obsGramian A C T = !![T, 0; 0, 0] ∧
      (obsGramian A C T).det = 0 ∧
      LinearMap.ker (obsGramian A C T).mulVecLin = Submodule.span ℝ {![0, 1]} ∧
      LinearMap.range (obsGramian A C T).mulVecLin = Submodule.span ℝ {![1, 0]} ∧
      ¬ ObservableOn A C T ∧
      (∀ x x' : Fin 2 → ℝ,
        (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) ↔ x 0 = x' 0) ∧
      obsGramian Ac Cv T = !![0, 0; 0, T] ∧
      LinearMap.ker (obsGramian Ac Cv T).mulVecLin = Submodule.span ℝ {![1, 0]} := by
  intro A C Ac Cv
  have hAd : A = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hE : ∀ t, expm A t = Matrix.diagonal ![1, Real.exp t] := by
    intro t; rw [hAd, expm_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  have hEx : ∀ (x : Fin 2 → ℝ) (t : ℝ), expm A t *ᵥ x = ![x 0, Real.exp t * x 1] := by
    intro x t; rw [hE]; ext i; fin_cases i <;> simp [mulVec_diagonal]
  have hy : ∀ (x : Fin 2 → ℝ) (t : ℝ), C *ᵥ (expm A t *ᵥ x) = ![x 0] := by
    intro x t; rw [hEx]; ext i; fin_cases i; simp [C, mulVec, dotProduct]
  have hCE : ∀ t, C * expm A t = !![1, 0] := by
    intro t; rw [hE]; ext i j; fin_cases i; fin_cases j <;> simp [C]
  have hEc : ∀ t, expm Ac t = !![1, t; 0, 1] := expm_cart
  have hCEc : ∀ t, Cv * expm Ac t = !![0, 1] := by
    intro t; rw [hEc]; ext i j; fin_cases i; fin_cases j <;>
      simp [Cv, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hEx, hy, hE, hCE, fun t => ?_, hCEc, fun T hT => ?_⟩
  · rw [hy]; ext i; fin_cases i; simp
  have hint : ∀ t, (expm A t)ᵀ * Cᵀ * C * expm A t = !![1, 0; 0, 0] := by
    intro t
    rw [show (expm A t)ᵀ * Cᵀ * C * expm A t = (C * expm A t)ᵀ * (C * expm A t) by
      simp [Matrix.mul_assoc, transpose_mul], hCE]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hW : obsGramian A C T = !![T, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [obsGramian, hint]
  have hintc : ∀ t, (expm Ac t)ᵀ * Cvᵀ * Cv * expm Ac t = !![0, 0; 0, 1] := by
    intro t
    rw [show (expm Ac t)ᵀ * Cvᵀ * Cv * expm Ac t = (Cv * expm Ac t)ᵀ * (Cv * expm Ac t) by
      simp [Matrix.mul_assoc, transpose_mul], hCEc]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hWc : obsGramian Ac Cv T = !![0, 0; 0, T] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [obsGramian, hintc]
  have hker1 : LinearMap.ker (!![T, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin =
      Submodule.span ℝ {![0, 1]} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv
      have h0 := congrFun hv 0
      simp [mulVec, dotProduct, hT.ne'] at h0
      rw [Submodule.mem_span_singleton]
      exact ⟨v 1, by ext i; fin_cases i <;> simp [h0]⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
  have hker2 : LinearMap.ker (!![0, 0; 0, T] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin =
      Submodule.span ℝ {![1, 0]} := by
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv
      have h1 := congrFun hv 1
      simp [mulVec, dotProduct, hT.ne'] at h1
      rw [Submodule.mem_span_singleton]
      exact ⟨v 0, by ext i; fin_cases i <;> simp [h1]⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
  have hrange : LinearMap.range (obsGramian A C T).mulVecLin = Submodule.span ℝ {![1, 0]} := by
    rw [hW]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨T * v 0, by ext i; fin_cases i <;> simp [mulVec, dotProduct]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨![1 / T, 0], by ext i; fin_cases i <;> simp [mulVec, dotProduct, hT.ne']⟩
  refine ⟨hW, by rw [hW]; simp [det_fin_two_of], by rw [hW]; exact hker1, hrange,
    fun hobs => ?_, fun x x' => ?_, hWc, by rw [hWc]; exact hker2⟩
  · have := (observableOn_iff_isUnit_obsGramian A C hT).mp hobs
    rw [hW] at this; simp [det_fin_two_of] at this
  · simp only [hy]
    constructor
    · intro h
      simpa using congrFun (h 0 ⟨le_rfl, hT.le⟩) 0
    · intro h t _
      rw [h]

/-- `l14:pro:gramianode` As a function of the length `T`, `d/dT W_o(0, T) = AᵀW_o(0, T) +
W_o(0, T)A + CᵀC`, and `W_o(0, 0) = 0`.
DECISION: entrywise `HasDerivAt` (no matrix norm). DECISION: for every real `T` (as Ch. 13's
`gramian_hasDerivAt`; the identity holds for every `T`). -/
theorem obsGramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => obsGramian A C S i j)
        ((Aᵀ * obsGramian A C T + obsGramian A C T * A + Cᵀ * C) i j) T) ∧
    obsGramian A C 0 = 0 :=
  LinearSystems.obsGramian_hasDerivAt A C

/-! ### Reconstructing the initial state -/

/-- `l14:thm:reconstruct` If observable on `[0, T]` and `y ∈ 𝒴_T` is any record, then
`x̂(0) = W_o(0, T)⁻¹𝓛_o^*y = [∫₀ᵀ e^{Aᵀt}CᵀCe^{At}dt]⁻¹ ∫₀ᵀ e^{Aᵀt}Cᵀy(t)dt` is the unique
minimizer over `x ∈ ℝⁿ` of `‖y - 𝓛_o x‖²_{𝒴_T} = ∫₀ᵀ ‖y(t) - Ce^{At}x‖₂² dt`; if `y` was produced
by the system from `x(0)` (on `[0, T]`), then `x̂(0) = x(0)`.
DECISION: `‖·‖₂²` is a dot product; "unique minimizer" is: `J(x̂) ≤ J(x)` for every `x`, and
`J(x) = J(x̂)` only for `x = x̂`. -/
theorem lsq_reconstruct (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) (y : ℝ → Fin p → ℝ)
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in (0)..T, (y t - C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (y t - C *ᵥ (expm A t *ᵥ x))
    let xh := (obsGramian A C T)⁻¹ *ᵥ obsAdj A C T y
    xh = (Matrix.of fun i j => ∫ t in (0)..T, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j)⁻¹ *ᵥ
      ∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t) ∧
    (∀ x : Fin n → ℝ, J x = ∫ t in (0)..T, (y t - obsOp A C x t) ⬝ᵥ (y t - obsOp A C x t)) ∧
    (∀ x : Fin n → ℝ, J xh ≤ J x) ∧
    (∀ x : Fin n → ℝ, J x = J xh → x = xh) ∧
    ∀ x₀ : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, y t = C *ᵥ (expm A t *ᵥ x₀)) → xh = x₀ :=
  LinearSystems.lsq_reconstruct A C T hT ho y hy

set_option linter.flexible false in
/-- `l14:ex:cartreconstruct` The cart with position sensor on `[0, 1]`: `W_o(0, 1)⁻¹ =
[4, -6; -6, 12]`, `𝓛_o^*y = ∫₀¹ (1, t)ᵀy(t) dt`; for the line `y = a + bt`,
`𝓛_o^*y = (a + b/2, a/2 + b/3)ᵀ` and `x̂(0) = (a, b)ᵀ`; for `y = t²`, `𝓛_o^*y = (1/3, 1/4)ᵀ`,
`x̂(0) = (4/3 - 3/2, -2 + 3)ᵀ = (-1/6, 1)ᵀ`, the reconstructed position is `-1/6 + t`, the
line closest to `t²` on `[0, 1]` in the mean-square sense, and the residual energy is
`∫₀¹ (t² + 1/6 - t)² dt = 1/180`; `t²` is not `Ce^{At}x` on `[0, 1]` for any `x` (no coasting
cart produces it).
The closing "general pattern" (zero-input responses that are polynomials: least squares is
polynomial curve fitting and the Gramian a Hilbert-type moment matrix) is excluded (remark).
DECISION: "closest line in the mean-square sense" is: `x̂` minimizes the residual energy among
all initial states. -/
theorem cartReconstruct_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let J : (ℝ → Fin 1 → ℝ) → (Fin 2 → ℝ) → ℝ := fun y x =>
      ∫ t in (0)..1, (y t - C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (y t - C *ᵥ (expm A t *ᵥ x))
    (obsGramian A C 1)⁻¹ = !![4, -6; -6, 12] ∧
    (∀ y : ℝ → Fin 1 → ℝ, obsAdj A C 1 y = ∫ t in (0)..1, ![y t 0, t * y t 0]) ∧
    (∀ a b : ℝ,
      obsAdj A C 1 (fun t => ![a + b * t]) = ![a + b / 2, a / 2 + b / 3] ∧
      !![(4 : ℝ), -6; -6, 12] *ᵥ ![a + b / 2, a / 2 + b / 3] = ![a, b] ∧
      (obsGramian A C 1)⁻¹ *ᵥ obsAdj A C 1 (fun t => ![a + b * t]) = ![a, b]) ∧
    obsAdj A C 1 (fun t => ![t ^ 2]) = ![1 / 3, 1 / 4] ∧
    !![(4 : ℝ), -6; -6, 12] *ᵥ ![1 / 3, 1 / 4] = ![4 / 3 - 3 / 2, -2 + 3] ∧
    (![4 / 3 - 3 / 2, -2 + 3] : Fin 2 → ℝ) = ![-1 / 6, 1] ∧
    (obsGramian A C 1)⁻¹ *ᵥ obsAdj A C 1 (fun t => ![t ^ 2]) = ![-1 / 6, 1] ∧
    (∀ t : ℝ, C *ᵥ (expm A t *ᵥ ![-1 / 6, 1]) = ![-1 / 6 + t]) ∧
    (∀ x : Fin 2 → ℝ, J (fun t => ![t ^ 2]) ![-1 / 6, 1] ≤ J (fun t => ![t ^ 2]) x) ∧
    J (fun t => ![t ^ 2]) ![-1 / 6, 1] = ∫ t in (0)..1, (t ^ 2 + 1 / 6 - t) ^ 2 ∧
    ∫ t in (0)..1, (t ^ 2 + 1 / 6 - t) ^ 2 = 1 / 180 ∧
    ¬∃ x : Fin 2 → ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ![t ^ 2] = C *ᵥ (expm A t *ᵥ x) := by
  intro A C J
  have hEc : ∀ t, expm A t = !![1, t; 0, 1] := expm_cart
  have hinv : (obsGramian A C 1)⁻¹ = !![4, -6; -6, 12] := by
    refine (cart_obsGramian_inv (T := 1) one_pos).trans ?_
    norm_num
  have hpt : ∀ (y : ℝ → Fin 1 → ℝ) (t : ℝ),
      (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t) = ![y t 0, t * y t 0] := by
    intro y t; rw [hEc]; ext i; fin_cases i <;> simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  have hadj : ∀ y : ℝ → Fin 1 → ℝ, obsAdj A C 1 y = ∫ t in (0)..1, ![y t 0, t * y t 0] := by
    intro y; simp only [obsAdj, hpt]
  have hcomp : ∀ f : ℝ → Fin 2 → ℝ, Continuous f → ∀ i,
      (∫ t in (0)..1, f t) i = ∫ t in (0)..1, f t i := by
    intro f hf i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i)
      |>.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) 0 1)
    simpa only [ContinuousLinearMap.proj_apply] using this.symm
  have hcont : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      Continuous fun t => ![f t, g t] := by
    intro f g hf hg
    exact continuous_pi fun i => by fin_cases i <;> simpa
  have hlin : ∀ a b : ℝ, obsAdj A C 1 (fun t => ![a + b * t]) = ![a + b / 2, a / 2 + b / 3] := by
    intro a b; rw [hadj]; ext i
    rw [hcomp _ (hcont _ _ (by fun_prop) (by fun_prop))]
    fin_cases i
    · rw [intervalIntegral.integral_congr (g := fun t => a + b * t + 0 * t ^ 2)
        (fun t _ => by simp), integral_quadratic]
      norm_num
    · rw [intervalIntegral.integral_congr (g := fun t => 0 + a * t + b * t ^ 2)
        (fun t _ => by simp; ring), integral_quadratic]
      norm_num
  have hm : ∀ a b : ℝ, !![(4 : ℝ), -6; -6, 12] *ᵥ ![a + b / 2, a / 2 + b / 3] = ![a, b] := by
    intro a b; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hsq : obsAdj A C 1 (fun t => ![t ^ 2]) = ![1 / 3, 1 / 4] := by
    rw [hadj]; ext i
    rw [hcomp _ (hcont _ _ (by fun_prop) (by fun_prop))]
    fin_cases i
    · norm_num [integral_pow]
    · rw [intervalIntegral.integral_congr (g := fun t => t ^ 3) (fun t _ => by simp; ring),
        integral_pow]
      norm_num
  have h5 : !![(4 : ℝ), -6; -6, 12] *ᵥ ![1 / 3, 1 / 4] = ![4 / 3 - 3 / 2, -2 + 3] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h6 : (![4 / 3 - 3 / 2, -2 + 3] : Fin 2 → ℝ) = ![-1 / 6, 1] := by
    ext i; fin_cases i <;> norm_num
  have h7 : (obsGramian A C 1)⁻¹ *ᵥ obsAdj A C 1 (fun t => ![t ^ 2]) = ![-1 / 6, 1] := by
    rw [hinv, hsq, h5, h6]
  have h8 : ∀ t : ℝ, C *ᵥ (expm A t *ᵥ ![-1 / 6, 1]) = ![-1 / 6 + t] := by
    intro t; rw [hEc]; ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  have hobs : ObservableOn A C 1 := by
    rw [observableOn_iff_isUnit_obsGramian A C one_pos]
    have hW : obsGramian A C 1 = !![1, 1 ^ 2 / 2; 1 ^ 2 / 2, 1 ^ 3 / 3] := cart_obsGramian 1
    rw [hW]; simp [det_fin_two_of]; norm_num
  have hyc : ContinuousOn (fun t : ℝ => (![t ^ 2] : Fin 1 → ℝ)) (Set.Icc 0 1) :=
    (continuous_pi fun i => by fin_cases i; simpa using continuous_pow 2).continuousOn
  obtain ⟨-, -, hmin, -, -⟩ := lsq_reconstruct A C 1 one_pos hobs (fun t => ![t ^ 2]) hyc
  refine ⟨hinv, hadj, fun a b => ⟨hlin a b, hm a b, by rw [hinv, hlin, hm]⟩, hsq, h5, h6, h7, h8,
    fun x => ?_, ?_, ?_, ?_⟩
  · have h := hmin x
    simp only [h7] at h
    exact h
  · change ∫ t in (0)..1, (![t ^ 2] - C *ᵥ (expm A t *ᵥ ![-1 / 6, 1])) ⬝ᵥ
      (![t ^ 2] - C *ᵥ (expm A t *ᵥ ![-1 / 6, 1])) = _
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [h8 t]
    simp [dotProduct]
    ring
  · rw [intervalIntegral.integral_congr
      (g := fun t => (1 / 36 + (-1 / 3) * t + (4 / 3) * t ^ 2) + ((-2) * t ^ 3 + t ^ 4))
      (fun t _ => by dsimp only; ring),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_quadratic,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
  · rintro ⟨x, hx⟩
    have hy : ∀ t, C *ᵥ (expm A t *ᵥ x) = ![x 0 + t * x 1] := by
      intro t; rw [hEc]; ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]
    have h0 := congrFun (hx 0 ⟨le_rfl, zero_le_one⟩) 0
    have h1 := congrFun (hx 1 ⟨zero_le_one, le_rfl⟩) 0
    have h2 := congrFun (hx (1 / 2) ⟨by norm_num, by norm_num⟩) 0
    simp only [hy] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith

/-- `l14:pro:notions` On `[0, T]` the following are equivalent: (i) observability (`x(0)` is
determined by `y` on `[0, T]`); (ii) reconstructibility (`x(T)` is determined by `y`); (iii)
`x(t₁)` is determined by `y`, for a fixed `t₁ ∈ [0, T]`.
DECISION: "at any fixed `t₁`" is: for each `t₁ ∈ [0, T]` the three are equivalent (this
implies the reading "for every `t₁`"). DECISION: "`x(s)` is determined by `y`" is: two initial
states with the same output on `[0, T]` have the same `e^{As}x(0)`. -/
theorem observability_notions_tfae (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (t₁ : ℝ) (ht₁ : t₁ ∈ Set.Icc 0 T) :
    List.TFAE [ObservableOn A C T,
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) →
        expm A T *ᵥ x = expm A T *ᵥ x',
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) →
        expm A t₁ *ᵥ x = expm A t₁ *ᵥ x'] :=
  LinearSystems.observability_notions_tfae A C T hT t₁ ht₁

/-! ### Output energy and the geometry of the Gramian -/

/-- `l14:pro:energy` The zero-input response from `x(0)` has energy
`∫₀ᵀ ‖y(t)‖₂² dt = x(0)ᵀW_o(0, T)x(0)`.
DECISION: `‖y(t)‖₂²` is `y(t) ⬝ y(t)`. -/
theorem outputEnergy (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) :
    ∫ t in (0)..T, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) =
      x ⬝ᵥ (obsGramian A C T *ᵥ x) :=
  LinearSystems.outputEnergy A C T hT x

/-- `l14:pro:ellipsoid` If observable on `[0, T]`, the set `𝒬_T` of initial states whose output
on `[0, T]` has energy at most one is `{x : xᵀW_o(0, T)x ≤ 1} = {W_o(0, T)^{-1/2}v : ‖v‖₂ ≤ 1}`;
its principal semi-axes have the directions `vᵢ` and lengths `1/√λᵢ` of the eigenpairs of
`W_o(0, T)` (an orthonormal eigenbasis exists).
DECISION: `W^{-1/2}` is any positive semidefinite `S` with `S * S = W⁻¹` (one exists; it is
unique). DECISION: "semi-axis of length `1/√λ` in direction `v`" is: for a unit eigenvector `v`
with eigenvalue `λ`, `λ > 0` and `s • v ∈ 𝒬_T ↔ |s| ≤ 1/√λ`. `‖v‖₂ ≤ 1` is `v ⬝ v ≤ 1`. -/
theorem quiet_ellipsoid (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) :
    {x : Fin n → ℝ | ∫ t in (0)..T, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) ≤ 1} =
      {x | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = (obsGramian A C T)⁻¹) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S * S = (obsGramian A C T)⁻¹ →
      {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} =
        {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v ≤ 1 ∧ x = S *ᵥ v}) ∧
    (∃ (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      ∀ i, obsGramian A C T *ᵥ v i = lam i • v i) ∧
    ∀ (lam : ℝ) (v : Fin n → ℝ), v ⬝ᵥ v = 1 → obsGramian A C T *ᵥ v = lam • v →
      0 < lam ∧ ∀ s : ℝ,
        (s • v ∈ {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ↔ |s| ≤ 1 / Real.sqrt lam) :=
  LinearSystems.quiet_ellipsoid A C T hT ho

set_option linter.flexible false in
/-- `l14:ex:cartellipsoid` The cart with position sensor on `[0, 1]`, `W_o = [1, 1/2; 1/2, 1/3]`:
characteristic polynomial `λ² - (4/3)λ + 1/12`, the same as the controllability Gramian's
(Example `l13:ex:cartellipsoid`); `λ₁,₂ = 2/3 ± √13/6` (`≈ 1.268`, `≈ 0.066`); eigenvectors
`v₁ ∝ ((2 + √13)/3, 1)` (`≈ (0.88, 0.47)`), `v₂ ∝ ((2 - √13)/3, 1)` (`≈ (-0.47, 0.88)`), the
controllability Gramian's eigenvectors with their coordinates exchanged; a unit initial state
along `v₁` produces output energy `λ₁ ≈ 1.27`, along `v₂` `λ₂ ≈ 0.066`, about nineteen times
less; `v₁` has components of the same sign, `v₂` of opposite signs; the quiet cart starts on one
side, passes through the origin at `t ≈ 0.54` and ends on the other side; `e₁`, `e₂` produce the
diagonal entries `1`, `1/3`, `(1, 1)/√2` produces `7/6`, `(1, -1)/√2` produces `1/6`; the
semi-axes of `𝒬₁` are `1/√λ₁ ≈ 0.89`, `1/√λ₂ ≈ 3.90`.
Excluded (remarks): the cart narrative ("starts away from the origin and moves further away",
"the sensor sees a growing signal", "a signal that spends the whole interval near zero") and
"Figure~\ref{l14:fig:ellipsoid} draws the quiet ellipsoid".
DECISION: "≈" with `k` decimals is `|x - a| < 5·10^{-(k+1)}`; "about nineteen" is `< 0.5` (as
Ch. 13's T1–T3, T6, T7). DECISION: eigenvectors normalized by `‖v‖₂ = √(v ⬝ v)` with the sign of
the book's `∝` representatives (second component positive). DECISION: "coordinates exchanged" is
stated with the Ch. 13 representatives `((√13 - 2)/3, 1)` and `(-(√13 + 2)/3, 1)`: they are
eigenvectors of the controllability Gramian `W_c(0, 1)` of `(A, (0, 1)ᵀ)` for `λ₁`, `λ₂`, and
their exchanges are eigenvectors of `W`. DECISION: the
crossing time is the zero of the position `q(t) = (e^{At}v₂)₁`, `t* = (√13 - 2)/3`. -/
theorem cartEllipsoid_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let W := obsGramian A C 1
    let E : (Fin 2 → ℝ) → ℝ := fun x =>
      ∫ t in (0)..1, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x))
    let l₁ : ℝ := 2 / 3 + Real.sqrt 13 / 6
    let l₂ : ℝ := 2 / 3 - Real.sqrt 13 / 6
    let v₁ : Fin 2 → ℝ := ![(2 + Real.sqrt 13) / 3, 1]
    let v₂ : Fin 2 → ℝ := ![(2 - Real.sqrt 13) / 3, 1]
    let u₁ : Fin 2 → ℝ := (1 / Real.sqrt (v₁ ⬝ᵥ v₁)) • v₁
    let u₂ : Fin 2 → ℝ := (1 / Real.sqrt (v₂ ⬝ᵥ v₂)) • v₂
    W = !![1, 1 / 2; 1 / 2, 1 / 3] ∧
    W.charpoly = Polynomial.X ^ 2 - Polynomial.C (4 / 3) * Polynomial.X + Polynomial.C (1 / 12) ∧
    W.charpoly = (gramian A !![0; 1] 1).charpoly ∧
    spectrum ℝ W = {l₁, l₂} ∧
    |l₁ - 1.268| < 0.0005 ∧ |l₂ - 0.066| < 0.0005 ∧
    W *ᵥ v₁ = l₁ • v₁ ∧ W *ᵥ v₂ = l₂ • v₂ ∧
    |u₁ 0 - 0.88| < 0.005 ∧ |u₁ 1 - 0.47| < 0.005 ∧
    |u₂ 0 - (-0.47)| < 0.005 ∧ |u₂ 1 - 0.88| < 0.005 ∧
    W *ᵥ ![1, (Real.sqrt 13 - 2) / 3] = l₁ • ![1, (Real.sqrt 13 - 2) / 3] ∧
    W *ᵥ ![1, -(Real.sqrt 13 + 2) / 3] = l₂ • ![1, -(Real.sqrt 13 + 2) / 3] ∧
    gramian A !![0; 1] 1 *ᵥ ![(Real.sqrt 13 - 2) / 3, 1] = l₁ • ![(Real.sqrt 13 - 2) / 3, 1] ∧
    gramian A !![0; 1] 1 *ᵥ ![-(Real.sqrt 13 + 2) / 3, 1] =
      l₂ • ![-(Real.sqrt 13 + 2) / 3, 1] ∧
    E u₁ = l₁ ∧ |l₁ - 1.27| < 0.005 ∧ E u₂ = l₂ ∧ |l₁ / l₂ - 19| < 0.5 ∧
    0 < v₁ 0 * v₁ 1 ∧ v₂ 0 * v₂ 1 < 0 ∧
    (expm A 0 *ᵥ v₂) 0 < 0 ∧ 0 < (expm A 1 *ᵥ v₂) 0 ∧
    (∀ t : ℝ, (expm A t *ᵥ v₂) 0 = 0 ↔ t = (Real.sqrt 13 - 2) / 3) ∧
    (Real.sqrt 13 - 2) / 3 ∈ Set.Ioo 0 1 ∧ |(Real.sqrt 13 - 2) / 3 - 0.54| < 0.005 ∧
    E ![1, 0] = W 0 0 ∧ E ![0, 1] = W 1 1 ∧ E ![1, 0] = 1 ∧ E ![0, 1] = 1 / 3 ∧
    E ![1 / Real.sqrt 2, 1 / Real.sqrt 2] = 7 / 6 ∧
    E ![1 / Real.sqrt 2, -1 / Real.sqrt 2] = 1 / 6 ∧
    |1 / Real.sqrt l₁ - 0.89| < 0.005 ∧ |1 / Real.sqrt l₂ - 3.90| < 0.005 := by
  intro A C W E l₁ l₂ v₁ v₂ u₁ u₂
  set q := Real.sqrt 13 with hq_def
  have hq : q ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hq1 : 3.60555 < q := by
    rw [hq_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hq2 : q < 3.60556 := by
    rw [hq_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have hEc : ∀ t, expm A t = !![1, t; 0, 1] := expm_cart
  have hW : W = !![1, 1 / 2; 1 / 2, 1 / 3] := by
    have h := cart_obsGramian 1
    norm_num at h
    exact h
  have hWc : gramian A !![0; 1] 1 = !![1 / 3, 1 / 2; 1 / 2, 1] := by
    have h := cart_gramian 1
    norm_num at h
    exact h
  have hpt : ∀ (x : Fin 2 → ℝ) (t : ℝ),
      (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) =
      x 0 ^ 2 + (2 * x 0 * x 1) * t + x 1 ^ 2 * t ^ 2 := by
    intro x t
    rw [hEc]
    simp [C, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hE : ∀ x : Fin 2 → ℝ, E x = x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2 / 3 := by
    intro x
    change ∫ t in (0)..1, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) = _
    rw [intervalIntegral.integral_congr (g := fun t => x 0 ^ 2 + (2 * x 0 * x 1) * t +
      x 1 ^ 2 * t ^ 2) (fun t _ => hpt x t), integral_quadratic]
    ring
  have hEW : ∀ x : Fin 2 → ℝ, E x = x ⬝ᵥ (W *ᵥ x) := by
    intro x
    rw [hE, hW]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hl1 : 0 < l₁ := by simp only [l₁, ← hq_def]; positivity
  have hl2 : 0 < l₂ := by simp only [l₂, ← hq_def]; norm_num at hq2 ⊢; linarith
  have hn1 : v₁ ⬝ᵥ v₁ = ((2 + q) / 3) ^ 2 + 1 := by
    simp [v₁, dotProduct, Fin.sum_univ_two, sq, ← hq_def]
  have hn2 : v₂ ⬝ᵥ v₂ = ((q - 2) / 3) ^ 2 + 1 := by
    simp [v₂, dotProduct, Fin.sum_univ_two, sq, ← hq_def]
    ring
  have hWv1 : W *ᵥ v₁ = l₁ • v₁ := by
    rw [hW]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, v₁, l₁, ← hq_def] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  have hWv2 : W *ᵥ v₂ = l₂ • v₂ := by
    rw [hW]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, v₂, l₂, ← hq_def] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  have hEu : ∀ (v : Fin 2 → ℝ) (l : ℝ), W *ᵥ v = l • v → 0 < v ⬝ᵥ v →
      E ((1 / Real.sqrt (v ⬝ᵥ v)) • v) = l := by
    intro v l hv hs
    have hss : Real.sqrt (v ⬝ᵥ v) ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hs.le
    have hs0 : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    rw [hEW, mulVec_smul, hv, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    field_simp
    rw [hss]
    ring
  have hcp : W.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (4 / 3) * Polynomial.X + Polynomial.C (1 / 12) := by
    rw [Matrix.charpoly_fin_two, hW, Matrix.trace_fin_two, det_fin_two_of]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    norm_num
  have hev : ∀ t, (expm A t *ᵥ v₂) 0 = (2 - q) / 3 + t := by
    intro t; rw [hEc]; simp [mulVec, dotProduct, Fin.sum_univ_two, v₂, ← hq_def]
  have hr : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_, hWv1, hWv2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hEu v₁ l₁ hWv1 (by rw [hn1]; positivity), ?_, hEu v₂ l₂ hWv2 (by rw [hn2]; positivity),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcp
  · rw [hcp, Matrix.charpoly_fin_two, hWc, Matrix.trace_fin_two, det_fin_two_of]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    norm_num
  · ext μ
    rw [mem_spectrum_fin_two, hW]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have : (μ - l₁) * (μ - l₂) = 0 := by
        simp only [l₁, l₂, ← hq_def]; linear_combination h - hq / 36
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> simp only [l₁, l₂, ← hq_def] <;> linear_combination hq / 36
  · simp only [l₁, ← hq_def]; rw [abs_sub_lt_iff]
    constructor <;> norm_num at hq1 hq2 ⊢ <;> linarith
  · simp only [l₂, ← hq_def]; rw [abs_sub_lt_iff]
    constructor <;> norm_num at hq1 hq2 ⊢ <;> linarith
  · have := abs_div_sqrt_sub_lt (a := (2 + q) / 3) (s := ((2 + q) / 3) ^ 2 + 1) (c := 0.88)
      (ε := 0.005) (by positivity) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    convert this using 2
    simp only [u₁, hn1, Pi.smul_apply, smul_eq_mul]
    simp [v₁, ← hq_def]
    ring
  · have := abs_div_sqrt_sub_lt (a := 1) (s := ((2 + q) / 3) ^ 2 + 1) (c := 0.47)
      (ε := 0.005) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    convert this using 2
    simp only [u₁, hn1, Pi.smul_apply, smul_eq_mul]
    simp [v₁]
  · have := abs_div_sqrt_sub_lt (a := (q - 2) / 3) (s := ((q - 2) / 3) ^ 2 + 1) (c := 0.47)
      (ε := 0.005) (by linarith) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    rw [← abs_neg]
    convert this using 2
    simp only [u₂, hn2, Pi.smul_apply, smul_eq_mul]
    simp [v₂, ← hq_def]
    ring
  · have := abs_div_sqrt_sub_lt (a := 1) (s := ((q - 2) / 3) ^ 2 + 1) (c := 0.88)
      (ε := 0.005) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    convert this using 2
    simp only [u₂, hn2, Pi.smul_apply, smul_eq_mul]
    simp [v₂]
  · rw [hW]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, l₁, ← hq_def] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  · rw [hW]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, l₂, ← hq_def] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  · rw [hWc]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, l₁, ← hq_def] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  · rw [hWc]; ext i; fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, l₂, ← hq_def] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  · simp only [l₁, ← hq_def]; rw [abs_sub_lt_iff]
    constructor <;> norm_num at hq1 hq2 ⊢ <;> linarith
  · have h1 : l₁ / l₂ < 19.5 := by
      rw [div_lt_iff₀ hl2]; simp only [l₁, l₂, ← hq_def]; norm_num at hq1 ⊢; linarith
    have h2 : 18.5 < l₁ / l₂ := by
      rw [lt_div_iff₀ hl2]; simp only [l₁, l₂, ← hq_def]; norm_num at hq2 ⊢; linarith
    rw [abs_sub_lt_iff]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · simp [v₁, ← hq_def]; positivity
  · simp [v₂, ← hq_def]; linarith
  · rw [hev]; linarith
  · rw [hev]; linarith
  · intro t; rw [hev]; constructor <;> intro h <;> linarith
  · exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
  · rw [abs_sub_lt_iff]; constructor <;> norm_num at hq1 hq2 ⊢ <;> linarith
  · rw [hE, hW]; simp
  · rw [hE, hW]; simp
  · rw [hE]; simp
  · rw [hE]; norm_num
  · rw [hE]; simp only [cons_val_zero, cons_val_one]
    linear_combination (7 / 3 : ℝ) * hr
  · rw [hE]; simp only [cons_val_zero, cons_val_one]
    linear_combination (1 / 3 : ℝ) * hr
  · rw [one_div, ← Real.sqrt_inv]
    refine abs_sqrt_sub_lt (by norm_num) (by norm_num) ?_ ?_
    · rw [← one_div, lt_div_iff₀ hl1]; simp only [l₁, ← hq_def]
      norm_num at hq1 ⊢; linarith
    · rw [← one_div, div_lt_iff₀ hl1]; simp only [l₁, ← hq_def]
      norm_num at hq1 ⊢; linarith
  · rw [one_div, ← Real.sqrt_inv]
    refine abs_sqrt_sub_lt (by norm_num) (by norm_num) ?_ ?_
    · rw [← one_div, lt_div_iff₀ hl2]; simp only [l₂, ← hq_def]
      norm_num at hq1 ⊢; linarith
    · rw [← one_div, div_lt_iff₀ hl2]; simp only [l₂, ← hq_def]
      norm_num at hq2 ⊢; linarith

/-! ### The infinite-horizon Gramian and the Lyapunov equation -/

/-- `l14:thm:infinite` If `A` is Hurwitz: the integrals defining `W_{o,∞} = ∫₀^∞ e^{Aᵀt}CᵀCe^{At}dt`
(`obsGramianInf`) converge, `W_{o,∞} = lim_{T→∞} W_o(0, T)`, it is symmetric positive
semidefinite and the unique solution of `AᵀW + WA = -CᵀC`; `W_o(0, T) ≤ W_{o,∞}` for every `T`;
the total output energy from `x(0)` is `∫₀^∞ ‖y(t)‖₂² dt = x(0)ᵀW_{o,∞}x(0)`; and `W_{o,∞} > 0`
iff `W_o(0, T) > 0` for some, equivalently every, `T > 0`.
DECISION: the limit is entrywise (matrix topology); `≤` is the Loewner order; `PosSemidef`
includes symmetry. DECISION: the Loewner bound for every real `T` (as Ch. 13's
`gramian_le_gramianInf`). -/
theorem obsGramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => ((expm A t)ᵀ * Cᵀ * C * expm A t) i j) (Set.Ioi 0)) ∧
    Tendsto (fun T => obsGramian A C T) atTop (𝓝 (obsGramianInf A C)) ∧
    (obsGramianInf A C).PosSemidef ∧
    Aᵀ * obsGramianInf A C + obsGramianInf A C * A = -(Cᵀ * C) ∧
    (∀ W : Matrix (Fin n) (Fin n) ℝ, Aᵀ * W + W * A = -(Cᵀ * C) → W = obsGramianInf A C) ∧
    (∀ T : ℝ, (obsGramianInf A C - obsGramian A C T).PosSemidef) ∧
    (∀ x : Fin n → ℝ,
      IntegrableOn (fun t => (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) =
        x ⬝ᵥ (obsGramianInf A C *ᵥ x)) ∧
    ((obsGramianInf A C).PosDef ↔ ∃ T, 0 < T ∧ (obsGramian A C T).PosDef) ∧
    ((obsGramianInf A C).PosDef ↔ ∀ T, 0 < T → (obsGramian A C T).PosDef) :=
  LinearSystems.obsGramianInf_spec A C hA

set_option linter.flexible false in
/-- `l14:ex:infinite` `A = diag(-1, -2)`, `C = [1, 1]`: `Ce^{At} = [e^{-t}, e^{-2t}]`, the
integrand `[e^{-2t}, e^{-3t}; e^{-3t}, e^{-4t}]`, `W_o(0, T) = [(1 - e^{-2T})/2, (1 - e^{-3T})/3;
(1 - e^{-3T})/3, (1 - e^{-4T})/4]`, converging to `W_{o,∞} = [1/2, 1/3; 1/3, 1/4]`; for
`W = [w₁, w₂; w₂, w₃]`, `AᵀW + WA = [-2w₁, -3w₂; -3w₂, -4w₃]`, and `= -CᵀC = -[1, 1; 1, 1]` iff
`w = (1/2, 1/3, 1/4)`; `det W_{o,∞} = 1/8 - 1/9 = 1/72 > 0`, so observable; eigenvalues
`3/8 ± √73/24` (`≈ 0.731`, `≈ 0.019`, ratio near `38`); the quiet direction (eigenvector of the
small eigenvalue) has components of opposite signs; and this is the matrix of Example
`l13:ex:infinite`, the controllability Gramian `W_{c,∞}` of `A` with `B = (1, 1)ᵀ`.
Excluded (remarks): "a single sensor adds them and their sum nearly cancels, and the two decay
rates are all that eventually separates them"; "the coincidence is again duality".
DECISION (tolerances as Ch. 13's T9–T11): `|λ₁ - 0.731| < 0.0005`, `|λ₂ - 0.019| < 0.0005`,
`|λ₁/λ₂ - 38| < 0.5`. -/
theorem infinite_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 3; 1 / 3, 1 / 4]
    A = Matrix.diagonal ![-1, -2] ∧
    (∀ t : ℝ, C * expm A t = !![Real.exp (-t), Real.exp (-2 * t)]) ∧
    (∀ t : ℝ, (expm A t)ᵀ * Cᵀ * C * expm A t =
      !![Real.exp (-2 * t), Real.exp (-3 * t); Real.exp (-3 * t), Real.exp (-4 * t)]) ∧
    (∀ T : ℝ, 0 < T → obsGramian A C T =
      !![(1 - Real.exp (-2 * T)) / 2, (1 - Real.exp (-3 * T)) / 3;
         (1 - Real.exp (-3 * T)) / 3, (1 - Real.exp (-4 * T)) / 4]) ∧
    (∀ i j : Fin 2, Tendsto (fun T => obsGramian A C T i j) atTop (𝓝 (W i j))) ∧
    obsGramianInf A C = W ∧
    (∀ w₁ w₂ w₃ : ℝ, Aᵀ * !![w₁, w₂; w₂, w₃] + !![w₁, w₂; w₂, w₃] * A =
      !![-2 * w₁, -3 * w₂; -3 * w₂, -4 * w₃]) ∧
    Cᵀ * C = !![1, 1; 1, 1] ∧
    (∀ w₁ w₂ w₃ : ℝ, Aᵀ * !![w₁, w₂; w₂, w₃] + !![w₁, w₂; w₂, w₃] * A = -(Cᵀ * C) ↔
      w₁ = 1 / 2 ∧ w₂ = 1 / 3 ∧ w₃ = 1 / 4) ∧
    W.det = 1 / 8 - 1 / 9 ∧ W.det = 1 / 72 ∧ 0 < W.det ∧
    (∀ T : ℝ, 0 < T → ObservableOn A C T) ∧
    spectrum ℝ W = {3 / 8 + Real.sqrt 73 / 24, 3 / 8 - Real.sqrt 73 / 24} ∧
    |3 / 8 + Real.sqrt 73 / 24 - 0.731| < 0.0005 ∧
    |3 / 8 - Real.sqrt 73 / 24 - 0.019| < 0.0005 ∧
    |(3 / 8 + Real.sqrt 73 / 24) / (3 / 8 - Real.sqrt 73 / 24) - 38| < 0.5 ∧
    (∃ v : Fin 2 → ℝ, W *ᵥ v = (3 / 8 - Real.sqrt 73 / 24) • v ∧ v 0 * v 1 < 0) ∧
    gramianInf A !![1; 1] = W := by
  intro A C W
  have hAT : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hCT : Cᵀ = !![1; 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨h1, -, h3, h4, h5, -, -, -, -, -, -, h12, h13, h14, h15, h16, h17⟩ :=
    LinearSystemsBook.Ch13.infinite_example
  have hAd : A = Matrix.diagonal ![-1, -2] := h1
  have hE : ∀ t : ℝ, C * expm A t = !![Real.exp (-t), Real.exp (-2 * t)] := by
    intro t; rw [hAd, expm_diagonal]
    ext i j; fin_cases i; fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
  refine ⟨hAd, hE, fun t => ?_, fun T hT => ?_, fun i j => ?_, ?_, fun w₁ w₂ w₃ => ?_, ?_,
    fun w₁ w₂ w₃ => ?_, by simp [W, det_fin_two_of]; norm_num,
    by simp [W, det_fin_two_of]; norm_num, by simp [W, det_fin_two_of]; norm_num,
    fun T hT => ?_, h13, h14, h15, h16, h17, h5⟩
  · rw [show (expm A t)ᵀ * Cᵀ * C * expm A t = (C * expm A t)ᵀ * (C * expm A t) by
      simp [Matrix.mul_assoc, transpose_mul], hE]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, ← Real.exp_add] <;> ring_nf
  · rw [obsGramian_eq_gramian, hAT, hCT]; exact h3 T hT
  · simpa only [obsGramian_eq_gramian, hAT, hCT] using h4 i j
  · rw [obsGramianInf_eq_gramianInf, hAT, hCT]; exact h5
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  · constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h11 := congrFun (congrFun h 1) 1
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [observableOn_iff_controllableOn A C hT, hAT, hCT]; exact h12 T hT

/-! ### The Kalman rank condition -/

/-- `l14:def:obsmatrix` The observability matrix `𝒪(A, C) = [C; CA; …; CA^{n-1}] ∈ ℝ^{pn×n}`
(`obsMatrix`), unfolded: the row `(k, i)` is row `i` of `CA^k`, `k = 0, …, n-1`.
DECISION: rows indexed by `Fin n × Fin p` (block `k`, row `i`), the transpose layout of
`ctrbMatrix`. -/
theorem obsMatrix_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∀ (k : Fin n) (i : Fin p) (j : Fin n), obsMatrix A C (k, i) j = (C * A ^ (k : ℕ)) i j :=
  LinearSystems.obsMatrix_spec A C

/-- `l14:thm:kalman` Observable on `[0, T]`, for some and hence for every `T > 0`, iff
`rank 𝒪(A, C) = n`.
DECISION: stated at each `T > 0`, and for "some" and "every" `T > 0` separately. -/
theorem kalman_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ (obsMatrix A C).rank = n)) ∧
    ((∃ T : ℝ, 0 < T ∧ ObservableOn A C T) ↔ (obsMatrix A C).rank = n) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔ (obsMatrix A C).rank = n) :=
  LinearSystems.kalman_rank_obs A C

/-- `l14:cor:unobservable` For every `T > 0`, `𝓝(W_o(0, T)) = 𝓝(𝒪)` and
`𝓡(W_o(0, T)) = 𝓡(𝒪ᵀ)`; the unobservable subspace on any positive interval is `𝓝(𝒪)`;
`n - rank 𝒪 = dim 𝓝(𝒪)`; `𝓝(𝒪)` is `A`-invariant.
"the number of independent directions the sensors cannot see" is excluded (remark). -/
theorem unobservable_subspace (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, 0 < T →
      LinearMap.ker (obsGramian A C T).mulVecLin = LinearMap.ker (obsMatrix A C).mulVecLin ∧
      LinearMap.range (obsGramian A C T).mulVecLin =
        LinearMap.range (obsMatrix A C)ᵀ.mulVecLin ∧
      {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0} =
        (LinearMap.ker (obsMatrix A C).mulVecLin : Set (Fin n → ℝ))) ∧
    n - (obsMatrix A C).rank = Module.finrank ℝ (LinearMap.ker (obsMatrix A C).mulVecLin) ∧
    ∀ x ∈ LinearMap.ker (obsMatrix A C).mulVecLin,
      A *ᵥ x ∈ LinearMap.ker (obsMatrix A C).mulVecLin :=
  LinearSystems.unobservable_subspace A C

set_option linter.flexible false in
/-- `l14:ex:kalman` (part: a) `A = [0, 0; 0, 1]`, `C = [1, 0]`: `CA = [0, 0]`,
`𝒪 = [1, 0; 0, 0]`, `rank 𝒪 = 1 ≠ 2`, not observable, `𝓝(𝒪) = span{e₂}`.
DECISION: `𝒪` for `p = 1` is compared with the book's square matrix after reindexing its rows
`(k, 0) ↦ k`. -/
theorem kalman_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    C * A = !![0, 0] ∧
    (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![1, 0; 0, 0] ∧
    (obsMatrix A C).rank = 1 ∧ (obsMatrix A C).rank ≠ 2 ∧
    (∀ T : ℝ, 0 < T → ¬ ObservableOn A C T) ∧
    LinearMap.ker (obsMatrix A C).mulVecLin = Submodule.span ℝ {![0, 1]} := by
  intro A C
  have hO : obsMatrix A C = Matrix.of fun q j => if q.1 = 0 ∧ j = 0 then 1 else 0 := by
    ext ⟨k, i⟩ j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (obsMatrix A C).rank = 1 := by
    rw [← rank_transpose]
    refine rank_eq_one_of_two_rows _ (fun _ => 1) ?_ ![0, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [hO, mulVec, dotProduct] at this
    · ext q
      simp [hO, vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, hrank, by rw [hrank]; norm_num, fun T hT h => ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hO]
  · rw [observableOn_iff_rank A C hT, hrank] at h
    norm_num at h
  · ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have := congrFun h (0, 0)
      simp [hO, mulVec, dotProduct] at this
      exact ⟨x 1, by ext i; fin_cases i <;> simp [this]⟩
    · rintro ⟨c, rfl⟩
      ext ⟨k, i⟩
      simp [hO, mulVec, dotProduct, Fin.sum_univ_two]

/-- `l14:ex:kalman` (part: b) The cart with position sensor: `CA = [0, 1]`, `𝒪 = I`,
`rank 𝒪 = 2`, observable. -/
theorem kalman_example_b :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    C * A = !![0, 1] ∧
    (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![1, 0; 0, 1] ∧
    (obsMatrix A C).rank = 2 ∧
    (∀ T : ℝ, 0 < T → ObservableOn A C T) := by
  intro A C
  have hO : ∀ x : Fin 2 → ℝ, obsMatrix A C *ᵥ x = 0 → x = 0 := by
    intro x h
    have h0 := congrFun h (0, 0)
    have h1 := congrFun h (1, 0)
    simp [obsMatrix, A, C, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
    ext i
    fin_cases i <;> simp [h0, h1]
  have hrank : (obsMatrix A C).rank = 2 := (rank_eq_iff_mulVec _).2 hO
  refine ⟨?_, ?_, hrank, fun T hT => (observableOn_iff_rank A C hT).2 hrank⟩
  · ext i j
    fin_cases i; fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]

set_option linter.flexible false in
/-- `l14:ex:kalman` (part: c) The cart with velocity sensor `C = [0, 1]`: `CA = [0, 0]`,
`𝒪 = [0, 1; 0, 0]` of rank `1`, not observable, `𝓝(𝒪) = span{e₁}`; the velocity is constant
and all its derivatives vanish, so no derivative of the output involves the position.
DECISION: "all its derivatives vanish" is `CAᵏ = 0` for every `k ≥ 1`. -/
theorem kalman_example_c :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    C * A = !![0, 0] ∧
    (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![0, 1; 0, 0] ∧
    (obsMatrix A C).rank = 1 ∧
    (∀ T : ℝ, 0 < T → ¬ ObservableOn A C T) ∧
    LinearMap.ker (obsMatrix A C).mulVecLin = Submodule.span ℝ {![1, 0]} ∧
    ∀ k : ℕ, 1 ≤ k → C * A ^ k = 0 := by
  intro A C
  have hCA : C * A = 0 := by
    ext i j
    fin_cases i; fin_cases j <;> simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hO : obsMatrix A C = Matrix.of fun q j => if q.1 = 0 ∧ j = 1 then 1 else 0 := by
    ext ⟨k, i⟩ j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (obsMatrix A C).rank = 1 := by
    rw [← rank_transpose]
    refine rank_eq_one_of_two_rows _ (fun _ => 1) ?_ ![1, 0] (by simp) ?_
    · intro h
      have := congrFun h 1
      simp [hO, mulVec, dotProduct] at this
    · ext q
      simp [hO, vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨by rw [hCA]; ext i j; fin_cases i; fin_cases j <;> rfl, ?_, hrank,
    fun T hT h => ?_, ?_, fun k hk => ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [hO]
  · rw [observableOn_iff_rank A C hT, hrank] at h
    norm_num at h
  · ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro h
      have := congrFun h (0, 0)
      simp [hO, mulVec, dotProduct] at this
      exact ⟨x 0, by ext i; fin_cases i <;> simp [this]⟩
    · rintro ⟨c, rfl⟩
      ext ⟨k, i⟩
      simp [hO, mulVec, dotProduct, Fin.sum_univ_two]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ', ← Matrix.mul_assoc, hCA, Matrix.zero_mul]

/-- `l14:pro:invariance` With `P` invertible, `x = Pz`, `Â = P⁻¹AP`, `Ĉ = CP`:
`𝒪(Â, Ĉ) = 𝒪(A, C)P`, `Ŵ_o(0, T) = PᵀW_o(0, T)P`, so `(Â, Ĉ)` is observable iff `(A, C)` is,
and `𝓝(Ô) = P⁻¹𝓝(𝒪)`.
DECISION (as Ch. 13's `gramian_similarity` and `controllable_similarity_iff`): the Gramian identity
and the equivalence are stated for every real `T`, the
equivalence horizon by horizon. `P⁻¹𝓝(𝒪)` is the image of `𝓝(𝒪)` under `x ↦ P⁻¹x`. -/
theorem obs_invariance (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    obsMatrix (P⁻¹ * A * P) (C * P) = obsMatrix A C * P ∧
    (∀ T : ℝ, obsGramian (P⁻¹ * A * P) (C * P) T = Pᵀ * obsGramian A C T * P) ∧
    (∀ T : ℝ, ObservableOn (P⁻¹ * A * P) (C * P) T ↔ ObservableOn A C T) ∧
    LinearMap.ker (obsMatrix (P⁻¹ * A * P) (C * P)).mulVecLin =
      (LinearMap.ker (obsMatrix A C).mulVecLin).map P⁻¹.mulVecLin :=
  LinearSystems.obs_invariance A C P hP

/-- `l14:pro:companion` The observable canonical form `(A_o, C_o)` (`ocfA`, `ocfC`) is
observable for every choice of `α₀, …, α_{n-1}`, and `det 𝒪(A_o, C_o) = 1`.
DECISION: `𝒪` (single output) is made square by reindexing rows `(k, 0) ↦ k`. -/
theorem companion_observable (α : Fin n → ℝ) :
    (∀ T : ℝ, 0 < T → ObservableOn (ocfA α) ocfC T) ∧
    ((obsMatrix (ocfA α) ocfC).submatrix (fun k : Fin n => (k, (0 : Fin 1))) id).det = 1 :=
  LinearSystems.companion_observable α

/-! ### The Popov–Belevitch–Hautus tests -/

/-- `l14:thm:pbheig` Not observable iff some `λ ∈ ℂ` and nonzero `η ∈ ℂⁿ` have `Aη = λη` and
`Cη = 0`.
DECISION: "observable" on a fixed `[0, T]`, `T > 0`, as in the approved Ch. 13 PBH statements
(`not_controllableOn_iff_exists_left_eigvec`). -/
theorem pbh_eigenvector_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ¬ ObservableOn A C T ↔
      ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ toℂ A *ᵥ η = μ • η ∧ toℂ C *ᵥ η = 0 :=
  LinearSystems.pbh_eigenvector_obs A C T hT

/-- `l14:thm:pbhrank` Observable iff `rank [sI - A; C] = n` for every `s ∈ ℂ`; it suffices to
check the eigenvalues `s ∈ σ(A)`.
DECISION: on a fixed `[0, T]`, `T > 0` (as the approved `controllableOn_iff_pbh_rank`);
`[sI - A; C]` is `fromRows`. -/
theorem pbh_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) ∧
    (ObservableOn A C T ↔ ∀ μ ∈ spectrum ℂ (toℂ A),
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) :=
  LinearSystems.pbh_rank_obs A C T hT

/-- `l14:ex:pbh` (part: a) `A = [0, 0; 0, 1]`, `C = [1, 0]`: `η = e₂` is an eigenvector for
`λ = 1` with `Cη = 0`, the mode `1` is unobservable; `[sI - A; C]` at `s = 1` is
`[1, 0; 0, 0; 1, 0]` of rank `1`, at `s = 0` it is `[0, 0; 0, -1; 1, 0]` of rank `2`, the mode
`0` is observable; `σ(A) = {0, 1}`: one observable and one unobservable mode, and the
unobservable one is the unstable one.
"which is more than the rank test told us" and "the sensor is blind to exactly the part of the
state that runs away" are excluded (remarks).
DECISION: "the mode `λ` is (un)observable" is `rank [λI - A; C] = n` (resp. `< n`).
DECISION: "the unobservable one is the unstable one" is: for `μ ∈ σ(A)`, the mode is
unobservable iff `Re μ > 0`. -/
theorem pbh_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let η : Fin 2 → ℂ := ![0, 1]
    η ≠ 0 ∧ toℂ A *ᵥ η = (1 : ℂ) • η ∧ toℂ C *ᵥ η = 0 ∧
    fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![1, 0; 0, 0] !![1, 0] ∧
    (fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 1 ∧
    fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![0, 0; 0, -1] !![1, 0] ∧
    (fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 2 ∧
    spectrum ℂ (toℂ A) = {0, 1} ∧
    ∀ μ ∈ spectrum ℂ (toℂ A),
      ((fromRows (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank < 2 ↔ 0 < μ.re) := by
  intro A C η
  have hη : η ≠ 0 := fun h => by simpa [η] using congrFun h 1
  have hA : toℂ A *ᵥ η = (1 : ℂ) • η := by
    ext j
    fin_cases j <;> simp [η, A, mulVec, dotProduct, toℂ, Fin.sum_univ_two]
  have hC : toℂ C *ᵥ η = 0 := by
    ext j
    fin_cases j
    simp [η, C, mulVec, dotProduct, toℂ, Fin.sum_univ_two]
  have hf1 : fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![1, 0; 0, 0] !![1, 0] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [A, C, toℂ]
  have hf0 : fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![0, 0; 0, -1] !![1, 0] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [A, C, toℂ]
  have hr1 : (fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 1 := by
    rw [hf1, ← rank_transpose, transpose_fromRows']
    refine rank_eq_one_of_two_rows _ (Pi.single (Sum.inr 0) 1) ?_ ![0, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [mulVec, dotProduct, Pi.single_apply] at this
    · ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  have hr0 : (fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 2 := by
    rw [hf0, rank_eq_iff_mulVec_field]
    intro v hv
    have h1 := congrFun hv (Sum.inl 1)
    have h2 := congrFun hv (Sum.inr 0)
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp [h1, h2]
  have hsp : spectrum ℂ (toℂ A) = {0, 1} := by
    ext μ
    rw [mem_spectrum_fin_two]
    simp [A, toℂ, sub_eq_zero]
  refine ⟨hη, hA, hC, hf1, hr1, hf0, hr0, hsp, fun μ hμ => ?_⟩
  rw [hsp] at hμ
  rcases hμ with rfl | hμ
  · rw [hr0]
    simp
  · rw [Set.mem_singleton_iff] at hμ
    subst hμ
    rw [hr1]
    simp

set_option linter.flexible false in
/-- `l14:ex:pbh` (part: b) The cart, `A = [0, 1; 0, 0]`: the only eigenvalue is `0` (a double
eigenvalue), with the single eigenvector `η = e₁` (up to scaling). With the velocity sensor
`C = [0, 1]`, `Cη = 0`: the mode `0` is unobservable. With the position sensor `C = [1, 0]`,
`Cη = 1 ≠ 0`, and the system is observable.
"what differs is whether they see its eigenvector" is excluded (remark). -/
theorem pbh_example_b :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let Cv : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let Cp : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    spectrum ℂ (toℂ A) = {0} ∧ (toℂ A).charpoly = Polynomial.X ^ 2 ∧
    (∀ (μ : ℂ) (η : Fin 2 → ℂ), η ≠ 0 → toℂ A *ᵥ η = μ • η →
      μ = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ η = c • ![1, 0]) ∧
    toℂ Cv *ᵥ ![1, 0] = 0 ∧
    (fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ Cv)).rank < 2 ∧
    toℂ Cp *ᵥ ![1, 0] = ![1] ∧ (1 : ℂ) ≠ 0 ∧
    (∀ T : ℝ, 0 < T → ObservableOn A Cp T) := by
  intro A Cv Cp
  refine ⟨?_, ?_, fun μ η hη h => ?_, ?_, ?_, ?_, one_ne_zero,
    fun T hT => kalman_example_b.2.2.2 T hT⟩
  · ext μ
    rw [mem_spectrum_fin_two]
    simp [A, toℂ]
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, det_fin_two]
    simp [A, toℂ]
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [A, toℂ, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hμ : μ = 0 := by
      by_contra hμ
      apply hη
      have e1 : η 1 = 0 := by
        rcases h1 with h1 | h1
        · exact absurd h1 hμ
        · exact h1
      have e0 : η 0 = 0 := by
        rw [e1] at h0
        rcases mul_eq_zero.1 h0.symm with h | h
        · exact absurd h hμ
        · exact h
      ext i
      fin_cases i <;> simp [e0, e1]
    subst hμ
    simp at h0
    refine ⟨rfl, η 0, fun h => hη ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [h, h0]
    · ext i
      fin_cases i <;> simp [h0]
  · ext i
    fin_cases i
    simp [Cv, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · have hle : (fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ Cv)).rank ≤ 2 :=
      (rank_le_card_width _).trans (by simp)
    refine lt_of_le_of_ne hle fun h2 => ?_
    have := (rank_eq_iff_mulVec_field _).1 h2 ![1, 0] (by
      ext (i | i) <;> fin_cases i <;> simp [A, Cv, toℂ, mulVec, dotProduct, Fin.sum_univ_two])
    simpa using congrFun this 0
  · ext i
    fin_cases i
    simp [Cp, toℂ, mulVec, dotProduct, Fin.sum_univ_two]

set_option linter.flexible false in
/-- `l14:ex:pbh` (part: c) The system of Example `l12:ex:hidden`, `A = [0, 1; 2, -1]`,
`C = [-1, 1]`: the eigenvalue `λ = 1` has eigenvector `η = (1, 1)ᵀ` and `Cη = -1 + 1 = 0`, so the
unstable mode is unobservable; `[sI - A; C]` at `s = 1` is `[1, -1; -2, 2; -1, 1]` of rank `1`,
at `s = -2` it is `[-2, -1; -2, -1; -1, 1]` of rank `2`.
Excluded (remarks): the recollection of `l12:ex:hidden` (BIBO stable although the state runs
away) and the pointer to Exercise `l14:prob:hidden`. -/
theorem pbh_example_c :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 2, -1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 1]
    toℂ A *ᵥ ![1, 1] = (1 : ℂ) • ![1, 1] ∧
    toℂ C *ᵥ ![1, 1] = ![-1 + 1] ∧ (-1 + 1 : ℂ) = 0 ∧
    (fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank < 2 ∧
    fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![1, -1; -2, 2] !![-1, 1] ∧
    (fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 1 ∧
    fromRows ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![-2, -1; -2, -1] !![-1, 1] ∧
    (fromRows ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 2 := by
  intro A C
  have hf1 : fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![1, -1; -2, 2] !![-1, 1] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> norm_num [A, C, toℂ]
  have hf2 : fromRows ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![-2, -1; -2, -1] !![-1, 1] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> norm_num [A, C, toℂ]
  have hr1 : (fromRows ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 1 := by
    rw [hf1, ← rank_transpose, transpose_fromRows']
    refine rank_eq_one_of_two_rows _ (Pi.single (Sum.inr 0) 1) ?_ ![1, 1] (by simp) ?_
    · intro h
      have := congrFun h 0
      simp [mulVec, dotProduct, Pi.single_apply] at this
    · ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, by norm_num, by rw [hr1]; norm_num, hf1, hr1, hf2, ?_⟩
  · ext j
    fin_cases j <;> norm_num [A, mulVec, dotProduct, toℂ, Fin.sum_univ_two]
  · ext j
    fin_cases j
    simp [C, mulVec, dotProduct, toℂ, Fin.sum_univ_two]
  · rw [hf2, rank_eq_iff_mulVec_field]
    intro v hv
    have h1 := congrFun hv (Sum.inl 0)
    have h2 := congrFun hv (Sum.inr 0)
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    have e0 : v 0 = 0 := by linear_combination (-1 / 3 : ℂ) * h1 - (1 / 3 : ℂ) * h2
    have e1 : v 1 = 0 := by linear_combination h2 + e0
    ext i
    fin_cases i <;> simp [e0, e1]

/-! ### The modal test -/

/-- `l14:thm:modal` Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `Ĉ = CM`, `λ` an
eigenvalue of `A` of geometric multiplicity `g`, and `Ĉ_λ` the columns of `Ĉ` at the first
columns of the Jordan blocks of `J` for `λ`. Then `J` has exactly `g` blocks for `λ`,
`rank [λI - J; Ĉ] = (n - g) + rank Ĉ_λ`, the mode `λ` is observable iff the columns of `Ĉ_λ`
are linearly independent, and the system is observable iff this holds for every `λ ∈ σ(A)`.
DECISION: Jordan form = `IsJordanForm`; first columns = `jordanFirstCols`;
`g = dim 𝓝(λI - A)` over `ℂ`; "the mode `λ` is observable" is `rank [λI - A; C] = n`;
"observable" is `∀ T > 0, ObservableOn` (approved convention, dual). A column `j` of `Ĉ` is
`Ĉᵀ j`.
Uses `l04:thm:jordan` (Jordan canonical form, proved): the block count is its part (i), and the
rank count rests on the block structure (as Ch. 13's `modal_test`). -/
theorem modal_test_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * toℂ A * M))
    (μ : ℂ) (hμ : μ ∈ spectrum ℂ (toℂ A)) :
    (jordanFirstCols (M⁻¹ * toℂ A * M) μ).card =
      Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A).mulVecLin) ∧
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * toℂ A * M) (toℂ C * M)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A).mulVecLin)) +
      ((toℂ C * M).submatrix id
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (j : Fin n))).rank ∧
    ((fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n ↔
      LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (toℂ C * M)ᵀ (j : Fin n))) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔
      ∀ ν ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) ν => (toℂ C * M)ᵀ (j : Fin n))) :=
  LinearSystems.modal_test_obs A C M hM hJ μ hμ

set_option linter.flexible false in
/-- `l14:ex:modal` (part: a) `J = diag(λ₁, λ₂)`, `Ĉ = [c₁, c₂]`: `[λ₁I - J; Ĉ] =
[0, 0; 0, λ₁ - λ₂; c₁, c₂]`; if `λ₁ ≠ λ₂` it has rank `2` iff `c₁ ≠ 0`, at `λ₂` rank `2` iff
`c₂ ≠ 0`, and the pair is observable iff `c₁ ≠ 0` and `c₂ ≠ 0`; if `λ₁ = λ₂` the matrix is
`[0, 0; 0, 0; c₁, c₂]` of rank at most `1` whatever `c₁, c₂`, with `g = 2 > p = 1` and
`Ĉ_λ = [c₁, c₂]` of rank at most `1`.
"the sensor must see every mode" and "a repeated eigenvalue with two eigenvectors cannot be
observed through one output" are excluded (remarks; the second restates the rank bound).
DECISION: `J`, `Ĉ` are complex; observability of `(J, Ĉ)` is the PBH rank condition at every
eigenvalue of `J`. -/
theorem modal_example_a (l₁ l₂ c₁ c₂ : ℂ) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![l₁, l₂]
    let Ch : Matrix (Fin 1) (Fin 2) ℂ := !![c₁, c₂]
    fromRows (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch =
      fromRows !![0, 0; 0, l₁ - l₂] !![c₁, c₂] ∧
    (l₁ ≠ l₂ →
      ((fromRows (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank = 2 ↔ c₁ ≠ 0) ∧
      ((fromRows (l₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank = 2 ↔ c₂ ≠ 0) ∧
      ((∀ s ∈ spectrum ℂ J, (fromRows (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank = 2) ↔
        c₁ ≠ 0 ∧ c₂ ≠ 0)) ∧
    (l₁ = l₂ →
      fromRows (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch = fromRows 0 !![c₁, c₂] ∧
      (fromRows (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank ≤ 1 ∧
      Module.finrank ℂ (LinearMap.ker (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).mulVecLin) = 2 ∧
      jordanFirstCols J l₁ = Finset.univ ∧
      Ch.rank ≤ 1) := by
  intro J Ch
  have hf1 : fromRows (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch =
      fromRows !![0, 0; 0, l₁ - l₂] !![c₁, c₂] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [J, Ch]
  have hf2 : fromRows (l₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch =
      fromRows !![l₂ - l₁, 0; 0, 0] !![c₁, c₂] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [J, Ch]
  refine ⟨hf1, fun hne => ?_, fun heq => ?_⟩
  · have hd : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
    have hd' : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have r1 : (fromRows (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank = 2 ↔ c₁ ≠ 0 := by
      rw [hf1, rank_eq_iff_mulVec_field]
      constructor
      · intro h hc
        have := h ![1, 0] (by
          ext (j | j) <;> fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hc])
        simpa using congrFun this 0
      · intro hc η hη
        have h1 := congrFun hη (Sum.inl 1)
        have h2 := congrFun hη (Sum.inr 0)
        simp [mulVec, dotProduct, Fin.sum_univ_two, hd] at h1 h2
        simp only [h1, mul_zero, add_zero, mul_eq_zero, hc, false_or] at h2
        ext i; fin_cases i <;> simp [h1, h2]
    have r2 : (fromRows (l₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank = 2 ↔ c₂ ≠ 0 := by
      rw [hf2, rank_eq_iff_mulVec_field]
      constructor
      · intro h hc
        have := h ![0, 1] (by
          ext (j | j) <;> fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hc])
        simpa using congrFun this 1
      · intro hc η hη
        have h1 := congrFun hη (Sum.inl 0)
        have h2 := congrFun hη (Sum.inr 0)
        simp [mulVec, dotProduct, Fin.sum_univ_two, hd'] at h1 h2
        simp only [h1, mul_zero, zero_add, mul_eq_zero, hc, false_or] at h2
        ext i; fin_cases i <;> simp [h1, h2]
    refine ⟨r1, r2, ?_⟩
    simp only [J, spectrum_diagonal, Set.forall_mem_range, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← r1, ← r2]
  · subst heq
    have hz : l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    have hCh : Ch.rank ≤ 1 := Ch.rank_le_card_height.trans (by simp)
    refine ⟨by rw [hz], ?_, ?_, ?_, hCh⟩
    · rw [hz, show fromRows (0 : Matrix (Fin 2) (Fin 2) ℂ) Ch =
          fromRows (0 : Matrix (Fin 2) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) * Ch by
        rw [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.one_mul]]
      exact (rank_mul_le_right _ _).trans hCh
    · rw [hz, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
    · ext i; fin_cases i <;> simp [jordanFirstCols, J, Fin.forall_fin_two]

set_option linter.flexible false in
/-- `l14:ex:modal` (part: b) `J = J₂(λ) = [λ, 1; 0, λ]`, `Ĉ = [c₁, c₂]`: `[λI - J; Ĉ] =
[0, -1; 0, 0; c₁, c₂]` has rank `2` iff `c₁ ≠ 0` (only the first column of `Ĉ` matters, `c₂` is
irrelevant); the cart is the case `λ = 0`, the position sensor has `c₁ = 1`, the velocity sensor
`c₁ = 0`.
The explanation through the chain `ż₁ = λz₁ + z₂`, `ż₂ = λz₂` is excluded (remark). -/
theorem modal_example_b (l c₁ c₂ : ℂ) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![l, 1; 0, l]
    let Ch : Matrix (Fin 1) (Fin 2) ℂ := !![c₁, c₂]
    IsJordanForm J ∧ jordanFirstCols J l = {0} ∧
    fromRows (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch =
      fromRows !![0, -1; 0, 0] !![c₁, c₂] ∧
    ((fromRows (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch).rank = 2 ↔ c₁ ≠ 0) ∧
    toℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℂ), 1; 0, 0] ∧
    toℂ (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) = !![(1 : ℂ), 0] ∧
    toℂ (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) = !![(0 : ℂ), 1] := by
  intro J Ch
  have hfr : fromRows (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Ch =
      fromRows !![0, -1; 0, 0] !![c₁, c₂] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [J, Ch]
  refine ⟨⟨fun i j h1 h2 => ?_, fun i j h => ?_⟩, ?_, hfr, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [J]
  · fin_cases i <;> fin_cases j <;> simp_all [J]
  · ext i; fin_cases i <;> simp [jordanFirstCols, J, Fin.forall_fin_two]
  · rw [hfr, rank_eq_iff_mulVec_field]
    constructor
    · intro h hc
      have := h ![1, 0] (by
        ext (j | j) <;> fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hc])
      simpa using congrFun this 0
    · intro hc η hη
      have h1 := congrFun hη (Sum.inl 0)
      have h2 := congrFun hη (Sum.inr 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
      ext i; fin_cases i
      · simp only [h1, mul_zero, add_zero] at h2
        simpa [hc] using h2
      · simpa using h1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]
  · ext i j; fin_cases i; fin_cases j <;> simp [toℂ]
  · ext i j; fin_cases i; fin_cases j <;> simp [toℂ]

set_option linter.flexible false in
/-- `l14:ex:modal` (part: c) `A = [0, 1; 0, λ₂]` with `λ₂ ≠ 0` (diagonalizable, eigenvalues
`0, λ₂`, not a Jordan block), `C = [c₁, c₂]`: `𝒪 = [c₁, c₂; 0, c₁ + λ₂c₂]` with
`det = c₁(c₁ + λ₂c₂)`, so observable iff `c₁ ≠ 0` and `c₁ + λ₂c₂ ≠ 0`; the eigenvector for `0`
is `(1, 0)ᵀ` and the PBH test at `0` is `c₁ ≠ 0`; the eigenvector for `λ₂` is `(1, λ₂)ᵀ` and the
test at `λ₂` is `c₁ + λ₂c₂ ≠ 0`.
"the shortcut of (b) fails otherwise" is excluded (remark). The closing sentence is
`modal_example_c_jordan`. -/
theorem modal_example_c (l₂ c₁ c₂ : ℝ) (hl : l₂ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, l₂]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![c₁, c₂]
    spectrum ℂ (toℂ A) = {0, (l₂ : ℂ)} ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit M.det ∧ M⁻¹ * A * M = Matrix.diagonal ![0, l₂]) ∧
    ¬ IsJordanForm (toℂ A) ∧
    (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id =
      !![c₁, c₂; 0, c₁ + l₂ * c₂] ∧
    ((obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id).det =
      c₁ * (c₁ + l₂ * c₂) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔ c₁ ≠ 0 ∧ c₁ + l₂ * c₂ ≠ 0) ∧
    A *ᵥ ![1, 0] = (0 : ℝ) • ![1, 0] ∧ A *ᵥ ![1, l₂] = l₂ • ![1, l₂] ∧
    ((fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 2 ↔
      c₁ ≠ 0) ∧
    ((fromRows ((l₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C)).rank = 2 ↔
      c₁ + l₂ * c₂ ≠ 0) := by
  intro A C
  have hlC : (l₂ : ℂ) ≠ 0 := by exact_mod_cast hl
  have hsub : (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id =
      !![c₁, c₂; 0, c₁ + l₂ * c₂] := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hdet : ((obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id).det =
      c₁ * (c₁ + l₂ * c₂) := by
    rw [hsub, det_fin_two_of]; ring
  have hf0 : fromRows ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![0, -1; 0, -(l₂ : ℂ)] !![(c₁ : ℂ), (c₂ : ℂ)] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [A, C, toℂ]
  have hfl : fromRows ((l₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ C) =
      fromRows !![(l₂ : ℂ), -1; 0, 0] !![(c₁ : ℂ), (c₂ : ℂ)] := by
    ext (i | i) j <;> fin_cases i <;> fin_cases j <;> simp [A, C, toℂ]
  refine ⟨?_, ?_, ?_, hsub, hdet, ?_, ?_, ?_, ?_, ?_⟩
  · ext μ
    rw [mem_spectrum_fin_two]
    simp [A, toℂ, sub_eq_zero]
  · refine ⟨!![1, 1; 0, l₂], by simp [det_fin_two_of, hl], ?_⟩
    have hM : IsUnit (!![(1 : ℝ), 1; 0, l₂]).det := by simp [det_fin_two_of, hl]
    have hAM : A * !![1, 1; 0, l₂] = !![1, 1; 0, l₂] * Matrix.diagonal ![0, l₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
  · rintro ⟨-, h⟩
    rcases h 0 1 rfl with h | ⟨-, h⟩
    · simp [A, toℂ] at h
    · simp [A, toℂ] at h; exact hl (by exact_mod_cast h.symm)
  · rw [show (∀ T : ℝ, 0 < T → ObservableOn A C T) ↔ ObservableOn A C 1 from
      ⟨fun h => h 1 one_pos, fun h T hT => (observableOn_iff_rank A C hT).2
        ((observableOn_iff_rank A C one_pos).1 h)⟩,
      observableOn_iff_det_single A C one_pos, hdet, mul_ne_zero_iff]
  · ext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hf0, rank_eq_iff_mulVec_field]
    constructor
    · intro h hc
      have := h ![1, 0] (by
        ext (j | j) <;> fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hc])
      simpa using congrFun this 0
    · intro hc η hη
      have h1 := congrFun hη (Sum.inl 0)
      have h2 := congrFun hη (Sum.inr 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
      have hc' : (c₁ : ℂ) ≠ 0 := by exact_mod_cast hc
      simp only [h1, mul_zero, add_zero, mul_eq_zero, hc', false_or] at h2
      ext i; fin_cases i <;> simp [h1, h2]
  · rw [hfl, rank_eq_iff_mulVec_field]
    constructor
    · intro h hc
      have hc' : (c₁ : ℂ) + l₂ * c₂ = 0 := by exact_mod_cast hc
      have := h ![1, (l₂ : ℂ)] (by
        ext (j | j) <;> fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
        linear_combination hc')
      simpa using congrFun this 0
    · intro hc η hη
      have h1 := congrFun hη (Sum.inl 0)
      have h2 := congrFun hη (Sum.inr 0)
      simp [mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
      have hc' : (c₁ : ℂ) + l₂ * c₂ ≠ 0 := by exact_mod_cast hc
      have e1 : η 1 = l₂ * η 0 := by linear_combination -h1
      have e0 : η 0 * ((c₁ : ℂ) + l₂ * c₂) = 0 := by rw [e1] at h2; linear_combination h2
      have e0' : η 0 = 0 := (mul_eq_zero.mp e0).resolve_right hc'
      ext i; fin_cases i <;> simp [e0', e1]

set_option linter.flexible false in
/-- `l14:ex:modal` (part: c, Jordan coordinates) "In Jordan coordinates the same two conditions
become ``neither column of `Ĉ` vanishes,'' as in (a)." For `A = [0, 1; 0, λ₂]`, `λ₂ ≠ 0`,
`C = [c₁, c₂]` and any `M` with `M⁻¹AM = diag(0, λ₂)`, `Ĉ = CM`: the column of `Ĉ` for `0` is
nonzero iff `c₁ ≠ 0`, the column for `λ₂` is nonzero iff `c₁ + λ₂c₂ ≠ 0`.
DECISION: "Jordan coordinates" are those of any real invertible `M` with `M⁻¹AM = diag(0, λ₂)`
(as Ch. 13's `modal_example_c_jordan`); a column of the `1 × 2` matrix `Ĉ` vanishes iff its entry
is `0`. -/
theorem modal_example_c_jordan (l₂ c₁ c₂ : ℝ) (hl : l₂ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, l₂]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![c₁, c₂]
    ∀ M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit M.det → M⁻¹ * A * M = Matrix.diagonal ![0, l₂] →
      ((C * M) 0 0 ≠ 0 ↔ c₁ ≠ 0) ∧ ((C * M) 0 1 ≠ 0 ↔ c₁ + l₂ * c₂ ≠ 0) := by
  have _ := hl -- `l₂ ≠ 0` is not needed for this part
  intro A C M hM hJ
  have hAM : A * M = M * Matrix.diagonal ![0, l₂] := by
    rw [← hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM,
      Matrix.one_mul]
  have e00 := congrFun (congrFun hAM 0) 0
  have e01 := congrFun (congrFun hAM 0) 1
  simp [A, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  have hdet : M.det = M 0 0 * M 1 1 := by rw [det_fin_two, e00, mul_zero, sub_zero]
  have hd : M 0 0 * M 1 1 ≠ 0 := by rw [← hdet]; exact isUnit_iff_ne_zero.mp hM
  have h00 : M 0 0 ≠ 0 := left_ne_zero_of_mul hd
  have h11 : M 1 1 ≠ 0 := right_ne_zero_of_mul hd
  have h01 : M 0 1 ≠ 0 := by
    intro h; rw [h, zero_mul] at e01; exact h11 e01
  have k0 : (C * M) 0 0 = c₁ * M 0 0 := by simp [C, Matrix.mul_apply, Fin.sum_univ_two, e00]
  have k1 : (C * M) 0 1 = (c₁ + l₂ * c₂) * M 0 1 := by
    simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination c₂ * e01
  rw [k0, k1]
  exact ⟨⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h h00⟩,
    ⟨fun h => left_ne_zero_of_mul h, fun h => mul_ne_zero h h01⟩⟩

/-- `l14:thm:main` (part: (i)–(v) and the Hurwitz clause) For any `T > 0` the following are
equivalent: (i) observable on `[0, T]`; (ii) `W_o(0, T)` invertible; (iii)
`rank [Cᵀ, AᵀCᵀ, …, (Aᵀ)^{n-1}Cᵀ] = n`, i.e. `rank 𝒪(A, C) = n`; (iv) no eigenvector `η` of `A`
has `Cη = 0`; (v) `rank [λI - A; C] = n` for every `λ ∈ σ(A)`. When `A` is Hurwitz each is also
equivalent to positive definiteness of the solution of `AᵀW + WA = -CᵀC`. Condition (vi) is
`observability_tfae_jordan`.
DECISION: (iii) appears in both of its forms (`𝒞(Aᵀ, Cᵀ)` and `𝒪(A, C)`) in the list.
DECISION: the Hurwitz clause is stated for every solution `W` (it is unique). DECISION: split
as Ch. 13's `controllability_tfae` / `controllability_tfae_jordan`, so (i)–(v) do not wait for
(vi). -/
theorem observability_tfae (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    List.TFAE [ObservableOn A C T,
      IsUnit (obsGramian A C T).det,
      (ctrbMatrix Aᵀ Cᵀ).rank = n,
      (obsMatrix A C).rank = n,
      ¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ toℂ A *ᵥ η = μ • η ∧ toℂ C *ᵥ η = 0,
      ∀ μ ∈ spectrum ℂ (toℂ A),
        (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n] ∧
    (IsHurwitz A → ∀ W : Matrix (Fin n) (Fin n) ℝ, Aᵀ * W + W * A = -(Cᵀ * C) →
      (ObservableOn A C T ↔ W.PosDef)) :=
  LinearSystems.observability_tfae A C T hT

/-- `l14:thm:main` (part: (vi)) For any `T > 0`: observable on `[0, T]` iff (vi) for every
`λ ∈ σ(A)` the columns of `Ĉ = CM` at the first columns of the Jordan blocks for `λ` in a Jordan
form `J = M⁻¹AM` are linearly independent.
DECISION: (vi) is quantified over every Jordan form `M⁻¹AM` (as Ch. 13's
`controllability_tfae_jordan`).
Uses `l04:thm:jordan` (Jordan canonical form, proved): (vi) ⇒ (i) needs the existence of a
Jordan form. -/
theorem observability_tfae_jordan (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det → IsJordanForm (M⁻¹ * toℂ A * M) →
        ∀ μ ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
          (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (toℂ C * M)ᵀ (j : Fin n)) :=
  LinearSystems.observability_tfae_jordan A C T hT

/-! ### Discrete-time observability -/

/-- `l14:def:dt` Observable and reconstructible in `N` steps (`ObservableIn`,
`ReconstructibleIn`), unfolded through the `dtState` with zero input:
`x(0)` (resp. `x(N)`) is determined by `y(0), …, y(N-1)`, `y(t) = Cx(t)`.
DECISION: `x(t+1) = Ax(t)` is `dtState A 0 x₀ 0` (any input count `m`; here `m = 1`). -/
theorem dt_obs_defs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    (ObservableIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) → x = x') ∧
    (ReconstructibleIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) →
      dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) N =
        dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) N) :=
  LinearSystems.dt_obs_defs A C N

/-- `l14:thm:dt` (part: rank test, monotonicity, `n` steps) Observable in `N` steps iff
`rank 𝒪_N = n`; `𝓝(𝒪_N)` is nonincreasing in `N` and constant for `N ≥ n`; so observable in some
number of steps iff `rank 𝒪(A, C) = rank 𝒪_n = n`, and then `n` steps suffice.
DECISION: "observable in some number of steps iff `rank 𝒪(A, C) = rank 𝒪_n = n`" is stated as
`(∃ N, ObservableIn A C N) ↔ rank 𝒪 = n` together with `rank 𝒪 = rank 𝒪_n`. -/
theorem dt_observable_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ N : ℕ, ObservableIn A C N ↔ (obsMatrixN A C N).rank = n) ∧
    (∀ N N' : ℕ, N ≤ N' →
      LinearMap.ker (obsMatrixN A C N').mulVecLin ≤ LinearMap.ker (obsMatrixN A C N).mulVecLin) ∧
    (∀ N : ℕ, n ≤ N →
      LinearMap.ker (obsMatrixN A C N).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin) ∧
    ((∃ N, ObservableIn A C N) ↔ (obsMatrix A C).rank = n) ∧
    (obsMatrix A C).rank = (obsMatrixN A C n).rank ∧
    ((obsMatrix A C).rank = n → ObservableIn A C n) :=
  LinearSystems.dt_observable_iff A C

/-- `l14:thm:dt` (part: fewer than `n` steps) "Observability in fewer than `n` steps is possible
only if `p > 1`." -/
theorem dt_observable_lt_imp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (hN : N < n) (h : ObservableIn A C N) :
    1 < p :=
  LinearSystems.dt_observable_lt_imp A C N hN h

/-- `l14:thm:dt` (part: reconstructibility) Reconstructible in `N` steps iff
`𝓝(𝒪_N) ⊆ 𝓝(Aᴺ)`. -/
theorem dt_reconstructible_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) :
    ReconstructibleIn A C N ↔
      LinearMap.ker (obsMatrixN A C N).mulVecLin ≤ LinearMap.ker (A ^ N).mulVecLin :=
  LinearSystems.dt_reconstructible_iff A C N

/-- `l14:ex:nilpotent` `A = [0, 1; 0, 0]`, `C = 0`: no sample carries information (every
initial state gives the same output), so nothing about `x(0)` can be determined (not observable
in any number of steps); `A² = 0`, so `x(2) = A²x(0) = 0` for every `x(0)`: reconstructible in
two steps; `𝓝(𝒪₂) = ℝ² = 𝓝(A²)`.
"for free, because the nilpotent `A` forgets the initial state on its own" is excluded (remark).
The invertible case is `invertible_obs_notions`. -/
theorem nilpotent_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := 0
    (∀ (x x' : Fin 2 → ℝ) (t : ℕ), C *ᵥ (A ^ t *ᵥ x) = C *ᵥ (A ^ t *ᵥ x')) ∧
    (∀ N : ℕ, ¬ ObservableIn A C N) ∧
    A ^ 2 = 0 ∧ (∀ x : Fin 2 → ℝ, A ^ 2 *ᵥ x = 0) ∧
    ReconstructibleIn A C 2 ∧
    LinearMap.ker (obsMatrixN A C 2).mulVecLin = ⊤ ∧
    LinearMap.ker (A ^ 2).mulVecLin = ⊤ := by
  intro A C
  have hA2 : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun x x' t => by simp [C], fun N h => ?_, hA2, fun x => by rw [hA2, zero_mulVec],
    fun x x' _ => by rw [hA2, zero_mulVec, zero_mulVec], ?_, ?_⟩
  · have := h ![1, 0] 0 fun t _ => by simp [C]
    simpa using congrFun this 0
  · refine eq_top_iff.2 fun x _ => ?_
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff]
    intro k _
    simp [C]
  · rw [hA2]
    ext x
    simp

/-- `l14:ex:nilpotent` (part: invertible `A`) "With an invertible `A`, `𝓝(Aᴺ) = {0}` and
reconstructibility in `N` steps requires `𝓝(𝒪_N) = {0}`, so the two notions coincide as in
continuous time." -/
theorem invertible_obs_notions (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsUnit A.det) (N : ℕ) :
    LinearMap.ker (A ^ N).mulVecLin = ⊥ ∧
    (ReconstructibleIn A C N → LinearMap.ker (obsMatrixN A C N).mulVecLin = ⊥) ∧
    (ReconstructibleIn A C N ↔ ObservableIn A C N) := by
  have hAN : IsUnit (A ^ N).det := by rw [det_pow]; exact hA.pow N
  have hker : LinearMap.ker (A ^ N).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hAN)
  refine ⟨hker, fun h => ?_, ⟨fun h x x' hx => ?_, fun h x x' hx => by rw [h x x' hx]⟩⟩
  · rw [← le_bot_iff, ← hker]
    exact (dt_reconstructible_iff A C N).1 h
  · exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hAN) (h x x' hx)

set_option linter.flexible false in
/-- `l14:ex:dtcart` (part: two and three samples) `A = [1, 1; 0, 1]`, `C = [1, 0]`. `N = 2`:
`𝒪₂ = [1, 0; 1, 1]` is invertible, `x(0)` is determined by two samples and the reconstruction
is exact, `x(0) = 𝒪₂⁻¹(y(0), y(1))ᵀ = [1, 0; -1, 1](y(0), y(1))ᵀ = (y(0), y(1) - y(0))ᵀ`.
`N = 3`: `𝒪₃ = [1, 0; 1, 1; 1, 2]` has full column rank; the least-squares reconstruction is
`x̂(0) = (𝒪₃ᵀ𝒪₃)⁻¹𝒪₃ᵀy` with `𝒪₃ᵀ𝒪₃ = [3, 3; 3, 5]`, `(𝒪₃ᵀ𝒪₃)⁻¹ = (1/6)[5, -3; -3, 3]`,
`𝒪₃⁺ = (1/6)[5, 2, -1; -3, 0, 3]`, so `q̂(0) = (5y(0) + 2y(1) - y(2))/6`,
`q̂'(0) = (y(2) - y(0))/2`.
"The velocity estimate is the average slope over two sampling periods rather than one, and the
position estimate weights the three samples so as to extrapolate a straight line back to
`t = 0`" is excluded (remark; the formulas are stated). The variance claims are
`dtcart_variance`, the limit claim `dtcart_limit`.
DECISION: `𝒪_N` for `p = 1` is reindexed `(k, 0) ↦ k`; "least-squares reconstruction" is:
`x̂` minimizes `‖y - 𝒪₃x‖₂²` (a dot product) over `x`. -/
theorem dtcart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let O₂ := (obsMatrixN A C 2).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id
    let O₃ := (obsMatrixN A C 3).submatrix (fun k : Fin 3 => (k, (0 : Fin 1))) id
    O₂ = !![1, 0; 1, 1] ∧ IsUnit O₂.det ∧ ObservableIn A C 2 ∧
    O₂⁻¹ = !![1, 0; -1, 1] ∧
    (∀ x₀ : Fin 2 → ℝ,
      x₀ = O₂⁻¹ *ᵥ ![(C *ᵥ x₀) 0, (C *ᵥ (A *ᵥ x₀)) 0]) ∧
    (∀ y₀ y₁ : ℝ, !![(1 : ℝ), 0; -1, 1] *ᵥ ![y₀, y₁] = ![y₀, y₁ - y₀]) ∧
    O₃ = !![1, 0; 1, 1; 1, 2] ∧ O₃.rank = 2 ∧
    O₃ᵀ * O₃ = !![3, 3; 3, 5] ∧
    (O₃ᵀ * O₃)⁻¹ = (1 / 6 : ℝ) • !![5, -3; -3, 3] ∧
    (O₃ᵀ * O₃)⁻¹ * O₃ᵀ = (1 / 6 : ℝ) • !![5, 2, -1; -3, 0, 3] ∧
    ∀ y : Fin 3 → ℝ,
      ((O₃ᵀ * O₃)⁻¹ *ᵥ (O₃ᵀ *ᵥ y)) 0 = (5 * y 0 + 2 * y 1 - y 2) / 6 ∧
      ((O₃ᵀ * O₃)⁻¹ *ᵥ (O₃ᵀ *ᵥ y)) 1 = (y 2 - y 0) / 2 ∧
      ∀ x : Fin 2 → ℝ,
        (y - O₃ *ᵥ ((O₃ᵀ * O₃)⁻¹ *ᵥ (O₃ᵀ *ᵥ y))) ⬝ᵥ (y - O₃ *ᵥ ((O₃ᵀ * O₃)⁻¹ *ᵥ (O₃ᵀ *ᵥ y))) ≤
          (y - O₃ *ᵥ x) ⬝ᵥ (y - O₃ *ᵥ x) := by
  intro A C O₂ O₃
  have hA2 : A ^ 2 = !![1, 2; 0, 1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
    norm_num
  have hO2 : O₂ = !![1, 0; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [O₂, obsMatrixN, A, C, Matrix.mul_apply]
  have hO3 : O₃ = !![1, 0; 1, 1; 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [O₃, obsMatrixN, hA2, A, C, Matrix.mul_apply]
  have hinv2 : O₂⁻¹ = !![1, 0; -1, 1] := by
    rw [hO2]; apply inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hG : O₃ᵀ * O₃ = !![3, 3; 3, 5] := by
    rw [hO3]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGinv : (O₃ᵀ * O₃)⁻¹ = (1 / 6 : ℝ) • !![5, -3; -3, 3] := by
    rw [hG]; apply inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hP : (O₃ᵀ * O₃)⁻¹ * O₃ᵀ = (1 / 6 : ℝ) • !![5, 2, -1; -3, 0, 3] := by
    rw [hGinv, hO3]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  refine ⟨hO2, by rw [hO2]; simp [det_fin_two_of], ?_, hinv2, fun x₀ => ?_,
    fun y₀ y₁ => ?_, hO3, ?_, hG, hGinv, hP, fun y => ?_⟩
  · rw [observableIn_iff_ker]
    intro x hx
    have h0 := congrFun hx (0, 0)
    have h1 := congrFun hx (1, 0)
    rw [obsMatrixN_mulVec_apply] at h0 h1
    simp [A, C, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · rw [hinv2]
    ext i; fin_cases i <;> simp [A, C, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · rw [hO3, rank_eq_iff_mulVec]
    intro x hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · have hxh : (O₃ᵀ * O₃)⁻¹ *ᵥ (O₃ᵀ *ᵥ y) =
        ![(5 * y 0 + 2 * y 1 - y 2) / 6, (y 2 - y 0) / 2] := by
      rw [mulVec_mulVec, hP]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    refine ⟨by rw [hxh]; simp, by rw [hxh]; simp, fun x => ?_⟩
    rw [hxh, hO3]
    simp [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [sq_nonneg ((5 * y 0 + 2 * y 1 - y 2) / 6 - x 0),
      sq_nonneg ((5 * y 0 + 2 * y 1 - y 2) / 6 + (y 2 - y 0) / 2 - x 0 - x 1),
      sq_nonneg ((5 * y 0 + 2 * y 1 - y 2) / 6 + 2 * ((y 2 - y 0) / 2) - x 0 - 2 * x 1)]

/-- `l14:ex:dtcart` (part: variances) "If each sample carries an independent error of variance
`σ²`, the variance of the velocity estimate drops from `2σ²` with two samples to `σ²/2` with
three, the factor of four that a longer record buys". "mirroring the factor of four in the
energy of Example `l13:ex:dtcart`" is excluded (remark).
DECISION: the samples are `y(t) = q + vt + eₜ` (the noiseless output `CAᵗx(0)` of
`x(0) = (q, v)`, plus an error), with `e₀, e₁, e₂` independent real random variables on a
probability space, square integrable, each of variance `σ²`; the velocity estimates are those
of `dtcart_example`, `y(1) - y(0)` and `(y(2) - y(0))/2`. -/
theorem dtcart_variance {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (q v σ : ℝ) (e : Fin 3 → Ω → ℝ) (he : ∀ i, MemLp (e i) 2) (hind : iIndepFun e)
    (hvar : ∀ i, variance (e i) volume = σ ^ 2) :
    let y : Fin 3 → Ω → ℝ := fun i ω => q + v * (i : ℕ) + e i ω
    variance (fun ω => y 1 ω - y 0 ω) volume = 2 * σ ^ 2 ∧
    variance (fun ω => (y 2 ω - y 0 ω) / 2) volume = σ ^ 2 / 2 ∧
    2 * σ ^ 2 = 4 * (σ ^ 2 / 2) := by
  intro y
  have hm : ∀ i, AEStronglyMeasurable (e i) volume := fun i => (he i).aestronglyMeasurable
  have h1 : (fun ω => y 1 ω - y 0 ω) = fun ω => (e 1 - e 0) ω + v := by
    funext ω; simp [y]; ring
  have h2 : (fun ω => (y 2 ω - y 0 ω) / 2) = fun ω => (1 / 2 : ℝ) * ((e 2 - e 0) ω + 2 * v) := by
    funext ω; simp [y]; ring
  refine ⟨?_, ?_, by ring⟩
  · rw [h1, variance_add_const ((hm 1).sub (hm 0)), variance_sub (he 1) (he 0),
      (hind.indepFun (show (1 : Fin 3) ≠ 0 by decide)).covariance_eq_zero (he 1) (he 0),
      hvar, hvar]
    ring
  · rw [h2, variance_const_mul, variance_add_const ((hm 2).sub (hm 0)),
      variance_sub (he 2) (he 0),
      (hind.indepFun (show (2 : Fin 3) ≠ 0 by decide)).covariance_eq_zero (he 2) (he 0),
      hvar, hvar]
    ring

set_option linter.flexible false in
/-- `l14:ex:dtcart` (part: the limit) "The pattern of Example `l14:ex:cartgramian`, where the
velocity entry of `W_o(0, T)⁻¹` is `12/T³`, is the limit of this computation as the number of
samples grows: the variance of the velocity estimate falls like the cube of the record length."
DECISION: "this computation" is the velocity entry of `(𝒪_Nᵀ𝒪_N)⁻¹` for the unit-period cart
with `N` samples (the velocity-estimate variance per unit `σ²`); "is the limit of" / "falls like
the cube of the record length" is: its ratio to the continuous-time entry `W_o(0, N)⁻¹₂₂ = 12/N³`
tends to `1`, equivalently `N³·(𝒪_Nᵀ𝒪_N)⁻¹₂₂ → 12`. (Ch. 13's `dtcart_zoh_limit` used a
Riemann scaling with `h = T/N` instead.) -/
theorem dtcart_limit :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let V : ℕ → ℝ := fun N => ((obsMatrixN A C N)ᵀ * obsMatrixN A C N)⁻¹ 1 1
    (∀ T : ℝ, 0 < T → (obsGramian !![0, 1; 0, 0] !![1, 0] T)⁻¹ 1 1 = 12 / T ^ 3) ∧
    Tendsto (fun N : ℕ => V N / (obsGramian !![0, 1; 0, 0] !![1, 0] N)⁻¹ 1 1) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => (N : ℝ) ^ 3 * V N) atTop (𝓝 12) := by
  intro A C V
  have h1 : ∀ T : ℝ, 0 < T → (obsGramian !![0, 1; 0, 0] !![1, 0] T)⁻¹ 1 1 = 12 / T ^ 3 := by
    intro T hT; rw [cart_obsGramian_inv hT]; simp
  have hApow : ∀ k : ℕ, A ^ k = !![1, (k : ℝ); 0, 1] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, add_comm]
  have hO : ∀ (N : ℕ) (q : Fin N × Fin 1) (j : Fin 2),
      obsMatrixN A C N q j = ![1, ((q.1 : ℕ) : ℝ)] j := by
    intro N q j
    fin_cases j <;> simp [obsMatrixN, hApow, C, Matrix.mul_apply]
  have hS1 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (k : ℝ) = N * (N - 1) / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hS2 : ∀ N : ℕ, ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 = N * (N - 1) * (2 * N - 1) / 6 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hG : ∀ N : ℕ, (obsMatrixN A C N)ᵀ * obsMatrixN A C N =
      !![(N : ℝ), N * (N - 1) / 2; N * (N - 1) / 2, N * (N - 1) * (2 * N - 1) / 6] := by
    intro N
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, hO, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Fin.sum_univ_eq_sum_range (fun k => ![(1 : ℝ), (k : ℝ)] i * ![(1 : ℝ), (k : ℝ)] j) N]
    fin_cases i <;> fin_cases j <;> simp [hS1, hS2, ← sq]
  have hV : ∀ N : ℕ, 2 ≤ N → V N = 12 / (N * ((N : ℝ) ^ 2 - 1)) := by
    intro N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hN1 : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    change ((obsMatrixN A C N)ᵀ * obsMatrixN A C N)⁻¹ 1 1 = _
    rw [hG, inv_def, adjugate_fin_two_of, det_fin_two_of, Ring.inverse_eq_inv',
      show (N : ℝ) * (N * (N - 1) * (2 * N - 1) / 6) - N * (N - 1) / 2 * (N * (N - 1) / 2) =
        N ^ 2 * (N ^ 2 - 1) / 12 by ring]
    simp
    field_simp
  have hlim : Tendsto (fun N : ℕ => 12 / (1 - ((N : ℝ)⁻¹) ^ 2)) atTop
      (𝓝 (12 / (1 - 0 ^ 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      ((tendsto_inv_atTop_nhds_zero_nat).pow 2)) (by norm_num)
  norm_num at hlim
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ 3 * V N) atTop (𝓝 12) := by
    refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hN1 : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    dsimp only
    rw [hV N hN]
    field_simp
  refine ⟨h1, ?_, h3⟩
  have h2 := h3.div_const 12
  rw [div_self (by norm_num)] at h2
  refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  dsimp only
  rw [h1 N hN']
  field_simp

/-! ### Duality -/

/-- `l14:thm:duality` (i) `𝒪(A, C)ᵀ = 𝒞(Aᵀ, Cᵀ)`; (ii) `W_o(0, T)` of `(A, C)` is the
controllability Gramian `W_c(0, T)` of `(Aᵀ, Cᵀ)`; (iii) `𝓝(𝒪(A, C)) = 𝓡(𝒞(Aᵀ, Cᵀ))^⊥`;
(iv) `(A, C)` is observable iff `(Aᵀ, Cᵀ)` is controllable.
DECISION: (ii) for every real `T`; (iv) horizon by horizon for every `T > 0` (it implies the
horizonless reading); `⊥` is with respect to the dot product. -/
theorem duality (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (obsMatrix A C)ᵀ = ctrbMatrix Aᵀ Cᵀ ∧
    (∀ T : ℝ, obsGramian A C T = gramian Aᵀ Cᵀ T) ∧
    (LinearMap.ker (obsMatrix A C).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ z ∈ LinearMap.range (ctrbMatrix Aᵀ Cᵀ).mulVecLin, z ⬝ᵥ x = 0} ∧
    ∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ ControllableOn Aᵀ Cᵀ T) :=
  LinearSystems.duality A C

/-- `l14:pro:adjointdual` With `L̃_r` the reachability operator of `(Aᵀ, Cᵀ)` (approved
`reachOp Aᵀ Cᵀ T`) and `𝒥` the time reversal `(𝒥v)(t) = v(T - t)`: `𝒥` is an isometry of
`𝒰_T` with `𝒥^* = 𝒥⁻¹ = 𝒥`, `𝒴_T ⊆ 𝒰_T`, and `𝒥` maps `𝒴_T` onto itself; `L̃_r^* = 𝒥𝓛_o`, i.e.
`(L̃_r^* z)(t) = Ce^{A(T-t)}z` is the adjoint of `L̃_r` (`⟨L̃_r v, z⟩ = ∫₀ᵀ vᵀ L̃_r^* z`);
consequently `𝓝(𝓛_o) = 𝓝(L̃_r^*) = 𝓡(L̃_r)^⊥`, and `𝓛_o` is
injective iff `L̃_r` is surjective.
DECISION: `𝒰_T` is `Admissible T` (approved); `𝒴_T` is `ContinuousOn · (Set.Icc 0 T)`;
`L̃_r^*` is the approved `reachAdj Aᵀ Cᵀ T`, and `L̃_r^* = 𝒥𝓛_o` is stated pointwise; `𝓝(L̃_r^*)`
is up to a.e. equality on `(0, T]` (approved convention); `𝓡(L̃_r)` is the image of `𝒰_T`.
DECISION: "isometry" is preservation of `∫₀ᵀ vᵀw`; "`𝒥^* = 𝒥`" is `⟨𝒥v, w⟩ = ⟨v, 𝒥w⟩`. -/
theorem adjoint_duality (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    let Jr : (ℝ → Fin p → ℝ) → ℝ → Fin p → ℝ := fun v t => v (T - t)
    (∀ v : ℝ → Fin p → ℝ, Admissible T v → Admissible T (Jr v)) ∧
    (∀ v w : ℝ → Fin p → ℝ, Admissible T v → Admissible T w →
      ∫ t in (0)..T, Jr v t ⬝ᵥ Jr w t = ∫ t in (0)..T, v t ⬝ᵥ w t) ∧
    (∀ v : ℝ → Fin p → ℝ, Jr (Jr v) = v) ∧
    (∀ v w : ℝ → Fin p → ℝ, Admissible T v → Admissible T w →
      ∫ t in (0)..T, Jr v t ⬝ᵥ w t = ∫ t in (0)..T, v t ⬝ᵥ Jr w t) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → Admissible T y) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn (Jr y) (Set.Icc 0 T)) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ∃ w : ℝ → Fin p → ℝ, ContinuousOn w (Set.Icc 0 T) ∧ Jr w = y) ∧
    (∀ v : ℝ → Fin p → ℝ, Admissible T v → ∀ z : Fin n → ℝ,
      reachOp Aᵀ Cᵀ T v ⬝ᵥ z = ∫ t in (0)..T, v t ⬝ᵥ reachAdj Aᵀ Cᵀ T z t) ∧
    (∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = Jr (obsOp A C z) t) ∧
    (∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = C *ᵥ (expm A (T - t) *ᵥ z)) ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {z | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} ∧
    {z : Fin n → ℝ | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} =
      {z | ∀ x ∈ {x : Fin n → ℝ | ∃ v, Admissible T v ∧ reachOp Aᵀ Cᵀ T v = x}, x ⬝ᵥ z = 0} ∧
    ((∀ x : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0) → x = 0) ↔
      {x : Fin n → ℝ | ∃ v, Admissible T v ∧ reachOp Aᵀ Cᵀ T v = x} = Set.univ) :=
  LinearSystems.adjoint_duality A C T hT

/-- `l14:ex:duality` (part: a) The cart with position sensor and its dual pair
`Aᵀ = [0, 0; 1, 0]`, `Cᵀ = (1, 0)ᵀ`, the system `ξ̇₁ = v`, `ξ̇₂ = ξ₁`; `𝒞(Aᵀ, Cᵀ) = I`, the
transpose of `𝒪(A, C)`; `e^{Aᵀt}Cᵀ = (1, t)ᵀ` and `W_c(0, T)` of the dual pair is
`[T, T²/2; T²/2, T³/3]`, the observability Gramian of `l14:ex:cartgramian`; the original cart
with `B = (0, 1)ᵀ` has `W_c(0, T) = [T³/3, T²/2; T²/2, T]`; the two Gramians are related by the
permutation `P` exchanging the coordinates, the similarity with `P⁻¹AᵀP = A`, `P⁻¹Cᵀ = B`.
"a cart in which the input drives the first state and the second integrates it" is excluded
(remark; the equations are stated).
DECISION: "related by the permutation" is `W_c(A, B) = P W_c(Aᵀ, Cᵀ) P` with `P = P⁻¹`. -/
theorem duality_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    Aᵀ = !![0, 0; 1, 0] ∧ Cᵀ = !![1; 0] ∧
    (∀ (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ), Aᵀ *ᵥ ξ + Cᵀ *ᵥ v = ![v 0, ξ 0]) ∧
    (ctrbMatrix Aᵀ Cᵀ).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = 1 ∧
    ctrbMatrix Aᵀ Cᵀ = (obsMatrix A C)ᵀ ∧
    (∀ t : ℝ, expm Aᵀ t * Cᵀ = !![1; t]) ∧
    (∀ T : ℝ, 0 < T →
      gramian Aᵀ Cᵀ T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] ∧
      gramian Aᵀ Cᵀ T = obsGramian A C T ∧
      gramian A B T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] ∧
      gramian A B T = P * gramian Aᵀ Cᵀ T * P) ∧
    P⁻¹ = P ∧ P⁻¹ * Aᵀ * P = A ∧ P⁻¹ * Cᵀ = B := by
  intro A C B P
  have hPP : P * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hPinv : P⁻¹ = P := inv_eq_left_inv hPP
  have hWo : ∀ T, obsGramian A C T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] := cart_obsGramian
  have hWc : ∀ T, gramian A B T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := cart_gramian
  have hEt : ∀ t : ℝ, expm Aᵀ t = !![1, 0; t, 1] := fun t => by
    rw [← expm_transpose]
    have : expm A t = !![1, t; 0, 1] := expm_cart t
    rw [this]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨?_, ?_, fun ξ v => ?_, ?_, (obsMatrix_transpose A C).symm, fun t => ?_,
    fun T _ => ⟨?_, (obsGramian_eq_gramian A C T).symm, hWc T, ?_⟩, hPinv, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i; fin_cases i <;> simp [A, C, mulVec, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ctrbMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hEt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← obsGramian_eq_gramian, hWo]
  · rw [← obsGramian_eq_gramian, hWo, hWc]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hPinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, A, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  · rw [hPinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, B, C, Matrix.mul_apply, Fin.sum_univ_two]

/-- `l14:ex:duality` (part: b) The observable canonical form (`ocfA`, `ocfC`) and the
controllable canonical form (`ccfA`, `ccfB`) with `β₀ = 1`: `A_o = PA_cᵀP`,
`C_o = (PB_c)ᵀ`, with `P` the antidiagonal permutation, `Peᵢ = e_{n+1-i}`, `P⁻¹ = Pᵀ = P`; hence
`𝒪(A_o, C_o)ᵀ = 𝒞(A_oᵀ, C_oᵀ) = 𝒞(PA_cP, PB_c) = P𝒞(A_c, B_c)`.
"the observability of the observable canonical form is the controllability of the controllable
canonical form, read through a permutation" is excluded (remark). The case `n = 2` is
`duality_example_b_two`. -/
theorem duality_example_b (α : Fin n → ℝ) :
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j = Fin.rev i then 1 else 0
    (∀ i : Fin n, P *ᵥ Pi.single i 1 = Pi.single (Fin.rev i) 1) ∧
    P⁻¹ = Pᵀ ∧ Pᵀ = P ∧
    ocfA α = P * (ccfA α)ᵀ * P ∧
    ocfC = (P * ccfB 1)ᵀ ∧
    (obsMatrix (ocfA α) ocfC)ᵀ = ctrbMatrix (ocfA α)ᵀ ocfCᵀ ∧
    ctrbMatrix (ocfA α)ᵀ ocfCᵀ = ctrbMatrix (P * ccfA α * P) (P * ccfB 1) ∧
    ctrbMatrix (P * ccfA α * P) (P * ccfB 1) = P * ctrbMatrix (ccfA α) (ccfB 1) := by
  intro P
  have hPP : P * P = 1 := revMat_mul_self
  have hPt : Pᵀ = P := revMat_transpose
  have hPinv : P⁻¹ = P := inv_eq_left_inv hPP
  have hPdet : IsUnit P.det := by
    have := congrArg det hPP
    rw [det_mul, det_one] at this
    exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at this
  have hA : ocfA α = P * (ccfA α)ᵀ * P := ocfA_eq_rev α
  have hC : (ocfC : Matrix (Fin 1) (Fin n) ℝ) = (P * ccfB 1)ᵀ := ocfC_eq_rev
  refine ⟨fun i => ?_, by rw [hPinv, hPt], hPt, hA, hC, obsMatrix_transpose _ _, ?_, ?_⟩
  · ext j
    have h : (j = Fin.rev i) ↔ (i = Fin.rev j) := by
      rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev, Fin.val_rev]
      omega
    simp [P, mulVec, dotProduct, Pi.single_apply, h]
  · rw [hA, hC]
    simp only [transpose_mul, transpose_transpose, hPt, Matrix.mul_assoc]
  · have := ctrbMatrix_similarity (ccfA α) (ccfB 1) P hPdet
    rwa [hPinv] at this

/-- `l14:ex:duality` (part: b, `n = 2`) `A_c = [0, 1; -α₀, -α₁]`, `A_cᵀ = [0, -α₀; 1, -α₁]`,
`PA_cᵀP = [-α₁, 1; -α₀, 0] = A_o`, `PB_c = Pe₂ = e₁` and `C_o = e₁ᵀ`. -/
theorem duality_example_b_two (α₀ α₁ : ℝ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    ccfA ![α₀, α₁] = !![0, 1; -α₀, -α₁] ∧
    (ccfA ![α₀, α₁])ᵀ = !![0, -α₀; 1, -α₁] ∧
    P * (ccfA ![α₀, α₁])ᵀ * P = !![-α₁, 1; -α₀, 0] ∧
    ocfA ![α₀, α₁] = !![-α₁, 1; -α₀, 0] ∧
    P * (ccfB 1 : Matrix (Fin 2) (Fin 1) ℝ) = !![1; 0] ∧
    (ccfB 1 : Matrix (Fin 2) (Fin 1) ℝ) = !![0; 1] ∧
    (ocfC : Matrix (Fin 1) (Fin 2) ℝ) = !![1, 0] := by
  intro P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P, ccfA, ccfB, ocfA, ocfC, Matrix.mul_apply, Fin.sum_univ_two, Fin.rev, vecMul,
      dotProduct, transpose_apply]

/-!
## Time-varying systems (§14.8)

The general results call their library
copies (`Structure/Observability`).
-/

/-- `l14:def:ltv` Observability on `[t₀, t₁]` of `ẋ = A(t)x`, `y = C(t)x`, unfolded: `x(t₀)` is
uniquely determined by the output `y(t) = C(t)Φ(t, t₀)x(t₀)`, `t₀ ≤ t ≤ t₁`: two initial states
whose outputs agree there, except at finitely many instants, are equal.
DECISION: the definition is `LTVObservableOn`; outputs differing at finitely many
instants are identified (the book's convention after l14:def:ltv); the piecewise continuity of
`A(·)`, `C(·)` is a hypothesis of the theorems that use it. -/
theorem ltvObservableOn_iff_formula (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (t₀ t₁ : ℝ) :
    LTVObservableOn A C t₀ t₁ ↔
      ∀ x x' : Fin n → ℝ,
        (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
          C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) → x = x' :=
  LinearSystems.ltvObservableOn_iff_formula A C t₀ t₁

/-- `l14:thm:ltv` (part: Gramian test) `ẋ = A(t)x`, `y = C(t)x` is observable on `[t₀, t₁]` iff
`W_o(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀC(t)Φ(t, t₀) dt` is invertible.
DECISION: `A(·)`, `C(·)` piecewise continuous on `[t₀, t₁]` (l14:def:ltv), `t₀ < t₁`;
invertible = `IsUnit det`. -/
theorem ltvObservableOn_iff_ltvObsGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) :
    LTVObservableOn A C t₀ t₁ ↔ IsUnit (ltvObsGramian A C t₀ t₁).det :=
  LinearSystems.ltvObservableOn_iff_ltvObsGramian A C ht hA hC

/-- `l14:thm:ltv` (part: reconstruction) If the system is observable on `[t₀, t₁]`, then
`x̂ = W_o(t₀, t₁)⁻¹ ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀy(t) dt` recovers `x(t₀)` from the output
`y(t) = C(t)Φ(t, t₀)x(t₀)`, and for any record `y` (not necessarily produced by the system) it is
the least-squares reconstruction: the unique minimizer over `x` of
`∫_{t₀}^{t₁} ‖y(t) - C(t)Φ(t, t₀)x‖₂² dt`.
DECISION: records are piecewise continuous on `[t₀, t₁]` (as the outputs are); `‖·‖₂²` is a dot
product; "unique minimizer" as in `lsq_reconstruct` (l14:thm:reconstruct): `J(x̂) ≤ J(x)` for every
`x`, and `J(x) = J(x̂)` only for `x = x̂`. -/
theorem ltv_reconstruct (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) (ho : LTVObservableOn A C t₀ t₁) :
    let xh : (ℝ → Fin p → ℝ) → Fin n → ℝ := fun y =>
      (ltvObsGramian A C t₀ t₁)⁻¹ *ᵥ ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)
    (∀ x₀ : Fin n → ℝ, xh (fun t => C t *ᵥ (stm A t t₀ *ᵥ x₀)) = x₀) ∧
    ∀ y : ℝ → Fin p → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) y →
      let J : (Fin n → ℝ) → ℝ := fun x =>
        ∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))
      (∀ x : Fin n → ℝ, J (xh y) ≤ J x) ∧ ∀ x : Fin n → ℝ, J x = J (xh y) → x = xh y :=
  LinearSystems.ltv_reconstruct A C ht hA hC ho

/-- `l14:thm:ltv` (part: state at other times) For a solution of `ẋ = A(t)x` on `[t₀, t₁]`, the
state at any `t₁' ∈ [t₀, t₁]` is `Φ(t₁', t₀)x(t₀)`.
DECISION: `A(·)` piecewise continuous on `[t₀, t₁]`, `t₀ < t₁`; solution in the sense of
`IsLTVSolutionOn` (Ch. 8). -/
theorem ltv_state_eq_stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) (x : ℝ → Fin n → ℝ)
    (hx : IsLTVSolutionOn (Set.Icc t₀ t₁) A x) :
    ∀ t₁' ∈ Set.Icc t₀ t₁, x t₁' = stm A t₁' t₀ *ᵥ x t₀ :=
  LinearSystems.ltv_state_eq_stm A ht hA x hx

/-- `l14:thm:ltv` (part: reconstructibility) Observability on `[t₀, t₁]` is equivalent to
reconstructibility of `x(t₁)`: the output on `[t₀, t₁]` determines `x(t₁) = Φ(t₁, t₀)x(t₀)`.
DECISION: reconstructibility of `x(t₁)` is stated like `LTVObservableOn` with the final state
`Φ(t₁, t₀)x(t₀)` in place of `x(t₀)` (outputs identified up to finitely many instants). -/
theorem ltvObservableOn_iff_reconstructible (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) :
    LTVObservableOn A C t₀ t₁ ↔
      ∀ x x' : Fin n → ℝ,
        (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
          C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) →
        stm A t₁ t₀ *ᵥ x = stm A t₁ t₀ *ᵥ x' :=
  LinearSystems.ltvObservableOn_iff_reconstructible A C ht hA hC

/-- `l14:ex:ltvrescue` `A(t) = 0`, `C(t) = [1 t]`. Every frozen pair `(0, C(t̄))` is unobservable
(on every `[0, T]`, `T > 0`): the initial states orthogonal to `C(t̄)ᵀ` are invisible. Yet
`Φ(t, t₀) = I`, `W_o(t₀, t₁) = [t₁ - t₀, (t₁² - t₀²)/2; (t₁² - t₀²)/2, (t₁³ - t₀³)/3]`,
`det W_o(t₀, t₁) = (t₁ - t₀)⁴/12 > 0` for `t₁ > t₀`, and the system is observable on every
interval. On `[0, T]` this is the Gramian of the cart with a position sensor (l14:ex:cartgramian),
whose output `q(0) + q̇(0)t` is `x₁ + tx₂` for `x = (q(0), q̇(0))`.
DECISION: frozen unobservability is `¬ ObservableOn 0 C(t̄) T` for every `T > 0`; "invisible" is a
zero output `C(t̄)e^{0·t}x = 0` for all `t`; "every interval" is every `[t₀, t₁]` with
`t₀ < t₁`. -/
theorem ltvrescue_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let C : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t => !![1, t]
    (∀ tb T : ℝ, 0 < T → ¬ ObservableOn (0 : Matrix (Fin 2) (Fin 2) ℝ) (C tb) T) ∧
    (∀ (tb : ℝ) (x : Fin 2 → ℝ), (fun j => C tb 0 j) ⬝ᵥ x = 0 →
      ∀ t : ℝ, C tb *ᵥ (expm (0 : Matrix (Fin 2) (Fin 2) ℝ) t *ᵥ x) = 0) ∧
    (∀ t t₀ : ℝ, stm A t t₀ = 1) ∧
    (∀ t₀ t₁ : ℝ, ltvObsGramian A C t₀ t₁ =
      !![t₁ - t₀, (t₁ ^ 2 - t₀ ^ 2) / 2; (t₁ ^ 2 - t₀ ^ 2) / 2, (t₁ ^ 3 - t₀ ^ 3) / 3]) ∧
    (∀ t₀ t₁ : ℝ, (ltvObsGramian A C t₀ t₁).det = (t₁ - t₀) ^ 4 / 12) ∧
    (∀ t₀ t₁ : ℝ, t₀ < t₁ → 0 < (ltvObsGramian A C t₀ t₁).det) ∧
    (∀ t₀ t₁ : ℝ, t₀ < t₁ → LTVObservableOn A C t₀ t₁) ∧
    (∀ T : ℝ, ltvObsGramian A C 0 T = obsGramian !![0, 1; 0, 0] !![1, 0] T) ∧
    ∀ (x : Fin 2 → ℝ) (t : ℝ), !![1, 0] *ᵥ (expm !![0, 1; 0, 0] t *ᵥ x) = C t *ᵥ x := by
  intro A C
  have hstm : ∀ t τ : ℝ, stm A t τ = 1 := fun t τ => stm_const_zero t τ
  have hCc : Continuous C := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i
    fin_cases j <;> first | exact continuous_const | exact continuous_id
  have hexp : ∀ s, expm (0 : Matrix (Fin 2) (Fin 2) ℝ) s = 1 := fun s => by simp [expm]
  have hinv : ∀ (tb : ℝ) (x : Fin 2 → ℝ), (fun j => C tb 0 j) ⬝ᵥ x = 0 →
      ∀ t : ℝ, C tb *ᵥ (expm (0 : Matrix (Fin 2) (Fin 2) ℝ) t *ᵥ x) = 0 := by
    intro tb x hx t
    rw [hexp, one_mulVec]
    ext i
    fin_cases i
    simpa [mulVec, dotProduct] using hx
  have hG : ∀ t₀ t₁ : ℝ, ltvObsGramian A C t₀ t₁ =
      !![t₁ - t₀, (t₁ ^ 2 - t₀ ^ 2) / 2; (t₁ ^ 2 - t₀ ^ 2) / 2, (t₁ ^ 3 - t₀ ^ 3) / 3] := by
    intro t₀ t₁
    have hint : ∀ t : ℝ, (stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀ = !![1, t; t, t ^ 2] := by
      intro t; rw [hstm]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ltvObsGramian, hint, integral_pow]
    ring
  have hdet : ∀ t₀ t₁ : ℝ, (ltvObsGramian A C t₀ t₁).det = (t₁ - t₀) ^ 4 / 12 := by
    intro t₀ t₁; rw [hG, det_fin_two_of]; ring
  have hpos : ∀ t₀ t₁ : ℝ, t₀ < t₁ → 0 < (ltvObsGramian A C t₀ t₁).det := by
    intro t₀ t₁ h; rw [hdet]; have : 0 < t₁ - t₀ := sub_pos.2 h; positivity
  refine ⟨fun tb T _ ho => ?_, hinv, hstm, hG, hdet, hpos, fun t₀ t₁ h => ?_, fun T => ?_,
    fun x t => ?_⟩
  · have h := ho ![-tb, 1] 0 fun t _ => by
      rw [hinv tb ![-tb, 1] (by simp [C, dotProduct, Fin.sum_univ_two]) t, mulVec_zero,
        mulVec_zero]
    have := congrFun h 1
    simp at this
  · rw [ltvObservableOn_iff_ltvObsGramian A C h
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      (isPiecewiseContinuousOn_of_continuousOn hCc.continuousOn)]
    exact isUnit_iff_ne_zero.2 (hpos t₀ t₁ h).ne'
  · rw [hG, cart_obsGramian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [expm_cart]
    ext i
    fin_cases i
    simp [C, mulVec, dotProduct, Fin.sum_univ_two]

/-- `l14:ex:ltvinterval` `A(t) = 0`, `C(t) = e₁ᵀ` for `t < 1` and `C(t) = e₂ᵀ` for `t ≥ 1`:
`W_o(0, 1) = diag(1, 0)`, not observable on `[0, 1]`; `W_o(0, 2) = diag(1, 1)`, observable on
`[0, 2]`; `W_o(1, 2) = diag(0, 1)`, not observable on `[1, 2]`.
DECISION: the book defines `C` for `t ≥ 0`; for `t < 0` it is `e₁ᵀ` (it plays no role). -/
theorem ltvinterval_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let C : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t => if t < 1 then !![1, 0] else !![0, 1]
    ltvObsGramian A C 0 1 = Matrix.diagonal ![1, 0] ∧ ¬ LTVObservableOn A C 0 1 ∧
    ltvObsGramian A C 0 2 = Matrix.diagonal ![1, 1] ∧ LTVObservableOn A C 0 2 ∧
    ltvObsGramian A C 1 2 = Matrix.diagonal ![0, 1] ∧ ¬ LTVObservableOn A C 1 2 := by
  intro A C
  have hC : ∀ I, IsPiecewiseContinuousOn I C := fun I => isPiecewiseContinuousOn_ite_lt I 1 _ _
  have hA : ∀ I, IsPiecewiseContinuousOn I A := fun I =>
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hint : ∀ t₀ t : ℝ, (stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀ =
      if t < 1 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1] := by
    intro t₀ t
    rw [stm_const_zero]
    split_ifs <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [C, *, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  have J01 : ∀ c d : ℝ, (∫ τ in (0 : ℝ)..1, if τ < 1 then c else d) = c := by
    intro c d
    have h1 : ∀ᵐ τ ∂volume, τ ∉ ({1} : Set ℝ) :=
      (measure_eq_zero_iff_ae_notMem).1 (Real.volume_singleton)
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c) ?_]
    · simp
    filter_upwards [h1] with τ hτ hτI
    rw [Set.uIoc_of_le zero_le_one] at hτI
    exact ite_eq_left (lt_of_le_of_ne hτI.2 hτ)
  have J12 : ∀ c d : ℝ, (∫ τ in (1 : ℝ)..2, if τ < 1 then c else d) = d := by
    intro c d
    rw [intervalIntegral.integral_congr (g := fun _ => d) fun τ hτ => ?_]
    · norm_num
    rw [Set.uIcc_of_le one_le_two] at hτ
    exact ite_eq_right (not_lt.2 hτ.1)
  have J02 : ∀ c d : ℝ, (∫ τ in (0 : ℝ)..2, if τ < 1 then c else d) = c + d := by
    intro c d
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun τ : ℝ => if τ < 1 then c else d) volume a b :=
      fun a b => (isPiecewiseContinuousOn_ite_lt Set.univ 1 c d).intervalIntegrable
        (Set.subset_univ _)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2), J01, J12]
  have hG : ∀ a b : ℝ, ltvObsGramian A C a b = Matrix.of fun i j =>
      ∫ τ in a..b, if τ < 1 then Matrix.diagonal ![(1 : ℝ), 0] i j
        else Matrix.diagonal ![(0 : ℝ), 1] i j := by
    intro a b
    ext i j
    simp only [ltvObsGramian, Matrix.of_apply, hint]
    congr 1; funext τ; split_ifs <;> rfl
  have g01 : ltvObsGramian A C 0 1 = Matrix.diagonal ![1, 0] := by
    rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp [J01]
  have g02 : ltvObsGramian A C 0 2 = Matrix.diagonal ![1, 1] := by
    rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp [J02]
  have g12 : ltvObsGramian A C 1 2 = Matrix.diagonal ![0, 1] := by
    rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp [J12]
  refine ⟨g01, ?_, g02, ?_, g12, ?_⟩
  · rw [ltvObservableOn_iff_ltvObsGramian A C zero_lt_one (hA _) (hC _), g01]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · rw [ltvObservableOn_iff_ltvObsGramian A C zero_lt_two (hA _) (hC _), g02]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · rw [ltvObservableOn_iff_ltvObsGramian A C one_lt_two (hA _) (hC _), g12]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]

end LinearSystemsBook.Ch14

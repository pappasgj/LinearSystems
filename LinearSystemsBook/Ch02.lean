/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems
import LinearSystemsBook.Ch01

/-!
# Chapter 2 (Introduction to Linear Maps)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label.

Conventions (approved for Ch. 1): a vector space is `[AddCommGroup X] [Module ℝ X]`, a subspace
given as a set is the carrier of a `Submodule`, a basis is an independent spanning family
`Fin k → X`, dimension is `(Module.rank ℝ X).toENat` (in `ℕ∞`), a norm is a function satisfying
`IsNorm`, the norms on `ℝⁿ` are written out (`∑ |xᵢ|`, `√(x ⬝ x)`, `⨆ |xᵢ|`), polynomials are
`ℝ[X]` and `C([0,1])` is `C(Set.Icc 0 1, ℝ)` with integrals of the extension `Set.IccExtend`.

Conventions added here (DICTIONARY.md):
- a linear map `𝒜 : X → Y` is a bundled `L : X →ₗ[ℝ] Y`; where linearity itself is the claim,
  a function `f : X → Y` with `IsLinearMap ℝ f`;
- `𝒩(𝒜)`, `ℛ(𝒜)` are `LinearMap.ker L`, `LinearMap.range L`; `rank`, `nullity` of a map are the
  dimensions (`toENat`) of these; for a matrix, `rank` is `Matrix.rank` and `𝒩(A)`, `ℛ(A)` are
  those of `A.mulVecLin`;
- injective / surjective / bijective are `Function.Injective` / `Surjective` / `Bijective`;
- "the vector with coordinates `α` in the basis `x`" is `∑ j, α j • x j`; "`A` represents `L`
  in the bases `x`, `y`" is `∀ j, L (x j) = ∑ i, A i j • y i` (the `j`-th column of `A` holds the
  coordinates of `L (x j)`);
- the polynomials of degree `≤ n` are the submodule `Polynomial.degreeLE ℝ n` (carrier
  `{p | p.degree ≤ n}`); differentiation is `Polynomial.derivative`;
- the induced operator norm is `inducedOpNorm NX NY f : ℝ≥0∞`; "bounded" is
  `IsBounded NX NY f := inducedOpNorm NX NY f < ⊤`.

Standing assumption `l02:standing:916` (the discrete-time system `x(t+1) = Ax(t) + Bu(t)` with a
known `x(0)`) is in scope from §2.6 on. It is used by `l02:ex:control` and `l02:ex:observ`
(`dtState`, `obsMatrixN`); in `l02:def:opnorm`–`l02:ex:opnorm` the letters `A`, `B` denote
linear maps and matrices of their own, not the system matrices.

Definitions added here: `inducedOpNorm` and `IsBounded`, in the library
module `LinearSystems/Foundations/OperatorNorm.lean`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix Polynomial ENNReal

namespace LinearSystemsBook.Ch02

open LinearSystems LinearSystemsBook.Ch01

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Linear maps -/

/-- `l02:def:linear` A map `f : X → Y` is linear iff it is additive (L1) and homogeneous (L2);
Mathlib's `IsLinearMap ℝ f` is exactly this, and a linear map is the same as a bundled
`X →ₗ[ℝ] Y` with underlying function `f`.
DECISION: later statements write a linear map as a bundled `L : X →ₗ[ℝ] Y`, and use a function
with `IsLinearMap ℝ f` only where linearity is what is claimed. -/
theorem isLinearMap_iff_additive_homogeneous {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X → Y) :
    (IsLinearMap ℝ f ↔ (∀ x y : X, f (x + y) = f x + f y) ∧ ∀ (α : ℝ) (x : X), f (α • x) = α • f x)
      ∧ (IsLinearMap ℝ f ↔ ∃ L : X →ₗ[ℝ] Y, ⇑L = f) :=
  LinearSystems.isLinearMap_iff_additive_homogeneous f

/-- `l02:pro:superposition` (part: characterization) `f` is linear iff
`f(α₁x + α₂y) = α₁f(x) + α₂f(y)` for all `x, y` and all real `α₁, α₂`. -/
theorem isLinearMap_iff_superposition {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (f : X → Y) :
    IsLinearMap ℝ f ↔
      ∀ (x y : X) (α₁ α₂ : ℝ), f (α₁ • x + α₂ • y) = α₁ • f x + α₂ • f y :=
  LinearSystems.isLinearMap_iff_superposition f

/-- `l02:pro:superposition` (part: finite sums) A linear map commutes with every finite linear
combination: `f(∑ᵢ αᵢxᵢ) = ∑ᵢ αᵢf(xᵢ)`. -/
theorem superposition_sum {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : X → Y) (hf : IsLinearMap ℝ f) (k : ℕ) (x : Fin k → X)
    (α : Fin k → ℝ) :
    f (∑ i, α i • x i) = ∑ i, α i • f (x i) :=
  LinearSystems.superposition_sum f hf k x α

/-- `l02:ex:matrix` For `A ∈ ℝ^{m×n}`, `x ↦ Ax` satisfies `A(x + y) = Ax + Ay` and
`A(αx) = αAx`, so it is linear; the identity matrix gives the identity map and the zero matrix the
zero map. -/
theorem matrix_isLinearMap_example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x y : Fin n → ℝ, A *ᵥ (x + y) = A *ᵥ x + A *ᵥ y) ∧
    (∀ (α : ℝ) (x : Fin n → ℝ), A *ᵥ (α • x) = α • (A *ᵥ x)) ∧
    IsLinearMap ℝ (fun x : Fin n → ℝ => A *ᵥ x) ∧
    (∀ x : Fin n → ℝ, (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x) ∧
    ∀ x : Fin n → ℝ, (0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ x = 0 :=
  ⟨fun x y => mulVec_add A x y, fun α x => mulVec_smul A α x, A.mulVecLin.isLinear,
    fun x => one_mulVec x, fun x => zero_mulVec x⟩

/-- `l02:ex:affine` `𝒜(x) = x + 5` on `ℝ` is not linear: `𝒜(0) = 5 ≠ 0`, and
`𝒜(1 + 1) = 7` while `𝒜(1) + 𝒜(1) = 12`; more generally `x ↦ Ax + b` on `ℝⁿ` is linear iff
`b = 0`.
DECISION: "on `ℝⁿ`" is read as `A ∈ ℝ^{n×n}`, `b ∈ ℝⁿ`. -/
theorem affine_not_linear_example :
    let f : ℝ → ℝ := fun x => x + 5
    ¬IsLinearMap ℝ f ∧ f 0 = 5 ∧ f 0 ≠ 0 ∧ f (1 + 1) = 7 ∧ f 1 + f 1 = 12 ∧
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
      IsLinearMap ℝ (fun x : Fin n → ℝ => A *ᵥ x + b) ↔ b = 0 := by
  intro f
  refine ⟨fun h => ?_, by norm_num [f], by norm_num [f], by norm_num [f], by norm_num [f],
    fun n A b => ⟨fun h => ?_, fun hb => ?_⟩⟩
  · have := h.map_zero
    norm_num [f] at this
  · simpa using h.map_zero
  · subst hb
    exact ⟨fun x y => by simp [mulVec_add], fun c x => by simp [mulVec_smul]⟩

/-- Helper (no book label, l02:ex:integral): the extension `Set.IccExtend` of a continuous function
on `[0, 1]` is continuous. -/
lemma ch02c_continuous_ext (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (Set.IccExtend (zero_le_one' ℝ) f) :=
  f.continuous.Icc_extend'

/-- Helper (no book label, l02:ex:integral): `f ↦ ∫₀¹ f` on `C([0, 1])` is linear. -/
lemma ch02c_integral_isLinear :
    IsLinearMap ℝ (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ) f t) := by
  constructor
  · intro f g
    have : Set.IccExtend (zero_le_one' ℝ) ⇑(f + g) =
        fun t => Set.IccExtend (zero_le_one' ℝ) f t + Set.IccExtend (zero_le_one' ℝ) g t := by
      ext t; simp [Set.IccExtend_apply]
    rw [this, intervalIntegral.integral_add ((ch02c_continuous_ext f).intervalIntegrable _ _)
      ((ch02c_continuous_ext g).intervalIntegrable _ _)]
  · intro c f
    have : Set.IccExtend (zero_le_one' ℝ) ⇑(c • f) =
        fun t => c * Set.IccExtend (zero_le_one' ℝ) f t := by
      ext t; simp [Set.IccExtend_apply]
    rw [this, intervalIntegral.integral_const_mul, smul_eq_mul]

/-- Helper (no book label, l02:ex:integral): `∫₀¹` of the extension of `f` only depends on the
values of `f` on `[0, 1]`. -/
lemma ch02c_integral_ext_eq (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ)
    (h : ∀ t : Set.Icc (0 : ℝ) 1, f t = g t) :
    ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ) f t = ∫ t in (0 : ℝ)..1, g t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [Set.IccExtend_of_mem _ _ ht]
  exact h _

/-- `l02:ex:integral` On `X = C([0, 1], ℝ)`, `𝒜(f) = ∫₀¹ f(t) dt` satisfies superposition, so it is
a linear functional; for `f(t) = t`, `g(t) = t²`:
`𝒜(2f + 3g) = ∫₀¹ (2t + 3t²) dt = 1 + 1 = 2 = 2 · ½ + 3 · ⅓ = 2𝒜(f) + 3𝒜(g)`; and evaluation at
a point `t₀ ∈ [0, 1]` is another linear functional.
DECISION: as in Ch. 1 (`l01:ex:ipfun`), `C([0,1], ℝ)` is `C(Set.Icc 0 1, ℝ)` and the integral is
that of the extension `Set.IccExtend`. -/
theorem integral_functional_example :
    let ext : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun f => Set.IccExtend (zero_le_one' ℝ) f
    let 𝒜 : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun f => (∫ t in (0 : ℝ)..1, ext f t)
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ) ^ 2, continuous_subtype_val.pow 2⟩
    (∀ (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) (α₁ α₂ : ℝ),
      𝒜 (α₁ • f + α₂ • g) = α₁ * 𝒜 f + α₂ * 𝒜 g) ∧
    IsLinearMap ℝ 𝒜 ∧
    𝒜 ((2 : ℝ) • f + (3 : ℝ) • g) = (∫ t in (0 : ℝ)..1, (2 * t + 3 * t ^ 2)) ∧
    (∫ t in (0 : ℝ)..1, (2 * t + 3 * t ^ 2)) = 1 + 1 ∧
    𝒜 f = 1 / 2 ∧ 𝒜 g = 1 / 3 ∧ (2 : ℝ) = 2 * (1 / 2) + 3 * (1 / 3) ∧
    𝒜 ((2 : ℝ) • f + (3 : ℝ) • g) = 2 * 𝒜 f + 3 * 𝒜 g ∧
    ∀ t₀ : Set.Icc (0 : ℝ) 1, IsLinearMap ℝ (fun h : C(Set.Icc (0 : ℝ) 1, ℝ) => h t₀) := by
  intro ext 𝒜 f g
  have hlin : IsLinearMap ℝ 𝒜 := ch02c_integral_isLinear
  have hsup : ∀ (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) (α₁ α₂ : ℝ),
      𝒜 (α₁ • f + α₂ • g) = α₁ * 𝒜 f + α₂ * 𝒜 g := by
    intro f g α₁ α₂
    rw [hlin.map_add, hlin.map_smul, hlin.map_smul, smul_eq_mul, smul_eq_mul]
  have hf : 𝒜 f = 1 / 2 := by
    change ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ) f t = _
    rw [ch02c_integral_ext_eq f (fun t => t) (fun _ => rfl), integral_id]
    norm_num
  have hg : 𝒜 g = 1 / 3 := by
    change ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ) g t = _
    rw [ch02c_integral_ext_eq g (fun t => t ^ 2) (fun _ => rfl), integral_pow]
    norm_num
  have h23 : 𝒜 ((2 : ℝ) • f + (3 : ℝ) • g) = ∫ t in (0 : ℝ)..1, (2 * t + 3 * t ^ 2) :=
    ch02c_integral_ext_eq _ _ (fun _ => by simp [f, g])
  have hint : (∫ t in (0 : ℝ)..1, (2 * t + 3 * t ^ 2)) = 1 + 1 := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    · norm_num
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  refine ⟨hsup, hlin, h23, hint, hf, hg, by norm_num, hsup f g 2 3, fun t₀ => ?_⟩
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Helper (no book label, l02:ex:diff): differentiation lowers the degree below `n` on polynomials
of degree `≤ n`. -/
lemma ch02c_degree_derivative_lt (n : ℕ) (p : ℝ[X]) (hp : p.degree ≤ (n : WithBot ℕ)) :
    (Polynomial.derivative p).degree < (n : WithBot ℕ) := by
  by_cases h0 : p = 0
  · subst h0
    simp
  · exact (Polynomial.degree_derivative_lt h0).trans_le hp

/-- `l02:ex:diff` On the polynomials of degree `≤ n`, `𝒟 = d/dx` lowers the degree to `≤ n - 1`,
so it maps them into themselves, and `(α₁p + α₂q)' = α₁p' + α₂q'`; likewise differentiation maps
the continuously differentiable functions on `[0, 1]` linearly into the continuous functions.
DECISION: "degree `≤ n - 1`" is `deg p' < n` (degrees are integers or `⊥`; for `n = 0` this
forces `p' = 0`, the book's degree `-∞ ≤ -1`); a `C¹` function on `[0, 1]` is
`f : ℝ → ℝ` with `ContDiffOn ℝ 1 f [0, 1]`, its derivative `derivWithin f [0, 1]` (one-sided at the
endpoints), compared on `[0, 1]` only. -/
theorem differentiation_isLinear_example (n : ℕ) :
    (∀ p : ℝ[X], p.degree ≤ (n : WithBot ℕ) →
      (Polynomial.derivative p).degree < (n : WithBot ℕ)) ∧
    (∀ p : ℝ[X], p.degree ≤ (n : WithBot ℕ) →
      (Polynomial.derivative p).degree ≤ (n : WithBot ℕ)) ∧
    (∀ (p q : ℝ[X]) (α₁ α₂ : ℝ), Polynomial.derivative (α₁ • p + α₂ • q) =
      α₁ • Polynomial.derivative p + α₂ • Polynomial.derivative q) ∧
    ∀ f g : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc 0 1) → ContDiffOn ℝ 1 g (Set.Icc 0 1) →
      ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) ∧
      ∀ α₁ α₂ : ℝ, ContDiffOn ℝ 1 (fun s => α₁ * f s + α₂ * g s) (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, derivWithin (fun s => α₁ * f s + α₂ * g s) (Set.Icc 0 1) t =
          α₁ * derivWithin f (Set.Icc 0 1) t + α₂ * derivWithin g (Set.Icc 0 1) t := by
  refine ⟨ch02c_degree_derivative_lt n, fun p hp => (ch02c_degree_derivative_lt n p hp).le,
    fun p q α₁ α₂ => by simp, fun f g hf hg => ⟨?_, fun α₁ α₂ => ⟨?_, fun t ht => ?_⟩⟩⟩
  · exact hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  · exact (contDiffOn_const.mul hf).add (contDiffOn_const.mul hg)
  · have hfd : DifferentiableWithinAt ℝ f (Set.Icc 0 1) t :=
      (hf.differentiableOn one_ne_zero) t ht
    have hgd : DifferentiableWithinAt ℝ g (Set.Icc 0 1) t :=
      (hg.differentiableOn one_ne_zero) t ht
    exact ((hfd.hasDerivWithinAt.const_mul α₁).add (hgd.hasDerivWithinAt.const_mul α₂)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)

/-- `l02:ex:system` (part: discrete time) Iterating `x(t+1) = Ax(t)` gives `x(1) = Ax(0)`,
`x(2) = Ax(1) = A²x(0)` and `x(t) = Aᵗx(0)`; the map `x(0) ↦ Aᵗx(0)` is linear; and the
response to `α₁x(0) + α₂z(0)` is `α₁x(t) + α₂z(t)`.
DECISION: a trajectory is any `x : ℕ → ℝⁿ` satisfying the recursion. -/
theorem system_isLinear_example_dt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = A *ᵥ x t) →
      x 1 = A *ᵥ x 0 ∧ x 2 = A *ᵥ x 1 ∧ x 2 = (A ^ 2) *ᵥ x 0 ∧ ∀ t, x t = (A ^ t) *ᵥ x 0) ∧
    (∀ t : ℕ, IsLinearMap ℝ (fun x₀ : Fin n → ℝ => (A ^ t) *ᵥ x₀)) ∧
    ∀ (x z w : ℕ → Fin n → ℝ) (α₁ α₂ : ℝ), (∀ t, x (t + 1) = A *ᵥ x t) →
      (∀ t, z (t + 1) = A *ᵥ z t) → (∀ t, w (t + 1) = A *ᵥ w t) →
      w 0 = α₁ • x 0 + α₂ • z 0 → ∀ t, w t = α₁ • x t + α₂ • z t := by
  refine ⟨fun x hx => ?_, fun t => (A ^ t).mulVecLin.isLinear, ?_⟩
  · have hall : ∀ t, x t = (A ^ t) *ᵥ x 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [hx, ih, mulVec_mulVec, ← pow_succ']
    exact ⟨hx 0, hx 1, hall 2, hall⟩
  · intro x z w α₁ α₂ hx hz hw h0 t
    induction t with
    | zero => exact h0
    | succ t ih => rw [hw, ih, hx, hz, mulVec_add, mulVec_smul, mulVec_smul]

/-- `l02:ex:system` (part: continuous time) The map from `x(0)` to the solution `x(·)` of
`ẋ = Ax` is well defined and linear, and it is `x(t) = e^{At}x(0)`.
Uses `l07:thm:zi` and `l07:thm:forced` (existence and uniqueness of the zero-input solution,
on `ℝ` and, with `u = 0`, on `[0, ∞)`; proved in Ch. 7).
DECISION: solutions are `Ch01.odeSolutions A` (functions on `[0, ∞)`), as in `l01:ex:dims` (e);
"linear" is: the solution from `α₁x(0) + α₂z(0)` is `α₁x + α₂z`. -/
theorem system_isLinear_example_ct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let t₀ : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    (∀ x₀ : Fin n → ℝ, ∃! x, x ∈ odeSolutions A ∧ x t₀ = x₀) ∧
    (∀ x ∈ odeSolutions A, ∀ z ∈ odeSolutions A, ∀ w ∈ odeSolutions A, ∀ α₁ α₂ : ℝ,
      w t₀ = α₁ • x t₀ + α₂ • z t₀ → w = α₁ • x + α₂ • z) ∧
    ∀ x ∈ odeSolutions A, ∀ t : Set.Ici (0 : ℝ), x t = expm A t *ᵥ x t₀ := by
  intro t₀
  obtain ⟨-, -, huniq, hex, hform, hlin, -⟩ := LinearSystemsBook.Ch01.dims_ode A
  refine ⟨fun x₀ => ?_, hlin, hform⟩
  obtain ⟨x, hx, hx₀⟩ := hex x₀
  exact ⟨x, ⟨hx, hx₀⟩, fun z ⟨hz, hz₀⟩ => huniq z hz x hx (hz₀.trans hx₀.symm)⟩

/-- `l02:pro:composition` The composition of linear maps is linear. -/
theorem isLinearMap_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] (f : X → Y) (g : Y → Z) (hf : IsLinearMap ℝ f)
    (hg : IsLinearMap ℝ g) :
    IsLinearMap ℝ (g ∘ f) :=
  LinearSystems.isLinearMap_comp f g hf hg

/-! ### Null space and range -/

/-- `l02:def:nullrange` The null space of a linear map is `{x | L x = 0}` and its range is
`{y | ∃ x, L x = y}` (Mathlib's `LinearMap.ker`, `LinearMap.range`). -/
theorem ker_range_eq_book {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) :
    (LinearMap.ker L : Set X) = {x | L x = 0} ∧ (LinearMap.range L : Set Y) = {y | ∃ x, L x = y} :=
  LinearSystems.ker_range_eq_book L

/-- `l02:pro:nullrange` For a linear `f`, `{x | f x = 0}` is a subspace of `X` and
`{y | ∃ x, f x = y}` is a subspace of `Y`. -/
theorem nullspace_range_isSubspace {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (f : X → Y) (hf : IsLinearMap ℝ f) :
    (∃ S : Submodule ℝ X, (S : Set X) = {x | f x = 0}) ∧
      ∃ S : Submodule ℝ Y, (S : Set Y) = {y | ∃ x, f x = y} :=
  LinearSystems.nullspace_range_isSubspace f hf

/-- Helper (no book label, l02:ex:nullrange3): `A x` for `A = [1 1 2; 1 2 3; 2 3 5]`. -/
lemma ch02c_A3_mulVec (x : Fin 3 → ℝ) :
    (!![1, 1, 2; 1, 2, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      ![x 0 + x 1 + 2 * x 2, x 0 + 2 * x 1 + 3 * x 2, 2 * x 0 + 3 * x 1 + 5 * x 2] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Helper (no book label, l02:ex:nullrange3): the null space of `A = [1 1 2; 1 2 3; 2 3 5]`. -/
lemma ch02c_A3_ker :
    LinearMap.ker (!![1, 1, 2; 1, 2, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin =
      Submodule.span ℝ {![1, 1, -1]} := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, ch02c_A3_mulVec, Submodule.mem_span_singleton]
  simp only [funext_iff, Fin.forall_fin_succ, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd,
    Pi.smul_apply, cons_val_zero, smul_eq_mul, mul_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, mul_neg, cons_val_succ, cons_val_fin_one, IsEmpty.forall_iff,
    and_true, Pi.zero_apply]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨x 0, rfl, by linarith, by linarith⟩
  · rintro ⟨a, h0, h1, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Helper (no book label, l02:ex:nullrange3): the range of `A = [1 1 2; 1 2 3; 2 3 5]` is the plane
`y₁ + y₂ - y₃ = 0`. -/
lemma ch02c_A3_range :
    (LinearMap.range (!![1, 1, 2; 1, 2, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin :
      Set (Fin 3 → ℝ)) = {y | y 0 + y 1 - y 2 = 0} := by
  ext y
  simp only [SetLike.mem_coe, LinearMap.mem_range, mulVecLin_apply, ch02c_A3_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    simp; ring
  · intro h
    have h : y 0 + y 1 - y 2 = 0 := h
    refine ⟨![2 * y 0 - y 1, y 1 - y 0, 0], ?_⟩
    ext i; fin_cases i <;> simp <;> linarith

/-- Helper (no book label, l02:ex:nullrange3): the null space of `A` has dimension `1`. -/
lemma ch02c_A3_nullity :
    (Module.rank ℝ (LinearMap.ker
      (!![1, 1, 2; 1, 2, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin)).toENat = 1 := by
  rw [ch02c_A3_ker, ← Module.finrank_eq_rank, finrank_span_singleton]
  · simp
  · intro h; simpa using congrFun h 0

/-- Helper (no book label, l02:ex:nullrange3): `rank A = 2`. -/
lemma ch02c_A3_rank : (!![1, 1, 2; 1, 2, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).rank = 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (!![1, 1, 2; 1, 2, 3; 2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin
  rw [ch02c_A3_ker, finrank_span_singleton, Module.finrank_fin_fun] at h
  · unfold Matrix.rank
    omega
  · intro h; simpa using congrFun h 0

set_option linter.flexible false in
/-- `l02:ex:nullrange3` For `A = [1 1 2; 1 2 3; 2 3 5]`: the third row is the sum of the first two;
`Ax = 0` iff `x₂ = -x₃` and `x₁ = -x₃`; `𝒩(A) = span{(1, 1, -1)}`, nullity `1`, and
`A(1, 1, -1) = 0`; `Ax = x₁a₁ + x₂a₂ + x₃a₃`, `ℛ(A) = span{a₁, a₂, a₃}`, `a₁ + a₂ - a₃ = 0`,
`a₁, a₂` independent, `ℛ(A) = span{(1, 1, 2), (1, 2, 3)} = {y | y₁ + y₂ - y₃ = 0}`, rank `2`, and
`rank + nullity = 2 + 1 = 3 = dim ℝ³`.
DECISION: indices are `0, 1, 2` for the book's `1, 2, 3`; columns `a j = fun i => A i j`; "not
multiples of each other" is linear independence of the pair. -/
theorem nullrange3_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 2; 1, 2, 3; 2, 3, 5]
    let a : Fin 3 → Fin 3 → ℝ := fun j i => A i j
    A 2 = A 0 + A 1 ∧
    (∀ x : Fin 3 → ℝ, A *ᵥ x = 0 ↔ x 1 = -x 2 ∧ x 0 = -x 2) ∧
    LinearMap.ker A.mulVecLin = Submodule.span ℝ {![1, 1, -1]} ∧
    (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat = 1 ∧
    A *ᵥ ![1, 1, -1] = 0 ∧
    (∀ x : Fin 3 → ℝ, A *ᵥ x = x 0 • a 0 + x 1 • a 1 + x 2 • a 2) ∧
    LinearMap.range A.mulVecLin = Submodule.span ℝ (Set.range a) ∧
    a 0 + a 1 - a 2 = 0 ∧ a 2 = a 0 + a 1 ∧
    LinearIndependent ℝ ![a 0, a 1] ∧
    LinearMap.range A.mulVecLin = Submodule.span ℝ {![1, 1, 2], ![1, 2, 3]} ∧
    (LinearMap.range A.mulVecLin : Set (Fin 3 → ℝ)) = {y | y 0 + y 1 - y 2 = 0} ∧
    A.rank = 2 ∧
    (A.rank : ℕ∞) + (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat = 2 + 1 ∧
    (2 + 1 : ℕ∞) = 3 ∧ (Module.rank ℝ (Fin 3 → ℝ)).toENat = 3 := by
  intro A a
  have hspan : (Submodule.span ℝ {(![1, 1, 2] : Fin 3 → ℝ), ![1, 2, 3]} : Set (Fin 3 → ℝ)) =
      {y | y 0 + y 1 - y 2 = 0} := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_span_pair]
    constructor
    · rintro ⟨s, t, rfl⟩
      change _ = _
      simp; ring
    · intro h
      have h : y 0 + y 1 - y 2 = 0 := h
      refine ⟨2 * y 0 - y 1, y 1 - y 0, ?_⟩
      ext i; fin_cases i <;> simp <;> linarith
  refine ⟨?_, fun x => ?_, ch02c_A3_ker, ch02c_A3_nullity, ?_, fun x => ?_, ?_, ?_, ?_, ?_,
    SetLike.coe_injective (ch02c_A3_range.trans hspan.symm), ch02c_A3_range, ch02c_A3_rank, ?_,
    rfl, ?_⟩
  · ext j; fin_cases j <;> simp [A] <;> norm_num
  · rw [ch02c_A3_mulVec]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      constructor <;> linarith
    · rintro ⟨h0, h1⟩
      ext i; fin_cases i <;> simp <;> linarith
  · rw [ch02c_A3_mulVec]; ext i; fin_cases i <;> simp <;> norm_num
  · rw [ch02c_A3_mulVec]; ext i; fin_cases i <;> simp [a, A] <;> ring
  · rw [Matrix.range_mulVecLin]; rfl
  · ext i; fin_cases i <;> simp [a, A] <;> norm_num
  · ext i; fin_cases i <;> simp [a, A] <;> norm_num
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [a, A] at h0 h1
    constructor <;> linarith
  · rw [ch02c_A3_rank, ch02c_A3_nullity]; rfl
  · rw [rank_fin_fun]; simp

/-- Helper (no book label, l02:ex:integral): `∫₀¹ c = c`. -/
lemma ch02c_integral_const (c : ℝ) :
    ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ) (ContinuousMap.const _ c) t = c := by
  rw [ch02c_integral_ext_eq _ (fun _ => c) (fun _ => rfl)]
  simp

/-- Helper (no book label, l02:ex:nullrangediff): the polynomials of degree `≤ k` have dimension
`k + 1`. -/
lemma ch02c_rank_degreeLE (k : ℕ) :
    Module.rank ℝ (Polynomial.degreeLE ℝ (k : WithBot ℕ)) = ((k + 1 : ℕ) : Cardinal) := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE, (Polynomial.degreeLTEquiv ℝ (k + 1)).rank_eq,
    rank_fin_fun]

/-- Helper (no book label, l02:ex:nullrangediff): for `n ≥ 1`, `deg q ≤ n - 1` iff `deg q < n`. -/
lemma ch02c_degree_le_pred_iff (n : ℕ) (hn : 1 ≤ n) (q : ℝ[X]) :
    q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) ↔ q.degree < (n : WithBot ℕ) := by
  rw [Polynomial.degree_le_iff_coeff_zero, Polynomial.degree_lt_iff_coeff_zero]
  constructor
  · intro h m hm
    exact h m (by exact_mod_cast (by omega : n - 1 < m))
  · intro h m hm
    exact h m (by have : n - 1 < m := by exact_mod_cast hm
                  omega)

/-- Helper (no book label, l02:ex:nullrangediff): every polynomial of degree `≤ n - 1` is the
derivative of a polynomial of degree `≤ n` (`n ≥ 1`). -/
lemma ch02c_exists_antideriv (n : ℕ) (hn : 1 ≤ n) (q : ℝ[X])
    (hq : q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ)) :
    ∃ p : ℝ[X], p.degree ≤ (n : WithBot ℕ) ∧ Polynomial.derivative p = q := by
  have hqn : q.natDegree ≤ n - 1 := Polynomial.natDegree_le_iff_degree_le.mpr hq
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.C (q.coeff i / (i + 1)) * Polynomial.X ^ (i + 1), ?_, ?_⟩
  · rw [← Polynomial.mem_degreeLE]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
    have hi' := Finset.mem_range.mp hi
    exact_mod_cast (by omega : i + 1 ≤ n)
  · rw [Polynomial.derivative_sum]
    conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel]
    congr 2
    push_cast
    field_simp

/-- Helper (no book label, l02:ex:nullrangediff): `C([0, 1])` is infinite-dimensional (the
polynomial functions embed into it). -/
lemma ch02c_aleph0_le_rank_C :
    Cardinal.aleph0 ≤ Module.rank ℝ C(Set.Icc (0 : ℝ) 1, ℝ) := by
  have hinj : Function.Injective
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)).toLinearMap := by
    intro p q hpq
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Icc_infinite (zero_lt_one' ℝ)).mono fun t ht => ?_
    have := congrArg (fun φ : C(Set.Icc (0 : ℝ) 1, ℝ) => φ ⟨t, ht⟩) hpq
    simpa using this
  calc Cardinal.aleph0 = Module.rank ℝ ℝ[X] := by
        rw [← (Polynomial.basisMonomials ℝ).mk_eq_rank'', Cardinal.mk_nat]
    _ ≤ _ := LinearMap.rank_le_of_injective _ hinj

/-- `l02:ex:nullrangediff` On `X = {p | deg p ≤ n}`, `n ≥ 1`: a polynomial has zero derivative iff
it is constant, so `𝒩(𝒟)` is the constants and has dimension `1`; every `q` of degree `≤ n - 1` is
the derivative of some `p ∈ X`, no polynomial of degree `n` is the derivative of an element of `X`,
so `ℛ(𝒟) = {q | deg q ≤ n - 1}` with dimension `n`; and `rank + nullity = n + 1 = dim X`. For the
integration functional `𝒜(f) = ∫₀¹ f`, the constant `c` integrates to `c`, so the range is `ℝ`, and
the null space (zero-mean continuous functions) is infinite-dimensional and contains
`sin(2πkt)` for every `k ∈ ℕ`.
DECISION: `𝒩(𝒟)` and `ℛ(𝒟)` for `𝒟` restricted to `X` are `X ⊓ ker 𝒟` and the image `X.map 𝒟`;
dimensions are `toENat` of `Module.rank` (`⊤` = infinite). -/
theorem nullrange_differentiation_example (n : ℕ) (hn : 1 ≤ n) :
    let P : Submodule ℝ ℝ[X] := Polynomial.degreeLE ℝ (n : WithBot ℕ)
    let N : Submodule ℝ ℝ[X] := P ⊓ LinearMap.ker Polynomial.derivative
    let R : Submodule ℝ ℝ[X] := P.map Polynomial.derivative
    let ext : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun f => Set.IccExtend (zero_le_one' ℝ) f
    let 𝒜 : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun f => (∫ t in (0 : ℝ)..1, ext f t)
    (∀ p : ℝ[X], Polynomial.derivative p = 0 ↔ ∃ c : ℝ, p = Polynomial.C c) ∧
    (N : Set ℝ[X]) = {p | ∃ c : ℝ, p = Polynomial.C c} ∧
    (Module.rank ℝ N).toENat = 1 ∧
    (∀ q : ℝ[X], q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) →
      ∃ p : ℝ[X], p.degree ≤ (n : WithBot ℕ) ∧ Polynomial.derivative p = q) ∧
    (∀ p q : ℝ[X], p.degree ≤ (n : WithBot ℕ) → q.degree = (n : WithBot ℕ) →
      Polynomial.derivative p ≠ q) ∧
    (R : Set ℝ[X]) = {q | q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ)} ∧
    (Module.rank ℝ R).toENat = n ∧
    (Module.rank ℝ R).toENat + (Module.rank ℝ N).toENat = n + 1 ∧
    (Module.rank ℝ P).toENat = n + 1 ∧
    (∀ c : ℝ, 𝒜 (ContinuousMap.const _ c) = c) ∧
    Set.range 𝒜 = Set.univ ∧
    (∃ S : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ), (S : Set C(Set.Icc (0 : ℝ) 1, ℝ)) = {f | 𝒜 f = 0}) ∧
    (∀ S : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ), (S : Set C(Set.Icc (0 : ℝ) 1, ℝ)) = {f | 𝒜 f = 0} →
      (Module.rank ℝ S).toENat = ⊤) ∧
    ∀ k : ℕ, 𝒜 ⟨fun t => Real.sin (2 * Real.pi * k * (t : ℝ)), by fun_prop⟩ = 0 := by
  intro P N R ext 𝒜
  have hD0 : ∀ p : ℝ[X], Polynomial.derivative p = 0 ↔ ∃ c : ℝ, p = Polynomial.C c :=
    fun p => ⟨fun h => ⟨_, Polynomial.eq_C_of_derivative_eq_zero h⟩, by rintro ⟨c, rfl⟩; simp⟩
  have hCP : ∀ c : ℝ, Polynomial.C c ∈ P := fun c =>
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by exact_mod_cast Nat.zero_le n))
  have hNset : (N : Set ℝ[X]) = {p | ∃ c : ℝ, p = Polynomial.C c} := by
    ext p
    change p ∈ P ∧ Polynomial.derivative p = 0 ↔ ∃ c : ℝ, p = Polynomial.C c
    constructor
    · rintro ⟨-, h⟩
      exact (hD0 p).1 h
    · rintro ⟨c, rfl⟩
      exact ⟨hCP c, by simp⟩
  have hN1 : N = Submodule.span ℝ {1} := by
    apply SetLike.coe_injective
    rw [hNset]
    ext p
    change (∃ c : ℝ, p = Polynomial.C c) ↔ p ∈ Submodule.span ℝ {1}
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp [Polynomial.smul_eq_C_mul]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, by simp [Polynomial.smul_eq_C_mul]⟩
  have hNrank : (Module.rank ℝ N).toENat = 1 := by
    rw [hN1, ← Module.finrank_eq_rank, finrank_span_singleton one_ne_zero]
    simp
  have hRset : (R : Set ℝ[X]) = {q | q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ)} := by
    ext q
    change q ∈ P.map Polynomial.derivative ↔ q.degree ≤ ((n - 1 : ℕ) : WithBot ℕ)
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (ch02c_degree_le_pred_iff n hn _).2
        (ch02c_degree_derivative_lt n p (Polynomial.mem_degreeLE.1 hp))
    · intro hq
      obtain ⟨p, hp, hpq⟩ := ch02c_exists_antideriv n hn q hq
      exact ⟨p, Polynomial.mem_degreeLE.2 hp, hpq⟩
  have hR : R = Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) :=
    SetLike.coe_injective (hRset.trans (by ext q; exact Polynomial.mem_degreeLE.symm))
  have hRrank : (Module.rank ℝ R).toENat = n := by
    rw [hR, ch02c_rank_degreeLE, Cardinal.toENat_nat, Nat.sub_add_cancel hn]
  have hlin : IsLinearMap ℝ 𝒜 := ch02c_integral_isLinear
  have hconst : ∀ c : ℝ, 𝒜 (ContinuousMap.const _ c) = c := ch02c_integral_const
  let L : C(Set.Icc (0 : ℝ) 1, ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' 𝒜 hlin
  have hker : (LinearMap.ker L : Set C(Set.Icc (0 : ℝ) 1, ℝ)) = {f | 𝒜 f = 0} := by
    ext f
    simp [L]
  refine ⟨hD0, hNset, hNrank, ch02c_exists_antideriv n hn, fun p q hp hq h => ?_, hRset, hRrank,
    by rw [hRrank, hNrank], ?_, hconst, Set.eq_univ_of_forall fun c => ⟨_, hconst c⟩,
    ⟨_, hker⟩, fun S hS => ?_, fun k => ?_⟩
  · have := ch02c_degree_derivative_lt n p hp
    rw [h, hq] at this
    exact lt_irrefl _ this
  · change (Module.rank ℝ (Polynomial.degreeLE ℝ (n : WithBot ℕ))).toENat = n + 1
    rw [ch02c_rank_degreeLE, Cardinal.toENat_nat]
    push_cast
    rfl
  · have hSker : S = LinearMap.ker L := SetLike.coe_injective (hS.trans hker.symm)
    rw [Cardinal.toENat_eq_top, hSker]
    have h := LinearMap.rank_range_add_rank_ker L
    have hr : Module.rank ℝ (LinearMap.range L) < Cardinal.aleph0 :=
      ((LinearMap.range L).rank_le.trans (by simp)).trans_lt Cardinal.one_lt_aleph0
    by_contra hlt
    have hsum := Cardinal.add_lt_aleph0 hr (not_le.mp hlt)
    rw [h] at hsum
    exact absurd ch02c_aleph0_le_rank_C (not_le.mpr hsum)
  · change ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ)
      (⟨fun t => Real.sin (2 * Real.pi * k * (t : ℝ)), by fun_prop⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
      t = 0
    rw [ch02c_integral_ext_eq _ (fun t => Real.sin (2 * Real.pi * k * t)) (fun _ => rfl)]
    by_cases hk : (k : ℝ) = 0
    · simp [hk]
    · have hc : 2 * Real.pi * k ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk
      have hcos : Real.cos (2 * Real.pi * k) = 1 := by
        rw [show 2 * Real.pi * k = k * (2 * Real.pi) by ring]
        exact Real.cos_nat_mul_two_pi k
      rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin]
      simp [hcos]

/-! ### Injectivity, surjectivity, invertibility -/

/-- `l02:def:injective` `L` is injective iff `L x₁ = L x₂ → x₁ = x₂` for all `x₁, x₂`
(Mathlib's `Function.Injective`). -/
theorem injective_iff_book {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) :
    Function.Injective L ↔ ∀ x₁ x₂ : X, L x₁ = L x₂ → x₁ = x₂ :=
  LinearSystems.injective_iff_book L

/-- `l02:def:surjective` `L` is surjective iff `ℛ(L) = Y` (Mathlib's `Function.Surjective`). -/
theorem surjective_iff_book {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (L : X →ₗ[ℝ] Y) :
    Function.Surjective L ↔ (LinearMap.range L : Set Y) = Set.univ :=
  LinearSystems.surjective_iff_book L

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
      ∃ Linv : Y → X, (∀ y, L (Linv y) = y) ∧ ∀ x, Linv (L x) = x) :=
  LinearSystems.invertible_spec L

/-- `l02:thm:injective` A linear map is injective iff its null space is `{0}`. -/
theorem injective_iff_ker_eq_zero {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (L : X →ₗ[ℝ] Y) :
    Function.Injective L ↔ (LinearMap.ker L : Set X) = {0} :=
  LinearSystems.injective_iff_ker_eq_zero L

/-- `l02:ex:diffinjsurj` On `X = {p | deg p ≤ n}`, `n ≥ 1`, `𝒟` is not injective (`𝒩(𝒟) ≠ {0}`;
`p` and `p + 1` have the same derivative) and not surjective (its range is a proper subspace of
`X`; `xⁿ` is not the derivative of any element of `X`). The integration functional is surjective
onto `ℝ` but not injective. The matrix `A` of `l02:ex:nullrange3` is neither injective (its null
space is a line) nor surjective (its range is a plane). An invertible matrix is both: `Ax = 0`
forces `x = A⁻¹0 = 0`, and `y = A(A⁻¹y)`.
DECISION: "`𝒟` injective / surjective on `X`" is `Set.InjOn` / `Set.SurjOn` of
`Polynomial.derivative` on `X`; "a line / a plane" is dimension `1` / `2`; "invertible matrix" is
`IsUnit M.det`. -/
theorem diff_not_injective_surjective_example (n : ℕ) (hn : 1 ≤ n) :
    let P : Submodule ℝ ℝ[X] := Polynomial.degreeLE ℝ (n : WithBot ℕ)
    let ext : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun f => Set.IccExtend (zero_le_one' ℝ) f
    let 𝒜 : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun f => (∫ t in (0 : ℝ)..1, ext f t)
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 2; 1, 2, 3; 2, 3, 5]
    ((P ⊓ LinearMap.ker Polynomial.derivative : Submodule ℝ ℝ[X]) : Set ℝ[X]) ≠ {0} ∧
    (∀ p ∈ P, p + 1 ∈ P ∧ Polynomial.derivative (p + 1) = Polynomial.derivative p ∧ p + 1 ≠ p) ∧
    ¬Set.InjOn Polynomial.derivative (P : Set ℝ[X]) ∧
    P.map Polynomial.derivative ≤ P ∧ P.map Polynomial.derivative ≠ P ∧
    Polynomial.X ^ n ∈ P ∧ (∀ p ∈ P, Polynomial.derivative p ≠ Polynomial.X ^ n) ∧
    ¬Set.SurjOn Polynomial.derivative (P : Set ℝ[X]) (P : Set ℝ[X]) ∧
    Function.Surjective 𝒜 ∧ ¬Function.Injective 𝒜 ∧
    ¬Function.Injective (fun x : Fin 3 → ℝ => A *ᵥ x) ∧
    (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat = 1 ∧
    ¬Function.Surjective (fun x : Fin 3 → ℝ => A *ᵥ x) ∧
    (Module.rank ℝ (LinearMap.range A.mulVecLin)).toENat = 2 ∧
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℝ), IsUnit M.det →
      (∀ x : Fin k → ℝ, M *ᵥ x = 0 → x = M⁻¹ *ᵥ 0 ∧ x = 0) ∧
      (∀ y : Fin k → ℝ, y = M *ᵥ (M⁻¹ *ᵥ y)) ∧
      Function.Injective (fun x : Fin k → ℝ => M *ᵥ x) ∧
      Function.Surjective (fun x : Fin k → ℝ => M *ᵥ x) := by
  intro P ext 𝒜 A
  -- `hn` is part of the approved statement; these claims also hold for `n = 0`.
  have _ := hn
  have h1P : (1 : ℝ[X]) ∈ P :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by exact_mod_cast Nat.zero_le n))
  have hXn : Polynomial.X ^ n ∈ P := Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_pow_le n)
  have hnotX : ∀ p ∈ P, Polynomial.derivative p ≠ Polynomial.X ^ n := by
    intro p hp h
    have := ch02c_degree_derivative_lt n p (Polynomial.mem_degreeLE.1 hp)
    rw [h, Polynomial.degree_X_pow] at this
    exact lt_irrefl _ this
  have hconst : ∀ c : ℝ, 𝒜 (ContinuousMap.const _ c) = c := ch02c_integral_const
  have hv : A *ᵥ ![1, 1, -1] = 0 := by
    rw [ch02c_A3_mulVec]; ext i; fin_cases i <;> simp <;> norm_num
  refine ⟨fun h => ?_, fun p hp => ⟨P.add_mem hp h1P, by simp, by simp⟩, fun h => ?_, ?_, ?_, hXn,
    hnotX, fun h => ?_, fun c => ⟨_, hconst c⟩, fun h => ?_, fun h => ?_, ch02c_A3_nullity,
    fun h => ?_, ?_, fun k M hM => ?_⟩
  · have h1 : (1 : ℝ[X]) ∈ ((P ⊓ LinearMap.ker Polynomial.derivative : Submodule ℝ ℝ[X]) :
        Set ℝ[X]) := ⟨h1P, by simp⟩
    rw [h] at h1
    exact one_ne_zero h1
  · have := h (P.zero_mem) h1P (by simp)
    exact zero_ne_one this
  · rintro _ ⟨p, hp, rfl⟩
    exact Polynomial.mem_degreeLE.2
      (ch02c_degree_derivative_lt n p (Polynomial.mem_degreeLE.1 hp)).le
  · intro h
    have : Polynomial.X ^ n ∈ P.map Polynomial.derivative := by rw [h]; exact hXn
    obtain ⟨p, hp, hpx⟩ := this
    exact hnotX p hp hpx
  · obtain ⟨p, hp, hpx⟩ := h hXn
    exact hnotX p hp hpx
  · let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t => (t : ℝ), continuous_subtype_val⟩
    have hf : 𝒜 f = 1 / 2 := by
      change ∫ t in (0 : ℝ)..1, Set.IccExtend (zero_le_one' ℝ) f t = _
      rw [ch02c_integral_ext_eq f (fun t => t) (fun _ => rfl), integral_id]
      norm_num
    have := h ((hconst (1 / 2)).trans hf.symm)
    have := DFunLike.congr_fun this ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
    norm_num [f] at this
  · have := congrFun (h (show A *ᵥ ![1, 1, -1] = A *ᵥ 0 by rw [hv, mulVec_zero])) 0
    simp at this
  · obtain ⟨x, hx⟩ := h ![0, 0, 1]
    have hmem : (![0, 0, 1] : Fin 3 → ℝ) ∈
        (LinearMap.range A.mulVecLin : Set (Fin 3 → ℝ)) := ⟨x, hx⟩
    rw [ch02c_A3_range] at hmem
    have hmem : (![0, 0, 1] : Fin 3 → ℝ) 0 + (![0, 0, 1] : Fin 3 → ℝ) 1 -
        (![0, 0, 1] : Fin 3 → ℝ) 2 = 0 := hmem
    simp at hmem
  · rw [← Module.finrank_eq_rank]
    change ((A.rank : Cardinal)).toENat = 2
    rw [ch02c_A3_rank]
    simp
  · have hinj : ∀ x : Fin k → ℝ, x = M⁻¹ *ᵥ (M *ᵥ x) := fun x => by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec]
    have hsurj : ∀ y : Fin k → ℝ, y = M *ᵥ (M⁻¹ *ᵥ y) := fun y => by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hM, one_mulVec]
    refine ⟨fun x hx => ?_, hsurj, fun x x' hxx => ?_, fun y => ⟨_, (hsurj y).symm⟩⟩
    · have h := hinj x
      rw [hx] at h
      exact ⟨h, h.trans (mulVec_zero _)⟩
    · rw [hinj x, hinj x']
      exact congrArg _ hxx

/-! ### Rank–nullity -/

/-- `l02:lem:extend` In a space of dimension `n < ∞`, independent `u₁, …, u_k` extend by some
`v₁, …, v_{n-k}` to a basis `u₁, …, u_k, v₁, …, v_{n-k}`.
DECISION: the extended list is `Fin.append u v`; `n - k` is natural subtraction (`k ≤ n` follows
from independence). -/
theorem exists_extend_to_basis {X : Type*} [AddCommGroup X] [Module ℝ X] (n : ℕ)
    (hX : (Module.rank ℝ X).toENat = n) {k : ℕ}
    (u : Fin k → X) (hu : LinearIndependent ℝ u) :
    ∃ v : Fin (n - k) → X, LinearIndependent ℝ (Fin.append u v) ∧
      Submodule.span ℝ (Set.range (Fin.append u v)) = ⊤ :=
  LinearSystems.exists_extend_to_basis n hX u hu

/-- `l02:thm:ranknullity` If `dim X < ∞`, then
`rank L + nullity L = dim ℛ(L) + dim 𝒩(L) = dim X`. -/
theorem rank_add_nullity {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X →ₗ[ℝ] Y) (hX : (Module.rank ℝ X).toENat < ⊤) :
    (Module.rank ℝ (LinearMap.range L)).toENat + (Module.rank ℝ (LinearMap.ker L)).toENat =
      (Module.rank ℝ X).toENat :=
  LinearSystems.rank_add_nullity L hX

/-- `l02:cor:ranknullity` (part: (i)–(iii)) For `A ∈ ℝ^{m×n}` as a map `ℝⁿ → ℝᵐ`:
`rank A ≤ min{m, n}`; if `n > m` then `𝒩(A) ≠ {0}` and `A` is not injective; if `m > n` then
`ℛ(A) ≠ ℝᵐ` and `A` is not surjective. -/
theorem matrix_rank_consequences {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank ≤ min m n ∧
    (m < n → (LinearMap.ker A.mulVecLin : Set (Fin n → ℝ)) ≠ {0} ∧
      ¬Function.Injective (fun x : Fin n → ℝ => A *ᵥ x)) ∧
    (n < m → (LinearMap.range A.mulVecLin : Set (Fin m → ℝ)) ≠ Set.univ ∧
      ¬Function.Surjective (fun x : Fin n → ℝ => A *ᵥ x)) :=
  LinearSystems.matrix_rank_consequences A

/-- `l02:cor:ranknullity` (part: (iv)) A square matrix is injective iff it is surjective.
DECISION: `m = n` is stated for a square `A ∈ ℝ^{n×n}` (the types `Fin m`, `Fin n` must agree). -/
theorem square_injective_iff_surjective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective (fun x : Fin n → ℝ => A *ᵥ x) ↔
      Function.Surjective (fun x : Fin n → ℝ => A *ᵥ x) :=
  LinearSystems.square_injective_iff_surjective A

/-! ### Matrix representation -/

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
    β = A *ᵥ α :=
  LinearSystems.matrix_representation L x y hx hy A hA α β hβ

set_option linter.flexible false in
/-- `l02:ex:diffmatrix` On `X = {α₁ + α₂x}` with basis `p₁ = 1`, `p₂ = x` on both sides:
`𝒟(p₁) = 0 = 0·1 + 0·x`, `𝒟(p₂) = 1 = 1·1 + 0·x`, so `D = [0 1; 0 0]`; for `p = 3 + 5x`,
`α = (3, 5)`, `Dα = (5, 0)`, the coordinates of `p' = 5`. On degree `≤ 2` with basis `1, x, x²`,
`𝒟(x²) = 2x = 0·1 + 2·x + 0·x²` and `D = [0 1 0; 0 0 2; 0 0 0]`, with null space `span{e₁}` and
range `span{e₁, e₂}`; `D³ = 0`, and differentiating three times kills every quadratic.
DECISION: "`D` represents `𝒟` in the basis `b`" is `𝒟(bⱼ) = ∑ᵢ Dᵢⱼbᵢ` (the basis is a basis of
the subspace `degreeLE ℝ 1`, resp. `degreeLE ℝ 2`, of `ℝ[X]`). -/
theorem diff_matrix_example :
    let b : Fin 2 → ℝ[X] := ![1, Polynomial.X]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let b₂ : Fin 3 → ℝ[X] := ![1, Polynomial.X, Polynomial.X ^ 2]
    let D₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 2; 0, 0, 0]
    ((Polynomial.degreeLE ℝ (1 : WithBot ℕ) : Submodule ℝ ℝ[X]) : Set ℝ[X]) =
      {p | ∃ α₁ α₂ : ℝ, p = Polynomial.C α₁ + Polynomial.C α₂ * Polynomial.X} ∧
    LinearIndependent ℝ b ∧ Submodule.span ℝ (Set.range b) = Polynomial.degreeLE ℝ (1 : WithBot ℕ) ∧
    Polynomial.derivative (b 0) = 0 ∧
    (0 : ℝ[X]) = (0 : ℝ) • (1 : ℝ[X]) + (0 : ℝ) • Polynomial.X ∧
    Polynomial.derivative (b 1) = 1 ∧
    (1 : ℝ[X]) = (1 : ℝ) • (1 : ℝ[X]) + (0 : ℝ) • Polynomial.X ∧
    (∀ j, Polynomial.derivative (b j) = ∑ i, D i j • b i) ∧
    (∑ j, (![3, 5] : Fin 2 → ℝ) j • b j) = Polynomial.C 3 + Polynomial.C 5 * Polynomial.X ∧
    D *ᵥ ![3, 5] = ![5, 0] ∧
    Polynomial.derivative (Polynomial.C 3 + Polynomial.C 5 * Polynomial.X) = Polynomial.C 5 ∧
    (∑ i, (D *ᵥ ![3, 5]) i • b i) = Polynomial.C 5 ∧
    LinearIndependent ℝ b₂ ∧
    Submodule.span ℝ (Set.range b₂) = Polynomial.degreeLE ℝ (2 : WithBot ℕ) ∧
    Polynomial.derivative (Polynomial.X ^ 2 : ℝ[X]) = 2 * Polynomial.X ∧
    (2 * Polynomial.X : ℝ[X]) =
      (0 : ℝ) • (1 : ℝ[X]) + (2 : ℝ) • Polynomial.X + (0 : ℝ) • Polynomial.X ^ 2 ∧
    (∀ j, Polynomial.derivative (b₂ j) = ∑ i, D₂ i j • b₂ i) ∧
    LinearMap.ker D₂.mulVecLin = Submodule.span ℝ {![1, 0, 0]} ∧
    LinearMap.range D₂.mulVecLin = Submodule.span ℝ {![1, 0, 0], ![0, 1, 0]} ∧
    D₂ ^ 3 = 0 ∧
    ∀ p : ℝ[X], p.degree ≤ (2 : WithBot ℕ) → Polynomial.derivative^[3] p = 0 := by
  intro b D b₂ D₂
  have hDv : D *ᵥ ![3, 5] = ![5, 0] := by
    ext i; fin_cases i <;> simp [D, mulVec, dotProduct, Fin.sum_univ_two]
  have hD₂ : ∀ x : Fin 3 → ℝ, D₂ *ᵥ x = ![x 1, 2 * x 2, 0] := by
    intro x; ext i; fin_cases i <;> simp [D₂, mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, by simp [b], by simp, by simp [b], by simp, fun j => ?_, ?_, hDv, by simp,
    ?_, ?_, ?_, by simp; ring, ?_, fun j => ?_, ?_, ?_, ?_,
    fun p hp => ?_⟩
  · ext p
    change p ∈ Polynomial.degreeLE ℝ 1 ↔
      ∃ α₁ α₂ : ℝ, p = Polynomial.C α₁ + Polynomial.C α₂ * Polynomial.X
    rw [Polynomial.mem_degreeLE]
    constructor
    · intro hp
      refine ⟨p.coeff 0, p.coeff 1, ?_⟩
      rw [Polynomial.eq_X_add_C_of_degree_le_one hp]
      simp [add_comm]
    · rintro ⟨a, c, rfl⟩
      rw [add_comm]
      exact Polynomial.degree_linear_le
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) hg
    have h1 := congrArg (fun q : ℝ[X] => q.coeff 1) hg
    simp [b, Fin.sum_univ_two, Polynomial.coeff_one] at h0 h1
    fin_cases i
    · simpa using h0
    · simpa using h1
  · rw [show (1 : WithBot ℕ) = ((1 : ℕ) : WithBot ℕ) from rfl, Polynomial.degreeLE_eq_span_X_pow]
    congr 1
    ext p
    simp [b, eq_comm]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, le_rfl, (pow_one _).symm⟩
      · exact ⟨0, zero_le_one, (pow_zero _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      interval_cases x <;> simp
  · fin_cases j <;> simp [b, D, Fin.sum_univ_two]
  · simp [b, Fin.sum_univ_two, Polynomial.smul_eq_C_mul]
  · rw [hDv]; simp [b, Fin.sum_univ_two, Polynomial.smul_eq_C_mul]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) hg
    have h1 := congrArg (fun q : ℝ[X] => q.coeff 1) hg
    have h2 := congrArg (fun q : ℝ[X] => q.coeff 2) hg
    simp [b₂, Fin.sum_univ_three, Polynomial.coeff_X, Polynomial.coeff_one] at h0 h1 h2
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · rw [show (2 : WithBot ℕ) = ((2 : ℕ) : WithBot ℕ) from rfl, Polynomial.degreeLE_eq_span_X_pow]
    congr 1
    ext p
    simp [b₂, eq_comm]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨2, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, (pow_one _).symm⟩
      · exact ⟨0, by norm_num, (pow_zero _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      interval_cases x <;> simp
  · simp [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
  · fin_cases j <;> simp [b₂, D₂, Fin.sum_univ_three, Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
    ring
  · ext x
    rw [LinearMap.mem_ker, mulVecLin_apply, hD₂, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      refine ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [h0, h1]
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp
  · ext y
    rw [LinearMap.mem_range, Submodule.mem_span_pair]
    simp only [mulVecLin_apply, hD₂]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 1, 2 * x 2, ?_⟩
      ext i; fin_cases i <;> simp
    · rintro ⟨s, t, rfl⟩
      refine ⟨![0, s, t / 2], ?_⟩
      ext i; fin_cases i <;> simp
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [D₂, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  · exact Polynomial.iterate_derivative_eq_zero
      (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hp))

set_option linter.flexible false in
/-- `l02:ex:reflection` `𝓕(ξ₁, ξ₂) = (ξ₂, ξ₁)` is linear with `𝓕(e₁) = e₂`, `𝓕(e₂) = e₁`, so its
standard matrix is `F = [0 1; 1 0]`. In the basis `y₁ = (1, 1)`, `y₂ = (1, -1)` (on both sides),
`𝓕(y₁) = (1, 1) = 1·y₁ + 0·y₂` and `𝓕(y₂) = (-1, 1) = 0·y₁ + (-1)·y₂`, so the representation is
`F̂ = [1 0; 0 -1]`; `y₁`, `y₂` are eigenvectors of `F` (eigenvalues `1`, `-1`). -/
theorem reflection_example :
    let 𝓕 : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ => ![ξ 1, ξ 0]
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Fh : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let e : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    let y : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]
    IsLinearMap ℝ 𝓕 ∧ 𝓕 (e 0) = e 1 ∧ 𝓕 (e 1) = e 0 ∧
    (∀ j, 𝓕 (e j) = ∑ i, F i j • e i) ∧ (∀ ξ, 𝓕 ξ = F *ᵥ ξ) ∧
    (LinearIndependent ℝ y ∧ Submodule.span ℝ (Set.range y) = ⊤) ∧
    𝓕 (y 0) = ![1, 1] ∧ (![1, 1] : Fin 2 → ℝ) = (1 : ℝ) • y 0 + (0 : ℝ) • y 1 ∧
    𝓕 (y 1) = ![-1, 1] ∧ (![-1, 1] : Fin 2 → ℝ) = (0 : ℝ) • y 0 + (-1 : ℝ) • y 1 ∧
    (∀ j, 𝓕 (y j) = ∑ i, Fh i j • y i) ∧
    F *ᵥ y 0 = (1 : ℝ) • y 0 ∧ F *ᵥ y 1 = (-1 : ℝ) • y 1 := by
  intro 𝓕 F Fh e y
  refine ⟨⟨fun a b => ?_, fun c a => ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [𝓕]
  · ext i; fin_cases i <;> simp [𝓕]
  · ext i; fin_cases i <;> simp [𝓕, e]
  · ext i; fin_cases i <;> simp [𝓕, e]
  · intro j; fin_cases j <;> ext i <;> fin_cases i <;> simp [𝓕, e, F, Fin.sum_univ_two]
  · intro ξ; ext i; fin_cases i <;> simp [𝓕, F, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · rw [eq_top_iff]
    intro v _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![(v 0 + v 1) / 2, (v 0 - v 1) / 2], ?_⟩
    ext i; fin_cases i <;> simp [y, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [𝓕, y]
  · ext i; fin_cases i <;> simp [y]
  · ext i; fin_cases i <;> simp [𝓕, y]
  · ext i; fin_cases i <;> simp [y]
  · intro j; fin_cases j <;> ext i <;> fin_cases i <;> simp [𝓕, y, Fh, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [F, y, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [F, y, mulVec, dotProduct, Fin.sum_univ_two]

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
      ∀ C : Matrix (Fin p) (Fin n) ℝ, (∀ j, (M ∘ₗ L) (x j) = ∑ i, C i j • z i) → C = B * A :=
  LinearSystems.matrix_representation_comp L M x y z hx hy hz A hA B hB

/-! ### Change of basis -/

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
    ∀ j, L (xh j) = ∑ i, (S * A * T⁻¹) i j • yh i :=
  LinearSystems.change_of_basis L x xh y yh hx hxh hy hyh A hA T hT S hS

/-- `l02:thm:cob` (part: similarity) For `L : X → X` with the same basis on both sides (`S = T`),
the new representation is the similarity transformation `Â = TAT⁻¹` (`T` invertible, as in the
general part). -/
theorem similarity_transformation {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ} (L : X →ₗ[ℝ] X)
    (x xh : Fin n → X)
    (hx : LinearIndependent ℝ x ∧ Submodule.span ℝ (Set.range x) = ⊤)
    (hxh : LinearIndependent ℝ xh ∧ Submodule.span ℝ (Set.range xh) = ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ j, L (x j) = ∑ i, A i j • x i)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : ∀ i, x i = ∑ k, T k i • xh k) :
    IsUnit T.det ∧ ∀ j, L (xh j) = ∑ i, (T * A * T⁻¹) i j • xh i :=
  LinearSystems.similarity_transformation L x xh hx hxh A hA T hT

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
      (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat :=
  LinearSystems.rank_nullity_basis_independent L x y hx hy A hA

/-- `l02:pro:rankinvariant` (part: invertible `S`, `T`) `rank(SAT⁻¹) = rank A` and
`nullity(SAT⁻¹) = nullity A`. -/
theorem rank_nullity_equiv_invariant {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (T : Matrix (Fin n) (Fin n) ℝ) (hS : IsUnit S.det)
    (hT : IsUnit T.det) :
    (S * A * T⁻¹).rank = A.rank ∧
    (Module.rank ℝ (LinearMap.ker (S * A * T⁻¹).mulVecLin)).toENat =
      (Module.rank ℝ (LinearMap.ker A.mulVecLin)).toENat :=
  LinearSystems.rank_nullity_equiv_invariant A S T hS hT

set_option linter.flexible false in
/-- `l02:ex:similarity` For the swap `F = [0 1; 1 0]` and `F̂ = [1 0; 0 -1]`: `T = [½ ½; ½ -½]`
(the `i`-th column holds the coordinates of `eᵢ` in `y₁ = (1, 1)`, `y₂ = (1, -1)`), `T⁻¹ =
[1 1; 1 -1] = [y₁ y₂]`; `FT⁻¹ = [1 -1; 1 1]`, `T(FT⁻¹) = F̂`, so `F̂ = TFT⁻¹`; both have rank `2`,
determinant `-1` and trace `0`, as similar matrices must. -/
theorem similarity_reflection_example :
    let F : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Fh : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, -1 / 2]
    let y : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]
    (∀ i : Fin 2, (Pi.single i 1 : Fin 2 → ℝ) = ∑ k, T k i • y k) ∧
    T⁻¹ = !![1, 1; 1, -1] ∧ (fun i => T⁻¹ i 0) = y 0 ∧ (fun i => T⁻¹ i 1) = y 1 ∧
    F * T⁻¹ = !![1, -1; 1, 1] ∧ T * (F * T⁻¹) = Fh ∧ Fh = T * F * T⁻¹ ∧
    F.rank = 2 ∧ Fh.rank = 2 ∧ F.det = -1 ∧ Fh.det = -1 ∧ F.trace = 0 ∧ Fh.trace = 0 ∧
    ∀ (k : ℕ) (M P : Matrix (Fin k) (Fin k) ℝ), IsUnit P.det →
      (P * M * P⁻¹).rank = M.rank ∧ (P * M * P⁻¹).det = M.det ∧
      (P * M * P⁻¹).trace = M.trace := by
  intro F Fh T y
  have hTinv : T⁻¹ = !![1, 1; 1, -1] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  have hFdet : F.det = -1 := by simp [F, Matrix.det_fin_two_of]
  have hFhdet : Fh.det = -1 := by simp [Fh, Matrix.det_fin_two_of]
  have hrank : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = -1 → M.rank = 2 := by
    intro M hM
    rw [Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det M).mpr (by simp [hM]))]
    simp
  have hFT : F * T⁻¹ = !![1, -1; 1, 1] := by
    rw [hTinv, Matrix.mul_fin_two]; norm_num
  have hTFT : T * (F * T⁻¹) = Fh := by
    rw [hFT, Matrix.mul_fin_two]; norm_num; rfl
  refine ⟨fun i => ?_, hTinv, ?_, ?_, hFT, hTFT, by rw [mul_assoc, hTFT], hrank F hFdet,
    hrank Fh hFhdet, hFdet, hFhdet, by simp [F, Matrix.trace_fin_two_of],
    by simp [Fh, Matrix.trace_fin_two_of], fun k M P hP => ⟨?_, ?_, ?_⟩⟩
  · fin_cases i <;> ext j <;> fin_cases j <;> simp [T, y, Fin.sum_univ_two] <;> norm_num
  · rw [hTinv]; ext i; fin_cases i <;> simp [y]
  · rw [hTinv]; ext i; fin_cases i <;> simp [y]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_nonsing_inv_det P hP),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP]
  · exact Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).mpr hP) M
  · rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.nonsing_inv_mul P hP, one_mul]

/-! ### The fundamental linear equation -/

/-- `l02:thm:fundamental` For `y = L(x)`: (i) a solution exists iff `y ∈ ℛ(L)`; (ii) if `x₀` is a
solution, the solutions are `x₀ + 𝒩(L)`; (iii) a solution, when one exists, is unique iff
`𝒩(L) = {0}`; (iv) if `𝒩(L) ≠ {0}` and a solution exists, there are infinitely many. -/
theorem fundamental_linear_equation {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (L : X →ₗ[ℝ] Y) (y : Y) :
    ((∃ x, L x = y) ↔ y ∈ LinearMap.range L) ∧
    (∀ x₀ : X, L x₀ = y → {x | L x = y} = {x | ∃ z ∈ LinearMap.ker L, x = x₀ + z}) ∧
    ((∃ x, L x = y) → ((∃! x, L x = y) ↔ (LinearMap.ker L : Set X) = {0})) ∧
    ((LinearMap.ker L : Set X) ≠ {0} → (∃ x, L x = y) → {x | L x = y}.Infinite) :=
  LinearSystems.fundamental_linear_equation L y

set_option linter.flexible false in
/-- `l02:ex:fundamental` With `A` of `l02:ex:nullrange3`: for `y = (1, 1, 2)`, `1 + 1 - 2 = 0` so
`y ∈ ℛ(A)`; `y` is the first column, `x₀ = e₁` solves it, the solutions are
`{e₁ + t(1, 1, -1) | t ∈ ℝ}`, a line not through the origin, and `t = 1` gives `(2, 1, -1)` with
`A(2, 1, -1) = (1, 1, 2)`. For `y = (1, 1, 1)`, `1 + 1 - 1 = 1 ≠ 0`, so `y ∉ ℛ(A)` and no `x` solves
`Ax = y`; row reduction gives the equivalent system `x₁ + x₂ + 2x₃ = 1`, `x₂ + x₃ = 0`,
`x₂ + x₃ = -1`. Uniqueness never holds for this `A`, whatever `y` is. -/
theorem fundamental_three_cases_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 2; 1, 2, 3; 2, 3, 5]
    let y₁ : Fin 3 → ℝ := ![1, 1, 2]
    let y₂ : Fin 3 → ℝ := ![1, 1, 1]
    let x₀ : Fin 3 → ℝ := ![1, 0, 0]
    y₁ 0 + y₁ 1 - y₁ 2 = 0 ∧ y₁ ∈ LinearMap.range A.mulVecLin ∧
    (fun i => A i 0) = y₁ ∧ A *ᵥ x₀ = y₁ ∧
    {x | A *ᵥ x = y₁} = {x | ∃ t : ℝ, x = x₀ + t • ![1, 1, -1]} ∧
    (0 : Fin 3 → ℝ) ∉ {x | ∃ t : ℝ, x = x₀ + t • ![1, 1, -1]} ∧
    x₀ + (1 : ℝ) • ![1, 1, -1] = ![2, 1, -1] ∧ A *ᵥ ![2, 1, -1] = y₁ ∧
    y₂ 0 + y₂ 1 - y₂ 2 = 1 ∧ y₂ ∉ LinearMap.range A.mulVecLin ∧ (∀ x, A *ᵥ x ≠ y₂) ∧
    (∀ x : Fin 3 → ℝ,
      A *ᵥ x = y₂ ↔ x 0 + x 1 + 2 * x 2 = 1 ∧ x 1 + x 2 = 0 ∧ x 1 + x 2 = -1) ∧
    ∀ y : Fin 3 → ℝ, ¬∃! x, A *ᵥ x = y := by
  intro A y₁ y₂ x₀
  have hR := ch02c_A3_range
  have hy₂ : y₂ ∉ LinearMap.range A.mulVecLin := by
    intro h
    have h' : y₂ ∈ (LinearMap.range A.mulVecLin : Set (Fin 3 → ℝ)) := h
    rw [hR] at h'
    have h' : y₂ 0 + y₂ 1 - y₂ 2 = 0 := h'
    simp [y₂] at h'
  have hy₁ : y₁ ∈ LinearMap.range A.mulVecLin := by
    have h' : y₁ ∈ (LinearMap.range A.mulVecLin : Set (Fin 3 → ℝ)) := by
      rw [hR]; change _ = _; simp [y₁]; norm_num
    exact h'
  refine ⟨by simp [y₁]; norm_num, hy₁, ?_, ?_, ?_, ?_, ?_, ?_, by simp [y₂], hy₂,
    fun x hx => hy₂ ⟨x, hx⟩, fun x => ?_, fun y => ?_⟩
  · ext i; fin_cases i <;> simp [A, y₁]
  · rw [ch02c_A3_mulVec]; ext i; fin_cases i <;> simp [x₀, y₁]
  · ext x
    change A *ᵥ x = y₁ ↔ ∃ t : ℝ, x = x₀ + t • ![1, 1, -1]
    rw [ch02c_A3_mulVec]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [y₁] at h0 h1 h2
      refine ⟨-x 2, ?_⟩
      ext i; fin_cases i <;> simp [x₀] <;> linarith
    · rintro ⟨t, rfl⟩
      ext i; fin_cases i <;> simp [x₀, y₁] <;> ring
  · rintro ⟨t, ht⟩
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [x₀] at h0 h1
    linarith
  · ext i; fin_cases i <;> simp [x₀]; norm_num
  · rw [ch02c_A3_mulVec]; ext i; fin_cases i <;> simp [y₁] <;> norm_num
  · rw [ch02c_A3_mulVec]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp [y₂] at h0 h1 h2
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h0, h1, h2⟩
      exfalso
      linarith
  · rintro ⟨x, hx, huniq⟩
    have hv : A *ᵥ (x + ![1, 1, -1]) = y := by
      rw [mulVec_add, hx]
      have : A *ᵥ ![1, 1, -1] = 0 := by
        rw [ch02c_A3_mulVec]; ext i; fin_cases i <;> simp <;> norm_num
      rw [this, add_zero]
    have := congrFun (huniq _ hv) 0
    simp at this

set_option linter.flexible false in
/-- `l02:ex:control` The forward-Euler cart `A = [1 1; 0 1]`, `B = (0, 1)`: `AB = (1, 1)`,
`A²B = A(1, 1) = (2, 1)`, `A³ = [1 3; 0 1]`, `𝒞₃ = [B AB A²B] = [0 1 2; 1 1 1]`; its rows are not
proportional, `rank 𝒞₃ = 2 = n`, and every initial state can be brought to rest at the origin in
three steps. For `x(0) = (1, 0)` the target is `-A³x(0) = (-1, 0)`; steering to `0` in three steps
means `𝒞₃(u(2), u(1), u(0)) = (-1, 0)`, whose solutions are `(1, -1, 0) + a(1, -2, 1)`, `a ∈ ℝ`
(infinitely many); `𝒩(𝒞₃) = span{(1, -2, 1)}` has dimension `3 - 2 = 1`; with `a = 0`,
`x(1) = (1, 0)`, `x(2) = (1, -1)`, `x(3) = (0, 0)`.
DECISION: `𝒞₃` is `ctrbMatrixN A B 3` read as a `2 × 3` array (columns `(k, 0)`); inputs are
sequences `ℕ → ℝ¹`, states `dtState` (standing assumption `l02:standing:916`). -/
theorem cart_steering_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let 𝒞₃ : Matrix (Fin 2) (Fin 3) ℝ := !![0, 1, 2; 1, 1, 1]
    let u₀ : ℕ → Fin 1 → ℝ := fun t => if t = 0 then ![0] else if t = 1 then ![-1] else ![1]
    A * B = (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) ∧
    A ^ 2 * B = A * (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) ∧
    A * (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) = !![2; 1] ∧
    A ^ 3 = !![1, 3; 0, 1] ∧
    (∀ (i : Fin 2) (k : Fin 3), ctrbMatrixN A B 3 i (k, 0) = 𝒞₃ i k) ∧
    LinearIndependent ℝ ![𝒞₃ 0, 𝒞₃ 1] ∧ 𝒞₃.rank = 2 ∧
    (∀ x₀ : Fin 2 → ℝ, ∃ u : ℕ → Fin 1 → ℝ, dtState A B x₀ u 3 = 0) ∧
    -(A ^ 3 *ᵥ ![1, 0]) = ![-1, 0] ∧
    (∀ u : ℕ → Fin 1 → ℝ,
      dtState A B ![1, 0] u 3 = 0 ↔ 𝒞₃ *ᵥ ![u 2 0, u 1 0, u 0 0] = ![-1, 0]) ∧
    (∀ w : Fin 3 → ℝ, 𝒞₃ *ᵥ w = ![-1, 0] ↔ ∃ a : ℝ, w = ![1, -1, 0] + a • ![1, -2, 1]) ∧
    {w : Fin 3 → ℝ | 𝒞₃ *ᵥ w = ![-1, 0]}.Infinite ∧
    LinearMap.ker 𝒞₃.mulVecLin = Submodule.span ℝ {![1, -2, 1]} ∧
    (Module.rank ℝ (LinearMap.ker 𝒞₃.mulVecLin)).toENat = 3 - 2 ∧
    dtState A B ![1, 0] u₀ 1 = ![1, 0] ∧ dtState A B ![1, 0] u₀ 2 = ![1, -1] ∧
    dtState A B ![1, 0] u₀ 3 = ![0, 0] := by
  intro A B 𝒞₃ u₀
  have hA : ∀ v : Fin 2 → ℝ, A *ᵥ v = ![v 0 + v 1, v 1] := by
    intro v; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hB : ∀ w : Fin 1 → ℝ, B *ᵥ w = ![0, w 0] := by
    intro w; ext i; fin_cases i <;> simp [B, mulVec, dotProduct]
  have hC : ∀ w : Fin 3 → ℝ, 𝒞₃ *ᵥ w = ![w 1 + 2 * w 2, w 0 + w 1 + w 2] := by
    intro w; ext i; fin_cases i <;> simp [𝒞₃, mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : ∀ (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      dtState A B x₀ u 1 = ![x₀ 0 + x₀ 1, x₀ 1 + u 0 0] := by
    intro x₀ u
    simp only [dtState, hA, hB]
    ext i; fin_cases i <;> simp
  have h2 : ∀ (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      dtState A B x₀ u 2 = ![x₀ 0 + 2 * x₀ 1 + u 0 0, x₀ 1 + u 0 0 + u 1 0] := by
    intro x₀ u
    rw [show dtState A B x₀ u 2 = A *ᵥ dtState A B x₀ u 1 + B *ᵥ u 1 from rfl, h1, hA, hB]
    ext i; fin_cases i <;> simp; ring
  have h3 : ∀ (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      dtState A B x₀ u 3 = ![x₀ 0 + 3 * x₀ 1 + 2 * u 0 0 + u 1 0,
        x₀ 1 + u 0 0 + u 1 0 + u 2 0] := by
    intro x₀ u
    rw [show dtState A B x₀ u 3 = A *ᵥ dtState A B x₀ u 2 + B *ᵥ u 2 from rfl, h2, hA, hB]
    ext i; fin_cases i <;> simp; ring
  have hAB : A * B = (!![1; 1] : Matrix (Fin 2) (Fin 1) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hA2 : A ^ 2 = !![1, 2; 0, 1] := by
    rw [pow_two, Matrix.mul_fin_two]; norm_num
  have hA3 : A ^ 3 = !![1, 3; 0, 1] := by
    rw [pow_succ, hA2, Matrix.mul_fin_two]; norm_num
  have hind : LinearIndependent ℝ ![𝒞₃ 0, 𝒞₃ 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [𝒞₃] at h0 h1
    constructor <;> linarith
  have hsol : ∀ w : Fin 3 → ℝ,
      𝒞₃ *ᵥ w = ![-1, 0] ↔ ∃ a : ℝ, w = ![1, -1, 0] + a • ![1, -2, 1] := by
    intro w
    rw [hC]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      refine ⟨w 2, ?_⟩
      ext i; fin_cases i <;> simp <;> linarith
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp <;> ring
  have hker : LinearMap.ker 𝒞₃.mulVecLin = Submodule.span ℝ {![1, -2, 1]} := by
    ext w
    rw [LinearMap.mem_ker, mulVecLin_apply, hC, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      refine ⟨w 2, ?_⟩
      ext i; fin_cases i <;> simp <;> linarith
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp <;> ring
  refine ⟨hAB, by rw [pow_two, Matrix.mul_assoc, hAB], ?_, hA3, fun i k => ?_, hind, ?_,
    fun x₀ => ?_, ?_,
    fun u => ?_, hsol, ?_, hker, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · fin_cases i <;> fin_cases k <;>
      simp [ctrbMatrixN, 𝒞₃, hA2, B, Matrix.mul_apply, Fin.sum_univ_two, A]
  · have hrow : 𝒞₃.row = ![𝒞₃ 0, 𝒞₃ 1] := by
      ext i j; fin_cases i <;> rfl
    rw [← hrow] at hind
    simpa using hind.rank_matrix
  · refine ⟨fun t => if t = 0 then ![0] else if t = 1 then ![-(x₀ 0 + 3 * x₀ 1)]
      else ![x₀ 0 + 2 * x₀ 1], ?_⟩
    rw [h3]
    ext i; fin_cases i <;> simp; ring
  · rw [hA3]; ext i; fin_cases i <;> simp
  · rw [h3, hC]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
  · have : {w : Fin 3 → ℝ | 𝒞₃ *ᵥ w = ![-1, 0]} =
        Set.range fun a : ℝ => ![1, -1, 0] + a • ![1, -2, 1] := by
      ext w
      rw [Set.mem_range]
      exact (hsol w).trans ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
    rw [this]
    refine Set.infinite_range_of_injective fun a b hab => ?_
    have := congrFun hab 2
    simpa using this
  · rw [hker, ← Module.finrank_eq_rank, finrank_span_singleton]
    · rw [Cardinal.toENat_nat]; rfl
    · intro h; simpa using congrFun h 0
  · rw [h1]; ext i; fin_cases i <;> simp [u₀]
  · rw [h2]; ext i; fin_cases i <;> simp [u₀]
  · rw [h3]; ext i; fin_cases i <;> simp [u₀]

set_option linter.flexible false in
/-- `l02:ex:observ` The cart `A = [1 1; 0 1]`, `N = 2`. Position sensor `C = [1 0]`: `CA = [1 1]`,
`𝒪₂ = [1 0; 1 1]` is invertible (determinant `1`), its null space is `{0}`, and two readings
determine the state, with `y(0) = x₁(0)`, `y(1) = x₁(0) + x₂(0)`, `x₂(0) = y(1) - y(0)`. Velocity
sensor `C = [0 1]`: `CA = [0 1]`, `𝒪₂ = [0 1; 0 1]`, `𝒩(𝒪₂) = span{e₁} ≠ {0}`; initial states
differing by a multiple of `e₁` give identical measurements, `CAᵗ = [0 1]` for every `t`, and no
number of readings reveals the initial position.
DECISION: `𝒪₂` is `obsMatrixN A C 2` read as a `2 × 2` array (rows `(k, 0)`); measurements are
`y(t) = CAᵗx(0)`; "two readings determine the state" is `ObservableIn A C 2`, "never reveal" is
`¬ObservableIn A C N` for every `N`. -/
theorem cart_sensor_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let Cp : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Cv : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let Op : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    let Ov : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 1]
    Cp * A = !![1, 1] ∧ (∀ (k j : Fin 2), obsMatrixN A Cp 2 (k, 0) j = Op k j) ∧
    Op.det = 1 ∧ (LinearMap.ker Op.mulVecLin : Set (Fin 2 → ℝ)) = {0} ∧
    (∀ x₀ : Fin 2 → ℝ, (Cp *ᵥ x₀) 0 = x₀ 0 ∧ (Cp *ᵥ (A *ᵥ x₀)) 0 = x₀ 0 + x₀ 1 ∧
      x₀ 1 = (Cp *ᵥ (A *ᵥ x₀)) 0 - (Cp *ᵥ x₀) 0) ∧
    ObservableIn A Cp 2 ∧
    Cv * A = !![0, 1] ∧ (∀ (k j : Fin 2), obsMatrixN A Cv 2 (k, 0) j = Ov k j) ∧
    LinearMap.ker Ov.mulVecLin = Submodule.span ℝ {![1, 0]} ∧
    (LinearMap.ker Ov.mulVecLin : Set (Fin 2 → ℝ)) ≠ {0} ∧
    (∀ (x₀ : Fin 2 → ℝ) (c : ℝ) (t : ℕ),
      Cv *ᵥ (A ^ t *ᵥ (x₀ + c • ![1, 0])) = Cv *ᵥ (A ^ t *ᵥ x₀)) ∧
    (∀ t : ℕ, Cv * A ^ t = !![0, 1]) ∧
    ∀ N : ℕ, ¬ObservableIn A Cv N := by
  intro A Cp Cv Op Ov
  have hCpA : Cp * A = !![1, 1] := by
    ext i j; fin_cases i; fin_cases j <;> simp [A, Cp, Matrix.mul_apply, Fin.sum_univ_two]
  have hCvA : Cv * A = !![0, 1] := by
    ext i j; fin_cases i; fin_cases j <;> simp [A, Cv, Matrix.mul_apply, Fin.sum_univ_two]
  have hCvAt : ∀ t : ℕ, Cv * A ^ t = !![0, 1] := by
    intro t
    induction t with
    | zero => simp [Cv]
    | succ t ih => rw [pow_succ, ← Matrix.mul_assoc, ih]; exact hCvA
  have hCv : ∀ (t : ℕ) (v : Fin 2 → ℝ), Cv *ᵥ (A ^ t *ᵥ v) = ![v 1] := by
    intro t v
    rw [mulVec_mulVec, hCvAt]
    ext i; fin_cases i; simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hCp : ∀ v : Fin 2 → ℝ, Cp *ᵥ v = ![v 0] := by
    intro v; ext i; fin_cases i; simp [Cp, mulVec, dotProduct, Fin.sum_univ_two]
  have hAv : ∀ v : Fin 2 → ℝ, A *ᵥ v = ![v 0 + v 1, v 1] := by
    intro v; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hOv : ∀ v : Fin 2 → ℝ, Ov *ᵥ v = ![v 1, v 1] := by
    intro v; ext i; fin_cases i <;> simp [Ov, mulVec, dotProduct, Fin.sum_univ_two]
  have hOvker : LinearMap.ker Ov.mulVecLin = Submodule.span ℝ {![1, 0]} := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, hOv, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h0 := congrFun h 0
      simp at h0
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp [h0]
    · rintro ⟨a, rfl⟩
      ext i; fin_cases i <;> simp
  refine ⟨hCpA, fun k j => ?_, by simp [Op, Matrix.det_fin_two_of], ?_, fun x₀ => ?_, ?_, hCvA,
    fun k j => ?_, hOvker, ?_, fun x₀ c t => ?_, hCvAt, fun N h => ?_⟩
  · fin_cases k <;> fin_cases j <;>
      simp [obsMatrixN, Op, Cp, A, vecMul, dotProduct, Fin.sum_univ_two]
  · ext v
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_singleton_iff]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Op, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith
    · rintro rfl
      exact mulVec_zero _
  · rw [hAv, hCp, hCp]
    simp
  · intro x x' h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    simp only [pow_zero, one_mulVec, pow_one, hCp, hAv] at h0 h1
    have e0 := congrFun h0 0
    have e1 := congrFun h1 0
    simp at e0 e1
    ext i; fin_cases i <;> simp <;> linarith
  · fin_cases k <;> fin_cases j <;>
      simp [obsMatrixN, Ov, Cv, A, vecMul, dotProduct, Fin.sum_univ_two]
  · intro h
    have hm : (![1, 0] : Fin 2 → ℝ) ∈ (LinearMap.ker Ov.mulVecLin : Set (Fin 2 → ℝ)) := by
      rw [hOvker]
      exact Submodule.mem_span_singleton_self _
    rw [h] at hm
    have := congrFun hm 0
    simp at this
  · rw [hCv, hCv]
    simp
  · have := h 0 ![1, 0] (fun t _ => by rw [hCv, hCv]; simp)
    have := congrFun this 0
    simp at this

/-! ### Operator norms -/

/-- `l02:def:opnorm` For norms `NX` on `X` and `NY` on `Y` and linear `L`, the induced operator norm
`sup_{x ≠ 0} NY(Lx)/NX(x)` (`inducedOpNorm`, unfolded) equals
`sup_{NX(x) = 1} NY(Lx)`; `L` is bounded (`IsBounded NX NY L`) iff it is finite.
DECISION: values in `[0, ∞]` (approved `inducedOpNorm`); "bounded" is the approved predicate
`IsBounded NX NY L := inducedOpNorm NX NY L < ⊤`. -/
theorem inducedOpNorm_spec {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (NX : X → ℝ) (NY : Y → ℝ) (hNX : IsNorm NX) (hNY : IsNorm NY)
    (L : X →ₗ[ℝ] Y) :
    inducedOpNorm NX NY L = ⨆ (x : X) (_ : x ≠ 0), ENNReal.ofReal (NY (L x) / NX x) ∧
      inducedOpNorm NX NY L = ⨆ (x : X) (_ : NX x = 1), ENNReal.ofReal (NY (L x)) := by
  refine ⟨rfl, le_antisymm (iSup₂_le fun x hx => ?_) (iSup₂_le fun x hx => ?_)⟩
  · have hpos : 0 < NX x := lt_of_le_of_ne (hNX.1 x) (fun h => hx ((hNX.2.1 x).1 h.symm))
    have hu : NX ((NX x)⁻¹ • x) = 1 := by
      rw [hNX.2.2.1, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    refine le_iSup₂_of_le (f := fun x (_ : NX x = 1) => ENNReal.ofReal (NY (L x)))
      ((NX x)⁻¹ • x) hu (le_of_eq ?_)
    rw [map_smul, hNY.2.2.1, abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      rw [(hNX.2.1 0).2 rfl] at hx
      exact zero_ne_one hx
    refine le_iSup₂_of_le (f := fun x (_ : x ≠ 0) => ENNReal.ofReal (NY (L x) / NX x)) x hx0
      (le_of_eq ?_)
    rw [hx, div_one]

/-- Helper (no book label, l02:pro:opnormprops): `NY (L x) ≤ ‖L‖ · NX x` in `[0, ∞]`, for any
linear `L` (bounded or not). -/
lemma ch02b_ofReal_le_mul {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] (NX : X → ℝ) (NY : Y → ℝ) (hNX : IsNorm NX) (hNY : IsNorm NY)
    (L : X →ₗ[ℝ] Y) (x : X) :
    ENNReal.ofReal (NY (L x)) ≤ inducedOpNorm NX NY L * ENNReal.ofReal (NX x) := by
  by_cases hx : x = 0
  · simp [hx, (hNY.2.1 0).2 rfl]
  have hpos : 0 < NX x := lt_of_le_of_ne (hNX.1 x) (fun h => hx ((hNX.2.1 x).1 h.symm))
  have h1 : ENNReal.ofReal (NY (L x) / NX x) ≤ inducedOpNorm NX NY L :=
    le_iSup₂ (f := fun x (_ : x ≠ 0) => ENNReal.ofReal (NY (L x) / NX x)) x hx
  calc ENNReal.ofReal (NY (L x))
      = ENNReal.ofReal (NY (L x) / NX x) * ENNReal.ofReal (NX x) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (hNY.1 _) hpos.le), div_mul_cancel₀ _ hpos.ne']
    _ ≤ inducedOpNorm NX NY L * ENNReal.ofReal (NX x) := by gcongr

/-- Helper (no book label, l02:pro:opnormprops): a bound `NY (f x) ≤ c · NX x` for all `x` bounds
the induced norm by `c`. -/
lemma ch02b_opNorm_le {X Y : Type*} [AddCommGroup X] [Module ℝ X] (NX : X → ℝ) (NY : Y → ℝ)
    (hNX : IsNorm NX) (f : X → Y) (c : ℝ≥0∞)
    (h : ∀ x, ENNReal.ofReal (NY (f x)) ≤ c * ENNReal.ofReal (NX x)) :
    inducedOpNorm NX NY f ≤ c := by
  refine iSup₂_le fun x hx => ?_
  have hpos : 0 < NX x := lt_of_le_of_ne (hNX.1 x) (fun h => hx ((hNX.2.1 x).1 h.symm))
  rw [ENNReal.ofReal_div_of_pos hpos]
  exact ENNReal.div_le_of_le_mul (h x)

/-- `l02:pro:opnormprops` For bounded linear `L, L' : X → Y`, `M : Y → Z` and `α ∈ ℝ`:
(i) `NY(Lx) ≤ ‖L‖ NX(x)`; (ii) `‖L + L'‖ ≤ ‖L‖ + ‖L'‖`; (iii) `‖αL‖ = |α| ‖L‖`;
(iv) `‖ML‖ ≤ ‖M‖ ‖L‖`; (v) `‖L‖ ≥ 0`, with `‖L‖ = 0` iff `L = 0`.
DECISION: "whenever the sums and compositions make sense" is built into the types; (ii)–(v) are
stated in `[0, ∞]`, (i) with the real value `(inducedOpNorm NX NY L).toReal` (finite since `L` is
bounded). -/
theorem inducedOpNorm_props {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (NX : X → ℝ) (NY : Y → ℝ) (NZ : Z → ℝ)
    (hNX : IsNorm NX)
    (hNY : IsNorm NY) (hNZ : IsNorm NZ) (L L' : X →ₗ[ℝ] Y) (M : Y →ₗ[ℝ] Z) (α : ℝ)
    (hL : IsBounded NX NY L) (hL' : IsBounded NX NY L')
    (hM : IsBounded NY NZ M) :
    (∀ x : X, NY (L x) ≤ (inducedOpNorm NX NY L).toReal * NX x) ∧
    inducedOpNorm NX NY ⇑(L + L') ≤ inducedOpNorm NX NY L + inducedOpNorm NX NY L' ∧
    inducedOpNorm NX NY ⇑(α • L) = ENNReal.ofReal |α| * inducedOpNorm NX NY L ∧
    inducedOpNorm NX NZ ⇑(M ∘ₗ L) ≤ inducedOpNorm NY NZ M * inducedOpNorm NX NY L ∧
    0 ≤ inducedOpNorm NX NY L ∧ (inducedOpNorm NX NY L = 0 ↔ L = 0) := by
  -- (ii)–(v) hold for all linear maps; only (i) uses boundedness (of `L`)
  have _ := hL'
  have _ := hM
  refine ⟨fun x => ?_, ?_, ?_, ?_, zero_le, ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
  · -- (i)
    have h := ch02b_ofReal_le_mul NX NY hNX hNY L x
    rw [← ENNReal.ofReal_toReal hL.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (hNX.1 x))).mp h
  · -- (ii)
    refine ch02b_opNorm_le NX NY hNX _ _ fun x => ?_
    calc ENNReal.ofReal (NY ((L + L') x))
        ≤ ENNReal.ofReal (NY (L x)) + ENNReal.ofReal (NY (L' x)) := by
          rw [← ENNReal.ofReal_add (hNY.1 _) (hNY.1 _), LinearMap.add_apply]
          exact ENNReal.ofReal_le_ofReal (hNY.2.2.2 _ _)
      _ ≤ inducedOpNorm NX NY L * ENNReal.ofReal (NX x) +
          inducedOpNorm NX NY L' * ENNReal.ofReal (NX x) :=
          add_le_add (ch02b_ofReal_le_mul NX NY hNX hNY L x)
            (ch02b_ofReal_le_mul NX NY hNX hNY L' x)
      _ = (inducedOpNorm NX NY L + inducedOpNorm NX NY L') * ENNReal.ofReal (NX x) :=
          (add_mul _ _ _).symm
  · -- (iii)
    simp only [inducedOpNorm, ENNReal.mul_iSup]
    refine iSup_congr fun x => iSup_congr fun _ => ?_
    rw [LinearMap.smul_apply, hNY.2.2.1, mul_div_assoc,
      ENNReal.ofReal_mul (abs_nonneg α)]
  · -- (iv)
    refine ch02b_opNorm_le NX NZ hNX _ _ fun x => ?_
    calc ENNReal.ofReal (NZ ((M ∘ₗ L) x))
        ≤ inducedOpNorm NY NZ M * ENNReal.ofReal (NY (L x)) :=
          ch02b_ofReal_le_mul NY NZ hNY hNZ M (L x)
      _ ≤ inducedOpNorm NY NZ M * (inducedOpNorm NX NY L * ENNReal.ofReal (NX x)) := by
          gcongr
          exact ch02b_ofReal_le_mul NX NY hNX hNY L x
      _ = inducedOpNorm NY NZ M * inducedOpNorm NX NY L * ENNReal.ofReal (NX x) :=
          (mul_assoc _ _ _).symm
  · -- (v), `‖L‖ = 0 → L = 0`
    refine LinearMap.ext fun x => ?_
    have h := ch02b_ofReal_le_mul NX NY hNX hNY L x
    rw [h0, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
    exact (hNY.2.1 _).1 (le_antisymm h (hNY.1 _))
  · -- (v), `L = 0 → ‖L‖ = 0`
    subst h0
    simp [inducedOpNorm, (hNY.2.1 0).2 rfl]

/-- `l02:pro:infnorm` With the `∞`-norm on `ℝⁿ` and `ℝᵐ`, the induced norm of `A ∈ ℝ^{m×n}` is the
maximum absolute row sum `max_i ∑_j |a_ij|`.
DECISION: the `∞`-norm is written out (`⨆ i, |x i|`, approved Ch. 1 convention), the maximum over
rows as `⨆ i` (`0` when `m = 0`). -/
theorem inducedOpNorm_infty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    inducedOpNorm (fun x : Fin n → ℝ => ⨆ j, |x j|) (fun y : Fin m → ℝ => ⨆ i, |y i|)
        (fun x => A *ᵥ x) =
      ENNReal.ofReal (⨆ i, ∑ j, |A i j|) :=
  LinearSystems.inducedOpNorm_infty A

/-- Helper (no book label, l02:ex:opnorm): a supremum over `Fin 2` is the larger of the two
values. -/
lemma ch02c_iSup_fin_two (f : Fin 2 → ℝ) : ⨆ i, f i = max (f 0) (f 1) := by
  apply le_antisymm
  · exact ciSup_le fun i => by fin_cases i <;> simp
  · exact max_le (le_ciSup (Finite.bddAbove_range f) 0) (le_ciSup (Finite.bddAbove_range f) 1)

/-- Helper (no book label, l02:ex:opnorm): if `NY (f x) ≤ c NX(x)` for every `x ≠ 0` (with
`NX x > 0`) and equality holds at some `x₀ ≠ 0`, the induced norm is `c`. -/
lemma ch02c_inducedOpNorm_eq_of_attained {X Y : Type*} [Zero X] (NX : X → ℝ) (NY : Y → ℝ)
    (f : X → Y) (c : ℝ) (hpos : ∀ x, x ≠ 0 → 0 < NX x) (hle : ∀ x, x ≠ 0 → NY (f x) ≤ c * NX x)
    (x₀ : X) (hx₀ : x₀ ≠ 0) (hatt : NY (f x₀) = c * NX x₀) :
    inducedOpNorm NX NY f = ENNReal.ofReal c := by
  unfold inducedOpNorm
  apply le_antisymm
  · refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (hpos x hx)]
    exact hle x hx
  · refine le_iSup₂_of_le x₀ hx₀ (le_of_eq ?_)
    rw [hatt, mul_div_cancel_right₀ c (hpos x₀ hx₀).ne']

/-- `l02:ex:opnorm` For `A = [1 2; 0 3]`: row sums `3, 3`, so `‖A‖_∞ = 3`; column sums `1, 5`, so
`‖A‖₁ = 5`; `AᵀA = [1 2; 2 13]` has characteristic polynomial `λ² - 14λ + 9` with largest root
`7 + 2√10`, so `‖A‖₂ = √(7 + 2√10) ≈ 3.65`. For `x = (1, 1)`, `Ax = (3, 3)` and
`‖Ax‖_∞ = 3 = 3·1 = ‖A‖_∞‖x‖_∞`, `‖Ax‖₁ = 6 ≤ 5·2 = ‖A‖₁‖x‖₁`,
`‖Ax‖₂ = 3√2 ≈ 4.24 ≤ 3.65·√2 ≈ 5.16 ≈ ‖A‖₂‖x‖₂`; the first is tight, the others strict.
DECISION: `≈` to two decimals is `|a - b| < 0.005`; `3.65 · √2 ≈ 5.16` is stated for the exact
`‖A‖₂√2`. -/
theorem three_norms_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 3]
    let n₁ : (Fin 2 → ℝ) → ℝ := fun x => ∑ i, |x i|
    let n₂ : (Fin 2 → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
    let nInf : (Fin 2 → ℝ) → ℝ := fun x => ⨆ i, |x i|
    let x : Fin 2 → ℝ := ![1, 1]
    (∑ j, |A 0 j|) = 1 + 2 ∧ (1 + 2 : ℝ) = 3 ∧ (∑ j, |A 1 j|) = 0 + 3 ∧ (0 + 3 : ℝ) = 3 ∧
    inducedOpNorm nInf nInf (fun v => A *ᵥ v) = 3 ∧
    (∑ i, |A i 0|) = 1 ∧ (∑ i, |A i 1|) = 5 ∧ inducedOpNorm n₁ n₁ (fun v => A *ᵥ v) = 5 ∧
    Aᵀ * A = !![1, 2; 2, 13] ∧
    (Aᵀ * A).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 14 * Polynomial.X + Polynomial.C 9 ∧
    (Aᵀ * A).charpoly.eval (7 + 2 * Real.sqrt 10) = 0 ∧
    (∀ r : ℝ, (Aᵀ * A).charpoly.eval r = 0 → r ≤ 7 + 2 * Real.sqrt 10) ∧
    inducedOpNorm n₂ n₂ (fun v => A *ᵥ v) = ENNReal.ofReal (Real.sqrt (7 + 2 * Real.sqrt 10)) ∧
    |Real.sqrt (7 + 2 * Real.sqrt 10) - 3.65| < 0.005 ∧
    A *ᵥ x = ![3, 3] ∧
    nInf (A *ᵥ x) = 3 ∧ nInf x = 1 ∧ nInf (A *ᵥ x) = 3 * nInf x ∧
    n₁ (A *ᵥ x) = 6 ∧ n₁ x = 2 ∧ n₁ (A *ᵥ x) ≤ 5 * n₁ x ∧ n₁ (A *ᵥ x) < 5 * n₁ x ∧
    n₂ (A *ᵥ x) = 3 * Real.sqrt 2 ∧ |3 * Real.sqrt 2 - 4.24| < 0.005 ∧ n₂ x = Real.sqrt 2 ∧
    n₂ (A *ᵥ x) ≤ Real.sqrt (7 + 2 * Real.sqrt 10) * n₂ x ∧
    n₂ (A *ᵥ x) < Real.sqrt (7 + 2 * Real.sqrt 10) * n₂ x ∧
    |Real.sqrt (7 + 2 * Real.sqrt 10) * Real.sqrt 2 - 5.16| < 0.005 := by
  intro A n₁ n₂ nInf x
  set s := Real.sqrt 10 with hs_def
  have hs : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 10
  have hs1 : 3.16 < s := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : s < 3.165 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set l := 7 + 2 * s with hl_def
  have hl : l ^ 2 - 14 * l + 9 = 0 := by rw [hl_def]; linear_combination 4 * hs
  have hl0 : 0 ≤ l := by rw [hl_def]; positivity
  have hAv : ∀ v : Fin 2 → ℝ, A *ᵥ v = ![v 0 + 2 * v 1, 3 * v 1] := by
    intro v; ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  have hn₁ : ∀ v : Fin 2 → ℝ, n₁ v = |v 0| + |v 1| := fun v => Fin.sum_univ_two _
  have hnInf : ∀ v : Fin 2 → ℝ, nInf v = max |v 0| |v 1| :=
    fun v => ch02c_iSup_fin_two fun i => |v i|
  have hdot : ∀ v : Fin 2 → ℝ, v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 := fun v => Fin.sum_univ_two _
  have hne : ∀ v : Fin 2 → ℝ, v ≠ 0 → v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    intro v hv
    by_contra h
    simp only [ne_eq, not_or, not_not] at h
    exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
  have hAtA : Aᵀ * A = !![1, 2; 2, 13] := by
    rw [show Aᵀ = !![1, 0; 2, 3] by ext i j; fin_cases i <;> fin_cases j <;> rfl,
      show A = !![1, 2; 0, 3] from rfl, Matrix.mul_fin_two]
    norm_num
  have hcp : (Aᵀ * A).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 14 * Polynomial.X + Polynomial.C 9 := by
    rw [hAtA, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    norm_num
  have hAx : A *ᵥ x = ![3, 3] := by
    rw [hAv]; ext i; fin_cases i <;> simp [x]; norm_num
  have hsqrt2 : Real.sqrt 18 = 3 * Real.sqrt 2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hn₂Ax : n₂ (A *ᵥ x) = 3 * Real.sqrt 2 := by
    change Real.sqrt ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) = _
    rw [hdot, hAx, ← hsqrt2]
    norm_num
  have hn₂x : n₂ x = Real.sqrt 2 := by
    change Real.sqrt (x ⬝ᵥ x) = _
    rw [hdot]
    norm_num [x]
  have h3l : 3 < Real.sqrt l := (Real.lt_sqrt (by norm_num)).2 (by nlinarith)
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h21 : 1.414 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h22 : Real.sqrt 2 < 1.415 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_, ?_, hAtA, hcp, ?_, fun r hr => ?_, ?_, ?_,
    hAx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hn₂Ax, ?_, hn₂x, ?_, ?_, ?_⟩
  · simp [A, Fin.sum_univ_two]
  · simp [A, Fin.sum_univ_two]
  · rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    refine ch02c_inducedOpNorm_eq_of_attained nInf nInf _ 3 (fun v hv => ?_) (fun v _ => ?_)
      x (fun h => by simpa [x] using congrFun h 0) ?_
    · rw [hnInf]
      rcases hne v hv with h | h
      · exact (abs_pos.2 h).trans_le (le_max_left _ _)
      · exact (abs_pos.2 h).trans_le (le_max_right _ _)
    · rw [hnInf, hnInf, hAv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := abs_add_le (v 0) (2 * v 1)
      have h2 : |2 * v 1| = 2 * |v 1| := by rw [abs_mul]; norm_num
      have h3 : |3 * v 1| = 3 * |v 1| := by rw [abs_mul]; norm_num
      have h4 := le_max_left |v 0| |v 1|
      have h5 := le_max_right |v 0| |v 1|
      rw [h3]
      exact max_le (by linarith) (by linarith)
    · rw [hAx, hnInf, hnInf]
      norm_num [x]
  · simp [A, Fin.sum_univ_two]
  · simp [A, Fin.sum_univ_two]
    norm_num
  · rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by simp]
    refine ch02c_inducedOpNorm_eq_of_attained n₁ n₁ _ 5 (fun v hv => ?_) (fun v _ => ?_)
      ![0, 1] (fun h => by simpa using congrFun h 1) ?_
    · rw [hn₁]
      rcases hne v hv with h | h
      · have := abs_pos.2 h; positivity
      · have := abs_pos.2 h; positivity
    · rw [hn₁, hn₁, hAv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := abs_add_le (v 0) (2 * v 1)
      have h2 : |2 * v 1| = 2 * |v 1| := by rw [abs_mul]; norm_num
      have h3 : |3 * v 1| = 3 * |v 1| := by rw [abs_mul]; norm_num
      rw [h3]
      linarith [abs_nonneg (v 0), abs_nonneg (v 1)]
    · rw [hn₁, hn₁, hAv]
      norm_num
  · rw [hcp]
    simp
    linear_combination 4 * hs
  · rw [hcp] at hr
    simp at hr
    nlinarith
  · refine ch02c_inducedOpNorm_eq_of_attained n₂ n₂ _ (Real.sqrt l) (fun v hv => ?_)
      (fun v _ => ?_) ![2, l - 1] (fun h => by simpa using congrFun h 0) ?_
    · change 0 < Real.sqrt (v ⬝ᵥ v)
      rw [hdot]
      apply Real.sqrt_pos.2
      rcases hne v hv with h | h
      · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg (v 1)]
      · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg (v 0)]
    · change Real.sqrt ((A *ᵥ v) ⬝ᵥ (A *ᵥ v)) ≤ Real.sqrt l * Real.sqrt (v ⬝ᵥ v)
      rw [← Real.sqrt_mul hl0, hdot, hdot, hAv]
      apply Real.sqrt_le_sqrt
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hQ : (l - 1) * (l * (v 0 * v 0 + v 1 * v 1) -
          ((v 0 + 2 * v 1) * (v 0 + 2 * v 1) + 3 * v 1 * (3 * v 1))) =
          ((l - 1) * v 0 - 2 * v 1) ^ 2 := by
        linear_combination (v 1 * v 1) * hl
      have hl1 : 0 < l - 1 := by rw [hl_def]; linarith
      have := (mul_nonneg_iff_of_pos_left hl1).1 (hQ ▸ sq_nonneg _)
      linarith
    · change Real.sqrt ((A *ᵥ ![2, l - 1]) ⬝ᵥ (A *ᵥ ![2, l - 1])) =
        Real.sqrt l * Real.sqrt (![2, l - 1] ⬝ᵥ ![2, l - 1])
      rw [← Real.sqrt_mul hl0, hdot, hdot, hAv]
      congr 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hl1 : 0 < l - 1 := by rw [hl_def]; linarith
      have hQ : (l - 1) * (l * (2 * 2 + (l - 1) * (l - 1)) -
          ((2 + 2 * (l - 1)) * (2 + 2 * (l - 1)) + 3 * (l - 1) * (3 * (l - 1)))) = 0 := by
        linear_combination ((l - 1) * (l - 1)) * hl
      rcases mul_eq_zero.1 hQ with h | h
      · linarith
      · linarith
  · rw [abs_sub_lt_iff]
    have hlo : 3.645 < Real.sqrt l := (Real.lt_sqrt (by norm_num)).2 (by rw [hl_def]; nlinarith)
    have hhi : Real.sqrt l < 3.655 := (Real.sqrt_lt' (by norm_num)).2 (by rw [hl_def]; nlinarith)
    constructor <;> linarith
  · rw [hAx, hnInf]; norm_num
  · rw [hnInf]; norm_num [x]
  · rw [hAx, hnInf, hnInf]; norm_num [x]
  · rw [hAx, hn₁]; norm_num
  · rw [hn₁]; norm_num [x]
  · rw [hAx, hn₁, hn₁]; norm_num [x]
  · rw [hAx, hn₁, hn₁]; norm_num [x]
  · rw [abs_sub_lt_iff]
    constructor <;> linarith
  · rw [hn₂Ax, hn₂x]
    exact mul_le_mul_of_nonneg_right h3l.le hsqrt2pos.le
  · rw [hn₂Ax, hn₂x]
    exact mul_lt_mul_of_pos_right h3l hsqrt2pos
  · rw [← Real.sqrt_mul hl0, abs_sub_lt_iff]
    have hlo : 5.155 < Real.sqrt (l * 2) :=
      (Real.lt_sqrt (by norm_num)).2 (by rw [hl_def]; nlinarith)
    have hhi : Real.sqrt (l * 2) < 5.165 :=
      (Real.sqrt_lt' (by norm_num)).2 (by rw [hl_def]; nlinarith)
    constructor <;> linarith

end LinearSystemsBook.Ch02

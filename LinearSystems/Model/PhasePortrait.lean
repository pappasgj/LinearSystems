/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.LinearODE
import LinearSystems.Foundations.MatrixFunction
import LinearSystems.Model.Linearization

/-!
# PhasePortrait

The phase portraits of planar systems: nodes, saddles, foci and centers.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 07 statements (`LinearSystemsBook/Ch07.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsStableNode` (book l07:def:node; module `Model/PhasePortrait`): the
origin is a stable node of `ẋ = Ax` (`A` real `2 × 2`): `A` has real eigenvalues `λ₁ ≠ λ₂`
(`χ_A = (X - λ₁)(X - λ₂)` over `ℝ`), both negative. -/
def IsStableNode (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
    A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
    l₁ < 0 ∧ l₂ < 0

/-- Dictionary entry `IsUnstableNode` (book l07:def:node; module `Model/PhasePortrait`): real
eigenvalues `λ₁ ≠ λ₂`, both positive. -/
def IsUnstableNode (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
    A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
    0 < l₁ ∧ 0 < l₂

/-- Dictionary entry `IsSaddle` (book l07:def:node; module `Model/PhasePortrait`): real
eigenvalues `λ₁ < 0 < λ₂`. -/
def IsSaddle (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ l₁ l₂ : ℝ, l₁ ≠ l₂ ∧
    A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂) ∧
    l₁ < 0 ∧ 0 < l₂

/-- Dictionary entry `IsStableFocus` (book l07:def:focus; module `Model/PhasePortrait`): `A` has
the eigenvalues `α ± iβ` with `β ≠ 0` (`χ_{toℂ A} = (X - (α + iβ))(X - (α - iβ))`) and `α < 0`. -/
def IsStableFocus (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ α β : ℝ, β ≠ 0 ∧
    (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) ∧ α < 0

/-- Dictionary entry `IsUnstableFocus` (book l07:def:focus; module `Model/PhasePortrait`):
eigenvalues `α ± iβ`, `β ≠ 0`, `α > 0`. -/
def IsUnstableFocus (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ α β : ℝ, β ≠ 0 ∧
    (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) ∧ 0 < α

/-- Dictionary entry `IsCenter` (book l07:def:focus; module `Model/PhasePortrait`): eigenvalues
`α ± iβ`, `β ≠ 0`, `α = 0`. -/
def IsCenter (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ α β : ℝ, β ≠ 0 ∧
    (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) ∧ α = 0

/-- Helper (no book label, l07:def:node): if `(X - r)(X - s) = (X - u)(X - v)` then `r ∈ {u, v}`. -/
lemma eq_or_eq_of_X_sub_C_mul_X_sub_C_eq {K : Type*} [Field K] {r s u v : K}
    (h : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s) =
      (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C v)) : r = u ∨ r = v := by
  have h1 := congrArg (Polynomial.eval r) h
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_self, zero_mul] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact Or.inl (sub_eq_zero.1 h2)
  · exact Or.inr (sub_eq_zero.1 h2)

/-- Helper (no book label, l07:def:node): if `χ_A = (X - a)(X - b) = (X - l₁)(X - l₂)` with
`a ≠ b`, then `{a, b} = {l₁, l₂}`. -/
lemma pair_eq_of_X_sub_C_mul_X_sub_C_eq {K : Type*} [Field K] {a b l₁ l₂ : K} (hab : a ≠ b)
    (h : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    (a = l₁ ∧ b = l₂) ∨ (a = l₂ ∧ b = l₁) := by
  have ha := eq_or_eq_of_X_sub_C_mul_X_sub_C_eq h
  have hb := eq_or_eq_of_X_sub_C_mul_X_sub_C_eq ((mul_comm _ _).trans h)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact Or.inl ⟨ha, hb⟩
  · exact Or.inr ⟨ha, hb⟩
  · exact absurd (ha.trans hb.symm) hab

/-- `l07:def:node` For `A ∈ ℝ^{2×2}` with real eigenvalues `λ₁ ≠ λ₂`, the origin is a stable
node if `λ₁, λ₂ < 0`, an unstable node if `λ₁, λ₂ > 0`, and a saddle if `λ₁ < 0 < λ₂`.
DECISION: "real eigenvalues `λ₁ ≠ λ₂`" is `χ_A = (X - λ₁)(X - λ₂)` over `ℝ`; the labels are
unordered, so the saddle condition reads `λ₁ < 0 < λ₂` or `λ₂ < 0 < λ₁`. -/
theorem node_spec (A : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (hne : l₁ ≠ l₂)
    (hA : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    (IsStableNode A ↔ l₁ < 0 ∧ l₂ < 0) ∧ (IsUnstableNode A ↔ 0 < l₁ ∧ 0 < l₂) ∧
    (IsSaddle A ↔ l₁ < 0 ∧ 0 < l₂ ∨ l₂ < 0 ∧ 0 < l₁) := by
  have key : ∀ a b : ℝ, a ≠ b →
      A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) →
      (a = l₁ ∧ b = l₂) ∨ (a = l₂ ∧ b = l₁) := fun a b hab h =>
    pair_eq_of_X_sub_C_mul_X_sub_C_eq hab (h.symm.trans hA)
  have hA' : A.charpoly = (Polynomial.X - Polynomial.C l₂) * (Polynomial.X - Polynomial.C l₁) :=
    hA.trans (mul_comm _ _)
  refine ⟨⟨?_, fun h => ⟨l₁, l₂, hne, hA, h.1, h.2⟩⟩, ⟨?_, fun h => ⟨l₁, l₂, hne, hA, h.1, h.2⟩⟩,
    ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, hab, h, ha, hb⟩
    rcases key a b hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · rintro ⟨a, b, hab, h, ha, hb⟩
    rcases key a b hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by assumption, by assumption⟩
  · rintro ⟨a, b, hab, h, ha, hb⟩
    rcases key a b hab h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (h | h)
    · exact ⟨l₁, l₂, hne, hA, h.1, h.2⟩
    · exact ⟨l₂, l₁, hne.symm, hA', h.1, h.2⟩

/-- Helper (no book label, l07:ex:saddle): a real root of `χ_A` has a real eigenvector. -/
lemma exists_eigenvector_of_charpoly_eval_eq_zero_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (l : ℝ)
    (h : A.charpoly.eval l = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ A *ᵥ v = l • v := by
  rw [Matrix.eval_charpoly] at h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  have hs : Matrix.scalar (Fin 2) l *ᵥ v = l • v := by
    rw [Matrix.scalar_apply]
    ext i
    simp [Matrix.mulVec_diagonal]
  rw [Matrix.sub_mulVec, hs, sub_eq_zero] at hv0
  exact hv0.symm

/-- Helper (no book label, l07:ex:saddle): `t ↦ e^{λt}` has derivative `λe^{λt}`. -/
lemma hasDerivAt_exp_const_mul (l t : ℝ) :
    HasDerivAt (fun s => Real.exp (l * s)) (l * Real.exp (l * t)) t := by
  have := ((hasDerivAt_id t).const_mul l).exp
  simp only [id, mul_one] at this
  rw [mul_comm]
  exact this

/-- Helper (no book label, l07:ex:saddle): along `ẋ = Ax`, with eigenpairs `(λ₁, v)`, `(λ₂, w)`
and `x(0) = av + bw`, `x(t) = ae^{λ₁t}v + be^{λ₂t}w`. -/
lemma eq_exp_smul_add_exp_smul_of_eigenvectors {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (l₁ l₂ : ℝ) (v
    w : Fin k → ℝ)
    (hv : A *ᵥ v = l₁ • v) (hw : A *ᵥ w = l₂ • w) (a b : ℝ) (x : ℝ → Fin k → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (h0 : x 0 = a • v + b • w) (t : ℝ) :
    x t = (a * Real.exp (l₁ * t)) • v + (b * Real.exp (l₂ * t)) • w := by
  have hzi := (zero_input A (x 0)).2.2
  have hy : ∀ s, HasDerivAt (fun s => (a * Real.exp (l₁ * s)) • v + (b * Real.exp (l₂ * s)) • w)
      (A *ᵥ ((a * Real.exp (l₁ * s)) • v + (b * Real.exp (l₂ * s)) • w)) s := by
    intro s
    have h1 := (((hasDerivAt_exp_const_mul l₁ s).const_mul a).smul_const v).add
      (((hasDerivAt_exp_const_mul l₂ s).const_mul b).smul_const w)
    have e : (a * (l₁ * Real.exp (l₁ * s))) • v + (b * (l₂ * Real.exp (l₂ * s))) • w =
        A *ᵥ ((a * Real.exp (l₁ * s)) • v + (b * Real.exp (l₂ * s)) • w) := by
      rw [mulVec_add, mulVec_smul, mulVec_smul, hv, hw, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [e] at h1
    exact h1
  rw [hzi x hx rfl t, hzi _ hy (by simp [h0]) t]

/-- `l07:ex:saddle` (part: every saddle) For every saddle, exactly one line of initial states
leads to the origin, and every initial state off that line (however close to it) produces a
trajectory that escapes to infinity.
DECISION: "a line" is a one-dimensional subspace; "escapes to infinity" is `x ⬝ x → ∞`. -/
theorem saddle_general (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsSaddle A) :
    ∃! L : Submodule ℝ (Fin 2 → ℝ), Module.finrank ℝ L = 1 ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
        (x 0 ∈ L → Tendsto x atTop (𝓝 0)) ∧
        (x 0 ∉ L → Tendsto (fun t => x t ⬝ᵥ x t) atTop atTop) := by
  obtain ⟨l₁, l₂, hne, hc, h1, h2⟩ := hA
  obtain ⟨v, hv0, hv⟩ := exists_eigenvector_of_charpoly_eval_eq_zero_fin_two A l₁ (by rw [hc]; simp)
  obtain ⟨w, hw0, hw⟩ := exists_eigenvector_of_charpoly_eval_eq_zero_fin_two A l₂ (by rw [hc]; simp)
  -- the eigenvectors are independent
  have hind : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h' := congrArg (A *ᵥ ·) hab
    simp only [mulVec_add, mulVec_smul, hv, hw, mulVec_zero] at h'
    have hb : (b * (l₂ - l₁)) • w = 0 := by
      have e : (b * (l₂ - l₁)) • w = a • l₁ • v + b • l₂ • w - l₁ • (a • v + b • w) := by
        module
      rw [e, h', hab, smul_zero, sub_zero]
    rcases smul_eq_zero.1 hb with hb | hb
    · have hb' : b = 0 := by
        rcases mul_eq_zero.1 hb with h | h
        · exact h
        · exact absurd (sub_eq_zero.1 h).symm hne
      subst hb'
      rw [zero_smul, add_zero, smul_eq_zero] at hab
      rcases hab with h | h
      · exact ⟨h, rfl⟩
      · exact absurd h hv0
    · exact absurd hb hw0
  set D := v 0 * w 1 - v 1 * w 0 with hDdef
  have hD : D ≠ 0 := by
    intro hD0
    have e1 := hind (w 1) (-(v 1)) (by
      ext i; fin_cases i <;> simp <;> linarith)
    have e2 := hind (w 0) (-(v 0)) (by
      ext i; fin_cases i <;> simp <;> linarith)
    apply hv0
    ext i
    fin_cases i
    · simpa using e2.2
    · simpa using e1.2
  -- coordinates
  let φ : (Fin 2 → ℝ) → ℝ := fun z => v 0 * z 1 - v 1 * z 0
  have hdec : ∀ z : Fin 2 → ℝ, z = ((z 0 * w 1 - z 1 * w 0) / D) • v + (φ z / D) • w := by
    intro z
    ext i
    fin_cases i <;> simp [φ] <;> field_simp <;> ring
  set L := Submodule.span ℝ {v}
  have hmem : ∀ z, z ∈ L ↔ φ z = 0 := by
    intro z
    constructor
    · intro hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      simp [φ]
      ring
    · intro hz
      rw [hdec z, hz, zero_div, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hrank : Module.finrank ℝ L = 1 := finrank_span_singleton hv0
  have hK : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hK
    apply hv0
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hprop : ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      (x 0 ∈ L → Tendsto x atTop (𝓝 0)) ∧
      (x 0 ∉ L → Tendsto (fun t => x t ⬝ᵥ x t) atTop atTop) := by
    intro x hx
    set a := (x 0 0 * w 1 - x 0 1 * w 0) / D
    set b := φ (x 0) / D
    have hsol := eq_exp_smul_add_exp_smul_of_eigenvectors A l₁ l₂ v w hv hw a b x hx (hdec (x 0))
    have he1 : Tendsto (fun t => Real.exp (l₁ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h1)
    have he2 : Tendsto (fun t => Real.exp (l₂ * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h2)
    constructor
    · intro h0
      have hb : b = 0 := by simp only [b]; rw [(hmem _).1 h0, zero_div]
      have hx' : ∀ t, x t = (a * Real.exp (l₁ * t)) • v := by
        intro t; rw [hsol t, hb]; simp
      rw [show x = fun t => (a * Real.exp (l₁ * t)) • v from funext hx']
      have := (he1.const_mul a).smul_const v
      simpa using this
    · intro h0
      have hb : b ≠ 0 := div_ne_zero (fun h => h0 ((hmem _).2 h)) hD
      have hφ : ∀ t, φ (x t) = b * D * Real.exp (l₂ * t) := by
        intro t
        rw [hsol t]
        simp [φ, hDdef]
        ring
      have hlow : ∀ t, (b * D) ^ 2 / (v 0 ^ 2 + v 1 ^ 2) * Real.exp (l₂ * t) ^ 2 ≤
          x t ⬝ᵥ x t := by
        intro t
        have hcs : φ (x t) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * (x t ⬝ᵥ x t) := by
          simp only [φ, dotProduct, Fin.sum_univ_two]
          nlinarith [sq_nonneg (v 0 * x t 0 + v 1 * x t 1)]
        rw [hφ t] at hcs
        rw [div_mul_eq_mul_div, div_le_iff₀ hK]
        nlinarith
      refine tendsto_atTop_mono hlow (Tendsto.const_mul_atTop ?_
        ((tendsto_pow_atTop two_ne_zero).comp he2))
      exact div_pos (by positivity) hK
  refine ⟨L, ⟨hrank, hprop⟩, fun L' ⟨hr', hP'⟩ => ?_⟩
  have hle : L' ≤ L := by
    intro z hz
    by_contra hzL
    have hd := (expm_deriv A).2.2.2.2 z
    have hT1 := (hP' _ hd.1).1 (by rw [hd.2]; exact hz)
    have hT2 := (hprop _ hd.1).2 (by rw [hd.2]; exact hzL)
    have hT3 : Tendsto (fun t => expm A t *ᵥ z ⬝ᵥ expm A t *ᵥ z) atTop (𝓝 (0 ⬝ᵥ 0)) :=
      ((continuous_id.dotProduct continuous_id).tendsto 0).comp hT1
    rw [zero_dotProduct] at hT3
    exact not_tendsto_nhds_of_tendsto_atTop hT2 0 hT3
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hr', hrank])

/-- Helper (no book label, l07:pro:polar): a continuous real function with values in `2πℤ` is
constant. -/
lemma eq_apply_zero_of_continuous_int_mul_two_pi (g : ℝ → ℝ) (hg : Continuous g)
    (hk : ∀ t, ∃ k : ℤ, g t = k * (2 * Real.pi)) (t : ℝ) : g t = g 0 := by
  choose k hk using hk
  have hkc : Continuous k := by
    have : Continuous fun t => ((k t : ℤ) : ℝ) := by
      have e : (fun t => ((k t : ℤ) : ℝ)) = fun t => g t / (2 * Real.pi) := by
        funext t
        rw [hk t, mul_div_cancel_right₀ _ (by positivity)]
      rw [e]
      exact hg.div_const _
    exact Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 this
  rw [hk t, hk 0, hkc.isConst_of_preconnectedSpace t 0]

/-- `l07:pro:polar` With `z₁ = r cos θ`, `z₂ = r sin θ`, `r = √(z₁² + z₂²)` and `θ` an angle of
`z` chosen to vary continuously along the trajectory: along every solution of `ż = J_r z`,
`z(0) ≠ 0`, `ṙ = αr` and `θ̇ = β`, hence `r(t) = e^{αt}r(0)` and `θ(t) = θ(0) + βt`.
DECISION: `J_r = [α -β; β α]` with `β ≠ 0` (the section's standing case, l07:lem:realjordan);
solutions on all of `ℝ`; "`θ = atan2(z₂, z₁)` up to a multiple of `2π`, varying continuously" is
any continuous `θ` with `z = r(cos θ, sin θ)` (equivalent, as `r > 0`); the existence of such
a `θ`, presupposed by the book, is stated. -/
theorem polar (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    (∀ t, HasDerivAt r (α * r t) t) ∧ (∀ t, r t = Real.exp (α * t) * r 0) ∧
    (∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) ∧
    ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) →
      (∀ t, HasDerivAt θ β t) ∧ ∀ t, θ t = θ 0 + β * t := by
  -- `β ≠ 0` is the section's standing case; the polar form holds for every `β`
  have _ := hβ
  intro r
  -- polar coordinates of `z(0)`
  set w : ℂ := ⟨z 0 0, z 0 1⟩
  have hw0 : w ≠ 0 := by
    intro h
    apply h0
    ext i
    fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hr0 : r 0 = ‖w‖ := by
    simp only [r, Complex.norm_eq_sqrt_sq_add_sq, w]
  have hr0pos : 0 < r 0 := by rw [hr0]; exact norm_pos_iff.2 hw0
  set θ₀ := Complex.arg w
  have hc0 : z 0 0 = r 0 * Real.cos θ₀ := by
    rw [Complex.cos_arg hw0, hr0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
  have hs0 : z 0 1 = r 0 * Real.sin θ₀ := by
    rw [Complex.sin_arg, hr0, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hw0)]
  -- the explicit solution
  let y : ℝ → Fin 2 → ℝ := fun t =>
    ![Real.exp (α * t) * r 0 * Real.cos (θ₀ + β * t),
      Real.exp (α * t) * r 0 * Real.sin (θ₀ + β * t)]
  have hy : ∀ t, HasDerivAt y (!![α, -β; β, α] *ᵥ y t) t := by
    intro t
    have he := (hasDerivAt_exp_const_mul α t).mul_const (r 0)
    have hθ : HasDerivAt (fun s => θ₀ + β * s) β t := by
      simpa using ((hasDerivAt_id t).const_mul β).const_add θ₀
    have hc := he.mul (hθ.cos)
    have hs := he.mul (hθ.sin)
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · refine hc.congr_deriv ?_
      simp [y, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · refine hs.congr_deriv ?_
      simp [y, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hy0 : y 0 = z 0 := by
    ext i
    fin_cases i
    · simp [y, hc0]
    · simp [y, hs0]
  have hzi := (zero_input !![α, -β; β, α] (z 0)).2.2
  have hzy : ∀ t, z t = y t := fun t => by rw [hzi z hz rfl t, hzi y hy hy0 t]
  have hrt : ∀ t, r t = Real.exp (α * t) * r 0 := by
    intro t
    simp only [r, hzy t, y, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (Real.exp (α * t) * r 0 * Real.cos (θ₀ + β * t)) ^ 2 +
        (Real.exp (α * t) * r 0 * Real.sin (θ₀ + β * t)) ^ 2 =
        (Real.exp (α * t) * r 0) ^ 2 by
      linear_combination (Real.exp (α * t) * r 0) ^ 2 * Real.cos_sq_add_sin_sq (θ₀ + β * t)]
    exact Real.sqrt_sq (by positivity)
  have hrpos : ∀ t, 0 < r t := fun t => by rw [hrt t]; positivity
  have hpol : ∀ t, z t 0 = r t * Real.cos (θ₀ + β * t) ∧ z t 1 = r t * Real.sin (θ₀ + β * t) := by
    intro t
    rw [hzy t, hrt t]
    exact ⟨rfl, rfl⟩
  refine ⟨fun t => ?_, hrt, ⟨fun t => θ₀ + β * t, by fun_prop, hpol⟩, fun θ hθc hθ => ?_⟩
  · rw [show r = fun t => Real.exp (α * t) * r 0 from funext hrt]
    change HasDerivAt (fun t => Real.exp (α * t) * r 0) (α * (Real.exp (α * t) * r 0)) t
    have := (hasDerivAt_exp_const_mul α t).mul_const (r 0)
    rw [← mul_assoc]
    exact this
  · -- `θ - (θ₀ + βt)` is a continuous function with values in `2πℤ`
    have hk : ∀ t, ∃ k : ℤ, θ t - (θ₀ + β * t) = k * (2 * Real.pi) := by
      intro t
      have hcos : Real.cos (θ t) = Real.cos (θ₀ + β * t) :=
        mul_left_cancel₀ (hrpos t).ne' (((hθ t).1).symm.trans (hpol t).1)
      have hsin : Real.sin (θ t) = Real.sin (θ₀ + β * t) :=
        mul_left_cancel₀ (hrpos t).ne' (((hθ t).2).symm.trans (hpol t).2)
      have hexp : Complex.exp ((θ t : ℂ) * Complex.I) =
          Complex.exp (((θ₀ + β * t : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
      refine ⟨k, ?_⟩
      have := congrArg Complex.im hk
      simp at this
      linarith
    have hconst := eq_apply_zero_of_continuous_int_mul_two_pi (fun t => θ t - (θ₀ + β * t)) (by
        fun_prop) hk
    have hθt : ∀ t, θ t = θ 0 + β * t := by
      intro t
      have := hconst t
      simp only [mul_zero, add_zero] at this
      linarith
    refine ⟨fun t => ?_, hθt⟩
    rw [show θ = fun t => θ 0 + β * t from funext hθt]
    simpa using ((hasDerivAt_id t).const_mul β).const_add (θ 0)

/-- Helper (no book label, l07:def:focus): if `χ_{toℂ A}` is `(X - (a ± ib))` and also
`(X - (α ± iβ))`, then `a = α`. -/
lemma eq_of_toℂ_charpoly_eq_X_sub_C_conj_pair (A : Matrix (Fin 2) (Fin 2) ℝ) (a b α β : ℝ)
    (h : (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((a : ℂ) + b * Complex.I)) *
      (Polynomial.X - Polynomial.C ((a : ℂ) - b * Complex.I)))
    (hA : (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) : a = α := by
  rcases eq_or_eq_of_X_sub_C_mul_X_sub_C_eq (h.symm.trans hA) with h1 | h1 <;>
  · have := congrArg Complex.re h1
    simpa using this

/-- `l07:def:focus` For `A ∈ ℝ^{2×2}` with eigenvalues `α ± iβ`, `β ≠ 0`, the origin is a stable
focus if `α < 0`, an unstable focus if `α > 0`, and a center if `α = 0`.
DECISION: "eigenvalues `α ± iβ`" is `χ_{toℂ A} = (X - (α + iβ))(X - (α - iβ))`. -/
theorem focus_spec (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hA : (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) :
    (IsStableFocus A ↔ α < 0) ∧ (IsUnstableFocus A ↔ 0 < α) ∧ (IsCenter A ↔ α = 0) := by
  refine ⟨⟨?_, fun h => ⟨α, β, hβ, hA, h⟩⟩, ⟨?_, fun h => ⟨α, β, hβ, hA, h⟩⟩,
    ⟨?_, fun h => ⟨α, β, hβ, hA, h⟩⟩⟩ <;>
  · rintro ⟨a, b, -, h, ha⟩
    rwa [← eq_of_toℂ_charpoly_eq_X_sub_C_conj_pair A a b α β h hA]

/-- Helper (no book label, l07:pro:tracedet): `(X - a)(X - b) = X² - (a + b)X + ab`. -/
lemma X_sub_C_mul_X_sub_C_eq_quadratic {K : Type*} [CommRing K] (a b : K) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
  rw [Polynomial.C_add, Polynomial.C_mul]
  ring

/-- Helper (no book label, l07:pro:tracedet): a `2 × 2` real matrix with `a + b = tr A`,
`ab = det A` has `χ_A = (X - a)(X - b)`. -/
lemma charpoly_fin_two_eq_X_sub_C_mul_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hs : a
    + b = A.trace)
    (hp : a * b = A.det) :
    A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [Matrix.charpoly_fin_two, X_sub_C_mul_X_sub_C_eq_quadratic, hs, hp]

/-- Helper (no book label, l07:pro:tracedet): a `2 × 2` real matrix with `2α = tr A`,
`α² + β² = det A` has `χ_{toℂ A} = (X - (α + iβ))(X - (α - iβ))`. -/
lemma toℂ_charpoly_fin_two_eq_of_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ)
    (hs : 2 * α = A.trace) (hp : α ^ 2 + β ^ 2 = A.det) :
    (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I)) := by
  have hmap : (toℂ A).charpoly = A.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map A Complex.ofRealHom
  rw [hmap, Matrix.charpoly_fin_two, X_sub_C_mul_X_sub_C_eq_quadratic]
  have e1 : (α : ℂ) + β * Complex.I + ((α : ℂ) - β * Complex.I) = ((A.trace : ℝ) : ℂ) := by
    rw [← hs]; push_cast; ring
  have e2 : ((α : ℂ) + β * Complex.I) * ((α : ℂ) - β * Complex.I) = ((A.det : ℝ) : ℂ) := by
    rw [← hp]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e1, e2]
  simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

/-- `l07:pro:tracedet` For `A ∈ ℝ^{2×2}`, `τ = tr A`, `δ = det A`: (i) `δ < 0`: a saddle;
(ii) `δ > 0`, `τ² > 4δ`: a node, stable if `τ < 0`, unstable if `τ > 0`; (iii) `δ > 0`,
`τ² < 4δ`: a focus, stable if `τ < 0`, unstable if `τ > 0`, a center if `τ = 0`; (iv) `δ > 0`,
`τ² = 4δ`: the eigenvalue `τ/2` is repeated, a star node if `A = (τ/2)I` and a degenerate node
otherwise; (v) `δ = 0`: `0` is an eigenvalue and every point of its eigenspace is an
equilibrium.
DECISION: star node and degenerate node are defined in prose (§7.3, repeated eigenvalues): a
repeated real eigenvalue with `A` diagonalizable (then `A = λI`), resp. not diagonalizable;
(iv) is stated as `χ_A = (X - τ/2)²` and `A` diagonalizable iff `A = (τ/2)I`. (v): the
equilibrium is the approved `IsEquilibrium` of `ẋ = Ax`
(no input, `Fin 0`). -/
theorem trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.det < 0 → IsSaddle A) ∧
    (0 < A.det → 4 * A.det < A.trace ^ 2 →
      (IsStableNode A ∨ IsUnstableNode A) ∧ (A.trace < 0 → IsStableNode A) ∧
      (0 < A.trace → IsUnstableNode A)) ∧
    (0 < A.det → A.trace ^ 2 < 4 * A.det →
      (IsStableFocus A ∨ IsUnstableFocus A ∨ IsCenter A) ∧ (A.trace < 0 → IsStableFocus A) ∧
      (0 < A.trace → IsUnstableFocus A) ∧ (A.trace = 0 → IsCenter A)) ∧
    (0 < A.det → A.trace ^ 2 = 4 * A.det →
      A.charpoly = (Polynomial.X - Polynomial.C (A.trace / 2)) ^ 2 ∧
      (IsDiagonalizable A ↔ A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (A.det = 0 → (0 : ℂ) ∈ spectrum ℂ (toℂ A) ∧
      ∀ x : Fin 2 → ℝ, A *ᵥ x = 0 →
        IsEquilibrium (fun (z : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => A *ᵥ z) x 0) := by
  set τ := A.trace with hτ
  set δ := A.det with hδ
  -- the real roots `(τ ∓ √(τ² - 4δ))/2` when `τ² > 4δ`
  have real_roots : 4 * δ < τ ^ 2 → ∃ s : ℝ, 0 < s ∧ s ^ 2 = τ ^ 2 - 4 * δ ∧
      A.charpoly = (Polynomial.X - Polynomial.C ((τ - s) / 2)) *
        (Polynomial.X - Polynomial.C ((τ + s) / 2)) ∧ (τ - s) / 2 ≠ (τ + s) / 2 := by
    intro h
    refine ⟨Real.sqrt (τ ^ 2 - 4 * δ), Real.sqrt_pos.2 (by linarith),
      Real.sq_sqrt (by linarith), charpoly_fin_two_eq_X_sub_C_mul_of_trace_det A _ _ (by ring) ?_,
          ?_⟩
    · have := Real.sq_sqrt (show (0 : ℝ) ≤ τ ^ 2 - 4 * δ by linarith)
      nlinarith
    · have := Real.sqrt_pos.2 (show (0 : ℝ) < τ ^ 2 - 4 * δ by linarith)
      intro h'
      linarith
  refine ⟨fun hd => ?_, fun hd hd' => ?_, fun hd hd' => ?_, fun hd hd' => ?_, fun hd => ?_⟩
  · obtain ⟨s, hs, hs2, hc, hne⟩ := real_roots (by nlinarith)
    exact ⟨_, _, hne, hc, by nlinarith, by nlinarith⟩
  · obtain ⟨s, hs, hs2, hc, hne⟩ := real_roots hd'
    have hst : τ < 0 → IsStableNode A := fun ht => ⟨_, _, hne, hc, by nlinarith, by nlinarith⟩
    have hun : 0 < τ → IsUnstableNode A := fun ht => ⟨_, _, hne, hc, by nlinarith, by nlinarith⟩
    refine ⟨?_, hst, hun⟩
    rcases lt_trichotomy τ 0 with ht | ht | ht
    · exact Or.inl (hst ht)
    · rw [ht] at hd'; linarith
    · exact Or.inr (hun ht)
  · set β := Real.sqrt (4 * δ - τ ^ 2) / 2
    have hβ2 : β ^ 2 = (4 * δ - τ ^ 2) / 4 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]; ring
    have hβ : β ≠ 0 := by
      have := Real.sqrt_pos.2 (show (0 : ℝ) < 4 * δ - τ ^ 2 by linarith)
      positivity
    have hc := toℂ_charpoly_fin_two_eq_of_trace_det A (τ / 2) β (by ring) (by rw [hβ2]; ring)
    refine ⟨?_, fun ht => ⟨_, _, hβ, hc, by linarith⟩, fun ht => ⟨_, _, hβ, hc, by linarith⟩,
      fun ht => ⟨_, _, hβ, hc, by rw [ht]; ring⟩⟩
    rcases lt_trichotomy τ 0 with ht | ht | ht
    · exact Or.inl ⟨_, _, hβ, hc, by linarith⟩
    · exact Or.inr (Or.inr ⟨_, _, hβ, hc, by rw [ht]; ring⟩)
    · exact Or.inr (Or.inl ⟨_, _, hβ, hc, by linarith⟩)
  · refine ⟨by rw [sq]; exact charpoly_fin_two_eq_X_sub_C_mul_of_trace_det A _ _ (by ring) (by
      nlinarith), ?_⟩
    constructor
    · rintro ⟨M, d, hM, hAM⟩
      have htr : τ = d 0 + d 1 := by
        rw [hτ, hAM, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul M hM, Matrix.one_mul,
          Matrix.trace_diagonal, Fin.sum_univ_two]
      have hdt : δ = d 0 * d 1 := by
        rw [hδ, hAM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
          mul_comm, ← mul_assoc, Matrix.det_nonsing_inv_mul_det _ hM, one_mul]
      have hsq : (d 0 - d 1) ^ 2 = 0 := by
        rw [htr, hdt] at hd'
        linear_combination hd'
      have hd01 : d 0 = d 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
      have hD : Matrix.diagonal d = (τ / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [htr, hd01]
      rw [hAM, hD, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_nonsing_inv M hM]
    · intro h
      refine ⟨1, fun _ => τ / 2, by simp, ?_⟩
      rw [inv_one, Matrix.mul_one, Matrix.one_mul]
      conv_lhs => rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  · refine ⟨?_, fun x hx => hx⟩
    rw [spectrum.zero_mem_iff, Matrix.isUnit_iff_isUnit_det]
    have : (toℂ A).det = ((A.det : ℝ) : ℂ) := (Complex.ofRealHom.map_det A).symm
    rw [this, ← hδ, hd]
    simp

end LinearSystems

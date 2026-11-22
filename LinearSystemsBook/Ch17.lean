/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 17 (Eigenvalue Placement by State Feedback)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label. The
definitions new with them, approved too and in the library: `IsConjClosed`
(module `Foundations/Spectrum`), `slidingGramian`, `weightedSlidingGramian` and
`IsUniformlyControllable` (module `Structure/Controllability`).

Standing assumption (l17:standing:27): `ẋ = Ax + Bu`, `y = Cx`, `x(t) ∈ ℝⁿ`, `u(t) ∈ ℝᵐ`,
`y(t) ∈ ℝᵖ`; real matrices `A : Matrix (Fin n) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin m) ℝ`,
`C : Matrix (Fin p) (Fin n) ℝ`. Conventions:
- "controllable" without a horizon is `∀ T, 0 < T → ControllableOn A B T` (approved
  `conv-controllable`); "observable" likewise (`conv-observable`); discrete-time "reachable" is the
  book's own `rank 𝒞(A, B) = n` (l17:thm:dt);
- a single-input pair `(A, b)` has `b : Matrix (Fin n) (Fin 1) ℝ` and a gain `kᵀ` is a row
  `Matrix (Fin 1) (Fin n) ℝ` (or `Matrix.replicateRow (Fin 1) k` for `k : Fin n → ℝ`), so that
  `A + bkᵀ` is `A + b * k`; its square controllability matrix `𝒞 = [b  Ab  ⋯  A^{n-1}b]` is the
  approved `ctrbMatrix A b` with its columns `(j, 0)` read as `Fin n` (as in Ch. 14); `e_n` is the
  approved `ccfB 1`, so the last row `e_nᵀ𝒞⁻¹` of `𝒞⁻¹` is `(ccfB 1).transpose * 𝒞⁻¹`;
- the controllable canonical form is the approved `ccfA α`, `ccfB 1`;
- "`det(λI - A - BK) = χ_d(λ)`" is the polynomial identity `(A + B * K).charpoly = χ_d`
  (Mathlib's `charpoly` is `det(XI - M)`, approved l04:pro:charpoly); "monic real polynomial of
  degree `n`" is `χ_d : ℝ[X]`, `χ_d.Monic`, `χ_d.natDegree = n`; `χ_d(A)` is
  `Polynomial.aeval A χ_d`;
- eigenvalues over `ℂ` (`spectrum ℂ (toℂ M)`, approved `conv-eigenvalues`); "the eigenvalues of `M`,
  counted with multiplicity, are `μ₁, …, μₙ`" is `(toℂ M).charpoly = ∏ i, (X - C (μ i))` (approved
  `conv-eigenvalue-lists`);
- `W̄_T = ∫_0^T e^{-At}BBᵀe^{-Aᵀt} dt` is the approved `gramian (-A) B T` (`e^{-At} = expm (-A) t`);
- time-varying coefficients are continuous on `ℝ` with bounded entries (the §17.6.1 standing
  assumption "continuous and bounded"); `Φ` is the approved `stm`; closed-loop solutions from `t₀`
  are the approved `IsLTVSolutionOn (Set.Ici t₀)`; Euclidean norms are `√(x ⬝ᵥ x)`;
- block structure of the controllability decomposition by index ranges (approved `blk`, `rowsOf`,
  `colsOf`, `idxSet`, `IsCtrbBasis`, as Ch. 15);
- decimals in examples are exact rationals here (`0.1`, `2.1`, `0.2` as printed).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Polynomial Asymptotics
open scoped Matrix

namespace LinearSystemsBook.Ch17

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 17.1 Feedback architectures -/

/-- `l17:def:feedback` A linear state feedback is an input `u = Kx + v`, `K ∈ ℝ^{m×n}`, and a
linear static output feedback an input `u = Ky + v`, `y = Cx`, `K ∈ ℝ^{m×p}`, with `v` a new
external input; substituting either law into `ẋ = Ax + Bu` gives the closed loop
`ẋ = (A + BK)x + Bv`, resp. `ẋ = (A + BKC)x + Bv`.
DECISION: the definition (a naming) is given content by the closed-loop equations displayed right
after it: for every gain, external input `v` and signal `x`, `x` solves the plant under the law iff
it solves the closed loop with input `v` (approved `IsCTSolution`, two-sided derivative at every
`t`). -/
theorem feedback_closed_loop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ x t + v t) x ↔
        IsCTSolution (fun _ => A + B * K) (fun _ => B) v x) ∧
    ∀ (K : Matrix (Fin m) (Fin p) ℝ) (v : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => B) (fun t => K *ᵥ (C *ᵥ x t) + v t) x ↔
        IsCTSolution (fun _ => A + B * K * C) (fun _ => B) v x :=
  LinearSystems.isCTSolution_feedback_iff A B C

/-- Helper (no book label, l17:ex:ccf): the characteristic polynomial of a `2 × 2` matrix from
its trace and determinant. -/
lemma charpoly_fin_two_of {M : Matrix (Fin 2) (Fin 2) ℝ} {t d : ℝ} (ht : M.trace = t)
    (hd : M.det = d) : M.charpoly = X ^ 2 - Polynomial.C t * X + Polynomial.C d := by
  rw [Matrix.charpoly_fin_two, ht, hd]

/-- Helper (no book label, l17:ex:outputfb): a single-input `2 × 2` pair is controllable when
`det [b  Ab] ≠ 0`. -/
lemma controllable_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin 1) ℝ)
    (h : b 0 0 * (A * b) 1 0 - (A * b) 0 0 * b 1 0 ≠ 0) : ∀ T, 0 < T → ControllableOn A b T := by
  intro T hT
  rw [controllableOn_iff_det_ctrb A b hT, Matrix.det_fin_two]
  simpa [ctrbMatrix] using h

/-- `l17:ex:outputfb` The cart `A = [0, 1; 0, 0]`, `B = (0, 1)ᵀ`, `C = [1, 0]` is controllable and
observable. Under output feedback `u = ky`: `A + BkC = [0, 1; k, 0]`,
`det(λI - A - BkC) = λ² - k`, with roots `±√k` for `k > 0` and `±i√(-k)` for `k < 0`; no real `k`
puts both roots in the open left half-plane (`A + BkC` is never Hurwitz). Under state feedback
`u = k₁q + k₂q̇` the characteristic polynomial is `λ² - k₂λ - k₁`, and every monic quadratic is
achieved by one choice of `(k₁, k₂)`.
DECISION: "achieved by one choice" is read as "by exactly one choice" (`∃!`), which holds; the
roots are stated as the spectrum (over `ℂ`). -/
theorem outputfb_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    ((∀ T, 0 < T → ControllableOn A B T) ∧ ∀ T, 0 < T → ObservableOn A C T) ∧
    (∀ k : ℝ, A + B * !![k] * C = !![0, 1; k, 0] ∧
      (A + B * !![k] * C).charpoly = Polynomial.X ^ 2 - Polynomial.C k) ∧
    (∀ k : ℝ, 0 < k →
      spectrum ℂ (toℂ (A + B * !![k] * C)) = {(Real.sqrt k : ℂ), -(Real.sqrt k : ℂ)}) ∧
    (∀ k : ℝ, k < 0 → spectrum ℂ (toℂ (A + B * !![k] * C)) =
      {Complex.I * (Real.sqrt (-k) : ℂ), -(Complex.I * (Real.sqrt (-k) : ℂ))}) ∧
    (∀ k : ℝ, ¬ IsHurwitz (A + B * !![k] * C)) ∧
    (∀ k₁ k₂ : ℝ, (A + B * !![k₁, k₂]).charpoly =
      Polynomial.X ^ 2 - Polynomial.C k₂ * Polynomial.X - Polynomial.C k₁) ∧
    ∀ a₁ a₀ : ℝ, ∃! k : ℝ × ℝ, (A + B * !![k.1, k.2]).charpoly =
      Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
  intro A B C
  have hcl : ∀ k : ℝ, A + B * !![k] * C = !![0, 1; k, 0] := fun k => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C]
  have hcp : ∀ k : ℝ, (A + B * !![k] * C).charpoly = X ^ 2 - Polynomial.C k := fun k => by
    rw [hcl, charpoly_fin_two_of (t := 0) (d := -k) (by simp [Matrix.trace_fin_two])
      (by simp [Matrix.det_fin_two])]
    simp only [map_neg, map_zero]
    ring
  have hsf : ∀ k₁ k₂ : ℝ, (A + B * !![k₁, k₂]).charpoly =
      X ^ 2 - Polynomial.C k₂ * X - Polynomial.C k₁ := fun k₁ k₂ => by
    have : A + B * !![k₁, k₂] = !![0, 1; k₁, k₂] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
    rw [this, charpoly_fin_two_of (t := k₂) (d := -k₁) (by simp [Matrix.trace_fin_two])
      (by simp [Matrix.det_fin_two])]
    simp only [map_neg]
    ring
  have hpos : ∀ k : ℝ, 0 < k →
      spectrum ℂ (toℂ (A + B * !![k] * C)) = {(Real.sqrt k : ℂ), -(Real.sqrt k : ℂ)} := by
    intro k hk
    refine spectrum_toℂ_fin_two _ _ _ fun μ => ?_
    have h2 : ((Real.sqrt k : ℂ)) * (Real.sqrt k : ℂ) = (k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk.le]
    rw [hcl]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_zero,
      Complex.ofReal_one]
    linear_combination h2
  have hneg : ∀ k : ℝ, k < 0 → spectrum ℂ (toℂ (A + B * !![k] * C)) =
      {Complex.I * (Real.sqrt (-k) : ℂ), -(Complex.I * (Real.sqrt (-k) : ℂ))} := by
    intro k hk
    refine spectrum_toℂ_fin_two _ _ _ fun μ => ?_
    have h2 : ((Real.sqrt (-k) : ℂ)) * (Real.sqrt (-k) : ℂ) = (-k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith), Complex.ofReal_neg]
    rw [hcl]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_zero,
      Complex.ofReal_one]
    linear_combination (-1 : ℂ) * h2 + (Real.sqrt (-k) : ℂ) ^ 2 * Complex.I_sq
  refine ⟨⟨controllable_fin_two A B (by norm_num [A, B, Matrix.mul_apply]), fun T hT => ?_⟩,
    fun k => ⟨hcl k, hcp k⟩, hpos, hneg, fun k hH => ?_, hsf, fun a₁ a₀ => ?_⟩
  · rw [observableOn_iff_controllableOn A C hT]
    exact controllable_fin_two _ _ (by norm_num [A, C, Matrix.mul_apply]) T hT
  · rcases lt_or_ge 0 k with hk | hk
    · have := hH _ (by rw [hpos k hk]; exact Set.mem_insert _ _)
      simp only [Complex.ofReal_re] at this
      linarith [Real.sqrt_nonneg k]
    · rcases hk.lt_or_eq with hk | hk
      · have := hH _ (by rw [hneg k hk]; exact Set.mem_insert _ _)
        simp at this
      · have h0 : (0 : ℂ) ∈ spectrum ℂ (toℂ (A + B * !![k] * C)) := by
          rw [mem_spectrum_fin_two_iff, hcl, hk]
          simp [toℂ]
        have := hH 0 h0
        simp at this
  · refine ⟨(-a₀, -a₁), ?_, fun k hk => ?_⟩
    · change (A + B * !![-a₀, -a₁]).charpoly = _
      rw [hsf]
      simp only [map_neg]
      ring
    · obtain ⟨k₁, k₂⟩ := k
      change (A + B * !![k₁, k₂]).charpoly = _ at hk
      rw [hsf] at hk
      have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) hk
      have h1 := congrArg (fun q : ℝ[X] => q.coeff 1) hk
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_X_pow,
        OfNat.zero_ne_ofNat, ↓reduceIte, mul_coeff_zero, coeff_C, coeff_X, one_ne_zero, mul_zero,
        sub_self, zero_sub, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, add_zero,
        zero_add, OfNat.one_ne_ofNat, coeff_mul_X, sub_zero] at h0 h1
      exact Prod.ext (show k₁ = -a₀ by linarith) (show k₂ = -a₁ by linarith)

/-- Helper (no book label, l17:ex:questions): the characteristic polynomial of a `2 × 2` matrix
as `λ² + aλ + d` from `tr = -a`, `det = d`. -/
lemma charpoly_fin_two_of' {M : Matrix (Fin 2) (Fin 2) ℝ} {a d : ℝ} (ht : M.trace = -a)
    (hd : M.det = d) : M.charpoly = X ^ 2 + Polynomial.C a * X + Polynomial.C d := by
  rw [Matrix.charpoly_fin_two, ht, hd, map_neg]
  ring

/-- Helper (no book label, l17:ex:questions): a real `2 × 2` matrix with a double eigenvalue
`a < 0` and `M 1 0 = 0` is Hurwitz. -/
lemma isHurwitz_of_upper_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (h10 : M 1 0 = 0)
    (h0 : M 0 0 < 0) (h1 : M 1 1 < 0) : IsHurwitz M := by
  intro μ hμ
  rw [spectrum_toℂ_fin_two M (M 0 0) (M 1 1) fun ν => by simp [h10]] at hμ
  rcases hμ with rfl | rfl <;> simpa

/-- `l17:ex:questions` First system `A = [-2, 0; 0, 2]`, `b = (1, 1)ᵀ`: open-loop eigenvalues `-2`,
`2` (unstable); with `u = k₁x₁ + k₂x₂`, `A + bkᵀ = [-2 + k₁, k₂; k₁, 2 + k₂]` and
`det(λI - A - bkᵀ) = λ² - (k₁ + k₂)λ - 4 + 2k₁ - 2k₂`; every monic real quadratic is a closed-loop
characteristic polynomial, so it can be stabilized. Second system `A = [-2, 0; 0, -0.1]`, same
`b`: already stable; the characteristic polynomial is `λ² + (2.1 - k₁ - k₂)λ + 0.2 - 0.1k₁ - 2k₂`,
with independently adjustable coefficients, so the mode at `-0.1` can be moved to `-2` while the
other stays at `-2`.
DECISION: "every quadratic with real coefficients" is every monic real quadratic (a characteristic
polynomial is monic); "move it to `-2` while leaving the other eigenvalue where it is" is a gain
with characteristic polynomial `(λ + 2)²`. -/
theorem questions_example :
    let b : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, 2]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, -0.1]
    (spectrum ℂ (toℂ A₁) = {-2, 2} ∧ ¬ IsHurwitz A₁) ∧
    (∀ k₁ k₂ : ℝ, A₁ + b * !![k₁, k₂] = !![-2 + k₁, k₂; k₁, 2 + k₂] ∧
      (A₁ + b * !![k₁, k₂]).charpoly =
        X ^ 2 - Polynomial.C (k₁ + k₂) * X + Polynomial.C (-4 + 2 * k₁ - 2 * k₂)) ∧
    (∀ c₁ c₀ : ℝ, ∃ k₁ k₂ : ℝ,
      (A₁ + b * !![k₁, k₂]).charpoly = X ^ 2 + Polynomial.C c₁ * X + Polynomial.C c₀) ∧
    (∃ k₁ k₂ : ℝ, IsHurwitz (A₁ + b * !![k₁, k₂])) ∧
    (spectrum ℂ (toℂ A₂) = {-2, -0.1} ∧ IsHurwitz A₂) ∧
    (∀ k₁ k₂ : ℝ, (A₂ + b * !![k₁, k₂]).charpoly =
      X ^ 2 + Polynomial.C (2.1 - k₁ - k₂) * X + Polynomial.C (0.2 - 0.1 * k₁ - 2 * k₂)) ∧
    (∀ c₁ c₀ : ℝ, ∃ k₁ k₂ : ℝ,
      (A₂ + b * !![k₁, k₂]).charpoly = X ^ 2 + Polynomial.C c₁ * X + Polynomial.C c₀) ∧
    ∃ k₁ k₂ : ℝ, (A₂ + b * !![k₁, k₂]).charpoly = (X + 2) ^ 2 ∧
      spectrum ℂ (toℂ (A₂ + b * !![k₁, k₂])) = {-2} := by
  intro b A₁ A₂
  have hcp1 : ∀ k₁ k₂ : ℝ, (A₁ + b * !![k₁, k₂]).charpoly =
      X ^ 2 - Polynomial.C (k₁ + k₂) * X + Polynomial.C (-4 + 2 * k₁ - 2 * k₂) := fun k₁ k₂ => by
    rw [charpoly_fin_two_of (t := k₁ + k₂) (d := -4 + 2 * k₁ - 2 * k₂)
      (by simp [A₁, b, Matrix.trace_fin_two]; ring)
      (by simp [A₁, b, Matrix.det_fin_two]; ring)]
  have hcp2 : ∀ k₁ k₂ : ℝ, (A₂ + b * !![k₁, k₂]).charpoly =
      X ^ 2 + Polynomial.C (2.1 - k₁ - k₂) * X + Polynomial.C (0.2 - 0.1 * k₁ - 2 * k₂) :=
    fun k₁ k₂ => charpoly_fin_two_of'
      (by simp [A₂, b, Matrix.trace_fin_two]; ring)
      (by simp [A₂, b, Matrix.det_fin_two]; ring)
  have hs1 : spectrum ℂ (toℂ A₁) = {-2, 2} :=
    spectrum_toℂ_fin_two _ _ _ fun μ => by simp [A₁]
  have hs2 : spectrum ℂ (toℂ A₂) = {-2, -0.1} :=
    spectrum_toℂ_fin_two _ _ _ fun μ => by simp [A₂]
  refine ⟨⟨hs1, fun h => ?_⟩, fun k₁ k₂ => ⟨?_, hcp1 k₁ k₂⟩, fun c₁ c₀ => ?_,
    ⟨0, -4, isHurwitz_of_upper_fin_two ?_ ?_ ?_⟩, ⟨hs2, ?_⟩, hcp2, fun c₁ c₀ => ?_,
    ⟨0, -1.9, ?_, ?_⟩⟩
  · have := h 2 (by rw [hs1]; simp)
    norm_num at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, b]
  · refine ⟨(-c₁ + (c₀ + 4) / 2) / 2, (-c₁ - (c₀ + 4) / 2) / 2, ?_⟩
    rw [hcp1, show (-c₁ + (c₀ + 4) / 2) / 2 + (-c₁ - (c₀ + 4) / 2) / 2 = -c₁ by ring,
      show -4 + 2 * ((-c₁ + (c₀ + 4) / 2) / 2) - 2 * ((-c₁ - (c₀ + 4) / 2) / 2) = c₀ by ring,
      map_neg]
    ring
  · simp [A₁, b]
  · norm_num [A₁, b]
  · norm_num [A₁, b]
  · intro μ hμ
    rw [hs2] at hμ
    rcases hμ with rfl | hμ
    · norm_num
    · rw [Set.mem_singleton_iff] at hμ; subst hμ; norm_num
  · refine ⟨2.1 - c₁ - (0.2 - c₀ - 0.1 * (2.1 - c₁)) / 1.9,
      (0.2 - c₀ - 0.1 * (2.1 - c₁)) / 1.9, ?_⟩
    rw [hcp2]
    congr 3 <;> ring_nf
  · rw [hcp2, show (2.1 : ℝ) - 0 - -1.9 = 4 by norm_num,
      show (0.2 : ℝ) - 0.1 * 0 - 2 * -1.9 = 4 by norm_num]
    simp only [map_ofNat]
    ring
  · rw [spectrum_toℂ_fin_two _ (-2) (-2) fun μ => by norm_num [A₂, b],
      Set.pair_eq_singleton]

/-! ### 17.2 The eigenvalue placement theorem -/

/-- `l17:thm:placement` For real `A`, `B` the following are equivalent: (i) `(A, B)` is
controllable; (ii) for every conjugate-closed multiset `{μ₁, …, μₙ}` of complex numbers there is a
real gain `K ∈ ℝ^{m×n}` such that the eigenvalues of `A + BK`, counted with multiplicity, are
`μ₁, …, μₙ`; (iii) for every monic real polynomial `χ_d` of degree `n` there is a real gain `K` with
`det(λI - A - BK) = χ_d(λ)`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii); the multiset is a list `μ : Fin n → ℂ` with the
`IsConjClosed`, "eigenvalues counted with multiplicity" is the factorization of the
complexified characteristic polynomial.
The book proves (i) ⇒ (iii) in §17.3–17.5 and completes it with l17:thm:mimo. -/
theorem eigenvalue_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ K : Matrix (Fin m) (Fin n) ℝ,
        (toℂ (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ControllableOn A B T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) :=
  LinearSystems.eigenvalue_placement A B

/-! ### 17.3 Placement in controllable canonical form -/

/-- `l17:def:ccf` A single-input system `ẋ = A_cx + b_cu` is in controllable canonical form if
`A_c` has ones on the superdiagonal, zeros elsewhere in its first `n - 1` rows and last row
`(-α₀, -α₁, …, -α_{n-1})`, and `b_c = (0, …, 0, 1)ᵀ = e_n`, for some real `α₀, …, α_{n-1}`.
DECISION: the form is the approved `ccfA α`, `ccfB 1` (no new predicate); the definition is stated
as the entries of those matrices (rows and columns counted from `0`, so the book's `α_{i-1}` is
`α i`). -/
theorem ccf_spec (α : Fin n → ℝ) :
    (∀ i j : Fin n, (i : ℕ) + 1 < n → ccfA α i j = if (j : ℕ) = i + 1 then 1 else 0) ∧
    (∀ i j : Fin n, (i : ℕ) + 1 = n → ccfA α i j = -α j) ∧
    ∀ i : Fin n, ccfB 1 i 0 = if (i : ℕ) + 1 = n then 1 else 0 :=
  LinearSystems.ccfA_ccfB_spec α

/-- `l17:pro:charpoly` The characteristic polynomial of `A_c` is
`χ_{A_c}(λ) = det(λI - A_c) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₁λ + α₀`: the entries of the last row,
with their signs reversed, are its coefficients.
DECISION: `det(λI - A_c)` is Mathlib's `charpoly` (approved l04:pro:charpoly). -/
theorem ccf_charpoly (α : Fin n → ℝ) :
    (ccfA α).charpoly = X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ) :=
  LinearSystems.charpoly_ccfA α

/-- `l17:pro:ccfplacement` For `(A_c, b_c)` in controllable canonical form with coefficients
`α₀, …, α_{n-1}` and `u = kᵀx`, `A_c + b_ckᵀ` is again in controllable canonical form, with last
row `(k₁ - α₀, …, kₙ - α_{n-1})`, and
`det(λI - A_c - b_ckᵀ) = λⁿ + (α_{n-1} - kₙ)λ^{n-1} + ⋯ + (α₀ - k₁)`. Consequently for every monic
real `χ_d(λ) = λⁿ + β_{n-1}λ^{n-1} + ⋯ + β₀` exactly one gain achieves
`det(λI - A_c - b_ckᵀ) = χ_d(λ)`, namely `kᵢ = α_{i-1} - β_{i-1}`.
DECISION: indices from `0` (the book's `kᵢ`, `α_{i-1}` are `k i`, `α i`); "exactly one gain,
namely" is: a gain achieves `χ_d` iff it equals the formula. -/
theorem ccf_placement (α : Fin n → ℝ) :
    (∀ k : Fin n → ℝ, ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k = ccfA (fun i => α i - k i) ∧
      (ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly =
        X ^ n + ∑ i : Fin n, Polynomial.C (α i - k i) * X ^ (i : ℕ)) ∧
    ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n → ∀ k : Fin n → ℝ,
      (ccfA α + ccfB 1 * Matrix.replicateRow (Fin 1) k).charpoly = χd ↔
        k = fun i => α i - χd.coeff i :=
  LinearSystems.ccf_placement α

/-- `l17:ex:ccf` `A = [0, 1; -1, 2]`, `b = (0, 1)ᵀ` is in controllable canonical form with
`α₀ = 1`, `α₁ = -2`; `χ_A(λ) = λ² - 2λ + 1 = (λ - 1)²` (a double eigenvalue at `1`, unstable).
For `χ_d(λ) = (λ + 2)² = λ² + 4λ + 4` (`β₀ = β₁ = 4`): `k₁ = 1 - 4 = -3`, `k₂ = -2 - 4 = -6`,
`u = -3x₁ - 6x₂`; the closed-loop matrix is `[0, 1; -4, -4]`, with trace `-4`, determinant `4` and
characteristic polynomial `λ² + 4λ + 4`. -/
theorem ccf_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 2]
    let b : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let k : Fin 2 → ℝ := ![-3, -6]
    (A = ccfA ![1, -2] ∧ b = ccfB 1) ∧
    A.charpoly = X ^ 2 - 2 * X + 1 ∧ A.charpoly = (X - 1) ^ 2 ∧
    spectrum ℂ (toℂ A) = {1} ∧ ¬ IsHurwitz A ∧
    ((X + 2) ^ 2 : ℝ[X]) = X ^ 2 + 4 * X + 4 ∧
    k = ![1 - 4, -2 - 4] ∧
    A + b * Matrix.replicateRow (Fin 1) k = !![0, 1; -4, -4] ∧
    (A + b * Matrix.replicateRow (Fin 1) k).trace = -4 ∧
    (A + b * Matrix.replicateRow (Fin 1) k).det = 4 ∧
    (A + b * Matrix.replicateRow (Fin 1) k).charpoly = X ^ 2 + 4 * X + 4 := by
  intro A b k
  have hcl : A + b * Matrix.replicateRow (Fin 1) k = !![0, 1; -4, -4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, b, k, Matrix.mul_apply]
  have hcpA : A.charpoly = X ^ 2 - 2 * X + 1 := by
    rw [charpoly_fin_two_of (t := 2) (d := 1) (by norm_num [A, Matrix.trace_fin_two])
      (by norm_num [A, Matrix.det_fin_two])]
    simp only [map_ofNat, map_one]
  have hspec : spectrum ℂ (toℂ A) = {1} := by
    rw [spectrum_toℂ_fin_two A 1 1 fun μ => by simp [A]; ring, Set.pair_eq_singleton]
  refine ⟨⟨?_, ?_⟩, hcpA, by rw [hcpA]; ring, hspec, ?_, by ring, by norm_num [k], hcl, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, ccfA]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [b, ccfB]
  · intro h
    have := h 1 (by rw [hspec]; rfl)
    norm_num at this
  · rw [hcl]; norm_num [Matrix.trace_fin_two]
  · rw [hcl]; norm_num [Matrix.det_fin_two]
  · rw [hcl, charpoly_fin_two_of (t := -4) (d := 4) (by norm_num [Matrix.trace_fin_two])
      (by norm_num [Matrix.det_fin_two])]
    simp only [map_neg, map_ofNat]
    ring

/-! ### 17.4 Conversion to controllable canonical form -/

/-- `l17:lem:lastrow` Let `(A, b)` be controllable and `p = e_nᵀ𝒞⁻¹` the last row of `𝒞⁻¹`. Then
`pb = pAb = ⋯ = pA^{n-2}b = 0` and `pA^{n-1}b = 1`. -/
theorem lastrow (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ j : ℕ, j < n → (p * A ^ j * b) 0 0 = if j + 1 = n then 1 else 0 :=
  LinearSystems.ctrb_lastRow_spec A b hc

/-- `l17:thm:convert` Let `(A, b)` be controllable, `p` the last row of `𝒞⁻¹`, and `P` the matrix
with rows `p, pA, …, pA^{n-1}`. Then `P` is invertible, and in the coordinates `z = Px` the system
`ẋ = Ax + bu` is in controllable canonical form: `PAP⁻¹ = A_c` with last row `(-α₀, …, -α_{n-1})`,
`α₀, …, α_{n-1}` the coefficients of `χ_A(λ) = λⁿ + α_{n-1}λ^{n-1} + ⋯ + α₀`, and `Pb = e_n`.
DECISION: "in the coordinates `z = Px` the system is in controllable canonical form" is stated both
as the two matrix identities and on solutions (`x` solves `ẋ = Ax + bu` iff `Px` solves
`ż = A_cz + b_cu`, approved `IsCTSolution`). -/
theorem ccf_conversion (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (p * A ^ (i : ℕ)) 0 j
    IsUnit P.det ∧ P * A * P⁻¹ = ccfA (fun i => A.charpoly.coeff i) ∧ P * b = ccfB 1 ∧
    ∀ (u : ℝ → Fin 1 → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolution (fun _ => A) (fun _ => b) u x ↔
        IsCTSolution (fun _ => ccfA (fun i => A.charpoly.coeff i)) (fun _ => ccfB 1) u
          (fun t => P *ᵥ x t) :=
  LinearSystems.ccf_conversion A b hc

/-- Helper (no book label, l17:ex:deadbeat): `e₂ᵀ = [0, 1]` for `n = 2`. -/
lemma ccfB_transpose_two : (ccfB 1 : Matrix (Fin 2) (Fin 1) ℝ).transpose = !![0, 1] := by
  ext i j; fin_cases i; fin_cases j <;> simp [ccfB]

/-- `l17:ex:convert` `A = [-2, 0; 0, 2]`, `b = (1, 1)ᵀ`: `𝒞 = [1, -2; 1, 2]`, `det 𝒞 = 4`,
`𝒞⁻¹ = ¼[2, 2; -1, 1]`, so the system is controllable and `p = [-¼, ¼]`; `pA = [½, ½]`,
`P = [-¼, ¼; ½, ½]`, `P⁻¹ = [-2, 1; 2, 1]`, `PAP⁻¹ = [0, 1; 4, 0]`, `Pb = (0, 1)ᵀ`, so `α₀ = -4`,
`α₁ = 0`, consistent with `χ_A(λ) = (λ + 2)(λ - 2) = λ² - 4`. For
`χ_d(λ) = (λ + 3)(λ + 4) = λ² + 7λ + 12`: `k_z = (α₀ - β₀, α₁ - β₁)ᵀ = (-16, -7)ᵀ`,
`kᵀ = k_zᵀP = [½, -15/2]`, `u = ½x₁ - (15/2)x₂`; `A + bkᵀ = [-3/2, -15/2; ½, -11/2]` with trace `-7`
and determinant `33/4 + 15/4 = 12`, characteristic polynomial `λ² + 7λ + 12`; the eigenvalues are
`-3`, `-4`, and the closed-loop matrix has no zero entries.
DECISION: "the unstable mode at `2` has been moved to `-4` and the stable one at `-2` to `-3`" is
stated as the closed-loop spectrum `{-3, -4}`. -/
theorem convert_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, 2]
    let b : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin 2 => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin 2) ℝ := !![-1/4, 1/4]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![-1/4, 1/4; 1/2, 1/2]
    let kz : Fin 2 → ℝ := ![-16, -7]
    let k : Matrix (Fin 1) (Fin 2) ℝ := !![1/2, -15/2]
    𝒞 = !![1, -2; 1, 2] ∧ 𝒞.det = 4 ∧ 𝒞⁻¹ = (1/4 : ℝ) • !![2, 2; -1, 1] ∧
    (∀ T, 0 < T → ControllableOn A b T) ∧
    (ccfB 1).transpose * 𝒞⁻¹ = p ∧ p * A = !![1/2, 1/2] ∧
    (Matrix.of fun (i : Fin 2) j => (p * A ^ (i : ℕ)) 0 j) = P ∧ P⁻¹ = !![-2, 1; 2, 1] ∧
    P * A * P⁻¹ = !![0, 1; 4, 0] ∧ P * b = !![0; 1] ∧ P * A * P⁻¹ = ccfA ![-4, 0] ∧
    A.charpoly = (X + 2) * (X - 2) ∧ A.charpoly = X ^ 2 - 4 ∧
    ((X + 3) * (X + 4) : ℝ[X]) = X ^ 2 + 7 * X + 12 ∧
    kz = ![-4 - 12, 0 - 7] ∧ Matrix.replicateRow (Fin 1) kz * P = k ∧
    A + b * k = !![-3/2, -15/2; 1/2, -11/2] ∧
    (A + b * k).trace = -7 ∧ (A + b * k).det = 33/4 + 15/4 ∧ (A + b * k).det = 12 ∧
    (A + b * k).charpoly = X ^ 2 + 7 * X + 12 ∧
    spectrum ℂ (toℂ (A + b * k)) = {-3, -4} ∧
    ∀ i j : Fin 2, (A + b * k) i j ≠ 0 := by
  intro A b 𝒞 p P kz k
  have hC : 𝒞 = !![1, -2; 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [𝒞, A, b, ctrbMatrix, Matrix.mul_apply]
  have hCi : 𝒞⁻¹ = (1/4 : ℝ) • !![2, 2; -1, 1] := by
    rw [hC]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have hPi : P⁻¹ = !![-2, 1; 2, 1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply]
  have hPAP : P * A * P⁻¹ = !![0, 1; 4, 0] := by
    rw [hPi]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, A, Matrix.mul_apply]
  have hcl : A + b * k = !![-3/2, -15/2; 1/2, -11/2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, b, k, Matrix.mul_apply]
  have hcp : (A + b * k).charpoly = X ^ 2 + 7 * X + 12 := by
    rw [charpoly_fin_two_of' (a := 7) (d := 12) (by rw [hcl]; norm_num [Matrix.trace_fin_two])
      (by rw [hcl]; norm_num [Matrix.det_fin_two])]
    simp only [map_ofNat]
  have hp : (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) *
      ((1/4 : ℝ) • !![2, 2; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = p := by
    ext i j; fin_cases i; fin_cases j <;> norm_num [p, Matrix.mul_apply]
  have hcA : A.charpoly = X ^ 2 - 4 := by
    rw [charpoly_fin_two_of (t := 0) (d := -4) (by norm_num [A, Matrix.trace_fin_two])
      (by norm_num [A, Matrix.det_fin_two])]
    simp only [map_zero, map_neg, map_ofNat]
    ring
  refine ⟨hC, by rw [hC]; norm_num [Matrix.det_fin_two], hCi,
    controllable_fin_two _ _ (by norm_num [A, b, Matrix.mul_apply]),
    by rw [hCi, ccfB_transpose_two]; exact hp, ?_, ?_, hPi, hPAP, ?_, ?_, by rw [hcA]; ring, hcA,
    by ring, by norm_num [kz], ?_, hcl, ?_, ?_, ?_, hcp, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j <;> norm_num [p, A, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [p, A, P, Matrix.mul_apply]
  · ext i j; fin_cases j; fin_cases i <;> norm_num [P, b, Matrix.mul_apply]
  · rw [hPAP]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [ccfA]
  · ext i j; fin_cases i; fin_cases j <;> norm_num [kz, P, k, Matrix.mul_apply]
  · rw [hcl]; norm_num [Matrix.trace_fin_two]
  · rw [hcl]; norm_num [Matrix.det_fin_two]
  · rw [hcl]; norm_num [Matrix.det_fin_two]
  · exact spectrum_toℂ_fin_two _ _ _ fun μ => by rw [hcl]; norm_num; ring
  · rw [hcl]; intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `l17:cor:ackermann` Let `(A, b)` be controllable, `χ_d` a monic real polynomial of degree `n`,
and `p = e_nᵀ𝒞⁻¹`. Then the unique gain with `det(λI - A - bkᵀ) = χ_d(λ)` is
`kᵀ = -pχ_d(A) = -e_nᵀ𝒞⁻¹χ_d(A)`, where `χ_d(A) = Aⁿ + β_{n-1}A^{n-1} + ⋯ + β₀I`.
DECISION: "the unique gain" is: this gain achieves `χ_d`, and every gain achieving `χ_d` equals
it. -/
theorem ackermann (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A b T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A χd)
    Polynomial.aeval A χd = A ^ n + ∑ i : Fin n, χd.coeff i • A ^ (i : ℕ) ∧
    (A + b * k).charpoly = χd ∧
    ∀ k' : Matrix (Fin 1) (Fin n) ℝ, (A + b * k').charpoly = χd → k' = k :=
  LinearSystems.ackermann A b hc χd hm hd

/-- `l17:ex:ackermann` For the pair of l17:ex:convert and `χ_d(λ) = λ² + 7λ + 12`:
`χ_d(A) = A² + 7A + 12I = [4, 0; 0, 4] + [-14, 0; 0, 14] + [12, 0; 0, 12] = [2, 0; 0, 30]`, and with
`p = [-¼, ¼]`, `kᵀ = -pχ_d(A) = -[-½, 15/2] = [½, -15/2]`, the gain found before. For the pair of
l17:ex:ccf, `A = [0, 1; -1, 2]`, `b = (0, 1)ᵀ`: `𝒞 = [0, 1; 1, 2]`, `𝒞⁻¹ = [-2, 1; 1, 0]`,
`p = [1, 0]`, `χ_d(A) = (A + 2I)² = [2, 1; -1, 4]² = [3, 6; -6, 15]`, so
`kᵀ = -pχ_d(A) = -[3, 6] = [-3, -6]`; here `p = e₁ᵀ` and `P = I`. -/
theorem ackermann_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, 2]
    let p : Matrix (Fin 1) (Fin 2) ℝ := !![-1/4, 1/4]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 2]
    let b' : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let 𝒞' := (ctrbMatrix A' b').submatrix id (fun j : Fin 2 => (j, (0 : Fin 1)))
    let p' : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X]) =
      A ^ 2 + (7 : ℝ) • A + (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    A ^ 2 = !![4, 0; 0, 4] ∧ (7 : ℝ) • A = !![-14, 0; 0, 14] ∧
    (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![12, 0; 0, 12] ∧
    Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X]) = !![2, 0; 0, 30] ∧
    p * Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X]) = !![-1/2, 15/2] ∧
    -(p * Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X])) = !![1/2, -15/2] ∧
    𝒞' = !![0, 1; 1, 2] ∧ 𝒞'⁻¹ = !![-2, 1; 1, 0] ∧ (ccfB 1).transpose * 𝒞'⁻¹ = p' ∧
    Polynomial.aeval A' ((X + 2) ^ 2 : ℝ[X]) =
      (A' + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 ∧
    A' + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 1; -1, 4] ∧
    (!![2, 1; -1, 4] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = !![3, 6; -6, 15] ∧
    p' * Polynomial.aeval A' ((X + 2) ^ 2 : ℝ[X]) = !![3, 6] ∧
    -(p' * Polynomial.aeval A' ((X + 2) ^ 2 : ℝ[X])) = !![-3, -6] ∧
    p' = Matrix.replicateRow (Fin 1) (Pi.single 0 1) ∧
    (Matrix.of fun (i : Fin 2) j => (p' * A' ^ (i : ℕ)) 0 j) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro A p A' b' 𝒞' p'
  have hq : Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X]) =
      A ^ 2 + (7 : ℝ) • A + (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat, Matrix.mul_one]
    simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
  have hA2 : A ^ 2 = !![4, 0; 0, 4] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply]
  have h7 : (7 : ℝ) • A = !![-14, 0; 0, 14] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  have h12 : (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![12, 0; 0, 12] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hval : Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X]) = !![2, 0; 0, 30] := by
    rw [hq, hA2, h7, h12]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hpv : p * Polynomial.aeval A (X ^ 2 + 7 * X + 12 : ℝ[X]) = !![-1/2, 15/2] := by
    rw [hval]; ext i j; fin_cases i; fin_cases j <;> norm_num [p, Matrix.mul_apply]
  have hC : 𝒞' = !![0, 1; 1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [𝒞', A', b', ctrbMatrix, Matrix.mul_apply]
  have hCi : 𝒞'⁻¹ = !![-2, 1; 1, 0] := by
    rw [hC]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have hp' : (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) *
      (!![-2, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = p' := by
    ext i j; fin_cases i; fin_cases j <;> norm_num [p', Matrix.mul_apply]
  have hq' : Polynomial.aeval A' ((X + 2) ^ 2 : ℝ[X]) =
      (A' + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 := by
    rw [Algebra.smul_def, map_ofNat, Matrix.mul_one]
    simp only [map_add, map_pow, aeval_X, map_ofNat]
  have hS : A' + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 1; -1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A']
  have hS2 : (!![2, 1; -1, 4] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = !![3, 6; -6, 15] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have hpv' : p' * Polynomial.aeval A' ((X + 2) ^ 2 : ℝ[X]) = !![3, 6] := by
    rw [hq', hS, hS2]; ext i j; fin_cases i; fin_cases j <;> norm_num [p', Matrix.mul_apply]
  refine ⟨hq, hA2, h7, h12, hval, hpv, ?_, hC, hCi, by rw [hCi, ccfB_transpose_two]; exact hp',
    hq', hS, hS2, hpv', ?_, ?_, ?_⟩
  · rw [hpv]; ext i j; fin_cases i; fin_cases j <;> norm_num
  · rw [hpv']; ext i j; fin_cases i; fin_cases j <;> norm_num
  · ext i j; fin_cases i; fin_cases j <;> simp [p']
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [p', A', Matrix.mul_apply]

/-! ### 17.5 Multi-input placement -/

/-- `l17:lem:heymann` Let `(A, B)` be controllable and `v ∈ ℝᵐ` with `b = Bv ≠ 0`. Then some
`K₀ ∈ ℝ^{m×n}` makes the single-input pair `(A + BK₀, b)` controllable. -/
theorem heymann (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (v : Fin m → ℝ) (hv : B *ᵥ v ≠ 0) :
    ∃ K₀ : Matrix (Fin m) (Fin n) ℝ,
      ∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T :=
  LinearSystems.heymann A B hc v hv

/-- `l17:thm:mimo` Let `(A, B)` be controllable with `B ≠ 0`. For every monic real `χ_d` of degree
`n` there is a real gain `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. One such gain is
`K = K₀ + vkᵀ`, where `Bv ≠ 0`, `K₀` is a gain of l17:lem:heymann for `b = Bv` (`(A + BK₀, b)`
controllable) and `kᵀ = -pχ_d(A + BK₀)` is Ackermann's gain for `(A + BK₀, b)`
(`p = e_nᵀ𝒞(A + BK₀, b)⁻¹`).
DECISION: "`K₀` is the gain of Lemma l17:lem:heymann" is any `K₀` with `(A + BK₀, b)`
controllable (the lemma's conclusion; the book's construction is one of them); "one such gain" is
stated for every such `v` and `K₀`. -/
theorem mimo_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (hB : B ≠ 0) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    (∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ∀ v : Fin m → ℝ, B *ᵥ v ≠ 0 → ∀ K₀ : Matrix (Fin m) (Fin n) ℝ,
      (∀ T, 0 < T → ControllableOn (A + B * K₀) (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) →
      let A₀ := A + B * K₀
      let 𝒞 := (ctrbMatrix A₀ (Matrix.replicateCol (Fin 1) (B *ᵥ v))).submatrix id
        (fun j : Fin n => (j, (0 : Fin 1)))
      let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
      let k : Matrix (Fin 1) (Fin n) ℝ := -(p * Polynomial.aeval A₀ χd)
      (A + B * (K₀ + Matrix.replicateCol (Fin 1) v * k)).charpoly = χd :=
  LinearSystems.mimo_placement A B hc hB χd hm hd

/-- Helper (no book label, l17:ex:heymann): the square controllability matrix of `(M, c)` for a
`3 × 3` matrix `M` has columns `c`, `Mc`, `M²c`. -/
lemma heymann_ctrb (M : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) :
    (ctrbMatrix M (Matrix.replicateCol (Fin 1) c)).submatrix id
        (fun j : Fin 3 => (j, (0 : Fin 1))) =
      !![c 0, (M *ᵥ c) 0, (M *ᵥ (M *ᵥ c)) 0; c 1, (M *ᵥ c) 1, (M *ᵥ (M *ᵥ c)) 1;
        c 2, (M *ᵥ c) 2, (M *ᵥ (M *ᵥ c)) 2] := by
  have key : ∀ (k : ℕ) (i : Fin 3),
      (M ^ k * Matrix.replicateCol (Fin 1) c) i 0 = (M ^ k *ᵥ c) i := by
    intro k i
    simp [Matrix.mul_apply, mulVec, dotProduct, replicateCol]
  ext i j
  simp only [submatrix_apply, id, ctrbMatrix, of_apply, key]
  fin_cases i <;> fin_cases j <;> simp [sq, mulVec_mulVec]

/-- Helper (no book label, l17:ex:heymann): a `3 × 3` characteristic polynomial from its
trace, principal `2 × 2` minors and determinant. -/
lemma heymann_charpoly (M : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ)
    (ht : M 0 0 + M 1 1 + M 2 2 = x + y + z)
    (hm : M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = x * y + x * z + y * z)
    (hd : M.det = x * y * z) :
    M.charpoly = (X - C x) * (X - C y) * (X - C z) := by
  apply Polynomial.funext
  intro r
  rw [Matrix.det_fin_three] at hd
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Fin.isValue, charmatrix_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true,
    charmatrix_apply_ne, mul_neg, neg_mul, neg_neg, zero_ne_one, one_ne_zero, eval_sub, eval_add,
    eval_mul, eval_X, eval_C, eval_neg]
  linear_combination (-r ^ 2) * ht + r * hm - hd

/-- Helper (no book label, l17:ex:heymann): the spectrum from a factored `3 × 3` characteristic
polynomial. -/
lemma heymann_spectrum {M : Matrix (Fin 3) (Fin 3) ℝ} {x y z : ℝ}
    (h : M.charpoly = (X - C x) * (X - C y) * (X - C z)) :
    spectrum ℂ (toℂ M) = {(x : ℂ), (y : ℂ), (z : ℂ)} := by
  have hmap : (toℂ M).charpoly = M.charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map M Complex.ofRealHom
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hmap, h]
  simp [sub_eq_zero, or_assoc]

/-- Helper (no book label, l17:ex:heymann): `(X + 1)(X + 2)(X + 3)` in root form. -/
lemma heymann_roots :
    ((X + 1) * (X + 2) * (X + 3) : ℝ[X]) = (X - C (-1)) * (X - C (-2)) * (X - C (-3)) := by
  simp only [map_neg, sub_neg_eq_add, map_one, C_ofNat]

/-- `l17:ex:heymann` `A = diag(1, -1, 2)`, `B = [1, 0; 1, 0; 0, 1]`. The pair is controllable: the
left eigenvectors `e₁, e₂, e₃` of `A` have `e₁ᵀB = [1, 0]`, `e₂ᵀB = [1, 0]`, `e₃ᵀB = [0, 1]`, none
zero. The first column `b = (1, 1, 0)ᵀ` has `e₃ᵀb = 0`, so `(A, b)` is not controllable, and the
second column reaches only `x₃`. `det 𝒞(A, Bv) = -6v₁²v₂`, so `(A, Bv)` is controllable whenever
`v₁ ≠ 0` and `v₂ ≠ 0`; for `v = (1, 1)ᵀ` Ackermann's formula gives `K'' = (1, 1)ᵀ[12, 0, -20]`.
With `v = e₁`, `b = (1, 1, 0)ᵀ`, the chain of l17:lem:heymann: `x₁ = b`, `x₂ = Ax₁ + Bu₁ =
(1, -1, 0)ᵀ` with `u₁ = 0`, independent of `x₁`; `Ax₂ = x₁ ∈ span{x₁, x₂}`; `u₂ = (0, 1)ᵀ` gives
`x₃ = Ax₂ + Bu₂ = (1, 1, 1)ᵀ`. `X = [x₁ x₂ x₃]`, `det X = -2`, `X⁻¹` as displayed,
`K₀ = [u₁ u₂ 0]X⁻¹ = [0, 0, 0; ½, -½, 0]`, `A₀ = A + BK₀ = [1, 0, 0; 0, -1, 0; ½, -½, 2]`,
`𝒞(A₀, b) = X` (invertible), `σ(A₀) = {1, -1, 2}`. For `-1, -2, -3`:
`χ_d(λ) = λ³ + 6λ² + 11λ + 6`, `p = [0, 0, 1]` (last row of `X⁻¹`), the last row of
`χ_d(A₀) = (A₀ + I)(A₀ + 2I)(A₀ + 3I)` is `[18, -10, 60]`, `kᵀ = [-18, 10, -60]`,
`K = K₀ + vkᵀ = [-18, 10, -60; ½, -½, 0]`, and `det(λI - A - BK) = (λ + 1)(λ + 2)(λ + 3)`, the same
for `K''`. `K' = [-4, 0, 0; 0, 0, -4]` gives the lower triangular `A + BK' = [-3, 0, 0; -4, -1, 0;
0, 0, -2]` with eigenvalues `-3, -1, -2`: the same spectrum, with two nonzero entries instead of
five and largest gain `4` instead of `60`.
DECISION: "the second column reaches only `x₃`" is `ℛ(A, Be₂) = span{e₃}`; "largest gain" is the
largest absolute value of an entry. -/
theorem heymann_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 2]
    let B : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 1, 0; 0, 1]
    let b : Fin 3 → ℝ := ![1, 1, 0]
    let ctrb : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun M c => (ctrbMatrix M (Matrix.replicateCol (Fin 1) c)).submatrix id
        (fun j : Fin 3 => (j, (0 : Fin 1)))
    let χd : ℝ[X] := X ^ 3 + 6 * X ^ 2 + 11 * X + 6
    let Xm : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 1; 1, -1, 1; 0, 0, 1]
    let K₀ : Matrix (Fin 2) (Fin 3) ℝ := !![0, 0, 0; 1/2, -1/2, 0]
    let A₀ := A + B * K₀
    let K : Matrix (Fin 2) (Fin 3) ℝ := !![-18, 10, -60; 1/2, -1/2, 0]
    let K'' : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.replicateCol (Fin 1) (![1, 1] : Fin 2 → ℝ) *
        (!![12, 0, -20] : Matrix (Fin 1) (Fin 3) ℝ)
    let e₃ : Matrix (Fin 1) (Fin 3) ℝ := (ccfB 1).transpose
    let K' : Matrix (Fin 2) (Fin 3) ℝ := !![-4, 0, 0; 0, 0, -4]
    (∀ T, 0 < T → ControllableOn A B T) ∧
    (![1, 0, 0] ᵥ* A = (1 : ℝ) • ![1, 0, 0] ∧ ![0, 1, 0] ᵥ* A = (-1 : ℝ) • ![0, 1, 0] ∧
      ![0, 0, 1] ᵥ* A = (2 : ℝ) • ![0, 0, 1]) ∧
    (![1, 0, 0] ᵥ* B = ![1, 0] ∧ ![0, 1, 0] ᵥ* B = ![1, 0] ∧ ![0, 0, 1] ᵥ* B = ![0, 1]) ∧
    (B *ᵥ ![1, 0] = b ∧ ![0, 0, 1] ⬝ᵥ b = 0 ∧
      ¬ ∀ T, 0 < T → ControllableOn A (Matrix.replicateCol (Fin 1) b) T) ∧
    reachSub A (Matrix.replicateCol (Fin 1) (B *ᵥ ![0, 1])) = Submodule.span ℝ {![0, 0, 1]} ∧
    (∀ v : Fin 2 → ℝ, (ctrb A (B *ᵥ v)).det = -6 * v 0 ^ 2 * v 1) ∧
    (∀ v : Fin 2 → ℝ, v 0 ≠ 0 → v 1 ≠ 0 →
      ∀ T, 0 < T → ControllableOn A (Matrix.replicateCol (Fin 1) (B *ᵥ v)) T) ∧
    -(e₃ * (ctrb A (B *ᵥ ![1, 1]))⁻¹ * Polynomial.aeval A χd) = !![12, 0, -20] ∧
    (A *ᵥ b + B *ᵥ (0 : Fin 2 → ℝ) = ![1, -1, 0] ∧ LinearIndependent ℝ ![b, ![1, -1, 0]]) ∧
    (A *ᵥ ![1, -1, 0] = b ∧ A *ᵥ ![1, -1, 0] ∈ Submodule.span ℝ {b, ![1, -1, 0]}) ∧
    A *ᵥ ![1, -1, 0] + B *ᵥ ![0, 1] = ![1, 1, 1] ∧
    Xm.det = -2 ∧ Xm⁻¹ = !![1/2, 1/2, -1; 1/2, -1/2, 0; 0, 0, 1] ∧
    (!![0, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * Xm⁻¹ = K₀ ∧
    A₀ = !![1, 0, 0; 0, -1, 0; 1/2, -1/2, 2] ∧
    ctrb A₀ b = Xm ∧ IsUnit Xm.det ∧
    spectrum ℂ (toℂ A₀) = {1, -1, 2} ∧
    χd = (X + 1) * (X + 2) * (X + 3) ∧
    e₃ * Xm⁻¹ = !![0, 0, 1] ∧
    Polynomial.aeval A₀ χd = (A₀ + 1) * (A₀ + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      (A₀ + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (fun j => Polynomial.aeval A₀ χd 2 j) = ![18, -10, 60] ∧
    -((!![0, 0, 1] : Matrix (Fin 1) (Fin 3) ℝ) * Polynomial.aeval A₀ χd) = !![-18, 10, -60] ∧
    K₀ + Matrix.replicateCol (Fin 1) (![1, 0] : Fin 2 → ℝ) *
      (!![-18, 10, -60] : Matrix (Fin 1) (Fin 3) ℝ) = K ∧
    (A + B * K).charpoly = (X + 1) * (X + 2) * (X + 3) ∧
    (A + B * K'').charpoly = (X + 1) * (X + 2) * (X + 3) ∧
    A + B * K' = !![-3, 0, 0; -4, -1, 0; 0, 0, -2] ∧
    (∀ i j : Fin 3, i < j → (A + B * K') i j = 0) ∧
    spectrum ℂ (toℂ (A + B * K')) = {-3, -1, -2} ∧
    (A + B * K').charpoly = (X + 1) * (X + 2) * (X + 3) ∧
    (Finset.univ.filter fun ij : Fin 2 × Fin 3 => K' ij.1 ij.2 ≠ 0).card = 2 ∧
    (Finset.univ.filter fun ij : Fin 2 × Fin 3 => K ij.1 ij.2 ≠ 0).card = 5 ∧
    ((∀ i j, |K' i j| ≤ 4) ∧ ∃ i j, |K' i j| = 4) ∧
    ((∀ i j, |K i j| ≤ 60) ∧ ∃ i j, |K i j| = 60) := by
  intro A B b ctrb χd Xm K₀ A₀ K K'' e₃ K'
  have hAd : A = diagonal ![1, -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAk : ∀ k : ℕ, A ^ k = diagonal fun i => ![1, -1, 2] i ^ k := by
    intro k; rw [hAd, diagonal_pow]; rfl
  have hBv : ∀ v : Fin 2 → ℝ, B *ᵥ v = ![v 0, v 0, v 1] := by
    intro v; ext i; fin_cases i <;> simp [B, mulVec, dotProduct]
  have hctrbA : ∀ c : Fin 3 → ℝ,
      ctrb A c = !![c 0, c 0, c 0; c 1, -c 1, c 1; c 2, 2 * c 2, 4 * c 2] := by
    intro c
    simp only [ctrb]
    rw [heymann_ctrb]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, mulVec, dotProduct, Fin.sum_univ_three, ← mul_assoc]
  have hdet : ∀ v : Fin 2 → ℝ, (ctrb A (B *ᵥ v)).det = -6 * v 0 ^ 2 * v 1 := by
    intro v
    rw [hctrbA, hBv, Matrix.det_fin_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, cons_val_zero, cons_val_one,
      cons_val, of_apply, cons_val', cons_val_fin_one, mul_neg, neg_mul, sub_neg_eq_add]
    ring
  have hXdet : Xm.det = -2 := by norm_num [Xm, Matrix.det_fin_three]
  have hXinv : Xm⁻¹ = !![1/2, 1/2, -1; 1/2, -1/2, 0; 0, 0, 1] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Xm, Matrix.mul_apply, Fin.sum_univ_three]
  have he3 : e₃ = !![0, 0, 1] := by
    ext i j; fin_cases i; fin_cases j <;> simp [e₃, ccfB]
  have hA0 : A₀ = !![1, 0, 0; 0, -1, 0; 1/2, -1/2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A₀, A, B, K₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hχ : χd = (X + 1) * (X + 2) * (X + 3) := by simp only [χd]; ring
  have haeval : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, Polynomial.aeval M χd =
      (M + 1) * (M + (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (M + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    intro M
    rw [hχ, ← C_ofNat 2, ← C_ofNat 3]
    simp only [map_mul, map_add, aeval_X, map_one, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hcl : A + B * K = !![-17, 10, -60; -18, 9, -60; 1/2, -1/2, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, K, Matrix.mul_apply, Fin.sum_univ_two]
  have hK'' : K'' = !![12, 0, -20; 12, 0, -20] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K'', replicateCol, Matrix.mul_apply]
  have hcl'' : A + B * K'' = !![13, 0, -20; 12, -1, -20; 12, 0, -18] := by
    rw [hK'']
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hcl' : A + B * K' = !![-3, 0, 0; -4, -1, 0; 0, 0, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, B, K', Matrix.mul_apply, Fin.sum_univ_two]
  have hcp' : (A + B * K').charpoly = (X - C (-3)) * (X - C (-1)) * (X - C (-2)) := by
    rw [hcl']
    apply heymann_charpoly <;> norm_num [Matrix.det_fin_three]
  have hcp0 : A₀.charpoly = (X - C 1) * (X - C (-1)) * (X - C 2) := by
    rw [hA0]
    apply heymann_charpoly <;> norm_num [Matrix.det_fin_three]
  have hAb : A *ᵥ ![1, -1, 0] = b := by
    ext i; fin_cases i <;> simp [A, b, mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, hdet, ?_, ?_, ⟨?_, ?_⟩, ⟨hAb, ?_⟩, ?_, hXdet, hXinv, ?_,
    hA0, ?_, ?_, ?_, hχ, ?_, haeval A₀, ?_, ?_, ?_, ?_, ?_, hcl', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    rw [controllableOn_iff_vecMul A B hT]
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    have e00 : x 0 + x 1 = 0 := by
      simpa [A, B, vecMul, dotProduct, Fin.sum_univ_three] using congrFun h0 0
    have e01 : x 2 = 0 := by
      simpa [A, B, vecMul, dotProduct, Fin.sum_univ_three] using congrFun h0 1
    have e10 : x 0 + -x 1 = 0 := by
      simpa [A, B, vecMul, dotProduct, Fin.sum_univ_three, Matrix.mul_apply] using congrFun h1 0
    funext i
    fin_cases i
    · change x 0 = 0
      linarith
    · change x 1 = 0
      linarith
    · exact e01
  · refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [A, vecMul, dotProduct, Fin.sum_univ_three]
  · refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
      simp [B, vecMul, dotProduct, Fin.sum_univ_three]
  · rw [hBv]
    ext i; fin_cases i <;> simp [b]
  · simp [b, dotProduct, Fin.sum_univ_three]
  · intro h
    have key := (controllableOn_iff_vecMul A _ one_pos).1 (h 1 one_pos) ![0, 0, 1] (by
      intro k
      rw [hAk]
      ext j
      fin_cases j
      simp [b, vecMul, dotProduct, Fin.sum_univ_three, replicateCol])
    simpa using congrFun key 2
  · rw [hBv]
    ext y
    simp only [reachSub, LinearMap.mem_range, Matrix.mulVecLin_apply,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w (0, 0) + 2 * w (1, 0) + 2 ^ 2 * w (2, 0), ?_⟩
      ext i
      fin_cases i <;> simp [ctrbMatrix, mulVec, dotProduct, hAk, Fintype.sum_prod_type,
        Fin.sum_univ_three, replicateCol]
    · rintro ⟨a, rfl⟩
      refine ⟨Pi.single ((0 : Fin 3), (0 : Fin 1)) a, ?_⟩
      ext i
      fin_cases i <;> simp [ctrbMatrix, mulVec, dotProduct, hAk, replicateCol, Pi.single_apply]
  · intro v hv0 hv1 T hT
    rw [controllableOn_iff_det_ctrb _ _ hT]
    change (ctrb A (B *ᵥ v)).det ≠ 0
    rw [hdet]
    simp [hv0, hv1]
  · have hc11 : ctrb A (B *ᵥ ![1, 1]) = !![1, 1, 1; 1, -1, 1; 1, 2, 4] := by
      rw [hctrbA, hBv]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hinv : (ctrb A (B *ᵥ ![1, 1]))⁻¹ =
        !![1, 1/3, -1/3; 1/2, -1/2, 0; -1/2, 1/6, 1/3] := by
      rw [hc11]
      apply Matrix.inv_eq_left_inv
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    rw [hinv, he3, haeval, hAd]
    ext i j
    fin_cases i; fin_cases j <;>
      norm_num [vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, one_apply, diagonal]
  · rw [mulVec_zero, add_zero]
    ext i; fin_cases i <;> simp [A, b, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrFun hst 0
    have h1 := congrFun hst 1
    simp only [smul_cons, smul_eq_mul, mul_one, mul_zero, smul_empty, mul_neg, Fin.isValue,
      Pi.add_apply, cons_val_zero, Pi.zero_apply, cons_val_one, b] at h0 h1
    constructor <;> linarith
  · rw [hAb]
    exact Submodule.subset_span (by simp)
  · ext i; fin_cases i <;> simp [A, B]
  · rw [hXinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [K₀, Matrix.mul_apply, Fin.sum_univ_three]
  · simp only [ctrb]
    rw [heymann_ctrb, hA0]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [b, Xm, mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hXdet]
    norm_num
  · simpa using heymann_spectrum hcp0
  · rw [he3, hXinv]
    ext i j; fin_cases i; fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  · rw [haeval, hA0]
    funext j
    fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, one_apply]
  · rw [haeval, hA0]
    ext i j
    fin_cases i; fin_cases j <;>
      norm_num [vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [K₀, K, replicateCol, Matrix.mul_apply]
  · rw [hcl, heymann_roots]
    apply heymann_charpoly <;> norm_num [Matrix.det_fin_three]
  · rw [hcl'', heymann_roots]
    apply heymann_charpoly <;> norm_num [Matrix.det_fin_three]
  · intro i j hij
    rw [hcl']
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simpa using heymann_spectrum hcp'
  · rw [hcl', heymann_roots]
    apply heymann_charpoly <;> norm_num [Matrix.det_fin_three]
  · have : (Finset.univ.filter fun ij : Fin 2 × Fin 3 => K' ij.1 ij.2 ≠ 0) = {(0, 0), (1, 2)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [K']
    rw [this]
    decide
  · have : (Finset.univ.filter fun ij : Fin 2 × Fin 3 => K ij.1 ij.2 ≠ 0) =
        {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [K]
    rw [this]
    decide
  · exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [K'], 0, 0, by norm_num [K']⟩
  · exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [K], 0, 2, by norm_num [K]⟩

/-! ### 17.6 Stabilization via the controllability Gramian -/

/-- `l17:thm:kleinman` Let `(A, B)` be controllable, `T > 0`, and
`W̄_T = ∫_0^T e^{-At}BBᵀe^{-Aᵀt} dt`. Then `W̄_T` is symmetric positive definite,
`AW̄_T + W̄_TAᵀ = BBᵀ - e^{-AT}BBᵀe^{-AᵀT}`, and `u = Kx` with `K = -BᵀW̄_T⁻¹` makes
`A + BK = A - BBᵀW̄_T⁻¹` Hurwitz.
DECISION: `W̄_T` is the approved `gramian (-A) B T` (`e^{-At} = expm (-A) t`); `e^{-AᵀT}` is
`(expm (-A) T)ᵀ`. -/
theorem gramian_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hc : ∀ T, 0 < T → ControllableOn A B T) (T : ℝ) (hT : 0 < T) :
    let W := gramian (-A) B T
    let K := -(Bᵀ * W⁻¹)
    W.PosDef ∧
    A * W + W * Aᵀ = B * Bᵀ - expm (-A) T * B * Bᵀ * (expm (-A) T)ᵀ ∧
    A + B * K = A - B * Bᵀ * W⁻¹ ∧ IsHurwitz (A + B * K) :=
  LinearSystems.gramian_feedback A B hc T hT

/-- Helper (no book label, l17:ex:scalargramian): the Gramian `W̄_T` of the scalar pair
`(a, 1)` is `∫_0^T e^{-2at} dt`. -/
lemma scalargramian_gramian (a T : ℝ) :
    gramian (-!![a]) (1 : Matrix (Fin 1) (Fin 1) ℝ) T =
      !![∫ t in (0)..T, Real.exp (-2 * a * t)] := by
  have hA : (-!![a] : Matrix (Fin 1) (Fin 1) ℝ) = diagonal fun _ => -a := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hA]
  ext i j
  fin_cases i; fin_cases j
  simp only [gramian, expm_diagonal, Matrix.of_apply]
  simp only [Matrix.mul_one, Matrix.transpose_one, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  simp only [Fin.zero_eta, Fin.isValue, cons_val', cons_val_fin_one]
  congr 1
  funext t
  rw [← Real.exp_add]; ring_nf

/-- Helper (no book label, l17:ex:scalargramian): `∫_0^T e^{-2at} dt = (1 - e^{-2aT})/(2a)`. -/
lemma scalargramian_integral (a T : ℝ) (ha : a ≠ 0) :
    (∫ t in (0)..T, Real.exp (-2 * a * t)) = (1 - Real.exp (-2 * a * T)) / (2 * a) := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by simpa using ha),
    integral_exp]
  simp
  field_simp
  ring

/-- Helper (no book label, l17:ex:scalargramian): `(1 + e^{-2x})/(1 - e^{-2x}) = coth x`. -/
lemma scalargramian_coth (x : ℝ) :
    (1 + Real.exp (-2 * x)) / (1 - Real.exp (-2 * x)) = Real.cosh x / Real.sinh x := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hu : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  have hx : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℝ) ≠ 0), hu,
    ← mul_div_mul_left _ _ (Real.exp_pos x).ne']
  congr 1
  · linear_combination Real.exp (-x) * hx
  · linear_combination -Real.exp (-x) * hx

/-- Helper (no book label, l17:ex:scalargramian): `a coth(aT) = |a| coth(|a|T)`. -/
lemma scalargramian_coth_abs (a T : ℝ) :
    a * (Real.cosh (a * T) / Real.sinh (a * T)) =
      |a| * (Real.cosh (|a| * T) / Real.sinh (|a| * T)) := by
  rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h]; simp [neg_mul, Real.cosh_neg, Real.sinh_neg, div_neg]

/-- Helper (no book label, l17:ex:scalargramian): the spectrum of a real `1 × 1` matrix. -/
lemma scalargramian_spectrum (x : ℝ) : spectrum ℂ (toℂ !![x]) = {(x : ℂ)} := by
  have : toℂ !![x] = diagonal fun _ => (x : ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [toℂ]
  rw [this, spectrum_diagonal]
  ext μ; simp

/-- `l17:ex:scalargramian` For `ẋ = ax + u`, `a ≠ 0`, and `T > 0`:
`W̄_T = ∫_0^T e^{-2at} dt = (1 - e^{-2aT})/(2a)`, `K = -1/W̄_T = -2a/(1 - e^{-2aT})`, and the
closed-loop eigenvalue is `a + K = -a(1 + e^{-2aT})/(1 - e^{-2aT}) = -a coth(aT)`. Since
`a coth(aT) = |a| coth(|a|T) > 0`, the closed loop is stable whatever the sign of `a`. As `T → ∞`
the eigenvalue tends to `-|a|` (for `a < 0`, `K → 0`); as `T → 0` the eigenvalue tends to `-∞` and
the gain to `-1/T`.
DECISION: the scalar system is the `1 × 1` pair `A = [a]`, `B = [1]`, `W̄_T = gramian (-A) B T`;
`coth x` is `cosh x / sinh x`; `T → 0` is `T → 0⁺`; "the gain tends to `-1/T`" is asymptotic
equivalence `K ~ -1/T` (the difference `K + 1/T` tends to `-a`, not to `0`). -/
theorem scalargramian_example (a : ℝ) (ha : a ≠ 0) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![a]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun T => -(Bᵀ * (gramian (-A) B T)⁻¹)
    (∀ T : ℝ, 0 < T →
      gramian (-A) B T = !![∫ t in (0)..T, Real.exp (-2 * a * t)] ∧
      (∫ t in (0)..T, Real.exp (-2 * a * t)) = (1 - Real.exp (-2 * a * T)) / (2 * a) ∧
      K T = !![-(2 * a / (1 - Real.exp (-2 * a * T)))] ∧
      A + B * K T = !![-(a * ((1 + Real.exp (-2 * a * T)) / (1 - Real.exp (-2 * a * T))))] ∧
      a * ((1 + Real.exp (-2 * a * T)) / (1 - Real.exp (-2 * a * T))) =
        a * (Real.cosh (a * T) / Real.sinh (a * T)) ∧
      a * (Real.cosh (a * T) / Real.sinh (a * T)) =
        |a| * (Real.cosh (|a| * T) / Real.sinh (|a| * T)) ∧
      0 < a * (Real.cosh (a * T) / Real.sinh (a * T)) ∧
      IsHurwitz (A + B * K T)) ∧
    Tendsto (fun T => (A + B * K T) 0 0) atTop (𝓝 (-|a|)) ∧
    (a < 0 → Tendsto (fun T => K T 0 0) atTop (𝓝 0)) ∧
    Tendsto (fun T => (A + B * K T) 0 0) (𝓝[>] 0) atBot ∧
    (fun T => K T 0 0) ~[𝓝[>] 0] (fun T => -1 / T) := by
  intro A B K
  have hE1 : ∀ T : ℝ, 0 < T → 1 - Real.exp (-2 * a * T) ≠ 0 := by
    intro T hT h
    have : -2 * a * T = 0 := by
      have := sub_eq_zero.1 h
      rw [← Real.exp_zero] at this
      exact (Real.exp_injective this).symm
    have : a * T = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact ha h
    · exact hT.ne' h
  have hK : ∀ T : ℝ, 0 < T → K T = !![-(2 * a / (1 - Real.exp (-2 * a * T)))] := by
    intro T hT
    have hg : gramian (-A) B T = !![(1 - Real.exp (-2 * a * T)) / (2 * a)] := by
      rw [scalargramian_gramian, scalargramian_integral a T ha]
    have hinv : (gramian (-A) B T)⁻¹ = !![2 * a / (1 - Real.exp (-2 * a * T))] := by
      rw [hg]
      have h1 := hE1 T hT
      generalize Real.exp (-2 * a * T) = E at h1 ⊢
      apply Matrix.inv_eq_left_inv
      ext i j; fin_cases i; fin_cases j
      simp
      field_simp
    simp only [K, hinv, B, Matrix.transpose_one, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j; simp
  have hcl : ∀ T : ℝ, 0 < T →
      A + B * K T = !![-(a * ((1 + Real.exp (-2 * a * T)) / (1 - Real.exp (-2 * a * T))))] := by
    intro T hT
    rw [hK T hT]
    have h1 := hE1 T hT
    generalize Real.exp (-2 * a * T) = E at h1 ⊢
    ext i j; fin_cases i; fin_cases j
    simp [A, B]
    field_simp
    ring
  have hcoth : ∀ T : ℝ, a * ((1 + Real.exp (-2 * a * T)) / (1 - Real.exp (-2 * a * T))) =
      a * (Real.cosh (a * T) / Real.sinh (a * T)) := by
    intro T
    rw [← scalargramian_coth]; ring_nf
  have hpos : ∀ T : ℝ, 0 < T → 0 < a * (Real.cosh (a * T) / Real.sinh (a * T)) := by
    intro T hT
    rw [scalargramian_coth_abs]
    have h1 : 0 < |a| := abs_pos.2 ha
    have h2 : 0 < Real.sinh (|a| * T) := Real.sinh_pos_iff.2 (by positivity)
    have h3 : 0 < Real.cosh (|a| * T) := Real.cosh_pos _
    positivity
  -- closed-loop entry in terms of |a|
  have hcl0 : ∀ T : ℝ, 0 < T → (A + B * K T) 0 0 =
      -(|a| * ((1 + Real.exp (-2 * |a| * T)) / (1 - Real.exp (-2 * |a| * T)))) := by
    intro T hT
    rw [hcl T hT]
    simp only [of_apply, cons_val', cons_val_fin_one]
    rw [hcoth, scalargramian_coth_abs, ← scalargramian_coth]
    ring_nf
  have ha' : 0 < |a| := abs_pos.2 ha
  refine ⟨fun T hT => ⟨?_, scalargramian_integral a T ha, hK T hT, hcl T hT, hcoth T,
    scalargramian_coth_abs a T, hpos T hT, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact scalargramian_gramian a T
  · rw [hcl T hT, IsHurwitz, scalargramian_spectrum]
    intro μ hμ
    rw [Set.mem_singleton_iff] at hμ
    subst hμ
    simp only [Complex.ofReal_re]
    have := hpos T hT
    rw [← hcoth] at this
    linarith
  · -- limit at infinity
    have hE : Tendsto (fun T => Real.exp (-2 * |a| * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hlim : Tendsto (fun T =>
        -(|a| * ((1 + Real.exp (-2 * |a| * T)) / (1 - Real.exp (-2 * |a| * T))))) atTop
        (𝓝 (-(|a| * ((1 + 0) / (1 - 0))))) :=
      (((tendsto_const_nhds.add hE).div (tendsto_const_nhds.sub hE) (by norm_num)).const_mul
        _).neg
    simp only [add_zero, sub_zero, div_one, mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (hcl0 T hT).symm
  · intro hneg
    have hE : Tendsto (fun T => 1 - Real.exp (-2 * a * T)) atTop atBot := by
      have : Tendsto (fun T => Real.exp (-2 * a * T)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
      exact tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp this)
    have hlim := ((tendsto_const_nhds (x := 2 * a)).div_atBot hE).neg
    rw [neg_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [hK T hT]; simp
  · -- limit at 0+
    have hcont : Continuous fun T : ℝ => Real.exp (-2 * |a| * T) := by fun_prop
    have h0 : Tendsto (fun T : ℝ => Real.exp (-2 * |a| * T)) (𝓝[>] 0) (𝓝 1) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [mul_zero, Real.exp_zero] at this
    have hden : Tendsto (fun T : ℝ => 1 - Real.exp (-2 * |a| * T)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        rwa [sub_self] at this
      filter_upwards [self_mem_nhdsWithin] with T hT
      have : Real.exp (-2 * |a| * T) < 1 := by
        have : 0 < T := hT
        calc Real.exp (-2 * |a| * T) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
          _ = 1 := Real.exp_zero
      simp only [Set.mem_Ioi]; linarith
    have hnum : Tendsto (fun T : ℝ => 1 + Real.exp (-2 * |a| * T)) (𝓝[>] 0) (𝓝 2) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).add h0
      rwa [one_add_one_eq_two] at this
    have hinv : Tendsto (fun T : ℝ => (1 - Real.exp (-2 * |a| * T))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden
    have hq : Tendsto (fun T : ℝ => (1 + Real.exp (-2 * |a| * T)) *
        (1 - Real.exp (-2 * |a| * T))⁻¹) (𝓝[>] 0) atTop :=
      Filter.Tendsto.pos_mul_atTop (C := (2 : ℝ)) (by norm_num) hnum hinv
    have hlim : Tendsto (fun T : ℝ => -(|a| * ((1 + Real.exp (-2 * |a| * T)) /
        (1 - Real.exp (-2 * |a| * T))))) (𝓝[>] 0) atBot := by
      simp only [div_eq_mul_inv]
      exact tendsto_neg_atTop_atBot.comp (hq.const_mul_atTop ha')
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (hcl0 T hT).symm
  · -- asymptotic equivalence at 0+
    have hd : HasDerivAt (fun t : ℝ => Real.exp (-2 * a * t)) (Real.exp (-2 * a * 0) * (-2 * a))
        0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * a)).exp
      simpa using this
    have hs := hd.tendsto_slope_zero_right
    have hlim := (tendsto_const_nhds (x := -2 * a)).div hs (by simpa using ha)
    have hlim' : Tendsto (fun T => (fun T => K T 0 0) T / (-1 / T)) (𝓝[>] 0) (𝓝 1) := by
      rw [show Real.exp (-2 * a * 0) * (-2 * a) = -2 * a by simp, div_self (by simpa using ha)]
        at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with T hT
      have hT' : (T : ℝ) ≠ 0 := ne_of_gt hT
      rw [hK T hT]
      have := hE1 T hT
      simp only [Pi.div_apply, zero_add, mul_zero, Real.exp_zero, smul_eq_mul, of_apply,
        cons_val', cons_val_fin_one]
      generalize Real.exp (-2 * a * T) = E at this ⊢
      have hE' : E - 1 ≠ 0 := fun h => this (by linarith)
      field_simp
      ring
    exact isEquivalent_of_tendsto_one hlim'

/-! ### 17.6.1 Stabilization of time-varying systems -/

/-- `l17:lem:wdot` For continuous, bounded `A(·)`, `B(·)` and a horizon `T > 0`, the sliding-window
Gramian `W̄_T(t)` is differentiable and
`(d/dt)W̄_T(t) = A(t)W̄_T(t) + W̄_T(t)A(t)ᵀ + E(t) - B(t)B(t)ᵀ`, where
`E(t) = Φ(t, t + T)B(t + T)B(t + T)ᵀΦ(t, t + T)ᵀ ≥ 0`.
DECISION: the §17.6.1 standing assumption "continuous and bounded" is `Continuous A`,
`Continuous B` and a uniform bound on the entries; the derivative is a matrix derivative in the
local `linftyOp` norm (approved `conv-ltv-coefficients`). -/
theorem slidingGramian_deriv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T : ℝ) (hT : 0 < T) (t : ℝ) :
    let E := stm A t (t + T) * B (t + T) * (B (t + T))ᵀ * (stm A t (t + T))ᵀ
    HasDerivAt (slidingGramian A B T)
      (A t * slidingGramian A B T t + slidingGramian A B T t * (A t)ᵀ + E - B t * (B t)ᵀ) t ∧
    E.PosSemidef :=
  LinearSystems.hasDerivAt_slidingGramian A B hA hB hAb hBb T hT t

/-- `l17:thm:ltv` Let `A(·)`, `B(·)` be continuous (and bounded, §17.6.1), let
`ẋ = A(t)x + B(t)u` be uniformly controllable with horizon `T` (constants `c₁`, `c₂`), and
`u = K(t)x` with `K(t) = -B(t)ᵀW̄_T(t)⁻¹`. Then along every trajectory of the closed loop
`ẋ = (A(t) + B(t)K(t))x` the function `V(t, x) = xᵀW̄_T(t)⁻¹x` satisfies
`(d/dt)V(t, x(t)) = -‖B(t)ᵀW̄_T(t)⁻¹x(t)‖₂² - ‖B(t + T)ᵀΦ(t, t + T)ᵀW̄_T(t)⁻¹x(t)‖₂² ≤ 0`, and the
closed loop is uniformly stable: `‖x(t)‖₂ ≤ √(c₂/c₁)‖x(t₀)‖₂` for all `t ≥ t₀`.
DECISION: trajectories are solutions on `[t₀, ∞)` (approved `IsLTVSolutionOn`) for every real
`t₀`; the derivative is taken within `[t₀, ∞)` (one-sided at `t₀`); "uniformly stable" is stated
as the displayed bound, the form the theorem gives; the bridge to Ch. 11's `IsUniformlyStableLTV` is
`gramian_feedback_ltv_uniformlyStable`. -/
theorem gramian_feedback_ltv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (slidingGramian A B T t)⁻¹
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ := fun t => -((B t)ᵀ * H t)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t →
        let w₁ := (B t)ᵀ *ᵥ (H t *ᵥ x t)
        let w₂ := (B (t + T))ᵀ *ᵥ ((stm A t (t + T))ᵀ *ᵥ (H t *ᵥ x t))
        HasDerivWithinAt (fun s => x s ⬝ᵥ (H s *ᵥ x s)) (-(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂)
          (Set.Ici t₀) t ∧
        -(w₁ ⬝ᵥ w₁) - w₂ ⬝ᵥ w₂ ≤ 0 ∧
        Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁) * Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.gramian_feedback_ltv A B hA hB hAb hBb T c₁ c₂ hT hU

/-- `l17:cor:rate` Let `A(·)`, `B(·)` be continuous (and bounded, §17.6.1), let `ẋ = A(t)x + B(t)u`
be uniformly controllable with horizon `T` and constants `c₁`, `c₂`, and `γ > 0`. Then
`u = K_γ(t)x` with `K_γ(t) = -B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹` makes the closed loop uniformly
exponentially stable with rate `γ`:
`‖x(t)‖₂ ≤ e^{γT}√(c₂/c₁)e^{-γ(t - t₀)}‖x(t₀)‖₂` for all `t ≥ t₀`.
DECISION: as l17:thm:ltv (solutions on `[t₀, ∞)`, every real `t₀`); "uniformly exponentially
stable with rate `γ`" is stated as the displayed bound; the bridge to Ch. 11's
`IsUniformlyExponentiallyStableLTV` is `gramian_feedback_rate_ues`. -/
theorem gramian_feedback_rate (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    let K : ℝ → Matrix (Fin m) (Fin n) ℝ :=
      fun t => -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)
    ∀ (t₀ : ℝ) (x : ℝ → Fin n → ℝ), IsLTVSolutionOn (Set.Ici t₀) (fun t => A t + B t * K t) x →
      ∀ t, t₀ ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.exp (γ * T) * Real.sqrt (c₂ / c₁) * Real.exp (-γ * (t - t₀)) *
          Real.sqrt (x t₀ ⬝ᵥ x t₀) :=
  LinearSystems.gramian_feedback_rate A B hA hB hAb hBb T c₁ c₂ hT hU γ hγ

/-- `l17:thm:ltv` (part: Ch. 11 bridge) Under the hypotheses of l17:thm:ltv, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀW̄_T(t)⁻¹)x` is uniformly stable in the sense of Ch. 11 (l11:def:stable).
A bridge to Ch. 11. -/
theorem gramian_feedback_ltv_uniformlyStable (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) :
    IsUniformlyStableLTV (fun t => A t + B t * -((B t)ᵀ * (slidingGramian A B T t)⁻¹)) :=
  LinearSystems.isUniformlyStableLTV_gramian_feedback A B hA hB hAb hBb T c₁ c₂ hT hU

/-- `l17:cor:rate` (part: Ch. 11 bridge) Under the hypotheses of l17:cor:rate, the closed loop
`ẋ = (A(t) - B(t)B(t)ᵀ(W̄_T^{(γ)}(t))⁻¹)x` is uniformly exponentially stable in the sense of Ch. 11
(l11:def:ues). A bridge to Ch. 11. -/
theorem gramian_feedback_rate_ues (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T c₁ c₂ : ℝ) (hT : 0 < T) (hU : IsUniformlyControllable A B T c₁ c₂) (γ : ℝ) (hγ : 0 < γ) :
    IsUniformlyExponentiallyStableLTV
      (fun t => A t + B t * -((B t)ᵀ * (weightedSlidingGramian A B T γ t)⁻¹)) :=
  LinearSystems.isUniformlyExponentiallyStableLTV_gramian_feedback A B hA hB hAb hBb T c₁ c₂ hT hU γ
    hγ

/-! ### 17.7 Stabilizability revisited -/

/-- `l17:thm:stab` `(A, B)` is stabilizable iff some gain `K ∈ ℝ^{m×n}` makes `A + BK` Hurwitz.
More precisely, with `P`, `r = dim ℛ(𝒞)`, `A₁₁`, `A₂₂`, `B₁` as in the controllability
decomposition (l15:thm:ctrb; `x = Pz`), for every `K₁ ∈ ℝ^{m×r}` the gain `K = [K₁ 0]P⁻¹` gives
`σ(A + BK) = σ(A₁₁ + B₁K₁) ∪ σ(A₂₂)`; the first set can be made any conjugate-closed multiset of
size `r` by choosing `K₁`; and `A + BK` is Hurwitz whenever `A₂₂` is Hurwitz and `K₁` places
`σ(A₁₁ + B₁K₁)` in the open left half-plane.
DECISION: stabilizable is the `IsStabilizable`; `P` is any basis matrix of the
decomposition (`IsCtrbBasis`; it includes the book's `P = I` when `r = n` and when
`B = 0`, `r = 0`, where `A₂₂ = P⁻¹AP`); `[K₁ 0]` is a gain `K̂ ∈ ℝ^{m×n}` whose columns `j ≥ r`
vanish, with `K₁ = colsOf (idxSet 0 r) K̂`; "any conjugate-closed multiset of size `r`" is a list
`μ` of length `r` with the `IsConjClosed`, placed with multiplicity. -/
theorem stabilizing_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (IsStabilizable A B ↔ ∃ K : Matrix (Fin m) (Fin n) ℝ, IsHurwitz (A + B * K)) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachSub A B)
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let B₁ := rowsOf (idxSet 0 r) (P⁻¹ * B)
      (∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        spectrum ℂ (toℂ (A + B * (Kh * P⁻¹))) =
          spectrum ℂ (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)) ∪ spectrum ℂ (toℂ A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) ∧
          (toℂ (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ Kh : Matrix (Fin m) (Fin n) ℝ, (∀ i (j : Fin n), r ≤ (j : ℕ) → Kh i j = 0) →
        IsHurwitz A₂₂ → IsHurwitz (A₁₁ + B₁ * colsOf (idxSet 0 r) Kh) →
          IsHurwitz (A + B * (Kh * P⁻¹)) :=
  LinearSystems.isStabilizable_iff_exists_hurwitz_feedback A B

/-- `l17:ex:stab` `A = [-2, 0; 0, -2]`, `b = (1, 1)ᵀ`: `𝒞 = [1, -2; 1, -2]` has rank `1`, the
reachable subspace is the line spanned by `(1, 1)ᵀ`, and the system is not controllable. Every
`u = k₁x₁ + k₂x₂` gives `A + bkᵀ = [-2 + k₁, k₂; k₁, -2 + k₂]` with trace `-4 + k₁ + k₂`,
determinant `4 - 2(k₁ + k₂)` and `det(λI - A - bkᵀ) = (λ + 2)(λ + 2 - k₁ - k₂)`: one eigenvalue
moves to `-2 + k₁ + k₂`, the other stays at `-2`. The system is stabilizable and any
`k₁ + k₂ < 2` stabilizes. With `p₁ = (1, 1)ᵀ`, `p₂ = (1, 0)ᵀ`: `P = [1, 1; 1, 0]`,
`P⁻¹ = [0, 1; 1, -1]`, `Â = P⁻¹AP = [-2, 0; 0, -2]`, `B̂ = P⁻¹b = (1, 0)ᵀ`, so `A₁₁ = -2`,
`A₁₂ = 0`, `A₂₂ = -2`, `B₁ = 1`. `K₁ = μ + 2` places the controllable part at `μ`, and
`K = [K₁ 0]P⁻¹ = [0, μ + 2]` puts the movable eigenvalue at `μ`. The left eigenvector
`η = (1, -1)ᵀ` has `ηᵀA = -2ηᵀ` and `ηᵀb = 0`. With `diag(-2, 2)` the system would be controllable;
with `diag(2, 2)` the pinned eigenvalue `2` stays for every gain and no feedback stabilizes.
DECISION: the `1 × 1` blocks are read as entries of `Â`, `B̂`; `μ` is real (a single movable
eigenvalue of a real matrix). -/
theorem stab_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 0; 0, -2]
    let b : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 0]
    (ctrbMatrix A b).submatrix id (fun j : Fin 2 => (j, (0 : Fin 1))) = !![1, -2; 1, -2] ∧
    (ctrbMatrix A b).rank = 1 ∧ reachSub A b = Submodule.span ℝ {![1, 1]} ∧
    ¬ (∀ T, 0 < T → ControllableOn A b T) ∧
    (∀ k₁ k₂ : ℝ, A + b * !![k₁, k₂] = !![-2 + k₁, k₂; k₁, -2 + k₂] ∧
      (A + b * !![k₁, k₂]).trace = -4 + k₁ + k₂ ∧
      (A + b * !![k₁, k₂]).det = 4 - 2 * (k₁ + k₂) ∧
      (A + b * !![k₁, k₂]).charpoly = (X + 2) * (X + 2 - Polynomial.C (k₁ + k₂)) ∧
      spectrum ℂ (toℂ (A + b * !![k₁, k₂])) = {-2, ((-2 + k₁ + k₂ : ℝ) : ℂ)}) ∧
    IsStabilizable A b ∧
    (∀ k₁ k₂ : ℝ, k₁ + k₂ < 2 → IsHurwitz (A + b * !![k₁, k₂])) ∧
    IsCtrbBasis A b P ∧ P⁻¹ = !![0, 1; 1, -1] ∧
    P⁻¹ * A * P = !![-2, 0; 0, -2] ∧ P⁻¹ * b = !![1; 0] ∧
    (∀ μ : ℝ, -2 + 1 * (μ + 2) = μ ∧ !![μ + 2, 0] * P⁻¹ = !![0, μ + 2] ∧
      (A + b * !![0, μ + 2]).charpoly = (X + 2) * (X - Polynomial.C μ)) ∧
    (![1, -1] ᵥ* A = (-2 : ℝ) • ![1, -1] ∧ ![1, -1] ᵥ* b = 0) ∧
    (∀ T, 0 < T → ControllableOn !![-2, 0; 0, 2] b T) ∧
    ∀ k : Matrix (Fin 1) (Fin 2) ℝ, (2 : ℂ) ∈ spectrum ℂ (toℂ (!![2, 0; 0, 2] + b * k)) ∧
      ¬ IsHurwitz (!![2, 0; 0, 2] + b * k) := by
  intro A b P
  have hcl : ∀ k₁ k₂ : ℝ, A + b * !![k₁, k₂] = !![-2 + k₁, k₂; k₁, -2 + k₂] := fun k₁ k₂ => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, b]
  have hspec : ∀ k₁ k₂ : ℝ,
      spectrum ℂ (toℂ (A + b * !![k₁, k₂])) = {-2, ((-2 + k₁ + k₂ : ℝ) : ℂ)} := fun k₁ k₂ =>
    spectrum_toℂ_fin_two _ _ _ fun μ => by rw [hcl]; simp; ring
  have hR : reachSub A b = Submodule.span ℝ {![1, 1]} := by
    apply le_antisymm
    · rintro v ⟨w, rfl⟩
      refine Submodule.mem_span_singleton.2 ⟨w (0, 0) - 2 * w (1, 0), ?_⟩
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, ctrbMatrix, Fintype.sum_prod_type, A, b,
          Matrix.mul_apply] <;> ring
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨Pi.single (0, 0) 1, ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, ctrbMatrix, Fintype.sum_prod_type, A, b]
  have hr : Module.finrank ℝ (reachSub A b) = 1 := by
    rw [hR, finrank_span_singleton]
    intro h
    have := congrFun h 0
    simp at this
  have hPi : P⁻¹ = !![0, 1; 1, -1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply]
  have hH : ∀ k₁ k₂ : ℝ, k₁ + k₂ < 2 → IsHurwitz (A + b * !![k₁, k₂]) := by
    intro k₁ k₂ hk μ hμ
    rw [hspec] at hμ
    rcases hμ with rfl | hμ
    · norm_num
    · rw [Set.mem_singleton_iff] at hμ
      subst hμ
      simp only [Complex.ofReal_re]
      linarith
  refine ⟨?_, hr, hR, ?_, fun k₁ k₂ => ⟨hcl k₁ k₂, ?_, ?_, ?_, hspec k₁ k₂⟩, ?_, hH, ⟨?_, ?_⟩,
    hPi, ?_, ?_, fun μ => ⟨by ring, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, fun k => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ctrbMatrix, A, b, Matrix.mul_apply]
  · intro h
    have := (controllableOn_iff_det_ctrb A b one_pos).1 (h 1 one_pos)
    simp [Matrix.det_fin_two, ctrbMatrix, A, b, Matrix.mul_apply] at this
  · rw [hcl]; simp [Matrix.trace_fin_two]; ring
  · rw [hcl]; simp [Matrix.det_fin_two]; ring
  · rw [charpoly_fin_two_of (t := -4 + (k₁ + k₂)) (d := 4 - 2 * (k₁ + k₂))
      (by rw [hcl]; simp [Matrix.trace_fin_two]; ring)
      (by rw [hcl]; simp [Matrix.det_fin_two]; ring)]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring
  · exact (isStabilizable_iff_exists_hurwitz_feedback A b).1.2
      ⟨!![0, 0], hH 0 0 (by norm_num)⟩
  · rw [Matrix.det_fin_two]; norm_num [P]
  · intro j hj
    rw [hr] at hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rw [hR]
    exact Submodule.mem_span_singleton.2 ⟨1, by ext i; fin_cases i <;> simp [P]⟩
  · rw [hPi]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, A, Matrix.mul_apply]
  · rw [hPi]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [b, Matrix.mul_apply]
  · rw [hPi]; ext i j; fin_cases i; fin_cases j <;> norm_num [Matrix.mul_apply]
  · rw [charpoly_fin_two_of (t := -4 + (μ + 2)) (d := 4 - 2 * (μ + 2))
      (by rw [hcl]; simp [Matrix.trace_fin_two]; ring)
      (by rw [hcl]; simp [Matrix.det_fin_two]; ring)]
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring
  · ext j; fin_cases j <;> simp [A, Matrix.vecMul, dotProduct]
  · ext j; fin_cases j; simp [b, Matrix.vecMul, dotProduct]
  · exact controllable_fin_two _ _ (by norm_num [b, Matrix.mul_apply])
  · have h2 : (2 : ℂ) ∈ spectrum ℂ (toℂ (!![2, 0; 0, 2] + b * k)) := by
      rw [mem_spectrum_fin_two_iff]
      simp [toℂ, b]
      ring
    exact ⟨h2, fun h => by have := h 2 h2; norm_num at this⟩

/-! ### 17.8 Discrete-time placement -/

/-- `l17:thm:dt` (part: general) `(A, B)` is reachable, `rank 𝒞(A, B) = n`, iff for every monic
real `χ_d` of degree `n` there is `K ∈ ℝ^{m×n}` with `det(λI - A - BK) = χ_d(λ)`. If `(A, B)` is
not reachable, the eigenvalues of the unreachable block are eigenvalues of `A + BK` for every `K`,
and `A + BK` can be made Schur iff those eigenvalues lie in the open unit disk.
DECISION: "the unreachable block" is `A₂₂` of the controllability decomposition for any admissible
basis `P` (approved `IsCtrbBasis`, discrete-time decomposition l15:thm:dt). -/
theorem dt_placement (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ((ctrbMatrix A B).rank = n ↔ ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
      ∃ K : Matrix (Fin m) (Fin n) ℝ, (A + B * K).charpoly = χd) ∧
    ((ctrbMatrix A B).rank ≠ n → ∀ P : Matrix (Fin n) (Fin n) ℝ, IsCtrbBasis A B P →
      let r := Module.finrank ℝ (reachSub A B)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      (∀ K : Matrix (Fin m) (Fin n) ℝ, spectrum ℂ (toℂ A₂₂) ⊆ spectrum ℂ (toℂ (A + B * K))) ∧
      ((∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K)) ↔
        ∀ μ ∈ spectrum ℂ (toℂ A₂₂), ‖μ‖ < 1)) :=
  LinearSystems.dt_placement A B

/-- `l17:thm:dt` (part: single input) For a single input, `rank 𝒞(A, b) = n` and `χ_d` monic real
of degree `n`, the gain with `det(λI - A - bkᵀ) = χ_d(λ)` is unique and given by Ackermann's
formula `kᵀ = -e_nᵀ𝒞⁻¹χ_d(A)`.
DECISION: "unique and given by" is: a gain achieves `χ_d` iff it equals the formula. -/
theorem dt_placement_single (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hr : (ctrbMatrix A b).rank = n) (χd : ℝ[X]) (hm : χd.Monic) (hd : χd.natDegree = n) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ k : Matrix (Fin 1) (Fin n) ℝ, (A + b * k).charpoly = χd ↔
      k = -(p * Polynomial.aeval A χd) :=
  LinearSystems.dt_placement_single A b hr χd hm hd

/-- `l17:def:deadbeat` A state feedback `u = Kx` for `x(k + 1) = Ax(k) + Bu(k)` is deadbeat if
`A + BK` is nilpotent, i.e. if every eigenvalue of `A + BK` is zero.
DECISION: "deadbeat" is Mathlib's `IsNilpotent (A + B * K)` (no new definition); the "i.e." is
stated as an equivalence, eigenvalues over `ℂ`. -/
theorem deadbeat_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    IsNilpotent (A + B * K) ↔ ∀ μ ∈ spectrum ℂ (toℂ (A + B * K)), μ = 0 :=
  LinearSystems.isNilpotent_iff_spectrum_zero A B K

/-- `l17:pro:deadbeat` If `u = Kx` is deadbeat then `(A + BK)ⁿ = 0`, so the closed-loop state
satisfies `x(k) = 0` for every `k ≥ n` and every `x(0)`. If `(A, B)` is reachable, a deadbeat gain
exists.
DECISION: the closed-loop state is any sequence with `x(k + 1) = Ax(k) + B(Kx(k))`; reachable is
`rank 𝒞(A, B) = n` (l17:thm:dt). -/
theorem deadbeat_prop (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K) →
      (A + B * K) ^ n = 0 ∧
      ∀ x : ℕ → Fin n → ℝ, (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ (K *ᵥ x k)) →
        ∀ k, n ≤ k → x k = 0) ∧
    ((ctrbMatrix A B).rank = n → ∃ K : Matrix (Fin m) (Fin n) ℝ, IsNilpotent (A + B * K)) :=
  LinearSystems.deadbeat A B

/-- `l17:pro:deadbeat` (part: single input) For a single input with `rank 𝒞(A, b) = n` the deadbeat
gain is unique and equals `kᵀ = -e_nᵀ𝒞⁻¹Aⁿ`. -/
theorem deadbeat_single (A : Matrix (Fin n) (Fin n) ℝ) (b : Matrix (Fin n) (Fin 1) ℝ)
    (hr : (ctrbMatrix A b).rank = n) :
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin n => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin n) ℝ := (ccfB 1).transpose * 𝒞⁻¹
    ∀ k : Matrix (Fin 1) (Fin n) ℝ, IsNilpotent (A + b * k) ↔ k = -(p * A ^ n) :=
  LinearSystems.deadbeat_single A b hr

/-- `l17:ex:deadbeat` The zero-order-hold cart with period `1`, `A = [1, 1; 0, 1]`,
`b = (½, 1)ᵀ`: the open-loop eigenvalue is `1`, a double root on the unit circle;
`𝒞 = [½, 3/2; 1, 1]`, `det 𝒞 = -1`, `𝒞⁻¹ = [-1, 3/2; 1, -½]`, `p = [1, -½]`,
`A² = [1, 2; 0, 1]`, `kᵀ = -pA² = -[1, 3/2] = [-1, -3/2]` (`u = -q - (3/2)q̇`); the closed-loop
matrix is `[½, ¼; -1, -½]`, with trace `0` and determinant `-¼ + ¼ = 0`, so `(A + bkᵀ)² = 0`.
From `x(0) = (1, 0)ᵀ`: `u(0) = -1`, `x(1) = (½, -1)ᵀ`, `u(1) = -½ + 3/2 = 1`, `x(2) = 0`, and the
state stays at the origin thereafter.
DECISION: the closed-loop trajectory is `x(k) = (A + bkᵀ)ᵏx(0)` (it satisfies
`x(k + 1) = Ax(k) + bu(k)`, `u(k) = kᵀx(k)`, stated); "on the unit circle" is `|1| = 1`. -/
theorem deadbeat_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let b : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
    let 𝒞 := (ctrbMatrix A b).submatrix id (fun j : Fin 2 => (j, (0 : Fin 1)))
    let p : Matrix (Fin 1) (Fin 2) ℝ := !![1, -1/2]
    let k : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -3/2]
    let x : ℕ → Fin 2 → ℝ := fun j => (A + b * k) ^ j *ᵥ ![1, 0]
    (A.charpoly = (X - 1) ^ 2 ∧ spectrum ℂ (toℂ A) = {1} ∧ ‖(1 : ℂ)‖ = 1) ∧
    𝒞 = !![1/2, 3/2; 1, 1] ∧ 𝒞.det = -1 ∧ 𝒞⁻¹ = !![-1, 3/2; 1, -1/2] ∧
    (ccfB 1).transpose * 𝒞⁻¹ = p ∧ A ^ 2 = !![1, 2; 0, 1] ∧ p * A ^ 2 = !![1, 3/2] ∧
    -(p * A ^ 2) = k ∧
    A + b * k = !![1/2, 1/4; -1, -1/2] ∧ (A + b * k).trace = 0 ∧
    (A + b * k).det = -1/4 + 1/4 ∧ (A + b * k).det = 0 ∧ (A + b * k) ^ 2 = 0 ∧
    (∀ j, x (j + 1) = A *ᵥ x j + b *ᵥ (k *ᵥ x j)) ∧
    (k *ᵥ x 0) 0 = -1 ∧ x 1 = ![1/2, -1] ∧ (k *ᵥ x 1) 0 = -1/2 + 3/2 ∧ (k *ᵥ x 1) 0 = 1 ∧
    x 2 = 0 ∧ ∀ j, 2 ≤ j → x j = 0 := by
  intro A b 𝒞 p k x
  have hcl : A + b * k = !![1/2, 1/4; -1, -1/2] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, b, k, Matrix.mul_apply]
  have hsq : (A + b * k) ^ 2 = 0 := by
    rw [hcl, sq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have hC : 𝒞 = !![1/2, 3/2; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [𝒞, A, b, ctrbMatrix, Matrix.mul_apply]
  have hCi : 𝒞⁻¹ = !![-1, 3/2; 1, -1/2] := by
    rw [hC]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  have hA2 : A ^ 2 = !![1, 2; 0, 1] := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply]
  have hpA : p * A ^ 2 = !![1, 3/2] := by
    rw [hA2]; ext i j; fin_cases i; fin_cases j <;> norm_num [p, Matrix.mul_apply]
  have hspec : spectrum ℂ (toℂ A) = {1} := by
    rw [spectrum_toℂ_fin_two A 1 1 fun μ => by simp [A], Set.pair_eq_singleton]
  have hrec : ∀ j, x (j + 1) = A *ᵥ x j + b *ᵥ (k *ᵥ x j) := fun j => by
    simp only [x]
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hx1 : x 1 = ![1/2, -1] := by
    simp only [x, pow_one, hcl]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
  have hx2 : ∀ j, 2 ≤ j → x j = 0 := fun j hj => by
    simp only [x]
    rw [← Nat.add_sub_cancel' hj, pow_add, hsq, Matrix.zero_mul, Matrix.zero_mulVec]
  refine ⟨⟨?_, hspec, by simp⟩, hC, ?_, hCi, ?_, hA2, hpA, ?_, hcl, ?_, ?_, ?_, hsq, hrec, ?_,
    hx1, ?_, ?_, hx2 2 le_rfl, hx2⟩
  · rw [charpoly_fin_two_of (t := 2) (d := 1) (by norm_num [A, Matrix.trace_fin_two])
      (by norm_num [A, Matrix.det_fin_two])]
    simp only [map_ofNat, map_one]
    ring
  · rw [hC]; norm_num [Matrix.det_fin_two]
  · have hp : (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) *
        (!![-1, 3/2; 1, -1/2] : Matrix (Fin 2) (Fin 2) ℝ) = p := by
      ext i j; fin_cases i; fin_cases j <;> norm_num [p, Matrix.mul_apply]
    rw [hCi, ccfB_transpose_two]
    exact hp
  · rw [hpA]; ext i j; fin_cases i; fin_cases j <;> norm_num [k]
  · rw [hcl]; norm_num [Matrix.trace_fin_two]
  · rw [hcl]; norm_num [Matrix.det_fin_two]
  · rw [hcl]; norm_num [Matrix.det_fin_two]
  · simp [x, k, Matrix.mulVec, dotProduct]
  · rw [hx1]; norm_num [k, Matrix.mulVec, dotProduct]
  · rw [hx1]; norm_num [k, Matrix.mulVec, dotProduct]

/-- Helper (no book label, l17:ex:deadbeat): a real `2 × 2` matrix is nilpotent iff its trace and
determinant vanish. -/
lemma isNilpotent_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNilpotent M ↔ M.trace = 0 ∧ M.det = 0 := by
  rw [isNilpotent_iff_charpoly_eq_X_pow, Matrix.charpoly_fin_two]
  constructor
  · intro h
    have h1 := congrArg (fun q : ℝ[X] => q.coeff 1) h
    have h0 := congrArg (fun q : ℝ[X] => q.coeff 0) h
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
      Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
      coeff_mul_X, coeff_C, zero_sub, add_zero, neg_eq_zero, OfNat.zero_ne_ofNat,
      mul_coeff_zero, coeff_X, one_ne_zero, mul_zero, sub_self, zero_add] at h1 h0
    exact ⟨h1, h0⟩
  · rintro ⟨ht, hd⟩
    simp [ht, hd]

/-- `l17:ex:deadbeat` (part: period `h`) "A deadbeat controller ... the price is paid in the size of
the input, which grows like `1/h²` as the sampling period `h` shrinks": for the cart sampled by a
zero-order hold with period `h > 0`, `A_h = [1, h; 0, 1]`, `b_h = (h²/2, h)ᵀ` (l07:ex:doubleint),
the deadbeat gain is unique and equals `k_hᵀ = [-1/h², -3/(2h)]`, and from the example's initial
state `x(0) = (1, 0)ᵀ` the first input is `u(0) = -1/h²`, of order `1/h²` as `h → 0⁺`.
DECISION: the claim is formalized (it is precise, though the book leaves it to
l17:prob:deadbeat); "the size of the input" is `|u(0)|` from the example's initial state; "grows
like" is `Θ` (approved `conv-asymptotic-order`). -/
theorem deadbeat_example_period :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun h => !![1, h; 0, 1]
    let b : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun h => !![h ^ 2 / 2; h]
    let k : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun h => !![-1 / h ^ 2, -3 / (2 * h)]
    (∀ h : ℝ, 0 < h →
      (∀ k' : Matrix (Fin 1) (Fin 2) ℝ, IsNilpotent (A h + b h * k') ↔ k' = k h) ∧
      (k h *ᵥ ![1, 0]) 0 = -1 / h ^ 2) ∧
    (fun h => |(k h *ᵥ ![1, 0]) 0|) =Θ[𝓝[>] 0] fun h => 1 / h ^ 2 := by
  intro A b k
  have hk : ∀ h : ℝ, (k h *ᵥ ![1, 0]) 0 = -1 / h ^ 2 := by
    intro h; simp [k, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨fun h hh => ⟨fun k' => ?_, hk h⟩, ?_⟩
  · rw [isNilpotent_fin_two_iff]
    have hh0 : h ≠ 0 := hh.ne'
    simp only [A, b, k, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_one]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      zero_add]
    constructor
    · rintro ⟨ht, hd⟩
      have hq : k' 0 1 = -3 / (2 * h) := by
        field_simp
        nlinarith [ht, hd]
      have hp : k' 0 0 = -1 / h ^ 2 := by
        field_simp
        nlinarith [ht, hd]
      ext i j
      fin_cases i; fin_cases j <;> simp [hp, hq]
    · rintro rfl
      simp
      constructor <;> field_simp <;> ring
  · have : (fun h => |(k h *ᵥ ![1, 0]) 0|) = fun h => 1 / h ^ 2 := by
      funext h; rw [hk, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    rw [this]

end LinearSystemsBook.Ch17

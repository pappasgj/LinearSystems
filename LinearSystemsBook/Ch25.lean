/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 25 (The Kalman Filter)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label. It builds on the
Ch. 23 definitions (random vectors, `stochTraj`) and the Ch. 24 Gaussian notions
(`IsGaussianVec`, `IsGaussianVecPSD`, `gaussianMeasurePSD`); the definitions new with it are in
the library: `IsGaussMarkov`, `gmState`, `gmOutput`,
`outSigma`, `outStack`,
`condEst`, `condErrCov`, `kfGain`, `kfRic`, `kfLyap`, `kfPred`, `kfFilt`, `IsFilterARESolution`,
`IsStabilizingFilterARE`, `observerPred` (module `Estimation/KalmanFilter`).

Conventions:
- the probability space is a measure space `Ω` whose `volume` is a probability measure (Ch. 23);
  a random vector is `x : Ω → Fin n → ℝ`, `E[·]` is `∫ ω, ·`, independence is Mathlib's
  `IndepFun` / `iIndepFun`; Gaussian notions are Ch. 24's: `x ~ 𝒩(μ, Σ)` with
  `Σ > 0` is `IsGaussianVec x μ Σ`; possibly degenerate (wherever the book allows a singular
  covariance) it is `IsGaussianVecPSD x μ Σ` (`x = μ + Gw` on the same `Ω`); "jointly Gaussian,
  possibly degenerate" is `∃ μ Σ, IsGaussianVecPSD` of the stacked vector (indexed by a sum of
  index types); the error of a conditional expectation (defined only a.e.) is `𝒩(0, Λ)` in law,
  `HasLaw · (gaussianMeasurePSD 0 Λ)`; conditional laws are `gaussianMeasurePSD`;
- the linear Gauss–Markov model is `IsGaussMarkov W V μ₀ Σ₀ x₀ w v` with states
  `x = gmState A B u x₀ w` and outputs `y = gmOutput C x v`; the input `u : ℕ → ℝᵐ` is
  deterministic;
- `Y_s = (y(0), …, y(s))`: `x̂(t | s) = E[x(t) | Y_s]` is `condEst x y t (s + 1)` (conditional
  expectation given `outSigma y (s + 1)`, the σ-algebra of the first `s + 1` outputs; defined up
  to a.e. equality, so estimate identities are `=ᵐ`), `Σ(t | s)` is `condErrCov x y t (s + 1)`;
  `s = -1` is `k = 0` (no data); `Y_s` as one vector of `ℝ^{(s+1)p}` is `outStack y (s + 1)`;
- the filter itself is the deterministic recursion `kfPred` / `kfFilt` run on the observed values
  `fun s => y s ω`; `M_t = kfGain C V Σ(t | t-1)`, `Ric_f = kfRic`, `𝒯_L = kfLyap`; the Riccati
  iterates from `Σ₀` are `(kfRic A C W V)^[t] Σ₀`;
- `X ≤ Y` is `(Y - X).PosSemidef`, `X > 0` is `X.PosDef`; `≈` is half a unit in the last printed
  digit (`conv-approx`); discrete-time controllable / observable is `∃ N, ControllableIn …` /
  `∃ N, ObservableIn …` (approved Ch. 13 convention); Schur is the approved `IsSchur`.
-/

open Matrix Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix

namespace LinearSystemsBook.Ch25

open LinearSystems

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

/-! ## 25.1 Linear systems driven by random inputs -/

/-- `l25:pro:random` For `x(t+1) = Ax(t) + Bu(t)` with random `x(0)` and inputs `u(t)`, the means
satisfy `μ_x(t+1) = Aμ_x(t) + Bμ_u(t)` and the covariances
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ + AΣ_{xu}(t)Bᵀ + BΣ_{ux}(t)Aᵀ`.
DECISION: `x(0)` and every `u(t)` have finite second moments (so that the means and covariances
exist); the states are any sequence of random vectors satisfying the recursion for every outcome;
`Σ_{xu}(t)` is the cross-covariance `crossCovMat (x t) (u t)`. -/
theorem random [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (_hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (_hx₀ : HasFiniteSecondMoments (x 0)) (_hu : ∀ t, HasFiniteSecondMoments (u t)) (t : ℕ) :
    meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ meanVec (u t) ∧
    covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ +
      A * crossCovMat (x t) (u t) * Bᵀ + B * crossCovMat (u t) (x t) * Aᵀ :=
  LinearSystems.stochSystem_random_input_moments A B x u _hx _hx₀ _hu t

/-- `l25:cor:uncorrelated` If `Σ_{xu}(t) = 0` for every `t`, then
`Σ_x(t+1) = AΣ_x(t)Aᵀ + BΣ_u(t)Bᵀ`. If moreover `Σ_u(t) = Σ_u` is constant and `A` is Schur, then
`Σ_x(t)` converges, for every `Σ_x(0)`, to the unique solution `Σ_x` of the Stein equation
`Σ_x = AΣ_xAᵀ + BΣ_uBᵀ`.
DECISION: the setting of `random`; "for every `Σ_x(0)`" is the quantification over every system
(every `x(0)`); "the unique solution" is: exactly one solution exists, and the covariances converge
to it. -/
theorem uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (_hx : ∀ t ω, x (t + 1) ω = A *ᵥ x t ω + B *ᵥ u t ω)
    (_hx₀ : HasFiniteSecondMoments (x 0)) (_hu : ∀ t, HasFiniteSecondMoments (u t))
    (_hxu : ∀ t, crossCovMat (x t) (u t) = 0) :
    (∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + B * covMat (u t) * Bᵀ) ∧
    ∀ Su : Matrix (Fin m) (Fin m) ℝ, (∀ t, covMat (u t) = Su) → IsSchur A →
      (∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + B * Su * Bᵀ →
        Tendsto (fun t => covMat (x t)) atTop (𝓝 S) :=
  LinearSystems.stochSystem_uncorrelated_input_moments A B x u _hx _hx₀ _hu _hxu

/-- Helper (no book label, Ch. 25 examples): a symmetric `2 × 2` matrix with `a > 0` and
`b² ≤ ac` is positive semidefinite. -/
lemma posSemidef_two_two {a b c : ℝ} (ha : 0 < a) (hd : b ^ 2 ≤ a * c) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  refine psd_of_quad (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun z => ?_
  simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  have h : 0 ≤ a * (a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2) := by
    nlinarith [sq_nonneg (a * z 0 + b * z 1), sq_nonneg (z 1)]
  have h2 : 0 ≤ a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith) ha
  nlinarith [h2]

/-- Helper (no book label, l25:ex:steady): `A diag(8/7, 1) Aᵀ = 0.92 diag(8/7, 1)` for the
example's `A`. -/
lemma steady_Q :
    (!![0.6, -0.8; 0.7, 0.6] : Matrix (Fin 2) (Fin 2) ℝ) * !![8 / 7, 0; 0, 1] *
      (!![0.6, -0.8; 0.7, 0.6] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ =
      (0.92 : ℝ) • !![8 / 7, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Helper (no book label, Ch. 25 examples): equality of `2 × 2` matrices entrywise. -/
lemma two_two_eq_iff {a b c d a' b' c' d' : ℝ} :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) = !![a', b'; c', d'] ↔
      a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1,
      by simpa using congrFun (congrFun h 1) 0, by simpa using congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Helper (no book label, l25:ex:steady): congruence preserves positive semidefiniteness. -/
lemma psd_conj_two {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    (F : Matrix (Fin k) (Fin k) ℝ) : (F * M * Fᵀ).PosSemidef := by
  simpa using lqr_psd_conj hM Fᵀ

/-- `l25:ex:steady` `A = [0.6, -0.8; 0.7, 0.6]`, `W = I`. The characteristic polynomial is
`λ² - 1.2λ + 0.92`, the roots `0.6 ± 0.748i` have modulus `√0.92 ≈ 0.959`, so `A` is Schur. With
`Σ_x = [s₁, s₂; s₂, s₃]` the Stein equation `Σ_x = AΣ_xAᵀ + I` is the displayed linear system, with
the unique solution `[3125/234, -25/936; -25/936, 1375/117] ≈ [13.35, -0.03; -0.03, 11.75]`;
the standard deviations are about `3.65` and `3.4`, more than three times the noise's (`1`), and
`1/(1 - 0.959²) ≈ 12`. From `Σ_x(0) = 0` and `Σ_x(0) = 100I` the entry `Σ₁₁(t)` approaches
`13.35`, the first from below, within one percent after sixty steps, the second from above.
DECISION: the covariances of the figure are the iterates of `Σ ↦ AΣAᵀ + I` (l25:cor:uncorrelated
with `B = I`, `Σ_u = W`); "from below / above" is `Σ₁₁(t) ≤ / ≥ s₁` for every `t`; "within one
percent after sixty steps" is `|Σ₁₁(t) - s₁| < 0.01 s₁` for every `t ≥ 60`; "noise accumulates
over about 12 steps" is the displayed number only; "more slowly" and the closing remarks are not
formalized. -/
theorem steady_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0.6, -0.8; 0.7, 0.6]
    let Sx : Matrix (Fin 2) (Fin 2) ℝ := !![3125 / 234, -25 / 936; -25 / 936, 1375 / 117]
    let cov : Matrix (Fin 2) (Fin 2) ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun S₀ t => (fun S => A * S * Aᵀ + 1)^[t] S₀
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C 1.2 * Polynomial.X + Polynomial.C 0.92 ∧
    spectrum ℂ (toℂ A) = {⟨0.6, Real.sqrt 0.56⟩, ⟨0.6, -Real.sqrt 0.56⟩} ∧
    |Real.sqrt 0.56 - 0.748| < 0.0005 ∧
    (∀ μ ∈ spectrum ℂ (toℂ A), ‖μ‖ = Real.sqrt 0.92) ∧ |Real.sqrt 0.92 - 0.959| < 0.0005 ∧
    IsSchur A ∧
    (∀ s₁ s₂ s₃ : ℝ, (!![s₁, s₂; s₂, s₃] = A * !![s₁, s₂; s₂, s₃] * Aᵀ + 1 ↔
      s₁ = 0.36 * s₁ - 0.96 * s₂ + 0.64 * s₃ + 1 ∧
      s₂ = 0.42 * s₁ - 0.20 * s₂ - 0.48 * s₃ ∧
      s₃ = 0.49 * s₁ + 0.84 * s₂ + 0.36 * s₃ + 1)) ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℝ, S = A * S * Aᵀ + 1 ↔ S = Sx) ∧
    |(3125 / 234 : ℝ) - 13.35| < 0.005 ∧ |(-25 / 936 : ℝ) - (-0.03)| < 0.005 ∧
    |(1375 / 117 : ℝ) - 11.75| < 0.005 ∧
    |Real.sqrt (3125 / 234) - 3.65| < 0.005 ∧ |Real.sqrt (1375 / 117) - 3.4| < 0.05 ∧
    3 * 1 < Real.sqrt (3125 / 234) ∧ 3 * 1 < Real.sqrt (1375 / 117) ∧
    |1 / (1 - (0.959 : ℝ) ^ 2) - 12| < 0.5 ∧
    Tendsto (fun t => cov 0 t 0 0) atTop (𝓝 (3125 / 234)) ∧
    Tendsto (fun t => cov 100 t 0 0) atTop (𝓝 (3125 / 234)) ∧
    (∀ t, cov 0 t 0 0 ≤ 3125 / 234) ∧
    (∀ t, 60 ≤ t → |cov 0 t 0 0 - 3125 / 234| < 0.01 * (3125 / 234)) ∧
    (∀ t, 3125 / 234 ≤ cov 100 t 0 0) := by
  intro A Sx cov
  have hAt : Aᵀ = !![0.6, 0.7; -0.8, 0.6] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hMg : ∀ a b c d : ℝ, A * !![a, b; c, d] * Aᵀ + 1 =
      !![0.36 * a - 0.48 * b - 0.48 * c + 0.64 * d + 1, 0.42 * a + 0.36 * b - 0.56 * c - 0.48 * d;
        0.42 * a - 0.56 * b + 0.36 * c - 0.48 * d,
        0.49 * a + 0.42 * b + 0.42 * c + 0.36 * d + 1] := by
    intro a b c d
    rw [hAt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A] <;> ring
  have hSx : Sx = A * Sx * Aᵀ + 1 := by
    rw [hAt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Sx] <;> norm_num
  have hcov : ∀ S₀ t, cov S₀ t = Sx + A ^ t * (S₀ - Sx) * Aᵀ ^ t := by
    intro S₀ t
    induction t with
    | zero => simp [cov]
    | succ t ih =>
      change (fun S => A * S * Aᵀ + 1)^[t + 1] S₀ = _
      rw [Function.iterate_succ_apply']
      change A * cov S₀ t * Aᵀ + 1 = _
      rw [ih, Matrix.mul_add, Matrix.add_mul, add_right_comm, ← hSx, pow_succ' A, pow_succ Aᵀ]
      simp only [Matrix.mul_assoc]
  -- the spectrum
  have h56 : Real.sqrt 0.56 * Real.sqrt 0.56 = 0.56 := Real.mul_self_sqrt (by norm_num)
  have hspec : spectrum ℂ (toℂ A) = {⟨0.6, Real.sqrt 0.56⟩, ⟨0.6, -Real.sqrt 0.56⟩} := by
    rw [spectrum_conj_pair A 0.6 0.56 1 one_ne_zero (by norm_num)
      (by simp [A]; norm_num) (by simp [A]; norm_num)]
    congr 1
    · apply Complex.ext <;> simp
    · congr 1; apply Complex.ext <;> simp
  have hnorm : ∀ μ ∈ spectrum ℂ (toℂ A), ‖μ‖ = Real.sqrt 0.92 := by
    intro μ hμ
    have hn := norm_conj_pair 0.6 0.56 1 (by norm_num)
    rw [spectrum_conj_pair A 0.6 0.56 1 one_ne_zero (by norm_num)
      (by simp [A]; norm_num) (by simp [A]; norm_num)] at hμ
    have h92 : Real.sqrt ((0.6 : ℝ) ^ 2 + 0.56) / |(1 : ℝ)| = Real.sqrt 0.92 := by norm_num
    rcases hμ with rfl | hμ
    · rw [← h92]; exact_mod_cast hn.1
    · rw [Set.mem_singleton_iff] at hμ; rw [hμ, ← h92]; exact_mod_cast hn.2
  have h92b : |Real.sqrt 0.92 - 0.959| < 0.0005 := by
    rw [abs_sub_lt_iff]; constructor
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; norm_num
    · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]; norm_num
  have hA : IsSchur A := fun μ hμ => by
    rw [hnorm μ hμ, Real.sqrt_lt' one_pos]; norm_num
  -- the Lyapunov certificate `Q = diag(8/7, 1)`, `AQAᵀ = 0.92 Q`
  set Q : Matrix (Fin 2) (Fin 2) ℝ := !![8 / 7, 0; 0, 1] with hQdef
  have hQt : ∀ t, A ^ t * Q * (A ^ t)ᵀ = (0.92 : ℝ) ^ t • Q := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', transpose_mul, show A * A ^ t * Q * ((A ^ t)ᵀ * Aᵀ) =
        A * (A ^ t * Q * (A ^ t)ᵀ) * Aᵀ by simp only [Matrix.mul_assoc], ih,
        Matrix.mul_smul, Matrix.smul_mul, steady_Q, smul_smul, pow_succ', mul_comm]
  -- `M ≤ kQ`, `M ≥ 0` give `0 ≤ (AᵗMAᵗᵀ)₁₁ ≤ k·0.92ᵗ·8/7`
  have hbd : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ), M.PosSemidef → (k • Q - M).PosSemidef →
      ∀ t, 0 ≤ (A ^ t * M * (A ^ t)ᵀ) 0 0 ∧
        (A ^ t * M * (A ^ t)ᵀ) 0 0 ≤ k * (0.92 : ℝ) ^ t * (8 / 7) := by
    intro M k hM hkM t
    have h1 := (psd_conj_two hM (A ^ t)).diag_nonneg (i := 0)
    have h2 := (psd_conj_two hkM (A ^ t)).diag_nonneg (i := 0)
    have hQ00 : Q 0 0 = 8 / 7 := rfl
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hQt, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, hQ00, smul_eq_mul, smul_eq_mul] at h2
    exact ⟨h1, by linarith⟩
  have hSxpsd : Sx.PosSemidef := posSemidef_two_two (by norm_num) (by norm_num)
  have h12 : ((12 : ℝ) • Q - Sx).PosSemidef := by
    have : (12 : ℝ) • Q - Sx = !![96 / 7 - 3125 / 234, 25 / 936; 25 / 936, 12 - 1375 / 117] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Sx] <;> norm_num
    rw [this]; exact posSemidef_two_two (by norm_num) (by norm_num)
  have hD : ((100 : Matrix (Fin 2) (Fin 2) ℝ) - Sx).PosSemidef := by
    have : (100 : Matrix (Fin 2) (Fin 2) ℝ) - Sx =
        !![100 - 3125 / 234, 25 / 936; 25 / 936, 100 - 1375 / 117] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sx, Matrix.ofNat_apply] <;> norm_num
    rw [this]; exact posSemidef_two_two (by norm_num) (by norm_num)
  have h100 : ((100 : ℝ) • Q - (100 - Sx)).PosSemidef := by
    have : (100 : ℝ) • Q - (100 - Sx) = !![800 / 7 - 100 + 3125 / 234, -25 / 936;
        -25 / 936, 1375 / 117] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Sx, Matrix.ofNat_apply]
    rw [this]; exact posSemidef_two_two (by norm_num) (by norm_num)
  have hc0 : ∀ t, cov 0 t 0 0 = 3125 / 234 - (A ^ t * Sx * (A ^ t)ᵀ) 0 0 := by
    intro t
    rw [hcov, ← transpose_pow, zero_sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_apply,
      Matrix.neg_apply, ← sub_eq_add_neg]
    rfl
  have hc100 : ∀ t, cov 100 t 0 0 = 3125 / 234 + (A ^ t * (100 - Sx) * (A ^ t)ᵀ) 0 0 := by
    intro t; rw [hcov, ← transpose_pow, Matrix.add_apply]; rfl
  have hlim : Tendsto (fun t : ℕ => (0.92 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsqz : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℝ), M.PosSemidef → (k • Q - M).PosSemidef →
      Tendsto (fun t : ℕ => (A ^ t * M * (A ^ t)ᵀ) 0 0) atTop (𝓝 0) := by
    intro M k hM hkM
    have hk : Tendsto (fun t : ℕ => k * (0.92 : ℝ) ^ t * (8 / 7)) atTop (𝓝 0) := by
      simpa using (hlim.const_mul k).mul_const (8 / 7 : ℝ)
    exact squeeze_zero (fun t => (hbd M k hM hkM t).1) (fun t => (hbd M k hM hkM t).2) hk
  refine ⟨?_, hspec, ?_, hnorm, h92b, hA, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_,
    ?_, ?_, by norm_num, ?_, ?_, fun t => ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [charpoly_fin_two, trace_fin_two, det_fin_two]
    simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      map_add, neg_mul, sub_neg_eq_add, map_mul, A]
    rw [← Polynomial.C_add, ← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_add]; norm_num
  · rw [abs_sub_lt_iff]; constructor
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; norm_num
    · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]; norm_num
  · intro s₁ s₂ s₃
    rw [hMg, two_two_eq_iff]
    constructor
    · rintro ⟨h1, h2, -, h4⟩; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro S
    constructor
    · intro hS
      rw [eta_fin_two S, hMg, two_two_eq_iff] at hS
      obtain ⟨e1, e2, e3, e4⟩ := hS
      rw [eta_fin_two S]
      change _ = !![3125 / 234, -25 / 936; -25 / 936, 1375 / 117]
      rw [two_two_eq_iff]
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro rfl; exact hSx
  · rw [abs_sub_lt_iff]; constructor
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; norm_num
    · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [abs_sub_lt_iff]; constructor
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; norm_num
    · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · simp_rw [hc0]
    simpa using (hsqz Sx 12 hSxpsd h12).const_sub (3125 / 234 : ℝ)
  · simp_rw [hc100]
    simpa using (hsqz _ 100 hD h100).const_add (3125 / 234 : ℝ)
  · have := (hbd Sx 12 hSxpsd h12 t).1; rw [hc0]; linarith
  · have h := (hbd Sx 12 hSxpsd h12 t)
    have hp : (0.92 : ℝ) ^ t ≤ 0.92 ^ 60 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    rw [hc0, abs_lt]; constructor
    · nlinarith [h.2]
    · linarith [h.1]
  · have := (hbd _ 100 hD h100 t).1; rw [hc100]; linarith

/-! ## 25.2 The linear Gauss–Markov model -/

/-- `l25:def:model` A linear Gauss–Markov model: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`y(t) = Cx(t) + v(t)`, `t ≥ 0`, with (i) the deterministic known input `u`; (ii) `w(t) ~ 𝒩(0, W)`,
`W = Wᵀ ≥ 0`; (iii) `v(t) ~ 𝒩(0, V)`, `V = Vᵀ > 0`; (iv) `x(0) ~ 𝒩(μ₀, Σ₀)`, `Σ₀ ≥ 0`;
(v) `x(0), w(0), w(1), …, v(0), v(1), …` independent.
DECISION: the `IsGaussMarkov` (`w(t)`, `x(0)` possibly degenerate: Ch. 24's
`IsGaussianVecPSD`; `v(t)` with `V > 0`: `IsGaussianVec`; all noises measurable; independence of
the generated σ-algebras),
`gmState` (Ch. 23 `stochTraj` from time 0) and `gmOutput`; state and output are stated by their
recursion. -/
theorem model_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) :
    (IsGaussMarkov W V μ₀ S₀ x₀ w v ↔
      V.PosDef ∧ (∀ t, IsGaussianVecPSD (w t) 0 W) ∧ (∀ t, IsGaussianVec (v t) 0 V) ∧
      IsGaussianVecPSD x₀ μ₀ S₀ ∧ Measurable x₀ ∧ (∀ t, Measurable (w t)) ∧
      (∀ t, Measurable (v t)) ∧
      iIndep (fun i : Option (ℕ ⊕ ℕ) => i.elim (MeasurableSpace.comap x₀ inferInstance)
        (Sum.elim (fun t => MeasurableSpace.comap (w t) inferInstance)
          (fun t => MeasurableSpace.comap (v t) inferInstance))) volume) ∧
    gmState A B u x₀ w 0 = x₀ ∧
    (∀ t ω, gmState A B u x₀ w (t + 1) ω =
      A *ᵥ gmState A B u x₀ w t ω + B *ᵥ u t + w t ω) ∧
    (∀ t ω, gmOutput C (gmState A B u x₀ w) v t ω = C *ᵥ gmState A B u x₀ w t ω + v t ω) ∧
    (IsGaussMarkov W V μ₀ S₀ x₀ w v → W.PosSemidef ∧ S₀.PosSemidef) :=
  LinearSystems.isGaussMarkov_spec A B C W V μ₀ S₀ u x₀ w v

/-- `l25:pro:properties` In the linear Gauss–Markov model, for every `t ≥ 0`: (i) `x(t)` is a
function of `x(0)`, `W_{t-1} = (w(0), …, w(t-1))` (and the known inputs), and every finite
collection of states, outputs and noises is jointly Gaussian; (ii) the measurement noise sequence
is independent of the state sequence; (iii) `w(t)` is independent of `(X_t, Y_t)` and `v(t)` of
`(X_t, Y_{t-1})`; (iv) (Markov) conditionally on `x(t)`, `x(t+1) ~ 𝒩(Ax(t) + Bu(t), W)` whatever
`x(0), …, x(t-1)`, and `E[x(t+1) | x(0), …, x(t)] = E[x(t+1) | x(t)] = Ax(t) + Bu(t)`.
DECISION: "a function of" is a measurable function of `(x(0), W_{t-1})` (the known inputs enter
the function); a finite collection is any finite lists of times of states, outputs, process and
measurement noises (repetitions allowed), stacked; `X_t = (x(0), …, x(t))`; the conditional
distributions are Mathlib's `condDistrib`, equal `volume.map`-a.e. to the Gaussian kernel, and the
conditional expectations hold a.e. -/
theorem properties [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t, ∃ f : (Fin n → ℝ) × (Fin t → Fin n → ℝ) → Fin n → ℝ, Measurable f ∧
      ∀ ω, x t ω = f (x₀ ω, fun i => w i ω)) ∧
    (∀ (a b c d : ℕ) (ta : Fin a → ℕ) (tb : Fin b → ℕ) (tc : Fin c → ℕ) (td : Fin d → ℕ),
      ∃ μ S, IsGaussianVecPSD (fun ω =>
        Sum.elim (Sum.elim (fun ij : Fin a × Fin n => x (ta ij.1) ω ij.2)
            (fun ij : Fin b × Fin p => y (tb ij.1) ω ij.2))
          (Sum.elim (fun ij : Fin c × Fin n => w (tc ij.1) ω ij.2)
            (fun ij : Fin d × Fin p => v (td ij.1) ω ij.2))) μ S) ∧
    IndepFun (fun ω t => v t ω) (fun ω t => x t ω) ∧
    (∀ t, IndepFun (w t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin (t + 1) => y i ω))
      ∧ IndepFun (v t) (fun ω => (fun i : Fin (t + 1) => x i ω, fun i : Fin t => y i ω))) ∧
    (∀ t, condDistrib (x (t + 1)) (x t) volume
        =ᵐ[volume.map (x t)] fun z => gaussianMeasurePSD (A *ᵥ z + B *ᵥ u t) W) ∧
    (∀ t, condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => x i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => x i ω)]
          fun X => gaussianMeasurePSD (A *ᵥ X (Fin.last t) + B *ᵥ u t) W) ∧
    (∀ t, volume[x (t + 1) | MeasurableSpace.comap (fun ω (i : Fin (t + 1)) => x i ω)
        inferInstance] =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t) ∧
    (∀ t, volume[x (t + 1) | MeasurableSpace.comap (x t) inferInstance]
        =ᵐ[volume] fun ω => A *ᵥ x t ω + B *ᵥ u t) :=
  LinearSystems.gaussMarkov_jointly_gaussian A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:pro:moments` In the linear Gauss–Markov model, `x(t) ~ 𝒩(μ_x(t), Σ_x(t))` with
`μ_x(t+1) = Aμ_x(t) + Bu(t)`, `Σ_x(t+1) = AΣ_x(t)Aᵀ + W`, `μ_x(0) = μ₀`, `Σ_x(0) = Σ₀`, and
`y(t) ~ 𝒩(Cμ_x(t), CΣ_x(t)Cᵀ + V)`. If `A` is Schur, `Σ_x(t)` converges to the solution of
`Σ_x = AΣ_xAᵀ + W`.
DECISION: `μ_x(t)`, `Σ_x(t)` are the mean and covariance of `x(t)`; "the solution" is: there is
exactly one, and `Σ_x(t)` converges to it. -/
theorem moments [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t, IsGaussianVecPSD (x t) (meanVec (x t)) (covMat (x t))) ∧
    (∀ t, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t) ∧
    (∀ t, covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t, IsGaussianVec (y t) (C *ᵥ meanVec (x t)) (C * covMat (x t) * Cᵀ + V)) ∧
    (IsSchur A → (∃! S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W) ∧
      ∀ S : Matrix (Fin n) (Fin n) ℝ, S = A * S * Aᵀ + W →
        Tendsto (fun t => covMat (x t)) atTop (𝓝 S)) :=
  LinearSystems.gaussMarkov_state_moments A B C W V μ₀ S₀ u x₀ w v _hgm

/-! ## 25.3 Conditioning on the output -/

/-- `l25:def:hat` For `t ≥ 0`, `s ≥ -1`: `x̂(t | s) = E[x(t) | Y_s]` and
`Σ(t | s) = E[(x(t) - x̂(t | s))(x(t) - x̂(t | s))ᵀ]`, with `x̂(t | -1) = μ_x(t)` and
`Σ(t | -1) = Σ_x(t)`; the estimation error is `x̃(t | s) = x(t) - x̂(t | s)`.
DECISION: the `condEst` / `condErrCov`, indexed by the number `k = s + 1` of outputs used;
for `k = 0` (no data) the σ-algebra is trivial, so `x̂(t | -1) = μ_x(t)` (a.e.) and
`Σ(t | -1) = Σ_x(t)` are stated as consequences, not conventions. -/
theorem hat_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    (∀ t s, condEst x y t (s + 1) =
      volume[x t | MeasurableSpace.comap (fun ω (i : Fin (s + 1)) => y i ω) inferInstance]) ∧
    (∀ t k, condErrCov x y t k = Matrix.of fun i j =>
      ∫ ω, (x t ω i - condEst x y t k ω i) * (x t ω j - condEst x y t k ω j)) ∧
    (∀ t, condEst x y t 0 =ᵐ[volume] fun _ => meanVec (x t)) ∧
    (∀ t, condErrCov x y t 0 = covMat (x t)) :=
  LinearSystems.condEst_spec A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:lem:conditioning` Let `(z, e)` be jointly Gaussian, possibly degenerate, with mean
`(μ_z, μ_e)` and covariance blocks `Σ_z, Σ_{ze}, Σ_e`, `Σ_e > 0`. With
`ẑ = μ_z + Σ_{ze}Σ_e⁻¹(e - μ_e)` and `Λ = Σ_z - Σ_{ze}Σ_e⁻¹Σ_{ez}`: `z - ẑ ~ 𝒩(0, Λ)` is independent
of `e`, `E[z | e] = ẑ`, and the conditional distribution of `z` given `e` is `𝒩(ẑ, Λ)`.
DECISION: `z`, `e` measurable (so that `σ(e)` is a sub-σ-algebra); the means and blocks are those
of `z`, `e` (`meanVec`, `covMat`, `crossCovMat`; Gaussian vectors have finite second moments);
`E[z | e]` holds a.e.; the conditional distribution is `condDistrib`, `volume.map e`-a.e. -/
theorem conditioning [IsProbabilityMeasure (volume : Measure Ω)] {a b : ℕ}
    (z : Ω → Fin a → ℝ) (e : Ω → Fin b → ℝ) (_hz : Measurable z) (_he : Measurable e)
    (_hze : ∃ μ S, IsGaussianVecPSD (fun ω => Sum.elim (z ω) (e ω)) μ S)
    (_hSe : (covMat e).PosDef) :
    let zhat : (Fin b → ℝ) → Fin a → ℝ := fun c =>
      meanVec z + (crossCovMat z e * (covMat e)⁻¹) *ᵥ (c - meanVec e)
    let Λ := covMat z - crossCovMat z e * (covMat e)⁻¹ * crossCovMat e z
    IsGaussianVecPSD (fun ω => z ω - zhat (e ω)) 0 Λ ∧
    IndepFun (fun ω => z ω - zhat (e ω)) e ∧
    volume[z | MeasurableSpace.comap e inferInstance] =ᵐ[volume] (fun ω => zhat (e ω)) ∧
    condDistrib z e volume =ᵐ[volume.map e] fun c => gaussianMeasurePSD (zhat c) Λ :=
  LinearSystems.gaussian_conditioning_psd z e _hz _he _hze _hSe

/-- `l25:pro:batch` In the linear Gauss–Markov model, for every `t ≥ 0`, `s ≥ 0`: `Cov(Y_s) > 0`,
`x̂(t | s) = μ_x(t) + Σ_{x(t)Y_s}Σ_{Y_s}⁻¹(Y_s - E[Y_s])`,
`Σ(t | s) = Σ_x(t) - Σ_{x(t)Y_s}Σ_{Y_s}⁻¹Σ_{Y_s x(t)}`; the error `x̃(t | s) ~ 𝒩(0, Σ(t | s))` is
independent of `Y_s`, and the conditional distribution of `x(t)` given `Y_s` is
`𝒩(x̂(t | s), Σ(t | s))`.
DECISION: `Y_s` is the stacked vector `outStack y (s + 1)` (for the covariances, the formula, the
independence and the conditional distribution); the estimate holds a.e. -/
theorem batch [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t s : ℕ,
      let Y := outStack y (s + 1)
      let G := crossCovMat (x t) Y * (covMat Y)⁻¹
      (covMat Y).PosDef ∧
      condEst x y t (s + 1) =ᵐ[volume] (fun ω => meanVec (x t) + G *ᵥ (Y ω - meanVec Y)) ∧
      condErrCov x y t (s + 1) = covMat (x t) - G * crossCovMat Y (x t) ∧
      HasLaw (fun ω => x t ω - condEst x y t (s + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y t (s + 1))) volume ∧
      IndepFun (fun ω => x t ω - condEst x y t (s + 1) ω) Y ∧
      condDistrib (x t) Y volume =ᵐ[volume.map Y]
        fun c => gaussianMeasurePSD (meanVec (x t) + G *ᵥ (c - meanVec Y))
          (condErrCov x y t (s + 1)) :=
  LinearSystems.gaussMarkov_batch_estimate A B C W V μ₀ S₀ u x₀ w v _hgm

/-! ## 25.4 The measurement update -/

/-- `l25:thm:measurement` In the linear Gauss–Markov model, for every `t ≥ 0`,
`x̂(t | t) = x̂(t | t-1) + M_t(y(t) - Cx̂(t | t-1))`, `Σ(t | t) = Σ(t | t-1) - M_tCΣ(t | t-1)`,
`M_t = Σ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹`, and `x̃(t | t) ~ 𝒩(0, Σ(t | t))` is independent of `Y_t`.
DECISION: `M_t` is `kfGain C V Σ(t | t-1)` (stated); `Y_t` is `(y(0), …, y(t))`; the estimate
identity holds a.e. -/
theorem measurement [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      let S := condErrCov x y t t
      let M := kfGain C V S
      M = S * Cᵀ * (C * S * Cᵀ + V)⁻¹ ∧
      condEst x y t (t + 1) =ᵐ[volume]
        (fun ω => condEst x y t t ω + M *ᵥ (y t ω - C *ᵥ condEst x y t t ω)) ∧
      condErrCov x y t (t + 1) = S - M * C * S ∧
      HasLaw (fun ω => x t ω - condEst x y t (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y t (t + 1))) volume ∧
      IndepFun (fun ω => x t ω - condEst x y t (t + 1) ω)
        (fun ω (i : Fin (t + 1)) => y i ω) :=
  LinearSystems.kalman_measurement_update A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:cor:measurement` With `Σ = Σ(t | t-1)` and `Λ = Σ(t | t)`: (i) `0 ≤ Λ ≤ Σ`; (ii) if
`Σ > 0`, then `Λ > 0`, `Λ⁻¹ = Σ⁻¹ + CᵀV⁻¹C` and `M_t = ΛCᵀV⁻¹`; (iii) `x̂(t | t)` is the
minimum-variance linear estimate of `x(t)` from `Y_t`, with mean-square error `Tr Σ(t | t)`.
DECISION: in the linear Gauss–Markov model; "linear estimate from `Y_t`" is `LY_t + b` (affine,
as l24:def:mse) with `Y_t = outStack y (t + 1)`; "minimum-variance" is: `x̂(t | t)` is such an
estimate (a.e.) and its error second-moment matrix is `≤` (Loewner) that of every other one; the
mean-square error is `E[(x - x̂)ᵀ(x - x̂)]`. -/
theorem cor_measurement [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ) (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      let S := condErrCov x y t t
      let Λ := condErrCov x y t (t + 1)
      let Y := outStack y (t + 1)
      (Λ.PosSemidef ∧ (S - Λ).PosSemidef) ∧
      (S.PosDef → Λ.PosDef ∧ Λ⁻¹ = S⁻¹ + Cᵀ * V⁻¹ * C ∧ kfGain C V S = Λ * Cᵀ * V⁻¹) ∧
      ((∃ (L : Matrix (Fin n) (Fin ((t + 1) * p)) ℝ) (b : Fin n → ℝ),
          condEst x y t (t + 1) =ᵐ[volume] fun ω => L *ᵥ Y ω + b) ∧
        (∀ (L : Matrix (Fin n) (Fin ((t + 1) * p)) ℝ) (b : Fin n → ℝ),
          (secondMomentMat (fun ω => x t ω - (L *ᵥ Y ω + b)) - Λ).PosSemidef) ∧
        ∫ ω, (x t ω - condEst x y t (t + 1) ω) ⬝ᵥ (x t ω - condEst x y t (t + 1) ω) =
          Λ.trace) :=
  LinearSystems.kalman_measurement_update_optimal A B C W V μ₀ S₀ u x₀ w v _hgm



/-- `l25:ex:scalarmeas` `n = p = 1`, `C = 1`, `V = 1`, `x(0) ~ 𝒩(0, 4)`, so `x̂(0 | -1) = 0` and
`Σ(0 | -1) = 4`. Then `CΣCᵀ + V = 5`, `M₀ = 4/5`, `x̂(0 | 0) = (4/5)y(0)`,
`Σ(0 | 0) = 4 - 16/5 = 4/5`;
the measurement is four times as reliable as the prior (`Σ/V = 4`), trusted four-fifths of the way;
the variance drops from `4` to `0.8`; the information form reads `1/Σ(0 | 0) = 1/4 + 1 = 5/4`; and
`y(0) = 2` gives the estimate `1.6`.
DECISION: stated in every Gauss–Markov model with these data (`A`, `B`, `W`, `u` arbitrary): the
estimate (a.e.) and the covariance; the arithmetic is on `1 × 1` matrices; "if `y(0) = 2` is
observed" is the filter's estimate `kfFilt` on data with `y(0) = 2`. -/
theorem scalarmeas_example [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin m) ℝ) (W : Matrix (Fin 1) (Fin 1) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) (v : ℕ → Ω → Fin 1 → ℝ)
    (_hgm : IsGaussMarkov W 1 0 !![4] x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput 1 x v
    (condEst x y 0 0 =ᵐ[volume] fun _ => 0) ∧ condErrCov x y 0 0 = !![4] ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) * !![4] * 1ᵀ + 1 = !![5] ∧
    kfGain 1 1 !![4] = !![4 / 5] ∧
    (condEst x y 0 1 =ᵐ[volume] fun ω => (4 / 5 : ℝ) • y 0 ω) ∧
    condErrCov x y 0 1 = !![4 / 5] ∧ (4 : ℝ) - 16 / 5 = 4 / 5 ∧ (4 / 5 : ℝ) = 0.8 ∧
    (4 : ℝ) / 1 = 4 ∧ 1 / (4 / 5 : ℝ) = 1 / 4 + 1 ∧ (1 / 4 + 1 : ℝ) = 5 / 4 ∧
    ∀ yv : ℕ → Fin 1 → ℝ, yv 0 = ![2] →
      (kfFilt A B 1 W 1 u 0 !![4] yv 0).1 = ![1.6] := by
  intro x y
  have hspec := condEst_spec A B 1 W 1 0 !![4] u x₀ w v _hgm
  have hmeas := kalman_measurement_update A B 1 W 1 0 !![4] u x₀ w v _hgm 0
  simp only at hspec hmeas
  have hx0 : x 0 = x₀ := rfl
  have hmom := (_hgm.2.2.2.1).moments
  have hmean : meanVec (x 0) = 0 := by rw [hx0]; exact hmom.2.1
  have hcov : condErrCov x y 0 0 = !![4] := (hspec.2.2.2 0).trans hmom.2.2
  have h5 : (1 : Matrix (Fin 1) (Fin 1) ℝ) * !![4] * 1ᵀ + 1 = !![5] := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hgain : kfGain 1 1 !![4] = !![4 / 5] := by
    rw [kfGain, h5, inv_one_one]
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hE0 : condEst x y 0 0 =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hspec.2.2.1 0] with ω hω
    rw [hω, hmean]
  obtain ⟨-, hupd, hcov1, -, -⟩ := hmeas
  rw [hcov, hgain] at hupd hcov1
  refine ⟨hE0, hcov, h5, hgain, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun yv hyv => ?_⟩
  · filter_upwards [hupd, hE0] with ω h1 h2
    rw [h1, h2]
    ext i; fin_cases i
    simp [dotProduct]
    rfl
  · rw [hcov1]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  · simp only [kfFilt, kfPred, hgain, hyv]
    ext i; fin_cases i
    simp; norm_num

/-! ## 25.5 The time update -/

/-- `l25:pro:time` In the linear Gauss–Markov model, for every `t ≥ 0`,
`x̂(t+1 | t) = Ax̂(t | t) + Bu(t)`, `Σ(t+1 | t) = AΣ(t | t)Aᵀ + W`, and the error
`x̃(t+1 | t) = Ax̃(t | t) + w(t)` is `𝒩(0, Σ(t+1 | t))` and independent of `Y_t`.
DECISION: the estimate and error identities hold a.e.; `Y_t = (y(0), …, y(t))`. -/
theorem time [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    ∀ t : ℕ,
      condEst x y (t + 1) (t + 1) =ᵐ[volume]
        (fun ω => A *ᵥ condEst x y t (t + 1) ω + B *ᵥ u t) ∧
      condErrCov x y (t + 1) (t + 1) = A * condErrCov x y t (t + 1) * Aᵀ + W ∧
      (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) =ᵐ[volume]
        (fun ω => A *ᵥ (x t ω - condEst x y t (t + 1) ω) + w t ω) ∧
      HasLaw (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω)
        (gaussianMeasurePSD 0 (condErrCov x y (t + 1) (t + 1))) volume ∧
      IndepFun (fun ω => x (t + 1) ω - condEst x y (t + 1) (t + 1) ω)
        (fun ω (i : Fin (t + 1)) => y i ω) :=
  LinearSystems.kalman_time_update A B C W V μ₀ S₀ u x₀ w v _hgm

/-! ## 25.6 The Kalman filter -/

/-- `l25:thm:filter` In the linear Gauss–Markov model the estimates `x̂(t | t)`, `x̂(t+1 | t)` and
their error covariances are generated by the Kalman filter recursion (initialized at
`x̂(0 | -1) = μ₀`, `Σ(0 | -1) = Σ₀`; `M_t`, the innovation `e(t) = y(t) - Cx̂(t | t-1)`, the
measurement update and the time update). At every `t`, `x̂(t | t) = E[x(t) | Y_t]` and
`x̂(t+1 | t) = E[x(t+1) | Y_t]` are the minimum mean-square error estimates over all functions of
`Y_t`, and the conditional distributions are `𝒩(x̂(t | t), Σ(t | t))` and
`𝒩(x̂(t+1 | t), Σ(t+1 | t))`.
DECISION: the recursion is the `kfPred` / `kfFilt` run on the observed values (the
covariances do not depend on them); "generated by" is: the recursion's estimates equal the
conditional expectations a.e. and its covariances equal the error covariances; "over all
functions of `Y_t`" is over measurable `g` with `E‖x - g(Y_t)‖² < ∞`; the conditional distributions
are `condDistrib` given `Y_t = (y(0), …, y(t))`, with the recursion run on data extended by `0`
after `t` (it reads only `y(0), …, y(t)`). -/
theorem filter [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let kf := kfFilt A B C W V u μ₀ S₀
    let ext : ∀ t : ℕ, (Fin (t + 1) → Fin p → ℝ) → ℕ → Fin p → ℝ :=
      fun t c s => if h : s < t + 1 then c ⟨s, h⟩ else 0
    (∀ yv : ℕ → Fin p → ℝ, kp yv 0 = (μ₀, S₀)) ∧
    ∀ t : ℕ,
      (condEst x y t t =ᵐ[volume] fun ω => (kp (fun s => y s ω) t).1) ∧
      (∀ yv, (kp yv t).2 = condErrCov x y t t) ∧
      (condEst x y t (t + 1) =ᵐ[volume] fun ω => (kf (fun s => y s ω) t).1) ∧
      (∀ yv, (kf yv t).2 = condErrCov x y t (t + 1)) ∧
      (condEst x y (t + 1) (t + 1) =ᵐ[volume] fun ω => (kp (fun s => y s ω) (t + 1)).1) ∧
      (∀ yv, (kp yv (t + 1)).2 = condErrCov x y (t + 1) (t + 1)) ∧
      (∀ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g →
        Integrable (fun ω => (x t ω - g (fun i => y i ω)) ⬝ᵥ (x t ω - g (fun i => y i ω))) →
        ∫ ω, (x t ω - condEst x y t (t + 1) ω) ⬝ᵥ (x t ω - condEst x y t (t + 1) ω) ≤
          ∫ ω, (x t ω - g (fun i => y i ω)) ⬝ᵥ (x t ω - g (fun i => y i ω))) ∧
      (∀ g : (Fin (t + 1) → Fin p → ℝ) → Fin n → ℝ, Measurable g →
        Integrable (fun ω => (x (t + 1) ω - g (fun i => y i ω)) ⬝ᵥ
          (x (t + 1) ω - g (fun i => y i ω))) →
        ∫ ω, (x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) ⬝ᵥ
            (x (t + 1) ω - condEst x y (t + 1) (t + 1) ω) ≤
          ∫ ω, (x (t + 1) ω - g (fun i => y i ω)) ⬝ᵥ (x (t + 1) ω - g (fun i => y i ω))) ∧
      condDistrib (x t) (fun ω (i : Fin (t + 1)) => y i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
          (fun c => gaussianMeasurePSD (kf (ext t c) t).1 (kf (ext t c) t).2) ∧
      condDistrib (x (t + 1)) (fun ω (i : Fin (t + 1)) => y i ω) volume
        =ᵐ[volume.map (fun ω (i : Fin (t + 1)) => y i ω)]
          (fun c => gaussianMeasurePSD (kp (ext t c) (t + 1)).1 (kp (ext t c) (t + 1)).2) :=
  LinearSystems.kalman_filter A B C W V μ₀ S₀ u x₀ w v _hgm

/-- Helper (no book label, Ch. 25 scalar examples): the scalar filter Riccati map. -/
lemma kfRic_one_one (a c w v s : ℝ) :
    kfRic !![a] !![c] !![w] !![v] !![s] =
      !![a * s * a + w - a * s * c * (c * s * c + v)⁻¹ * c * s * a] := by
  simp only [kfRic, mul_one_one, add_one_one, sub_one_one, transpose_one_one, inv_one_one]

/-- Helper (no book label, Ch. 25 scalar examples): the scalar Kalman gain. -/
lemma kfGain_one_one (c v s : ℝ) :
    kfGain !![c] !![v] !![s] = !![s * c * (c * s * c + v)⁻¹] := by
  simp only [kfGain, mul_one_one, add_one_one, transpose_one_one, inv_one_one]

/-- Helper (no book label, l25:ex:scalarkf): `(1 + √65)/8` is the positive root of
`4σ² - σ - 4`. -/
lemma sqrt65_bounds : 8.0622 < Real.sqrt 65 ∧ Real.sqrt 65 < 8.0623 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- `l25:ex:scalarkf` `x(t+1) = ½x(t) + w(t)`, `y(t) = x(t) + v(t)`, `W = V = 1`, `μ₀ = 0`,
`Σ₀ = 4`, data `y(0) = 2`, `y(1) = 1`, `y(2) = -1`. The covariance recursion is
`Σ(t | t) = Σ(t | t-1)/(Σ(t | t-1) + 1)`, `Σ(t+1 | t) = ¼Σ(t | t) + 1`, with
`M_t = Σ(t | t-1)/(Σ(t | t-1) + 1) = Σ(t | t)`; it gives
`4/5, 6/5, 6/11, 25/22, 25/47, 213/188 ≈ 1.133`;
the innovations `2, 1/5, -16/11` and estimates `8/5, 4/5; 10/11, 5/11; -15/47, -15/94`; so the state
is estimated as `-0.319` with error variance `0.532` and the next as `-0.160` with `1.133`;
`Σ(t | t-1) → (1 + √65)/8 ≈ 1.133`, `Σ(t | t) → (√65 - 7)/2 ≈ 0.531` (settles to about `0.53`); the
last innovation's standard deviation is `√(47/22) ≈ 1.46`.
DECISION: the filter recursion `kfPred` / `kfFilt` with `B = 0` (no input, `m = 1`, `u = 0`) on
data with these first three values (the later values are irrelevant to the printed numbers, and
the covariances use none); `1 × 1` matrices; the innovation's variance is
`CΣ(2 | 1)Cᵀ + V`; "settles quickly" and the closing remarks are not formalized. -/
theorem scalarkf_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let u : ℕ → Fin 1 → ℝ := 0
    let kp := kfPred A B 1 1 1 u 0 !![4]
    let kf := kfFilt A B 1 1 1 u 0 !![4]
    (∀ yv t, (kf yv t).2 0 0 = (kp yv t).2 0 0 / ((kp yv t).2 0 0 + 1) ∧
      (kp yv (t + 1)).2 0 0 = 1 / 4 * (kf yv t).2 0 0 + 1 ∧
      kfGain (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (kp yv t).2 0 0 =
        (kp yv t).2 0 0 / ((kp yv t).2 0 0 + 1) ∧
      kfGain (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (kp yv t).2 0 0 = (kf yv t).2 0 0) ∧
    ∀ yv : ℕ → Fin 1 → ℝ, yv 0 = ![2] → yv 1 = ![1] → yv 2 = ![-1] →
      (kf yv 0).2 = !![4 / 5] ∧ (kp yv 1).2 = !![6 / 5] ∧ (kf yv 1).2 = !![6 / 11] ∧
      (kp yv 2).2 = !![25 / 22] ∧ (kf yv 2).2 = !![25 / 47] ∧ (kp yv 3).2 = !![213 / 188] ∧
      |(213 / 188 : ℝ) - 1.133| < 0.0005 ∧
      yv 0 - 1 *ᵥ (kp yv 0).1 = ![2] ∧ (kf yv 0).1 = ![8 / 5] ∧ (kp yv 1).1 = ![4 / 5] ∧
      yv 1 - 1 *ᵥ (kp yv 1).1 = ![1 / 5] ∧ (kf yv 1).1 = ![10 / 11] ∧ (kp yv 2).1 = ![5 / 11] ∧
      yv 2 - 1 *ᵥ (kp yv 2).1 = ![-16 / 11] ∧ (kf yv 2).1 = ![-15 / 47] ∧
      (kp yv 3).1 = ![-15 / 94] ∧
      |(-15 / 47 : ℝ) - (-0.319)| < 0.0005 ∧ |(25 / 47 : ℝ) - 0.532| < 0.0005 ∧
      |(-15 / 94 : ℝ) - (-0.160)| < 0.0005 ∧
      Tendsto (fun t => (kp yv t).2 0 0) atTop (𝓝 ((1 + Real.sqrt 65) / 8)) ∧
      Tendsto (fun t => (kf yv t).2 0 0) atTop (𝓝 ((Real.sqrt 65 - 7) / 2)) ∧
      |(1 + Real.sqrt 65) / 8 - 1.133| < 0.0005 ∧ |(Real.sqrt 65 - 7) / 2 - 0.531| < 0.0005 ∧
      |(Real.sqrt 65 - 7) / 2 - 0.53| < 0.005 ∧
      (kp yv 2).2 0 0 + 1 = 47 / 22 ∧ |Real.sqrt (47 / 22) - 1.46| < 0.005 := by
  intro A B u kp kf
  -- scalar data of the recursion, for every data sequence
  have hW : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := PosSemidef.one
  have hV : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := PosDef.one
  have hS₀ : (!![4] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
    (posSemidef_one_one 4).2 (by norm_num)
  have hnn : ∀ yv t, 0 ≤ (kp yv t).2 0 0 := fun yv t => by
    have h := kfPred_snd_posSemidef A B 1 1 1 hW hV u 0 !![4] hS₀ yv t
    rw [eta_one_one (kp yv t).2] at h
    exact (posSemidef_one_one _).1 h
  have hfilt : ∀ yv t, (kf yv t).2 = !![(kp yv t).2 0 0 / ((kp yv t).2 0 0 + 1)] := by
    intro yv t
    have h := (kalman_riccati_recursion A B 1 1 1 u 0 !![4] yv).2.2.2.2 t
    simp only at h
    change (kf yv t).2 = _ at h
    rw [h, eta_one_one (kp yv t).2, one_eq_one_one]
    simp only [mul_one_one, add_one_one, sub_one_one, transpose_one_one, inv_one_one, of_apply,
      cons_val', empty_val', cons_val_fin_one]
    have := hnn yv t
    exact one_one_congr (by field_simp; ring)
  have hpred : ∀ yv t, (kp yv (t + 1)).2 = !![1 / 4 * (kf yv t).2 0 0 + 1] := by
    intro yv t
    change A * ((kp yv t).2 - kfGain 1 1 (kp yv t).2 * 1 * (kp yv t).2) * Aᵀ + 1 = _
    have h := hfilt yv t
    change (kp yv t).2 - kfGain 1 1 (kp yv t).2 * 1 * (kp yv t).2 = _ at h
    rw [h, hfilt yv t, one_eq_one_one]
    simp only [A, mul_one_one, add_one_one, transpose_one_one, of_apply, cons_val', empty_val',
      cons_val_fin_one]
    exact one_one_congr (by ring)
  have hgain : ∀ yv t, kfGain (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (kp yv t).2 =
      !![(kp yv t).2 0 0 / ((kp yv t).2 0 0 + 1)] := by
    intro yv t
    rw [eta_one_one (kp yv t).2, one_eq_one_one, kfGain_one_one]
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    exact one_one_congr (by field_simp)
  refine ⟨fun yv t => ⟨by rw [hfilt]; rfl, by rw [hpred]; rfl, by rw [hgain]; rfl,
    by rw [hgain, hfilt]⟩, fun yv h0 h1 h2 => ?_⟩
  have e11 : ∀ a : ℝ, (!![a] : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = a := fun a => rfl
  have v11 : ∀ {a b : ℝ}, a = b → (![a] : Fin 1 → ℝ) = ![b] := fun h => by rw [h]
  have hmean : ∀ t, (kf yv t).1 = ![(kp yv t).1 0 + (kp yv t).2 0 0 / ((kp yv t).2 0 0 + 1) *
      (yv t 0 - (kp yv t).1 0)] := by
    intro t
    change (kp yv t).1 + kfGain 1 1 (kp yv t).2 *ᵥ (yv t - 1 *ᵥ (kp yv t).1) = _
    rw [hgain, Matrix.one_mulVec]
    ext i; fin_cases i; simp [dotProduct]
  have hmp : ∀ t, (kp yv (t + 1)).1 = ![1 / 2 * (kf yv t).1 0] := by
    intro t
    change A *ᵥ (kf yv t).1 + B *ᵥ u t = _
    ext i; fin_cases i; simp [A, B, dotProduct]
  have s0 : (kp yv 0).2 0 0 = 4 := rfl
  have f0 : (kf yv 0).2 0 0 = 4 / 5 := by rw [hfilt, e11, s0]; norm_num
  have s1 : (kp yv 1).2 0 0 = 6 / 5 := by rw [hpred, e11, f0]; norm_num
  have f1 : (kf yv 1).2 0 0 = 6 / 11 := by rw [hfilt, e11, s1]; norm_num
  have s2 : (kp yv 2).2 0 0 = 25 / 22 := by rw [hpred, e11, f1]; norm_num
  have f2 : (kf yv 2).2 0 0 = 25 / 47 := by rw [hfilt, e11, s2]; norm_num
  have s3 : (kp yv 3).2 0 0 = 213 / 188 := by rw [hpred, e11, f2]; norm_num
  have y0 : yv 0 0 = 2 := by rw [h0]; rfl
  have y1 : yv 1 0 = 1 := by rw [h1]; rfl
  have y2 : yv 2 0 = -1 := by rw [h2]; rfl
  have a0 : (kp yv 0).1 0 = 0 := rfl
  have m0 : (kf yv 0).1 0 = 8 / 5 := by
    rw [hmean]; simp only [cons_val_fin_one, a0, s0, y0]; norm_num
  have a1 : (kp yv 1).1 0 = 4 / 5 := by
    rw [hmp]; simp only [cons_val_fin_one, m0]; norm_num
  have m1 : (kf yv 1).1 0 = 10 / 11 := by
    rw [hmean]; simp only [cons_val_fin_one, a1, s1, y1]; norm_num
  have a2 : (kp yv 2).1 0 = 5 / 11 := by
    rw [hmp]; simp only [cons_val_fin_one, m1]; norm_num
  have m2 : (kf yv 2).1 0 = -15 / 47 := by
    rw [hmean]; simp only [cons_val_fin_one, a2, s2, y2]; norm_num
  have a3 : (kp yv 3).1 0 = -15 / 94 := by
    rw [hmp]; simp only [cons_val_fin_one, m2]; norm_num
  have vec : ∀ (z : Fin 1 → ℝ) (c : ℝ), z 0 = c → z = ![c] := fun z c h => by
    ext i; fin_cases i; exact h
  have hinn : ∀ t (c : ℝ), yv t 0 - (kp yv t).1 0 = c → yv t - 1 *ᵥ (kp yv t).1 = ![c] :=
    fun t c h => vec _ _ (by rw [Matrix.one_mulVec]; exact h)
  -- the limits, from l25:thm:steady
  have hb := sqrt65_bounds
  set σ : ℝ := (1 + Real.sqrt 65) / 8 with hσ
  have h65 : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt (by norm_num)
  have hσpos : 0 < σ := by rw [hσ]; linarith
  have hσq : 4 * σ ^ 2 - σ - 4 = 0 := by rw [hσ]; nlinarith
  have hGG : (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ = 1 := by simp
  have hdet : IsDetectableDT A (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isDetectableDT_iff_transpose, transpose_one_one, one_eq_one_one, transpose_one_one]
    exact isStabilizableDT_one_one _ 1 one_ne_zero
  have hstab : IsStabilizableDT A (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [one_eq_one_one]; exact isStabilizableDT_one_one _ 1 one_ne_zero
  obtain ⟨-, Sh, -, -, -, -, huniq, -, -, hconv⟩ :=
    kalman_steady_state (n := 1) (r := 1) (p := 1) A (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) hV hdet hstab
  simp only [hGG] at huniq hconv
  have hσARE : IsFilterARESolution A (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 !![σ] := by
    refine ⟨(posSemidef_one_one σ).2 hσpos.le, ?_⟩
    rw [one_eq_one_one, kfRic_one_one]
    refine one_one_congr ?_
    have : σ + 1 ≠ 0 := by linarith
    field_simp
    nlinarith
  have hSh := huniq _ hσARE
  have hT := hconv !![4] hS₀
  rw [← hSh] at hT
  have hiter : ∀ t, (kp yv t).2 = (kfRic A (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1)^[t] !![4] := fun t =>
    (kalman_riccati_recursion A B 1 1 1 u 0 !![4] yv).2.2.2.1 t
  have hTs : Tendsto (fun t => (kp yv t).2 0 0) atTop (𝓝 σ) := by
    have := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hT 0) 0
    simp only [← hiter] at this
    exact this
  have hTf : Tendsto (fun t => (kf yv t).2 0 0) atTop (𝓝 ((Real.sqrt 65 - 7) / 2)) := by
    have hlim : σ / (σ + 1) = (Real.sqrt 65 - 7) / 2 := by
      have : σ + 1 ≠ 0 := by linarith
      rw [div_eq_iff this, hσ]; nlinarith
    rw [← hlim]
    have := hTs.div (hTs.add_const 1) (by linarith)
    refine this.congr fun t => ?_
    rw [hfilt, e11]; rfl
  have hsq : |Real.sqrt (47 / 22) - 1.46| < 0.005 := by
    rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; norm_num
    · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by rw [eta_one_one (kf yv 0).2, f0], by rw [eta_one_one (kp yv 1).2, s1],
    by rw [eta_one_one (kf yv 1).2, f1], by rw [eta_one_one (kp yv 2).2, s2],
    by rw [eta_one_one (kf yv 2).2, f2], by rw [eta_one_one (kp yv 3).2, s3],
    by norm_num [abs_lt],
    hinn 0 2 (by rw [y0, a0]; norm_num), vec _ _ m0, vec _ _ a1,
    hinn 1 _ (by rw [y1, a1]; norm_num), vec _ _ m1, vec _ _ a2,
    hinn 2 _ (by rw [y2, a2]; norm_num), vec _ _ m2, vec _ _ a3,
    by norm_num [abs_lt], by norm_num [abs_lt], by norm_num [abs_lt], hTs, hTf,
    ?_, ?_, ?_, by rw [s2]; norm_num, hsq⟩
  all_goals rw [abs_lt]; constructor <;> linarith

/-! ## 25.7 The Riccati recursion -/

/-- `l25:pro:riccati` The prediction error covariances `Σ_t = Σ(t | t-1)` of the Kalman filter
satisfy `Σ_{t+1} = AΣ_tAᵀ + W - AΣ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_tAᵀ` (`= Ric_f(Σ_t)`), with `Σ₀` the prior
covariance, and `Σ(t | t) = Σ_t - Σ_tCᵀ(CΣ_tCᵀ + V)⁻¹CΣ_t`.
DECISION: the covariances of the filter recursion `kfPred` / `kfFilt` (they equal the error
covariances by l25:thm:filter), for every data sequence; no hypotheses are needed for the
algebra. -/
theorem riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (yv : ℕ → Fin p → ℝ) :
    let S := fun t => (kfPred A B C W V u μ₀ S₀ yv t).2
    S 0 = S₀ ∧
    (∀ t, S (t + 1) = A * S t * Aᵀ + W - A * S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t * Aᵀ) ∧
    (∀ t, S (t + 1) = kfRic A C W V (S t)) ∧ (∀ t, S t = (kfRic A C W V)^[t] S₀) ∧
    ∀ t, (kfFilt A B C W V u μ₀ S₀ yv t).2 = S t - S t * Cᵀ * (C * S t * Cᵀ + V)⁻¹ * C * S t :=
  LinearSystems.kalman_riccati_recursion A B C W V u μ₀ S₀ yv

/-- `l25:lem:joseph` For every symmetric `Σ ≥ 0` and every `L ∈ ℝ^{n×p}`, with `Σ_e = CΣCᵀ + V`
and `L⋆ = AΣCᵀΣ_e⁻¹`: `𝒯_L(Σ) = Ric_f(Σ) + (L - L⋆)Σ_e(L - L⋆)ᵀ`. Consequently
`Ric_f(Σ) = 𝒯_{L⋆}(Σ) ≤ 𝒯_L(Σ)` for every `L`, with equality iff `L = L⋆`; and `Ric_f` is
monotone: `0 ≤ Σ ≤ Σ'` implies `Ric_f(Σ) ≤ Ric_f(Σ')`.
DECISION: `V = Vᵀ > 0` (the model's measurement noise covariance, needed for `Σ_e⁻¹`); `W` is
arbitrary (it cancels). -/
theorem joseph (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hV : V.PosDef)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosSemidef) :
    let Se := C * S * Cᵀ + V
    let Ls := A * S * Cᵀ * Se⁻¹
    (∀ L : Matrix (Fin n) (Fin p) ℝ,
      kfLyap A C W V L S = kfRic A C W V S + (L - Ls) * Se * (L - Ls)ᵀ) ∧
    kfRic A C W V S = kfLyap A C W V Ls S ∧
    (∀ L : Matrix (Fin n) (Fin p) ℝ, (kfLyap A C W V L S - kfRic A C W V S).PosSemidef) ∧
    (∀ L : Matrix (Fin n) (Fin p) ℝ, kfLyap A C W V L S = kfRic A C W V S ↔ L = Ls) ∧
    ∀ S' : Matrix (Fin n) (Fin n) ℝ, (S' - S).PosSemidef →
      (kfRic A C W V S' - kfRic A C W V S).PosSemidef :=
  LinearSystems.kfRic_joseph_form A C W V _hV S _hS

/-- Helper (no book label, l25:ex:cv, l25:ex:cvsteady): a real `2 × 2` matrix with zero trace and
zero determinant is Schur (its spectrum is `{0}`). -/
lemma isSchur_of_trace_det_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (htr : M 0 0 + M 1 1 = 0)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 0) : IsSchur M := by
  have hs : spectrum ℂ (toℂ M) = {0, 0} := by
    refine spectrum_toℂ_fin_two M 0 0 fun μ => ?_
    have h1 : ((M 0 0 : ℝ) : ℂ) + (M 1 1 : ℂ) = 0 := by exact_mod_cast htr
    have h2 : ((M 0 0 : ℝ) : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) = 0 := by
      exact_mod_cast hdet
    linear_combination (-μ) * h1 + h2
  intro μ hμ
  rw [hs] at hμ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self] at hμ
  simp [hμ]

/-- Helper (no book label, l25:ex:cv, l25:ex:cvsteady): `(A, G)` with `A = [1, 1; 0, 1]`,
`G = (0, 1)ᵀ` is stabilizable (deadbeat gain `K = (-1, -2)`). -/
lemma cv_isStabilizableDT :
    IsStabilizableDT (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) := by
  refine isStabilizableDT_of_isSchur (K := !![-1, -2]) (isSchur_of_trace_det_zero _ ?_ ?_) <;>
    simp <;> norm_num

/-- Helper (no book label, l25:ex:cv, l25:ex:cvsteady): `(A, C)` with `A = [1, 1; 0, 1]`,
`C = (1, 0)` is detectable (dual deadbeat gain). -/
lemma cv_isDetectableDT :
    IsDetectableDT (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) := by
  rw [isDetectableDT_iff_transpose]
  refine isStabilizableDT_of_isSchur (K := !![-2, -1]) (isSchur_of_trace_det_zero _ ?_ ?_) <;>
    simp [Matrix.mul_apply] <;> norm_num

/-- Helper (no book label, Ch. 25 examples): entrywise difference of `2 × 2` matrices. -/
lemma sub_two_two (a b c d a' b' c' d' : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) - !![a', b'; c', d'] =
      !![a - a', b - b'; c - c', d - d'] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Helper (no book label, Ch. 25 examples): a Loewner-order certificate for symmetric `2 × 2`
matrices. -/
lemma psd_sub_two_two {a b c a' b' c' : ℝ} (h1 : 0 < a - a')
    (h2 : (b - b') ^ 2 ≤ (a - a') * (c - c')) :
    ((!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ) - !![a', b'; b', c']).PosSemidef := by
  rw [sub_two_two]; exact posSemidef_two_two h1 h2

/-- Helper (no book label, l25:ex:cv): `Ric_f` is monotone (l25:lem:joseph). -/
lemma kfRic_mono {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin p) (Fin p) ℝ} (hV : V.PosDef)
    {S S' : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (h : (S' - S).PosSemidef) :
    (kfRic A C W V S' - kfRic A C W V S).PosSemidef := by
  obtain ⟨-, -, -, -, hm⟩ := kfRic_joseph_form A C W V hV S hS
  exact hm S' h

/-- Helper (no book label, l25:ex:cv): one Riccati step of the constant-velocity filter on a
symmetric `Σ = [p, q; q, r]`. -/
lemma cv_ric (p q r : ℝ) (hp : p + 1 ≠ 0) :
    kfRic (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)
      !![0, 0; 0, 1] (1 : Matrix (Fin 1) (Fin 1) ℝ) !![p, q; q, r] =
      !![p + 2 * q + r - (p + q) ^ 2 / (p + 1), q + r - (p + q) * q / (p + 1);
        q + r - (p + q) * q / (p + 1), r + 1 - q ^ 2 / (p + 1)] := by
  have hAt : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hCt : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ = !![1; 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hSe : (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) * !![p, q; q, r] *
      (!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) +
      (1 : Matrix (Fin 1) (Fin 1) ℝ) = !![p + 1] := by
    ext i j; fin_cases i; fin_cases j; simp
  simp only [kfRic]
  rw [hAt, hCt, hSe, inv_one_one]
  ext i j; fin_cases i <;> fin_cases j <;> (simp; field_simp)
  ring

/-- Helper (no book label, l25:ex:cv): the unconditional covariance of the constant-velocity
target in closed form. -/
lemma cv_cov (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    (fun S => (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * S * (!![1, 1; 0, 1])ᵀ +
      !![0, 0; 0, 1])^[t] S₀ =
      !![S₀ 0 0 + t * (S₀ 0 1 + S₀ 1 0) + t ^ 2 * S₀ 1 1 + (t - 1) * t * (2 * t - 1) / 6,
        S₀ 0 1 + t * S₀ 1 1 + t * (t - 1) / 2;
        S₀ 1 0 + t * S₀ 1 1 + t * (t - 1) / 2, S₀ 1 1 + t] := by
  have hAt : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  induction t with
  | zero => rw [eta_fin_two S₀]; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, hAt]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp
        ring

/-- `l25:ex:cv` Constant-velocity target: `A = [1, 1; 0, 1]`, `C = [1, 0]`, `W = [0, 0; 0, 1]`
(singular), `V = 1`. `A` has the double eigenvalue `1` and is not Schur; the unconditional
covariance `Σ_x(t)` grows without bound, like `t³` in its position entry, and so does the output
variance. From `Σ₀ = I`: `Σ_e(0) = 2`, `AΣ₀Cᵀ = (1, 0)ᵀ`, `Σ(1 | 0) = [2, 1; 1, 2] - ½[1, 0; 0, 0] =
[3/2, 1; 1, 2]`; `Σ_e(1) = 5/2`, `AΣ(1 | 0)Cᵀ = (5/2, 1)ᵀ`, `Σ(2 | 1) = [11/2, 3; 3, 3] -
(2/5)[25/4, 5/2; 5/2, 1] = [3, 2; 2, 13/5]`. The output prediction error variance
`CΣ(t | t-1)Cᵀ + V` is `2`, `5/2`, `4`, then `4.35` (`t = 3`), `4.32` (`t = 4, 5`), `4.331` from
`t = 7` on: it converges. From `Σ₀ = 10I` it first rises and settles at the same limit.
DECISION: the unconditional covariances are the iterates of `Σ ↦ AΣAᵀ + W` (l25:pro:moments),
from every `Σ_x(0) ≥ 0`; "like `t³`" is `Θ(t³)` (Mathlib `=Θ[atTop]`); "first rises" is: the
second value exceeds the first; the closing remarks (tracking an unstable system) are not
formalized. -/
theorem cv_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ric : ℕ → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t => (kfRic A C W V)^[t]
    let ov : Matrix (Fin 2) (Fin 2) ℝ → ℕ → ℝ := fun S₀ t => (C * Ric t S₀ * Cᵀ + V) 0 0
    W.det = 0 ∧ spectrum ℂ (toℂ A) = {1} ∧ A.charpoly = (Polynomial.X - 1) ^ 2 ∧ ¬ IsSchur A ∧
    (∀ Sx₀ : Matrix (Fin 2) (Fin 2) ℝ, Sx₀.PosSemidef →
      let Sx := fun t => (fun S => A * S * Aᵀ + W)^[t] Sx₀
      (fun t => Sx t 0 0) =Θ[atTop] (fun t => (t : ℝ) ^ 3) ∧
      Tendsto (fun t => Sx t 0 0) atTop atTop ∧
      Tendsto (fun t => (C * Sx t * Cᵀ + V) 0 0) atTop atTop) ∧
    C * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Cᵀ + V = !![2] ∧
    A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Cᵀ = !![1; 0] ∧
    A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Aᵀ + W = !![2, 1; 1, 2] ∧
    Ric 1 1 = !![2, 1; 1, 2] -
      (1 / 2 : ℝ) •
        ((!![1; 0] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) ∧
    Ric 1 1 = !![3 / 2, 1; 1, 2] ∧
    C * Ric 1 1 * Cᵀ + V = !![5 / 2] ∧ A * Ric 1 1 * Cᵀ = !![5 / 2; 1] ∧
    A * Ric 1 1 * Aᵀ + W = !![11 / 2, 3; 3, 3] ∧
    (2 / 5 : ℝ) •
        ((!![5 / 2; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![5 / 2, 1] : Matrix (Fin 1) (Fin 2) ℝ)) =
      !![5 / 2, 1; 1, 2 / 5] ∧
    Ric 2 1 = !![11 / 2, 3; 3, 3] - !![5 / 2, 1; 1, 2 / 5] ∧ Ric 2 1 = !![3, 2; 2, 13 / 5] ∧
    ov 1 0 = 2 ∧ ov 1 1 = 5 / 2 ∧ ov 1 2 = 4 ∧ |ov 1 3 - 4.35| < 0.005 ∧
    |ov 1 4 - 4.32| < 0.005 ∧ |ov 1 5 - 4.32| < 0.005 ∧
    (∀ t, 7 ≤ t → |ov 1 t - 4.331| < 0.0005) ∧
    (∃ c : ℝ, Tendsto (ov 1) atTop (𝓝 c) ∧ Tendsto (ov 10) atTop (𝓝 c)) ∧
    ov 10 0 < ov 10 1 := by
  intro A C W V Ric ov
  have hAt : Aᵀ = !![1, 0; 1, 1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hCt : Cᵀ = !![1; 0] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hV : V.PosDef := PosDef.one
  have hov : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, (C * S * Cᵀ + V) 0 0 = S 0 0 + 1 := by
    intro S; rw [hCt]; simp [C, V, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hR : ∀ t S, Ric (t + 1) S = kfRic A C W V (Ric t S) := fun t S =>
    Function.iterate_succ_apply' _ _ _
  have hst : ∀ p q r : ℝ, p + 1 ≠ 0 → kfRic A C W V !![p, q; q, r] =
      !![p + 2 * q + r - (p + q) ^ 2 / (p + 1), q + r - (p + q) * q / (p + 1);
        q + r - (p + q) * q / (p + 1), r + 1 - q ^ 2 / (p + 1)] := fun p q r hp => cv_ric p q r hp
  have r0 : Ric 0 1 = !![1, 0; 0, 1] := one_fin_two
  have r1 : Ric 1 1 = !![3 / 2, 1; 1, 2] := by
    rw [(hR 0 1 : Ric 1 1 = _), r0, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r2 : Ric 2 1 = !![3, 2; 2, 13 / 5] := by
    rw [(hR 1 1 : Ric 2 1 = _), r1, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r3 : Ric 3 1 = !![67 / 20, 21 / 10; 21 / 10, 13 / 5] := by
    rw [(hR 2 1 : Ric 3 1 = _), r2, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r4 : Ric 4 1 = !![289 / 87, 60 / 29; 60 / 29, 75 / 29] := by
    rw [(hR 3 1 : Ric 4 1 = _), r3, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r5 : Ric 5 1 = !![1249 / 376, 195 / 94; 195 / 94, 122 / 47] := by
    rw [(hR 4 1 : Ric 5 1 = _), r4, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r6 : Ric 6 1 = !![5409 / 1625, 52 / 25; 52 / 25, 13 / 5] := by
    rw [(hR 5 1 : Ric 6 1 = _), r5, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r7 : Ric 7 1 = !![23427 / 7034, 7319 / 3517; 7319 / 3517, 9146 / 3517] := by
    rw [(hR 6 1 : Ric 7 1 = _), r6, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  have r8 : Ric 8 1 = !![101455 / 30461, 63390 / 30461; 63390 / 30461, 79213 / 30461] := by
    rw [(hR 7 1 : Ric 8 1 = _), r7, hst _ _ _ (by norm_num), two_two_eq_iff]; norm_num
  -- the Loewner sandwich `L ≤ Σ(t | t-1) ≤ U` for `t ≥ 8`
  set U : Matrix (Fin 2) (Fin 2) ℝ := !![58571017 / 17585000, 146383517 / 70340000;
    146383517 / 70340000, 182923517 / 70340000] with hU
  set Lw : Matrix (Fin 2) (Fin 2) ℝ := !![2536344539 / 761525000, 3169469539 / 1523050000;
    3169469539 / 1523050000, 7921269539 / 3046100000] with hLw
  have hLpsd : Lw.PosSemidef := posSemidef_two_two (by norm_num) (by norm_num)
  have hUc : (U - kfRic A C W V U).PosSemidef := by
    rw [hU, hst _ _ _ (by norm_num)]; exact psd_sub_two_two (by norm_num) (by norm_num)
  have hLc : (kfRic A C W V Lw - Lw).PosSemidef := by
    rw [hLw, hst _ _ _ (by norm_num)]; exact psd_sub_two_two (by norm_num) (by norm_num)
  have hsand : ∀ k, (Ric (8 + k) 1 - Lw).PosSemidef ∧ (U - Ric (8 + k) 1).PosSemidef := by
    intro k
    induction k with
    | zero =>
      rw [Nat.add_zero, r8]
      exact ⟨psd_sub_two_two (by norm_num) (by norm_num),
        psd_sub_two_two (by norm_num) (by norm_num)⟩
    | succ k ih =>
      have hS : (Ric (8 + k) 1).PosSemidef := by
        simpa using hLpsd.add ih.1
      rw [show 8 + (k + 1) = 8 + k + 1 by ring, hR]
      constructor
      · have := (kfRic_mono (A := A) (C := C) (W := W) hV hLpsd ih.1).add hLc
        simpa using this
      · have := hUc.add (kfRic_mono (A := A) (C := C) (W := W) hV hS ih.2)
        simpa using this
  have htail : ∀ t, 8 ≤ t → Lw 0 0 ≤ Ric t 1 0 0 ∧ Ric t 1 0 0 ≤ U 0 0 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h1 := (hsand k).1.diag_nonneg (i := 0)
    have h2 := (hsand k).2.diag_nonneg (i := 0)
    simp only [Matrix.sub_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- the unconditional covariance
  have hunc : ∀ Sx₀ : Matrix (Fin 2) (Fin 2) ℝ, Sx₀.PosSemidef →
      let Sx := fun t => (fun S => A * S * Aᵀ + W)^[t] Sx₀
      (fun t => Sx t 0 0) =Θ[atTop] (fun t => (t : ℝ) ^ 3) ∧
      Tendsto (fun t => Sx t 0 0) atTop atTop ∧
      Tendsto (fun t => (C * Sx t * Cᵀ + V) 0 0) atTop atTop := by
    intro Sx₀ hS₀ Sx
    have hSx : ∀ t : ℕ, Sx t 0 0 = Sx₀ 0 0 + t * (Sx₀ 0 1 + Sx₀ 1 0) + t ^ 2 * Sx₀ 1 1 +
        (t - 1) * t * (2 * t - 1) / 6 := by
      intro t; simp only [Sx]; rw [cv_cov Sx₀ t]; rfl
    have hsym : Sx₀ 1 0 = Sx₀ 0 1 := by
      have h : Sx₀ᵀ = Sx₀ := by simpa [conjTranspose_eq_transpose_of_trivial] using hS₀.1.eq
      simpa using congrFun (congrFun h 0) 1
    have hq : ∀ x : ℝ, 0 ≤ Sx₀ 0 0 + 2 * x * Sx₀ 0 1 + x ^ 2 * Sx₀ 1 1 := by
      intro x
      have := hS₀.dotProduct_mulVec_nonneg ![1, x]
      simp [dotProduct, mulVec, Fin.sum_univ_two, hsym] at this
      nlinarith [this]
    have ha : 0 ≤ Sx₀ 0 0 := hS₀.diag_nonneg
    have hd : 0 ≤ Sx₀ 1 1 := hS₀.diag_nonneg
    have hlow : ∀ t : ℕ, 2 ≤ t → (t : ℝ) ^ 3 / 12 ≤ Sx t 0 0 := by
      intro t ht
      have hx : (2 : ℝ) ≤ t := by exact_mod_cast ht
      rw [hSx, hsym]
      have := hq t
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ t - 2) (by linarith : (0 : ℝ) ≤ t))
        (by linarith : (0 : ℝ) ≤ t)]
    have hup : ∀ t : ℕ, 1 ≤ t →
        Sx t 0 0 ≤ (Sx₀ 0 0 + 2 * |Sx₀ 0 1| + Sx₀ 1 1 + 1) * (t : ℝ) ^ 3 := by
      intro t ht
      have hx : (1 : ℝ) ≤ t := by exact_mod_cast ht
      rw [hSx, hsym]
      have h1' : (t : ℝ) ≤ t ^ 2 := by nlinarith
      have h3 : (t : ℝ) ^ 2 ≤ t ^ 3 := by
        have := mul_le_mul_of_nonneg_left hx (sq_nonneg (t : ℝ)); nlinarith
      have h4 : (1 : ℝ) ≤ t ^ 3 := by linarith
      have hb : t * (Sx₀ 0 1 + Sx₀ 0 1) ≤ 2 * |Sx₀ 0 1| * t ^ 3 := by
        have := le_abs_self (Sx₀ 0 1)
        nlinarith [abs_nonneg (Sx₀ 0 1)]
      nlinarith [mul_le_mul_of_nonneg_left h4 ha, mul_le_mul_of_nonneg_left h3 hd]
    have htop : Tendsto (fun t : ℕ => (t : ℝ) ^ 3 / 12) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
    have hT : Tendsto (fun t => Sx t 0 0) atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨2, hlow⟩) htop
    refine ⟨⟨Asymptotics.IsBigO.of_bound (Sx₀ 0 0 + 2 * |Sx₀ 0 1| + Sx₀ 1 1 + 1) ?_,
      Asymptotics.IsBigO.of_bound 12 ?_⟩, hT, ?_⟩
    · filter_upwards [eventually_ge_atTop 2] with t ht
      have h0 := hlow t ht
      have hpos : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
      have hSnn : 0 ≤ Sx t 0 0 := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hSnn, abs_of_nonneg hpos]
      exact hup t (by omega)
    · filter_upwards [eventually_ge_atTop 2] with t ht
      have h0 := hlow t ht
      have hpos : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
      have hSnn : 0 ≤ Sx t 0 0 := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hSnn, abs_of_nonneg hpos]
      linarith
    · simp_rw [hov]; exact tendsto_atTop_add_const_right _ 1 hT
  refine ⟨?_, ?_, ?_, ?_, hunc, ?_, ?_, ?_, ?_, r1, ?_, ?_, ?_, ?_, ?_, r2, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp [W]
  · have := spectrum_toℂ_fin_two A 1 1 (fun μ => by simp [A])
    rwa [Set.pair_eq_singleton] at this
  · have htr : A.trace = 2 := by simp [A, trace_fin_two]; norm_num
    have hdet : A.det = 1 := by simp [A]
    rw [charpoly_fin_two, htr, hdet, map_ofNat, map_one]; ring
  · intro h
    have h1 := spectrum_toℂ_fin_two A 1 1 (fun μ => by simp [A])
    have := h 1 (by rw [h1]; simp)
    simp at this
  · rw [hCt]; ext i j; fin_cases i; fin_cases j; simp [C, V]; norm_num
  · rw [hCt]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  · rw [hAt]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, W] <;> norm_num
  · rw [r1]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [r1, hCt]; ext i j; fin_cases i; fin_cases j; simp [C, V]; norm_num
  · rw [r1, hCt]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [r1, hAt]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, W] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [r2]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · change (C * Ric 0 1 * Cᵀ + V) 0 0 = 2; rw [hov, r0]; norm_num
  · change (C * Ric 1 1 * Cᵀ + V) 0 0 = 5 / 2; rw [hov, r1]; norm_num
  · change (C * Ric 2 1 * Cᵀ + V) 0 0 = 4; rw [hov, r2]; norm_num
  · change |(C * Ric 3 1 * Cᵀ + V) 0 0 - 4.35| < 0.005; rw [hov, r3]; norm_num [abs_lt]
  · change |(C * Ric 4 1 * Cᵀ + V) 0 0 - 4.32| < 0.005; rw [hov, r4]; norm_num [abs_lt]
  · change |(C * Ric 5 1 * Cᵀ + V) 0 0 - 4.32| < 0.005; rw [hov, r5]; norm_num [abs_lt]
  · intro t ht
    change |(C * Ric t 1 * Cᵀ + V) 0 0 - 4.331| < 0.0005
    rw [hov]
    rcases Nat.lt_or_ge t 8 with h | h
    · obtain rfl : t = 7 := by omega
      rw [r7]; norm_num [abs_lt]
    · obtain ⟨h1, h2⟩ := htail t h
      simp only [hU, hLw, of_apply, cons_val', cons_val_zero, empty_val',
        cons_val_fin_one] at h1 h2
      rw [abs_lt]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · have hGG : (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) *
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ = W := by
      rw [show (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ = !![0, 1] by
        ext i j; fin_cases i; fin_cases j <;> rfl]
      ext i j; fin_cases i <;> fin_cases j <;> simp [W]
    obtain ⟨-, Sh, -, -, -, -, -, -, -, hc⟩ :=
      kalman_steady_state A C (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) V hV cv_isDetectableDT
        cv_isStabilizableDT
    simp only [hGG] at hc
    have hlim : ∀ S₀ : Matrix (Fin 2) (Fin 2) ℝ, S₀.PosSemidef →
        Tendsto (ov S₀) atTop (𝓝 (Sh 0 0 + 1)) := by
      intro S₀ hS₀
      have h := hc S₀ hS₀
      have h00 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h 0) 0
      have : ov S₀ = fun t => Ric t S₀ 0 0 + 1 := funext fun t => hov _
      rw [this]
      exact h00.add_const 1
    refine ⟨Sh 0 0 + 1, hlim 1 PosSemidef.one, hlim 10 ?_⟩
    have : (10 : Matrix (Fin 2) (Fin 2) ℝ) = !![10, 0; 0, 10] := ofNat_fin_two 10
    rw [this]; exact posSemidef_two_two (by norm_num) (by norm_num)
  · change (C * Ric 0 10 * Cᵀ + V) 0 0 < (C * Ric 1 10 * Cᵀ + V) 0 0
    have h10 : (10 : Matrix (Fin 2) (Fin 2) ℝ) = !![10, 0; 0, 10] := ofNat_fin_two 10
    have e0 : Ric 0 10 = !![10, 0; 0, 10] := h10
    rw [hov, hov, (hR 0 10 : Ric 1 10 = _), e0, hst _ _ _ (by norm_num)]
    norm_num

/-! ## 25.8 The observer form -/

/-- `l25:pro:observer` The predictions of the Kalman filter satisfy
`x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L_t(y(t) - ŷ(t | t-1))`, `ŷ(t | t-1) = Cx̂(t | t-1)`, with
`L_t = AM_t = AΣ(t | t-1)Cᵀ(CΣ(t | t-1)Cᵀ + V)⁻¹`; the prediction error obeys
`x̃(t+1 | t) = (A - L_tC)x̃(t | t-1) + w(t) - L_tv(t)`, so `Σ(t+1 | t) = 𝒯_{L_t}(Σ(t | t-1))`.
DECISION: in the linear Gauss–Markov model; the predictions are the filter recursion `kfPred` on
the observed outputs (equal a.e. to `x̂(t | t-1)`, l25:thm:filter), so the error identity holds for
every outcome. -/
theorem observer [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    ∀ t : ℕ,
      let Lt := A * kfGain C V (kp 0 t).2
      Lt = A * (kp 0 t).2 * Cᵀ * (C * (kp 0 t).2 * Cᵀ + V)⁻¹ ∧
      (∀ yv : ℕ → Fin p → ℝ, (kp yv (t + 1)).1 =
        A *ᵥ (kp yv t).1 + B *ᵥ u t + Lt *ᵥ (yv t - C *ᵥ (kp yv t).1)) ∧
      (∀ ω, x (t + 1) ω - (kp (fun s => y s ω) (t + 1)).1 =
        (A - Lt * C) *ᵥ (x t ω - (kp (fun s => y s ω) t).1) + w t ω - Lt *ᵥ v t ω) ∧
      (kp 0 (t + 1)).2 = kfLyap A C W V Lt (kp 0 t).2 :=
  LinearSystems.kalman_filter_observer_form A B C W V μ₀ S₀ u x₀ w v _hgm

/-- `l25:pro:innovations` The innovations `e(t) = y(t) - Cx̂(t | t-1)` satisfy, for every `t`:
(i) `e(t) ~ 𝒩(0, CΣ(t | t-1)Cᵀ + V)`, independent of `Y_{t-1}`; (ii) `e(0), …, e(t)` are
independent, and `Y_t` is an invertible affine function of `(e(0), …, e(t))`.
DECISION: in the linear Gauss–Markov model; `x̂(t | t-1)` is the filter prediction `kfPred` on the
observed outputs; `Y_{t-1} = (y(0), …, y(t-1))` (empty for `t = 0`); "invertible affine function"
is a Mathlib affine equivalence of `(ℝᵖ)^{t+1}`. -/
theorem innovations [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin p) (Fin p) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov W V μ₀ S₀ x₀ w v) :
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let kp := kfPred A B C W V u μ₀ S₀
    let e : ℕ → Ω → Fin p → ℝ := fun t ω => y t ω - C *ᵥ (kp (fun s => y s ω) t).1
    ∀ t : ℕ,
      IsGaussianVec (e t) 0 (C * (kp 0 t).2 * Cᵀ + V) ∧
      IndepFun (e t) (fun ω (i : Fin t) => y i ω) ∧
      iIndepFun (fun i : Fin (t + 1) => e i) ∧
      ∃ F : (Fin (t + 1) → Fin p → ℝ) ≃ᵃ[ℝ] (Fin (t + 1) → Fin p → ℝ),
        ∀ ω, (fun i : Fin (t + 1) => y i ω) = F (fun i => e i ω) :=
  LinearSystems.kalman_innovations A B C W V μ₀ S₀ u x₀ w v _hgm

/-! ## 25.9 The steady-state Kalman filter -/

/-- `l25:def:are` The algebraic Riccati equation of the filter for `(A, C, W, V)` is
`Σ = AΣAᵀ + W - AΣCᵀ(CΣCᵀ + V)⁻¹CΣAᵀ` in the unknown `Σ = Σᵀ ≥ 0`; a solution's gain is
`L = AΣCᵀ(CΣCᵀ + V)⁻¹`, its error matrix `A - LC`, and it is stabilizing if `A - LC` is Schur.
DECISION: the `IsFilterARESolution` / `IsStabilizingFilterARE`. -/
theorem are_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsFilterARESolution A C W V S ↔ S.PosSemidef ∧
      S = A * S * Aᵀ + W - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C * S * Aᵀ) ∧
    (IsStabilizingFilterARE A C W V S ↔ IsFilterARESolution A C W V S ∧
      IsSchur (A - A * S * Cᵀ * (C * S * Cᵀ + V)⁻¹ * C)) :=
  LinearSystems.isFilterARESolution_spec A C W V S

/-- `l25:thm:steady` Let `W = GGᵀ`, `(A, C)` detectable and `(A, G)` stabilizable. Then (i) the
Riccati iterates from `Σ₀ = 0` satisfy `0 = Σ(0 | -1) ≤ Σ(1 | 0) ≤ Σ(2 | 1) ≤ ⋯` and converge to a
matrix `Σ̂ = Σ̂ᵀ ≥ 0` solving the algebraic Riccati equation; (ii) `Σ̂` is stabilizing:
`A - LC` is Schur, `L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`; (iii) `Σ̂` is the only positive semidefinite solution,
and the only stabilizing solution; (iv) `Σ̂ > 0` iff `(A, G)` is controllable; (v) the iterates
from any `Σ₀ ≥ 0` converge to `Σ̂`.
DECISION: `V = Vᵀ > 0` (the model); detectability / stabilizability are the approved discrete-time
`IsDetectableDT` / `IsStabilizableDT`; "only stabilizing solution" is among the solutions of
l25:def:are (which are `≥ 0` by definition); controllable is `∃ N, ControllableIn A G N`. -/
theorem steady {r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ) (_hV : V.PosDef)
    (_hdet : IsDetectableDT A C) (_hstab : IsStabilizableDT A G) :
    let W := G * Gᵀ
    let Ric := fun (S₀ : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) => (kfRic A C W V)^[t] S₀
    (∀ t, (Ric 0 (t + 1) - Ric 0 t).PosSemidef) ∧
    ∃ Sh : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (Ric 0) atTop (𝓝 Sh) ∧ IsFilterARESolution A C W V Sh ∧
      IsSchur (A - A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ * C) ∧
      IsStabilizingFilterARE A C W V Sh ∧
      (∀ S, IsFilterARESolution A C W V S → S = Sh) ∧
      (∀ S, IsStabilizingFilterARE A C W V S → S = Sh) ∧
      (Sh.PosDef ↔ ∃ N, ControllableIn A G N) ∧
      ∀ S₀ : Matrix (Fin n) (Fin n) ℝ, S₀.PosSemidef → Tendsto (Ric S₀) atTop (𝓝 Sh) :=
  LinearSystems.kalman_steady_state A C G V _hV _hdet _hstab

/-- `l25:pro:ssfilter` Under the hypotheses of l25:thm:steady, the steady-state Kalman filter is
the time-invariant observer `x̂(t+1 | t) = Ax̂(t | t-1) + Bu(t) + L(y(t) - Cx̂(t | t-1))` with
`L = AΣ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹`. Whatever `x̂(0 | -1)` and `Σ₀`, its error obeys
`x̃(t+1 | t) = (A - LC)x̃(t | t-1) + w(t) - Lv(t)`, a stable linear system driven by the white noise
`w(t) - Lv(t)` of covariance `W + LVLᵀ`; its covariance converges to `Σ̂`, the unique solution of
`Σ̂ = (A - LC)Σ̂(A - LC)ᵀ + W + LVLᵀ`. The error covariance of the optimal filter converges to the
same `Σ̂`, and the difference of the two tends to zero.
DECISION: in the linear Gauss–Markov model with `W = GGᵀ`; `Σ̂` is given as the positive
semidefinite solution of the ARE (unique, l25:thm:steady (iii)); the initial estimate is any
deterministic `ξ` and `Σ₀` is any initial covariance of the model; the observer runs on the
observed outputs (`observerPred`); "white" is: mutually independent; "its covariance" is the error
second-moment matrix `E[x̃x̃ᵀ]` (the error covariance of l25:def:hat); the optimal filter's error
covariance is `Σ(t | t-1)` (`condErrCov`). -/
theorem ssfilter [IsProbabilityMeasure (volume : Measure Ω)] {r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin p) ℝ)
    (_hdet : IsDetectableDT A C) (_hstab : IsStabilizableDT A G) (Sh : Matrix (Fin n) (Fin n) ℝ)
    (_hSh : IsFilterARESolution A C (G * Gᵀ) V Sh) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℕ → Fin m → ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (v : ℕ → Ω → Fin p → ℝ)
    (_hgm : IsGaussMarkov (G * Gᵀ) V μ₀ S₀ x₀ w v) (ξ : Fin n → ℝ) :
    let W := G * Gᵀ
    let x := gmState A B u x₀ w
    let y := gmOutput C x v
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    let err : ℕ → Ω → Fin n → ℝ := fun t ω => x t ω - observerPred A B C L u ξ (fun s => y s ω) t
    (∀ t ω, err (t + 1) ω = (A - L * C) *ᵥ err t ω + w t ω - L *ᵥ v t ω) ∧
    IsSchur (A - L * C) ∧
    (∀ t, covMat (fun ω => w t ω - L *ᵥ v t ω) = W + L * V * Lᵀ) ∧
    iIndepFun (fun t ω => w t ω - L *ᵥ v t ω) ∧
    Tendsto (fun t => secondMomentMat (err t)) atTop (𝓝 Sh) ∧
    Sh = (A - L * C) * Sh * (A - L * C)ᵀ + W + L * V * Lᵀ ∧
    (∀ S, S = (A - L * C) * S * (A - L * C)ᵀ + W + L * V * Lᵀ → S = Sh) ∧
    Tendsto (fun t => condErrCov x y t t) atTop (𝓝 Sh) ∧
    Tendsto (fun t => secondMomentMat (err t) - condErrCov x y t t) atTop (𝓝 0) :=
  LinearSystems.steadyState_filter_error A B C G V _hdet _hstab Sh _hSh μ₀ S₀ u x₀ w v _hgm ξ

/-- Helper (no book label, l25:ex:randomwalk): `√5 ∈ (2.236, 2.2361)`. -/
lemma sqrt5_bounds_rw : 2.236 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Helper (no book label, l25:ex:randomwalk): the Riccati iterates of the random walk from `0`
are `F_{2k}/F_{2k-1}`. -/
lemma randomwalk_fib (k : ℕ) :
    ((kfRic (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ))^[k + 1] 0) 0 0 =
      (Nat.fib (2 * k + 2) : ℝ) / Nat.fib (2 * k + 1) := by
  have hstep : ∀ r : ℝ, 0 ≤ r →
      kfRic (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) !![r] = !![(2 * r + 1) / (r + 1)] := by
    intro r hr
    rw [one_eq_one_one, kfRic_one_one]
    refine one_one_congr ?_
    have : r + 1 ≠ 0 := by linarith
    field_simp; ring
  induction k with
  | zero =>
    rw [Function.iterate_one, show (0 : Matrix (Fin 1) (Fin 1) ℝ) = !![0] by
      ext i j; fin_cases i; fin_cases j; rfl, hstep 0 le_rfl]
    norm_num [Nat.fib_add_two]
  | succ k ih =>
    have hpos : (0 : ℝ) < Nat.fib (2 * k + 1) := by
      exact_mod_cast Nat.fib_pos.2 (by omega)
    have hnn : (0 : ℝ) ≤ (Nat.fib (2 * k + 2) : ℝ) / Nat.fib (2 * k + 1) := by positivity
    rw [Function.iterate_succ_apply',
      eta_one_one ((kfRic (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ))^[k + 1] 0), ih, hstep _ hnn]
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    have h3 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have h4 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
      h4, h3]
    push_cast
    have : (0 : ℝ) < Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by positivity
    field_simp
    ring

set_option maxHeartbeats 1000000 in
-- the many numeric conjuncts exceed the default heartbeat budget
/-- `l25:ex:randomwalk` `x(t+1) = x(t) + w(t)`, `y(t) = x(t) + v(t)`, `W = V = 1`: `A = C = G = 1`,
`(A, C)` observable and `(A, G)` controllable. The ARE for `σ = Σ̂` is
`σ = σ + 1 - σ²/(σ + 1) ⟺ σ² = σ + 1`, with positive root the golden ratio `(1 + √5)/2 ≈ 1.618`; the
other root `(1 - √5)/2 < 0` is not a covariance. `L = σ/(σ + 1) = σ/σ² = 1/σ = (√5 - 1)/2 ≈ 0.618`,
`A - LC = 1 - 1/σ = 1/σ² = (3 - √5)/2 ≈ 0.382`, using `σ - 1 = 1/σ`. The random walk has an
eigenvalue on the unit circle and variance growing like `t`; the filter's error variance tends to
`1.618`; the filtered variance is `σ - 1 = 1/σ ≈ 0.618`, standard deviation `0.79`, better than the
sensor's `1`. The iterates from `Σ₀ = 0` are ratios of consecutive Fibonacci numbers, converging
geometrically with ratio `1/σ⁴ ≈ 0.146`, the square of the error matrix `1/σ²`. For `A = ½`
(l25:ex:scalarkf): `σ = ¼σ/(σ + 1) + 1`, i.e. `4σ² - σ - 4 = 0`, positive root
`(1 + √65)/8 ≈ 1.133`, gain `½σ/(σ + 1) ≈ 0.266`, error matrix `½/(σ + 1) ≈ 0.234`.
DECISION: `1 × 1` matrices; "variance growing like `t`" is `Θ(t)` for the iterates of
`Σ ↦ Σ + 1` from any `Σ₀ ≥ 0`; the filter's error variance is the Riccati iterate from any
`Σ₀ ≥ 0`; the Fibonacci claim is `Σ_k = F_{2k}/F_{2k-1}` for `k ≥ 1` (Mathlib `Nat.fib`, which
matches the iterates `1, 3/2, 8/5, 21/13, …`), and the geometric ratio is the limit of
`(Σ_{k+1} - σ)/(Σ_k - σ)`; the filtered variance is `Σ̂ - Σ̂Cᵀ(CΣ̂Cᵀ + V)⁻¹CΣ̂`; "as
Exercise l21:prob:rate predicts" and "between disturbances" are not formalized.
DECISION: the `A = ½` Riccati map is stated for `0 ≤ σ` (`σ` is a
covariance; at `σ = -1` the formula fails under Lean's `x / 0 = 0`). -/
theorem randomwalk_example :
    let one : Matrix (Fin 1) (Fin 1) ℝ := 1
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let σs : ℝ := (1 + Real.sqrt 65) / 8
    (∃ N, ObservableIn one one N) ∧ (∃ N, ControllableIn one one N) ∧
    (∀ σ : ℝ, kfRic one one one one !![σ] = !![σ + 1 - σ ^ 2 / (σ + 1)]) ∧
    (∀ σ : ℝ, σ = σ + 1 - σ ^ 2 / (σ + 1) ↔ σ ^ 2 = σ + 1) ∧
    (∀ σ : ℝ, σ ^ 2 = σ + 1 ↔ σ = φ ∨ σ = (1 - Real.sqrt 5) / 2) ∧
    0 < φ ∧ (1 - Real.sqrt 5) / 2 < 0 ∧ |φ - 1.618| < 0.0005 ∧
    IsFilterARESolution one one one one !![φ] ∧
    (∀ S, IsFilterARESolution one one one one S → S = !![φ]) ∧
    φ / (φ + 1) = φ / φ ^ 2 ∧ φ / φ ^ 2 = 1 / φ ∧ 1 / φ = (Real.sqrt 5 - 1) / 2 ∧
    |(Real.sqrt 5 - 1) / 2 - 0.618| < 0.0005 ∧
    one * !![φ] * oneᵀ * (one * !![φ] * oneᵀ + one)⁻¹ = !![1 / φ] ∧
    1 - 1 / φ = 1 / φ ^ 2 ∧ 1 / φ ^ 2 = (3 - Real.sqrt 5) / 2 ∧
    |(3 - Real.sqrt 5) / 2 - 0.382| < 0.0005 ∧ φ - 1 = 1 / φ ∧
    spectrum ℂ (toℂ one) = {1} ∧
    (∀ s₀ : ℝ, 0 ≤ s₀ → (fun t => (fun s : ℝ => s + 1)^[t] s₀) =Θ[atTop] (fun t => (t : ℝ))) ∧
    (∀ S₀ : Matrix (Fin 1) (Fin 1) ℝ, S₀.PosSemidef →
      Tendsto (fun t => (kfRic one one one one)^[t] S₀) atTop (𝓝 !![φ])) ∧
    φ - φ ^ 2 / (φ + 1) = φ - 1 ∧ |φ - 1 - 0.618| < 0.0005 ∧
    |Real.sqrt (φ - 1) - 0.79| < 0.005 ∧ Real.sqrt (φ - 1) < 1 ∧
    (∀ k : ℕ, 1 ≤ k →
      ((kfRic one one one one)^[k] 0) 0 0 = (Nat.fib (2 * k) : ℝ) / Nat.fib (2 * k - 1)) ∧
    Tendsto (fun k => (((kfRic one one one one)^[k + 1] 0) 0 0 - φ) /
      (((kfRic one one one one)^[k] 0) 0 0 - φ)) atTop (𝓝 (1 / φ ^ 4)) ∧
    |1 / φ ^ 4 - 0.146| < 0.0005 ∧ 1 / φ ^ 4 = (1 / φ ^ 2) ^ 2 ∧
    (∀ σ : ℝ, 0 ≤ σ → kfRic !![1 / 2] one one one !![σ] = !![1 / 4 * σ / (σ + 1) + 1]) ∧
    (∀ σ : ℝ, σ = 1 / 4 * σ / (σ + 1) + 1 ↔ 4 * σ ^ 2 - σ - 4 = 0) ∧
    0 < σs ∧ 4 * σs ^ 2 - σs - 4 = 0 ∧ |σs - 1.133| < 0.0005 ∧
    |1 / 2 * σs / (σs + 1) - 0.266| < 0.0005 ∧
    !![(1 : ℝ) / 2] * !![σs] * oneᵀ * (one * !![σs] * oneᵀ + one)⁻¹ = !![1 / 2 * σs / (σs + 1)] ∧
    (1 / 2 : ℝ) - 1 / 2 * σs / (σs + 1) = 1 / 2 / (σs + 1) ∧
    (|1 / 2 / (σs + 1) - 0.234| < 0.0005) := by
  intro one φ σs
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hb5 := sqrt5_bounds_rw
  have h65 : Real.sqrt 65 * Real.sqrt 65 = 65 := Real.mul_self_sqrt (by norm_num)
  have hb65 := sqrt65_bounds
  have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
  have hσs : σs = (1 + Real.sqrt 65) / 8 := rfl
  have hφpos : 0 < φ := by rw [hφ]; linarith
  have hφ2 : φ ^ 2 = φ + 1 := by rw [hφ]; nlinarith
  have hφ1 : φ + 1 ≠ 0 := by linarith
  have hone : one = !![1] := one_eq_one_one
  -- the Riccati map of the random walk
  have hric : ∀ σ : ℝ, kfRic one one one one !![σ] = !![σ + 1 - σ ^ 2 / (σ + 1)] := by
    intro σ; rw [hone, kfRic_one_one]; exact one_one_congr (by ring)
  have hfix : ∀ σ : ℝ, σ = σ + 1 - σ ^ 2 / (σ + 1) ↔ σ ^ 2 = σ + 1 := by
    intro σ
    by_cases hσ : σ + 1 = 0
    · have : σ = -1 := by linarith
      subst this; norm_num
    · constructor
      · intro h; field_simp at h; nlinarith
      · intro h; field_simp; nlinarith
  have hroots : ∀ σ : ℝ, σ ^ 2 = σ + 1 ↔ σ = φ ∨ σ = (1 - Real.sqrt 5) / 2 := by
    intro σ
    have hfac : σ ^ 2 - σ - 1 = (σ - φ) * (σ - (1 - Real.sqrt 5) / 2) := by rw [hφ]; nlinarith
    constructor
    · intro h
      have : (σ - φ) * (σ - (1 - Real.sqrt 5) / 2) = 0 := by rw [← hfac]; linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> subst h <;> nlinarith
  have hψneg : (1 - Real.sqrt 5) / 2 < 0 := by linarith
  have hARE : IsFilterARESolution one one one one !![φ] :=
    ⟨(posSemidef_one_one φ).2 hφpos.le, by rw [hric]; exact one_one_congr ((hfix φ).2 hφ2)⟩
  have huniq : ∀ S, IsFilterARESolution one one one one S → S = !![φ] := by
    intro S ⟨hS, hSe⟩
    rw [eta_one_one S] at hS hSe ⊢
    have h0 := (posSemidef_one_one _).1 hS
    rw [hric] at hSe
    have := (hfix _).1 (by simpa using congrFun (congrFun hSe 0) 0)
    rcases (hroots _).1 this with h | h
    · rw [h]
    · linarith
  have hinvφ : 1 / φ = (Real.sqrt 5 - 1) / 2 := by
    rw [div_eq_iff hφpos.ne', hφ]; nlinarith
  have hφφ : φ / (φ + 1) = 1 / φ := by
    rw [div_eq_div_iff hφ1 hφpos.ne']; nlinarith
  -- convergence from any `Σ₀ ≥ 0`, by l25:thm:steady
  have hconv : ∀ S₀ : Matrix (Fin 1) (Fin 1) ℝ, S₀.PosSemidef →
      Tendsto (fun t => (kfRic one one one one)^[t] S₀) atTop (𝓝 !![φ]) := by
    intro S₀ hS₀
    have hV : one.PosDef := PosDef.one
    have hst : IsStabilizableDT one one := by
      rw [hone]; exact isStabilizableDT_one_one 1 1 one_ne_zero
    have hdt : IsDetectableDT one one := by
      rw [isDetectableDT_iff_transpose, hone, transpose_one_one]
      exact isStabilizableDT_one_one 1 1 one_ne_zero
    obtain ⟨-, Sh, -, -, -, -, hu, -, -, hc⟩ :=
      kalman_steady_state (n := 1) (r := 1) (p := 1) one one one one hV hdt hst
    have hGG : one * oneᵀ = one := by simp [one]
    simp only [hGG] at hu hc
    rw [hu _ hARE]
    exact hc S₀ hS₀
  -- the iterates from `0`
  set r : ℕ → ℝ := fun k => ((kfRic one one one one)^[k] 0) 0 0 with hr
  have hstep : ∀ k, 0 ≤ r k → r (k + 1) = (2 * r k + 1) / (r k + 1) := by
    intro k hk
    simp only [hr]
    rw [Function.iterate_succ_apply', eta_one_one ((kfRic one one one one)^[k] 0), hric]
    simp only [of_apply, cons_val', empty_val', cons_val_fin_one]
    have : ((kfRic one one one one)^[k] 0) 0 0 + 1 ≠ 0 := by simp only [hr] at hk; linarith
    field_simp; ring
  have hr0 : r 0 = 0 := rfl
  have hnn : ∀ k, 0 ≤ r k := by
    intro k
    induction k with
    | zero => rw [hr0]
    | succ k ih => rw [hstep k ih]; positivity
  have hlt : ∀ k, r k < φ := by
    intro k
    induction k with
    | zero => rw [hr0]; exact hφpos
    | succ k ih =>
      rw [hstep k (hnn k), div_lt_iff₀ (by linarith [hnn k])]
      nlinarith [hnn k]
  have hT0 : Tendsto r atTop (𝓝 φ) := by
    have := hconv 0 PosSemidef.zero
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 this 0) 0
  have hratio : ∀ k, (r (k + 1) - φ) / (r k - φ) = 1 / (φ ^ 2 * (r k + 1)) := by
    intro k
    have h1 : r k + 1 ≠ 0 := by linarith [hnn k]
    have h2 : r k - φ ≠ 0 := by linarith [hlt k]
    rw [hstep k (hnn k), div_eq_div_iff h2 (by positivity)]
    field_simp
    linear_combination (2 * r k + 1 - (r k + 1) * φ) * hφ2 + (-(1 + r k) / 4) * h5
  have hφ4 : φ ^ 4 = φ ^ 2 * (φ + 1) := by rw [show φ ^ 4 = φ ^ 2 * φ ^ 2 by ring, hφ2]
  have hTr : Tendsto (fun k => (r (k + 1) - φ) / (r k - φ)) atTop (𝓝 (1 / φ ^ 4)) := by
    simp only [hratio, hφ4]
    exact (tendsto_const_nhds.div ((hT0.add_const 1).const_mul _) (by positivity))
  have hfib : ∀ k : ℕ, 1 ≤ k → r k = (Nat.fib (2 * k) : ℝ) / Nat.fib (2 * k - 1) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    exact randomwalk_fib j
  -- the scalar filter of l25:ex:scalarkf
  have hσpos : 0 < σs := by rw [hσs]; linarith
  have hσq : 4 * σs ^ 2 - σs - 4 = 0 := by rw [hσs]; nlinarith
  have hσ1 : σs + 1 ≠ 0 := by linarith
  have hsq : |Real.sqrt (φ - 1) - 0.79| < 0.005 := by
    rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]; rw [hφ]; nlinarith
    · rw [sub_lt_comm, Real.lt_sqrt (by norm_num)]; rw [hφ]; nlinarith
  have hsq1 : Real.sqrt (φ - 1) < 1 := by
    rw [Real.sqrt_lt' one_pos]; rw [hφ]; nlinarith
  have hΘ : ∀ s₀ : ℝ, 0 ≤ s₀ →
      (fun t => (fun s : ℝ => s + 1)^[t] s₀) =Θ[atTop] (fun t => (t : ℝ)) := by
    intro s₀ hs₀
    have hit : ∀ t : ℕ, (fun s : ℝ => s + 1)^[t] s₀ = s₀ + t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih => rw [Function.iterate_succ_apply', ih]; push_cast; ring
    simp only [hit]
    refine ⟨Asymptotics.IsBigO.of_bound (s₀ + 1) ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      nlinarith
    · filter_upwards with t
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      linarith
  have hspec : spectrum ℂ (toℂ one) = {1} := by
    have : toℂ one = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) 1 := by
      ext i j; fin_cases i; fin_cases j; simp [one, toℂ]
    rw [this, spectrum.scalar_eq]
  have hinv2 : 1 / φ ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [hφ2, div_eq_iff hφ1]
    have : (3 - Real.sqrt 5) / 2 * (φ + 1) = 1 := by
      rw [show φ + 1 = (3 + Real.sqrt 5) / 2 by rw [hφ]; ring]; nlinarith
    linarith
  have hσr : σs / (σs + 1) = (Real.sqrt 65 - 7) / 2 := by
    rw [div_eq_iff hσ1]
    rw [show σs + 1 = (9 + Real.sqrt 65) / 8 by rw [hσs]; ring, hσs]; nlinarith
  refine ⟨⟨1, fun x x' h => by simpa [one] using h 0 one_pos⟩,
    ⟨1, fun x₀ x₁ => ⟨fun _ => x₁ - x₀, by simp [dtState, one]⟩⟩,
    hric, hfix, hroots, hφpos, hψneg, ?_, hARE, huniq,
    by rw [hφ2], by rw [hφ2, hφφ], hinvφ, ?_, ?_, ?_, ?_, ?_, ?_, hspec, hΘ, hconv,
    ?_, ?_, hsq, hsq1, hfib, hTr, ?_, ?_, ?_, ?_, hσpos, hσq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt, hφ]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [hone, transpose_one_one, mul_one_one, mul_one_one, add_one_one, inv_one_one,
      mul_one_one]
    exact one_one_congr (by rw [← hφφ]; ring)
  · rw [hinv2, hinvφ]; ring
  · exact hinv2
  · rw [abs_lt]; constructor <;> linarith
  · rw [hinvφ, hφ]; ring
  · rw [← hφ2, div_self (by positivity)]
  · rw [abs_lt, hφ]; constructor <;> linarith
  · rw [show 1 / φ ^ 4 = (1 / φ ^ 2) ^ 2 by ring_nf, hinv2, abs_lt]
    constructor <;> nlinarith
  · ring_nf
  · intro σ hσ
    have hσ1 : σ + 1 ≠ 0 := by linarith
    rw [hone, kfRic_one_one]
    exact one_one_congr (by field_simp; ring)
  · intro σ
    by_cases hσ : σ + 1 = 0
    · have : σ = -1 := by linarith
      subst this; norm_num
    · constructor
      · intro h; field_simp at h; nlinarith
      · intro h; field_simp; nlinarith
  · rw [abs_lt, hσs]; constructor <;> linarith
  · rw [mul_div_assoc, hσr, abs_lt]; constructor <;> linarith
  · simp only [hone, transpose_one_one, mul_one_one, add_one_one, inv_one_one]
    exact one_one_congr (by field_simp)
  · field_simp; ring
  · rw [show (1 : ℝ) / 2 / (σs + 1) = 1 / 2 - 1 / 2 * (σs / (σs + 1)) by field_simp; ring, hσr,
      abs_lt]
    constructor <;> linarith



/-- `l25:ex:cvsteady` For l25:ex:cv, `W = GGᵀ`, `G = (0, 1)ᵀ`; `(A, G)` is controllable
(`𝒞 = [0, 1; 1, 1]` invertible) and `(A, C)` observable (`𝒪 = [1, 0; 1, 1]` invertible), so
l25:thm:steady applies and `Σ̂ > 0`. With `τ = √((1 + √17)/2) ≈ 1.6005`,
`Σ̂ = [½τ²(1 + τ), ½τ(1 + τ); ½τ(1 + τ), 1 + τ] ≈ [3.3306, 2.0810; 2.0810, 2.6005]` solves the
ARE. The output prediction error variance is `s₁ + 1 = 4.3306`; the gain is
`L = (s₁ + s₂, s₂)ᵀ/(s₁ + 1) ≈ (1.2496, 0.4805)ᵀ`, `A - LC ≈ [-0.2496, 1; -0.4805, 1]`, with
characteristic polynomial `λ² - 0.7504λ + 0.2309` and eigenvalues `0.375 ± 0.300i` of modulus
`0.48`.
DECISION: `𝒞 = [G, AG]` and `𝒪 = [C; CA]` are the approved `ctrbMatrix` / `obsMatrix` (indexed by
`Fin 2 × Fin 1`, so "invertible" is rank `2`); "`Σ̂`" is
the positive semidefinite ARE solution (unique by l25:thm:steady (iii)); approximate coefficients
and eigenvalues are stated through `≈` (`conv-approx`) on the exact `A - LC`: its trace and
determinant, and the real and imaginary parts of its eigenvalues; "the quartic in `s₃`" and the
closing paragraph are not formalized. -/
theorem cvsteady_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let G : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let τ : ℝ := Real.sqrt ((1 + Real.sqrt 17) / 2)
    let Sh : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1 / 2 * τ ^ 2 * (1 + τ), 1 / 2 * τ * (1 + τ); 1 / 2 * τ * (1 + τ), 1 + τ]
    let L := A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹
    G * Gᵀ = !![0, 0; 0, 1] ∧
    ctrbMatrix A G = Matrix.of (fun i p => !![(0 : ℝ), 1; 1, 1] i p.1) ∧
    (ctrbMatrix A G).rank = 2 ∧ (∃ N, ControllableIn A G N) ∧
    obsMatrix A C = Matrix.of (fun q j => !![(1 : ℝ), 0; 1, 1] q.1 j) ∧
    (obsMatrix A C).rank = 2 ∧ (∃ N, ObservableIn A C N) ∧
    IsDetectableDT A C ∧ IsStabilizableDT A G ∧
    |τ - 1.6005| < 0.00005 ∧
    IsFilterARESolution A C (G * Gᵀ) V Sh ∧ Sh.PosDef ∧
    |Sh 0 0 - 3.3306| < 0.00005 ∧ |Sh 0 1 - 2.0810| < 0.00005 ∧ |Sh 1 1 - 2.6005| < 0.00005 ∧
    (C * Sh * Cᵀ + V) 0 0 = Sh 0 0 + 1 ∧ |Sh 0 0 + 1 - 4.3306| < 0.00005 ∧
    L = (1 / (Sh 0 0 + 1)) • !![Sh 0 0 + Sh 0 1; Sh 0 1] ∧
    |L 0 0 - 1.2496| < 0.00005 ∧ |L 1 0 - 0.4805| < 0.00005 ∧
    |(A - L * C) 0 0 - (-0.2496)| < 0.00005 ∧ (A - L * C) 0 1 = 1 ∧
    |(A - L * C) 1 0 - (-0.4805)| < 0.00005 ∧ (A - L * C) 1 1 = 1 ∧
    |(A - L * C).trace - 0.7504| < 0.00005 ∧ |(A - L * C).det - 0.2309| < 0.00005 ∧
    (∀ μ ∈ spectrum ℂ (toℂ (A - L * C)),
      |μ.re - 0.375| < 0.0005 ∧ |(|μ.im|) - 0.300| < 0.0005 ∧ |‖μ‖ - 0.48| < 0.005) ∧
    (spectrum ℂ (toℂ (A - L * C))).ncard = 2 := by
  intro A C G V τ Sh L
  have h17lo : (4.1231056 : ℝ) < Real.sqrt 17 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h17hi : Real.sqrt 17 < 4.1231057 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hτlo : (1.6004851 : ℝ) < τ := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hτhi : τ < 1.6004852 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hτ4 : τ ^ 4 = τ ^ 2 + 4 := by
    have hp : (0 : ℝ) ≤ (1 + Real.sqrt 17) / 2 := by positivity
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hp]
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
    nlinarith
  have hτ2lo : (1.6004851 : ℝ) ^ 2 < τ ^ 2 := by nlinarith
  have hτ2hi : τ ^ 2 < (1.6004852 : ℝ) ^ 2 := by nlinarith
  have hτ3lo : (1.6004851 : ℝ) ^ 3 < τ ^ 3 := by nlinarith
  have hτ3hi : τ ^ 3 < (1.6004852 : ℝ) ^ 3 := by nlinarith
  clear_value τ
  obtain ⟨s₁, hs₁⟩ : ∃ s : ℝ, s = 1 / 2 * τ ^ 2 * (1 + τ) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s : ℝ, s = 1 / 2 * τ * (1 + τ) := ⟨_, rfl⟩
  have hSh : Sh = !![s₁, s₂; s₂, 1 + τ] := by rw [hs₁, hs₂]
  have hs₁b : (3.330639 : ℝ) < s₁ ∧ s₁ < 3.330641 := by
    rw [hs₁]; constructor <;> linarith only [hτlo, hτhi, hτ2lo, hτ2hi, hτ3lo, hτ3hi]
  have hs₂b : (2.081018 : ℝ) < s₂ ∧ s₂ < 2.081020 := by
    rw [hs₂]; constructor <;> linarith only [hτlo, hτhi, hτ2lo, hτ2hi]
  have hpos : 0 < s₁ + 1 := by linarith only [hs₁b.1]
  have hCS : C * Sh * Cᵀ + V = !![s₁ + 1] := by
    rw [hSh]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, C,
      V]
    simp
  have hL : L = !![(s₁ + s₂) / (s₁ + 1); s₂ / (s₁ + 1)] := by
    change A * Sh * Cᵀ * (C * Sh * Cᵀ + V)⁻¹ = _
    rw [hCS, inv_one_one, hSh]
    ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.transpose_apply, A,
      C] <;> simp <;> ring
  have hALC : A - L * C = !![1 - (s₁ + s₂) / (s₁ + 1), 1; -(s₂ / (s₁ + 1)), 1] := by
    rw [hL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C]
  have hctrb : ctrbMatrix A G = Matrix.of (fun i p => !![(0 : ℝ), 1; 1, 1] i p.1) := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      norm_num [ctrbMatrix, A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hobs : obsMatrix A C = Matrix.of (fun q j => !![(1 : ℝ), 0; 1, 1] q.1 j) := by
    ext ⟨k, i⟩ j
    fin_cases i
    fin_cases k <;> fin_cases j <;> norm_num [obsMatrix, A, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hrc : (ctrbMatrix A G).rank = 2 := by
    rw [rank_eq_iff_vecMul]
    intro η hη
    have h0 := congrFun hη (0, 0)
    have h1 := congrFun hη (1, 0)
    simp [hctrb, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hro : (obsMatrix A C).rank = 2 := by
    rw [rank_eq_iff_mulVec]
    intro x hx
    have h0 := congrFun hx (0, 0)
    have h1 := congrFun hx (1, 0)
    simp [hobs, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  have hPD : Sh.PosDef := by
    rw [hSh]
    refine posDef_fin_two_of _ _ _ (by linarith only [hs₁b.1]) ?_
    nlinarith only [hs₁b.1, hs₁b.2, hs₂b.1, hs₂b.2, hτlo, hτhi]
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = (s₁ + s₂) / (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = s₂ / (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = 1 / (s₁ + 1) := ⟨_, rfl⟩
  have hq : (1.24961 : ℝ) < q ∧ q < 1.24963 := by
    rw [hqd]; constructor
    · rw [lt_div_iff₀ hpos]; linarith only [hs₁b.1, hs₁b.2, hs₂b.1, hs₂b.2]
    · rw [div_lt_iff₀ hpos]; linarith only [hs₁b.1, hs₁b.2, hs₂b.1, hs₂b.2]
  have hr : (0.48052 : ℝ) < r ∧ r < 0.48055 := by
    rw [hrd]; constructor
    · rw [lt_div_iff₀ hpos]; linarith only [hs₁b.1, hs₁b.2, hs₂b.1, hs₂b.2]
    · rw [div_lt_iff₀ hpos]; linarith only [hs₁b.1, hs₁b.2, hs₂b.1, hs₂b.2]
  have hD : (0.23090 : ℝ) < D ∧ D < 0.23092 := by
    rw [hDd]; constructor
    · rw [lt_div_iff₀ hpos]; linarith only [hs₁b.1, hs₁b.2]
    · rw [div_lt_iff₀ hpos]; linarith only [hs₁b.1, hs₁b.2]
  have hdetD : (1 - q) * 1 - 1 * -r = D := by
    rw [hqd, hrd, hDd]; field_simp; ring
  have h00 : (A - L * C) 0 0 = 1 - q := by rw [hALC, hqd]; rfl
  have h01 : (A - L * C) 0 1 = 1 := by rw [hALC]; rfl
  have h10 : (A - L * C) 1 0 = -r := by rw [hALC, hrd]; rfl
  have h11 : (A - L * C) 1 1 = 1 := by rw [hALC]; rfl
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (2 - q) / 2 := ⟨_, rfl⟩
  have hαb : (0.375185 : ℝ) < α ∧ α < 0.375195 := by
    rw [hα]; constructor <;> linarith only [hq.1, hq.2]
  obtain ⟨γ, hγd⟩ : ∃ γ : ℝ, γ = D - α ^ 2 := ⟨_, rfl⟩
  have hγb : (0.0901 : ℝ) < γ ∧ γ < 0.0902 := by
    rw [hγd]; constructor <;> nlinarith only [hD.1, hD.2, hαb.1, hαb.2]
  have hγ : 0 < γ := by linarith only [hγb.1]
  have hsγ : (0.2995 : ℝ) < Real.sqrt γ ∧ Real.sqrt γ < 0.3005 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; linarith only [hγb.1]
    · rw [Real.sqrt_lt' (by norm_num)]; linarith only [hγb.2]
  have hsD : (0.475 : ℝ) < Real.sqrt (α ^ 2 + γ) ∧ Real.sqrt (α ^ 2 + γ) < 0.485 := by
    rw [show α ^ 2 + γ = D by rw [hγd]; ring]
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; linarith only [hD.1]
    · rw [Real.sqrt_lt' (by norm_num)]; linarith only [hD.2]
  have hspec := spectrum_conj_pair (A - L * C) α γ 1 one_ne_zero hγ.le
    (by rw [h00, h11, hα]; ring) (by rw [h00, h11, h01, h10, hdetD, hγd]; ring)
  have hre1 : (((α : ℂ) + Complex.I * (Real.sqrt γ : ℝ)) / ((1 : ℝ) : ℂ)).re = α := by
    simp
  have hre2 : (((α : ℂ) - Complex.I * (Real.sqrt γ : ℝ)) / ((1 : ℝ) : ℂ)).re = α := by
    simp
  have him1 : (((α : ℂ) + Complex.I * (Real.sqrt γ : ℝ)) / ((1 : ℝ) : ℂ)).im =
      Real.sqrt γ := by
    simp
  have him2 : (((α : ℂ) - Complex.I * (Real.sqrt γ : ℝ)) / ((1 : ℝ) : ℂ)).im =
      -Real.sqrt γ := by
    simp
  have hSh00 : Sh 0 0 = s₁ := by rw [hSh]; rfl
  have hSh01 : Sh 0 1 = s₂ := by rw [hSh]; rfl
  refine ⟨?_, hctrb, hrc, ?_, hobs, hro, ?_, cv_isDetectableDT, cv_isStabilizableDT, ?_, ?_, hPD,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one, G] <;> simp
  · exact ⟨2, (dt_reachable_iff_rank_ctrb A G).2 hrc⟩
  · refine ⟨2, fun x x' h => ?_⟩
    have h0 := congrFun (h 0 (by norm_num)) 0
    have h1 := congrFun (h 1 (by norm_num)) 0
    simp [A, C, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith
  · rw [abs_lt]; constructor <;> linarith only [hτlo, hτhi]
  · refine ⟨hPD.posSemidef, ?_⟩
    have hs22 : s₁ + 1 = s₂ ^ 2 := by
      rw [hs₁, hs₂]; linear_combination (-1 / 4 : ℝ) * hτ4
    have hτ0 : τ ≠ 0 := by intro h; linarith only [h, hτlo]
    have hτ1 : 1 + τ ≠ 0 := by intro h; linarith only [h, hτlo]
    unfold kfRic
    rw [hCS, hs22, inv_one_one, hSh, hs₁, hs₂]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Matrix.transpose_apply, A, C, G] <;> simp <;> field_simp <;> ring
  · rw [hSh00, abs_lt]; constructor <;> linarith only [hs₁b.1, hs₁b.2]
  · rw [hSh01, abs_lt]; constructor <;> linarith only [hs₂b.1, hs₂b.2]
  · rw [show Sh 1 1 = 1 + τ by rw [hSh]; rfl, abs_lt]
    constructor <;> linarith only [hτlo, hτhi]
  · rw [hCS, hSh00]; rfl
  · rw [hSh00, abs_lt]; constructor <;> linarith only [hs₁b.1, hs₁b.2]
  · rw [hL, hSh00, hSh01]
    ext i j; fin_cases i <;> fin_cases j <;> simp [div_eq_inv_mul]
  · rw [show L 0 0 = q by rw [hL, hqd]; rfl, abs_lt]
    constructor <;> linarith only [hq.1, hq.2]
  · rw [show L 1 0 = r by rw [hL, hrd]; rfl, abs_lt]
    constructor <;> linarith only [hr.1, hr.2]
  · rw [h00, abs_lt]; constructor <;> linarith only [hq.1, hq.2]
  · exact h01
  · rw [h10, abs_lt]; constructor <;> linarith only [hr.1, hr.2]
  · exact h11
  · rw [Matrix.trace_fin_two, h00, h11, abs_lt]
    constructor <;> linarith only [hq.1, hq.2]
  · rw [Matrix.det_fin_two, h00, h11, h01, h10, hdetD, abs_lt]
    constructor <;> linarith only [hD.1, hD.2]
  · intro μ hμ
    rw [hspec] at hμ
    obtain ⟨n1, n2⟩ := norm_conj_pair α γ 1 hγ.le
    have hs0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    rcases hμ with rfl | hμ
    · rw [hre1, him1, n1, abs_one, div_one, abs_of_nonneg hs0, abs_lt, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        linarith only [hαb.1, hαb.2, hsγ.1, hsγ.2, hsD.1, hsD.2]
    · rw [Set.mem_singleton_iff.1 hμ, hre2, him2, n2, abs_one, div_one, abs_neg,
        abs_of_nonneg hs0, abs_lt, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        linarith only [hαb.1, hαb.2, hsγ.1, hsγ.2, hsD.1, hsD.2]
  · rw [hspec]
    refine Set.ncard_pair fun h => ?_
    have := congrArg Complex.im h
    rw [him1, him2] at this
    linarith only [this, hsγ.1]

end LinearSystemsBook.Ch25

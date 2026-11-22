/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.JordanForm
import LinearSystems.Foundations.Integrals
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.CanonicalForms

/-!
  Linear Systems Theory: From Linear Algebra to the Kalman Filter
  Chapter 13 — Controllability

  Every result from the book carries its book label; helper lemmas are marked
  "Helper" and carry none. Every result is proved.

  Naming: each declaration carries the book label it formalizes, so a reader of
  the printed book can find it.

  Design decisions flagged for the author's review are marked `DECISION`.
-/

open Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace LinearSystemsBook.Ch13

open LinearSystems

variable {n m : ℕ}

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

-- The matrix exponential needs a normed-ring structure on matrices; Mathlib
-- leaves the choice of norm to the user. Any choice gives the same `exp`.
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ## Inputs and controllability -/

/-! ## The controllability Gramian -/

/-- prose after `l13:def:gramian` (no label) — the Gramian is symmetric positive semidefinite. -/
theorem gramian_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) : (gramian A B T).PosSemidef :=
  LinearSystems.gramian_posSemidef A B hT

/-- `l13:thm:gramian` — controllable on `[0,T]` iff `W_c(0,T)` is invertible
(equivalently positive definite). -/
theorem controllableOn_iff_gramian_posDef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ (gramian A B T).PosDef :=
  LinearSystems.controllableOn_iff_gramian_posDef A B hT

/-! ## Minimum energy -/

/-- `l13:thm:minenergy` — with `z = x(T) − e^{AT}x(0)`: `uStar` is admissible, steers
`x₀` to `x₁`, has energy `zᵀ W_c⁻¹ z`, and every other admissible input that
steers `x₀` to `x₁` uses at least as much energy. -/
theorem minEnergy (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T) (x₀ x₁ : Fin n → ℝ) :
    let z := x₁ - expm A T *ᵥ x₀
    let uStar := minEnergyInput A B T z
    Admissible T uStar ∧ finalState A B T x₀ uStar = x₁ ∧
      energy T uStar = z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ∧
      ∀ u, Admissible T u → finalState A B T x₀ u = x₁ → energy T uStar ≤ energy T u :=
  LinearSystems.minEnergy A B hT hc x₀ x₁

/-- `l13:thm:minenergy` (part: the least-energy input is unique) — under the
hypotheses of `minEnergy`, every
admissible input that steers `x₀` to `x₁` with the same energy as `uStar` equals `uStar`
almost everywhere on `(0,T]`. -/
theorem minEnergy_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T) (x₀ x₁ : Fin n → ℝ) :
    let z := x₁ - expm A T *ᵥ x₀
    let uStar := minEnergyInput A B T z
    ∀ u, Admissible T u → finalState A B T x₀ u = x₁ → energy T u = energy T uStar →
      u =ᵐ[volume.restrict (Set.Ioc 0 T)] uStar :=
  LinearSystems.minEnergy_unique A B hT hc x₀ x₁

/-- Helper for `cart_gramian`: for the cart, `e^{At} = [1 t; 0 1]`. -/
lemma expm_cart (t : ℝ) : expm !![(0 : ℝ), 1; 0, 0] t = !![1, t; 0, 1] := by
  have hA2 : (!![(0 : ℝ), 1; 0, 0]) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : ∀ k ∉ Finset.range 2,
      ((k.factorial : ℝ)⁻¹) • (t • !![(0 : ℝ), 1; 0, 0]) ^ k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [smul_pow, pow_add (!![(0 : ℝ), 1; 0, 0]) 2 j, hA2, zero_mul, smul_zero, smul_zero]
  unfold expm
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum hzero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ]

/-- `l13:ex:cartgramian` — the cart `A = [0 1; 0 0]`, `B = (0,1)`:
`W_c(0,T) = [T³/3  T²/2; T²/2  T]`. -/
theorem cart_gramian (T : ℝ) :
    gramian !![0, 1; 0, 0] !![0; 1] T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := by
  have hint : ∀ t : ℝ, expm !![(0 : ℝ), 1; 0, 0] t * !![(0 : ℝ); 1] * (!![(0 : ℝ); 1])ᵀ *
      (expm !![(0 : ℝ), 1; 0, 0] t)ᵀ = !![t ^ 2, t; t, 1] := by
    intro t
    rw [expm_cart]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramian, hint, integral_pow]
  ring

/-! ## The Kalman rank condition -/

/-- `l13:thm:kalman` (part: the rank condition) — controllable on `[0,T]` iff `rank 𝒞(A,B) = n`. -/
theorem controllableOn_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ (ctrbMatrix A B).rank = n :=
  LinearSystems.controllableOn_iff_rank_ctrb A B hT

/-- `l13:thm:kalman` (part: for some and hence every T) — controllability does not depend on `T`. -/
theorem controllableOn_iff_of_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ControllableOn A B T ↔ ControllableOn A B T' :=
  LinearSystems.controllableOn_iff_of_pos A B hT hT'

/-- `l13:cor:reachable` — `ℛ(W_c(0,T)) = ℛ(𝒞)` for every `T > 0`. -/
theorem range_gramian_eq_range_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    LinearMap.range (gramian A B T).mulVecLin = LinearMap.range (ctrbMatrix A B).mulVecLin :=
  LinearSystems.range_gramian_eq_range_ctrb A B hT

/-- `l13:pro:invariance` (part: 𝒞(P⁻¹AP, P⁻¹B) = P⁻¹𝒞(A,B)) — `𝒞(P⁻¹AP, P⁻¹B) = P⁻¹ 𝒞(A,B)`. -/
theorem ctrbMatrix_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    ctrbMatrix (P⁻¹ * A * P) (P⁻¹ * B) = P⁻¹ * ctrbMatrix A B :=
  LinearSystems.ctrbMatrix_similarity A B P hP

/-! ## Eigenvector and rank tests (PBH) -/

/-- `l13:thm:pbheig` — NOT controllable iff some nonzero left
eigenvector `η` of `A` (over `ℂ`) satisfies `ηᵀB = 0`. -/
theorem not_controllableOn_iff_exists_left_eigvec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* toℂ A = μ • η ∧ η ᵥ* toℂ B = 0 :=
  LinearSystems.not_controllableOn_iff_exists_left_eigvec A B hT

/-- `l13:thm:pbhrank` — controllable iff `rank [λI − A, B] = n` for every
eigenvalue `λ` of `A`. -/
theorem controllableOn_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ μ ∈ spectrum ℂ (toℂ A),
        (Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n :=
  LinearSystems.controllableOn_iff_pbh_rank A B hT

/-! ## The infinite-horizon Gramian -/

/-- `l13:thm:infinite` — if `A` is Hurwitz, `W_{c,∞}` exists (the integrals
converge), is the unique solution of `AW + WAᵀ = −BBᵀ`, and is positive definite
iff the system is controllable. -/
theorem gramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => (expm A t * B * Bᵀ * (expm A t)ᵀ) i j) (Set.Ioi 0)) ∧
    A * gramianInf A B + gramianInf A B * Aᵀ = -(B * Bᵀ) ∧
    (∀ W, A * W + W * Aᵀ = -(B * Bᵀ) → W = gramianInf A B) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T) :=
  LinearSystems.gramianInf_spec A B hA

/-! ## Discrete time -/

/-- `l13:thm:dt` (part: controllable in N steps iff rank 𝒞_N = n) — every state
is reachable from every state in `N`
steps iff `rank 𝒞_N = n`. -/
theorem dt_reachable_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (N : ℕ) :
    (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrixN A B N).rank = n :=
  LinearSystems.dt_reachable_iff A B N

/-- `l13:thm:dt` (part: rank 𝒞 = n, and then n steps suffice) — if every state
is reachable in some number of steps,
then `n` steps suffice, and this happens iff `rank 𝒞(A,B) = n`. -/
theorem dt_reachable_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∃ N, ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrix A B).rank = n) ∧
      ((ctrbMatrix A B).rank = n → ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n = x₁) :=
  LinearSystems.dt_reachable_iff_rank_ctrb A B

/-- `l13:ex:nilpotent` — "to zero" is not "from zero" in discrete time:
`A = [0 1; 0 0]`, `B = 0` drives every state to `0` in two steps but reaches
no nonzero state. -/
theorem nilpotent_example :
    (∀ x₀ u, dtState !![(0 : ℝ), 1; 0, 0] (0 : Matrix (Fin 2) (Fin 1) ℝ) x₀ u 2 = 0) ∧
    ∀ u N, dtState !![(0 : ℝ), 1; 0, 0] (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 u N = 0 := by
  refine ⟨fun x₀ u => ?_, fun u N => ?_⟩
  · ext i
    fin_cases i <;> simp [dtState, dotProduct, Fin.sum_univ_two]
  · induction N with
    | zero => rfl
    | succ N ih => simp [dtState, ih]

/-!
## Chapter 13 (second part) — Controllability: approved statements, proved

Together with the first part of this file, they give
every mathematical assertion inside a labeled result of Ch. 13 a Lean statement.
The four time-varying items `l13:def:ltv`, `l13:thm:ltv`, `l13:ex:ltvrescue`,
`l13:ex:ltvinterval`, deferred until the state-transition matrix of Ch. 8 existed, are at the end of
this file.

Every declaration here is proved (no `sorry`). Every declaration carries its book label, a part
note where one result maps to several declarations, and its DECISIONs.

Contents:
* 14 coverage addenda to the statements of the first part;
* 33 statements: the remaining labeled results, plus further assertions inside results the first
  part covers;
* the definitions these use (`reachOp`, `reachAdj`, `ReachableIn`, `ControllableIn`,
  `ControllableToOriginIn`, `ccfA`, `ccfB`, `IsJordanForm`, `jordanLastRows`).
-/

open Filter Topology

/-! ## Definitions (dictionary entries approved with these statements) -/

/-! ## Helpers for the proofs: the reachability operator and the Gramian -/

/-- Helper: a matrix with two rows, a nonzero column combination and a nonzero left null
vector has rank one. -/
lemma rank_eq_one_of_two_rows {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2) ι K) (v : ι → K) (hv : M *ᵥ v ≠ 0) (η : Fin 2 → K) (hη : η ≠ 0)
    (h : η ᵥ* M = 0) : M.rank = 1 := by
  have h2 : M.rank ≤ 2 := M.rank_le_card_height.trans (Fintype.card_fin 2).le
  have hne2 : M.rank ≠ 2 := fun h' => hη ((rank_eq_iff_vecMul M).mp h' η h)
  have hne0 : M.rank ≠ 0 := by
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
    have : M *ᵥ v ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact hv this
  omega

/-- Helper: for `T > 0` the set reachable from the origin is `𝓡(𝒞)`. -/
lemma reachableSet_eq_range_ctrb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
      (LinearMap.range (ctrbMatrix A B).mulVecLin : Set (Fin n → ℝ)) := by
  have h1 : {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
      {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} := by
    ext x; simp [finalState_eq_reachOp]
  rw [h1, reachOp_image_eq A B hT, range_gramian_eq_range_ctrb A B hT]

/-- Helper: `μ ∈ σ(M)` for a `2 × 2` matrix iff `det(μI - M) = 0`, written out. -/
lemma mem_spectrum_fin_two {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    μ ∈ spectrum K M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_two]
  simp

/-- Helper: `e^{diag(d) t} = diag(e^{d_i t})`. -/
lemma expm_diagonal (d : Fin n → ℝ) (t : ℝ) :
    expm (Matrix.diagonal d) t = Matrix.diagonal fun i => Real.exp (t * d i) := by
  unfold expm
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i
  simp [Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul]

/-- Helper: the inverse of the cart Gramian, `T > 0`. -/
lemma cart_gramian_inv {T : ℝ} (hT : 0 < T) :
    (gramian !![0, 1; 0, 0] !![0; 1] T)⁻¹ = !![12 / T ^ 3, -6 / T ^ 2; -6 / T ^ 2, 4 / T] := by
  rw [cart_gramian]
  apply Matrix.inv_eq_right_inv
  have hT0 : T ≠ 0 := hT.ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Helper: the cart Gramian is invertible for `T > 0`. -/
lemma cart_gramian_isUnit {T : ℝ} (hT : 0 < T) :
    IsUnit (gramian !![0, 1; 0, 0] !![0; 1] T).det := by
  rw [cart_gramian, det_fin_two_of, isUnit_iff_ne_zero]
  have : 0 < T ^ 4 := by positivity
  nlinarith

/-- Helper: the cart's minimum-energy input to `z`, `T > 0`. -/
lemma cart_minEnergyInput {T : ℝ} (hT : 0 < T) (z : Fin 2 → ℝ) (t : ℝ) :
    minEnergyInput !![0, 1; 0, 0] !![0; 1] T z t 0 =
      (T - t) * (12 / T ^ 3 * z 0 - 6 / T ^ 2 * z 1) + (-6 / T ^ 2 * z 0 + 4 / T * z 1) := by
  rw [minEnergyInput, cart_gramian_inv hT, expm_cart]
  simp [mulVec, dotProduct, Fin.sum_univ_two, -mul_eq_mul_left_iff]
  ring

/-- Helper: `∫₀ᵀ (c₀ + c₁t + c₂t²) dt = c₀T + c₁T²/2 + c₂T³/3`. -/
lemma integral_quadratic (c₀ c₁ c₂ T : ℝ) :
    ∫ t in (0)..T, (c₀ + c₁ * t + c₂ * t ^ 2) = c₀ * T + c₁ * T ^ 2 / 2 + c₂ * T ^ 3 / 3 := by
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, intervalIntegral.integral_const]
  simp
  ring

/-- Helper: `∫₀ᵀ e^{-kt} dt = (1 - e^{-kT})/k` for `k ≠ 0`. -/
lemma integral_exp_neg_mul {k : ℝ} (hk : k ≠ 0) (T : ℝ) :
    ∫ t in (0)..T, Real.exp (-k * t) = (1 - Real.exp (-k * T)) / k := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun y => Real.exp (-k * y) / (-k)) (Real.exp (-k * t)) t := by
    intro t _
    have h := (((hasDerivAt_id' t).const_mul (-k)).exp).div_const (-k)
    exact h.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring_nf
  simp
  ring

/-- Helper: `(1 - e^{-kT})/k → 1/k` as `T → ∞`, for `k > 0`. -/
lemma tendsto_one_sub_exp_div {k : ℝ} (hk : 0 < k) :
    Tendsto (fun T => (1 - Real.exp (-k * T)) / k) atTop (𝓝 (1 / k)) := by
  have h : Tendsto (fun T => Real.exp (-k * T)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
    refine this.congr fun T => ?_
    simp [Function.comp, neg_mul]
  simpa using (h.const_sub 1).div_const k

/-- Helper: `|c / Tᵏ| → ∞` as `T → 0⁺`, for `c ≠ 0` and `k ≠ 0`. -/
lemma tendsto_abs_div_pow_nhdsGT {c : ℝ} (hc : c ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun T : ℝ => |c / T ^ k|) (𝓝[>] 0) atTop := by
  have h := ((tendsto_pow_atTop hk).comp tendsto_inv_nhdsGT_zero).const_mul_atTop
    (abs_pos.mpr hc)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  simp [abs_of_pos (pow_pos hT k), div_eq_mul_inv, inv_pow]

/-- Helper: `|√x - c| < ε` from `(c - ε)² < x < (c + ε)²`, `ε > 0`, `c - ε ≥ 0`. -/
lemma abs_sqrt_sub_lt {x c ε : ℝ} (hε : 0 < ε) (hc : 0 ≤ c - ε) (h1 : (c - ε) ^ 2 < x)
    (h2 : x < (c + ε) ^ 2) : |Real.sqrt x - c| < ε := by
  have hlo : c - ε < Real.sqrt x := (Real.lt_sqrt hc).mpr h1
  have hhi : Real.sqrt x < c + ε := (Real.sqrt_lt' (by linarith)).mpr h2
  rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Helper: `|a/√s - c| < ε` from `(c - ε)² s < a² < (c + ε)² s`, `a, s, ε > 0`,
`c - ε ≥ 0`. -/
lemma abs_div_sqrt_sub_lt {a s c ε : ℝ} (ha : 0 < a) (hs : 0 < s) (hε : 0 < ε)
    (hc : 0 ≤ c - ε)
    (h1 : (c - ε) ^ 2 * s < a ^ 2) (h2 : a ^ 2 < (c + ε) ^ 2 * s) :
    |a / Real.sqrt s - c| < ε := by
  have h : a / Real.sqrt s = Real.sqrt (a ^ 2 / s) := by
    rw [Real.sqrt_div' _ hs.le, Real.sqrt_sq ha.le]
  rw [h]
  exact abs_sqrt_sub_lt hε hc ((lt_div_iff₀ hs).mpr h1) ((div_lt_iff₀ hs).mpr h2)

/-- Helper: `∑_{k<N} (a + b k + c k²)` in closed form. -/
lemma sum_range_quad (N : ℕ) (a b c : ℝ) :
    ∑ k ∈ Finset.range N, (a + b * k + c * (k : ℝ) ^ 2) =
      a * N + b * (N * (N - 1) / 2) + c * ((N - 1) * N * (2 * N - 1) / 6) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Helper: the state of the zero-order-hold cart `A_h = [1, h; 0, 1]`, `B_h = (h²/2, h)ᵀ`
after `N` steps from rest. -/
lemma zoh_state (h : ℝ) (u : ℕ → Fin 1 → ℝ) (N : ℕ) :
    dtState !![1, h; 0, 1] !![h ^ 2 / 2; h] 0 u N =
      ![h ^ 2 * ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * u k 0,
        h * ∑ k ∈ Finset.range N, u k 0] := by
  induction N with
  | zero => ext i; fin_cases i <;> simp [dtState]
  | succ N ih =>
    have hs : ∑ k ∈ Finset.range N, ((N : ℝ) + 1 - k - 1 / 2) * u k 0 =
        ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * u k 0 + ∑ k ∈ Finset.range N, u k 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [dtState, ih, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, hs]
    ext i; fin_cases i <;> simp [dotProduct] <;> ring

/-- Helper: the least energy of the zero-order-hold cart from rest to `(1, 0)ᵀ` in
`N ≥ 2` steps is `12/(h⁴N(N² - 1))`. -/
lemma zoh_minEnergy {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N) :
    sInf ((fun u : ℕ → Fin 1 → ℝ => ∑ k ∈ Finset.range N, u k ⬝ᵥ u k) ''
      {u | dtState !![1, h; 0, 1] !![h ^ 2 / 2; h] 0 u N = ![1, 0]}) =
      12 / (h ^ 4 * N * ((N : ℝ) ^ 2 - 1)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set D : ℝ := N * ((N : ℝ) ^ 2 - 1) / 12 with hD_def
  have hD : 0 < D := by
    have : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  set α : ℝ := 1 / (h ^ 2 * D) with hα
  have hE : ∀ (u : ℕ → Fin 1 → ℝ) (k : ℕ), u k ⬝ᵥ u k = u k 0 ^ 2 := by
    intro u k; simp [dotProduct, sq]
  have hc0 : ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) = 0 := by
    rw [show ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) =
      ∑ k ∈ Finset.range N, (((N : ℝ) / 2 - 1 / 2) + (-1) * k + 0 * (k : ℝ) ^ 2) from
      Finset.sum_congr rfl fun k _ => by ring, sum_range_quad]
    ring
  have hcw : ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * ((N : ℝ) / 2 - k - 1 / 2) = D := by
    rw [show ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * ((N : ℝ) / 2 - k - 1 / 2) =
      ∑ k ∈ Finset.range N, (((N : ℝ) - 1 / 2) * ((N : ℝ) / 2 - 1 / 2) +
        (-(3 * (N : ℝ) / 2 - 1)) * k + 1 * (k : ℝ) ^ 2) from
      Finset.sum_congr rfl fun k _ => by ring, sum_range_quad]
    rw [hD_def]; ring
  have hcc : ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) ^ 2 = D := by
    rw [show ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) ^ 2 =
      ∑ k ∈ Finset.range N, (((N : ℝ) / 2 - 1 / 2) ^ 2 + (-(N : ℝ) + 1) * k +
        1 * (k : ℝ) ^ 2) from Finset.sum_congr rfl fun k _ => by ring, sum_range_quad]
    rw [hD_def]; ring
  have hval : 12 / (h ^ 4 * N * ((N : ℝ) ^ 2 - 1)) = α ^ 2 * D := by
    rw [hα, hD_def]; field_simp
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun k => ![α * ((N : ℝ) / 2 - k - 1 / 2)], ?_, ?_⟩
    · change dtState _ _ 0 _ N = _
      rw [zoh_state]
      simp only [cons_val_zero]
      have h1 : ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * (α * ((N : ℝ) / 2 - k - 1 / 2)) =
          α * D := by
        rw [← hcw, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have h2 : ∑ k ∈ Finset.range N, α * ((N : ℝ) / 2 - k - 1 / 2) = 0 := by
        rw [← Finset.mul_sum, hc0, mul_zero]
      rw [h1, h2, hα]
      ext i; fin_cases i <;> simp
      field_simp
    · simp only [dotProduct, Fin.sum_univ_one, cons_val_zero]
      rw [hval, ← hcc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
  · rintro _ ⟨u, hu, rfl⟩
    simp only [Set.mem_ofPred_eq, zoh_state] at hu
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at e0 e1
    have hS0 : ∑ k ∈ Finset.range N, u k 0 = 0 := by
      rcases mul_eq_zero.mp e1 with h' | h'
      · exact absurd h' hh.ne'
      · exact h'
    have hcu : ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) * u k 0 =
        ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * u k 0 -
          (N : ℝ) / 2 * ∑ k ∈ Finset.range N, u k 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hexp : ∑ k ∈ Finset.range N, (u k 0 - α * ((N : ℝ) / 2 - k - 1 / 2)) ^ 2 =
        ∑ k ∈ Finset.range N, u k 0 ^ 2 -
          2 * α * ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) * u k 0 +
          α ^ 2 * ∑ k ∈ Finset.range N, ((N : ℝ) / 2 - k - 1 / 2) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, (u k 0 - α * ((N : ℝ) / 2 - k - 1 / 2)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hexp, hcu, hS0, hcc] at hnn
    have hS1 : ∑ k ∈ Finset.range N, ((N : ℝ) - k - 1 / 2) * u k 0 = α * D := by
      have hαD : α * D = 1 / h ^ 2 := by rw [hα]; field_simp
      rw [hαD, eq_div_iff (by positivity)]
      linear_combination e0
    rw [hS1] at hnn
    simp only [hE, hval]
    nlinarith

/-! ## Coverage addenda to the proved statements -/

/-! ### Coverage addenda:  -/

/-- `l13:thm:infinite` (part: symmetric positive semidefinite) — coverage addendum. Omitted
clause, verbatim: "[the limit] is symmetric positive semidefinite".
DECISION: Mathlib's `PosSemidef` includes symmetry (`IsHermitian` over `ℝ`). -/
theorem gramianInf_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    (gramianInf A B).PosSemidef :=
  LinearSystems.gramianInf_posSemidef A B hA

/-- `l13:thm:infinite` (part: the Loewner bound) — coverage addendum. Omitted clause,
verbatim: "Moreover $W_c(0, T) \le W_{c,\infty}$ for every $T$".
DECISION: `≤` is the Loewner order, `(Q - P).PosSemidef` (dictionary entry `loewner`).
DECISION: stronger than the book: stated for every real `T`,
not only the standing `T > 0`; for `T < 0` the oriented integral `W_c(0, T)` is negative
semidefinite, so the claim still holds. -/
theorem gramian_le_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) (T : ℝ) :
    (gramianInf A B - gramian A B T).PosSemidef :=
  LinearSystems.gramian_le_gramianInf A B hA T

/-- `l13:thm:dt` (part: nondecreasing in N) — coverage addendum.
Clause, verbatim: "The reachable subspace $\RR(\CC_N)$ is nondecreasing in $N$". -/
theorem range_ctrbMatrixN_mono (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (N N' : ℕ) (hN : N ≤ N') :
    LinearMap.range (ctrbMatrixN A B N).mulVecLin ≤
      LinearMap.range (ctrbMatrixN A B N').mulVecLin :=
  LinearSystems.range_ctrbMatrixN_mono A B N N' hN

/-! ### `l13:pro:invariance` (approved: `ctrbMatrix_similarity`, the first identity) -/

/-- `l13:pro:invariance` (part: Ŵ_c(0,T) = P⁻¹W_c(0,T)P⁻ᵀ) — coverage addendum.
Proposition, verbatim: "Let $P \in \R^{n\times n}$ be invertible and $x = Pz$, so that the
system in the $z$ coordinates is $\dot z = \hat Az + \hat Bu$ with $\hat A = P^{-1}AP$,
$\hat B = P^{-1}B$ [...]. Then $\CC(\hat A, \hat B) = P^{-1}\CC(A, B), \qquad
\hat W_c(0, T) = P^{-1}W_c(0, T)P^{-\T}$, so $(\hat A, \hat B)$ is controllable if and only if
$(A, B)$ is, and the reachable subspaces correspond, $\RR(\hat\CC) = P^{-1}\RR(\CC)$."
The approved `ctrbMatrix_similarity` covers only the first identity.
DECISION: stated for every real `T` (the identity holds for every `T`),
not only the standing horizon `0 < T`. -/
theorem gramian_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) :
    gramian (P⁻¹ * A * P) (P⁻¹ * B) T = P⁻¹ * gramian A B T * (P⁻¹)ᵀ :=
  LinearSystems.gramian_similarity A B P hP T

/-- `l13:pro:invariance` (part: (Â, B̂) controllable iff (A, B) is) — coverage
addendum.
Clause, verbatim: "so $(\hat A, \hat B)$ is controllable if and only if $(A, B)$ is".
DECISION: stronger than the book.
The equivalence is stated for each horizon `T`
separately and for every real `T` (`ControllableOn` at `T ≤ 0` included). It implies the
book's reading under the approved convention ("controllable" = `∀ T, 0 < T → ControllableOn
A B T`), and it does not fix a single `T`. -/
theorem controllable_similarity_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) :
    ControllableOn (P⁻¹ * A * P) (P⁻¹ * B) T ↔ ControllableOn A B T :=
  LinearSystems.controllable_similarity_iff A B P hP T

/-- `l13:pro:invariance` (part: 𝓡(Ĉ) = P⁻¹𝓡(𝒞)) — coverage addendum.
Clause, verbatim: "and the reachable subspaces correspond, $\RR(\hat\CC) = P^{-1}\RR(\CC)$".
`P⁻¹𝓡(𝒞)` is the image of the range of `𝒞(A, B)` under `x ↦ P⁻¹x`. -/
theorem range_ctrbMatrix_similarity (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    LinearMap.range (ctrbMatrix (P⁻¹ * A * P) (P⁻¹ * B)).mulVecLin =
      (LinearMap.range (ctrbMatrix A B).mulVecLin).map P⁻¹.mulVecLin :=
  LinearSystems.range_ctrbMatrix_similarity A B P hP

/-! ### Coverage addenda -/

/-- `l13:thm:dt` (part: fewer than `n` steps) — coverage addendum. Omitted clause, verbatim:
"Reachability in fewer than $n$ steps is possible only if $m > 1$."
DECISION: "reachability" is `l13:def:dt`'s, from `x(0) = 0`. -/
theorem dt_reachable_lt_imp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : N < n)
    (h : ∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) :
    1 < m :=
  LinearSystems.dt_reachable_lt_imp A B N hN h

/-- `l13:thm:infinite` (part: the limit) — coverage addendum. Omitted clause, verbatim:
"Then the limit $W_{c,\infty} = \lim_{T\to\infty}W_c(0, T) = \int_0^\infty
e^{At}BB^\T e^{A^\T t}\,dt$ exists".
The approved statement asserts only entrywise integrability on `(0, ∞)`.
DECISION: the limit is taken in the (entrywise) topology of matrices. -/
theorem gramian_tendsto_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    Tendsto (fun T => gramian A B T) atTop (𝓝 (gramianInf A B)) :=
  LinearSystems.gramian_tendsto_gramianInf A B hA

/-- `l13:thm:infinite` (part: positive definite iff some, equivalently every, `W_c(0,T)`)
— coverage addendum. Omitted clause, verbatim: "$W_{c,\infty}$ is
positive definite if and
only if $W_c(0, T)$ is positive definite for some (equivalently, every) $T > 0$".
The approved statement has `(gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T`,
which goes through controllability rather than `W_c(0, T)` and has no "for some". -/
theorem gramianInf_posDef_iff_gramian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    ((gramianInf A B).PosDef ↔ ∃ T, 0 < T ∧ (gramian A B T).PosDef) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef) :=
  LinearSystems.gramianInf_posDef_iff_gramian A B hA

/-- `l13:thm:dt` (part: reachable in `N` steps, from the origin) — coverage addendum
(reformulation). Clause, verbatim: "The system $x(t+1) = Ax(t) + Bu(t)$ is reachable in
$N$ steps if and only if $\rank\,\CC_N = n$", with `l13:def:dt`: "reachable in $N$ steps
if for every $x(N) \in \R^n$ there is an input sequence $u(0), \dots, u(N-1)$ carrying
$x(0) = 0$ to $x(N)$". The approved `dt_reachable_iff` uses every-`x(0)`-to-every-`x(N)`
(the book's "controllable in `N` steps"); equivalent, but not the book's wording. -/
theorem dt_reachableFromZero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔ (ctrbMatrixN A B N).rank = n :=
  LinearSystems.dt_reachableFromZero_iff A B N

/-- `l13:thm:dt` (part: constant for N ≥ n) — coverage addendum. Clause, verbatim:
"[$\RR(\CC_N)$ is] constant for $N \ge n$", and from the next sentence
"$\rank\,\CC(A, B) = \rank\,\CC_n$". -/
theorem range_ctrbMatrixN_const (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ N, n ≤ N →
      LinearMap.range (ctrbMatrixN A B N).mulVecLin =
        LinearMap.range (ctrbMatrixN A B n).mulVecLin) ∧
    (ctrbMatrix A B).rank = (ctrbMatrixN A B n).rank :=
  LinearSystems.range_ctrbMatrixN_const A B

/-- `l13:thm:dt` (part: controllability in `N ≥ n` steps) — coverage addendum. Omitted clause,
verbatim: "The same condition is equivalent to controllability in $N \ge n$ steps."
"Controllability in `N` steps" is the book's term from `l13:def:dt`: "every $x(0)$ can be
carried to every $x(N)$". -/
theorem dt_controllable_ge_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : n ≤ N) :
    (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrix A B).rank = n :=
  LinearSystems.dt_controllable_ge_iff A B N hN

/-- `l13:ex:nilpotent` (part: `A² = 0`) — coverage addendum. Omitted clause, verbatim:
"But $A^2 = 0$". (Implied by the approved first conjunct, but not stated.) -/
theorem nilpotent_sq :
    (!![(0 : ℝ), 1; 0, 0]) ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- `l13:ex:nilpotent` (part: invertible `A`) — coverage addendum. Omitted clause, verbatim:
"With an invertible $A$, controllability to the origin in $N$ steps requires
$A^Nx(0) \in \RR(\CC_N)$ for all $x(0)$, hence $\RR(\CC_N) = \R^n$, and the notions
coincide as in continuous time."
DECISION: "the notions coincide" is stated as: controllable to the origin in `N` steps
↔ reachable in `N` steps ↔ controllable in `N` steps (`l13:def:dt`), together with the
intermediate claim `𝓡(𝒞_N) = ℝⁿ`. -/
theorem invertible_notions_coincide (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsUnit A.det) (N : ℕ) :
    ((∀ x₀ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = 0) →
      LinearMap.range (ctrbMatrixN A B N).mulVecLin = ⊤) ∧
    ((∀ x₀ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = 0) ↔
      (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁)) ∧
    ((∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔
      (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁)) := by
  have hAN : IsUnit (A ^ N).det := by rw [det_pow]; exact hA.pow N
  have h1 : (∀ x₀ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = 0) →
      LinearMap.range (ctrbMatrixN A B N).mulVecLin = ⊤ := by
    intro h
    rw [eq_top_iff]
    intro y _
    obtain ⟨u, hu⟩ := h (-((A ^ N)⁻¹ *ᵥ y))
    rw [dtState_eq_ctrb, mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv _ hAN, one_mulVec,
      neg_add_eq_zero] at hu
    exact ⟨_, hu.symm⟩
  have h3 : (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔
      (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) := by
    rw [dt_reachableFromZero_iff_aux, dt_reachable_iff]
  refine ⟨h1, ⟨fun h => ?_, fun h x₀ => h3.mp h x₀ 0⟩, h3⟩
  rw [dt_reachableFromZero_iff_aux, rank_eq_iff_range_eq_top]
  exact h1 h

/-! ## The remaining labeled results -/

/-! ### Controllability, the reachability operator -/

set_option linter.flexible false in
/-- `l13:ex:cart` The cart `q̈ = u`: controllable on every `[0, T]`; the force
`u(t) = 6 - 12t` moves it from rest to `x(1) = (1, 0)ᵀ` and is the cheapest such force;
the Gramian on `[0, 1]` is `[1/3, 1/2; 1/2, 1]`, and its invertibility is exactly what
makes every target reachable.
DECISION: the matrix `𝓛𝓛^*` of the earlier chapter is stated by its value
`[1/3, 1/2; 1/2, 1]`. DECISION: "cheapest" means least `energy` among admissible inputs
reaching the target. -/
theorem cart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let u : ℝ → Fin 1 → ℝ := fun t => ![6 - 12 * t]
    (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧
    Admissible 1 u ∧ finalState A B 1 0 u = ![1, 0] ∧
    (∀ v : ℝ → Fin 1 → ℝ, Admissible 1 v → finalState A B 1 0 v = ![1, 0] →
      energy 1 u ≤ energy 1 v) ∧
    gramian A B 1 = !![1 / 3, 1 / 2; 1 / 2, 1] ∧
    (ControllableOn A B 1 ↔ IsUnit (gramian A B 1).det) := by
  intro A B u
  have hc : ∀ T : ℝ, 0 < T → ControllableOn A B T := by
    intro T hT
    rw [controllableOn_iff_det_ctrb A B hT]
    simp [ctrbMatrix, A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : u = minEnergyInput A B 1 ![1, 0] := by
    ext t j; fin_cases j
    change u t 0 = minEnergyInput A B 1 ![1, 0] t 0
    rw [cart_minEnergyInput one_pos]
    simp [u]; ring
  have hm := minEnergy A B one_pos (hc 1 one_pos) 0 ![1, 0]
  simp only [mulVec_zero, sub_zero] at hm
  rw [← hu] at hm
  obtain ⟨hadm, hfin, -, hmin⟩ := hm
  refine ⟨hc, hadm, hfin, fun v hv hfv => hmin v hv hfv, ?_,
    controllableOn_iff_isUnit_det A B one_pos⟩
  rw [cart_gramian]; norm_num

/-- `l13:def:operator` (part: the assertions inside the definition)
The reachability operator `𝓛_r u = ∫₀ᵀ e^{A(T-τ)} B u(τ) dτ`
(dictionary entry `reachOp`): its formula, the fact that admissible inputs form
a vector space on which `⟨u, v⟩ = ∫₀ᵀ u(t)ᵀ v(t) dt` is defined (integrable) and is an inner
product (symmetric, linear in the first argument, `⟨u, u⟩ ≥ 0`, and `⟨u, u⟩ = 0` only for
`u = 0`), and linearity of `𝓛_r` on it.
DECISION: `𝓛_r` is a function on all signals, linear on admissible ones; `𝒰_T` is the
set of `Admissible T` signals (approved convention).
DECISION: definiteness is up to a.e. equality on `(0, T]` (`⟨u, u⟩ = 0 ↔ u = 0` a.e.): the
`L²` identification of the approved convention.
Binder scope: the linearity clause parenthesizes the first integral, `a * (∫ …) + b * ∫ …`; without
the parentheses Lean read the second integral
inside the first, which made the clause false. -/
theorem reachOp_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ u : ℝ → Fin m → ℝ, reachOp A B T u = ∫ τ in (0)..T, expm A (T - τ) *ᵥ (B *ᵥ u τ)) ∧
    Admissible T (0 : ℝ → Fin m → ℝ) ∧
    (∀ (u v : ℝ → Fin m → ℝ) (a b : ℝ), Admissible T u → Admissible T v →
      Admissible T (a • u + b • v) ∧
      reachOp A B T (a • u + b • v) = a • reachOp A B T u + b • reachOp A B T v) ∧
    (∀ u v : ℝ → Fin m → ℝ, Admissible T u → Admissible T v →
      IntervalIntegrable (fun t => u t ⬝ᵥ v t) volume 0 T) ∧
    (∀ u v : ℝ → Fin m → ℝ, Admissible T u → Admissible T v →
      ∫ t in (0)..T, u t ⬝ᵥ v t = ∫ t in (0)..T, v t ⬝ᵥ u t) ∧
    (∀ (u v w : ℝ → Fin m → ℝ) (a b : ℝ), Admissible T u → Admissible T v → Admissible T w →
      ∫ t in (0)..T, (a • u t + b • v t) ⬝ᵥ w t =
        a * (∫ t in (0)..T, u t ⬝ᵥ w t) + b * ∫ t in (0)..T, v t ⬝ᵥ w t) ∧
    (∀ u : ℝ → Fin m → ℝ, Admissible T u →
      0 ≤ ∫ t in (0)..T, u t ⬝ᵥ u t ∧
      (∫ t in (0)..T, u t ⬝ᵥ u t = 0 ↔ u =ᵐ[volume.restrict (Set.Ioc 0 T)] 0)) :=
  LinearSystems.reachOp_spec A B T hT

/-- `l13:thm:surjective` Controllable on `[0, T]` iff `𝓛_r` is onto `ℝⁿ`; the range of
`𝓛_r` is the set reachable from the origin at time `T`; the set reachable from `x(0)` is
the affine set `e^{AT}x(0) + 𝓡(𝓛_r)`.
DECISION: `𝓡(𝓛_r)` is the image of the admissible inputs under `reachOp`. -/
theorem controllableOn_iff_reachOp_surjective (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    (ControllableOn A B T ↔
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} = Set.univ) ∧
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
      {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} ∧
    ∀ x₀ : Fin n → ℝ,
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T x₀ u = x} =
        (fun y => expm A T *ᵥ x₀ + y) '' {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} :=
  LinearSystems.controllableOn_iff_reachOp_surjective A B T hT

/-- `l13:pro:adjoint` The adjoint of `𝓛_r` is `(𝓛_r^* z)(t) = Bᵀ e^{Aᵀ(T-t)} z`
(dictionary entry `reachAdj`): it maps into `𝒰_T`, satisfies
`⟨𝓛_r u, z⟩ = ⟨u, 𝓛_r^* z⟩_{𝒰_T}` for every admissible `u` and every `z`, and
`𝓛_r 𝓛_r^*` is multiplication by `∫₀ᵀ e^{A(T-τ)} B Bᵀ e^{Aᵀ(T-τ)} dτ`.
DECISION: "is the adjoint" is stated as the defining identity of the adjoint (which
determines it up to a.e. equality). -/
theorem reachAdj_adjoint (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ z : Fin n → ℝ, Admissible T (reachAdj A B T z)) ∧
    (∀ u : ℝ → Fin m → ℝ, Admissible T u → ∀ z : Fin n → ℝ,
      reachOp A B T u ⬝ᵥ z = ∫ t in (0)..T, u t ⬝ᵥ reachAdj A B T z t) ∧
    ∀ z : Fin n → ℝ, reachOp A B T (reachAdj A B T z) =
      (Matrix.of fun i j => ∫ τ in (0)..T, (expm A (T - τ) * B * Bᵀ * (expm A (T - τ))ᵀ) i j)
        *ᵥ z :=
  LinearSystems.reachAdj_adjoint A B T hT

/-- `l13:pro:range` `𝓡(𝓛_r) = 𝓡(𝓛_r 𝓛_r^*)`, `𝓝(𝓛_r^*) = 𝓡(𝓛_r)^⊥`, and `𝓛_r` is onto
iff `𝓛_r 𝓛_r^*` is invertible.
DECISION: the null space of `𝓛_r^*` consists of the `z` with `𝓛_r^* z = 0` a.e. on
`(0, T]` (approved a.e. convention); invertibility of the `n × n` matrix `𝓛_r 𝓛_r^*` is
bijectivity of `z ↦ 𝓛_r (𝓛_r^* z)`; `⊥` is with respect to the dot product. -/
theorem range_reachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      Set.range (fun z => reachOp A B T (reachAdj A B T z)) ∧
    {z : Fin n → ℝ | reachAdj A B T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} =
      {z | ∀ x ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x}, x ⬝ᵥ z = 0} ∧
    ({x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} = Set.univ ↔
      Function.Bijective (fun z => reachOp A B T (reachAdj A B T z))) :=
  LinearSystems.range_reachOp A B T hT

/-! ### The controllability Gramian -/

set_option linter.flexible false in
/-- `l13:ex:decoupled` `A = [0, 0; 0, 1]`, `B = (1, 0)ᵀ`: `e^{At} = diag(1, eᵗ)`,
`e^{At}B = (1, 0)ᵀ`, `z = e₂` satisfies `zᵀe^{At}B = 0` for all `t`; and for every
`T > 0`: `x₂(T) = e^T x₂(0)` whatever the input, the system is not controllable on
`[0, T]`, `W_c(0, T) = [T, 0; 0, 0]` is singular, `𝓝(W_c) = span{e₂}`,
`𝓡(W_c) = span{e₁}`, and the set reachable from the origin is `span{e₁}`. -/
theorem decoupled_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    (∀ t : ℝ, expm A t = Matrix.diagonal ![1, Real.exp t]) ∧
    (∀ t : ℝ, expm A t * B = !![1; 0]) ∧
    (∀ t : ℝ, ![0, 1] ᵥ* (expm A t * B) = 0) ∧
    ∀ T : ℝ, 0 < T →
      (∀ (x₀ : Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ), Admissible T u →
        finalState A B T x₀ u 1 = Real.exp T * x₀ 1) ∧
      ¬ ControllableOn A B T ∧
      gramian A B T = !![T, 0; 0, 0] ∧
      (gramian A B T).det = 0 ∧
      LinearMap.ker (gramian A B T).mulVecLin = Submodule.span ℝ {![0, 1]} ∧
      LinearMap.range (gramian A B T).mulVecLin = Submodule.span ℝ {![1, 0]} ∧
      {x : Fin 2 → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
        (Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
  intro A B
  have hAd : A = Matrix.diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hE : ∀ t, expm A t = Matrix.diagonal ![1, Real.exp t] := by
    intro t; rw [hAd, expm_diagonal]
    congr 1; ext i; fin_cases i <;> simp
  have hEB : ∀ t, expm A t * B = !![1; 0] := by
    intro t; rw [hE]; ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hz : ∀ t, ![(0 : ℝ), 1] ᵥ* (expm A t * B) = 0 := by
    intro t; rw [hEB]; ext j; fin_cases j; simp [vecMul, dotProduct]
  refine ⟨hE, hEB, hz, fun T hT => ?_⟩
  have hint : ∀ t, expm A t * B * Bᵀ * (expm A t)ᵀ = !![1, 0; 0, 0] := by
    intro t
    rw [show expm A t * B * Bᵀ * (expm A t)ᵀ = (expm A t * B) * (expm A t * B)ᵀ by
      simp [Matrix.mul_assoc, transpose_mul], hEB]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hW : gramian A B T = !![T, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gramian, hint]
  have hrange : LinearMap.range (gramian A B T).mulVecLin = Submodule.span ℝ {![1, 0]} := by
    rw [hW]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨T * v 0, by ext i; fin_cases i <;> simp [mulVec, dotProduct]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨![1 / T, 0], by ext i; fin_cases i <;> simp [mulVec, dotProduct, hT.ne']⟩
  refine ⟨fun x₀ u hu => ?_, fun hc => ?_, hW, by rw [hW]; simp [det_fin_two_of], ?_, hrange, ?_⟩
  · have h1 : finalState A B T x₀ u 1 = ![0, 1] ⬝ᵥ finalState A B T x₀ u := by
      simp [dotProduct]
    rw [h1, finalState_eq_reachOp, dotProduct_add, dotProduct_comm _ (reachOp A B T u),
      reachOp_dot A B hT.le hu,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    · simp [hE, mulVec, dotProduct]
    · intro t _; simp [reachAdj_eq, hz]
  · have := (controllableOn_iff_isUnit_det A B hT).mp hc
    rw [hW] at this; simp [det_fin_two_of] at this
  · rw [hW]
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv
      have h0 := congrFun hv 0
      simp [mulVec, dotProduct, hT.ne'] at h0
      rw [Submodule.mem_span_singleton]
      exact ⟨v 1, by ext i; fin_cases i <;> simp [h0]⟩
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
  · rw [reachableSet_eq_range_ctrb A B hT, ← range_gramian_eq_range_ctrb A B hT, hrange]

/-- `l13:pro:gramianode` As a function of the final time, `d/dT W_c(0, T) =
A W_c(0, T) + W_c(0, T) Aᵀ + B Bᵀ` for every real `T`, and `W_c(0, 0) = 0`.
DECISION: the derivative is stated entrywise (`HasDerivAt` of each entry), which avoids
choosing a norm on matrices. DECISION: the identity for every real
`T` (it holds at `T = 0` and for `T < 0` as well, not only for `T > 0`). -/
theorem gramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => gramian A B S i j)
        ((A * gramian A B T + gramian A B T * Aᵀ + B * Bᵀ) i j) T) ∧
    gramian A B 0 = 0 :=
  LinearSystems.gramian_hasDerivAt A B

/-! ### The minimum-energy input -/

set_option linter.flexible false in
/-- `l13:ex:cartinput` The cart from rest at the origin to rest at `q = 1` in time `T > 0`:
`z = (1, 0)ᵀ`, `e^{Aᵀ(T-t)} = [1, 0; T-t, 1]`, `Bᵀe^{Aᵀ(T-t)} = [T-t, 1]`,
`u⋆(t) = 12(T-t)/T³ - 6/T² = (6T - 12t)/T³` on `[0, T]` (`= 6 - 12t` for `T = 1`); `u⋆`
pushes forward on the first half and backward, mirror-image, on the second;
`∫₀ᵀ u⋆ = 0`, `∫₀ᵀ (T-t)u⋆(t) dt = 1`; the energy is `12/T³`, the `(1,1)` entry of the
inverse Gramian; halving `T` multiplies it by eight; and the energy of each unit transfer
`eᵢ` is the diagonal entry `(W_c(0, T)⁻¹)ᵢᵢ`.
DECISION: "energy of the transfer" is `energy T` of the minimum-energy input. -/
theorem cartInput_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    ∀ T : ℝ, 0 < T →
      ![1, 0] - expm A T *ᵥ 0 = ![1, 0] ∧
      (∀ t : ℝ, (expm A (T - t))ᵀ = !![1, 0; T - t, 1]) ∧
      (∀ t : ℝ, Bᵀ * (expm A (T - t))ᵀ = !![T - t, 1]) ∧
      (∀ t ∈ Set.Icc 0 T,
        minEnergyInput A B T ![1, 0] t 0 = 12 * (T - t) / T ^ 3 - 6 / T ^ 2 ∧
        minEnergyInput A B T ![1, 0] t 0 = (6 * T - 12 * t) / T ^ 3) ∧
      (T = 1 → ∀ t ∈ Set.Icc 0 T, minEnergyInput A B T ![1, 0] t 0 = 6 - 12 * t) ∧
      (∀ t ∈ Set.Ico 0 (T / 2), 0 < minEnergyInput A B T ![1, 0] t 0) ∧
      (∀ t ∈ Set.Ioc (T / 2) T, minEnergyInput A B T ![1, 0] t 0 < 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        minEnergyInput A B T ![1, 0] (T - t) 0 = -minEnergyInput A B T ![1, 0] t 0) ∧
      (∫ t in (0)..T, minEnergyInput A B T ![1, 0] t 0) = 0 ∧
      (∫ t in (0)..T, (T - t) * minEnergyInput A B T ![1, 0] t 0) = 1 ∧
      energy T (minEnergyInput A B T ![1, 0]) = 12 / T ^ 3 ∧
      ![1, 0] ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ ![1, 0]) = 12 / T ^ 3 ∧
      (gramian A B T)⁻¹ 0 0 = 12 / T ^ 3 ∧
      energy (T / 2) (minEnergyInput A B (T / 2) ![1, 0]) =
        8 * energy T (minEnergyInput A B T ![1, 0]) ∧
      ∀ i : Fin 2, energy T (minEnergyInput A B T (Pi.single i 1)) = (gramian A B T)⁻¹ i i := by
  intro A B T hT
  have hT0 : T ≠ 0 := hT.ne'
  have hinv : (gramian A B T)⁻¹ = !![12 / T ^ 3, -6 / T ^ 2; -6 / T ^ 2, 4 / T] :=
    cart_gramian_inv hT
  have hu : ∀ t, minEnergyInput A B T ![1, 0] t 0 = (6 * T - 12 * t) / T ^ 3 := by
    intro t
    rw [cart_minEnergyInput hT]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  have hE : ∀ z : Fin 2 → ℝ, energy T (minEnergyInput A B T z) =
      z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) := energy_minEnergyInput A B T (cart_gramian_isUnit hT)
  have hq : ![1, 0] ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ ![1, 0]) = 12 / T ^ 3 := by
    rw [hinv]; simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨by simp, fun t => ?_, fun t => ?_, fun t _ => ⟨?_, hu t⟩, fun h1 t _ => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t _ => ?_, ?_, ?_, by rw [hE, hq], hq,
    by rw [hinv]; simp, ?_, fun i => ?_⟩
  · rw [expm_cart]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [expm_cart]; ext i j; fin_cases i; fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hu]; field_simp; ring
  · subst h1; rw [hu]; ring
  · rw [hu]
    have : 0 < 6 * T - 12 * t := by linarith [ht.2]
    positivity
  · rw [hu]
    have : 6 * T - 12 * t < 0 := by linarith [ht.1]
    exact div_neg_of_neg_of_pos this (by positivity)
  · rw [hu, hu]; ring
  · simp_rw [hu]
    rw [show (fun t => (6 * T - 12 * t) / T ^ 3) =
        fun t => 6 / T ^ 2 + (-12 / T ^ 3) * t + 0 * t ^ 2 by
      ext t; field_simp; ring, integral_quadratic]
    field_simp; ring
  · simp_rw [hu]
    rw [show (fun t => (T - t) * ((6 * T - 12 * t) / T ^ 3)) =
        fun t => 6 / T + (-18 / T ^ 2) * t + (12 / T ^ 3) * t ^ 2 by
      ext t; field_simp; ring, integral_quadratic]
    field_simp; ring
  · rw [hE, hq]
    have hT2 : 0 < T / 2 := by positivity
    have hinv2 : (gramian A B (T / 2))⁻¹ =
        !![12 / (T / 2) ^ 3, -6 / (T / 2) ^ 2; -6 / (T / 2) ^ 2, 4 / (T / 2)] :=
      cart_gramian_inv hT2
    have hq2 : ![1, 0] ⬝ᵥ ((gramian A B (T / 2))⁻¹ *ᵥ ![1, 0]) = 12 / (T / 2) ^ 3 := by
      simp [hinv2, mulVec, dotProduct, Fin.sum_univ_two]
    rw [energy_minEnergyInput A B (T / 2) (cart_gramian_isUnit hT2), hq2]
    field_simp; ring
  · rw [hE, hinv]
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `l13:pro:notions` On `[0, T]` the following are equivalent: (i) controllability;
(ii) reachability: from `x(0) = 0` every `x(T)` can be reached; (iii) controllability to
the origin: every `x(0)` can be transferred to `x(T) = 0`. -/
theorem controllability_notions_tfae (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      ∀ x₁ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T 0 u = x₁,
      ∀ x₀ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T x₀ u = 0] :=
  LinearSystems.controllability_notions_tfae A B T hT

/-! ### Control effort and the geometry of the Gramian -/

/-- `l13:pro:ellipsoid` If the system is controllable on `[0, T]`, the set `𝓔_T` of states
reachable from the origin at time `T` with an input of energy at most one equals
`{z : zᵀ W_c(0, T)⁻¹ z ≤ 1}` and `{W_c(0, T)^{1/2} v : ‖v‖₂ ≤ 1}`; its principal semi-axes
are the eigenvectors `vᵢ` of `W_c(0, T)` (an orthonormal eigenbasis exists), with lengths
`√λᵢ`. The figure of `𝓔₁` (Figure `l13:fig:ellipsoid`) is excluded (remark).
DECISION: `W^{1/2}` is any positive semidefinite `S` with `S * S = W` (one exists; it is
unique). DECISION: "semi-axis of length `√λ` in direction `v`" is stated as: for a unit
eigenvector `v` with eigenvalue `λ`, `λ > 0` and `s • v ∈ 𝓔_T ↔ |s| ≤ √λ`.
`‖v‖₂ ≤ 1` is written `v ⬝ᵥ v ≤ 1`. -/
theorem reachable_ellipsoid (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) (hc : ControllableOn A B T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
      {z | z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ≤ 1} ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = gramian A B T) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S * S = gramian A B T →
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
        {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v ≤ 1 ∧ x = S *ᵥ v}) ∧
    (∃ (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      ∀ i, gramian A B T *ᵥ v i = lam i • v i) ∧
    ∀ (lam : ℝ) (v : Fin n → ℝ), v ⬝ᵥ v = 1 → gramian A B T *ᵥ v = lam • v →
      0 < lam ∧ ∀ s : ℝ,
        (s • v ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧
          finalState A B T 0 u = x} ↔ |s| ≤ Real.sqrt lam) :=
  LinearSystems.reachable_ellipsoid A B T hT hc

set_option linter.flexible false in
/-- `l13:ex:cartellipsoid` The cart on `[0, 1]`, `W = W_c(0, 1) = [1/3, 1/2; 1/2, 1]`:
characteristic polynomial `λ² - (4/3)λ + 1/12`, eigenvalues `λ₁,₂ = 2/3 ± √13/6`
(`≈ 1.268`, `≈ 0.066`, ratio `≈ 19`), eigenvectors `v₁ ∝ ((√13 - 2)/3, 1)`
(`≈ (0.47, 0.88)`) and `v₂ ∝ (-(√13 + 2)/3, 1)` (`≈ (-0.88, 0.47)`); `√λ₁ ≈ 1.13`,
`√λ₂ ≈ 0.26`; `v₁` has components of the same sign, `v₂` of opposite signs;
`W⁻¹ = [12, -6; -6, 4]`, and the minimum energies to reach `e₁`, `e₂`, `(1, 1)/√2`,
`(1, -1)/√2` from rest are `12`, `4`, `2`, `14`.
The sentence "Figure~\ref{l13:fig:ellipsoid} draws the reachable ellipsoid" is excluded
(remark).
DECISION: the cost of a target is the energy of the minimum-energy input.
Tolerances:
* DECISION T1: `λ₁ ≈ 1.268` is `|λ₁ - 1.268| < 0.0005`.
* DECISION T2: `λ₂ ≈ 0.066` is `|λ₂ - 0.066| < 0.0005`.
* DECISION T3: "a ratio of about 19" is `|λ₁/λ₂ - 19| < 0.5`.
* DECISION T4: `v₁ ≈ (0.47, 0.88)` is: each component of the unit
  vector `v₁/‖v₁‖₂` is
  within `0.005` of the book's value.
* DECISION T5: `v₂ ≈ (-0.88, 0.47)` likewise, within `0.005`.
* DECISION T6: `√λ₁ ≈ 1.13` is `|√λ₁ - 1.13| < 0.005`.
* DECISION T7: `√λ₂ ≈ 0.26` is `|√λ₂ - 0.26| < 0.005`.
* DECISION T8: the eigenvectors are normalized by `‖v‖₂ = √(v ⬝ᵥ
  v)`, with the sign of the
  book's `∝` representatives (second component positive). -/
theorem cartEllipsoid_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let W := gramian A B 1
    let l₁ : ℝ := 2 / 3 + Real.sqrt 13 / 6
    let l₂ : ℝ := 2 / 3 - Real.sqrt 13 / 6
    let v₁ : Fin 2 → ℝ := ![(Real.sqrt 13 - 2) / 3, 1]
    let v₂ : Fin 2 → ℝ := ![-(Real.sqrt 13 + 2) / 3, 1]
    W = !![1 / 3, 1 / 2; 1 / 2, 1] ∧
    W.charpoly = Polynomial.X ^ 2 - Polynomial.C (4 / 3) * Polynomial.X + Polynomial.C (1 / 12) ∧
    spectrum ℝ W = {l₁, l₂} ∧
    |l₁ - 1.268| < 0.0005 ∧ |l₂ - 0.066| < 0.0005 ∧ |l₁ / l₂ - 19| < 0.5 ∧
    W *ᵥ v₁ = l₁ • v₁ ∧ W *ᵥ v₂ = l₂ • v₂ ∧
    |v₁ 0 / Real.sqrt (v₁ ⬝ᵥ v₁) - 0.47| < 0.005 ∧ |v₁ 1 / Real.sqrt (v₁ ⬝ᵥ v₁) - 0.88| < 0.005 ∧
    |v₂ 0 / Real.sqrt (v₂ ⬝ᵥ v₂) - (-0.88)| < 0.005 ∧
    |v₂ 1 / Real.sqrt (v₂ ⬝ᵥ v₂) - 0.47| < 0.005 ∧
    |Real.sqrt l₁ - 1.13| < 0.005 ∧ |Real.sqrt l₂ - 0.26| < 0.005 ∧
    0 < v₁ 0 * v₁ 1 ∧ v₂ 0 * v₂ 1 < 0 ∧
    W⁻¹ = !![12, -6; -6, 4] ∧
    energy 1 (minEnergyInput A B 1 ![1, 0]) = 12 ∧
    energy 1 (minEnergyInput A B 1 ![0, 1]) = 4 ∧
    energy 1 (minEnergyInput A B 1 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]) = 2 ∧
    energy 1 (minEnergyInput A B 1 ![1 / Real.sqrt 2, -1 / Real.sqrt 2]) = 14 := by
  intro A B W l₁ l₂ v₁ v₂
  set q := Real.sqrt 13 with hq_def
  have hq : q ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hq1 : 3.60555 < q := by
    rw [hq_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hq2 : q < 3.60556 := by
    rw [hq_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have hW : W = !![1 / 3, 1 / 2; 1 / 2, 1] := by
    simp only [W, A, B]; rw [cart_gramian]; norm_num
  have hl2 : 0 < l₂ := by simp only [l₂]; norm_num at hq2 ⊢; linarith
  have hs2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  have hr2 : 0 < Real.sqrt 2 := by positivity
  have hWi : W⁻¹ = !![12, -6; -6, 4] := by
    simp only [W, A, B]; rw [cart_gramian_inv one_pos]; norm_num
  have hEn : ∀ z : Fin 2 → ℝ, energy 1 (minEnergyInput A B 1 z) =
      z 0 * (12 * z 0 - 6 * z 1) + z 1 * (-6 * z 0 + 4 * z 1) := by
    intro z
    rw [energy_minEnergyInput A B 1 (cart_gramian_isUnit one_pos)]
    simp only [A, B]; rw [cart_gramian_inv one_pos]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    ring
  have hn1 : v₁ ⬝ᵥ v₁ = ((q - 2) / 3) ^ 2 + 1 := by
    simp [v₁, dotProduct, Fin.sum_univ_two, sq]
    rfl
  have hn2 : v₂ ⬝ᵥ v₂ = ((q + 2) / 3) ^ 2 + 1 := by
    simp [v₂, dotProduct, Fin.sum_univ_two, sq]
    ring
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hWi, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, hW, Matrix.trace_fin_two, det_fin_two_of]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    norm_num
  · ext μ
    rw [mem_spectrum_fin_two, hW]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have : (μ - l₁) * (μ - l₂) = 0 := by
        simp only [l₁, l₂]; linear_combination h - hq / 36
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> simp only [l₁, l₂] <;> linear_combination hq / 36
  · simp only [l₁]; rw [abs_sub_lt_iff]; constructor <;> norm_num at hq1 hq2 ⊢ <;> linarith
  · simp only [l₂]; rw [abs_sub_lt_iff]; constructor <;> norm_num at hq1 hq2 ⊢ <;> linarith
  · have h1 : l₁ / l₂ < 19.5 := by
      rw [div_lt_iff₀ hl2]; simp only [l₁, l₂]; norm_num at hq1 ⊢; linarith
    have h2 : 18.5 < l₁ / l₂ := by
      rw [lt_div_iff₀ hl2]; simp only [l₁, l₂]; norm_num at hq2 ⊢; linarith
    rw [abs_sub_lt_iff]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · rw [hW]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, v₁, l₁] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  · rw [hW]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, v₂, l₂] <;>
      first | ring1 | linear_combination (-1 / 18 : ℝ) * hq
  · have := abs_div_sqrt_sub_lt (a := (q - 2) / 3) (s := ((q - 2) / 3) ^ 2 + 1) (c := 0.47)
      (ε := 0.005) (by linarith) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    rw [hn1]; exact this
  · have := abs_div_sqrt_sub_lt (a := 1) (s := ((q - 2) / 3) ^ 2 + 1) (c := 0.88)
      (ε := 0.005) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    rw [hn1]; exact this
  · have := abs_div_sqrt_sub_lt (a := (q + 2) / 3) (s := ((q + 2) / 3) ^ 2 + 1) (c := 0.88)
      (ε := 0.005) (by linarith) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    rw [hn2, ← abs_neg]
    convert this using 2
    simp only [v₂, cons_val_zero]
    ring
  · have := abs_div_sqrt_sub_lt (a := 1) (s := ((q + 2) / 3) ^ 2 + 1) (c := 0.47)
      (ε := 0.005) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by nlinarith)
      (by nlinarith)
    rw [hn2]; exact this
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num)
      (by simp only [l₁]; norm_num at hq1 ⊢; linarith)
      (by simp only [l₁]; norm_num at hq2 ⊢; linarith)
  · exact abs_sqrt_sub_lt (by norm_num) (by norm_num)
      (by simp only [l₂]; norm_num at hq2 ⊢; linarith)
      (by simp only [l₂]; norm_num at hq1 ⊢; linarith)
  · simp [v₁]; linarith
  · simp [v₂]; linarith
  · rw [hEn]; simp
  · rw [hEn]; simp
  · rw [hEn]; simp; field_simp; linear_combination 2 * hs2
  · rw [hEn]; simp; field_simp; linear_combination 14 * hs2

set_option linter.flexible false in
/-- `l13:ex:infinite` `A = diag(-1, -2)`, `B = (1, 1)ᵀ`: `e^{At}B = (e^{-t}, e^{-2t})ᵀ`;
`W_c(0, T) = [(1 - e^{-2T})/2, (1 - e^{-3T})/3; (1 - e^{-3T})/3, (1 - e^{-4T})/4]`
converges to `W_{c,∞} = [1/2, 1/3; 1/3, 1/4]`; for symmetric `W = [w₁, w₂; w₂, w₃]`,
`AW + WAᵀ = [-2w₁, -3w₂; -3w₂, -4w₃]`, and `= -BBᵀ = -[1, 1; 1, 1]` iff
`w = (1/2, 1/3, 1/4)`; `det W_{c,∞} = 1/8 - 1/9 = 1/72 > 0`, so controllable; the
eigenvalues of `W_{c,∞}` are `3/8 ± √73/24` (`≈ 0.731`, `≈ 0.019`, ratio near `38`), and
the eigenvector of the small one has components of opposite signs.
Tolerances:
* DECISION T9: "about 0.731" is `|λ₁ - 0.731| < 0.0005`.
* DECISION T10: "about 0.019" is `|λ₂ - 0.019| < 0.0005`.
* DECISION T11: "a ratio near 38" is `|λ₁/λ₂ - 38| < 0.5` (the
  ratio is `38.47…`). -/
theorem infinite_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 3; 1 / 3, 1 / 4]
    A = Matrix.diagonal ![-1, -2] ∧
    (∀ t : ℝ, expm A t * B = !![Real.exp (-t); Real.exp (-2 * t)]) ∧
    (∀ T : ℝ, 0 < T → gramian A B T =
      !![(1 - Real.exp (-2 * T)) / 2, (1 - Real.exp (-3 * T)) / 3;
         (1 - Real.exp (-3 * T)) / 3, (1 - Real.exp (-4 * T)) / 4]) ∧
    (∀ i j : Fin 2, Tendsto (fun T => gramian A B T i j) atTop (𝓝 (W i j))) ∧
    gramianInf A B = W ∧
    (∀ w₁ w₂ w₃ : ℝ, A * !![w₁, w₂; w₂, w₃] + !![w₁, w₂; w₂, w₃] * Aᵀ =
      !![-2 * w₁, -3 * w₂; -3 * w₂, -4 * w₃]) ∧
    B * Bᵀ = !![1, 1; 1, 1] ∧
    (∀ w₁ w₂ w₃ : ℝ, A * !![w₁, w₂; w₂, w₃] + !![w₁, w₂; w₂, w₃] * Aᵀ = -(B * Bᵀ) ↔
      w₁ = 1 / 2 ∧ w₂ = 1 / 3 ∧ w₃ = 1 / 4) ∧
    W.det = 1 / 8 - 1 / 9 ∧ W.det = 1 / 72 ∧ 0 < W.det ∧
    (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧
    spectrum ℝ W = {3 / 8 + Real.sqrt 73 / 24, 3 / 8 - Real.sqrt 73 / 24} ∧
    |3 / 8 + Real.sqrt 73 / 24 - 0.731| < 0.0005 ∧
    |3 / 8 - Real.sqrt 73 / 24 - 0.019| < 0.0005 ∧
    |(3 / 8 + Real.sqrt 73 / 24) / (3 / 8 - Real.sqrt 73 / 24) - 38| < 0.5 ∧
    ∃ v : Fin 2 → ℝ, W *ᵥ v = (3 / 8 - Real.sqrt 73 / 24) • v ∧ v 0 * v 1 < 0 := by
  intro A B W
  have hAd : A = Matrix.diagonal ![-1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hEB : ∀ t : ℝ, expm A t * B = !![Real.exp (-t); Real.exp (-2 * t)] := by
    intro t; rw [hAd, expm_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
  have hC : ∀ t : ℝ, expm A t * B * Bᵀ * (expm A t)ᵀ =
      !![Real.exp (-2 * t), Real.exp (-3 * t); Real.exp (-3 * t), Real.exp (-4 * t)] := by
    intro t
    rw [show expm A t * B * Bᵀ * (expm A t)ᵀ = (expm A t * B) * (expm A t * B)ᵀ by
      simp [Matrix.mul_assoc, transpose_mul], hEB]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, ← Real.exp_add] <;> ring_nf
  have hW : ∀ T : ℝ, gramian A B T =
      !![(1 - Real.exp (-2 * T)) / 2, (1 - Real.exp (-3 * T)) / 3;
         (1 - Real.exp (-3 * T)) / 3, (1 - Real.exp (-4 * T)) / 4] := by
    intro T
    ext i j; fin_cases i <;> fin_cases j <;> simp only [gramian, hC, of_apply] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
    · exact integral_exp_neg_mul (k := 2) (by norm_num) T
    · exact integral_exp_neg_mul (k := 3) (by norm_num) T
    · exact integral_exp_neg_mul (k := 3) (by norm_num) T
    · exact integral_exp_neg_mul (k := 4) (by norm_num) T
  have hHur : IsHurwitz A := by
    intro μ hμ
    rw [mem_spectrum_fin_two] at hμ
    simp [A, toℂ] at hμ
    rcases hμ with h | h
    · rw [eq_neg_of_add_eq_zero_left h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  have hLy : A * W + W * Aᵀ = -(B * Bᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, W, Fin.sum_univ_two, vecMul, dotProduct] <;> norm_num
  -- bounds on `√73`
  set q := Real.sqrt 73 with hq_def
  have hq : q ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hq1 : 8.544 < q := by
    rw [hq_def, Real.lt_sqrt (by norm_num)]; norm_num
  have hq2 : q < 8.54401 := by
    rw [hq_def, Real.sqrt_lt' (by norm_num)]; norm_num
  have hl2pos : 0 < 3 / 8 - q / 24 := by norm_num at hq2 ⊢; linarith
  refine ⟨hAd, hEB, fun T _ => hW T, fun i j => ?_, (gramianInf_unique A B hHur W hLy).symm,
    fun w₁ w₂ w₃ => ?_, ?_, fun w₁ w₂ w₃ => ?_, by simp [W, det_fin_two_of]; norm_num,
    by simp [W, det_fin_two_of]; norm_num, by simp [W, det_fin_two_of]; norm_num,
    fun T hT => ?_, ?_, ?_, ?_, ?_, ⟨![1, 3 * ((3 / 8 - q / 24) - 1 / 2)], ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp only [hW] <;> simp [W]
    · simpa using tendsto_one_sub_exp_div (k := 2) (by norm_num)
    · simpa using tendsto_one_sub_exp_div (k := 3) (by norm_num)
    · simpa using tendsto_one_sub_exp_div (k := 3) (by norm_num)
    · simpa using tendsto_one_sub_exp_div (k := 4) (by norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Fin.sum_univ_two, vecMul, dotProduct] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  · constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      have h11 := congrFun (congrFun h 1) 1
      simp [A, B, Fin.sum_univ_two, vecMul, dotProduct] at h00 h01 h11
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Fin.sum_univ_two, vecMul, dotProduct] <;> norm_num
  · rw [controllableOn_iff_det_ctrb A B hT]
    simp [ctrbMatrix, A, B, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · ext μ
    rw [mem_spectrum_fin_two]
    simp only [W, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have : (μ - (3 / 8 + q / 24)) * (μ - (3 / 8 - q / 24)) = 0 := by
        linear_combination h - hq / 576
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> linear_combination hq / 576
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · have h1 : (3 / 8 + q / 24) / (3 / 8 - q / 24) < 38.5 := by
      rw [div_lt_iff₀ hl2pos]; norm_num at hq2 ⊢; linarith
    have h2 : 37.5 < (3 / 8 + q / 24) / (3 / 8 - q / 24) := by
      rw [lt_div_iff₀ hl2pos]; norm_num at hq1 ⊢; linarith
    rw [abs_sub_lt_iff]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · ext i; fin_cases i <;> simp [W, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-3 / 576 : ℝ) * hq
  · simp; norm_num at hq2 ⊢; nlinarith

/-! ### The Kalman rank condition -/

/-- `l13:ex:kalman` (part: a) `A = [0, 0; 0, 1]`, `B = (1, 0)ᵀ`: `AB = 0`,
`𝒞 = [1, 0; 0, 0]`, `rank 𝒞 = 1 ≠ 2`, not controllable, `𝓡(𝒞) = span{e₁}`.
DECISION: `𝒞` for `m = 1` is compared with the book's square matrix after reindexing its
columns `(k, 0) ↦ k`. -/
theorem kalman_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    A * B = !![0; 0] ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, 0; 0, 0] ∧
    (ctrbMatrix A B).rank = 1 ∧ (ctrbMatrix A B).rank ≠ 2 ∧
    (∀ T : ℝ, 0 < T → ¬ ControllableOn A B T) ∧
    LinearMap.range (ctrbMatrix A B).mulVecLin = Submodule.span ℝ {![1, 0]} := by
  intro A B
  have hC : ctrbMatrix A B = Matrix.of fun i p => if i = 0 ∧ p.1 = 0 then 1 else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (ctrbMatrix A B).rank = 1 := by
    refine rank_eq_one_of_two_rows _ (fun _ => 1) ?_ ![0, 1] (by simp) ?_
    · intro h; have := congrFun h 0
      simp [hC, mulVec, dotProduct] at this
    · ext p; simp [hC, vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, ?_, hrank, by rw [hrank]; norm_num, fun T hT h => ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k; fin_cases i <;> fin_cases k <;> simp [hC]
  · rw [controllableOn_iff_rank_ctrb A B hT, hrank] at h; norm_num at h
  · apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨v (0, 0), ?_⟩
      ext i; fin_cases i <;>
        simp [hC, mulVec, dotProduct, Fintype.sum_prod_type]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single (0, 0) 1, ?_⟩
      ext i; fin_cases i <;> simp [hC, mulVec, dotProduct,
        Pi.single_apply]

/-- `l13:ex:kalman` (part: b) The cart `A = [0, 1; 0, 0]`, `B = (0, 1)ᵀ`: `AB = (1, 0)ᵀ`,
`𝒞 = [0, 1; 1, 0]`, `rank 𝒞 = 2`, controllable. -/
theorem kalman_example_b :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    A * B = !![1; 0] ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![0, 1; 1, 0] ∧
    (ctrbMatrix A B).rank = 2 ∧
    (∀ T : ℝ, 0 < T → ControllableOn A B T) := by
  intro A B
  have hC : ctrbMatrix A B =
      Matrix.of fun (i : Fin 2) (p : Fin 2 × Fin 1) =>
        if (i : ℕ) + (p.1 : ℕ) = 1 then 1 else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (ctrbMatrix A B).rank = 2 := by
    rw [rank_eq_iff_vecMul]
    intro η hη
    have h0 := congrFun hη (0, 0)
    have h1 := congrFun hη (1, 0)
    simp [hC, vecMul, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  refine ⟨?_, ?_, hrank, fun T hT => (controllableOn_iff_rank_ctrb A B hT).mpr hrank⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i k; fin_cases i <;> fin_cases k <;> simp [hC]

/-- `l13:ex:kalman` (part: c) `A = 0`, `B = (1, 1)ᵀ`: `AB = 0`, `𝒞 = [1, 0; 1, 0]` has
rank `1`, not controllable, reachable subspace `span{(1, 1)ᵀ}`. -/
theorem kalman_example_c :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    A * B = 0 ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, 0; 1, 0] ∧
    (ctrbMatrix A B).rank = 1 ∧
    (∀ T : ℝ, 0 < T → ¬ ControllableOn A B T) ∧
    LinearMap.range (ctrbMatrix A B).mulVecLin = Submodule.span ℝ {![1, 1]} ∧
    (∀ T : ℝ, 0 < T → {x : Fin 2 → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
      (Submodule.span ℝ {(![1, 1] : Fin 2 → ℝ)} : Set (Fin 2 → ℝ))) := by
  intro A B
  have hC : ctrbMatrix A B = Matrix.of fun _ p => if p.1 = 0 then 1 else 0 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hrank : (ctrbMatrix A B).rank = 1 := by
    refine rank_eq_one_of_two_rows _ (fun _ => 1) ?_ ![1, -1] (by simp) ?_
    · intro h; have := congrFun h 0
      simp [hC, mulVec, dotProduct] at this
    · ext p; simp [hC, vecMul, dotProduct, Fin.sum_univ_two]
  have hrange : LinearMap.range (ctrbMatrix A B).mulVecLin = Submodule.span ℝ {![1, 1]} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨v (0, 0), ?_⟩
      ext i; fin_cases i <;>
        simp [hC, mulVec, dotProduct, Fintype.sum_prod_type]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single (0, 0) 1, ?_⟩
      ext i; fin_cases i <;> simp [hC, mulVec, dotProduct,
        Pi.single_apply]
  refine ⟨by simp [A], ?_, hrank, fun T hT h => ?_, hrange, fun T hT => ?_⟩
  · ext i k; fin_cases i <;> fin_cases k <;> simp [hC]
  · rw [controllableOn_iff_rank_ctrb A B hT, hrank] at h; norm_num at h
  · rw [reachableSet_eq_range_ctrb A B hT, hrange]

/-- `l13:pro:companion` The controllable canonical form `(A_c, B_c)` (`ccfA`,
`ccfB`) with `β₀ ≠ 0` is controllable for every choice of `α₀, …, α_{n-1}`, and
`det 𝒞(A_c, B_c) = (-1)^{n(n-1)/2} β₀ⁿ`.
DECISION: `𝒞` (single input) is made square by reindexing columns `(k, 0) ↦ k`. -/
theorem companion_controllable (α : Fin n → ℝ) (β₀ : ℝ) (hβ : β₀ ≠ 0) :
    (∀ T : ℝ, 0 < T → ControllableOn (ccfA α) (ccfB β₀) T) ∧
    ((ctrbMatrix (ccfA α) (ccfB β₀)).submatrix id (fun k : Fin n => (k, (0 : Fin 1)))).det =
      (-1) ^ (n * (n - 1) / 2) * β₀ ^ n :=
  LinearSystems.companion_controllable α β₀ hβ

/-! ### The Popov–Belevitch–Hautus tests and the modal test -/

/-- `l13:ex:pbh` (part: a) `A = [0, 0; 0, 1]`, `B = (1, 0)ᵀ`: `η = e₂` is a left eigenvector
for `λ = 1` with `ηᵀB = 0`; `[sI - A, B]` at `s = 1` is `[1, 0, 1; 0, 0, 0]` of rank `1`,
at `s = 0` it is `[0, 0, 1; 0, -1, 0]` of rank `2`; `σ(A) = {0, 1}`; not controllable. -/
theorem pbh_example_a :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let η : Fin 2 → ℂ := ![0, 1]
    η ≠ 0 ∧ η ᵥ* toℂ A = (1 : ℂ) • η ∧ η ᵥ* toℂ B = 0 ∧
    fromCols ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B) =
      fromCols !![1, 0; 0, 0] !![1; 0] ∧
    (fromCols ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank = 1 ∧
    fromCols ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B) =
      fromCols !![0, 0; 0, -1] !![1; 0] ∧
    (fromCols ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank = 2 ∧
    spectrum ℂ (toℂ A) = {0, 1} ∧
    ¬ ∀ T : ℝ, 0 < T → ControllableOn A B T := by
  intro A B η
  have hη : η ≠ 0 := fun h => by simpa [η] using congrFun h 1
  have hA : η ᵥ* toℂ A = (1 : ℂ) • η := by
    ext j; fin_cases j <;> simp [η, A, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  have hB : η ᵥ* toℂ B = 0 := by
    ext j; fin_cases j; simp [η, B, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  have hf1 : fromCols ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B) =
      fromCols !![1, 0; 0, 0] !![1; 0] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A, B, toℂ]
  have hf0 : fromCols ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B) =
      fromCols !![0, 0; 0, -1] !![1; 0] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A, B, toℂ]
  refine ⟨hη, hA, hB, hf1, ?_, hf0, ?_, ?_, fun h =>
    (not_controllableOn_iff_exists_left_eigvec A B one_pos).mpr ⟨η, 1, hη, hA, hB⟩ (h 1 one_pos)⟩
  · rw [hf1]
    refine rank_eq_one_of_two_rows _ (Pi.single (Sum.inr 0) 1) ?_ ![0, 1] (by simp) ?_
    · intro h; have := congrFun h 0
      simp [mulVec, dotProduct, Pi.single_apply] at this
    · ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  · rw [hf0, rank_eq_iff_vecMul]
    intro v hv
    have h1 := congrFun hv (Sum.inl 1)
    have h2 := congrFun hv (Sum.inr 0)
    simp [vecMul, dotProduct, Fin.sum_univ_two] at h1 h2
    ext i; fin_cases i <;> simp [h1, h2]
  · ext μ
    rw [mem_spectrum_fin_two]
    simp [A, toℂ, sub_eq_zero]

/-- `l13:ex:pbh` (part: b) `A = 0`, `B = (1, 1)ᵀ`: the only eigenvalue is `0` (of
multiplicity two), every vector is a left eigenvector, `η = (1, -1)` has `ηᵀB = 0`, so the
mode `0` is uncontrollable; `rank [0·I - A, B] = 1` (one copy controlled). -/
theorem pbh_example_b :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    spectrum ℂ (toℂ A) = {0} ∧ (toℂ A).charpoly = Polynomial.X ^ 2 ∧
    (∀ η : Fin 2 → ℂ, η ᵥ* toℂ A = (0 : ℂ) • η) ∧
    (![1, -1] : Fin 2 → ℂ) ᵥ* toℂ B = 0 ∧
    (fromCols ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank = 1 ∧
    ¬ ∀ T : ℝ, 0 < T → ControllableOn A B T := by
  intro A B
  have hA0 : toℂ A = 0 := by ext i j; simp [A, toℂ]
  refine ⟨?_, ?_, fun η => by simp [hA0], ?_, ?_, fun h =>
    (not_controllableOn_iff_exists_left_eigvec A B one_pos).mpr
      ⟨![1, -1], 0, fun h => by simpa using congrFun h 0, by simp [hA0], ?_⟩ (h 1 one_pos)⟩
  · ext μ
    rw [mem_spectrum_fin_two, hA0]
    simp
  · rw [hA0, Matrix.charpoly_zero, Fintype.card_fin]
  · ext j; fin_cases j; simp [B, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  · rw [hA0]
    refine rank_eq_one_of_two_rows _ (Pi.single (Sum.inr 0) 1) ?_ ![1, -1] (by simp) ?_
    · intro h; have := congrFun h 0
      simp [B, toℂ, mulVec, dotProduct, Pi.single_apply] at this
    · ext (j | j) <;> fin_cases j <;> simp [B, toℂ, vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j; simp [B, vecMul, dotProduct, toℂ, Fin.sum_univ_two]

/-- `l13:ex:pbh` (part: c) Sampled oscillator, discrete time. `h = π`: `A_d = -I`,
`B_d = (2, 0)ᵀ`; `η = e₂` is a left eigenvector of `-I` with `ηᵀB_d = 0`; `rank 𝒞 = 1`;
not controllable. `h = π/2`: `A_d = [0, 1; -1, 0]`, `B_d = (1, 1)ᵀ`, eigenvalues `±i` with
left eigenvectors `(1, ∓i)`, `(1, ∓i)B_d = 1 ∓ i ≠ 0`; controllable.
DECISION: `A_d`, `B_d` are taken as given data (their derivation by sampling belongs to
an earlier chapter). DECISION: discrete-time "controllable" is `ControllableIn` in some
number of steps, "not controllable" is: in no number of steps. -/
theorem pbh_example_c :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := !![2; 0]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B₂ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    (![0, 1] : Fin 2 → ℂ) ᵥ* toℂ A₁ = (-1 : ℂ) • ![0, 1] ∧
    (![0, 1] : Fin 2 → ℂ) ᵥ* toℂ B₁ = 0 ∧
    (ctrbMatrix A₁ B₁).rank = 1 ∧
    (∀ N : ℕ, ¬ ControllableIn A₁ B₁ N) ∧
    spectrum ℂ (toℂ A₂) = {Complex.I, -Complex.I} ∧
    (![1, -Complex.I] : Fin 2 → ℂ) ᵥ* toℂ A₂ = Complex.I • ![1, -Complex.I] ∧
    (![1, Complex.I] : Fin 2 → ℂ) ᵥ* toℂ A₂ = (-Complex.I) • ![1, Complex.I] ∧
    (![1, -Complex.I] : Fin 2 → ℂ) ᵥ* toℂ B₂ = ![1 - Complex.I] ∧
    (![1, Complex.I] : Fin 2 → ℂ) ᵥ* toℂ B₂ = ![1 + Complex.I] ∧
    (1 - Complex.I ≠ 0) ∧ (1 + Complex.I ≠ 0) ∧
    ∃ N : ℕ, ControllableIn A₂ B₂ N := by
  intro A₁ B₁ A₂ B₂
  have hC1 : ∀ N, ∀ p : Fin N × Fin 1, ctrbMatrixN A₁ B₁ N 1 p = 0 := by
    intro N p
    simp only [ctrbMatrixN, of_apply, A₁, B₁]
    rw [neg_one_pow_eq_pow_mod_two (R := Matrix (Fin 2) (Fin 2) ℝ)]
    rcases Nat.mod_two_eq_zero_or_one (p.1 : ℕ) with h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, ?_, fun N hN => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨2, ?_⟩⟩
  · ext j; fin_cases j <;> simp [A₁, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  · ext j; fin_cases j; simp [B₁, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  · refine rank_eq_one_of_two_rows _ (Pi.single (0, 0) 1) ?_ ![0, 1] (by simp) ?_
    · intro h; have := congrFun h 0
      simp [ctrbMatrix, A₁, B₁, mulVec, dotProduct,
        Pi.single_apply] at this
    · ext ⟨k, j⟩; fin_cases k <;> fin_cases j <;>
        simp [ctrbMatrix, A₁, B₁, vecMul, dotProduct, Fin.sum_univ_two]
  · have h := (dt_reachable_iff A₁ B₁ N).mp hN
    rw [rank_eq_iff_vecMul] at h
    have := h ![0, 1] (by ext p; simp [vecMul, dotProduct, Fin.sum_univ_two, hC1])
    simpa using congrFun this 1
  · ext μ
    rw [mem_spectrum_fin_two]
    simp only [A₂, toℂ, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    constructor
    · intro h
      have : (μ - Complex.I) * (μ + Complex.I) = 0 := by
        linear_combination h - Complex.I_sq
      rcases mul_eq_zero.mp this with h | h
      · left; exact sub_eq_zero.mp h
      · right; exact eq_neg_of_add_eq_zero_left h
    · rintro (rfl | rfl) <;> ring_nf <;> simp [Complex.I_sq]
  · ext j; fin_cases j <;> simp [A₂, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [A₂, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  · ext j; fin_cases j; simp [B₂, vecMul, dotProduct, toℂ, Fin.sum_univ_two]; ring
  · ext j; fin_cases j; simp [B₂, vecMul, dotProduct, toℂ, Fin.sum_univ_two]
  · intro h; have := congrArg Complex.im h; simp at this
  · intro h; have := congrArg Complex.im h; simp at this
  · intro x₀ x₁
    refine (dt_reachable_iff A₂ B₂ 2).mpr ?_ x₀ x₁
    rw [rank_eq_iff_vecMul]
    intro η hη
    have h0 := congrFun hη (0, 0)
    have h1 := congrFun hη (1, 0)
    simp [ctrbMatrixN, A₂, B₂, vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
    ext i; fin_cases i <;> simp <;> linarith

/-- `l13:thm:modal` Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `B̂ = M⁻¹B`, `λ` an
eigenvalue of `A` of geometric multiplicity `g`, and `B̂_λ` the rows of `B̂` at the last
rows of the Jordan blocks of `J` for `λ`. Then `J` has exactly `g` blocks for `λ`,
`rank [λI - J, B̂] = (n - g) + rank B̂_λ`, the mode `λ` is controllable iff the rows of
`B̂_λ` are linearly independent, and the system is controllable iff this holds for every
`λ ∈ σ(A)`.
DECISION: Jordan form = `IsJordanForm` (upper bidiagonal, superdiagonal entries
`0`/`1`, a `1` joining equal diagonal entries); last rows = `jordanLastRows`;
`g = dim 𝓝(λI - A)` over `ℂ`. DECISION: "the mode `λ` is controllable" means
`rank [λI - A, B] = n` (the PBH rank condition at `λ`).
Uses `l04:thm:jordan` (Jordan canonical form, proved): the claim that `J` has exactly `g`
blocks for `λ` is its part (i), and the rank count rests on the block structure. -/
theorem modal_test (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * toℂ A * M))
    (μ : ℂ) (hμ : μ ∈ spectrum ℂ (toℂ A)) :
    (jordanLastRows (M⁻¹ * toℂ A * M) μ).card =
      Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A).mulVecLin) ∧
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * toℂ A * M) (M⁻¹ * toℂ B)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A).mulVecLin)) +
      ((M⁻¹ * toℂ B).submatrix
        (fun i : jordanLastRows (M⁻¹ * toℂ A * M) μ => (i : Fin n)) id).rank ∧
    ((fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n ↔
      LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * toℂ A * M) μ => (M⁻¹ * toℂ B) (i : Fin n))) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) ↔
      ∀ ν ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * toℂ A * M) ν => (M⁻¹ * toℂ B) (i : Fin n))) :=
  LinearSystems.modal_test A B M hM hJ μ hμ

/-- `l13:ex:modal` (part: a) `J = diag(λ₁, λ₂)`, `B̂ = (b₁, b₂)ᵀ`:
`[λ₁I - J, B̂] = [0, 0, b₁; 0, λ₁ - λ₂, b₂]`; if `λ₁ ≠ λ₂` it has rank `2` iff `b₁ ≠ 0`, at
`λ₂` rank `2` iff `b₂ ≠ 0`, and the pair is controllable iff `b₁ ≠ 0` and `b₂ ≠ 0`; if
`λ₁ = λ₂` the matrix is `[0, 0, b₁; 0, 0, b₂]` of rank at most `1` whatever `b₁, b₂`, with
`g = 2 > m = 1` and `B̂_λ = (b₁, b₂)ᵀ` of rank at most `1`.
DECISION: `J`, `B̂` are complex; controllability of the pair `(J, B̂)` is the PBH rank
condition at every eigenvalue of `J`. -/
theorem modal_example_a (l₁ l₂ b₁ b₂ : ℂ) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![l₁, l₂]
    let Bh : Matrix (Fin 2) (Fin 1) ℂ := !![b₁; b₂]
    fromCols (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh =
      fromCols !![0, 0; 0, l₁ - l₂] !![b₁; b₂] ∧
    (l₁ ≠ l₂ →
      ((fromCols (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank = 2 ↔ b₁ ≠ 0) ∧
      ((fromCols (l₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank = 2 ↔ b₂ ≠ 0) ∧
      ((∀ s ∈ spectrum ℂ J, (fromCols (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank = 2) ↔
        b₁ ≠ 0 ∧ b₂ ≠ 0)) ∧
    (l₁ = l₂ →
      fromCols (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh = fromCols 0 !![b₁; b₂] ∧
      (fromCols (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank ≤ 1 ∧
      Module.finrank ℂ (LinearMap.ker (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J).mulVecLin) = 2 ∧
      jordanLastRows J l₁ = Finset.univ ∧
      Bh.rank ≤ 1) := by
  intro J Bh
  have hf1 : fromCols (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh =
      fromCols !![0, 0; 0, l₁ - l₂] !![b₁; b₂] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [J, Bh]
  have hf2 : fromCols (l₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh =
      fromCols !![l₂ - l₁, 0; 0, 0] !![b₁; b₂] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [J, Bh]
  refine ⟨hf1, fun hne => ?_, fun heq => ?_⟩
  · have hd : l₁ - l₂ ≠ 0 := sub_ne_zero.mpr hne
    have hd' : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have r1 : (fromCols (l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank = 2 ↔ b₁ ≠ 0 := by
      rw [hf1, rank_eq_iff_vecMul]
      constructor
      · intro h hb
        have := h ![1, 0] (by
          ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hb])
        simpa using congrFun this 0
      · intro hb η hη
        have h1 := congrFun hη (Sum.inl 1)
        have h2 := congrFun hη (Sum.inr 0)
        simp [vecMul, dotProduct, Fin.sum_univ_two, hd] at h1 h2
        simp only [h1, zero_mul, add_zero, mul_eq_zero, hb, or_false] at h2
        ext i; fin_cases i <;> simp [h1, h2]
    have r2 : (fromCols (l₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank = 2 ↔ b₂ ≠ 0 := by
      rw [hf2, rank_eq_iff_vecMul]
      constructor
      · intro h hb
        have := h ![0, 1] (by
          ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hb])
        simpa using congrFun this 1
      · intro hb η hη
        have h1 := congrFun hη (Sum.inl 0)
        have h2 := congrFun hη (Sum.inr 0)
        simp [vecMul, dotProduct, Fin.sum_univ_two, hd'] at h1 h2
        simp only [h1, zero_mul, zero_add, mul_eq_zero, hb, or_false] at h2
        ext i; fin_cases i <;> simp [h1, h2]
    refine ⟨r1, r2, ?_⟩
    simp only [J, spectrum_diagonal, Set.forall_mem_range, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← r1, ← r2]
  · subst heq
    have hz : l₁ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    have hBh : Bh.rank ≤ 1 := Bh.rank_le_card_width.trans (by simp)
    refine ⟨by rw [hz], ?_, ?_, ?_, hBh⟩
    · rw [hz, show fromCols (0 : Matrix (Fin 2) (Fin 2) ℂ) Bh =
          Bh * fromCols (0 : Matrix (Fin 1) (Fin 2) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ) by
        rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]]
      exact (rank_mul_le_left _ _).trans hBh
    · rw [hz, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]
    · ext i; fin_cases i <;> simp [jordanLastRows, J, Fin.forall_fin_two]

/-- `l13:ex:modal` (part: b) `J = J₂(λ) = [λ, 1; 0, λ]`, `B̂ = (b₁, b₂)ᵀ`:
`[λI - J, B̂] = [0, -1, b₁; 0, 0, b₂]` has rank `2` iff `b₂ ≠ 0` (only the last row of the
block matters); the cart is the case `λ = 0`, `b₁ = 0`, `b₂ = 1`. -/
theorem modal_example_b (l b₁ b₂ : ℂ) :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![l, 1; 0, l]
    let Bh : Matrix (Fin 2) (Fin 1) ℂ := !![b₁; b₂]
    IsJordanForm J ∧ jordanLastRows J l = {1} ∧
    fromCols (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh =
      fromCols !![0, -1; 0, 0] !![b₁; b₂] ∧
    ((fromCols (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh).rank = 2 ↔ b₂ ≠ 0) ∧
    toℂ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℂ), 1; 0, 0] ∧
    toℂ (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = !![(0 : ℂ); 1] := by
  intro J Bh
  have hfc : fromCols (l • (1 : Matrix (Fin 2) (Fin 2) ℂ) - J) Bh =
      fromCols !![0, -1; 0, 0] !![b₁; b₂] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [J, Bh]
  refine ⟨⟨fun i j h1 h2 => ?_, fun i j h => ?_⟩, ?_, hfc, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [J]
  · fin_cases i <;> fin_cases j <;> simp_all [J]
  · ext i; fin_cases i <;> simp [jordanLastRows, J, Fin.forall_fin_two]
  · rw [hfc, rank_eq_iff_vecMul]
    constructor
    · intro h hb
      have := h ![0, 1] (by
        ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hb])
      simpa using congrFun this 1
    · intro hb η hη
      have h1 := congrFun hη (Sum.inl 1)
      have h2 := congrFun hη (Sum.inr 0)
      simp [vecMul, dotProduct, Fin.sum_univ_two] at h1 h2
      ext i; fin_cases i
      · simpa using h1
      · simp only [h1, zero_mul, zero_add] at h2
        simpa [hb] using h2
  · ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [toℂ]

set_option linter.flexible false in
/-- `l13:ex:modal` (part: c) `A = [0, 1; 0, λ₂]` with `λ₂ ≠ 0` (diagonalizable, eigenvalues
`0, λ₂`, not a Jordan block), `B = (b₁, b₂)ᵀ`: `𝒞 = [b₁, b₂; b₂, λ₂b₂]` with
`det = b₂(λ₂b₁ - b₂)`, so controllable iff `b₂ ≠ 0` and `b₂ ≠ λ₂b₁`; the left eigenvector
for `0` is `(λ₂, -1)` and the PBH test at `0` is `b₂ ≠ λ₂b₁`; the left eigenvector for
`λ₂` is `(0, 1)` and the PBH test at `λ₂` is `b₂ ≠ 0`.
The closing sentence is `modal_example_c_jordan`. -/
theorem modal_example_c (l₂ b₁ b₂ : ℝ) (hl : l₂ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, l₂]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![b₁; b₂]
    spectrum ℂ (toℂ A) = {0, (l₂ : ℂ)} ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit M.det ∧ M⁻¹ * A * M = Matrix.diagonal ![0, l₂]) ∧
    ¬ IsJordanForm (toℂ A) ∧
    (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) =
      !![b₁, b₂; b₂, l₂ * b₂] ∧
    ((ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1)))).det =
      b₂ * (l₂ * b₁ - b₂) ∧
    ((∀ T : ℝ, 0 < T → ControllableOn A B T) ↔ b₂ ≠ 0 ∧ b₂ ≠ l₂ * b₁) ∧
    ![l₂, -1] ᵥ* A = (0 : ℝ) • ![l₂, -1] ∧ ![(0 : ℝ), 1] ᵥ* A = l₂ • ![0, 1] ∧
    ((fromCols ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank = 2 ↔
      b₂ ≠ l₂ * b₁) ∧
    ((fromCols ((l₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B)).rank = 2 ↔
      b₂ ≠ 0) := by
  intro A B
  have hlC : (l₂ : ℂ) ≠ 0 := by exact_mod_cast hl
  have hsub : (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) =
      !![b₁, b₂; b₂, l₂ * b₂] := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [ctrbMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : ((ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1)))).det =
      b₂ * (l₂ * b₁ - b₂) := by
    rw [hsub, det_fin_two_of]; ring
  have hf0 : fromCols ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B) =
      fromCols !![0, -1; 0, -(l₂ : ℂ)] !![(b₁ : ℂ); (b₂ : ℂ)] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A, B, toℂ]
  have hfl : fromCols ((l₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - toℂ A) (toℂ B) =
      fromCols !![(l₂ : ℂ), -1; 0, 0] !![(b₁ : ℂ); (b₂ : ℂ)] := by
    ext i (j | j) <;> fin_cases i <;> fin_cases j <;> simp [A, B, toℂ]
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
  · rw [show (∀ T : ℝ, 0 < T → ControllableOn A B T) ↔ ControllableOn A B 1 from
      ⟨fun h => h 1 one_pos, fun h T hT => (controllableOn_iff_of_pos A B one_pos hT).mp h⟩,
      controllableOn_iff_det_ctrb A B one_pos, hdet, mul_ne_zero_iff, sub_ne_zero]
    exact and_congr Iff.rfl ne_comm
  · ext j; fin_cases j <;> simp [A, vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [A, vecMul, dotProduct, Fin.sum_univ_two]
  · rw [hf0, rank_eq_iff_vecMul]
    constructor
    · intro h hb
      have := h ![(l₂ : ℂ), -1] (by
        ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
        rw [hb]; push_cast; ring)
      simpa using congrFun this 1
    · intro hb η hη
      have h1 := congrFun hη (Sum.inl 1)
      have h2 := congrFun hη (Sum.inr 0)
      simp [vecMul, dotProduct, Fin.sum_univ_two] at h1 h2
      have hb' : (b₂ : ℂ) - l₂ * b₁ ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hb
      have e0 : η 0 = -(l₂ * η 1) := by linear_combination -h1
      have e1 : η 1 * ((b₂ : ℂ) - l₂ * b₁) = 0 := by rw [e0] at h2; linear_combination h2
      have e1' : η 1 = 0 := (mul_eq_zero.mp e1).resolve_right hb'
      ext i; fin_cases i <;> simp [e0, e1']
  · rw [hfl, rank_eq_iff_vecMul]
    constructor
    · intro h hb
      have := h ![0, 1] (by
        ext (j | j) <;> fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hb])
      simpa using congrFun this 1
    · intro hb η hη
      have h1 := congrFun hη (Sum.inl 0)
      have h2 := congrFun hη (Sum.inr 0)
      simp [vecMul, dotProduct, Fin.sum_univ_two, hlC] at h1 h2
      simp only [h1, zero_mul, zero_add, mul_eq_zero, Complex.ofReal_eq_zero, hb,
        or_false] at h2
      ext i; fin_cases i <;> simp [h1, h2]

set_option linter.flexible false in
/-- `l13:ex:modal` (part: c, Jordan coordinates) Clause, verbatim: "In Jordan coordinates the
same two conditions become ``neither row of $\hat B$ vanishes,'' as in (a)." For
`A = [0, 1; 0, λ₂]`, `λ₂ ≠ 0`, `B = (b₁, b₂)ᵀ`, and any change of coordinates `M` with
`M⁻¹AM = diag(0, λ₂)`, `B̂ = M⁻¹B`: the row of `B̂` for the eigenvalue `0` is nonzero iff
`b₂ ≠ λ₂b₁` (the PBH test at `0`), and the row for `λ₂` is nonzero iff `b₂ ≠ 0` (the test
at `λ₂`).
DECISION: "Jordan coordinates" are those of any real invertible `M` with
`M⁻¹AM = diag(0, λ₂)` (the Jordan form, here diagonal, with the eigenvalues in this order);
a row of the `2 × 1` matrix `B̂` vanishes iff its entry is `0`. -/
theorem modal_example_c_jordan (l₂ b₁ b₂ : ℝ) (hl : l₂ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, l₂]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![b₁; b₂]
    ∀ M : Matrix (Fin 2) (Fin 2) ℝ, IsUnit M.det → M⁻¹ * A * M = Matrix.diagonal ![0, l₂] →
      ((M⁻¹ * B) 0 0 ≠ 0 ↔ b₂ ≠ l₂ * b₁) ∧ ((M⁻¹ * B) 1 0 ≠ 0 ↔ b₂ ≠ 0) := by
  intro A B M hM hJ
  have hAM : A * M = M * Matrix.diagonal ![0, l₂] := by
    rw [← hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM,
      Matrix.one_mul]
  have e10 := congrFun (congrFun hAM 0) 0
  have e11 := congrFun (congrFun hAM 1) 1
  have e01 := congrFun (congrFun hAM 0) 1
  simp [A, Matrix.mul_apply, Fin.sum_univ_two] at e10 e11 e01
  -- the columns of `M` are eigenvectors: `M 1 0 = 0` and `M 1 1 = λ₂ M 0 1`
  have hdet : M.det = M 0 0 * M 1 1 := by rw [det_fin_two, e10, mul_zero, sub_zero]
  have hd : M 0 0 * M 1 1 ≠ 0 := by rw [← hdet]; exact isUnit_iff_ne_zero.mp hM
  have h00 : M 0 0 ≠ 0 := left_ne_zero_of_mul hd
  have h11 : M 1 1 ≠ 0 := right_ne_zero_of_mul hd
  set y := M⁻¹ * B with hy
  have hMy : M * y = B := by rw [hy, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM,
    Matrix.one_mul]
  have r0 := congrFun (congrFun hMy 0) 0
  have r1 := congrFun (congrFun hMy 1) 0
  simp [B, Matrix.mul_apply, Fin.sum_univ_two, e10] at r0 r1
  have h01 : M 0 1 ≠ 0 := by
    intro h; rw [h, zero_mul] at e01; exact h11 e01
  have hy1 : y 1 0 = b₂ / M 1 1 := by field_simp; linarith
  have hy0 : M 0 0 * y 0 0 = b₁ - M 0 1 * (b₂ / M 1 1) := by rw [← hy1]; linarith
  constructor
  · rw [show M 1 1 = l₂ * M 0 1 by linarith] at hy0
    constructor
    · intro h hb
      apply h
      have : M 0 0 * y 0 0 = 0 := by
        rw [hy0, hb]; field_simp; ring
      exact (mul_eq_zero.mp this).resolve_left h00
    · intro hb h
      apply hb
      rw [h, mul_zero] at hy0
      field_simp at hy0
      linarith
  · rw [hy1, div_ne_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h11⟩⟩

/-- `l13:thm:main` (part: (i)–(v) and the Hurwitz clause) For any `T > 0` the following are
equivalent: (i) controllable on `[0, T]`; (ii) `W_c(0, T)` invertible; (iii)
`rank 𝒞(A, B) = n`; (iv) no left eigenvector `η` of `A` has `ηᵀB = 0`; (v)
`rank [λI - A, B] = n` for every `λ ∈ σ(A)`. When `A` is Hurwitz, each is also equivalent to
positive definiteness of the solution of `AW + WAᵀ = -BBᵀ`. Condition (vi) is
`controllability_tfae_jordan`. (Split from one statement so that (i)–(v) can
be proved while (vi) waits; together the two state exactly the approved six-item TFAE.)
DECISION: the Hurwitz clause is stated for every solution `W` of the Lyapunov equation
(it is unique). -/
theorem controllability_tfae (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      IsUnit (gramian A B T).det,
      (ctrbMatrix A B).rank = n,
      ¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ η ᵥ* toℂ A = μ • η ∧ η ᵥ* toℂ B = 0,
      ∀ μ ∈ spectrum ℂ (toℂ A),
        (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n] ∧
    (IsHurwitz A → ∀ W : Matrix (Fin n) (Fin n) ℝ, A * W + W * Aᵀ = -(B * Bᵀ) →
      (ControllableOn A B T ↔ W.PosDef)) :=
  LinearSystems.controllability_tfae A B T hT

/-- `l13:thm:main` (part: (vi)) For any `T > 0`: controllable on `[0, T]` iff (vi) for every
`λ ∈ σ(A)` the rows of `B̂ = M⁻¹B` at the last rows of the Jordan blocks for `λ` in a
Jordan form `J = M⁻¹AM` are linearly independent.
DECISION: (vi) is quantified over every Jordan form `M⁻¹AM` (`IsJordanForm`).
Uses `l04:thm:jordan` (Jordan canonical form, proved): the direction (vi) ⇒ (i) needs the
existence of a Jordan form (Mathlib has none), and the counting of blocks uses its part (i). -/
theorem controllability_tfae_jordan (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det → IsJordanForm (M⁻¹ * toℂ A * M) →
        ∀ μ ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
          (fun i : jordanLastRows (M⁻¹ * toℂ A * M) μ => (M⁻¹ * toℂ B) (i : Fin n)) :=
  LinearSystems.controllability_tfae_jordan A B T hT

/-! ### Discrete-time controllability -/

set_option linter.flexible false in
/-- `l13:ex:dtcart` `A = [1, 1; 0, 1]`, `B = (0, 1)ᵀ`, target `x(N) = (1, 0)ᵀ` from
`x(0) = 0`, energy `Σₜ u(t)²`. `N = 2`: `𝒞₂ = [0, 1; 1, 1]` is invertible, the input is
unique, `u(0) = 1`, `u(1) = -1`, energy `2`. `N = 3`: `𝒞₃ = [0, 1, 2; 1, 1, 1]` has a
one-dimensional null space; `𝒞₃𝒞₃ᵀ = [5, 3; 3, 3]`, `(𝒞₃𝒞₃ᵀ)⁻¹ = (1/6)[3, -3; -3, 5]`,
`(𝒞₃𝒞₃ᵀ)⁻¹(1, 0)ᵀ = (1/2, -1/2)ᵀ`; `𝒞₃ᵀ(1/2, -1/2)ᵀ` stacks `(u(2), u(1), u(0)) =
(-1/2, 0, 1/2)`; this input reaches the target with energy `1/2`, the least possible; one
extra step cuts the energy by a factor of four.
The closing comparison with the continuous cart is `dtcart_zoh_limit`.
DECISION: "the minimum-norm solution" is stated as: it reaches the target
and every input that reaches it in 3 steps has energy `≥ 1/2`; the factor four is the
ratio of the two stated energies. -/
theorem dtcart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C₂ := ctrbMatrixN A B 2
    let C₃ := ctrbMatrixN A B 3
    let u₃ : ℕ → Fin 1 → ℝ := fun t => if t = 0 then ![1 / 2] else if t = 2 then ![-1 / 2] else ![0]
    C₂.submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![0, 1; 1, 1] ∧
    IsUnit (C₂.submatrix id (fun k : Fin 2 => (k, (0 : Fin 1)))).det ∧
    (∀ u : ℕ → Fin 1 → ℝ, dtState A B 0 u 2 = ![1, 0] ↔ u 0 = ![1] ∧ u 1 = ![-1]) ∧
    (∀ u : ℕ → Fin 1 → ℝ, dtState A B 0 u 2 = ![1, 0] →
      ∑ t ∈ Finset.range 2, u t ⬝ᵥ u t = 2) ∧
    C₃.submatrix id (fun k : Fin 3 => (k, (0 : Fin 1))) = !![0, 1, 2; 1, 1, 1] ∧
    Module.finrank ℝ (LinearMap.ker C₃.mulVecLin) = 1 ∧
    C₃ * C₃ᵀ = !![5, 3; 3, 3] ∧
    (C₃ * C₃ᵀ)⁻¹ = (1 / 6 : ℝ) • !![3, -3; -3, 5] ∧
    (C₃ * C₃ᵀ)⁻¹ *ᵥ ![1, 0] = ![1 / 2, -1 / 2] ∧
    C₃ᵀ *ᵥ ![1 / 2, -1 / 2] = (fun p : Fin 3 × Fin 1 => ![-1 / 2, 0, 1 / 2] p.1) ∧
    (∀ k : Fin 3, (C₃ᵀ *ᵥ ![1 / 2, -1 / 2]) (k, 0) = u₃ (2 - (k : ℕ)) 0) ∧
    dtState A B 0 u₃ 3 = ![1, 0] ∧
    ∑ t ∈ Finset.range 3, u₃ t ⬝ᵥ u₃ t = 1 / 2 ∧
    (∀ u : ℕ → Fin 1 → ℝ, dtState A B 0 u 3 = ![1, 0] →
      1 / 2 ≤ ∑ t ∈ Finset.range 3, u t ⬝ᵥ u t) := by
  intro A B C₂ C₃ u₃
  have h2 : ∀ u : ℕ → Fin 1 → ℝ, dtState A B 0 u 2 = ![u 0 0, u 0 0 + u 1 0] := by
    intro u; ext i; fin_cases i <;>
      simp [dtState, A, B, dotProduct]
  have h3 : ∀ u : ℕ → Fin 1 → ℝ,
      dtState A B 0 u 3 = ![2 * u 0 0 + u 1 0, u 0 0 + u 1 0 + u 2 0] := by
    intro u; ext i; fin_cases i <;>
      simp [dtState, A, B, dotProduct, vecHead, vecTail]
    ring
  have hE : ∀ (u : ℕ → Fin 1 → ℝ) (t : ℕ), u t ⬝ᵥ u t = u t 0 ^ 2 := by
    intro u t; simp [dotProduct, sq]
  have hv : ∀ (v : Fin 1 → ℝ) (c : ℝ), v = ![c] ↔ v 0 = c := by
    intro v c; constructor
    · rintro rfl; rfl
    · intro h; ext i; fin_cases i; simpa using h
  have hC2 : C₂ = Matrix.of fun i (p : Fin 2 × Fin 1) => !![(0 : ℝ), 1; 1, 1] i p.1 := by
    ext i ⟨k, l⟩; fin_cases i <;> fin_cases k <;> fin_cases l <;>
      simp [C₂, ctrbMatrixN, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hC3 : C₃ = Matrix.of fun i (p : Fin 3 × Fin 1) => !![(0 : ℝ), 1, 2; 1, 1, 1] i p.1 := by
    ext i ⟨k, l⟩; fin_cases i <;> fin_cases k <;> fin_cases l <;>
      simp [C₃, ctrbMatrixN, A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hP : C₃ * C₃ᵀ = !![5, 3; 3, 3] := by
    rw [hC3]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num
  have hI : (C₃ * C₃ᵀ)⁻¹ = (1 / 6 : ℝ) • !![3, -3; -3, 5] := by
    rw [hP]; apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hT : C₃ᵀ *ᵥ ![1 / 2, -1 / 2] = (fun p : Fin 3 × Fin 1 => ![-1 / 2, 0, 1 / 2] p.1) := by
    rw [hC3]; ext ⟨k, l⟩; fin_cases k <;> fin_cases l <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hS : C₂.submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![0, 1; 1, 1] := by
    rw [hC2]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hS, by rw [hS]; simp [det_fin_two_of], fun u => ?_, fun u hu => ?_, ?_, ?_, hP, hI,
    by rw [hI]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num,
    hT, fun k => ?_, ?_, ?_, fun u hu => ?_⟩
  · rw [h2, hv, hv]
    constructor
    · intro h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp at e0 e1
      exact ⟨e0, by linarith⟩
    · rintro ⟨e0, e1⟩
      ext i; fin_cases i <;> simp [e0, e1]
  · rw [h2] at hu
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    simp at e0 e1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hE]
    have : u 1 0 = -1 := by linarith
    rw [e0, this]; norm_num
  · rw [hC3]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hrange : LinearMap.range C₃.mulVecLin = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun y => ⟨fun p => ![y 1 - y 0, y 0, 0] p.1, ?_⟩
      rw [hC3]; ext i; fin_cases i <;>
        simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h := LinearMap.finrank_range_add_finrank_ker C₃.mulVecLin
    rw [hrange, finrank_top] at h
    simp at h
    omega
  · rw [hT]; fin_cases k <;> simp [u₃]
  · rw [h3]; ext i; fin_cases i <;> simp [u₃]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hE]; simp [u₃]; norm_num
  · rw [h3] at hu
    have e0 := congrFun hu 0
    have e1 := congrFun hu 1
    simp at e0 e1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hE]
    nlinarith [sq_nonneg (u 0 0 - 1 / 2), sq_nonneg (u 1 0), sq_nonneg (u 2 0 + 1 / 2)]

/-- `l13:ex:dtcart` (part: the limit) Clause, verbatim: "The pattern of
Example~\ref{l13:ex:cartinput}, energy $12/T^3$ for the continuous cart, is the limit of the
same computation for the zero-order-hold cart, whose energies for this target coincide with
these at unit period, as the number of steps grows (Exercise~\ref{l13:prob:dtenergy})."
The zero-order-hold cart with period `h` is `A_h = [1, h; 0, 1]`, `B_h = (h²/2, h)ᵀ` (as in
the exercise); `E(h, N)` is the least energy `Σ_{k<N} u(k)²` of an input sequence bringing
`x(0) = 0` to `x(N) = (1, 0)ᵀ`. Claims: at unit period its energies are those of this
example (`2` in two steps, `1/2` in three); and for fixed `T > 0`, with `h = T/N`,
`h·E(h, N)` tends, as `N → ∞`, to the energy of the continuous cart's minimum-energy input
on `[0, T]` (`12/T³`, `l13:ex:cartinput`).
DECISION: "least energy" is the infimum over all input sequences reaching the target
(`sInf`; the set is nonempty for `N ≥ 2` and bounded below by `0`, so it is a genuine
minimum there; `N < 2` does not affect the limit).
DECISION: "the limit of the same computation" is the Riemann-sum scaling `h·E(h, N)` with
`h = T/N` of Exercise `l13:prob:dtenergy`(b).
DECISION: "coincide with these" is stated for the two energies of this example (`N = 2, 3`),
not for every `N`. -/
theorem dtcart_zoh_limit :
    let Ah : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun h => !![1, h; 0, 1]
    let Bh : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun h => !![h ^ 2 / 2; h]
    let E : ℝ → ℕ → ℝ := fun h N =>
      sInf ((fun u : ℕ → Fin 1 → ℝ => ∑ k ∈ Finset.range N, u k ⬝ᵥ u k) ''
        {u | dtState (Ah h) (Bh h) 0 u N = ![1, 0]})
    E 1 2 = 2 ∧ E 1 3 = 1 / 2 ∧
    ∀ T : ℝ, 0 < T →
      Tendsto (fun N : ℕ => (T / N) * E (T / N) N) atTop
        (𝓝 (energy T (minEnergyInput !![0, 1; 0, 0] !![0; 1] T ![1, 0]))) := by
  intro Ah Bh E
  have hE : ∀ {h : ℝ}, 0 < h → ∀ {N : ℕ}, 2 ≤ N → E h N = 12 / (h ^ 4 * N * ((N : ℝ) ^ 2 - 1)) :=
    fun hh _ hN => zoh_minEnergy hh hN
  refine ⟨by rw [hE one_pos le_rfl]; norm_num, by rw [hE one_pos (by norm_num)]; norm_num,
    fun T hT => ?_⟩
  rw [energy_minEnergyInput _ _ T (cart_gramian_isUnit hT), cart_gramian_inv hT]
  have hlim : Tendsto (fun N : ℕ => 12 / (T ^ 3 * (1 - ((N : ℝ)⁻¹) ^ 2))) atTop
      (𝓝 (12 / (T ^ 3 * (1 - 0 ^ 2)))) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_inv_atTop_nhds_zero_nat).pow 2))) (by positivity)
  have hval : 12 / (T ^ 3 * (1 - 0 ^ 2)) = ![(1 : ℝ), 0] ⬝ᵥ
      (!![12 / T ^ 3, -6 / T ^ 2; -6 / T ^ 2, 4 / T] *ᵥ ![1, 0]) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hval]
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩)
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  beta_reduce
  rw [hE (div_pos hT hNp) hN]
  field_simp

/-! ### Further assertions of results the proved file covers

The first part of this file covers these labels, but not these assertions inside them. -/

/-- `l13:def:gramian` (part: the two forms) Clause, verbatim: "$W_c(0, T) = \int_0^T
e^{A(T-\tau)}BB^\T e^{A^\T(T-\tau)}\,d\tau = \int_0^T e^{At}BB^\T e^{A^\T t}\,dt$, the second form
by the substitution $t = T - \tau$." The approved `gramian` is the second form; this states
that it equals the first.
DECISION: for every real `T` (the substitution is valid for every `T`); entrywise. -/
theorem gramian_eq_shifted (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    gramian A B T =
      Matrix.of fun i j => ∫ τ in (0)..T, (expm A (T - τ) * B * Bᵀ * (expm A (T - τ))ᵀ) i j :=
  LinearSystems.gramian_eq_shifted A B T

/-- `l13:thm:gramian` (part: invertible, reachable set, orthogonal complement) The approved
`controllableOn_iff_gramian_posDef` states "controllable iff `W_c(0, T) > 0`". The theorem
also says: controllable iff `W_c(0, T)` is invertible; "the set of states reachable from the
origin at time $T$ is $\RR(\mathcal L_r) = \RR(W_c(0, T))$, and its orthogonal complement is
$\nullspace(W_c(0, T)) = \{z : z^\T e^{At}B = 0 \text{ for all } t \in [0, T]\}$".
DECISION: invertible = `IsUnit det`; `𝓡(𝓛_r)` is the image of the admissible inputs under
`reachOp`; `⊥` is with respect to the dot product. -/
theorem gramian_test_parts (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ControllableOn A B T ↔ IsUnit (gramian A B T).det) ∧
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) ∧
    {z : Fin n → ℝ | ∀ x ∈ {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x},
      x ⬝ᵥ z = 0} = (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.ker (gramian A B T).mulVecLin : Set (Fin n → ℝ)) =
      {z | ∀ t ∈ Set.Icc 0 T, z ᵥ* (expm A t * B) = 0} :=
  LinearSystems.gramian_test_parts A B T hT

/-- `l13:cor:reachable` (part: null spaces, reachable set, dimension) The approved
`range_gramian_eq_range_ctrb` states `𝓡(W_c(0, T)) = 𝓡(𝒞)`. The corollary also says
"$\nullspace(W_c(0, T)) = \nullspace(\CC^\T)$", and "The set of states reachable from the
origin, at any positive time, is the column space of the controllability matrix, and
$\vdim\RR(\CC) = \rank\,\CC$". -/
theorem reachable_parts (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T : ℝ, 0 < T →
      LinearMap.ker (gramian A B T).mulVecLin = LinearMap.ker (ctrbMatrix A B)ᵀ.mulVecLin ∧
      {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
        (LinearMap.range (ctrbMatrix A B).mulVecLin : Set (Fin n → ℝ))) ∧
    Module.finrank ℝ (LinearMap.range (ctrbMatrix A B).mulVecLin) = (ctrbMatrix A B).rank :=
  LinearSystems.reachable_parts A B

/-- `l13:thm:pbhrank` (part: every `s ∈ ℂ`) The approved `controllableOn_iff_pbh_rank` is the
eigenvalue form ("It suffices to check the eigenvalues"). The theorem's main clause:
"controllable if and only if $\rank [sI - A, B] = n$ for every $s \in \C$".
Same convention as the approved statement: controllable on a fixed `[0, T]`, `T > 0`. -/
theorem pbh_rank_all (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n :=
  LinearSystems.pbh_rank_all A B T hT

/-- `l13:ex:cartgramian` (part: the computation) The approved `cart_gramian` states the
formula for `W_c(0, T)`. The example also says: `A² = 0`, `e^{At} = I + At = [1, t; 0, 1]`,
`e^{At}B = (t, 1)ᵀ`, `det W_c(0, T) = T⁴/3 - T⁴/4 = T⁴/12 > 0` for every `T > 0`, the cart is
controllable on every interval, `W_c(0, T)⁻¹ = [12/T³, -6/T²; -6/T², 4/T]`, and at `T = 1`
the Gramian is `[1/3, 1/2; 1/2, 1]`.
DECISION: the identification with the matrix `𝓛𝓛^*` of Example `l03:ex:minenergy` (another
chapter) is stated by its value. -/
theorem cartGramian_parts :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    A ^ 2 = 0 ∧
    (∀ t : ℝ, expm A t = 1 + t • A) ∧
    (∀ t : ℝ, expm A t = !![1, t; 0, 1]) ∧
    (∀ t : ℝ, expm A t * B = !![t; 1]) ∧
    gramian A B 1 = !![1 / 3, 1 / 2; 1 / 2, 1] ∧
    ∀ T : ℝ, 0 < T →
      (gramian A B T).det = T ^ 4 / 3 - T ^ 4 / 4 ∧
      (gramian A B T).det = T ^ 4 / 12 ∧
      0 < (gramian A B T).det ∧
      ControllableOn A B T ∧
      (gramian A B T)⁻¹ = !![12 / T ^ 3, -6 / T ^ 2; -6 / T ^ 2, 4 / T] := by
  intro A B
  have hW : ∀ T, gramian A B T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := cart_gramian
  have hdet : ∀ T, (gramian A B T).det = T ^ 4 / 12 := by
    intro T; rw [hW, det_fin_two_of]; ring
  refine ⟨?_, fun t => ?_, expm_cart, fun t => ?_, by rw [hW]; norm_num, fun T hT => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [expm_cart]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · rw [expm_cart]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  · have hpos : 0 < (gramian A B T).det := by rw [hdet]; positivity
    refine ⟨by rw [hdet]; ring, hdet T, hpos,
      (controllableOn_iff_isUnit_det A B hT).mpr (isUnit_iff_ne_zero.mpr hpos.ne'), ?_⟩
    rw [hW]
    apply Matrix.inv_eq_right_inv
    have hT0 : T ≠ 0 := hT.ne'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

set_option linter.flexible false in
/-- `l13:ex:cartgramian` (part: scaling as `T → 0`) Clause, verbatim: "Note the scaling: as
$T \to 0$ the entries of $W_c(0, T)$ vanish like $T^3$, $T^2$ and $T$, and those of the
inverse blow up correspondingly. The Gramian never becomes singular". The informal "but it
becomes badly conditioned" is excluded (remark).
DECISION: "vanish like `Tᵏ`" is: the entry tends to `0`, and the entry divided by `Tᵏ` has a
nonzero limit, as `T → 0⁺`; "blow up correspondingly" is: the inverse's entry times `Tᵏ` has
a nonzero limit, and its absolute value tends to `∞`; `k = 3` for the `(1,1)` entry, `2` for
the off-diagonal entries, `1` for the `(2,2)` entry. "Never becomes singular" is `det ≠ 0`
for every `T > 0`. -/
theorem cartGramian_scaling :
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun T => gramian !![0, 1; 0, 0] !![0; 1] T
    (∀ i j : Fin 2, Tendsto (fun T => W T i j) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun T => W T 0 0 / T ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) ∧
    Tendsto (fun T => W T 0 1 / T ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun T => W T 1 0 / T ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) ∧
    Tendsto (fun T => W T 1 1 / T) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun T => T ^ 3 * (W T)⁻¹ 0 0) (𝓝[>] 0) (𝓝 12) ∧
    Tendsto (fun T => T ^ 2 * (W T)⁻¹ 0 1) (𝓝[>] 0) (𝓝 (-6)) ∧
    Tendsto (fun T => T ^ 2 * (W T)⁻¹ 1 0) (𝓝[>] 0) (𝓝 (-6)) ∧
    Tendsto (fun T => T * (W T)⁻¹ 1 1) (𝓝[>] 0) (𝓝 4) ∧
    (∀ i j : Fin 2, Tendsto (fun T => |(W T)⁻¹ i j|) (𝓝[>] 0) atTop) ∧
    ∀ T : ℝ, 0 < T → (W T).det ≠ 0 := by
  intro W
  have hW : ∀ T, W T = !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := fun T => cart_gramian T
  have hpos : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T := self_mem_nhdsWithin
  have hinv : ∀ᶠ T in 𝓝[>] (0 : ℝ), 0 < T ∧
      (W T)⁻¹ = !![12 / T ^ 3, -6 / T ^ 2; -6 / T ^ 2, 4 / T] :=
    hpos.mono fun T hT => ⟨hT, cart_gramian_inv hT⟩
  have key : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) :=
    fun f hf h0 => tendsto_nhdsWithin_of_tendsto_nhds (by simpa [h0] using hf.tendsto 0)
  refine ⟨fun i j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun T hT => (cart_gramian_isUnit hT).ne_zero⟩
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
  intro i j
  fin_cases i <;> fin_cases j
  · exact (tendsto_abs_div_pow_nhdsGT (c := 12) (k := 3) (by norm_num) (by norm_num)).congr'
      (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
  · exact (tendsto_abs_div_pow_nhdsGT (c := -6) (k := 2) (by norm_num) (by norm_num)).congr'
      (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
  · exact (tendsto_abs_div_pow_nhdsGT (c := -6) (k := 2) (by norm_num) (by norm_num)).congr'
      (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)
  · exact (tendsto_abs_div_pow_nhdsGT (c := 4) (k := 1) (by norm_num) (by norm_num)).congr'
      (hinv.mono fun T ⟨_, h⟩ => by beta_reduce; rw [h]; simp)

/-!
## Time-varying systems (§13.8)

The general results call their library
copies (`Structure/Controllability`).
-/

/-- `l13:def:ltv` Controllability on `[t₀, t₁]` of `ẋ = A(t)x + B(t)u`, unfolded: for every
`x(t₀)` and every `x(t₁)` there is an input `u`, piecewise continuous on `[t₀, t₁]`, with
`x(t₁) = Φ(t₁, t₀)x(t₀) + ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)u(τ) dτ`.
DECISION: the definition is `LTVControllableOn`; the book's piecewise continuity of
`A(·)`, `B(·)` is not needed to unfold it and is a hypothesis of the theorems that use it. -/
theorem ltvControllableOn_iff_formula (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ) :
    LTVControllableOn A B t₀ t₁ ↔
      ∀ x₀ x₁ : Fin n → ℝ, ∃ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u ∧
        x₁ = stm A t₁ t₀ *ᵥ x₀ + ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ) :=
  LinearSystems.ltvControllableOn_iff_formula A B t₀ t₁

/-- `l13:thm:ltv` (part: Gramian test) `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]` iff
`W_c(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)B(τ)ᵀΦ(t₁, τ)ᵀ dτ` is invertible.
DECISION: `A(·)`, `B(·)` piecewise continuous on `[t₀, t₁]` (l13:def:ltv), `t₀ < t₁`;
invertible = `IsUnit det`. -/
theorem ltvControllableOn_iff_ltvGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) :
    LTVControllableOn A B t₀ t₁ ↔ IsUnit (ltvGramian A B t₀ t₁).det :=
  LinearSystems.ltvControllableOn_iff_ltvGramian A B ht hA hB

/-- `l13:thm:ltv` (part: minimum energy) If the system is controllable on `[t₀, t₁]`, then with
`z = x(t₁) - Φ(t₁, t₀)x(t₀)` the input `u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c(t₀, t₁)⁻¹z` (`t₀ ≤ t ≤ t₁`) is
piecewise continuous on `[t₀, t₁]`, transfers `x(t₀)` to `x(t₁)`, has energy `zᵀW_c(t₀, t₁)⁻¹z`,
and every piecewise continuous input that transfers `x(t₀)` to `x(t₁)` uses at least as much
energy.
DECISION: energy `∫_{t₀}^{t₁} u(t)ᵀu(t) dt` (a dot product); "the minimum-energy input" is stated
as in `minEnergy` (l13:thm:minenergy): `u⋆` is admissible, steers, and no admissible steering input
uses less energy. -/
theorem ltv_minEnergy (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    let E : (ℝ → Fin m → ℝ) → ℝ := fun u => ∫ t in t₀..t₁, u t ⬝ᵥ u t
    IsPiecewiseContinuousOn (Set.Icc t₀ t₁) uStar ∧ ltvFinalState A B t₀ t₁ x₀ uStar = x₁ ∧
      E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) ∧
      ∀ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
        ltvFinalState A B t₀ t₁ x₀ u = x₁ → E uStar ≤ E u :=
  LinearSystems.ltv_minEnergy A B ht hA hB hc x₀ x₁

/-- `l13:thm:ltv` (part: the least-energy input is unique) Under the hypotheses of `ltv_minEnergy`,
every input piecewise continuous on `[t₀, t₁]` that transfers `x(t₀)` to `x(t₁)` with the same
energy as `u⋆` equals `u⋆` on `[t₀, t₁]` except at finitely many points.
DECISION: the LTV analogue of `minEnergy_unique`;
"almost everywhere" becomes "except at finitely many points" for piecewise continuous inputs. -/
theorem ltv_minEnergy_unique (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) (hc : LTVControllableOn A B t₀ t₁)
    (x₀ x₁ : Fin n → ℝ) :
    let W := ltvGramian A B t₀ t₁
    let z := x₁ - stm A t₁ t₀ *ᵥ x₀
    let uStar : ℝ → Fin m → ℝ := fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ (W⁻¹ *ᵥ z))
    let E : (ℝ → Fin m → ℝ) → ℝ := fun u => ∫ t in t₀..t₁, u t ⬝ᵥ u t
    ∀ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
      ltvFinalState A B t₀ t₁ x₀ u = x₁ → E u = E uStar →
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S → u t = uStar t :=
  LinearSystems.ltv_minEnergy_unique A B ht hA hB hc x₀ x₁

/-- `l13:ex:ltvrescue` `A(t) = 0`, `B(t) = (1, t)ᵀ`. Every frozen pair `(0, B(t̄))` is
uncontrollable (on every `[0, T]`, `T > 0`): from any `x(0)` the state moves only along the line
spanned by `B(t̄)`. Yet `Φ(t₁, τ) = I`, `W_c(t₀, t₁) = [t₁ - t₀, (t₁² - t₀²)/2; (t₁² - t₀²)/2,
(t₁³ - t₀³)/3]`, `det W_c(t₀, t₁) = (t₁ - t₀)⁴/12 > 0` for `t₁ > t₀`, and the system is
controllable on every interval. On `[0, T]` this is the cart Gramian (l13:ex:cartgramian) with the
coordinates exchanged, and `q = tx₁ - x₂`, `v = x₁` turn the system into the cart
`q̇ = v`, `v̇ = u`.
DECISION: frozen uncontrollability is `¬ ControllableOn 0 B(t̄) T` for every `T > 0`; "moves only
along the line" is `x(T) - x(0) ∈ span{B(t̄)}` for every input; the change of variables is
stated pointwise: wherever `ẋ(t) = B(t)u(t)`, `(q, v)` has derivative `[0 1; 0 0](q, v) +
(0, 1)u(t)`; "every interval" is every `[t₀, t₁]` with `t₀ < t₁`. -/
theorem ltvrescue_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t => !![1; t]
    (∀ tb T : ℝ, 0 < T → ¬ ControllableOn (0 : Matrix (Fin 2) (Fin 2) ℝ) (B tb) T) ∧
    (∀ (tb T : ℝ) (x₀ : Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
      finalState (0 : Matrix (Fin 2) (Fin 2) ℝ) (B tb) T x₀ u - x₀ ∈
        Submodule.span ℝ {fun i => B tb i 0}) ∧
    (∀ t τ : ℝ, stm A t τ = 1) ∧
    (∀ t₀ t₁ : ℝ, ltvGramian A B t₀ t₁ =
      !![t₁ - t₀, (t₁ ^ 2 - t₀ ^ 2) / 2; (t₁ ^ 2 - t₀ ^ 2) / 2, (t₁ ^ 3 - t₀ ^ 3) / 3]) ∧
    (∀ t₀ t₁ : ℝ, (ltvGramian A B t₀ t₁).det = (t₁ - t₀) ^ 4 / 12) ∧
    (∀ t₀ t₁ : ℝ, t₀ < t₁ → 0 < (ltvGramian A B t₀ t₁).det) ∧
    (∀ t₀ t₁ : ℝ, t₀ < t₁ → LTVControllableOn A B t₀ t₁) ∧
    (∀ T : ℝ, ltvGramian A B 0 T =
      !![0, 1; 1, 0] * gramian !![0, 1; 0, 0] !![0; 1] T * !![0, 1; 1, 0]) ∧
    ∀ (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ) (t : ℝ), HasDerivAt x (B t *ᵥ u t) t →
      HasDerivAt (fun s => ![s * x s 0 - x s 1, x s 0])
        (!![0, 1; 0, 0] *ᵥ ![t * x t 0 - x t 1, x t 0] + !![0; 1] *ᵥ u t) t := by
  intro A B
  have hstm : ∀ t τ : ℝ, stm A t τ = 1 := fun t τ => stm_const_zero t τ
  have hBc : Continuous B := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> first | exact continuous_const | exact continuous_id
  have hexp : ∀ s, expm (0 : Matrix (Fin 2) (Fin 2) ℝ) s = 1 := fun s => by simp [expm]
  have hspan : ∀ (tb T : ℝ) (x₀ : Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
      finalState (0 : Matrix (Fin 2) (Fin 2) ℝ) (B tb) T x₀ u - x₀ ∈
        Submodule.span ℝ {fun i => B tb i 0} := by
    intro tb T x₀ u
    have e : ∀ v : Fin 1 → ℝ, B tb *ᵥ v = v 0 • (fun i => B tb i 0) := by
      intro v; ext i; simp [mulVec, dotProduct, mul_comm]
    simp only [finalState, hexp, one_mulVec, add_sub_cancel_left, e]
    rw [intervalIntegral.integral_smul_const]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hG : ∀ t₀ t₁ : ℝ, ltvGramian A B t₀ t₁ =
      !![t₁ - t₀, (t₁ ^ 2 - t₀ ^ 2) / 2; (t₁ ^ 2 - t₀ ^ 2) / 2, (t₁ ^ 3 - t₀ ^ 3) / 3] := by
    intro t₀ t₁
    have hint : ∀ τ : ℝ, stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ = !![1, τ; τ, τ ^ 2] := by
      intro τ; rw [hstm]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ltvGramian, hint, integral_pow]
    ring
  have hdet : ∀ t₀ t₁ : ℝ, (ltvGramian A B t₀ t₁).det = (t₁ - t₀) ^ 4 / 12 := by
    intro t₀ t₁; rw [hG, det_fin_two_of]; ring
  have hpos : ∀ t₀ t₁ : ℝ, t₀ < t₁ → 0 < (ltvGramian A B t₀ t₁).det := by
    intro t₀ t₁ h; rw [hdet]; have : 0 < t₁ - t₀ := sub_pos.2 h; positivity
  refine ⟨fun tb T _ hc => ?_, hspan, hstm, hG, hdet, hpos, fun t₀ t₁ h => ?_, fun T => ?_,
    fun x u t hx => ?_⟩
  · obtain ⟨u, -, hu⟩ := hc 0 ![-tb, 1]
    have := hspan tb T 0 u
    rw [hu, sub_zero, Submodule.mem_span_singleton] at this
    obtain ⟨c, hc⟩ := this
    have h0 : c = -tb := by simpa [B] using congrFun hc 0
    have h1 : c * tb = 1 := by simpa [B] using congrFun hc 1
    subst h0
    nlinarith [sq_nonneg tb]
  · rw [ltvControllableOn_iff_ltvGramian A B h
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      (isPiecewiseContinuousOn_of_continuousOn hBc.continuousOn)]
    exact isUnit_iff_ne_zero.2 (hpos t₀ t₁ h).ne'
  · rw [hG, cart_gramian]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have h0 := hasDerivAt_pi.1 hx 0
    have h1 := hasDerivAt_pi.1 hx 1
    refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simp only [Matrix.cons_val_zero]
      refine (((hasDerivAt_id' t).mul h0).sub h1).congr_deriv ?_
      simp [B, mulVec, dotProduct]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      refine h0.congr_deriv ?_
      simp [B, mulVec, dotProduct]

/-- `l13:ex:ltvinterval` `A(t) = 0`, `B(t) = e₁` for `t < 1` and `B(t) = e₂` for `t ≥ 1`:
`W_c(0, 1) = diag(1, 0)`, not controllable on `[0, 1]`; `W_c(0, 2) = diag(1, 1)`, controllable on
`[0, 2]`; `W_c(1, 2) = diag(0, 1)`, not controllable on `[1, 2]`.
DECISION: the book defines `B` for `t ≥ 0`; for `t < 0` it is `e₁` (it plays no role). -/
theorem ltvinterval_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let B : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t => if t < 1 then !![1; 0] else !![0; 1]
    ltvGramian A B 0 1 = Matrix.diagonal ![1, 0] ∧ ¬ LTVControllableOn A B 0 1 ∧
    ltvGramian A B 0 2 = Matrix.diagonal ![1, 1] ∧ LTVControllableOn A B 0 2 ∧
    ltvGramian A B 1 2 = Matrix.diagonal ![0, 1] ∧ ¬ LTVControllableOn A B 1 2 := by
  intro A B
  have hB : ∀ I, IsPiecewiseContinuousOn I B := fun I => isPiecewiseContinuousOn_ite_lt I 1 _ _
  have hA : ∀ I, IsPiecewiseContinuousOn I A := fun I =>
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hint : ∀ t₁ τ : ℝ, stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ =
      if τ < 1 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1] := by
    intro t₁ τ
    rw [stm_const_zero]
    split_ifs <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, *, Matrix.mul_apply, vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two]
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
  have hG : ∀ a b : ℝ, ltvGramian A B a b = Matrix.of fun i j =>
      ∫ τ in a..b, if τ < 1 then Matrix.diagonal ![(1 : ℝ), 0] i j
        else Matrix.diagonal ![(0 : ℝ), 1] i j := by
    intro a b
    ext i j
    simp only [ltvGramian, Matrix.of_apply, hint]
    congr 1; funext τ; split_ifs <;> rfl
  have g01 : ltvGramian A B 0 1 = Matrix.diagonal ![1, 0] := by
    rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp [J01]
  have g02 : ltvGramian A B 0 2 = Matrix.diagonal ![1, 1] := by
    rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp [J02]
  have g12 : ltvGramian A B 1 2 = Matrix.diagonal ![0, 1] := by
    rw [hG]; ext i j; fin_cases i <;> fin_cases j <;> simp [J12]
  refine ⟨g01, ?_, g02, ?_, g12, ?_⟩
  · rw [ltvControllableOn_iff_ltvGramian A B zero_lt_one (hA _) (hB _), g01]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · rw [ltvControllableOn_iff_ltvGramian A B zero_lt_two (hA _) (hB _), g02]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · rw [ltvControllableOn_iff_ltvGramian A B one_lt_two (hA _) (hB _), g12]
    simp [Matrix.det_diagonal, Fin.prod_univ_two]

end LinearSystemsBook.Ch13

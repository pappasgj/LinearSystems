/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 18 (Observers and Output Feedback)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label. The
definitions new with them, approved too and in the library: `IsStateObserver` (module
`Estimation/Observers`), `obsSlidingGramian` and `weightedObsSlidingGramian` (module
`Structure/Observability`) and `IsStabilizingObserverController` (module
`Feedback/OutputFeedback`).

Standing assumption (l18:standing:23): `ẋ = Ax + Bu`, `y = Cx`, `x(t) ∈ ℝⁿ`, `u(t) ∈ ℝᵐ`,
`y(t) ∈ ℝᵖ`; real matrices `A : Matrix (Fin n) (Fin n) ℝ`, `B : Matrix (Fin n) (Fin m) ℝ`,
`C : Matrix (Fin p) (Fin n) ℝ`. Conventions (Ch. 17's, approved, used by duality):
- "observable" without a horizon is `∀ T, 0 < T → ObservableOn A C T` (approved
  `conv-observable`); "controllable" likewise; discrete-time "observable" is the rank condition
  `rank 𝒪(A, C) = n` (the dual of Ch. 17's discrete-time `rank 𝒞(A, B) = n`);
- an observer gain is `L : Matrix (Fin n) (Fin p) ℝ`; the error matrix is `A - L * C`;
  "`det(λI - A + LC) = χ_d(λ)`" is the polynomial identity `(A - L * C).charpoly = χd`, with
  `χd : ℝ[X]`, `χd.Monic`, `χd.natDegree = n`; `χ_d(A)` is `Polynomial.aeval A χd`;
- eigenvalues over `ℂ` (`spectrum ℂ (toℂ M)`, approved `conv-eigenvalues`); "the spectrum
  `{μ₁, …, μₙ}` counted with multiplicity" is `(toℂ M).charpoly = ∏ i, (X - C (μ i))`, the
  multiset a list `μ : Fin n → ℂ` with the approved `IsConjClosed` (approved
  `conv-eigenvalue-lists`, as in Ch. 17);
- a single output `p = 1` is a row `c : Matrix (Fin 1) (Fin n) ℝ`; its square observability matrix
  `𝒪 = [cᵀ; cᵀA; …; cᵀA^{n-1}]` is the approved `obsMatrix A c` with its rows `(i, 0)` read as
  `Fin n`; `e_n` is the approved `ccfB 1` (as Ch. 17);
- signals start at `0`: inputs are piecewise continuous (approved `IsPiecewiseContinuous`) and
  solutions are the approved `IsCTSolutionOn` (Ch. 7); the observer's input `(u, y)` is
  `Sum.elim u y : Fin m ⊕ Fin p → ℝ` with input matrix `Matrix.fromCols B L`;
- `W̄_{o,T} = ∫_0^T e^{-Aᵀτ}CᵀCe^{-Aτ} dτ` is the approved `obsGramian (-A) C T`;
- the observability decomposition is by index ranges (approved `IsObsvBasis`, `blk`, `rowsOf`,
  `colsOf`, `idxSet`, as Ch. 15 and Ch. 17's `l17:thm:stab`);
- time-varying coefficients are continuous on `ℝ` (§18.5.1, "`A(·)`, `B(·)`, `C(·)` continuous");
  `Φ` is the approved `stm`; error solutions are the approved `IsLTVSolutionOn`; the Loewner order
  `ηI ≤ W ≤ ρI` is `PosSemidef` of the differences (as the approved `IsUniformlyControllable`);
- closed loops of dimension `n + q` are indexed by `Fin n ⊕ Fin q` (`Matrix.fromBlocks`) and
  re-indexed by `finSumFinEquiv` where `toℂ`, `IsHurwitz` need `Fin (n + q)`;
- approximations `≈` to half a unit in the last printed digit (approved `conv-approx`).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Asymptotics
open scoped Matrix Polynomial
open Polynomial (X)

namespace LinearSystemsBook.Ch18

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 18.1 The state estimation problem -/

/-- `l18:def:observer` A state observer for `ẋ = Ax + Bu`, `y = Cx` is a dynamical system with
inputs `u(t)`, `y(t)` and state `x̂(t) ∈ ℝⁿ` such that, for every plant initial state `x(0)`, every
observer initial state `x̂(0)` and every input `u(·)`, `‖x̂(t) - x(t)‖₂ → 0` as `t → ∞`; the signal
`e(t) = x̂(t) - x(t)` is the estimation error.
DECISION: the observer is a linear time-invariant system `x̂' = Fx̂ + G(u, y)` (approved
`IsStateObserver`: the only observers the chapter uses); the definition is stated as the unfolding
of the approved predicate; "the estimation error" is a name (no claim). -/
theorem observer_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m ⊕ Fin p) ℝ) :
    IsStateObserver A B C F G ↔
      ∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ), IsPiecewiseContinuous 0 u →
        IsCTSolutionOn A B 0 u x →
        IsCTSolutionOn F G 0 (fun t => Sum.elim (u t) (C *ᵥ x t)) xh →
        Tendsto (fun t => Real.sqrt ((xh t - x t) ⬝ᵥ (xh t - x t))) atTop (𝓝 0) :=
  LinearSystems.isStateObserver_iff A B C F G

/-! ### 18.2 The Luenberger observer -/

/-- `l18:def:luenberger` The Luenberger observer with gain `L ∈ ℝ^{n×p}` is
`x̂' = Ax̂ + Bu + L(y - ŷ)`, `ŷ = Cx̂`, started from an arbitrary `x̂(0)`.
DECISION: the definition (a naming) is given content by writing the observer as the linear system
`x̂' = (A - LC)x̂ + [B L](u, y)` that `IsStateObserver` takes: for every input `u`, every output
signal `y` and every `x̂`, `x̂` solves the book's equation (input `(u, y - Cx̂)` through `[B L]`)
iff
it solves `x̂' = (A - LC)x̂ + [B L](u, y)` (approved `IsCTSolutionOn`, from `0`, any `x̂(0)`). -/
theorem luenberger_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) (u : ℝ → Fin m → ℝ)
    (y : ℝ → Fin p → ℝ) (xh : ℝ → Fin n → ℝ) :
    IsCTSolutionOn A (Matrix.fromCols B L) 0 (fun t => Sum.elim (u t) (y t - C *ᵥ xh t)) xh ↔
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0 (fun t => Sum.elim (u t) (y t)) xh :=
  LinearSystems.isCTSolutionOn_luenberger_iff A B C L u y xh

/-- `l18:pro:error` For the Luenberger observer the estimation error `e = x̂ - x` satisfies
`ė = (A - LC)e`, independently of `u` and `x`; hence `e(t) = e^{(A - LC)t}e(0)`, and the observer
is a state observer iff `A - LC` is Hurwitz.
DECISION: `ė = (A - LC)e` holds at every `t ≥ 0` (one-sided at `0`), also where `u` jumps;
"independently of `u` and `x`" is the form of the claim (any input, any plant solution). -/
theorem error_dynamics (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (u : ℝ → Fin m → ℝ) (x xh : ℝ → Fin n → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x →
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
        (fun t => Sum.elim (u t) (C *ᵥ x t)) xh →
      (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => xh s - x s) ((A - L * C) *ᵥ (xh t - x t))
        (Set.Ici 0) t) ∧
      ∀ t, 0 ≤ t → xh t - x t = expm (A - L * C) t *ᵥ (xh 0 - x 0)) ∧
    (IsStateObserver A B C (A - L * C) (Matrix.fromCols B L) ↔ IsHurwitz (A - L * C)) :=
  LinearSystems.luenberger_error_dynamics A B C L

namespace CartEx



variable {n m p : ℕ}



/-- Helper (l18:ex:cart): `(d/dt)(e^{-2t}(a + bt)) = e^{-2t}(b - 2(a + bt))`. -/
theorem cartex_hd (a b t : ℝ) :
    HasDerivAt (fun s => Real.exp (-2 * s) * (a + b * s))
      (Real.exp (-2 * t) * (b - 2 * (a + b * t))) t := by
  have h1 : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2)).exp
  have h2 : HasDerivAt (fun s => a + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  convert h1.mul h2 using 1
  ring

/-- Helper (l18:ex:cart): `te^{-2t} → 0`. -/
theorem cartex_lim : Tendsto (fun t => t * Real.exp (-2 * t)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 := h.const_mul (1 / 2)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp_apply, id, pow_one]
  ring_nf

/-- Helper (l18:ex:cart): a matrix with two rows, a nonzero column combination and a nonzero left
null vector has rank one. -/
theorem cartex_rank_eq_one {K : Type*} [Field K] {ι : Type*} [Fintype ι]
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

/-- Helper (l18:ex:cart): `geoMult A μ + rank (A - μI) = n` over `ℝ`. -/
theorem cartex_geoMult_add_rank (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    geoMult A μ + (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank = n := by
  rw [geoMult, Matrix.rank, add_comm, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

end CartEx

open CartEx in
/-- `l18:ex:cart` The cart `A = [0, 1; 0, 0]`, `B = (0, 1)ᵀ`, `C = [1, 0]`. With `L = (ℓ₁, ℓ₂)ᵀ`
the observer reads `q̂' = v̂ + ℓ₁(q - q̂)`, `v̂' = u + ℓ₂(q - q̂)`; `A - LC = [-ℓ₁, 1; -ℓ₂, 0]` and
`det(λI - A + LC) = λ² + ℓ₁λ + ℓ₂`; every monic quadratic is produced. `ℓ₁ = ℓ₂ = 4` places both
eigenvalues at `-2`: `A - LC = [-4, 1; -4, 0]`, `e^{(A - LC)t} = e^{-2t}[1 - 2t, t; -4t, 1 + 2t]`;
the double eigenvalue `-2` is not semisimple, `A - LC + 2I = [-2, 1; -4, 2]` has rank `1` and
`e^{(A - LC)t} = e^{-2t}(I + (A - LC + 2I)t)`. From `q(0) = 1` at rest and `x̂(0) = 0`,
`e(0) = (-1, 0)ᵀ` and `e(t) = e^{-2t}(2t - 1, 4t)ᵀ` whatever `u` is. The position error is `-1`
initially, crosses zero at `t = ½`, overshoots to a positive maximum and decays; the velocity error
starts at `0`, rises to `4te^{-2t}` with maximum `2/e ≈ 0.74` at `t = ½`, and decays.
DECISION: "every monic quadratic can be produced" is `∃!` gain (it is unique); "crosses zero" is
negative before `½` and positive after; "a positive maximum" is a positive maximum on `[0, ∞)`
attained after `½`; "rises to … and decays" is the maximum and the limit `0`. -/
theorem cart_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let L : Matrix (Fin 2) (Fin 1) ℝ := !![4; 4]
    let e₁ : ℝ → ℝ := fun t => Real.exp (-2 * t) * (2 * t - 1)
    let e₂ : ℝ → ℝ := fun t => 4 * t * Real.exp (-2 * t)
    (∀ (ℓ₁ ℓ₂ qh vh q u : ℝ),
      A *ᵥ ![qh, vh] + B *ᵥ ![u] + !![ℓ₁; ℓ₂] *ᵥ (![q] - C *ᵥ ![qh, vh]) =
        ![vh + ℓ₁ * (q - qh), u + ℓ₂ * (q - qh)]) ∧
    (∀ ℓ₁ ℓ₂ : ℝ, A - !![ℓ₁; ℓ₂] * C = !![-ℓ₁, 1; -ℓ₂, 0] ∧
      (A - !![ℓ₁; ℓ₂] * C).charpoly = X ^ 2 + Polynomial.C ℓ₁ * X + Polynomial.C ℓ₂) ∧
    (∀ a₁ a₀ : ℝ, ∃! ℓ : ℝ × ℝ, (A - !![ℓ.1; ℓ.2] * C).charpoly =
      X ^ 2 + Polynomial.C a₁ * X + Polynomial.C a₀) ∧
    ((X + 2) ^ 2 : ℝ[X]) = X ^ 2 + 4 * X + 4 ∧
    A - L * C = !![-4, 1; -4, 0] ∧ (A - L * C).charpoly = X ^ 2 + 4 * X + 4 ∧
    spectrum ℂ (toℂ (A - L * C)) = {-2} ∧
    (∀ t : ℝ, expm (A - L * C) t = Real.exp (-2 * t) • !![1 - 2 * t, t; -4 * t, 1 + 2 * t]) ∧
    ¬ IsSemisimpleEigenvalue (A - L * C) (-2) ∧
    A - L * C + 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![-2, 1; -4, 2] ∧
    (A - L * C + 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 ∧
    (∀ t : ℝ, expm (A - L * C) t = Real.exp (-2 * t) •
      (1 + t • (A - L * C + 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) ∧
    (0 : Fin 2 → ℝ) - ![1, 0] = ![-1, 0] ∧
    (∀ (u : ℝ → Fin 1 → ℝ) (x xh : ℝ → Fin 2 → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x → x 0 = ![1, 0] →
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
        (fun t => Sum.elim (u t) (C *ᵥ x t)) xh → xh 0 = 0 →
      ∀ t, 0 ≤ t → xh t - x t = ![e₁ t, e₂ t] ∧
        xh t - x t = Real.exp (-2 * t) • ![2 * t - 1, 4 * t]) ∧
    e₁ 0 = -1 ∧ e₁ (1 / 2) = 0 ∧ (∀ t, 0 ≤ t → t < 1 / 2 → e₁ t < 0) ∧
    (∀ t, 1 / 2 < t → 0 < e₁ t) ∧
    (∃ t₁, 1 / 2 < t₁ ∧ 0 < e₁ t₁ ∧ IsMaxOn e₁ (Set.Ici 0) t₁) ∧
    Tendsto e₁ atTop (𝓝 0) ∧
    e₂ 0 = 0 ∧ IsMaxOn e₂ (Set.Ici 0) (1 / 2) ∧ e₂ (1 / 2) = 2 / Real.exp 1 ∧
    |2 / Real.exp 1 - 0.74| < 0.005 ∧ Tendsto e₂ atTop (𝓝 0) := by
  intro A B C L e₁ e₂
  have hgen : ∀ ℓ₁ ℓ₂ : ℝ, A - !![ℓ₁; ℓ₂] * C = !![-ℓ₁, 1; -ℓ₂, 0] := fun ℓ₁ ℓ₂ => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C]
  have hcp : ∀ ℓ₁ ℓ₂ : ℝ, (A - !![ℓ₁; ℓ₂] * C).charpoly =
      X ^ 2 + Polynomial.C ℓ₁ * X + Polynomial.C ℓ₂ := fun ℓ₁ ℓ₂ => by
    rw [hgen, charpoly_fin_two]
    simp [trace_fin_two, det_fin_two]
  have hF : A - L * C = !![-4, 1; -4, 0] := by
    rw [show L = !![(4 : ℝ); 4] from rfl, hgen]
  have hFcp : (A - L * C).charpoly = X ^ 2 + 4 * X + 4 := by
    rw [show L = !![(4 : ℝ); 4] from rfl, hcp]
    simp only [map_ofNat]
  have hspec : spectrum ℂ (toℂ (A - L * C)) = {-2} := by
    rw [← Set.pair_eq_singleton, spectrum_toℂ_fin_two _ (-2) (-2) fun μ => ?_]
    rw [hF]
    simp
    ring
  have hN : A - L * C + 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![-2, 1; -4, 2] := by
    rw [hF]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> norm_num
  have hrank : (A - L * C + 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 1 := by
    rw [hN]
    refine cartex_rank_eq_one _ ![0, 1] (fun h => ?_) ![2, -1] (fun h => ?_) ?_
    · have := congrFun h 0
      simp [mulVec, dotProduct] at this
    · have := congrFun h 0
      simp at this
    · ext j; fin_cases j <;> simp [vecMul, dotProduct]; norm_num
  have hexp : ∀ t : ℝ, expm (A - L * C) t =
      Real.exp (-2 * t) • !![1 - 2 * t, t; -4 * t, 1 + 2 * t] := fun t => by
    have h := expm_eq_of_hasDerivAt_entries (A - L * C)
      (fun s => !![Real.exp (-2 * s) * (1 + -2 * s), Real.exp (-2 * s) * (0 + 1 * s);
        Real.exp (-2 * s) * (0 + -4 * s), Real.exp (-2 * s) * (1 + 2 * s)]) ?_ ?_ t
    · rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro i j s
      rw [hF]
      fin_cases i <;> fin_cases j
      · exact (cartex_hd 1 (-2) s).congr_deriv (by simp [Matrix.mul_apply]; ring)
      · exact (cartex_hd 0 1 s).congr_deriv (by simp [Matrix.mul_apply]; ring)
      · exact (cartex_hd 0 (-4) s).congr_deriv (by simp [Matrix.mul_apply]; ring)
      · exact (cartex_hd 1 2 s).congr_deriv (by simp [Matrix.mul_apply]; ring)
  have hsemi : ¬ IsSemisimpleEigenvalue (A - L * C) (-2) := by
    have halg : algMult (A - L * C) (-2) = 2 := by
      rw [algMult, hFcp, show (X ^ 2 + 4 * X + 4 : ℝ[X]) = (X - Polynomial.C (-2)) ^ 2 by
        simp only [map_neg, sub_neg_eq_add, map_ofNat]; ring,
        Polynomial.rootMultiplicity_X_sub_C_pow]
    have hgeo : geoMult (A - L * C) (-2) = 1 := by
      have h := cartex_geoMult_add_rank (A - L * C) (-2)
      rw [neg_smul, sub_neg_eq_add, show ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) from (ofNat_smul_eq_nsmul ℝ 2 _), hrank] at h
      omega
    rw [IsSemisimpleEigenvalue, halg, hgeo]
    decide
  have herr : ∀ (u : ℝ → Fin 1 → ℝ) (x xh : ℝ → Fin 2 → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x → x 0 = ![1, 0] →
      IsCTSolutionOn (A - L * C) (Matrix.fromCols B L) 0
        (fun t => Sum.elim (u t) (C *ᵥ x t)) xh → xh 0 = 0 →
      ∀ t, 0 ≤ t → xh t - x t = Real.exp (-2 * t) • ![2 * t - 1, 4 * t] := by
    intro u x xh hu hx hx0 hxh hxh0 t ht
    rw [luenberger_error_eq_expm hu hx hxh t ht, hx0, hxh0, hexp]
    ext i; fin_cases i <;> simp [mulVec, dotProduct]; ring
  have hE0 : ∀ t, 0 < Real.exp (-2 * t) := fun t => Real.exp_pos _
  have hlim : Tendsto e₂ atTop (𝓝 0) := by
    have := cartex_lim.const_mul 4
    rw [mul_zero] at this
    exact this.congr fun t => by simp only [e₂]; ring
  refine ⟨fun ℓ₁ ℓ₂ qh vh q u => ?_, fun ℓ₁ ℓ₂ => ⟨hgen ℓ₁ ℓ₂, hcp ℓ₁ ℓ₂⟩,
    fun a₁ a₀ => ⟨(a₁, a₀), hcp a₁ a₀, fun ℓ hℓ => ?_⟩, by ring, hF, hFcp, hspec, hexp,
    hsemi, hN, hrank, fun t => ?_, by simp, fun u x xh hu hx hx0 hxh hxh0 t ht =>
      ⟨?_, herr u x xh hu hx hx0 hxh hxh0 t ht⟩, by simp [e₁], by norm_num [e₁],
    fun t _ ht => ?_, fun t ht => ?_, ⟨1, by norm_num, ?_, fun t ht => ?_⟩, ?_, by simp [e₂],
    fun t ht => ?_, ?_, ?_, hlim⟩
  · ext i; fin_cases i <;> simp [A, B, C, vecHead, vecTail] <;> ring
  · beta_reduce at hℓ
    rw [hcp] at hℓ
    have h1 := congrArg (fun P : ℝ[X] => P.coeff 1) hℓ
    have h0 := congrArg (fun P : ℝ[X] => P.coeff 0) hℓ
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, OfNat.one_ne_ofNat, ↓reduceIte,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_C_succ, add_zero,
      OfNat.zero_ne_ofNat, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero] at h1 h0
    exact Prod.ext h1 h0
  · rw [hexp, hN]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [herr u x xh hu hx hx0 hxh hxh0 t ht]
    ext i; fin_cases i <;> simp [e₁, e₂]; ring
  · exact mul_neg_of_pos_of_neg (hE0 t) (by linarith)
  · exact mul_pos (hE0 t) (by linarith)
  · exact mul_pos (hE0 1) (by norm_num)
  · change e₁ t ≤ e₁ 1
    simp only [e₁]
    rcases le_or_gt t (1 / 2) with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos (hE0 t).le (by linarith : 2 * t - 1 ≤ 0)
      linarith [hE0 1, mul_pos (hE0 1) (by norm_num : (0 : ℝ) < 2 * 1 - 1)]
    · have h1 := Real.add_one_le_exp (2 * t - 2)
      have h2 : Real.exp (-2 * t) * Real.exp (2 * t - 2) = Real.exp (-2 * 1) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith [hE0 t]
  · have h := (cartex_lim.const_mul 2).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [mul_zero, sub_zero] at h
    refine h.congr fun t => ?_
    simp only [e₁, Function.comp_apply, id]
    ring_nf
  · change e₂ t ≤ e₂ (1 / 2)
    simp only [e₂]
    have h1 := Real.add_one_le_exp (2 * t - 1)
    have h2 : Real.exp (-2 * t) * Real.exp (2 * t - 1) = Real.exp (-2 * (1 / 2)) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [hE0 t]
  · simp only [e₂]
    rw [show -2 * (1 / 2 : ℝ) = -1 by norm_num, Real.exp_neg]
    field_simp
    ring
  · have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    have hp := Real.exp_pos 1
    rw [abs_sub_lt_iff]
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; nlinarith
    · rw [sub_lt_comm, lt_div_iff₀ hp]; nlinarith

namespace CartPatternEx



variable {n m p : ℕ}



/-- Helper (l18:ex:cart, part: pattern): the entries of `A - LC` for the chain of integrators
`A` and `C = e₁ᵀ`. -/
theorem cartpat_entries (L : Matrix (Fin n) (Fin 1) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ)
    (hA : A = Matrix.of fun i j : Fin n => if (j : ℕ) = i + 1 then 1 else 0)
    (hC : C = Matrix.of fun (_ : Fin 1) (j : Fin n) => if (j : ℕ) = 0 then 1 else 0)
    (i j : Fin n) :
    (A - L * C) i j = (if (j : ℕ) = i + 1 then 1 else 0) - (if (j : ℕ) = 0 then L i 0 else 0) := by
  rw [Matrix.sub_apply, Matrix.mul_apply, hA, hC]
  simp only [of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_ite,
    mul_one, mul_zero]

/-- Helper (l18:ex:cart, part: pattern): `A - LC` is `(A_c)ᵀ` (companion form, `α_k = ℓ_{n-k}`)
with rows and columns reversed. -/
theorem cartpat_eq_reindex (L : Matrix (Fin n) (Fin 1) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin 1) (Fin n) ℝ)
    (hA : A = Matrix.of fun i j : Fin n => if (j : ℕ) = i + 1 then 1 else 0)
    (hC : C = Matrix.of fun (_ : Fin 1) (j : Fin n) => if (j : ℕ) = 0 then 1 else 0) :
    A - L * C = reindex Fin.revPerm Fin.revPerm (ccfA fun k => L (Fin.rev k) 0)ᵀ := by
  ext i j
  rw [cartpat_entries L A C hA hC]
  simp only [reindex_apply, submatrix_apply, Fin.revPerm_symm, Fin.revPerm_apply,
    transpose_apply, ccfA, of_apply, Fin.val_rev, Fin.rev_rev]
  have hi := i.isLt
  have hj := j.isLt
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- Helper (l18:ex:cart, part: pattern): the statement of the pattern, from the companion-form
formula `l17:pro:charpoly` (a hypothesis here). -/
theorem cartpat_of_ccf
    (hccf : ∀ α : Fin n → ℝ,
      (ccfA α).charpoly = X ^ n + ∑ i : Fin n, Polynomial.C (α i) * X ^ (i : ℕ))
    (L : Matrix (Fin n) (Fin 1) ℝ) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0
    let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => if (j : ℕ) = 0 then 1 else 0
    (∀ i j : Fin n, (A - L * C) i j =
      (if (j : ℕ) = i + 1 then 1 else 0) - (if (j : ℕ) = 0 then L i 0 else 0)) ∧
    (A - L * C).charpoly =
      X ^ n + ∑ i : Fin n, Polynomial.C (L i 0) * X ^ (n - 1 - (i : ℕ)) := by
  intro A C
  refine ⟨cartpat_entries L A C rfl rfl, ?_⟩
  rw [cartpat_eq_reindex L A C rfl rfl, charpoly_reindex, charpoly_transpose, hccf]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

end CartPatternEx

open CartPatternEx in
/-- `l18:ex:cart` (part: pattern) "When `C` extracts the first coordinate and `A` is a chain of
integrators, `A - LC` is a companion-like matrix whose characteristic polynomial has the entries of
`L` as coefficients": for the chain of integrators `A` (ones on the superdiagonal, zeros
elsewhere) and `C = e₁ᵀ`, `A - LC` has first column `-L`, ones on the superdiagonal and zeros
elsewhere, and `det(λI - A + LC) = λⁿ + ℓ₁λ^{n-1} + ⋯ + ℓₙ`.
DECISION: the general pattern is formalized, being a precise claim; indices from `0`, so `ℓᵢ` is
`L (i - 1) 0`; "companion-like" is the displayed entry pattern. -/
theorem cart_example_pattern (L : Matrix (Fin n) (Fin 1) ℝ) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if (j : ℕ) = i + 1 then 1 else 0
    let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => if (j : ℕ) = 0 then 1 else 0
    (∀ i j : Fin n, (A - L * C) i j =
      (if (j : ℕ) = i + 1 then 1 else 0) - (if (j : ℕ) = 0 then L i 0 else 0)) ∧
    (A - L * C).charpoly =
      X ^ n + ∑ i : Fin n, Polynomial.C (L i 0) * X ^ (n - 1 - (i : ℕ)) := by
  exact cartpat_of_ccf charpoly_ccfA L

/-! ### 18.3 Observer design by duality -/

/-- `l18:thm:placement` For `A ∈ ℝ^{n×n}`, `C ∈ ℝ^{p×n}` the following are equivalent: (i) `(A, C)`
is observable; (ii) for every monic real `χ_d` of degree `n` there is `L ∈ ℝ^{n×p}` with
`det(λI - A + LC) = χ_d(λ)`; (iii) for every conjugate-closed set of `n` complex numbers there is
`L` with exactly that spectrum of `A - LC`, counted with multiplicity. In particular, if `(A, C)` is
observable, then for every `μ > 0` there is an observer whose error satisfies
`‖e(t)‖₂ ≤ Me^{-μt}‖e(0)‖₂` for some constant `M`.
DECISION: TFAE as (i) ↔ (ii) and (i) ↔ (iii) (Ch. 17's form); "an observer" is a Luenberger
observer, whose error is `e(t) = e^{(A - LC)t}e(0)` (l18:pro:error); "for some constant `M`" is one
`M` for all `e(0)` and `t ≥ 0`. -/
theorem observer_placement (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ((∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ χd : ℝ[X], χd.Monic → χd.natDegree = n →
        ∃ L : Matrix (Fin n) (Fin p) ℝ, (A - L * C).charpoly = χd) ∧
    ((∀ T, 0 < T → ObservableOn A C T) ↔
      ∀ μ : Fin n → ℂ, IsConjClosed μ → ∃ L : Matrix (Fin n) (Fin p) ℝ,
        (toℂ (A - L * C)).charpoly = ∏ i, (X - Polynomial.C (μ i))) ∧
    ((∀ T, 0 < T → ObservableOn A C T) → ∀ μ : ℝ, 0 < μ →
      ∃ (L : Matrix (Fin n) (Fin p) ℝ) (M : ℝ), ∀ (e₀ : Fin n → ℝ) (t : ℝ), 0 ≤ t →
        Real.sqrt ((expm (A - L * C) t *ᵥ e₀) ⬝ᵥ (expm (A - L * C) t *ᵥ e₀)) ≤
          M * Real.exp (-μ * t) * Real.sqrt (e₀ ⬝ᵥ e₀)) :=
  LinearSystems.observer_eigenvalue_placement A C

/-- `l18:cor:ackermann` Let `p = 1`, `(A, cᵀ)` observable with observability matrix `𝒪`, and `χ_d`
monic real of degree `n`. The unique gain `L ∈ ℝⁿ` with `det(λI - A + Lcᵀ) = χ_d(λ)` is
`L = χ_d(A)𝒪⁻¹e_n`.
DECISION: "the unique gain … is" is: this gain achieves `χ_d`, and every gain achieving `χ_d`
equals it (Ch. 17's form). -/
theorem observer_ackermann (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin 1) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A c T) (χd : ℝ[X]) (hm : χd.Monic)
    (hd : χd.natDegree = n) :
    let 𝒪 := (obsMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    let L : Matrix (Fin n) (Fin 1) ℝ := Polynomial.aeval A χd * 𝒪⁻¹ * ccfB 1
    (A - L * c).charpoly = χd ∧
    ∀ L' : Matrix (Fin n) (Fin 1) ℝ, (A - L' * c).charpoly = χd → L' = L :=
  LinearSystems.observer_ackermann A c ho χd hm hd

namespace AckermannEx



variable {n m p : ℕ}

end AckermannEx

open AckermannEx in
/-- `l18:ex:ackermann` For the cart, `𝒪 = I` and, with `χ_d(λ) = λ² + 4λ + 4`,
`χ_d(A) = A² + 4A + 4I = [4, 4; 0, 4]`, `L = χ_d(A)𝒪⁻¹e₂ = (4, 4)ᵀ`, as in l18:ex:cart. The damped
oscillator `A = [0, 1; -2, -3]` with velocity sensor `cᵀ = [0, 1]`: `𝒪 = [0, 1; -2, -3]`,
`det 𝒪 = 2`, observable; for both error eigenvalues at `-3` (three times the slowest plant mode),
`χ_d(λ) = λ² + 6λ + 9`, `A² = [-2, -3; 6, 7]`, `χ_d(A) = [7, 3; -6, -2]`,
`𝒪⁻¹e₂ = ½[-3, -1; 2, 0](0, 1)ᵀ = (-½, 0)ᵀ`, `L = (-7/2, 3)ᵀ`, `A - Lcᵀ = [0, 9/2; -2, -6]` with
trace `-6`, determinant `9` and characteristic polynomial `λ² + 6λ + 9`. The observer is
`q̂' = v̂ - (7/2)(y - v̂)`, `v̂' = -2q̂ - 3v̂ + 3(y - v̂)`. A velocity sensor cannot see the
position
of the cart.
DECISION: "the slowest plant mode" is the plant spectrum `{-1, -2}`; the oscillator has no input
(`ẍ + 3ẋ + 2x = 0`), so the observer has no `Bu` term; "a velocity sensor cannot see the position of
the cart" is: the cart with `cᵀ = [0, 1]` is not observable. -/
theorem ackermann_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let 𝒪 := (obsMatrix A C).submatrix (fun i : Fin 2 => (i, (0 : Fin 1))) id
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let c' : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let 𝒪' := (obsMatrix A' c').submatrix (fun i : Fin 2 => (i, (0 : Fin 1))) id
    let L' : Matrix (Fin 2) (Fin 1) ℝ := !![-7/2; 3]
    let eₙ : Matrix (Fin 2) (Fin 1) ℝ := ccfB 1
    𝒪 = 1 ∧
    Polynomial.aeval A (X ^ 2 + 4 * X + 4 : ℝ[X]) =
      A ^ 2 + (4 : ℝ) • A + (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Polynomial.aeval A (X ^ 2 + 4 * X + 4 : ℝ[X]) = !![4, 4; 0, 4] ∧
    Polynomial.aeval A (X ^ 2 + 4 * X + 4 : ℝ[X]) * 𝒪⁻¹ * eₙ = !![4; 4] ∧
    (!![4, 4; 0, 4] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) =
      !![4; 4] ∧
    𝒪' = !![0, 1; -2, -3] ∧ 𝒪'.det = 2 ∧ (∀ T, 0 < T → ObservableOn A' c' T) ∧
    spectrum ℂ (toℂ A') = {-1, -2} ∧
    ((X + 3) ^ 2 : ℝ[X]) = X ^ 2 + 6 * X + 9 ∧
    A' ^ 2 = !![-2, -3; 6, 7] ∧
    Polynomial.aeval A' (X ^ 2 + 6 * X + 9 : ℝ[X]) =
      A' ^ 2 + (6 : ℝ) • A' + (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    Polynomial.aeval A' (X ^ 2 + 6 * X + 9 : ℝ[X]) = !![7, 3; -6, -2] ∧
    𝒪'⁻¹ = (1 / 2 : ℝ) • !![-3, -1; 2, 0] ∧ 𝒪'⁻¹ * eₙ = !![-1/2; 0] ∧
    Polynomial.aeval A' (X ^ 2 + 6 * X + 9 : ℝ[X]) * 𝒪'⁻¹ * eₙ = L' ∧
    (!![7, 3; -6, -2] : Matrix (Fin 2) (Fin 2) ℝ) * (!![-1/2; 0] : Matrix (Fin 2) (Fin 1) ℝ) =
      L' ∧
    A' - L' * c' = !![0, 9/2; -2, -6] ∧ (A' - L' * c').trace = -6 ∧
    (A' - L' * c').det = 9 ∧ (A' - L' * c').charpoly = X ^ 2 + 6 * X + 9 ∧
    (∀ qh vh y : ℝ, A' *ᵥ ![qh, vh] + L' *ᵥ (![y] - c' *ᵥ ![qh, vh]) =
      ![vh - 7/2 * (y - vh), -2 * qh - 3 * vh + 3 * (y - vh)]) ∧
    ¬ ∀ T, 0 < T → ObservableOn A !![0, 1] T := by
  intro A C 𝒪 A' c' 𝒪' L' eₙ
  have h𝒪 : 𝒪 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [𝒪, A, C, obsMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have h𝒪' : 𝒪' = !![0, 1; -2, -3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [𝒪', A', c', obsMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv' : 𝒪'⁻¹ = (1 / 2 : ℝ) • !![-3, -1; 2, 0] := by
    rw [h𝒪']
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have heₙ : eₙ = !![0; 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eₙ, ccfB]
  have hq1 : Polynomial.aeval A (X ^ 2 + 4 * X + 4 : ℝ[X]) =
      A ^ 2 + (4 : ℝ) • A + (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, mul_one]
  have hq2 : Polynomial.aeval A' (X ^ 2 + 6 * X + 9 : ℝ[X]) =
      A' ^ 2 + (6 : ℝ) • A' + (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat, mul_one]
  have hv1 : Polynomial.aeval A (X ^ 2 + 4 * X + 4 : ℝ[X]) = !![4, 4; 0, 4] := by
    rw [hq1, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA'2 : A' ^ 2 = !![-2, -3; 6, 7] := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A', Matrix.mul_apply, Fin.sum_univ_two]
  have hv2 : Polynomial.aeval A' (X ^ 2 + 6 * X + 9 : ℝ[X]) = !![7, 3; -6, -2] := by
    rw [hq2, hA'2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A']
  have hOe : 𝒪'⁻¹ * eₙ = !![-1/2; 0] := by
    rw [hinv', heₙ]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hL : (!![7, 3; -6, -2] : Matrix (Fin 2) (Fin 2) ℝ) *
      (!![-1/2; 0] : Matrix (Fin 2) (Fin 1) ℝ) = L' := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L', Matrix.mul_apply, Fin.sum_univ_two]
  have hF : A' - L' * c' = !![0, 9/2; -2, -6] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A', L', c', Matrix.mul_apply]
  refine ⟨h𝒪, hq1, hv1, ?_, ?_, h𝒪', ?_, ?_, ?_, by ring, hA'2, hq2, hv2, hinv', hOe, ?_, hL,
    hF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv1, h𝒪, inv_one, Matrix.mul_one, heₙ]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h𝒪', Matrix.det_fin_two_of]
    norm_num
  · intro T hT
    rw [observableOn_iff_rank _ _ hT, rank_eq_iff_mulVec]
    intro x hx
    have h0 := congrFun hx (0, 0)
    have h1 := congrFun hx (1, 0)
    simp [obsMatrix, A', c', mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  · refine spectrum_toℂ_fin_two A' (-1) (-2) fun μ => ?_
    simp [A']
    ring
  · rw [Matrix.mul_assoc, hOe, hv2, hL]
  · rw [hF, Matrix.trace_fin_two_of]
    norm_num
  · rw [hF, Matrix.det_fin_two_of]
    norm_num
  · rw [hF, Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    norm_num
    simp [map_ofNat]
  · intro qh vh y
    ext i
    fin_cases i
    · simp [A', L', c', vecHead, vecTail]
      ring
    · simp [A', L', c', vecHead, vecTail]
      ring
  · intro h
    have h2 := (observableOn_iff_rank A !![0, 1] one_pos).1 (h 1 one_pos)
    rw [rank_eq_iff_mulVec] at h2
    have h3 := h2 ![1, 0] (by
      ext q
      rcases q with ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [obsMatrix, A, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply])
    simpa using congrFun h3 0

/-! ### 18.4 Detectability revisited -/

/-- `l18:thm:detectable` Let `(A, C)` have the observability decomposition
`Â = P⁻¹AP = [A₁₁, 0; A₂₁, A₂₂]`, `Ĉ = CP = [C₁, 0]` of l15:thm:obsv (`(A₁₁, C₁)` observable,
`σ(A₂₂)` the unobservable modes). Then (i) for every `L`,
`σ(A - LC) = σ(A₁₁ - L₁C₁) ∪ σ(A₂₂)`, where `[L₁; L₂] = P⁻¹L`; (ii) the first set can be placed
arbitrarily by the choice of `L₁`, while the second is the same for every `L`; (iii) some `L` makes
`A - LC` Hurwitz iff `(A, C)` is detectable.
DECISION: `P` is any basis matrix of the decomposition (approved `IsObsvBasis`; it includes the
book's edge cases `P = I`, observable (`A = A₁₁`) and `C = 0` (`A = A₂₂`)), as Ch. 17's
l17:thm:stab; `L₁` is the first `rank 𝒪` rows of `P⁻¹L`; "placed arbitrarily" is any
conjugate-closed list of length `rank 𝒪`, with multiplicity; "the same for every `L`" is
`σ(A₂₂) ⊆ σ(A - LC)` for every `L`; detectable is the approved `IsDetectable`. -/
theorem observer_detectable (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ P : Matrix (Fin n) (Fin n) ℝ, IsObsvBasis A C P →
      let r := (obsMatrix A C).rank
      let A₁₁ := blk (idxSet 0 r) (idxSet 0 r) (P⁻¹ * A * P)
      let A₂₂ := blk (idxSet r n) (idxSet r n) (P⁻¹ * A * P)
      let C₁ := colsOf (idxSet 0 r) (C * P)
      (∀ L : Matrix (Fin n) (Fin p) ℝ,
        spectrum ℂ (toℂ (A - L * C)) =
          spectrum ℂ (toℂ (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)) ∪
            spectrum ℂ (toℂ A₂₂)) ∧
      (∀ μ : Fin (idxSet (n := n) 0 r).card → ℂ, IsConjClosed μ →
        ∃ L : Matrix (Fin n) (Fin p) ℝ,
          (toℂ (A₁₁ - rowsOf (idxSet 0 r) (P⁻¹ * L) * C₁)).charpoly =
            ∏ i, (X - Polynomial.C (μ i))) ∧
      ∀ L : Matrix (Fin n) (Fin p) ℝ, spectrum ℂ (toℂ A₂₂) ⊆ spectrum ℂ (toℂ (A - L * C))) ∧
    ((∃ L : Matrix (Fin n) (Fin p) ℝ, IsHurwitz (A - L * C)) ↔ IsDetectable A C) :=
  LinearSystems.observer_detectable_decomposition A C

namespace DetectableEx



variable {n m p : ℕ}



/-- Helper (l18:ex:detectable): a matrix with two columns, a vector outside its kernel and a
nonzero vector in its kernel has rank one. -/
theorem detex_rank_one {ι : Type} [Finite ι] (M : Matrix ι (Fin 2) ℝ) (v : Fin 2 → ℝ)
    (hv : M *ᵥ v ≠ 0) (w : Fin 2 → ℝ) (hw : w ≠ 0) (h : M *ᵥ w = 0) : M.rank = 1 := by
  have h2 : M.rank ≤ 2 := M.rank_le_card_width.trans (Fintype.card_fin 2).le
  have hne2 : M.rank ≠ 2 := fun h' => hw ((rank_eq_iff_mulVec M).mp h' w h)
  have hne0 : M.rank ≠ 0 := by
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
    have : M *ᵥ v ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact hv this
  omega

/-- Helper (l18:ex:detectable): the spectrum of a real lower or upper triangular `2 × 2`
matrix contains its diagonal entries. -/
theorem detex_mem_spectrum (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M 0 1 * M 1 0 = 0) :
    ((M 0 0 : ℝ) : ℂ) ∈ spectrum ℂ (toℂ M) ∧ ((M 1 1 : ℝ) : ℂ) ∈ spectrum ℂ (toℂ M) := by
  rw [spectrum_toℂ_fin_two M (M 0 0) (M 1 1) fun μ => by
    rw [← Complex.ofReal_mul, h, Complex.ofReal_zero, sub_zero]]
  simp

end DetectableEx

open DetectableEx in
/-- `l18:ex:detectable` `A = [1, 0; 0, -1]`, `C = [1, 0]`: `𝒪 = [1, 0; 1, 0]` has rank `1`, the
unobservable subspace is spanned by `e₂`, the unobservable mode is `-1`, and the pair is
detectable; it is already in decomposition coordinates (`P = I`), `A₁₁ = 1`, `C₁ = 1`, `A₂₁ = 0`,
`A₂₂ = -1`. For `L = (ℓ₁, ℓ₂)ᵀ`, `A - LC = [1 - ℓ₁, 0; -ℓ₂, -1]` and
`det(λI - A + LC) = (λ - 1 + ℓ₁)(λ + 1)`: the factor `λ + 1` is there for every `L`. `ℓ₁ = 3`,
`ℓ₂ = 0` puts the eigenvalues at `-2`, `-1`, with `ė₁ = -2e₁`, `ė₂ = -e₂`. With the velocity sensor
`C = [0, 1]` the unobservable mode is `+1`, the pair is not detectable, and
`A - LC = [1, -ℓ₁; 0, -1 - ℓ₂]` has the eigenvalue `1` for every `L`.
DECISION: the `1 × 1` blocks are read as entries of `P⁻¹AP`, `CP` with `P = I`; "the unobservable
mode is `μ`" is `unobsSub = span{v}` with `Av = μv`; "the error obeys `ė₁ = -2e₁`, `ė₂ = -e₂`" is
`A - LC = diag(-2, -1)`; "no amount of correction can compensate" is: no `L` makes `A - LC`
Hurwitz. -/
theorem detectable_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Cv : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    (obsMatrix A C).submatrix (fun i : Fin 2 => (i, (0 : Fin 1))) id = !![1, 0; 1, 0] ∧
    (obsMatrix A C).rank = 1 ∧ unobsSub A C = Submodule.span ℝ {![0, 1]} ∧
    A *ᵥ ![0, 1] = (-1 : ℝ) • ![0, 1] ∧ IsDetectable A C ∧
    ¬ (∀ T, 0 < T → ObservableOn A C T) ∧
    IsObsvBasis A C 1 ∧ A 0 0 = 1 ∧ C 0 0 = 1 ∧ A 1 0 = 0 ∧ A 1 1 = -1 ∧
    (∀ ℓ₁ ℓ₂ : ℝ, A - !![ℓ₁; ℓ₂] * C = !![1 - ℓ₁, 0; -ℓ₂, -1] ∧
      (A - !![ℓ₁; ℓ₂] * C).charpoly = (X - 1 + Polynomial.C ℓ₁) * (X + 1)) ∧
    (∀ L : Matrix (Fin 2) (Fin 1) ℝ, (-1 : ℂ) ∈ spectrum ℂ (toℂ (A - L * C))) ∧
    A - (!![3; 0] : Matrix (Fin 2) (Fin 1) ℝ) * C = !![-2, 0; 0, -1] ∧
    spectrum ℂ (toℂ (A - (!![3; 0] : Matrix (Fin 2) (Fin 1) ℝ) * C)) = {-2, -1} ∧
    (unobsSub A Cv = Submodule.span ℝ {![1, 0]} ∧ A *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0]) ∧
    ¬ IsDetectable A Cv ∧
    (∀ ℓ₁ ℓ₂ : ℝ, A - !![ℓ₁; ℓ₂] * Cv = !![1, -ℓ₁; 0, -1 - ℓ₂] ∧
      (1 : ℂ) ∈ spectrum ℂ (toℂ (A - !![ℓ₁; ℓ₂] * Cv))) ∧
    ¬ ∃ L : Matrix (Fin 2) (Fin 1) ℝ, IsHurwitz (A - L * Cv) := by
  intro A C Cv
  have hO : (obsMatrix A C).submatrix (fun i : Fin 2 => (i, (0 : Fin 1))) id =
      !![1, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, C, obsMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hmv : ∀ x : Fin 2 → ℝ, obsMatrix A C *ᵥ x = 0 ↔ x 0 = 0 := by
    intro x
    constructor
    · intro h
      simpa [A, C, obsMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] using
        congrFun h (0, 0)
    · intro h
      ext ⟨k, l⟩
      fin_cases k <;> fin_cases l <;>
        simp [A, C, obsMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, h]
  have hmv' : ∀ x : Fin 2 → ℝ, obsMatrix A Cv *ᵥ x = 0 ↔ x 1 = 0 := by
    intro x
    constructor
    · intro h
      simpa [A, Cv, obsMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] using
        congrFun h (0, 0)
    · intro h
      ext ⟨k, l⟩
      fin_cases k <;> fin_cases l <;>
        simp [A, Cv, obsMatrix, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, h]
  have hU : unobsSub A C = Submodule.span ℝ {![0, 1]} := by
    ext x
    simp only [unobsSub, LinearMap.mem_ker, mulVecLin_apply, hmv, Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨x 1, ?_⟩
      ext i
      fin_cases i <;> simp [h]
    · rintro ⟨a, rfl⟩
      simp
  have hU' : unobsSub A Cv = Submodule.span ℝ {![1, 0]} := by
    ext x
    simp only [unobsSub, LinearMap.mem_ker, mulVecLin_apply, hmv', Submodule.mem_span_singleton]
    constructor
    · intro h
      refine ⟨x 0, ?_⟩
      ext i
      fin_cases i <;> simp [h]
    · rintro ⟨a, rfl⟩
      simp
  have hrk : (obsMatrix A C).rank = 1 :=
    detex_rank_one _ ![1, 0] (fun h => by simpa using (hmv _).1 h) ![0, 1]
      (fun h => by simpa using congrFun h 1) ((hmv _).2 rfl)
  have hdet : IsDetectable A C := by
    rw [(pbh_detectable A C).2]
    rintro ⟨η, μ, hη, hA, hre, hC⟩
    have hc0 := congrFun hC 0
    have h1 := congrFun hA 1
    simp only [mulVec, dotProduct, toℂ, Fin.isValue, map_apply, of_apply, cons_val',
      cons_val_fin_one, Fin.sum_univ_two, cons_val_zero, Complex.ofReal_one, one_mul,
      cons_val_one, Complex.ofReal_zero, zero_mul, add_zero, Pi.zero_apply, Complex.ofReal_neg,
      neg_mul, zero_add, Pi.smul_apply, smul_eq_mul, C, A] at hc0 h1
    have h1' : (μ + 1) * η 1 = 0 := by linear_combination -h1
    rcases mul_eq_zero.1 h1' with h | h
    · have : μ = -1 := by linear_combination h
      rw [this] at hre
      norm_num at hre
    · exact hη (by ext i; fin_cases i <;> simp [hc0, h])
  have hALC : ∀ L : Matrix (Fin 2) (Fin 1) ℝ, (A - L * C) 0 1 * (A - L * C) 1 0 = 0 ∧
      (A - L * C) 1 1 = -1 := fun L => by
    simp [A, C, Matrix.mul_apply]
  have hALCv : ∀ L : Matrix (Fin 2) (Fin 1) ℝ, (A - L * Cv) 0 1 * (A - L * Cv) 1 0 = 0 ∧
      (A - L * Cv) 0 0 = 1 := fun L => by
    simp [A, Cv, Matrix.mul_apply]
  refine ⟨hO, hrk, hU, ?_, hdet, ?_, ?_, rfl, rfl, rfl, rfl, fun ℓ₁ ℓ₂ => ⟨?_, ?_⟩, fun L => ?_, ?_,
    ?_, ⟨hU', ?_⟩, ?_, fun ℓ₁ ℓ₂ => ⟨?_, ?_⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [A]
  · intro h
    have := (observableOn_iff_rank A C one_pos).1 (h 1 one_pos)
    omega
  · refine ⟨by simp, fun j hj => ?_⟩
    have hj1 : j = 1 := by
      rw [hrk] at hj
      ext
      have := j.isLt
      omega
    subst hj1
    rw [hU]
    convert Submodule.mem_span_singleton_self (R := ℝ) ![(0 : ℝ), 1] using 1
    ext i
    fin_cases i <;> simp [Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, C]
  · rw [show A - !![ℓ₁; ℓ₂] * C = !![1 - ℓ₁, 0; -ℓ₂, -1] by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, C],
      Matrix.charpoly_fin_two, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    simp only [map_sub, map_add, map_neg, map_mul, map_one, map_zero]
    ring
  · have h := (detex_mem_spectrum (A - L * C) (hALC L).1).2
    rwa [(hALC L).2, Complex.ofReal_neg, Complex.ofReal_one] at h
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, C]
  · have h : A - (!![3; 0] : Matrix (Fin 2) (Fin 1) ℝ) * C = !![-2, 0; 0, -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A, C]
    rw [h]
    refine spectrum_toℂ_fin_two _ (-2) (-1) fun μ => ?_
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    push_cast
    ring
  · ext i
    fin_cases i <;> simp [A]
  · rw [(pbh_detectable A Cv).2, not_not]
    refine ⟨![1, 0], 1, fun h => by simpa using congrFun h 0, ?_, by norm_num, ?_⟩
    · ext i
      fin_cases i <;> simp [A, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i
      fin_cases i
      simp [Cv, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Cv]
  · have h := (detex_mem_spectrum (A - !![ℓ₁; ℓ₂] * Cv) (hALCv _).1).1
    rwa [(hALCv _).2, Complex.ofReal_one] at h
  · rintro ⟨L, hL⟩
    have h := (detex_mem_spectrum (A - L * Cv) (hALCv L).1).1
    rw [(hALCv L).2, Complex.ofReal_one] at h
    have := hL 1 h
    norm_num at this

/-! ### 18.5 The observer gain from the observability Gramian -/

/-- `l18:thm:gramian` Let `(A, C)` be observable, `T > 0`, and
`W̄_{o,T} = ∫_0^T e^{-Aᵀτ}CᵀCe^{-Aτ} dτ = e^{-AᵀT}W_o(0, T)e^{-AT}`. Then `W̄_{o,T}` is symmetric
positive definite, `AᵀW̄_{o,T} + W̄_{o,T}A = CᵀC - e^{-AᵀT}CᵀCe^{-AT}`, and `L = W̄_{o,T}⁻¹Cᵀ`
makes `A - LC` Hurwitz. Moreover `V(e) = eᵀW̄_{o,T}e` is a Lyapunov function for the error
dynamics, with `V̇ = -eᵀ(CᵀC + e^{-AᵀT}CᵀCe^{-AT})e ≤ 0` along `ė = (A - LC)e`.
DECISION: `W̄_{o,T}` is the approved `obsGramian (-A) C T` and `W_o(0, T)` the approved
`obsGramian A C T`; `e^{-AᵀT}` is `(expm (-A) T)ᵀ`; error trajectories are solutions on `ℝ`
(approved `conv-zi-solution`); "Lyapunov function" is `W̄_{o,T}` positive definite together with
the derivative formula and its sign. -/
theorem observer_gramian (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (ho : ∀ T, 0 < T → ObservableOn A C T) (T : ℝ) (hT : 0 < T) :
    let W := obsGramian (-A) C T
    let E := (expm (-A) T)ᵀ * Cᵀ * C * expm (-A) T
    let L := W⁻¹ * Cᵀ
    W = (expm (-A) T)ᵀ * obsGramian A C T * expm (-A) T ∧
    W.PosDef ∧
    Aᵀ * W + W * A = Cᵀ * C - E ∧
    IsHurwitz (A - L * C) ∧
    ∀ e : ℝ → Fin n → ℝ, (∀ t, HasDerivAt e ((A - L * C) *ᵥ e t) t) → ∀ t,
      HasDerivAt (fun s => e s ⬝ᵥ (W *ᵥ e s)) (-(e t ⬝ᵥ ((Cᵀ * C + E) *ᵥ e t))) t ∧
      -(e t ⬝ᵥ ((Cᵀ * C + E) *ᵥ e t)) ≤ 0 :=
  LinearSystems.observer_gramian_gain A C ho T hT

namespace GramianEx



variable {n m p : ℕ}



/-- Helper (l18:ex:gramian): `e^{Nt} = [1, at; 0, 1]` for `N = [0, a; 0, 0]`. -/
theorem gramex_expm_nil (a t : ℝ) : expm !![(0 : ℝ), a; 0, 0] t = !![1, t * a; 0, 1] := by
  have hA2 : (!![(0 : ℝ), a; 0, 0]) ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hzero : ∀ k ∉ Finset.range 2,
      ((k.factorial : ℝ)⁻¹) • (t • !![(0 : ℝ), a; 0, 0]) ^ k = 0 := by
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [smul_pow, pow_add (!![(0 : ℝ), a; 0, 0]) 2 j, hA2, zero_mul, smul_zero, smul_zero]
  unfold expm
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum hzero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ]

end GramianEx

open GramianEx in
/-- `l18:ex:gramian` For the cart with a position sensor, `e^{-Aτ} = [1, -τ; 0, 1]`,
`Ce^{-Aτ} = [1, -τ]`, `W̄_{o,T} = [T, -T²/2; -T²/2, T³/3]`, which is `e^{-AᵀT}W_o(0, T)e^{-AT}` with
`W_o(0, T) = [T, T²/2; T²/2, T³/3]`; `det W̄_{o,T} = T⁴/3 - T⁴/4 = T⁴/12`,
`W̄_{o,T}⁻¹ = (12/T⁴)[T³/3, T²/2; T²/2, T]`, `L = (4/T, 6/T²)ᵀ`, `A - LC = [-4/T, 1; -6/T², 0]`,
`det(λI - A + LC) = λ² + (4/T)λ + 6/T² = (λ + 2/T)² + 2/T²`, roots `(-2 ± i√2)/T`. The observer is
stable for every `T`, with damping ratio `2/√6 ≈ 0.82` independent of `T` and natural frequency
`√6/T`. For `T = 1`: `L = (4, 6)ᵀ`, error eigenvalues `-2 ± i√2`. Check of the identity:
`CᵀC = [1, 0; 0, 0]`, `e^{-AᵀT}CᵀCe^{-AT} = [1, -T; -T, T²]`,
`AᵀW̄ + W̄A = [0, 0; T, -T²/2] + [0, T; 0, -T²/2] = [0, T; T, -T²]`, which is their difference.
DECISION: "damping ratio `ζ` and natural frequency `ω`" is the identity
`λ² + (4/T)λ + 6/T² = λ² + 2ζωλ + ω²` with `ζ = 2/√6`, `ω = √6/T`. -/
theorem gramian_example (T : ℝ) (hT : 0 < T) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let W := obsGramian (-A) C T
    let L := W⁻¹ * Cᵀ
    (∀ τ : ℝ, expm (-A) τ = !![1, -τ; 0, 1] ∧ C * expm (-A) τ = !![1, -τ]) ∧
    W = !![T, -T ^ 2 / 2; -T ^ 2 / 2, T ^ 3 / 3] ∧
    obsGramian A C T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] ∧
    W = (expm (-A) T)ᵀ * obsGramian A C T * expm (-A) T ∧
    W.det = T ^ 4 / 3 - T ^ 4 / 4 ∧ W.det = T ^ 4 / 12 ∧
    W⁻¹ = (12 / T ^ 4) • !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] ∧
    L = !![4 / T; 6 / T ^ 2] ∧
    A - L * C = !![-4 / T, 1; -6 / T ^ 2, 0] ∧
    (A - L * C).charpoly = X ^ 2 + Polynomial.C (4 / T) * X + Polynomial.C (6 / T ^ 2) ∧
    (A - L * C).charpoly = (X + Polynomial.C (2 / T)) ^ 2 + Polynomial.C (2 / T ^ 2) ∧
    spectrum ℂ (toℂ (A - L * C)) =
      {(-2 + Complex.I * Real.sqrt 2) / T, (-2 - Complex.I * Real.sqrt 2) / T} ∧
    IsHurwitz (A - L * C) ∧
    (A - L * C).charpoly = X ^ 2 +
      Polynomial.C (2 * (2 / Real.sqrt 6) * (Real.sqrt 6 / T)) * X +
      Polynomial.C ((Real.sqrt 6 / T) ^ 2) ∧
    |2 / Real.sqrt 6 - 0.82| < 0.005 ∧
    (T = 1 → L = !![4; 6] ∧ spectrum ℂ (toℂ (A - L * C)) =
      {-2 + Complex.I * Real.sqrt 2, -2 - Complex.I * Real.sqrt 2}) ∧
    Cᵀ * C = !![1, 0; 0, 0] ∧
    (expm (-A) T)ᵀ * Cᵀ * C * expm (-A) T = !![1, -T; -T, T ^ 2] ∧
    Aᵀ * W = !![0, 0; T, -T ^ 2 / 2] ∧ W * A = !![0, T; 0, -T ^ 2 / 2] ∧
    Aᵀ * W + W * A = !![0, T; T, -T ^ 2] ∧
    Aᵀ * W + W * A = Cᵀ * C - (expm (-A) T)ᵀ * Cᵀ * C * expm (-A) T := by
  intro A C W L
  have hT0 : T ≠ 0 := hT.ne'
  have hnA : -A = !![(0 : ℝ), -1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hEn : ∀ τ, expm (-A) τ = !![1, -τ; 0, 1] := fun τ => by
    rw [hnA, gramex_expm_nil]; simp
  have hE : ∀ τ, expm A τ = !![1, τ; 0, 1] := fun τ => by
    rw [gramex_expm_nil]; simp
  have hin : ∀ τ, (expm (-A) τ)ᵀ * Cᵀ * C * expm (-A) τ = !![1, -τ; -τ, τ ^ 2] := fun τ => by
    rw [hEn]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hi : ∀ τ, (expm A τ)ᵀ * Cᵀ * C * expm A τ = !![1, τ; τ, τ ^ 2] := fun τ => by
    rw [hE]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hng : ∫ t in (0)..T, -t = -(T ^ 2 / 2) := by
    rw [intervalIntegral.integral_neg, integral_id]; ring
  have hW : W = !![T, -T ^ 2 / 2; -T ^ 2 / 2, T ^ 3 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, obsGramian, hin, integral_pow, hng] <;> ring
  have hG : obsGramian A C T = !![T, T ^ 2 / 2; T ^ 2 / 2, T ^ 3 / 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [obsGramian, hi, integral_pow]
  have hdet : W.det = T ^ 4 / 3 - T ^ 4 / 4 := by
    rw [hW, det_fin_two_of]; ring
  have hWi : W⁻¹ = (12 / T ^ 4) • !![T ^ 3 / 3, T ^ 2 / 2; T ^ 2 / 2, T] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hL : L = !![4 / T; 6 / T ^ 2] := by
    simp only [L, hWi, C]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hM : A - L * C = !![-4 / T, 1; -6 / T ^ 2, 0] := by
    rw [hL]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, C, neg_div]
  have hcp : (A - L * C).charpoly =
      X ^ 2 + Polynomial.C (4 / T) * X + Polynomial.C (6 / T ^ 2) := by
    rw [charpoly_fin_two, hM, trace_fin_two_of, det_fin_two_of,
      show -4 / T + 0 = -(4 / T) by ring, show -4 / T * 0 - 1 * (-6 / T ^ 2) = 6 / T ^ 2 by ring,
      map_neg]
    ring
  have hspec : ∀ T' : ℝ, T' ≠ 0 → spectrum ℂ (toℂ !![-4 / T', 1; -6 / T' ^ 2, 0]) =
      {(-2 + Complex.I * Real.sqrt 2) / T', (-2 - Complex.I * Real.sqrt 2) / T'} := by
    intro T' hT'
    refine spectrum_toℂ_fin_two _ _ _ fun μ => ?_
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hT'c : (T' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    push_cast
    field_simp
    linear_combination ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.I_sq - hs
  have h6 : (2 : ℝ) / Real.sqrt 6 = Real.sqrt 6 / 3 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
    have hp : 0 < Real.sqrt 6 := by positivity
    field_simp
    linarith
  have hT2 : ((X + Polynomial.C (2 / T)) ^ 2 + Polynomial.C (2 / T ^ 2) : ℝ[X]) =
      X ^ 2 + Polynomial.C (4 / T) * X + Polynomial.C (6 / T ^ 2) := by
    rw [show 4 / T = 2 * (2 / T) by ring, show 6 / T ^ 2 = (2 / T) ^ 2 + 2 / T ^ 2 by ring,
      Polynomial.C_mul, Polynomial.C_add, Polynomial.C_pow, map_ofNat]
    ring
  have hzw : 2 * (2 / Real.sqrt 6) * (Real.sqrt 6 / T) = 4 / T := by
    have hp : Real.sqrt 6 ≠ 0 := by positivity
    field_simp
    ring
  have hw2 : (Real.sqrt 6 / T) ^ 2 = 6 / T ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨fun τ => ⟨hEn τ, ?_⟩, hW, hG, ?_, hdet, by rw [hdet]; ring, hWi, hL, hM, hcp,
    by rw [hcp, hT2], by rw [hM]; exact hspec T hT0, ?_, by rw [hcp, hzw, hw2], ?_,
    fun h1 => ?_, ?_, hin T, ?_, ?_, ?_, ?_⟩
  · rw [hEn]
    ext i j; fin_cases i; fin_cases j <;> simp [C]
  · rw [hW, hG, hEn]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro μ hμ
    rw [hM, hspec T hT0] at hμ
    rcases hμ with rfl | rfl <;>
      simpa [Complex.div_ofReal_re] using div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hT
  · have h1 : (2.449 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have h2 : Real.sqrt 6 < 2.4495 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [h6, abs_sub_lt_iff]
    constructor <;> linarith
  · subst h1
    refine ⟨by rw [hL]; norm_num, ?_⟩
    rw [hM, hspec 1 one_ne_zero]
    simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  · rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hW]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hin T, hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### 18.5.1 Observers for time-varying systems -/

/-- `l18:thm:ltv` Let the plant run from `t₀`, `Φ` the state transition matrix of `ẋ = A(t)x`,
`T > 0`, and for `t ≥ t₀ + T` let `W̄_o(t) = ∫_{t-T}^t Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, which equals
`Φ(t - T, t)ᵀW_o(t - T, t)Φ(t - T, t)`. Then `W̄_o(t)` is symmetric, positive definite iff the
system is observable on `[t - T, t]`, and `AᵀW̄_o + W̄_oA + (d/dt)W̄_o = CᵀC - E`, with
`E(t) = Φ(t - T, t)ᵀC(t - T)ᵀC(t - T)Φ(t - T, t) ≥ 0`. If moreover `ηI ≤ W̄_o(t) ≤ ρI` for all
`t ≥ t₀ + T`, the gain `L(t) = W̄_o(t)⁻¹C(t)ᵀ` (`t ≥ t₀ + T`) makes `ė = (A(t) - L(t)C(t))e`
uniformly stable, `‖e(t)‖₂ ≤ √(ρ/η)‖e(t₁)‖₂` for all `t ≥ t₁ ≥ t₀ + T`, and
`V(t, e) = eᵀW̄_o(t)e` is nonincreasing along every error trajectory.
DECISION: `A`, `C` are continuous on `ℝ` (§18.5.1, "with `A(·)`, `B(·)`, `C(·)` continuous"; Ch.
17's
§17.6.1 also assumed boundedness, this section does not, and its example has an unbounded `C`);
`W̄_o` is the approved `obsSlidingGramian`, `W_o(t - T, t)` the approved `ltvObsGramian`, observable
on `[t - T, t]` the approved `LTVObservableOn`; the derivative is a matrix derivative in the local
`linftyOp` norm (approved `conv-ltv-coefficients`); `η > 0` (positive definite) and the sandwich is
`PosSemidef` of the differences (as `IsUniformlyControllable`); error trajectories are solutions on
`[t₁, ∞)`, `t₁ ≥ t₀ + T` (approved `IsLTVSolutionOn`; "any gain on `[t₀, t₀ + T)`" plays no role);
"uniformly stable" is the displayed bound (as in Ch. 17). -/
theorem gramian_observer_ltv (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (hA : Continuous A) (hC : Continuous C)
    (t₀ T : ℝ) (hT : 0 < T) :
    let W := obsSlidingGramian A C T
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ :=
      fun t => (stm A (t - T) t)ᵀ * (C (t - T))ᵀ * C (t - T) * stm A (t - T) t
    (∀ t, t₀ + T ≤ t →
      W t = (stm A (t - T) t)ᵀ * ltvObsGramian A C (t - T) t * stm A (t - T) t ∧
      (W t)ᵀ = W t ∧ ((W t).PosDef ↔ LTVObservableOn A C (t - T) t) ∧
      (∃ W' : Matrix (Fin n) (Fin n) ℝ, HasDerivAt W W' t ∧
        (A t)ᵀ * W t + W t * A t + W' = (C t)ᵀ * C t - E t) ∧
      (E t).PosSemidef) ∧
    ∀ η ρ : ℝ, 0 < η → (∀ t, t₀ + T ≤ t →
        (W t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
          (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - W t).PosSemidef) →
      let L : ℝ → Matrix (Fin n) (Fin p) ℝ := fun t => (W t)⁻¹ * (C t)ᵀ
      ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
        IsLTVSolutionOn (Set.Ici t₁) (fun t => A t - L t * C t) e →
        (∀ t, t₁ ≤ t →
          Real.sqrt (e t ⬝ᵥ e t) ≤ Real.sqrt (ρ / η) * Real.sqrt (e t₁ ⬝ᵥ e t₁)) ∧
        AntitoneOn (fun t => e t ⬝ᵥ (W t *ᵥ e t)) (Set.Ici t₁) :=
  LinearSystems.obsSlidingGramian_observer_gain A C hA hC t₀ T hT

/-- `l18:cor:rate` Under the hypotheses of l18:thm:ltv, let `γ > 0`,
`W̄_{o,γ}(t) = ∫_{t-T}^t e^{2γ(τ - t)}Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ` and
`L_γ(t) = W̄_{o,γ}(t)⁻¹C(t)ᵀ` (`t ≥ t₀ + T`). Then the error of the observer with gain `L_γ`
satisfies `‖e(t)‖₂ ≤ e^{γT}√(ρ/η)e^{-γ(t - t₁)}‖e(t₁)‖₂` for all `t ≥ t₁ ≥ t₀ + T`, so the error
dynamics are uniformly exponentially stable with rate `γ`.
DECISION: as l18:thm:ltv (the sandwich on the unweighted `W̄_o`); `W̄_{o,γ}` is the approved
`weightedObsSlidingGramian`; "uniformly exponentially stable with rate `γ`" is the displayed bound
(as in Ch. 17). -/
theorem gramian_observer_rate (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (hA : Continuous A) (hC : Continuous C)
    (t₀ T : ℝ) (hT : 0 < T) (η ρ : ℝ) (hη : 0 < η)
    (hW : ∀ t, t₀ + T ≤ t →
      (obsSlidingGramian A C T t - η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
        (ρ • (1 : Matrix (Fin n) (Fin n) ℝ) - obsSlidingGramian A C T t).PosSemidef)
    (γ : ℝ) (hγ : 0 < γ) :
    let L : ℝ → Matrix (Fin n) (Fin p) ℝ :=
      fun t => (weightedObsSlidingGramian A C T γ t)⁻¹ * (C t)ᵀ
    ∀ t₁, t₀ + T ≤ t₁ → ∀ e : ℝ → Fin n → ℝ,
      IsLTVSolutionOn (Set.Ici t₁) (fun t => A t - L t * C t) e →
      ∀ t, t₁ ≤ t → Real.sqrt (e t ⬝ᵥ e t) ≤
        Real.exp (γ * T) * Real.sqrt (ρ / η) * Real.exp (-γ * (t - t₁)) *
          Real.sqrt (e t₁ ⬝ᵥ e t₁) :=
  LinearSystems.weightedObsSlidingGramian_observer_gain A C hA hC t₀ T hT η ρ hη hW γ hγ

namespace LtvEx



variable {n m p : ℕ}



/-- Helper (l18:ex:ltv): `e^{0t} = I`. -/
theorem ltvex_expm_zero (s : ℝ) : expm (0 : Matrix (Fin 2) (Fin 2) ℝ) s = 1 := by
  simp [expm]

/-- Helper (l18:ex:ltv): `Φ = I` for `A = 0`. -/
theorem ltvex_stm (t τ : ℝ) : stm (fun _ : ℝ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) t τ = 1 := by
  rw [stm_const_eq_expm, ltvex_expm_zero]

/-- Helper (l18:ex:ltv): the frozen pair `(0, [1, t_b])` is not observable. -/
theorem ltvex_not_obs (tb T : ℝ) :
    ¬ ObservableOn (0 : Matrix (Fin 2) (Fin 2) ℝ) (!![1, tb] : Matrix (Fin 1) (Fin 2) ℝ) T := by
  intro h
  have h1 := congrFun (h ![tb, -1] 0 fun t _ => by
    ext i; fin_cases i; simp [ltvex_expm_zero, mulVec, dotProduct, Fin.sum_univ_two]) 1
  simp at h1

/-- Helper (l18:ex:ltv): the rotating sensor is observable on every interval. -/
theorem ltvex_ltvObs (a b : ℝ) (hab : a < b) :
    LTVObservableOn (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) a b := by
  rintro x x' ⟨S, hS⟩
  have hinf : (Set.Icc a b \ (S : Set ℝ)).Infinite := (Set.Icc_infinite hab).sdiff S.finite_toSet
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hinf.nontrivial
  have key : ∀ t ∈ Set.Icc a b \ (S : Set ℝ), x 0 + t * x 1 = x' 0 + t * x' 1 := by
    intro t ht
    have := congrFun (hS t ht.1 ht.2) 0
    simpa [ltvex_stm, mulVec, dotProduct, Fin.sum_univ_two] using this
  have e1 := key t₁ ht₁
  have e2 := key t₂ ht₂
  have h1 : x 1 = x' 1 := by
    have : (t₁ - t₂) * (x 1 - x' 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · linarith
  have h0 : x 0 = x' 0 := by rw [h1] at e1; linarith
  funext i; fin_cases i
  · exact h0
  · exact h1

/-- Helper (l18:ex:ltv): the sliding Gramian of the rotating sensor. -/
theorem ltvex_W (T t : ℝ) :
    obsSlidingGramian (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) T t =
      !![T, T / 2 * (2 * t - T); T / 2 * (2 * t - T),
        T / 3 * (3 * t ^ 2 - 3 * t * T + T ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [obsSlidingGramian, ltvex_stm, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two,
      integral_pow] <;>
    ring

/-- Helper (l18:ex:ltv): `e^{-A_cart τ} = [1, -τ; 0, 1]`. -/
theorem ltvex_expm_cart (τ : ℝ) :
    expm (-(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) τ = !![1, -τ; 0, 1] := by
  refine expm_eq_of_hasDerivAt_entries _ (fun s => !![1, -s; 0, 1]) ?_ ?_ τ
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j s
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hasDerivAt_const, hasDerivAt_neg]

set_option linter.flexible false in
/-- Helper (l18:ex:ltv): the cart's backward Gramian `W̄_{o,T}`. -/
theorem ltvex_obsGramian_cart (T : ℝ) :
    obsGramian (-(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)
      T = !![T, -T ^ 2 / 2; -T ^ 2 / 2, T ^ 3 / 3] := by
  ext i j
  simp only [obsGramian, ltvex_expm_cart, of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, integral_pow] <;>
    first | ring1 | (rw [intervalIntegral.integral_neg, integral_id]; ring)

/-- Helper (l18:ex:ltv): `M⁻¹ * (M * B) = B` written for a solved product. -/
theorem ltvex_inv_mul_eq {k : ℕ} {M : Matrix (Fin 2) (Fin 2) ℝ} {B X : Matrix (Fin 2) (Fin k) ℝ}
    (hM : M.det ≠ 0) (h : M * X = B) : M⁻¹ * B = X := by
  rw [← h, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hM)]

/-- Helper (l18:ex:ltv): a `2 × 2` matrix with a nonzero column combination and a nonzero
left null vector has rank one. -/
theorem ltvex_rank_one (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (hv : M *ᵥ v ≠ 0)
    (η : Fin 2 → ℝ) (hη : η ≠ 0) (h : η ᵥ* M = 0) : M.rank = 1 := by
  have h2 : M.rank ≤ 2 := M.rank_le_card_height.trans (Fintype.card_fin 2).le
  have hne2 : M.rank ≠ 2 := fun h' => hη ((rank_eq_iff_vecMul M).mp h' η h)
  have hne0 : M.rank ≠ 0 := by
    intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
    have : M *ᵥ v ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    exact hv this
  omega

set_option linter.flexible false in
/-- Helper (l18:ex:ltv): the frozen facts at each instant `t`. -/
theorem ltvex_frozen (T : ℝ) (hT : 0 < T) (t : ℝ) :
    let W := obsSlidingGramian (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) T
    let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t => (W t)⁻¹ * (!![1, t])ᵀ
    W t = !![T, T / 2 * (2 * t - T); T / 2 * (2 * t - T),
        T / 3 * (3 * t ^ 2 - 3 * t * T + T ^ 2)] ∧
      (W t).det = T ^ 4 / 12 ∧
      (W t).det = (obsGramian (-(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) T).det ∧
      (W t).PosDef ∧
      L t = (1 / T ^ 2) • !![4 * T - 6 * t; 6] ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t] =
        (1 / T ^ 2) • !![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t]).rank = 1 ∧
      ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t]).trace = -4 / T ∧
      spectrum ℂ (toℂ ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t])) =
        {0, ((-4 / T : ℝ) : ℂ)} := by
  intro W L
  have hT0 : T ≠ 0 := hT.ne'
  have hW : W t = !![T, T / 2 * (2 * t - T); T / 2 * (2 * t - T),
      T / 3 * (3 * t ^ 2 - 3 * t * T + T ^ 2)] := ltvex_W T t
  have hdet : (W t).det = T ^ 4 / 12 := by
    rw [hW, det_fin_two_of]; ring
  have hL : L t = (1 / T ^ 2) • !![4 * T - 6 * t; 6] := by
    refine ltvex_inv_mul_eq (by rw [hdet]; positivity) ?_
    rw [hW]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  have hF : (0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t] =
      (1 / T ^ 2) • !![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] := by
    rw [hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have htr : ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t]).trace = -4 / T := by
    rw [hF, trace_fin_two]
    simp
    field_simp
    ring
  have hdF : ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t]).det = 0 := by
    rw [hF, det_fin_two]
    simp
    ring
  refine ⟨hW, hdet, ?_, ?_, hL, hF, ?_, htr, ?_⟩
  · rw [hdet, ltvex_obsGramian_cart, det_fin_two_of]; ring
  · rw [hW]
    exact posDef_fin_two_of _ _ _ hT (by nlinarith [pow_pos hT 4])
  · refine ltvex_rank_one _ ![1, 0] ?_ ![6, 6 * t - 4 * T] ?_ ?_
    · rw [hF]
      intro h
      have := congrFun h 1
      simp [mulVec, dotProduct, Fin.sum_univ_two] at this
      exact hT0 this
    · intro h
      have := congrFun h 0
      simp at this
    · rw [hF]
      ext j
      fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  · apply switched_spectrum_of_charpoly
    have hmap : (toℂ ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t])).charpoly =
        ((0 : Matrix (Fin 2) (Fin 2) ℝ) - L t * !![1, t]).charpoly.map Complex.ofRealHom :=
      Matrix.charpoly_map _ Complex.ofRealHom
    rw [hmap, charpoly_fin_two_eq_X_sub_C_mul_of_trace_det _ 0 (-4 / T) (by rw [htr]; ring)
        (by rw [hdF]; ring)]
    simp

/-- Helper (l18:ex:ltv): `M_T` is the cart's Gramian-gain error matrix, with spectrum
`(-2 ± i√2)/T`. -/
theorem ltvex_M (T : ℝ) (hT : 0 < T) :
    (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, 1; 0, 0] - (obsGramian (-(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) T)⁻¹ * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ *
          (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) ∧
    spectrum ℂ (toℂ (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
      {(-2 + Complex.I * Real.sqrt 2) / T, (-2 - Complex.I * Real.sqrt 2) / T} := by
  have hT0 : T ≠ 0 := hT.ne'
  constructor
  · have hG : (obsGramian (-(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ))
        (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) T)⁻¹ * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)ᵀ =
        !![4 / T; 6 / T ^ 2] := by
      rw [ltvex_obsGramian_cart]
      refine ltvex_inv_mul_eq (by rw [det_fin_two_of]; ring_nf; positivity) ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    rw [hG]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · apply switched_spectrum_of_charpoly
    have h := toℂ_charpoly_fin_two_eq_of_trace_det
      (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) (-2 / T) (Real.sqrt 2 / T)
      (by rw [trace_fin_two_of]; ring)
      (by simp only [det_fin_two_of, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          field_simp; ring)
    rw [h]
    have e1 : ((-2 / T : ℝ) : ℂ) + ((Real.sqrt 2 / T : ℝ) : ℂ) * Complex.I =
        (-2 + Complex.I * Real.sqrt 2) / T := by
      have : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0
      push_cast; field_simp
    have e2 : ((-2 / T : ℝ) : ℂ) - ((Real.sqrt 2 / T : ℝ) : ℂ) * Complex.I =
        (-2 - Complex.I * Real.sqrt 2) / T := by
      have : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0
      push_cast; field_simp
    rw [e1, e2]

/-- Helper (l18:ex:ltv): the error matrix `A - LC` with the Gramian gain, as a function. -/
theorem ltvex_F_eq (T : ℝ) (hT : 0 < T) :
    (fun t => (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ)) t -
      (obsSlidingGramian (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) T t)⁻¹ *
        ((fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) t)ᵀ *
        (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) t) =
      fun t => (1 / T ^ 2) • !![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] := by
  funext t
  exact (ltvex_frozen T hT t).2.2.2.2.2.1

/-- Helper (l18:ex:ltv): `(s, e₂) = (e₁ + te₂, e₂)` solves the constant system `M_T`. -/
theorem ltvex_transform (T : ℝ) (hT : 0 < T) (t₀ : ℝ) (e : ℝ → Fin 2 → ℝ)
    (he : IsLTVSolutionOn (Set.Ici t₀)
      (fun t => (1 / T ^ 2) • !![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t]) e) :
    IsLTVSolutionOn (Set.Ici t₀)
      (fun _ => (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      (fun t => ![e t 0 + t * e t 1, e t 1]) := by
  obtain ⟨hc, S, hS, hd⟩ := he
  have hc0 := continuousOn_pi.1 hc 0
  have hc1 := continuousOn_pi.1 hc 1
  refine ⟨continuousOn_pi.2 fun i => ?_, S, hS, fun t ht hts => ?_⟩
  · fin_cases i
    · exact hc0.add (continuousOn_id.mul hc1)
    · exact hc1
  · have hT0 : T ≠ 0 := hT.ne'
    have h0 := hasDerivWithinAt_pi.1 (hd t ht hts) 0
    have h1 := hasDerivWithinAt_pi.1 (hd t ht hts) 1
    have hs := h0.add ((hasDerivWithinAt_id t _).mul h1)
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · refine hs.congr_deriv ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
    · refine h1.congr_deriv ?_
      simp [mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring

/-- Helper (l18:ex:ltv): a solution of a constant system on `[t₀, ∞)` is `e^{M(t - t₀)}z(t₀)`. -/
theorem ltvex_const_sol (M : Matrix (Fin 2) (Fin 2) ℝ) (t₀ : ℝ) (z : ℝ → Fin 2 → ℝ)
    (hz : IsLTVSolutionOn (Set.Ici t₀) (fun _ => M) z) (t : ℝ) (ht : t₀ ≤ t) :
    z t = expm M (t - t₀) *ᵥ z t₀ := by
  rw [ltvSolution_eq_stm_mulVec Set.ordConnected_Ici
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) Set.self_mem_Ici hz ht,
    stm_const_eq_expm]

/-- Helper (l18:ex:ltv): derivative of `e^{-2τ/T}(a cos(ωτ) + b sin(ωτ))`, `ω = √2/T`. -/
theorem ltvex_hasDerivAt_damped (T a b τ : ℝ) :
    HasDerivAt (fun τ => Real.exp (-2 / T * τ) *
        (a * Real.cos (Real.sqrt 2 / T * τ) + b * Real.sin (Real.sqrt 2 / T * τ)))
      (Real.exp (-2 / T * τ) *
        ((-2 / T * a + Real.sqrt 2 / T * b) * Real.cos (Real.sqrt 2 / T * τ) +
          (-2 / T * b - Real.sqrt 2 / T * a) * Real.sin (Real.sqrt 2 / T * τ))) τ := by
  have hE : HasDerivAt (fun τ => Real.exp (-2 / T * τ)) (Real.exp (-2 / T * τ) * (-2 / T)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (-2 / T)).exp
  have hcos : HasDerivAt (fun τ => Real.cos (Real.sqrt 2 / T * τ))
      (-Real.sin (Real.sqrt 2 / T * τ) * (Real.sqrt 2 / T)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (Real.sqrt 2 / T)).cos
  have hsin : HasDerivAt (fun τ => Real.sin (Real.sqrt 2 / T * τ))
      (Real.cos (Real.sqrt 2 / T * τ) * (Real.sqrt 2 / T)) τ := by
    simpa using ((hasDerivAt_id τ).const_mul (Real.sqrt 2 / T)).sin
  refine (hE.mul ((hcos.const_mul a).add (hsin.const_mul b))).congr_deriv ?_
  simp only [Pi.add_apply]
  ring

/-- Helper (l18:ex:ltv): `e^{M_Tτ} = e^{-2τ/T}(cos(ωτ)I + sin(ωτ)/ω (M_T + (2/T)I))`,
`ω = √2/T`, entrywise. -/
theorem ltvex_expm_M (T : ℝ) (hT : 0 < T) (τ : ℝ) :
    expm (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) τ =
      !![Real.exp (-2 / T * τ) *
          (1 * Real.cos (Real.sqrt 2 / T * τ) + -Real.sqrt 2 * Real.sin (Real.sqrt 2 / T * τ)),
        Real.exp (-2 / T * τ) *
          (0 * Real.cos (Real.sqrt 2 / T * τ) + T / Real.sqrt 2 * Real.sin (Real.sqrt 2 / T * τ));
        Real.exp (-2 / T * τ) *
          (0 * Real.cos (Real.sqrt 2 / T * τ) +
            -(3 * Real.sqrt 2 / T) * Real.sin (Real.sqrt 2 / T * τ)),
        Real.exp (-2 / T * τ) *
          (1 * Real.cos (Real.sqrt 2 / T * τ) + Real.sqrt 2 * Real.sin (Real.sqrt 2 / T * τ))] := by
  have hT0 : T ≠ 0 := hT.ne'
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  refine expm_eq_of_hasDerivAt_entries _ (fun s => !![Real.exp (-2 / T * s) *
              (1 * Real.cos (Real.sqrt 2 / T * s) + -Real.sqrt 2 * Real.sin (Real.sqrt 2 / T * s)),
            Real.exp (-2 / T * s) *
              (0 * Real.cos (Real.sqrt 2 / T * s) +
                T / Real.sqrt 2 * Real.sin (Real.sqrt 2 / T * s));
            Real.exp (-2 / T * s) *
              (0 * Real.cos (Real.sqrt 2 / T * s) +
                -(3 * Real.sqrt 2 / T) * Real.sin (Real.sqrt 2 / T * s)),
            Real.exp (-2 / T * s) *
              (1 * Real.cos (Real.sqrt 2 / T * s) +
                Real.sqrt 2 * Real.sin (Real.sqrt 2 / T * s))]) ?_ ?_ τ
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro i j s
    fin_cases i <;> fin_cases j
    · refine (ltvex_hasDerivAt_damped T 1 (-Real.sqrt 2) s).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring_nf
      simp only [h2]
      ring
    · refine (ltvex_hasDerivAt_damped T 0 (T / Real.sqrt 2) s).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring_nf
      simp only [h2]
      ring
    · refine (ltvex_hasDerivAt_damped T 0 (-(3 * Real.sqrt 2 / T)) s).congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring_nf
      simp only [h2]
      ring
    · refine (ltvex_hasDerivAt_damped T 1 (Real.sqrt 2) s).congr_deriv ?_
      have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring_nf
      simp only [h2, h3]
      ring

/-- Helper (l18:ex:ltv): `([1, t]v)₁ = v₁ + tv₂`. -/
theorem ltvex_C_mulVec (t : ℝ) (v : Fin 2 → ℝ) :
    ((!![1, t] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ v) 0 = v 0 + t * v 1 := by
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- Helper (l18:ex:ltv): `V = zᵀ[6, -2T; -2T, T²]z` decays like `e^{-(4/T)(t - t₀)}` along
`ż = M_Tz`. -/
theorem ltvex_V_decay (T : ℝ) (hT : 0 < T) (t₀ : ℝ) (z : ℝ → Fin 2 → ℝ)
    (hz : IsLTVSolutionOn (Set.Ici t₀)
      (fun _ => (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)) z) (t : ℝ)
    (ht : t₀ ≤ t) :
    6 * z t 0 ^ 2 - 4 * T * (z t 0 * z t 1) + T ^ 2 * z t 1 ^ 2 ≤
      Real.exp (-(4 / T) * (t - t₀)) *
        (6 * z t₀ 0 ^ 2 - 4 * T * (z t₀ 0 * z t₀ 1) + T ^ 2 * z t₀ 1 ^ 2) := by
  obtain ⟨hc, S, hS, hd⟩ := hz
  have hc0 := continuousOn_pi.1 hc 0
  have hc1 := continuousOn_pi.1 hc 1
  have hT0 : T ≠ 0 := hT.ne'
  refine le_exp_mul_of_deriv_le_off (w' := fun u => -(4 / T) *
      (6 * z u 0 ^ 2 - 4 * T * (z u 0 * z u 1) + T ^ 2 * z u 1 ^ 2)) hS
    (((continuousOn_const.mul (hc0.pow 2)).sub (continuousOn_const.mul (hc0.mul hc1))).add
      (continuousOn_const.mul (hc1.pow 2))) (fun u hu hus => ?_) (fun u _ _ => le_rfl) t ht
  have h0 := hasDerivWithinAt_pi.1 (hd u hu hus) 0
  have h1 := hasDerivWithinAt_pi.1 (hd u hu hus) 1
  refine ((((h0.pow 2).const_mul 6).sub ((h0.mul h1).const_mul (4 * T))).add
    ((h1.pow 2).const_mul (T ^ 2))).congr_deriv ?_
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring

/-- Helper (l18:ex:ltv): `‖(s, e₂)‖₂` decays at rate `2/T`, uniformly in the trajectory. -/
theorem ltvex_decay (T : ℝ) (hT : 0 < T) :
    ∃ K : ℝ, ∀ (t₀ : ℝ) (z : ℝ → Fin 2 → ℝ), IsLTVSolutionOn (Set.Ici t₀)
      (fun _ => (!![-4 / T, 1; -6 / T ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)) z → ∀ t, t₀ ≤ t →
        Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2) ≤
          K * Real.exp (-(2 / T) * (t - t₀)) * Real.sqrt (z t₀ 0 ^ 2 + z t₀ 1 ^ 2) := by
  refine ⟨Real.sqrt ((1 + 8 / T ^ 2) * (8 + 2 * T + T ^ 2)), fun t₀ z hz t ht => ?_⟩
  have hT2 : 0 < T ^ 2 := by positivity
  have hV := ltvex_V_decay T hT t₀ z hz t ht
  have hlow : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤
      (1 + 8 / T ^ 2) * (6 * a ^ 2 - 4 * T * (a * b) + T ^ 2 * b ^ 2) := by
    intro a b
    rw [show (1 + 8 / T ^ 2) * (6 * a ^ 2 - 4 * T * (a * b) + T ^ 2 * b ^ 2) =
      (T ^ 2 + 8) * (6 * a ^ 2 - 4 * T * (a * b) + T ^ 2 * b ^ 2) / T ^ 2 by field_simp,
      le_div_iff₀ hT2]
    nlinarith [sq_nonneg (T * a), sq_nonneg (T * (2 * a - T * b)), sq_nonneg (3 * a - T * b),
      sq_nonneg a, sq_nonneg (2 * a - T * b)]
  have hup : ∀ a b : ℝ, 6 * a ^ 2 - 4 * T * (a * b) + T ^ 2 * b ^ 2 ≤
      (8 + 2 * T + T ^ 2) * (a ^ 2 + b ^ 2) := by
    intro a b
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - b), hT, sq_nonneg a, sq_nonneg b]
  have hE : Real.exp (-(4 / T) * (t - t₀)) =
      Real.exp (-(2 / T) * (t - t₀)) * Real.exp (-(2 / T) * (t - t₀)) := by
    rw [← Real.exp_add]; ring_nf
  have hEp := Real.exp_pos (-(4 / T) * (t - t₀))
  have hkey : z t 0 ^ 2 + z t 1 ^ 2 ≤ (1 + 8 / T ^ 2) * (8 + 2 * T + T ^ 2) *
      Real.exp (-(4 / T) * (t - t₀)) * (z t₀ 0 ^ 2 + z t₀ 1 ^ 2) := by
    have h1 := hlow (z t 0) (z t 1)
    have h2 := hup (z t₀ 0) (z t₀ 1)
    have hc : 0 ≤ 1 + 8 / T ^ 2 := by positivity
    calc z t 0 ^ 2 + z t 1 ^ 2 ≤ (1 + 8 / T ^ 2) *
          (Real.exp (-(4 / T) * (t - t₀)) * ((8 + 2 * T + T ^ 2) * (z t₀ 0 ^ 2 + z t₀ 1 ^ 2))) :=
          h1.trans (mul_le_mul_of_nonneg_left (hV.trans
            (mul_le_mul_of_nonneg_left h2 hEp.le)) hc)
      _ = _ := by ring
  calc Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2) ≤ Real.sqrt ((1 + 8 / T ^ 2) * (8 + 2 * T + T ^ 2) *
        Real.exp (-(4 / T) * (t - t₀)) * (z t₀ 0 ^ 2 + z t₀ 1 ^ 2)) := Real.sqrt_le_sqrt hkey
    _ = _ := by
      rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul' _ hEp.le, hE,
        Real.sqrt_mul_self (Real.exp_pos _).le]

/-- Helper (l18:ex:ltv): `(1 + t)e^{-c(t - t₀)} → 0` for `c > 0`. -/
theorem ltvex_tendsto_lin_exp (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    Tendsto (fun t => (1 + t) * Real.exp (-c * (t - t₀))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t => c * t) atTop atTop := tendsto_id.const_mul_atTop hc
  have h1 : Tendsto (fun t => Real.exp (-(c * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have h2 : Tendsto (fun t => 1 / c * ((c * t) ^ 1 * Real.exp (-(c * t)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin).const_mul (1 / c)
  have h3 := (h1.add h2).const_mul (Real.exp (c * t₀))
  rw [add_zero, mul_zero] at h3
  refine h3.congr fun t => ?_
  have : Real.exp (-c * (t - t₀)) = Real.exp (c * t₀) * Real.exp (-(c * t)) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]
  field_simp

/-- Helper (l18:ex:ltv): every error trajectory with the Gramian gain tends to `0`. -/
theorem ltvex_tendsto (T : ℝ) (hT : 0 < T) (t₀ : ℝ) (e : ℝ → Fin 2 → ℝ)
    (he : IsLTVSolutionOn (Set.Ici t₀)
      (fun t => (1 / T ^ 2) • !![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t]) e) :
    Tendsto e atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := ltvex_decay T hT
  have hz := hK t₀ _ (ltvex_transform T hT t₀ e he)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
  set B := K * Real.sqrt ((e t₀ 0 + t₀ * e t₀ 1) ^ 2 + e t₀ 1 ^ 2)
  have hlim := (ltvex_tendsto_lin_exp (2 / T) (by positivity) t₀).const_mul B
  rw [mul_zero] at hlim
  have hb : ∀ t, max t₀ 0 ≤ t → ∀ i, ‖e t i‖ ≤ B * ((1 + t) * Real.exp (-(2 / T) * (t - t₀))) := by
    intro t ht i
    have ht₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
    have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
    have h := hz t ht₀
    have hN := Real.sqrt_nonneg ((e t 0 + t * e t 1) ^ 2 + e t 1 ^ 2)
    have hD : Real.sqrt ((e t 0 + t * e t 1) ^ 2 + e t 1 ^ 2) ≤
        B * Real.exp (-(2 / T) * (t - t₀)) := by
      rw [show B * Real.exp (-(2 / T) * (t - t₀)) = K * Real.exp (-(2 / T) * (t - t₀)) *
        Real.sqrt ((e t₀ 0 + t₀ * e t₀ 1) ^ 2 + e t₀ 1 ^ 2) by ring]
      exact h
    have hs0 : |e t 0 + t * e t 1| ≤ Real.sqrt ((e t 0 + t * e t 1) ^ 2 + e t 1 ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (e t 1)])
    have hs1 : |e t 1| ≤ Real.sqrt ((e t 0 + t * e t 1) ^ 2 + e t 1 ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg (e t 0 + t * e t 1)])
    rw [Real.norm_eq_abs]
    fin_cases i
    · have : |e t 0| ≤ |e t 0 + t * e t 1| + t * |e t 1| := by
        calc |e t 0| = |(e t 0 + t * e t 1) - t * e t 1| := by ring_nf
          _ ≤ |e t 0 + t * e t 1| + |t * e t 1| := abs_sub _ _
          _ = _ := by rw [abs_mul, abs_of_nonneg ht0]
      simp only [Fin.zero_eta]
      nlinarith
    · simp only [Fin.mk_one]
      nlinarith
  rw [tendsto_pi_nhds]
  intro i
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨max t₀ 0, fun t ht => hb t ht i⟩) hlim

set_option linter.flexible false in
/-- Helper (l18:ex:ltv): no uniform upper bound `W̄_o(t) ≤ ρI` on `[0, ∞)`. -/
theorem ltvex_no_upper (T : ℝ) (hT : 0 < T) :
    ¬ ∃ ρ : ℝ, ∀ t, 0 ≤ t → (ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      obsSlidingGramian (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) T t).PosSemidef := by
  rintro ⟨ρ, hρ⟩
  set t := T + 1 + |ρ| / T with htd
  have ht : 0 ≤ t := by positivity
  have h := (posSemidef_iff_dotProduct_mulVec.1 (hρ t ht)).2 ![0, 1]
  rw [ltvex_W] at h
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h
  have h1 : T * (|ρ| / T) = |ρ| := by field_simp
  have h2 : 1 ≤ t - T := by rw [htd]; have := div_nonneg (abs_nonneg ρ) hT.le; linarith
  have h3 : |ρ| / T ≤ t := by rw [htd]; linarith
  nlinarith [le_abs_self ρ, mul_le_mul_of_nonneg_left h3 hT.le, pow_pos hT 3,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hT.le ht)]

set_option linter.flexible false in
/-- Helper (l18:ex:ltv): no uniform lower bound `ηI ≤ W̄_o(t)`, `η > 0`, on `[0, ∞)`. -/
theorem ltvex_no_lower (T : ℝ) (hT : 0 < T) :
    ¬ ∃ η : ℝ, 0 < η ∧ ∀ t, 0 ≤ t → (obsSlidingGramian (fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun t => (!![1, t] : Matrix (Fin 1) (Fin 2) ℝ)) T t -
          η • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  rintro ⟨η, hη, hW⟩
  set t := T / 2 + T ^ 3 / (12 * η) + 1 with htd
  have ht : 0 ≤ t := by positivity
  have h := (posSemidef_iff_dotProduct_mulVec.1 (hW t ht)).2 ![T / 2 - t, 1]
  rw [ltvex_W] at h
  simp [mulVec, dotProduct, Fin.sum_univ_two] at h
  have hq : T / 2 - t = -(T ^ 3 / (12 * η) + 1) := by rw [htd]; ring
  have he : η * (T ^ 3 / (12 * η)) = T ^ 3 / 12 := by field_simp
  have hp : 0 ≤ T ^ 3 / (12 * η) := by positivity
  have hid : (T / 2 - t) * (T * (T / 2 - t) + T / 2 * (2 * t - T)) +
      (T / 2 * (2 * t - T) * (T / 2 - t) + T / 3 * (3 * t ^ 2 - 3 * t * T + T ^ 2)) =
        T ^ 3 / 12 := by ring
  rw [hq] at h hid
  nlinarith [sq_nonneg (T ^ 3 / (12 * η)), mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hp (show (1 : ℝ) ≤ T ^ 3 / (12 * η) + 1 by linarith)) hη.le]

set_option linter.flexible false in
/-- Helper (l18:ex:ltv): the error matrix with the Gramian gain is continuous. -/
theorem ltvex_F_continuous (T : ℝ) :
    Continuous fun t : ℝ =>
      (1 / T ^ 2) • (!![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] :
        Matrix (Fin 2) (Fin 2) ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

set_option linter.flexible false in
/-- Helper (l18:ex:ltv): the error dynamics with the Gramian gain are not uniformly stable. -/
theorem ltvex_not_uniform (T : ℝ) (hT : 0 < T) :
    ¬ IsUniformlyStableLTV (fun t : ℝ =>
      (1 / T ^ 2) • (!![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hU
  obtain ⟨δ, hδ, hU⟩ := hU 1 one_pos
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr1 : 1 < Real.sqrt 2 := by nlinarith
  set τ := Real.pi * T / (2 * Real.sqrt 2) with hτd
  have hτ : 0 ≤ τ := by positivity
  have hE : 0 < Real.exp (-2 / T * τ) := Real.exp_pos _
  set E := Real.exp (-2 / T * τ) with hEd
  set t₀ := T + τ + 1 / (E * δ) + 1 with ht₀d
  have hEδ : 0 < E * δ := mul_pos hE hδ
  have ht₀ : 0 ≤ t₀ := by positivity
  have hpc := isPiecewiseContinuousOn_of_continuousOn (I := Set.Ici t₀)
    (ltvex_F_continuous T).continuousOn
  obtain ⟨⟨hsol, hinit⟩, -⟩ := ltv_zero_input (Set.Ici t₀) Set.ordConnected_Ici _ hpc t₀
    Set.self_mem_Ici ![0, δ]
  set e := fun t => stm (fun t : ℝ =>
      (1 / T ^ 2) • (!![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] :
        Matrix (Fin 2) (Fin 2) ℝ)) t t₀ *ᵥ ![0, δ] with hed
  have hb := hU t₀ ht₀ e hsol (by
    rw [show e t₀ = ![0, δ] from hinit]
    simp [dotProduct, Fin.sum_univ_two, Real.sqrt_mul_self hδ.le]) (t₀ + τ) (by linarith)
  have hz := ltvex_const_sol _ t₀ _ (ltvex_transform T hT t₀ e hsol) (t₀ + τ) (by linarith)
  have hang : Real.sqrt 2 / T * τ = Real.pi / 2 := by
    rw [hτd]; field_simp
  rw [show e t₀ = ![0, δ] from hinit, add_sub_cancel_left, ltvex_expm_M T hT τ, hang,
    Real.cos_pi_div_two, Real.sin_pi_div_two, ← hEd] at hz
  have hz0 := congrFun hz 0
  have hz1 := congrFun hz 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at hz0 hz1
  set a := e (t₀ + τ) 0
  set b := e (t₀ + τ) 1
  have hbr : a = E * δ * (-(Real.sqrt 2 * t₀) + T / Real.sqrt 2 +
      (t₀ + τ) * (3 * Real.sqrt 2 / T * t₀ - Real.sqrt 2)) := by
    linear_combination hz0 - (t₀ + τ) * hz1
  have hTt : T ≤ t₀ := by
    rw [ht₀d]; have := one_div_pos.2 hEδ; linarith
  have hA : 3 * Real.sqrt 2 ≤ 3 * Real.sqrt 2 / T * t₀ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]; nlinarith
  have hT' : 0 < T / Real.sqrt 2 := by positivity
  have h1 : (t₀ + τ) * (2 * Real.sqrt 2) ≤
      (t₀ + τ) * (3 * Real.sqrt 2 / T * t₀ - Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : Real.sqrt 2 * t₀ ≤ -(Real.sqrt 2 * t₀) + T / Real.sqrt 2 +
      (t₀ + τ) * (3 * Real.sqrt 2 / T * t₀ - Real.sqrt 2) := by nlinarith
  have h3 : 1 / (E * δ) < Real.sqrt 2 * t₀ := by
    have : 1 / (E * δ) < t₀ := by rw [ht₀d]; linarith
    nlinarith
  have h4 : 1 < a := by
    rw [hbr]
    calc (1 : ℝ) = E * δ * (1 / (E * δ)) := by field_simp
      _ < E * δ * (Real.sqrt 2 * t₀) := mul_lt_mul_of_pos_left h3 hEδ
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hEδ.le
  have h5 : |a| ≤ Real.sqrt (e (t₀ + τ) ⬝ᵥ e (t₀ + τ)) := by
    refine Real.abs_le_sqrt ?_
    simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [mul_self_nonneg b]
  have := abs_le.1 (h5.trans hb)
  linarith [this.2]

/-- Helper (l18:ex:ltv): the cart in the rotating-sensor coordinates `(q - tq̇, q̇)`. -/
theorem ltvex_cart (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ t, HasDerivAt x ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x t) t) :
    (∃ z₀ : Fin 2 → ℝ, ∀ t, ![x t 0 - t * x t 1, x t 1] = z₀) ∧
      ∀ t, ((!![1, t] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ ![x t 0 - t * x t 1, x t 1]) 0 = x t 0 := by
  have h0 : ∀ t, HasDerivAt (fun s => x s 0 - s * x s 1) 0 t := fun t => by
    refine ((hasDerivAt_pi.1 (hx t) 0).sub ((hasDerivAt_id t).mul
      (hasDerivAt_pi.1 (hx t) 1))).congr_deriv ?_
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : ∀ t, HasDerivAt (fun s => x s 1) 0 t := fun t => by
    refine (hasDerivAt_pi.1 (hx t) 1).congr_deriv ?_
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hc0 := is_const_of_deriv_eq_zero (fun t => (h0 t).differentiableAt)
    fun t => (h0 t).deriv
  have hc1 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    fun t => (h1 t).deriv
  refine ⟨⟨![x 0 0 - 0 * x 0 1, x 0 1], fun t => ?_⟩, fun t => ?_⟩
  · funext i; fin_cases i
    · exact hc0 t 0
    · exact hc1 t 0
  · rw [ltvex_C_mulVec]
    simp

/-- Helper (l18:ex:ltv): `e₁ = e^{-2τ}(-τcos(√2τ) + sin(√2τ)/√2 (6t₀² - 4t₀ + 1 + (6t₀ - 2)τ))`,
`τ = t - t₀`, for `T = 1` and `e(t₀) = (0, 1)`. -/
theorem ltvex_e1 (t₀ t : ℝ) :
    (expm (!![-4 / 1, 1; -6 / 1 ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) (t - t₀) *ᵥ ![t₀, 1]) 0 -
        t * (expm (!![-4 / 1, 1; -6 / 1 ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) (t - t₀) *ᵥ
          ![t₀, 1]) 1 =
      Real.exp (-2 * (t - t₀)) * (-(t - t₀) * Real.cos (Real.sqrt 2 * (t - t₀)) +
        Real.sin (Real.sqrt 2 * (t - t₀)) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * (t - t₀))) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  rw [ltvex_expm_M 1 one_pos]
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  field_simp
  ring_nf
  simp only [h2]
  ring

/-- Helper (l18:ex:ltv): `|e₁| ≤ 6t₀² + 10t₀ + 4` along the trajectory from `(0, 1)` (`T = 1`). -/
theorem ltvex_G_bound (t₀ τ : ℝ) (ht₀ : 0 ≤ t₀) (hτ : 0 ≤ τ) :
    |Real.exp (-2 * τ) * (-τ * Real.cos (Real.sqrt 2 * τ) +
        Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ))| ≤ 6 * t₀ ^ 2 + 10 * t₀ + 4 := by
  have hE0 := Real.exp_pos (-2 * τ)
  have hE1 : Real.exp (-2 * τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hτE : τ * Real.exp (-2 * τ) ≤ 1 := by
    have h1 := Real.add_one_le_exp (2 * τ)
    have h2 : Real.exp (2 * τ) * Real.exp (-2 * τ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith
  have hr : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs : |Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2), div_le_one (by positivity)]
    exact (Real.abs_sin_le_one _).trans hr
  have hc := Real.abs_cos_le_one (Real.sqrt 2 * τ)
  have hq : |6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ| ≤
      6 * t₀ ^ 2 + 4 * t₀ + 1 + (6 * t₀ + 2) * τ := by
    rw [abs_le]; constructor <;> nlinarith
  have hin : |-τ * Real.cos (Real.sqrt 2 * τ) + Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 *
      (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ)| ≤
        τ + (6 * t₀ ^ 2 + 4 * t₀ + 1 + (6 * t₀ + 2) * τ) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg hτ]
      exact mul_le_of_le_one_right hτ hc
    · rw [abs_mul]
      exact (mul_le_mul hs hq (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [abs_mul, abs_of_pos hE0]
  calc Real.exp (-2 * τ) * |_| ≤
        Real.exp (-2 * τ) * (τ + (6 * t₀ ^ 2 + 4 * t₀ + 1 + (6 * t₀ + 2) * τ)) :=
        mul_le_mul_of_nonneg_left hin hE0.le
    _ = (τ * Real.exp (-2 * τ)) * (6 * t₀ + 3) +
        Real.exp (-2 * τ) * (6 * t₀ ^ 2 + 4 * t₀ + 1) := by ring
    _ ≤ 1 * (6 * t₀ + 3) + 1 * (6 * t₀ ^ 2 + 4 * t₀ + 1) := by
        gcongr
    _ = _ := by ring

/-- Helper (l18:ex:ltv): the peak of `|e₁|` grows like `t₀²` (`T = 1`). -/
theorem ltvex_peak_theta :
    (fun t₀ => sSup ((fun t => |Real.exp (-2 * (t - t₀)) * (-(t - t₀) *
        Real.cos (Real.sqrt 2 * (t - t₀)) + Real.sin (Real.sqrt 2 * (t - t₀)) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * (t - t₀)))|) '' Set.Ici t₀)) =Θ[atTop]
      fun t₀ => t₀ ^ 2 := by
  set τs := Real.pi / (2 * Real.sqrt 2) with hτsd
  have hr : 0 < Real.sqrt 2 := by positivity
  have hτs : 0 ≤ τs := by positivity
  have hang : Real.sqrt 2 * τs = Real.pi / 2 := by rw [hτsd]; field_simp
  set c := Real.exp (-2 * τs) / Real.sqrt 2 * 2 with hcd
  have hc : 0 < c := by positivity
  have hbdd : ∀ t₀, 0 ≤ t₀ → BddAbove ((fun t => |Real.exp (-2 * (t - t₀)) * (-(t - t₀) *
        Real.cos (Real.sqrt 2 * (t - t₀)) + Real.sin (Real.sqrt 2 * (t - t₀)) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * (t - t₀)))|) '' Set.Ici t₀) :=
    fun t₀ ht₀ => ⟨6 * t₀ ^ 2 + 10 * t₀ + 4, by
      rintro _ ⟨t, ht, rfl⟩
      exact ltvex_G_bound t₀ (t - t₀) ht₀ (sub_nonneg.2 ht)⟩
  have hup : ∀ t₀, 0 ≤ t₀ → sSup ((fun t => |Real.exp (-2 * (t - t₀)) * (-(t - t₀) *
        Real.cos (Real.sqrt 2 * (t - t₀)) + Real.sin (Real.sqrt 2 * (t - t₀)) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * (t - t₀)))|) '' Set.Ici t₀) ≤
        6 * t₀ ^ 2 + 10 * t₀ + 4 := fun t₀ ht₀ =>
    csSup_le ⟨_, t₀, Set.self_mem_Ici, rfl⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact ltvex_G_bound t₀ (t - t₀) ht₀ (sub_nonneg.2 ht))
  have hlow : ∀ t₀, 1 ≤ t₀ → c * t₀ ^ 2 ≤ sSup ((fun t => |Real.exp (-2 * (t - t₀)) *
        (-(t - t₀) * Real.cos (Real.sqrt 2 * (t - t₀)) + Real.sin (Real.sqrt 2 * (t - t₀)) /
          Real.sqrt 2 * (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * (t - t₀)))|) '' Set.Ici t₀) := by
    intro t₀ ht₀
    refine le_trans ?_ (le_csSup (hbdd t₀ (by linarith)) ⟨t₀ + τs, by simp [hτs], rfl⟩)
    simp only [add_sub_cancel_left, hang, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hq : 2 * t₀ ^ 2 ≤ 6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τs := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * t₀ - 2) hτs]
    refine le_trans ?_ (le_abs_self _)
    rw [hcd]
    have hE := Real.exp_pos (-2 * τs)
    calc Real.exp (-2 * τs) / Real.sqrt 2 * 2 * t₀ ^ 2 =
        Real.exp (-2 * τs) * (1 / Real.sqrt 2 * (2 * t₀ ^ 2)) := by ring
      _ ≤ Real.exp (-2 * τs) * (1 / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τs)) := by gcongr
      _ = _ := by ring
  refine ⟨IsBigO.of_bound 20 (eventually_atTop.2 ⟨1, fun t₀ ht₀ => ?_⟩),
    IsBigO.of_bound (1 / c) (eventually_atTop.2 ⟨1, fun t₀ ht₀ => ?_⟩)⟩
  · have h1 := hup t₀ (by linarith)
    have h2 := hlow t₀ ht₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t₀ ^ 2),
      abs_of_nonneg ((by positivity : (0 : ℝ) ≤ c * t₀ ^ 2).trans h2)]
    nlinarith
  · have h2 := hlow t₀ ht₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t₀ ^ 2),
      abs_of_nonneg ((by positivity : (0 : ℝ) ≤ c * t₀ ^ 2).trans h2), one_div,
      ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith

/-- Helper (l18:ex:ltv): comparison on `[0, ∞)` from `f(0) ≤ g(0)` and `f' ≤ g'`. -/
theorem ltvex_le_of_deriv {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0) (hd : ∀ x, 0 ≤ x → f' x ≤ g' x)
    (x : ℝ) (hx : 0 ≤ x) : f x ≤ g x := by
  have hD : ∀ y, HasDerivAt (fun y => g y - f y) (g' y - f' y) y := fun y => (hg y).sub (hf y)
  have hm : MonotoneOn (fun y => g y - f y) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hD y).continuousAt.continuousWithinAt)
      (fun y _ => (hD y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hD y).deriv]
    linarith [hd y (le_of_lt hy)]
  have := hm Set.self_mem_Ici (Set.mem_Ici.2 hx) hx
  simp only at this
  linarith

/-- Helper (l18:ex:ltv): Taylor bounds for `sin` and `cos` on `[0, ∞)`. -/
theorem ltvex_trig (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 ∧
      x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have hs : ∀ y, HasDerivAt Real.sin (Real.cos y) y := Real.hasDerivAt_sin
  have hc : ∀ y, HasDerivAt Real.cos (-Real.sin y) y := Real.hasDerivAt_cos
  have hp : ∀ (k : ℕ) (y : ℝ), HasDerivAt (fun y : ℝ => y ^ k) (k * y ^ (k - 1)) y :=
    fun k y => hasDerivAt_pow k y
  have d2 : ∀ y, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-y) y := fun y => by
    convert ((hp 2 y).div_const 2).const_sub 1 using 1; norm_num
  have d3 : ∀ y, HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - y ^ 2 / 2) y := fun y => by
    convert (hasDerivAt_id' y).sub ((hp 3 y).div_const 6) using 1; norm_num; ring
  have d4 : ∀ y, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-y + y ^ 3 / 6) y :=
    fun y => by
      convert (d2 y).add ((hp 4 y).div_const 24) using 1; norm_num; ring
  have d5 : ∀ y, HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120)
      (1 - y ^ 2 / 2 + y ^ 4 / 24) y := fun y => by
    convert (d3 y).add ((hp 5 y).div_const 120) using 1; norm_num; ring
  have d6 : ∀ y, HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
      (-y + y ^ 3 / 6 - y ^ 5 / 120) y := fun y => by
    convert (d4 y).sub ((hp 6 y).div_const 720) using 1; norm_num; ring
  have d7 : ∀ y, HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)
      (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) y := fun y => by
    convert (d5 y).sub ((hp 7 y).div_const 5040) using 1; norm_num; ring
  have C1 : ∀ y, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y :=
    ltvex_le_of_deriv d2 hc (by simp) fun y hy => by linarith [Real.sin_le hy]
  have S2 : ∀ y, 0 ≤ y → y - y ^ 3 / 6 ≤ Real.sin y :=
    ltvex_le_of_deriv d3 hs (by simp) C1
  have C2 : ∀ y, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 :=
    ltvex_le_of_deriv hc d4 (by simp) fun y hy => by linarith [S2 y hy]
  have S3 : ∀ y, 0 ≤ y → Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 :=
    ltvex_le_of_deriv hs d5 (by simp) C2
  have C3 : ∀ y, 0 ≤ y → 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ Real.cos y :=
    ltvex_le_of_deriv d6 hc (by simp) fun y hy => by linarith [S3 y hy]
  have S4 : ∀ y, 0 ≤ y → y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 ≤ Real.sin y :=
    ltvex_le_of_deriv d7 hs (by simp) C3
  exact ⟨C2 x hx, C3 x hx, S3 x hx, S4 x hx⟩

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly10a (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 2) :
    -τ * (1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90) + (τ - τ ^ 3 / 3 + τ ^ 5 / 30) *
      (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * τ) ≤
    10049 / 100 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.452), mul_nonneg h0 (sq_nonneg (τ - 0.452)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.452)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly10b (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 2) :
    τ * (1 - τ ^ 2 + τ ^ 4 / 6) - (τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630) *
      (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * τ) ≤
    10049 / 100 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.0), mul_nonneg h0 (sq_nonneg (τ - 0.0)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.0)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly5a (τ : ℝ) (h0 : 0 ≤ τ) :
    -τ * (1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90) + (τ - τ ^ 3 / 3 + τ ^ 5 / 30) *
      (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * τ) ≤
    2449 / 100 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.47), mul_nonneg h0 (sq_nonneg (τ - 0.47)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.47)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly5b (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 2) :
    τ * (1 - τ ^ 2 + τ ^ 4 / 6) - (τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630) *
      (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * τ) ≤
    2449 / 100 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.0), mul_nonneg h0 (sq_nonneg (τ - 0.0)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.0)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly0a (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 2) :
    -τ * (1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90) + (τ - τ ^ 3 / 3 + τ ^ 5 / 30) *
      (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) ≤
    1549 / 10000 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.0), mul_nonneg h0 (sq_nonneg (τ - 0.0)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.0)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly0b (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 2) :
    τ * (1 - τ ^ 2 + τ ^ 4 / 6) - (τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630) *
      (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) ≤
    1549 / 10000 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.5), mul_nonneg h0 (sq_nonneg (τ - 0.5)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.5)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly0c (τ : ℝ) (h0 : 0 ≤ τ) (ha : 1 / 2 ≤ τ) (h1 : τ ≤ 2) :
    -τ * (1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90) + (τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630) *
      (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) ≤
    1549 / 10000 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.5), mul_nonneg h0 (sq_nonneg (τ - 0.5)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.5)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): a polynomial bound for the peak estimate. -/
theorem ltvex_poly0d (τ : ℝ) (h0 : 0 ≤ τ) (ha : 1 / 2 ≤ τ) (h1 : τ ≤ 2) :
    τ * (1 - τ ^ 2 + τ ^ 4 / 6) - (τ - τ ^ 3 / 3 + τ ^ 5 / 30) *
      (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) ≤
    1549 / 10000 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
  nlinarith [sq_nonneg (τ - 0.666), mul_nonneg h0 (sq_nonneg (τ - 0.666)),
    mul_nonneg (pow_nonneg h0 2) (sq_nonneg (τ - 0.666)), pow_nonneg h0 3, pow_nonneg h0 4,
    pow_nonneg h0 5, pow_nonneg h0 6, pow_nonneg h0 7, pow_nonneg h0 8,
    mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h1)]

/-- Helper (l18:ex:ltv): the Taylor bounds at `x = √2τ`. -/
theorem ltvex_trig_tau (τ : ℝ) (hτ : 0 ≤ τ) :
    Real.cos (Real.sqrt 2 * τ) ≤ 1 - τ ^ 2 + τ ^ 4 / 6 ∧
      1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90 ≤ Real.cos (Real.sqrt 2 * τ) ∧
      Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 ≤ τ - τ ^ 3 / 3 + τ ^ 5 / 30 ∧
      τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630 ≤ Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 := by
  have hr : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨c1, c2, s1, s2⟩ := ltvex_trig (Real.sqrt 2 * τ) (by positivity)
  have e2 : (Real.sqrt 2 * τ) ^ 2 = 2 * τ ^ 2 := by rw [mul_pow, h2]
  have e3 : (Real.sqrt 2 * τ) ^ 3 = Real.sqrt 2 * (2 * τ ^ 3) := by
    rw [mul_pow, pow_succ, h2]; ring
  have e4 : (Real.sqrt 2 * τ) ^ 4 = 4 * τ ^ 4 := by
    rw [mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h2]; ring
  have e5 : (Real.sqrt 2 * τ) ^ 5 = Real.sqrt 2 * (4 * τ ^ 5) := by
    rw [mul_pow, show Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 by ring, h2]; ring
  have e6 : (Real.sqrt 2 * τ) ^ 6 = 8 * τ ^ 6 := by
    rw [mul_pow, show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, h2]; ring
  have e7 : (Real.sqrt 2 * τ) ^ 7 = Real.sqrt 2 * (8 * τ ^ 7) := by
    rw [mul_pow, show Real.sqrt 2 ^ 7 = (Real.sqrt 2 ^ 2) ^ 3 * Real.sqrt 2 by ring, h2]; ring
  rw [e2, e4] at c1
  rw [e2, e4, e6] at c2
  rw [e3, e5] at s1
  rw [e3, e5, e7] at s2
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · rw [div_le_iff₀ hr]; nlinarith
  · rw [le_div_iff₀ hr]; nlinarith

/-- Helper (l18:ex:ltv): `Σ_{k ≤ 8} (2τ)^k/k! ≤ e^{2τ}`. -/
theorem ltvex_exp_lower (τ : ℝ) (hτ : 0 ≤ τ) :
    (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) ≤ Real.exp (2 * τ) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * τ) 9
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Helper (l18:ex:ltv): `|e₁| ≤ U` from bounds on the trigonometric box. -/
theorem ltvex_abs_G_le (t₀ U τ : ℝ) (hτ : 0 ≤ τ) (hU : 0 ≤ U)
    (h : ∀ c s : ℝ, -1 ≤ c → c ≤ 1 → -1 ≤ s → s ≤ 1 →
      1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90 ≤ c → c ≤ 1 - τ ^ 2 + τ ^ 4 / 6 →
      τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630 ≤ s → s ≤ τ - τ ^ 3 / 3 + τ ^ 5 / 30 →
      -τ * c + s * (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ) ≤
        U * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) ∧
      τ * c - s * (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ) ≤
        U * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
      4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8)) :
    |Real.exp (-2 * τ) * (-τ * Real.cos (Real.sqrt 2 * τ) +
        Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ))| ≤ U := by
  obtain ⟨c1, c2, s1, s2⟩ := ltvex_trig_tau τ hτ
  have hr : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs : |Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2), div_le_one (by positivity)]
    exact (Real.abs_sin_le_one _).trans hr
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  obtain ⟨hc1, hc2⟩ := abs_le.1 (Real.abs_cos_le_one (Real.sqrt 2 * τ))
  obtain ⟨h1, h2⟩ := h _ _ hc1 hc2 hs1 hs2 c2 c1 s2 s1
  have hE := ltvex_exp_lower τ hτ
  have hEp := Real.exp_pos (-2 * τ)
  have hEE : Real.exp (-2 * τ) * Real.exp (2 * τ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [abs_mul, abs_of_pos hEp]
  have hb : |-τ * Real.cos (Real.sqrt 2 * τ) +
      Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 * (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ)| ≤
        U * Real.exp (2 * τ) := by
    rw [abs_le]; constructor <;> nlinarith
  calc Real.exp (-2 * τ) * |_| ≤ Real.exp (-2 * τ) * (U * Real.exp (2 * τ)) :=
        mul_le_mul_of_nonneg_left hb hEp.le
    _ = U := by rw [mul_left_comm, hEE, mul_one]

/-- Helper (l18:ex:ltv): `L ≤ |e₁|` from a lower bound on the trigonometric box and an upper bound
`e^{2τ} ≤ E`. -/
theorem ltvex_G_ge (t₀ L τ E : ℝ) (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hE : Real.exp (2 * τ) ≤ E)
    (h : ∀ c s : ℝ, 1 - τ ^ 2 + τ ^ 4 / 6 - τ ^ 6 / 90 ≤ c → c ≤ 1 - τ ^ 2 + τ ^ 4 / 6 →
      τ - τ ^ 3 / 3 + τ ^ 5 / 30 - τ ^ 7 / 630 ≤ s → s ≤ τ - τ ^ 3 / 3 + τ ^ 5 / 30 →
      L * E ≤ |-τ * c + s * (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ)|) :
    L ≤ |Real.exp (-2 * τ) * (-τ * Real.cos (Real.sqrt 2 * τ) +
        Real.sin (Real.sqrt 2 * τ) / Real.sqrt 2 *
          (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * τ))| := by
  obtain ⟨c1, c2, s1, s2⟩ := ltvex_trig_tau τ hτ
  have hb := h _ _ c2 c1 s2 s1
  have hEp := Real.exp_pos (-2 * τ)
  have hEE : Real.exp (-2 * τ) * Real.exp (2 * τ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [abs_mul, abs_of_pos hEp]
  calc L = Real.exp (-2 * τ) * (L * Real.exp (2 * τ)) := by
        rw [mul_left_comm, hEE, mul_one]
    _ ≤ Real.exp (-2 * τ) * (L * E) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hEp.le

/-- Helper (l18:ex:ltv): the peak of `|e₁|` from `t₀ = 10` (`T = 1`). -/
theorem ltvex_peak10 :
    |sSup ((fun t => |Real.exp (-2 * (t - 10)) * (-(t - 10) *
        Real.cos (Real.sqrt 2 * (t - 10)) + Real.sin (Real.sqrt 2 * (t - 10)) / Real.sqrt 2 *
          (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * (t - 10)))|) '' Set.Ici 10) - 100| < 0.5 := by
  have hup : ∀ t, 10 ≤ t → |Real.exp (-2 * (t - 10)) * (-(t - 10) *
        Real.cos (Real.sqrt 2 * (t - 10)) + Real.sin (Real.sqrt 2 * (t - 10)) / Real.sqrt 2 *
          (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * (t - 10)))| ≤ 10049 / 100 := by
    intro t ht
    have hτ : 0 ≤ t - 10 := sub_nonneg.2 ht
    refine ltvex_abs_G_le 10 (10049 / 100) (t - 10) hτ (by norm_num)
      fun c s hc1 hc2 hs1 hs2 hcl hch hsl hsh => ?_
    set τ := t - 10
    have hq : 0 ≤ (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * τ) := by nlinarith
    by_cases hτ2 : τ ≤ 2
    · have pa := ltvex_poly10a τ hτ hτ2
      have pb := ltvex_poly10b τ hτ hτ2
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hcl hτ, mul_le_mul_of_nonneg_right hsh hq]
      · nlinarith [mul_le_mul_of_nonneg_left hch hτ, mul_le_mul_of_nonneg_right hsl hq]
    · have hτ2' : 2 < τ := not_le.1 hτ2
      have ht : τ + (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * τ) ≤
          10049 / 100 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
        4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
        nlinarith [pow_nonneg hτ 3, pow_nonneg hτ 4, pow_nonneg hτ 5, pow_nonneg hτ 6,
          pow_nonneg hτ 7, pow_nonneg hτ 8]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hc1 hτ, mul_le_mul_of_nonneg_right hs2 hq]
      · nlinarith [mul_le_mul_of_nonneg_left hc2 hτ, mul_le_mul_of_nonneg_right hs1 hq]
  have hbdd : BddAbove ((fun t => |Real.exp (-2 * (t - 10)) * (-(t - 10) *
        Real.cos (Real.sqrt 2 * (t - 10)) + Real.sin (Real.sqrt 2 * (t - 10)) / Real.sqrt 2 *
          (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * (t - 10)))|) '' Set.Ici 10) := ⟨10049 / 100, by
    rintro _ ⟨t, ht, rfl⟩
    exact hup t ht⟩
  have hle : sSup ((fun t => |Real.exp (-2 * (t - 10)) * (-(t - 10) *
        Real.cos (Real.sqrt 2 * (t - 10)) + Real.sin (Real.sqrt 2 * (t - 10)) / Real.sqrt 2 *
          (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * (t - 10)))|) '' Set.Ici 10) ≤ 10049 / 100 :=
    csSup_le ⟨_, 10, Set.self_mem_Ici, rfl⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact hup t ht)
  have hE : Real.exp (2 * (9 / 20)) ≤ (∑ i ∈ Finset.range 8, (9 / 10 : ℝ) ^ i / i.factorial) +
      (9 / 10) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8) := by
    rw [show (2 : ℝ) * (9 / 20) = 9 / 10 by norm_num]
    exact_mod_cast Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 8)
  have hge : 99.6 ≤ sSup ((fun t => |Real.exp (-2 * (t - 10)) * (-(t - 10) *
        Real.cos (Real.sqrt 2 * (t - 10)) + Real.sin (Real.sqrt 2 * (t - 10)) / Real.sqrt 2 *
          (6 * 10 ^ 2 - 4 * 10 + 1 + (6 * 10 - 2) * (t - 10)))|) '' Set.Ici 10) := by
    refine le_trans ?_ (le_csSup hbdd ⟨10 + 9 / 20, by norm_num, rfl⟩)
    simp only [add_sub_cancel_left]
    refine ltvex_G_ge 10 (99.6) (9 / 20) _ (by norm_num) (by norm_num) hE
      fun c s hcl hch hsl hsh => ?_
    refine le_abs.2 (Or.inl ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hcl hch hsl hsh ⊢
    nlinarith
  clear hup hbdd hE
  rw [abs_sub_lt_iff]
  norm_num at hle hge ⊢
  constructor <;> linarith

/-- Helper (l18:ex:ltv): the peak of `|e₁|` from `t₀ = 5` (`T = 1`). -/
theorem ltvex_peak5 :
    |sSup ((fun t => |Real.exp (-2 * (t - 5)) * (-(t - 5) *
        Real.cos (Real.sqrt 2 * (t - 5)) + Real.sin (Real.sqrt 2 * (t - 5)) / Real.sqrt 2 *
          (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * (t - 5)))|) '' Set.Ici 5) - 24| < 0.5 := by
  have hup : ∀ t, 5 ≤ t → |Real.exp (-2 * (t - 5)) * (-(t - 5) *
        Real.cos (Real.sqrt 2 * (t - 5)) + Real.sin (Real.sqrt 2 * (t - 5)) / Real.sqrt 2 *
          (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * (t - 5)))| ≤ 2449 / 100 := by
    intro t ht
    have hτ : 0 ≤ t - 5 := sub_nonneg.2 ht
    refine ltvex_abs_G_le 5 (2449 / 100) (t - 5) hτ (by norm_num)
      fun c s hc1 hc2 hs1 hs2 hcl hch hsl hsh => ?_
    set τ := t - 5
    have hq : 0 ≤ (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * τ) := by nlinarith
    by_cases hτ2 : τ ≤ 2
    · have pa := ltvex_poly5a τ hτ
      have pb := ltvex_poly5b τ hτ hτ2
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hcl hτ, mul_le_mul_of_nonneg_right hsh hq]
      · nlinarith [mul_le_mul_of_nonneg_left hch hτ, mul_le_mul_of_nonneg_right hsl hq]
    · have hτ2' : 2 < τ := not_le.1 hτ2
      have ht : τ + (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * τ) ≤
          2449 / 100 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
        4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
        nlinarith [pow_nonneg hτ 3, pow_nonneg hτ 4, pow_nonneg hτ 5, pow_nonneg hτ 6,
          pow_nonneg hτ 7, pow_nonneg hτ 8]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hc1 hτ, mul_le_mul_of_nonneg_right hs2 hq]
      · nlinarith [mul_le_mul_of_nonneg_left hc2 hτ, mul_le_mul_of_nonneg_right hs1 hq]
  have hbdd : BddAbove ((fun t => |Real.exp (-2 * (t - 5)) * (-(t - 5) *
        Real.cos (Real.sqrt 2 * (t - 5)) + Real.sin (Real.sqrt 2 * (t - 5)) / Real.sqrt 2 *
          (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * (t - 5)))|) '' Set.Ici 5) := ⟨2449 / 100, by
    rintro _ ⟨t, ht, rfl⟩
    exact hup t ht⟩
  have hle : sSup ((fun t => |Real.exp (-2 * (t - 5)) * (-(t - 5) *
        Real.cos (Real.sqrt 2 * (t - 5)) + Real.sin (Real.sqrt 2 * (t - 5)) / Real.sqrt 2 *
          (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * (t - 5)))|) '' Set.Ici 5) ≤ 2449 / 100 :=
    csSup_le ⟨_, 5, Set.self_mem_Ici, rfl⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact hup t ht)
  have hE : Real.exp (2 * (47 / 100)) ≤
      (∑ i ∈ Finset.range 8, (47 / 50 : ℝ) ^ i / i.factorial) +
        (47 / 50) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8) := by
    rw [show (2 : ℝ) * (47 / 100) = 47 / 50 by norm_num]
    exact_mod_cast Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 8)
  have hge : 23.6 ≤ sSup ((fun t => |Real.exp (-2 * (t - 5)) * (-(t - 5) *
        Real.cos (Real.sqrt 2 * (t - 5)) + Real.sin (Real.sqrt 2 * (t - 5)) / Real.sqrt 2 *
          (6 * 5 ^ 2 - 4 * 5 + 1 + (6 * 5 - 2) * (t - 5)))|) '' Set.Ici 5) := by
    refine le_trans ?_ (le_csSup hbdd ⟨5 + 47 / 100, by norm_num, rfl⟩)
    simp only [add_sub_cancel_left]
    refine ltvex_G_ge 5 (23.6) (47 / 100) _ (by norm_num) (by norm_num) hE
      fun c s hcl hch hsl hsh => ?_
    refine le_abs.2 (Or.inl ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hcl hch hsl hsh ⊢
    nlinarith
  clear hup hbdd hE
  rw [abs_sub_lt_iff]
  norm_num at hle hge ⊢
  constructor <;> linarith

/-- Helper (l18:ex:ltv): the peak of `|e₁|` from `t₀ = 0` (`T = 1`). -/
theorem ltvex_peak0 :
    |sSup ((fun t => |Real.exp (-2 * (t - 0)) * (-(t - 0) *
        Real.cos (Real.sqrt 2 * (t - 0)) + Real.sin (Real.sqrt 2 * (t - 0)) / Real.sqrt 2 *
          (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * (t - 0)))|) '' Set.Ici 0) - 0.15| < 0.005 := by
  have hup : ∀ t, 0 ≤ t → |Real.exp (-2 * (t - 0)) * (-(t - 0) *
        Real.cos (Real.sqrt 2 * (t - 0)) + Real.sin (Real.sqrt 2 * (t - 0)) / Real.sqrt 2 *
          (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * (t - 0)))| ≤ 1549 / 10000 := by
    intro t ht
    have hτ : 0 ≤ t - 0 := sub_nonneg.2 ht
    refine ltvex_abs_G_le 0 (1549 / 10000) (t - 0) hτ (by norm_num)
      fun c s hc1 hc2 hs1 hs2 hcl hch hsl hsh => ?_
    set τ := t - 0
    by_cases h12 : τ ≤ 1 / 2
    · have hq : 0 ≤ (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) := by nlinarith
      have pa := ltvex_poly0a τ hτ h12
      have pb := ltvex_poly0b τ hτ h12
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left hcl hτ, mul_le_mul_of_nonneg_right hsh hq]
      · nlinarith [mul_le_mul_of_nonneg_left hch hτ, mul_le_mul_of_nonneg_right hsl hq]
    · have h12' : 1 / 2 ≤ τ := le_of_lt (not_le.1 h12)
      have hq : (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) ≤ 0 := by nlinarith
      by_cases hτ2 : τ ≤ 2
      · have pc := ltvex_poly0c τ hτ h12' hτ2
        have pd := ltvex_poly0d τ hτ h12' hτ2
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left hcl hτ, mul_le_mul_of_nonpos_right hsl hq]
        · nlinarith [mul_le_mul_of_nonneg_left hch hτ, mul_le_mul_of_nonpos_right hsh hq]
      · have hτ2' : 2 < τ := not_le.1 hτ2
        have ht : τ - (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * τ) ≤
            1549 / 10000 * (1 + 2 * τ + 2 * τ ^ 2 + 4 / 3 * τ ^ 3 + 2 / 3 * τ ^ 4 + 4 / 15 * τ ^ 5 +
          4 / 45 * τ ^ 6 + 8 / 315 * τ ^ 7 + 2 / 315 * τ ^ 8) := by
          nlinarith [pow_nonneg hτ 3, pow_nonneg hτ 4, pow_nonneg hτ 5, pow_nonneg hτ 6,
            pow_nonneg hτ 7, pow_nonneg hτ 8, mul_pos (by linarith : (0 : ℝ) < τ - 2)
              (by linarith : (0 : ℝ) < τ)]
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left hc1 hτ, mul_le_mul_of_nonpos_right hs1 hq]
        · nlinarith [mul_le_mul_of_nonneg_left hc2 hτ, mul_le_mul_of_nonpos_right hs2 hq]
  have hbdd : BddAbove ((fun t => |Real.exp (-2 * (t - 0)) * (-(t - 0) *
        Real.cos (Real.sqrt 2 * (t - 0)) + Real.sin (Real.sqrt 2 * (t - 0)) / Real.sqrt 2 *
          (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * (t - 0)))|) '' Set.Ici 0) := ⟨1549 / 10000, by
    rintro _ ⟨t, ht, rfl⟩
    exact hup t ht⟩
  have hle : sSup ((fun t => |Real.exp (-2 * (t - 0)) * (-(t - 0) *
        Real.cos (Real.sqrt 2 * (t - 0)) + Real.sin (Real.sqrt 2 * (t - 0)) / Real.sqrt 2 *
          (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * (t - 0)))|) '' Set.Ici 0) ≤ 1549 / 10000 :=
    csSup_le ⟨_, 0, Set.self_mem_Ici, rfl⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact hup t ht)
  have hB : Real.exp (2 / 3) ≤ ((∑ i ∈ Finset.range 8, (2 / 3 : ℝ) ^ i / i.factorial) +
      (2 / 3) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8)) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 8)
  have hE : Real.exp (2 * (2 / 3)) ≤
      ((∑ i ∈ Finset.range 8, (2 / 3 : ℝ) ^ i / i.factorial) +
        (2 / 3) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8)) *
      ((∑ i ∈ Finset.range 8, (2 / 3 : ℝ) ^ i / i.factorial) +
        (2 / 3) ^ 8 * (8 + 1) / (Nat.factorial 8 * 8)) := by
    rw [show (2 : ℝ) * (2 / 3) = 2 / 3 + 2 / 3 by norm_num, Real.exp_add]
    exact mul_le_mul hB hB (Real.exp_pos _).le ((Real.exp_pos _).le.trans hB)
  have hge : 0.1455 ≤ sSup ((fun t => |Real.exp (-2 * (t - 0)) * (-(t - 0) *
        Real.cos (Real.sqrt 2 * (t - 0)) + Real.sin (Real.sqrt 2 * (t - 0)) / Real.sqrt 2 *
          (6 * 0 ^ 2 - 4 * 0 + 1 + (6 * 0 - 2) * (t - 0)))|) '' Set.Ici 0) := by
    refine le_trans ?_ (le_csSup hbdd ⟨0 + 2 / 3, by norm_num, rfl⟩)
    simp only [add_sub_cancel_left]
    refine ltvex_G_ge 0 0.1455 (2 / 3) _ (by norm_num) (by norm_num) hE
      fun c s hcl hch hsl hsh => ?_
    refine le_abs.2 (Or.inr ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hcl hch hsl hsh ⊢
    nlinarith
  clear hup hbdd hE hB
  rw [abs_sub_lt_iff]
  norm_num at hle hge ⊢
  constructor <;> linarith

end LtvEx

open LtvEx in
/-- `l18:ex:ltv` The rotating sensor `A(t) = 0`, `C(t) = [1, t]`: every frozen pair `(0, C(t̄))` is
unobservable, yet the system is observable on every interval. `Φ = I`,
`W̄_o(t) = [T, (T/2)(2t - T); (T/2)(2t - T), (T/3)(3t² - 3tT + T²)]`, `det W̄_o(t) = T⁴/12` (the
cart's constant of l18:ex:gramian), so `W̄_o(t) > 0` for every `t`, `T`;
`L(t) = W̄_o(t)⁻¹(1, t)ᵀ = (1/T²)(4T - 6t, 6)ᵀ`,
`A - L(t)C(t) = (1/T²)[6t - 4T, t(6t - 4T); -6, -6t]`. The frozen error matrix has rank one, the
eigenvalue `0` at every instant, trace `-4/T`, frozen spectrum `{0, -4/T}`. With `s = C(t)e`,
`(s, e₂)` obeys the constant system `[-4/T, 1; -6/T², 0]`, the cart's `A - LC` with the Gramian
gain, eigenvalues `(-2 ± i√2)/T`; hence `s`, `e₂` decay exponentially at rate `2/T` and
`e₁ = s - te₂` decays too. The rotating-sensor system is the cart `q̈ = 0` in the coordinates
`(q - tq̇, q̇)`, constant along its motion. The entries of `W̄_o(t)` grow like `t²`: the upper bound
`ρ` fails on `[0, ∞)`, and so does the lower bound `η`; from `e(t₀) = (0, 1)ᵀ`, `s(t₀) = t₀`, and
the
peak of `|e₁|` grows roughly like `t₀²` (with `T = 1`: about `0.15` from `t₀ = 0`, `24` from
`t₀ = 5`, `100` from `t₀ = 10`). Every trajectory converges, but not uniformly in the starting
time.
DECISION: error trajectories are solutions on `[t₀, ∞)` (approved `IsLTVSolutionOn`); "decay
exponentially at rate `2/T`" is a bound `Me^{-(2/T)(t - t₀)}` on `‖(s, e₂)‖₂` with `M` independent
of the trajectory; the peak of `|e₁|` is the supremum over `t ≥ t₀` of the explicit solution
(`(s, e₂)` by the constant system), `≈` to half a unit in the last digit (`conv-approx`); "grows
roughly like `t₀²`" is `Θ(t₀²)` as `t₀ → ∞` (approved `conv-asymptotic-order`); "not uniformly" is
`¬ IsUniformlyStableLTV` (approved, Ch. 11) of the error matrix with the Gramian gain; the failing
bounds are over `t ≥ 0`. -/
theorem ltv_example :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let C : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t => !![1, t]
    let Acart : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let Ccart : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun T => !![-4 / T, 1; -6 / T ^ 2, 0]
    let z : ℝ → ℝ → Fin 2 → ℝ := fun t₀ t => expm (M 1) (t - t₀) *ᵥ ![t₀, 1]
    let e₁ : ℝ → ℝ → ℝ := fun t₀ t => z t₀ t 0 - t * z t₀ t 1
    let peak : ℝ → ℝ := fun t₀ => sSup ((fun t => |e₁ t₀ t|) '' Set.Ici t₀)
    (∀ tb T : ℝ, 0 < T → ¬ ObservableOn (0 : Matrix (Fin 2) (Fin 2) ℝ) (C tb) T) ∧
    (∀ a b : ℝ, a < b → LTVObservableOn A C a b) ∧
    (∀ t τ : ℝ, stm A t τ = 1) ∧
    ∀ T : ℝ, 0 < T →
      let W := obsSlidingGramian A C T
      let L : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t => (W t)⁻¹ * (C t)ᵀ
      (∀ t : ℝ,
        W t = !![T, T / 2 * (2 * t - T); T / 2 * (2 * t - T),
          T / 3 * (3 * t ^ 2 - 3 * t * T + T ^ 2)] ∧
        (W t).det = T ^ 4 / 12 ∧ (W t).det = (obsGramian (-Acart) Ccart T).det ∧
        (W t).PosDef ∧
        L t = (1 / T ^ 2) • !![4 * T - 6 * t; 6] ∧
        A t - L t * C t = (1 / T ^ 2) • !![6 * t - 4 * T, t * (6 * t - 4 * T); -6, -6 * t] ∧
        (A t - L t * C t).rank = 1 ∧ (A t - L t * C t).trace = -4 / T ∧
        spectrum ℂ (toℂ (A t - L t * C t)) = {0, ((-4 / T : ℝ) : ℂ)}) ∧
      M T = Acart - (obsGramian (-Acart) Ccart T)⁻¹ * Ccartᵀ * Ccart ∧
      spectrum ℂ (toℂ (M T)) =
        {(-2 + Complex.I * Real.sqrt 2) / T, (-2 - Complex.I * Real.sqrt 2) / T} ∧
      (∀ (t₀ : ℝ) (e : ℝ → Fin 2 → ℝ),
        IsLTVSolutionOn (Set.Ici t₀) (fun t => A t - L t * C t) e →
        IsLTVSolutionOn (Set.Ici t₀) (fun _ => M T) (fun t => ![(C t *ᵥ e t) 0, e t 1])) ∧
      (∃ K : ℝ, ∀ (t₀ : ℝ) (e : ℝ → Fin 2 → ℝ),
        IsLTVSolutionOn (Set.Ici t₀) (fun t => A t - L t * C t) e → ∀ t, t₀ ≤ t →
          Real.sqrt (((C t *ᵥ e t) 0) ^ 2 + (e t 1) ^ 2) ≤
            K * Real.exp (-(2 / T) * (t - t₀)) *
              Real.sqrt (((C t₀ *ᵥ e t₀) 0) ^ 2 + (e t₀ 1) ^ 2)) ∧
      (∀ (t₀ : ℝ) (e : ℝ → Fin 2 → ℝ),
        IsLTVSolutionOn (Set.Ici t₀) (fun t => A t - L t * C t) e → Tendsto e atTop (𝓝 0)) ∧
      (¬ ∃ ρ : ℝ, ∀ t, 0 ≤ t → (ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - W t).PosSemidef) ∧
      (¬ ∃ η : ℝ, 0 < η ∧ ∀ t, 0 ≤ t → (W t - η • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef) ∧
      ¬ IsUniformlyStableLTV (fun t => A t - L t * C t) ∧
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (Acart *ᵥ x t) t) →
      (∃ z₀ : Fin 2 → ℝ, ∀ t, ![x t 0 - t * x t 1, x t 1] = z₀) ∧
      ∀ t, (C t *ᵥ ![x t 0 - t * x t 1, x t 1]) 0 = x t 0) ∧
    (∀ t₀ : ℝ, (C t₀ *ᵥ ![0, 1]) 0 = t₀) ∧
    (∀ (t₀ : ℝ) (e : ℝ → Fin 2 → ℝ),
      IsLTVSolutionOn (Set.Ici t₀)
        (fun t => A t - (obsSlidingGramian A C 1 t)⁻¹ * (C t)ᵀ * C t) e →
      e t₀ = ![0, 1] → ∀ t, t₀ ≤ t → e t = ![e₁ t₀ t, z t₀ t 1]) ∧
    |peak 0 - 0.15| < 0.005 ∧ |peak 5 - 24| < 0.5 ∧ |peak 10 - 100| < 0.5 ∧
    peak =Θ[atTop] fun t₀ => t₀ ^ 2 := by
  intro A C Acart Ccart M z e₁ peak
  have hpk : ∀ t₀, peak t₀ = sSup ((fun t => |Real.exp (-2 * (t - t₀)) * (-(t - t₀) *
          Real.cos (Real.sqrt 2 * (t - t₀)) + Real.sin (Real.sqrt 2 * (t - t₀)) / Real.sqrt 2 *
            (6 * t₀ ^ 2 - 4 * t₀ + 1 + (6 * t₀ - 2) * (t - t₀)))|) '' Set.Ici t₀) := fun t₀ =>
    congrArg sSup (Set.image_congr fun t _ => congrArg abs (ltvex_e1 t₀ t))
  refine ⟨fun tb T _ => ltvex_not_obs tb T, fun a b hab => ltvex_ltvObs a b hab,
    fun t τ => ltvex_stm t τ, fun T hT => ?_⟩
  intro W L
  have hF : (fun t => A t - L t * C t) = _ := ltvex_F_eq T hT
  have hC : ∀ t (v : Fin 2 → ℝ), (C t *ᵥ v) 0 = v 0 + t * v 1 := ltvex_C_mulVec
  refine ⟨fun t => ltvex_frozen T hT t, (ltvex_M T hT).1, (ltvex_M T hT).2, fun t₀ e he => ?_,
    ?_, fun t₀ e he => ?_, ltvex_no_upper T hT, ltvex_no_lower T hT, ?_,
    fun x hx => ltvex_cart x hx, fun t₀ => ?_, fun t₀ e he h0 t ht => ?_,
    by rw [hpk 0]; exact ltvex_peak0, by rw [hpk 5]; exact ltvex_peak5,
    by rw [hpk 10]; exact ltvex_peak10, by rw [funext hpk]; exact ltvex_peak_theta⟩
  · rw [hF] at he
    have hfun : (fun t => ![(C t *ᵥ e t) 0, e t 1]) = fun t => ![e t 0 + t * e t 1, e t 1] :=
      funext fun t => by rw [hC]
    rw [hfun]
    exact ltvex_transform T hT t₀ e he
  · obtain ⟨K, hK⟩ := ltvex_decay T hT
    refine ⟨K, fun t₀ e he t ht => ?_⟩
    rw [hF] at he
    have h := hK t₀ _ (ltvex_transform T hT t₀ e he) t ht
    rw [hC, hC]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h
  · rw [hF] at he
    exact ltvex_tendsto T hT t₀ e he
  · rw [hF]
    exact ltvex_not_uniform T hT
  · rw [ltvex_C_mulVec]
    simp
  · have hF1 : (fun t => A t - (obsSlidingGramian A C 1 t)⁻¹ * (C t)ᵀ * C t) = _ :=
      ltvex_F_eq 1 one_pos
    rw [hF1] at he
    have hz := ltvex_const_sol _ t₀ _ (ltvex_transform 1 one_pos t₀ e he) t ht
    have hv : ![e t₀ 0 + t₀ * e t₀ 1, e t₀ 1] = ![t₀, 1] := by rw [h0]; simp
    rw [hv] at hz
    have hz0 := congrFun hz 0
    have hz1 := congrFun hz 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz0 hz1
    have k0 : e t 0 = (expm (!![-4 / 1, 1; -6 / 1 ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ) (t - t₀) *ᵥ
        ![t₀, 1]) 0 - t * (expm (!![-4 / 1, 1; -6 / 1 ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)
          (t - t₀) *ᵥ ![t₀, 1]) 1 := by
      rw [← hz1]; linarith
    funext i
    fin_cases i
    · exact k0
    · exact hz1

/-! ### 18.6 State feedback from the estimated state -/

/-- `l18:def:compensator` Given `K ∈ ℝ^{m×n}` and `L ∈ ℝ^{n×p}`, the observer-based controller
(state
estimate feedback) is `x̂' = Ax̂ + Bu + L(y - Cx̂)`, `u = Kx̂`; eliminating `u`, it is the linear
system `x̂' = (A + BK - LC)x̂ + Ly`, `u = Kx̂`, with input `y`, output `u` and state `x̂ ∈ ℝⁿ`: a
dynamic
output feedback of order `n`.
DECISION: the definition (a naming) is given content by the elimination it displays: for every `y`
and `x̂`, `x̂` solves `x̂' = Ax̂ + [B L](Kx̂, y - Cx̂)` iff it solves `x̂' = (A + BK - LC)x̂ + Ly`
(approved `IsCTSolution`, two-sided derivative at every `t`, as Ch. 17's l17:def:feedback); "of
order `n`" is the state dimension. -/
theorem compensator_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) (y : ℝ → Fin p → ℝ) (xh : ℝ → Fin n → ℝ) :
    IsCTSolution (fun _ => A) (fun _ => Matrix.fromCols B L)
        (fun t => Sum.elim (K *ᵥ xh t) (y t - C *ᵥ xh t)) xh ↔
      IsCTSolution (fun _ => A + B * K - L * C) (fun _ => L) y xh :=
  LinearSystems.isCTSolution_observer_controller_iff A B C K L y xh

/-- `l18:def:goal` The observer-based controller stabilizes the plant if, for every `x(0)` and every
`x̂(0)`, `‖x(t)‖₂ → 0` (state stabilization) and `‖x̂(t) - x(t)‖₂ → 0` (state estimation).
DECISION: the approved `IsStabilizingObserverController`, stated as its unfolding (closed loop: the
plant with `u = Kx̂` and the eliminated controller with `y = Cx`, each an approved
`IsCTSolutionOn` from `0`; every solution pair stands for every `x(0)`, `x̂(0)`). -/
theorem goal_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    IsStabilizingObserverController A B C K L ↔
      ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
        IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0) ∧
          Tendsto (fun t => Real.sqrt ((xh t - x t) ⬝ᵥ (xh t - x t))) atTop (𝓝 0) :=
  LinearSystems.isStabilizingObserverController_iff A B C K L

/-! ### 18.7 The separation principle -/

/-- `l18:thm:separation` The closed loop of the plant with the observer-based controller is, in the
coordinates `(x, e)`, `(ẋ, ė) = A_cl(x, e)` with `A_cl = [A + BK, BK; 0, A - LC]`. Its
characteristic polynomial is `det(λI - A - BK)det(λI - A + LC)`, so
`σ(A_cl) = σ(A + BK) ∪ σ(A - LC)` with multiplicity. Consequently the controller stabilizes the
plant iff `A + BK` and `A - LC` are both Hurwitz, and in that case
`x(t) = e^{(A + BK)t}x(0) + ∫_0^t e^{(A + BK)(t - τ)}BKe^{(A - LC)τ}e(0) dτ` and
`e(t) = e^{(A - LC)t}e(0)`.
DECISION: `A_cl` is `Matrix.fromBlocks` on `Fin n ⊕ Fin n`, re-indexed to `Fin (n + n)` for the
spectrum; `(x, e)` is `Sum.elim x e`, and the closed-loop equation holds at every `t ≥ 0` (one-sided
at `0`); "with multiplicity" is the factorization of the characteristic polynomial; "stabilizes" is
the approved `IsStabilizingObserverController`; the response formulas are stated, as printed, when
both matrices are Hurwitz. -/
theorem separation_principle (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin p) ℝ) :
    let Acl := Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)
    (∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
      IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Sum.elim (x s) (xh s - x s))
        (Acl *ᵥ Sum.elim (x t) (xh t - x t)) (Set.Ici 0) t) ∧
    Acl.charpoly = (A + B * K).charpoly * (A - L * C).charpoly ∧
    spectrum ℂ (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv Acl)) =
      spectrum ℂ (toℂ (A + B * K)) ∪ spectrum ℂ (toℂ (A - L * C)) ∧
    (IsStabilizingObserverController A B C K L ↔ IsHurwitz (A + B * K) ∧ IsHurwitz (A - L * C)) ∧
    (IsHurwitz (A + B * K) → IsHurwitz (A - L * C) →
      ∀ x xh : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
        IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh → ∀ t, 0 ≤ t →
          x t = expm (A + B * K) t *ᵥ x 0 + ∫ τ in (0)..t,
            expm (A + B * K) (t - τ) *ᵥ ((B * K) *ᵥ (expm (A - L * C) τ *ᵥ (xh 0 - x 0))) ∧
          xh t - x t = expm (A - L * C) t *ᵥ (xh 0 - x 0)) :=
  LinearSystems.separation_principle A B C K L

/-- `l18:cor:existence` If `(A, B)` is stabilizable and `(A, C)` is detectable, some observer-based
controller stabilizes the plant. If `(A, B)` is controllable and `(A, C)` observable, the `2n`
closed-loop eigenvalues can be placed arbitrarily, `n` of them by `K` and `n` by `L`.
DECISION: "placed arbitrarily, `n` by `K` and `n` by `L`" is: for every two conjugate-closed lists
`μ`, `ν` of length `n` there are `K`, `L` with the eigenvalues of `A + BK` (resp. `A - LC`), counted
with multiplicity, `μ` (resp. `ν`), hence those of `A_cl` the concatenation. -/
theorem separation_existence (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (IsStabilizable A B → IsDetectable A C →
      ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
        IsStabilizingObserverController A B C K L) ∧
    ((∀ T, 0 < T → ControllableOn A B T) → (∀ T, 0 < T → ObservableOn A C T) →
      ∀ μ ν : Fin n → ℂ, IsConjClosed μ → IsConjClosed ν →
        ∃ (K : Matrix (Fin m) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ),
          (toℂ (A + B * K)).charpoly = ∏ i, (X - Polynomial.C (μ i)) ∧
          (toℂ (A - L * C)).charpoly = ∏ i, (X - Polynomial.C (ν i)) ∧
          (toℂ (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)))).charpoly =
              (∏ i, (X - Polynomial.C (μ i))) * ∏ i, (X - Polynomial.C (ν i))) :=
  LinearSystems.exists_stabilizing_observer_controller A B C

/-- `l18:pro:hidden` Connect the plant to an arbitrary linear time-invariant controller
`ż = Fz + Gy`, `u = Hz + Jy`, `z ∈ ℝ^q`, `q ≥ 0`. Every uncontrollable mode of `(A, B)` and every
unobservable mode of `(A, C)` is an eigenvalue of the closed-loop matrix. In particular the plant
can
be stabilized by some LTI output feedback (closed-loop matrix Hurwitz) iff `(A, B)` is stabilizable
and `(A, C)` is detectable.
DECISION: the closed loop `ẋ = (A + BJC)x + BHz`, `ż = GCx + Fz` has matrix
`[A + BJC, BH; GC, F]` (`Matrix.fromBlocks`, re-indexed to `Fin (n + q)`); an uncontrollable
(unobservable) mode is an `s ∈ ℂ` at which the PBH rank test fails, `rank [sI - A, B] < n`
(`rank [sI - A; C] < n`) (approved `pbh-matrix`, `pbh-matrix-obs`; l15:cor:ctrbmodes,
l15:cor:obsvmodes). -/
theorem hidden_modes (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
      (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
      let Acl := Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F)
      (∀ s : ℂ, (Matrix.fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank < n →
        s ∈ spectrum ℂ (toℂ Acl)) ∧
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n →
        s ∈ spectrum ℂ (toℂ Acl)) ∧
    ((∃ (q : ℕ) (F : Matrix (Fin q) (Fin q) ℝ) (G : Matrix (Fin q) (Fin p) ℝ)
        (H : Matrix (Fin m) (Fin q) ℝ) (J : Matrix (Fin m) (Fin p) ℝ),
        IsHurwitz (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (A + B * J * C) (B * H) (G * C) F))) ↔
      IsStabilizable A B ∧ IsDetectable A C) :=
  LinearSystems.hidden_modes_closed_loop A B C

namespace SeparationEx



variable {n m p : ℕ}



/-- Helper (l18:ex:separation): a real `2 × 2` matrix with characteristic polynomial
`λ² + 2aλ + a²` has complex spectrum `{-a}`. -/
theorem sepex_spectrum_double (M : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ)
    (h : M.charpoly = X ^ 2 + Polynomial.C (2 * a) * X + Polynomial.C (a ^ 2)) :
    spectrum ℂ (toℂ M) = {((-a : ℝ) : ℂ)} := by
  ext z
  have hm : toℂ M = M.map Complex.ofRealHom := rfl
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hm, Matrix.charpoly_map, h,
    Set.mem_singleton_iff]
  simp only [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Complex.ofRealHom_eq_coe]
  push_cast
  constructor
  · intro hz
    have : (z + a) ^ 2 = 0 := by linear_combination hz
    linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
  · rintro rfl
    ring

/-- Helper (l18:ex:separation): the characteristic polynomial of a `2 × 2` matrix from its
entries. -/
theorem sepex_charpoly_two (a b c d : ℝ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      X ^ 2 - Polynomial.C (a + d) * X + Polynomial.C (a * d - b * c) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp

/-- Helper (l18:ex:separation): the matrix identities, spectra and characteristic polynomials. -/
theorem sepex_algebra :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -2]
    let L : Matrix (Fin 2) (Fin 1) ℝ := !![4; 4]
    A + B * K = !![0, 1; -1, -2] ∧ (A + B * K).charpoly = X ^ 2 + 2 * X + 1 ∧
    spectrum ℂ (toℂ (A + B * K)) = {-1} ∧ spectrum ℂ (toℂ (A - L * C)) = {-2} ∧
    A + B * K - L * C = !![0, 1; -1, -2] - !![4, 0; 4, 0] ∧
    A + B * K - L * C = !![-4, 1; -5, -2] ∧
    (∀ xh : Fin 2 → ℝ, K *ᵥ xh = ![-xh 0 - 2 * xh 1]) ∧
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)) =
      !![0, 1, 0, 0; -1, -2, -1, -2; 0, 0, -4, 1; 0, 0, -4, 0] ∧
    (!![0, 1, 0, 0; -1, -2, -1, -2; 0, 0, -4, 1; 0, 0, -4, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).charpoly = (X + 1) ^ 2 * (X + 2) ^ 2 := by
  intro A B C K L
  have hBK : A + B * K = !![0, 1; -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K]
  have hLC : A - L * C = !![-4, 1; -4, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, L, C]
  have hcp1 : (A + B * K).charpoly = X ^ 2 + 2 * X + 1 := by
    rw [hBK, sepex_charpoly_two]; simp [map_ofNat]
  have hcp2 : (A - L * C).charpoly = X ^ 2 + 4 * X + 4 := by
    rw [hLC, sepex_charpoly_two]; norm_num [map_ofNat]
  have hre : Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)) =
      !![0, 1, 0, 0; -1, -2, -1, -2; 0, 0, -4, 1; 0, 0, -4, 0] := by
    rw [hBK, hLC]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, K] <;> rfl
  refine ⟨hBK, hcp1, ?_, ?_, ?_, ?_, ?_, hre, ?_⟩
  · rw [sepex_spectrum_double _ 1 (by rw [hcp1]; simp [map_ofNat])]; simp
  · rw [sepex_spectrum_double _ 2 (by rw [hcp2]; norm_num [map_ofNat])]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K, L, C]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, K, L, C]; norm_num
  · intro xh; ext i; fin_cases i; simp [K, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · rw [← hre, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, hcp1, hcp2]
    ring

/-- Helper (l18:ex:separation): `d/dt e^{-t} = -e^{-t}`. -/
theorem sepex_hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_neg t).exp

/-- Helper (l18:ex:separation): `d/dt e^{-2t} = -2e^{-2t}`. -/
theorem sepex_hasDerivAt_exp_neg_two (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp

/-- Helper (l18:ex:separation): `q̇ = q_d` for the position response. -/
theorem sepex_hasDerivAt_q (t : ℝ) :
    HasDerivAt (fun t => (20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t))
      (4 * (2 * t - 7) * Real.exp (-t) + 4 * (5 * t + 7) * Real.exp (-2 * t)) t := by
  have h := ((((hasDerivAt_id' t).const_mul 8).const_sub 20).mul
    (sepex_hasDerivAt_exp_neg t)).sub
    ((((hasDerivAt_id' t).const_mul 10).const_add 19).mul (sepex_hasDerivAt_exp_neg_two t))
  exact h.congr_deriv (by ring)

/-- Helper (l18:ex:separation): the derivative of the velocity response. -/
theorem sepex_hasDerivAt_qd (t : ℝ) :
    HasDerivAt (fun t => 4 * (2 * t - 7) * Real.exp (-t) + 4 * (5 * t + 7) * Real.exp (-2 * t))
      (4 * (9 - 2 * t) * Real.exp (-t) - 4 * (9 + 10 * t) * Real.exp (-2 * t)) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).sub_const 7).const_mul 4 |>.mul
    (sepex_hasDerivAt_exp_neg t)).add
    (((((hasDerivAt_id' t).const_mul 5).add_const 7).const_mul 4).mul
      (sepex_hasDerivAt_exp_neg_two t))
  exact h.congr_deriv (by ring)

/-- Helper (l18:ex:separation): derivative of the error `e^{-2t}(2t - 1, 4t)`. -/
theorem sepex_hasDerivAt_err (t : ℝ) :
    HasDerivAt (fun t => Real.exp (-2 * t) • (![2 * t - 1, 4 * t] : Fin 2 → ℝ))
      (Real.exp (-2 * t) • (![2, 4] : Fin 2 → ℝ) +
        (-2 * Real.exp (-2 * t)) • (![2 * t - 1, 4 * t] : Fin 2 → ℝ)) t := by
  have hv : HasDerivAt (fun t => (![2 * t - 1, 4 * t] : Fin 2 → ℝ)) ![2, 4] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
    · simpa using (hasDerivAt_id' t).const_mul 4
  exact (sepex_hasDerivAt_exp_neg_two t).smul hv

/-- Helper (l18:ex:separation): a globally differentiable solution of `ẋ = Ax + Bu` is a
solution on `[0, ∞)`. -/
theorem sepex_isCTSolutionOn {k : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin k) ℝ} {u : ℝ → Fin k → ℝ} {x : ℝ → Fin 2 → ℝ}
    (h : ∀ t, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) : IsCTSolutionOn A B 0 u x :=
  ⟨fun t _ => (h t).continuousAt.continuousWithinAt, fun t _ _ => (h t).hasDerivWithinAt⟩

/-- Helper (l18:ex:separation): a continuous input is piecewise continuous. -/
theorem sepex_isPiecewiseContinuous {k : ℕ} {u : ℝ → Fin k → ℝ} (hu : Continuous u) :
    IsPiecewiseContinuous 0 u :=
  fun _ => ⟨∅, fun _ _ _ => hu.continuousWithinAt, by simp⟩

/-- Helper (l18:ex:separation): the closed-loop trajectories from `x(0) = (1, 0)`, `x̂(0) = 0`. -/
theorem sepex_solution (x xh : ℝ → Fin 2 → ℝ)
    (hx : IsCTSolutionOn (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) !![0; 1] 0
      (fun t => (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ xh t) x)
    (hxh : IsCTSolutionOn ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) +
        (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) * (!![-1, -2] : Matrix (Fin 1) (Fin 2) ℝ) -
        (!![4; 4] : Matrix (Fin 2) (Fin 1) ℝ) * (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ)) !![4; 4] 0
      (fun t => (!![1, 0] : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ x t) xh)
    (hx0 : x 0 = ![1, 0]) (hxh0 : xh 0 = 0) (t : ℝ) (ht : 0 ≤ t) :
    xh t - x t = Real.exp (-2 * t) • ![2 * t - 1, 4 * t] ∧
      x t = ![(20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t),
        4 * (2 * t - 7) * Real.exp (-t) + 4 * (5 * t + 7) * Real.exp (-2 * t)] := by
  set ec : ℝ → Fin 2 → ℝ := fun t => Real.exp (-2 * t) • ![2 * t - 1, 4 * t] with hecd
  have hmv : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin 2) ℝ), Continuous fun v : Fin 2 → ℝ => M *ᵥ v :=
    fun M => continuous_const.matrix_mulVec continuous_id
  -- the error solves the homogeneous error equation
  have he : IsCTSolutionOn (!![-4, 1; -4, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (fun _ => 0) (fun t => xh t - x t) := by
    refine ⟨hxh.1.sub hx.1, fun s hs _ => ?_⟩
    have h1 := hxh.2 s hs ((hmv _).comp_continuousOn hx.1 s hs)
    have h2 := hx.2 s hs ((hmv _).comp_continuousOn hxh.1 s hs)
    refine (h1.sub h2).congr_deriv ?_
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, vecHead, vecTail] <;> ring
  have hec : IsCTSolutionOn (!![-4, 1; -4, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : Matrix (Fin 2) (Fin 1) ℝ) 0 (fun _ => 0) ec := by
    refine sepex_isCTSolutionOn fun s => (sepex_hasDerivAt_err s).congr_deriv ?_
    ext i
    fin_cases i <;> simp [ec] <;> ring
  have heq := eq_of_isCTSolutionOn_of_eq_at (isPiecewiseContinuous_zero 0) he hec
    (by simp [ec, hx0, hxh0])
  have hecc : Continuous ec := by
    simp only [hecd]
    fun_prop
  -- the plant state solves the closed loop driven by the known error
  have hxs : IsCTSolutionOn (!![0, 1; -1, -2] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![0, 0; -1, -2] : Matrix (Fin 2) (Fin 2) ℝ) 0 ec x := by
    refine ⟨hx.1, fun s hs _ => ?_⟩
    have h1 := hx.2 s hs ((hmv _).comp_continuousOn hxh.1 s hs)
    have h2 : xh s = x s + ec s := by rw [← heq s hs]; abel
    refine h1.congr_deriv ?_
    simp only [h2]
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, vecHead]
    ring
  have hxc : IsCTSolutionOn (!![0, 1; -1, -2] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![0, 0; -1, -2] : Matrix (Fin 2) (Fin 2) ℝ) 0 ec
      (fun t => ![(20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t),
        4 * (2 * t - 7) * Real.exp (-t) + 4 * (5 * t + 7) * Real.exp (-2 * t)]) := by
    refine sepex_isCTSolutionOn fun s => ?_
    have hv : HasDerivAt (fun t => (![(20 - 8 * t) * Real.exp (-t) -
        (19 + 10 * t) * Real.exp (-2 * t), 4 * (2 * t - 7) * Real.exp (-t) +
          4 * (5 * t + 7) * Real.exp (-2 * t)] : Fin 2 → ℝ))
        ![4 * (2 * s - 7) * Real.exp (-s) + 4 * (5 * s + 7) * Real.exp (-2 * s),
          4 * (9 - 2 * s) * Real.exp (-s) - 4 * (9 + 10 * s) * Real.exp (-2 * s)] s := by
      refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa using sepex_hasDerivAt_q s
      · simpa using sepex_hasDerivAt_qd s
    refine hv.congr_deriv ?_
    ext i
    fin_cases i <;> simp [ec, vecHead, vecTail]
    ring
  refine ⟨heq t ht, eq_of_isCTSolutionOn_of_eq_at (sepex_isPiecewiseContinuous hecc) hxs hxc
    (by rw [hx0]; ext i; fin_cases i <;> norm_num) t ht⟩

/-- Helper (l18:ex:separation): `e^{At}(1, 0)ᵀ = ((1 + t)e^{-t}, -te^{-t})ᵀ` for
`A = [0, 1; -1, -2]`. -/
theorem sepex_expm (t : ℝ) :
    expm (!![0, 1; -1, -2] : Matrix (Fin 2) (Fin 2) ℝ) t *ᵥ ![1, 0] =
      ![(1 + t) * Real.exp (-t), -t * Real.exp (-t)] := by
  refine ((zero_input _ _).2.2 (fun t => ![(1 + t) * Real.exp (-t), -t * Real.exp (-t)])
    (fun s => ?_) (by simp) t).symm
  have hv : HasDerivAt (fun t => (![(1 + t) * Real.exp (-t), -t * Real.exp (-t)] : Fin 2 → ℝ))
      ![1 * Real.exp (-s) + (1 + s) * -Real.exp (-s), -1 * Real.exp (-s) + -s * -Real.exp (-s)]
        s := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact ((hasDerivAt_id' s).const_add 1).mul (sepex_hasDerivAt_exp_neg s)
    · exact ((hasDerivAt_id' s).neg).mul (sepex_hasDerivAt_exp_neg s)
  refine hv.congr_deriv ?_
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Helper (l18:ex:separation): `e^x ≤ (∑_{m<n} (x/k)^m/m! + (x/k)^n(n+1)/(n!n))^k` for
`0 ≤ x ≤ k`. -/
theorem sepex_exp_le (x : ℝ) (k : ℕ) (hk : 0 < k) (h0 : 0 ≤ x) (h1 : x ≤ k) (n : ℕ)
    (hn : 0 < n) :
    Real.exp x ≤ ((∑ m ∈ Finset.range n, (x / k) ^ m / m.factorial) +
      (x / k) ^ n * (n + 1) / (n.factorial * n)) ^ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hx : x = k * (x / k) := by field_simp
  rw [hx, Real.exp_nat_mul, ← hx]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_bound' (div_nonneg h0 hkpos.le)
    ((div_le_one hkpos).2 h1) hn) k

/-- Helper (l18:ex:separation): `e^{-2t} = (e^{-t})²`. -/
theorem sepex_exp_two (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- Helper (l18:ex:separation): `e^{-t}e^{t} = 1`. -/
theorem sepex_exp_mul (t : ℝ) : Real.exp (-t) * Real.exp t = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Helper (l18:ex:separation): `e^{1.6} > 35/7.2`. -/
theorem sepex_exp_1_6 : 35 / 7.2 < Real.exp 1.6 := by
  have := Real.sum_le_exp_of_nonneg (x := 1.6) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- Helper (l18:ex:separation): `e^{1.648} < 35.48/6.816`. -/
theorem sepex_exp_1_648 : Real.exp 1.648 < 35.48 / 6.816 := by
  have := sepex_exp_le 1.648 2 (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- Helper (l18:ex:separation): `e^{2.91} > 21.55/1.18`. -/
theorem sepex_exp_2_91 : 21.55 / 1.18 < Real.exp 2.91 := by
  have := Real.sum_le_exp_of_nonneg (x := 2.91) (by norm_num) 14
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- Helper (l18:ex:separation): `e^{2.92} < 21.6/1.16`. -/
theorem sepex_exp_2_92 : Real.exp 2.92 < 21.6 / 1.16 := by
  have := sepex_exp_le 2.92 4 (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- Helper (l18:ex:separation): the fourth-order Taylor lower bound of `eᵗ`, `t ≥ 0`. -/
theorem sepex_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 ≤ Real.exp t := by
  have := Real.sum_le_exp_of_nonneg ht 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- Helper (l18:ex:separation): `q(t) = e^{-2t}h(t)` with `h(t) = (20 - 8t)eᵗ - (19 + 10t)`. -/
theorem sepex_q_eq (t : ℝ) :
    (20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t) =
      Real.exp (-t) ^ 2 * ((20 - 8 * t) * Real.exp t - (19 + 10 * t)) := by
  rw [sepex_exp_two]
  linear_combination (-(20 - 8 * t) * Real.exp (-t)) * sepex_exp_mul t

/-- Helper (l18:ex:separation): `q̇(t) = 4e^{-2t}g(t)` with `g(t) = (2t - 7)eᵗ + 5t + 7`. -/
theorem sepex_qd_eq (t : ℝ) :
    4 * (2 * t - 7) * Real.exp (-t) + 4 * (5 * t + 7) * Real.exp (-2 * t) =
      4 * Real.exp (-t) ^ 2 * ((2 * t - 7) * Real.exp t + 5 * t + 7) := by
  rw [sepex_exp_two]
  linear_combination (-4 * (2 * t - 7) * Real.exp (-t)) * sepex_exp_mul t

/-- Helper (l18:ex:separation): `h > 0` on `[0, 1.5]`. -/
theorem sepex_h_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1.5) :
    0 < (20 - 8 * t) * Real.exp t - (19 + 10 * t) := by
  have hS := sepex_taylor4 h0
  have h2 : (20 - 8 * t) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) ≤
      (20 - 8 * t) * Real.exp t := mul_le_mul_of_nonneg_left hS (by linarith)
  have h3 : t ^ 3 ≤ 1.5 * t ^ 2 := by nlinarith [sq_nonneg t]
  have h4 : t ^ 4 ≤ 2.25 * t ^ 2 := by nlinarith [sq_nonneg t]
  have h5 : t ^ 5 ≤ 3.375 * t ^ 2 := by nlinarith [sq_nonneg t, pow_nonneg h0 3]
  nlinarith

/-- Helper (l18:ex:separation): `h` is strictly decreasing on `[1.5, ∞)`. -/
theorem sepex_h_anti :
    StrictAntiOn (fun t => (20 - 8 * t) * Real.exp t - (19 + 10 * t)) (Set.Ici 1.5) := by
  have hd : ∀ t, HasDerivAt (fun t => (20 - 8 * t) * Real.exp t - (19 + 10 * t))
      ((12 - 8 * t) * Real.exp t - 10) t := fun t => by
    have h := ((((hasDerivAt_id' t).const_mul 8).const_sub 20).mul (Real.hasDerivAt_exp t)).sub
      (((hasDerivAt_id' t).const_mul 10).const_add 19)
    exact h.congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [(hd t).deriv]
  nlinarith [Real.exp_pos t]

/-- Helper (l18:ex:separation): `g ≤ 0` on `[0, 2.5]`. -/
theorem sepex_g_nonpos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2.5) :
    (2 * t - 7) * Real.exp t + 5 * t + 7 ≤ 0 := by
  have hS := sepex_taylor4 h0
  have h2 : (2 * t - 7) * Real.exp t ≤ (2 * t - 7) * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) :=
    mul_le_mul_of_nonpos_left hS (by linarith)
  have h3 : t ^ 2 * (t ^ 3 / 12 + t ^ 2 / 24 - t / 6 - 3 / 2) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) ?_
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 2.5 - t)]
  nlinarith

/-- Helper (l18:ex:separation): `g` is strictly increasing on `[2.5, ∞)`. -/
theorem sepex_g_mono :
    StrictMonoOn (fun t => (2 * t - 7) * Real.exp t + 5 * t + 7) (Set.Ici 2.5) := by
  have hd : ∀ t, HasDerivAt (fun t => (2 * t - 7) * Real.exp t + 5 * t + 7)
      ((2 * t - 5) * Real.exp t + 5) t := fun t => by
    have h := (((((hasDerivAt_id' t).const_mul 2).sub_const 7).mul (Real.hasDerivAt_exp t)).add
      ((hasDerivAt_id' t).const_mul 5)).add_const 7
    exact h.congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [(hd t).deriv]
  nlinarith [Real.exp_pos t]

/-- Helper (l18:ex:separation): the first zero of `q` is within `0.05` of `1.6`. -/
theorem sepex_zero : ∃ t₁ : ℝ, |t₁ - 1.6| < 0.05 ∧
    (20 - 8 * t₁) * Real.exp (-t₁) - (19 + 10 * t₁) * Real.exp (-2 * t₁) = 0 ∧
    ∀ t, 0 ≤ t → t < t₁ →
      0 < (20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t) := by
  set h : ℝ → ℝ := fun t => (20 - 8 * t) * Real.exp t - (19 + 10 * t) with hhd
  have hc : Continuous h := by fun_prop
  have ha : 0 < h 1.6 := by simp only [hhd]; nlinarith [sepex_exp_1_6]
  have hb : h 1.648 < 0 := by simp only [hhd]; nlinarith [sepex_exp_1_648]
  obtain ⟨t₁, ht₁, hz⟩ := intermediate_value_Icc' (by norm_num : (1.6 : ℝ) ≤ 1.648)
    hc.continuousOn ⟨hb.le, ha.le⟩
  refine ⟨t₁, ?_, ?_, fun t ht0 ht => ?_⟩
  · rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2]
  · rw [sepex_q_eq]
    simp only [hhd] at hz
    rw [hz, mul_zero]
  · rw [sepex_q_eq]
    refine mul_pos (pow_pos (Real.exp_pos _) 2) ?_
    rcases le_or_gt t 1.5 with h15 | h15
    · exact sepex_h_pos ht0 h15
    · have := sepex_h_anti (Set.mem_Ici.2 h15.le) (Set.mem_Ici.2 (by linarith [ht₁.1])) ht
      simp only [hhd] at hz this
      linarith

/-- Helper (l18:ex:separation): `q` attains its minimum over `[0, ∞)` within `0.05` of `2.9`, with
value within `0.005` of `-0.32`. -/
theorem sepex_min : ∃ t₂ : ℝ, |t₂ - 2.9| < 0.05 ∧
    IsMinOn (fun t => (20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t))
      (Set.Ici 0) t₂ ∧
    |(20 - 8 * t₂) * Real.exp (-t₂) - (19 + 10 * t₂) * Real.exp (-2 * t₂) - (-0.32)| < 0.005 := by
  set g : ℝ → ℝ := fun t => (2 * t - 7) * Real.exp t + 5 * t + 7 with hgd
  set q : ℝ → ℝ := fun t => (20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t)
    with hqd
  have hc : Continuous g := by fun_prop
  have ha : g 2.91 < 0 := by simp only [hgd]; nlinarith [sepex_exp_2_91]
  have hb : 0 < g 2.92 := by simp only [hgd]; nlinarith [sepex_exp_2_92]
  obtain ⟨t₂, ht₂, hz⟩ := intermediate_value_Icc (by norm_num : (2.91 : ℝ) ≤ 2.92)
    hc.continuousOn ⟨ha.le, hb.le⟩
  have hq : ∀ t, HasDerivAt q (4 * Real.exp (-t) ^ 2 * g t) t := fun t => by
    have := sepex_hasDerivAt_q t
    rw [sepex_qd_eq] at this
    exact this
  have hdiff : ∀ D : Set ℝ, DifferentiableOn ℝ q D := fun D t _ =>
    (hq t).differentiableAt.differentiableWithinAt
  have hcq : Continuous q := continuous_iff_continuousAt.2 fun t => (hq t).continuousAt
  have hanti : AntitoneOn q (Set.Icc 0 t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcq.continuousOn (hdiff _)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hq t).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    rcases le_or_gt t 2.5 with h25 | h25
    · exact sepex_g_nonpos ht.1.le h25
    · have : g t < g t₂ :=
        sepex_g_mono (Set.mem_Ici.2 h25.le) (Set.mem_Ici.2 (by linarith [ht₂.1])) ht.2
      rw [hz] at this
      exact this.le
  have hmono : MonotoneOn q (Set.Ici t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hcq.continuousOn (hdiff _) fun t ht => ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hq t).deriv]
    refine mul_nonneg (by positivity) ?_
    have : g t₂ < g t := sepex_g_mono (Set.mem_Ici.2 (by linarith [ht₂.1])) (Set.mem_Ici.2
      (by linarith [ht₂.1])) ht
    rw [hz] at this
    exact this.le
  refine ⟨t₂, ?_, fun t ht => ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith [ht₂.1, ht₂.2]
  · rcases le_or_gt t t₂ with h | h
    · exact hanti ⟨ht, h⟩ ⟨le_trans ht h, le_rfl⟩ h
    · exact hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h.le
  · -- at the minimizer, `e^{-t₂} = (7 - 2t₂)/(5t₂ + 7)`
    set w := Real.exp (-t₂) with hwd
    have hwE := sepex_exp_mul t₂
    rw [← hwd] at hwE
    have hw : w * (5 * t₂ + 7) = 7 - 2 * t₂ := by
      simp only [hgd] at hz
      linear_combination w * hz - (2 * t₂ - 7) * hwE
    have hP : ((20 - 8 * t₂) * w - (19 + 10 * t₂) * w ^ 2) * (5 * t₂ + 7) ^ 2 =
        (20 - 8 * t₂) * (7 - 2 * t₂) * (5 * t₂ + 7) - (19 + 10 * t₂) * (7 - 2 * t₂) ^ 2 := by
      linear_combination ((20 - 8 * t₂) * (5 * t₂ + 7) -
        (19 + 10 * t₂) * (w * (5 * t₂ + 7) + 7 - 2 * t₂)) * hw
    rw [sepex_exp_two, ← hwd]
    have h1 := ht₂.1
    have h2 := ht₂.2
    have hpos : 0 < (5 * t₂ + 7) ^ 2 := by positivity
    have hlo : -0.325 * (5 * t₂ + 7) ^ 2 <
        (20 - 8 * t₂) * (7 - 2 * t₂) * (5 * t₂ + 7) - (19 + 10 * t₂) * (7 - 2 * t₂) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have hhi : (20 - 8 * t₂) * (7 - 2 * t₂) * (5 * t₂ + 7) - (19 + 10 * t₂) * (7 - 2 * t₂) ^ 2 <
        -0.315 * (5 * t₂ + 7) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    rw [abs_lt]
    constructor <;> nlinarith

/-- Helper (l18:ex:separation): `0.3678794 < e^{-1} < 0.3678795`. -/
theorem sepex_exp_neg_one : 0.3678794 < Real.exp (-1) ∧ Real.exp (-1) < 0.3678795 := by
  have hw := sepex_exp_mul 1
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have hp := Real.exp_pos (-1)
  constructor <;> nlinarith

end SeparationEx

open SeparationEx in
/-- `l18:ex:separation` For the cart, `K = [-1, -2]` puts both eigenvalues of
`A + BK = [0, 1; -1, -2]` at `-1` (`λ² + 2λ + 1`), and `L = (4, 4)ᵀ` (l18:ex:cart) both of `A - LC`
at `-2`. The controller is `A + BK - LC = [0, 1; -1, -2] - [4, 0; 4, 0] = [-4, 1; -5, -2]`,
`x̂' = [-4, 1; -5, -2]x̂ + (4, 4)ᵀy`, `u = -q̂ - 2v̂`. `A_cl = [0, 1, 0, 0; -1, -2, -1, -2;
0, 0, -4, 1; 0, 0, -4, 0]`, `det(λI - A_cl) = (λ + 1)²(λ + 2)²`. From `x(0) = (1, 0)ᵀ`, `x̂(0) = 0`:
`e(t) = e^{-2t}(2t - 1, 4t)ᵀ`, `q(t) = (20 - 8t)e^{-t} - (19 + 10t)e^{-2t}`,
`q̇(t) = 4(2t - 7)e^{-t} + 4(5t + 7)e^{-2t}`, `q(0) = 20 - 19 = 1`, `q̇(0) = -28 + 28 = 0`;
`u = K(x + e) = 4(9 - 2t)e^{-t} - 4(9 + 10t)e^{-2t}`, which vanishes at `t = 0`. Under true state
feedback `q(t) = (1 + t)e^{-t}`, which starts braking at once and never crosses zero. The
estimated-state response reaches `q ≈ 0.49` at `t = 1` (against `0.74`), crosses zero near `t =
1.6`,
overshoots to `q ≈ -0.32` near `t = 2.9`. The eigenvalues are `{-1, -1, -2, -2}`.
DECISION: the closed loop is the approved `IsStabilizingObserverController`'s (both `IsCTSolutionOn`
from `0`); `A_cl` is compared after re-indexing to `Fin 4`; "starts braking at once" is
`u(0) = Kx(0) < 0`; "crosses zero near `t = 1.6`" is a first zero within `0.05` of `1.6`;
"overshoots to `≈ -0.32` near `t = 2.9`" is the minimum over `t ≥ 0`, attained within `0.05` of
`2.9`, within `0.005` of `-0.32` (`conv-approx`). -/
theorem separation_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let K : Matrix (Fin 1) (Fin 2) ℝ := !![-1, -2]
    let L : Matrix (Fin 2) (Fin 1) ℝ := !![4; 4]
    let q : ℝ → ℝ := fun t => (20 - 8 * t) * Real.exp (-t) - (19 + 10 * t) * Real.exp (-2 * t)
    let qd : ℝ → ℝ := fun t =>
      4 * (2 * t - 7) * Real.exp (-t) + 4 * (5 * t + 7) * Real.exp (-2 * t)
    let u : ℝ → ℝ := fun t =>
      4 * (9 - 2 * t) * Real.exp (-t) - 4 * (9 + 10 * t) * Real.exp (-2 * t)
    A + B * K = !![0, 1; -1, -2] ∧ (A + B * K).charpoly = X ^ 2 + 2 * X + 1 ∧
    spectrum ℂ (toℂ (A + B * K)) = {-1} ∧ spectrum ℂ (toℂ (A - L * C)) = {-2} ∧
    A + B * K - L * C = !![0, 1; -1, -2] - !![4, 0; 4, 0] ∧
    A + B * K - L * C = !![-4, 1; -5, -2] ∧
    (∀ xh : Fin 2 → ℝ, K *ᵥ xh = ![-xh 0 - 2 * xh 1]) ∧
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (A + B * K) (B * K) 0 (A - L * C)) =
      !![0, 1, 0, 0; -1, -2, -1, -2; 0, 0, -4, 1; 0, 0, -4, 0] ∧
    (!![0, 1, 0, 0; -1, -2, -1, -2; 0, 0, -4, 1; 0, 0, -4, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).charpoly = (X + 1) ^ 2 * (X + 2) ^ 2 ∧
    (∀ x xh : ℝ → Fin 2 → ℝ, IsCTSolutionOn A B 0 (fun t => K *ᵥ xh t) x →
      IsCTSolutionOn (A + B * K - L * C) L 0 (fun t => C *ᵥ x t) xh →
      x 0 = ![1, 0] → xh 0 = 0 → ∀ t, 0 ≤ t →
        xh t - x t = Real.exp (-2 * t) • ![2 * t - 1, 4 * t] ∧ x t = ![q t, qd t] ∧
        (K *ᵥ xh t) 0 = u t ∧ K *ᵥ xh t = K *ᵥ (x t + (xh t - x t))) ∧
    q 0 = 20 - 19 ∧ q 0 = 1 ∧ qd 0 = -28 + 28 ∧ qd 0 = 0 ∧ u 0 = 0 ∧
    (∀ t : ℝ, expm (A + B * K) t *ᵥ ![1, 0] = ![(1 + t) * Real.exp (-t), -t * Real.exp (-t)]) ∧
    (K *ᵥ ![1, 0]) 0 < 0 ∧ (∀ t, 0 ≤ t → 0 < (1 + t) * Real.exp (-t)) ∧
    |q 1 - 0.49| < 0.005 ∧ |(1 + 1) * Real.exp (-1) - 0.74| < 0.005 ∧
    (∃ t₁, |t₁ - 1.6| < 0.05 ∧ q t₁ = 0 ∧ ∀ t, 0 ≤ t → t < t₁ → 0 < q t) ∧
    (∃ t₂, |t₂ - 2.9| < 0.05 ∧ IsMinOn q (Set.Ici 0) t₂ ∧ |q t₂ - (-0.32)| < 0.005) := by
  intro A B C K L q qd u
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sepex_algebra
  have hw := sepex_exp_neg_one
  have hw2 : Real.exp (-2 * 1) = Real.exp (-1) ^ 2 := sepex_exp_two 1
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, by norm_num [q], by norm_num [q],
    by norm_num [qd], by norm_num [qd], by norm_num [u], fun t => ?_, ?_, fun t ht => ?_, ?_, ?_,
    sepex_zero, sepex_min⟩
  · intro x xh hx hxh hx0 hxh0 t ht
    obtain ⟨he, hxe⟩ := sepex_solution x xh hx hxh hx0 hxh0 t ht
    refine ⟨he, hxe, ?_, by rw [add_sub_cancel]⟩
    have hxh : xh t = x t + (xh t - x t) := by abel
    rw [hxh, he, hxe]
    simp [K, u, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rw [h1]
    exact sepex_expm t
  · simp [K, mulVec, dotProduct, Fin.sum_univ_two]
  · exact mul_pos (by linarith) (Real.exp_pos _)
  · simp only [q]
    rw [hw2, abs_lt]
    constructor <;> nlinarith [hw.1, hw.2]
  · rw [abs_lt]
    constructor <;> nlinarith [hw.1, hw.2]

/-! ### 18.8 Discrete-time observers -/

/-- `l18:def:dt` For `x(k + 1) = Ax(k) + Bu(k)`, `y(k) = Cx(k)` and `L ∈ ℝ^{n×p}`: (i) the
prediction observer `x̂(k + 1) = Ax̂(k) + Bu(k) + L(y(k) - Cx̂(k))`; (ii) the current observer
`x̄(k + 1) = Ax̂(k) + Bu(k)`, `x̂(k + 1) = x̄(k + 1) + L(y(k + 1) - Cx̄(k + 1))`, `x̄(k + 1)` the
one-step prediction and `x̂(k + 1)` its correction by the newest measurement.
DECISION: the definition (a naming) is given content by writing each observer's update as a linear
map of `(x̂(k), u(k), y)`: `(A - LC)x̂ + Bu + Ly(k)` and `(A - LCA)x̂ + (B - LCB)u + Ly(k + 1)`. -/
theorem dt_observers_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (xh : Fin n → ℝ) (u : Fin m → ℝ) (y : Fin p → ℝ),
      A *ᵥ xh + B *ᵥ u + L *ᵥ (y - C *ᵥ xh) = (A - L * C) *ᵥ xh + B *ᵥ u + L *ᵥ y) ∧
    ∀ (xh : Fin n → ℝ) (u : Fin m → ℝ) (y' : Fin p → ℝ),
      (A *ᵥ xh + B *ᵥ u) + L *ᵥ (y' - C *ᵥ (A *ᵥ xh + B *ᵥ u)) =
        (A - L * C * A) *ᵥ xh + (B - L * C * B) *ᵥ u + L *ᵥ y' :=
  LinearSystems.dt_observer_updates A B C L

/-- `l18:pro:dterror` With `e(k) = x̂(k) - x(k)`, the prediction observer has
`e(k + 1) = (A - LC)e(k)` and the current observer `e(k + 1) = (I - LC)Ae(k) = (A - LCA)e(k)`. In
both cases the error is independent of `u` and `x`, and `e(k) → 0` for all `e(0)` iff the error
matrix has all its eigenvalues in the open unit disk.
DECISION: plant and observer sequences are indexed by `ℕ`; "for all `e(0)`" is every sequence
obeying the error recursion; "eigenvalues in the open unit disk" is the approved `IsSchur`. -/
theorem dt_error (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L : Matrix (Fin n) (Fin p) ℝ) :
    (∀ (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) →
      (∀ k, xh (k + 1) = A *ᵥ xh k + B *ᵥ u k + L *ᵥ (C *ᵥ x k - C *ᵥ xh k)) →
      ∀ k, xh (k + 1) - x (k + 1) = (A - L * C) *ᵥ (xh k - x k)) ∧
    (∀ (u : ℕ → Fin m → ℝ) (x xh : ℕ → Fin n → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) →
      (∀ k, xh (k + 1) = (A *ᵥ xh k + B *ᵥ u k) +
        L *ᵥ (C *ᵥ x (k + 1) - C *ᵥ (A *ᵥ xh k + B *ᵥ u k))) →
      ∀ k, xh (k + 1) - x (k + 1) = ((1 - L * C) * A) *ᵥ (xh k - x k) ∧
        xh (k + 1) - x (k + 1) = (A - L * C * A) *ᵥ (xh k - x k)) ∧
    (1 - L * C) * A = A - L * C * A ∧
    ((∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C) *ᵥ e k) → Tendsto e atTop (𝓝 0)) ↔
      IsSchur (A - L * C)) ∧
    ((∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C * A) *ᵥ e k) →
        Tendsto e atTop (𝓝 0)) ↔ IsSchur (A - L * C * A)) :=
  LinearSystems.dt_observer_error_dynamics A B C L

/-- `l18:pro:deadbeat` If the prediction observer's gain makes `A - LC` nilpotent, then `e(k) = 0`
for every `k ≥ n` and every `e(0)`: the estimate is exact after `n` steps. Such a gain exists iff
every unobservable mode of `(A, C)` is zero, in particular whenever `(A, C)` is observable.
DECISION: an unobservable mode is an `s ∈ ℂ` where `rank [sI - A; C] < n` (approved
`pbh-matrix-obs`); discrete-time observable is `rank 𝒪(A, C) = n`; errors are sequences obeying
`e(k + 1) = (A - LC)e(k)`. -/
theorem deadbeat_observer (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C) →
      ∀ e : ℕ → Fin n → ℝ, (∀ k, e (k + 1) = (A - L * C) *ᵥ e k) → ∀ k, n ≤ k → e k = 0) ∧
    ((∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C)) ↔
      ∀ s : ℂ, (Matrix.fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank < n →
        s = 0) ∧
    ((obsMatrix A C).rank = n → ∃ L : Matrix (Fin n) (Fin p) ℝ, IsNilpotent (A - L * C)) :=
  LinearSystems.deadbeat_observer A C

/-- `l18:pro:deadbeat` (part: single output) For an observable pair with `p = 1` the deadbeat gain
is
unique, `L = Aⁿ𝒪⁻¹e_n`.
DECISION: observable is `rank 𝒪(A, c) = n` (discrete time); "unique, `L = …`" is: `A - Lc` is
nilpotent iff `L` equals the formula. -/
theorem deadbeat_observer_single (A : Matrix (Fin n) (Fin n) ℝ) (c : Matrix (Fin 1) (Fin n) ℝ)
    (hr : (obsMatrix A c).rank = n) :
    let 𝒪 := (obsMatrix A c).submatrix (fun i : Fin n => (i, (0 : Fin 1))) id
    ∀ L : Matrix (Fin n) (Fin 1) ℝ, IsNilpotent (A - L * c) ↔ L = A ^ n * 𝒪⁻¹ * ccfB 1 :=
  LinearSystems.deadbeat_observer_single_output A c hr

namespace DeadbeatEx



variable {n m p : ℕ}

end DeadbeatEx

open DeadbeatEx in
/-- `l18:ex:deadbeat` The zero-order-hold cart with period `1`, `A = [1, 1; 0, 1]`, `B = (½, 1)ᵀ`,
`C = [1, 0]`: `𝒪 = [1, 0; 1, 1]`, invertible. `A - LC = [1 - ℓ₁, 1; -ℓ₂, 1]` has characteristic
polynomial `λ² - (2 - ℓ₁)λ + (1 - ℓ₁ + ℓ₂)`, and `λ²` requires `ℓ₁ = 2`, `ℓ₂ = 1`: `L = (2, 1)ᵀ`,
`A - LC = [-1, 1; -1, 1]`, `(A - LC)² = 0`. The formula: `A² = [1, 2; 0, 1]`,
`𝒪⁻¹e₂ = [1, 0; -1, 1](0, 1)ᵀ = (0, 1)ᵀ`, `L = A²(0, 1)ᵀ = (2, 1)ᵀ`. From `e(0) = (-1, 0)ᵀ`:
`e(1) = (1, 1)ᵀ`, `e(2) = 0`, whatever the input. The observer reads
`q̂(k + 1) = q̂(k) + v̂(k) + ½u(k) + 2(y(k) - q̂(k))`, `v̂(k + 1) = v̂(k) + u(k) + (y(k) - q̂(k))`;
from
`x̂(0) = 0`, `v̂(2) = y(1) - y(0) + ½u(0) + u(1)`, the velocity the sampled model implies from two
consecutive positions and the inputs in between.
DECISION: "`λ²` requires" is an equivalence; "whatever the input was" is the error recursion of
l18:pro:dterror; the last sentence is stated as: every plant trajectory has
`v(2) = q(1) - q(0) + ½u(0) + u(1)`. -/
theorem deadbeat_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1/2; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let 𝒪 := (obsMatrix A C).submatrix (fun i : Fin 2 => (i, (0 : Fin 1))) id
    let L : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]
    let eₙ : Matrix (Fin 2) (Fin 1) ℝ := ccfB 1
    𝒪 = !![1, 0; 1, 1] ∧ IsUnit 𝒪.det ∧
    (∀ ℓ₁ ℓ₂ : ℝ, A - !![ℓ₁; ℓ₂] * C = !![1 - ℓ₁, 1; -ℓ₂, 1] ∧
      (A - !![ℓ₁; ℓ₂] * C).charpoly =
        X ^ 2 - Polynomial.C (2 - ℓ₁) * X + Polynomial.C (1 - ℓ₁ + ℓ₂) ∧
      ((A - !![ℓ₁; ℓ₂] * C).charpoly = X ^ 2 ↔ ℓ₁ = 2 ∧ ℓ₂ = 1)) ∧
    A - L * C = !![-1, 1; -1, 1] ∧ (A - L * C) ^ 2 = 0 ∧
    A ^ 2 = !![1, 2; 0, 1] ∧ 𝒪⁻¹ = !![1, 0; -1, 1] ∧ 𝒪⁻¹ * eₙ = !![0; 1] ∧
    A ^ 2 * (!![0; 1] : Matrix (Fin 2) (Fin 1) ℝ) = L ∧ A ^ 2 * 𝒪⁻¹ * eₙ = L ∧
    (A - L * C) *ᵥ ![-1, 0] = ![1, 1] ∧ (A - L * C) *ᵥ ![1, 1] = 0 ∧
    (∀ qh vh u y : ℝ, A *ᵥ ![qh, vh] + B *ᵥ ![u] + L *ᵥ (![y] - C *ᵥ ![qh, vh]) =
      ![qh + vh + 1/2 * u + 2 * (y - qh), vh + u + (y - qh)]) ∧
    (∀ (u y : ℕ → ℝ) (xh : ℕ → Fin 2 → ℝ), xh 0 = 0 →
      (∀ k, xh (k + 1) = A *ᵥ xh k + B *ᵥ ![u k] + L *ᵥ (![y k] - C *ᵥ xh k)) →
      xh 2 1 = y 1 - y 0 + 1/2 * u 0 + u 1) ∧
    ∀ (u : ℕ → ℝ) (x : ℕ → Fin 2 → ℝ), (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ ![u k]) →
      x 2 1 = x 1 0 - x 0 0 + 1/2 * u 0 + u 1 := by
  intro A B C 𝒪 L eₙ
  have h𝒪 : 𝒪 = !![1, 0; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [𝒪, A, C, obsMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : 𝒪⁻¹ = !![1, 0; -1, 1] := by
    rw [h𝒪]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have heₙ : eₙ = !![0; 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eₙ, ccfB]
  have hA2 : A ^ 2 = !![1, 2; 0, 1] := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hALC : ∀ ℓ₁ ℓ₂ : ℝ, A - !![ℓ₁; ℓ₂] * C = !![1 - ℓ₁, 1; -ℓ₂, 1] := fun ℓ₁ ℓ₂ => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, C]
  have hcp : ∀ ℓ₁ ℓ₂ : ℝ, (A - !![ℓ₁; ℓ₂] * C).charpoly =
      X ^ 2 - Polynomial.C (2 - ℓ₁) * X + Polynomial.C (1 - ℓ₁ + ℓ₂) := fun ℓ₁ ℓ₂ => by
    rw [hALC, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one]
    congr 3
    · congr 1
      ring
    · ring
  refine ⟨h𝒪, ?_, fun ℓ₁ ℓ₂ => ⟨hALC ℓ₁ ℓ₂, hcp ℓ₁ ℓ₂, ?_⟩, ?_, ?_, hA2, hinv, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [h𝒪, Matrix.det_fin_two_of]
    norm_num
  · rw [hcp]
    constructor
    · intro h
      have h1 := congrArg (Polynomial.eval 1) h
      have h0 := congrArg (Polynomial.eval 0) h
      simp at h1 h0
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [show L = !![2; 1] from rfl, hALC]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [show L = !![2; 1] from rfl, hALC, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hinv, heₙ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hA2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hA2, hinv, heₙ]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      norm_num [A, L, C, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, vecHead, vecTail]
  · ext i
    fin_cases i <;>
      norm_num [A, L, C, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, vecHead, vecTail]
  · intro qh vh u y
    ext i
    fin_cases i
    · simp [A, B, L, C, vecHead, vecTail]
      ring
    · simp [A, B, L, C, vecHead, vecTail]
  · intro u y xh h0 hrec
    have h1 := hrec 1
    have h0' := hrec 0
    rw [h0] at h0'
    rw [h1, h0']
    simp [A, B, L, C, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    ring
  · intro u x hrec
    rw [hrec 1, hrec 0]
    simp [A, B, dotProduct, Fin.sum_univ_two, vecHead, vecTail]
    ring

end LinearSystemsBook.Ch18

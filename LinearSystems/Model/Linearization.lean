/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.LTI
import LinearSystems.Model.DT

/-!
# Linearization

Equilibria, trajectories and the Jacobian linearization of a nonlinear system.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 05 statements (`LinearSystemsBook/Ch05.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsEquilibrium` (book l05:def:equilibrium; module `Model/Linearization`):
`(xbar, ubar)` is an equilibrium (operating point) of `ẋ = f(x, u)`: `f(xbar, ubar) = 0`. -/
def IsEquilibrium {ι : Type*} (f : (Fin n → ℝ) → (ι → ℝ) → Fin n → ℝ) (xbar : Fin n → ℝ)
    (ubar : ι → ℝ) : Prop :=
  f xbar ubar = 0

/-- Dictionary entry `IsTrajectory` (book l05:def:trajlin; module `Model/Linearization`):
`(x, u)` is a solution of the nonlinear model `ẋ = f(x, u)`: `ẋ(t) = f(x(t), u(t))` at every real
`t`. -/
def IsTrajectory {ι : Type*} (f : (Fin n → ℝ) → (ι → ℝ) → Fin n → ℝ) (x : ℝ → Fin n → ℝ)
    (u : ℝ → ι → ℝ) : Prop :=
  ∀ t, HasDerivAt x (f (x t) (u t)) t

/-- Dictionary entry `jacX` (book l05:thm:linearization; module `Model/Linearization`): the
Jacobian `∂f/∂x (xbar, ubar)`, entry `(i, j)` = `∂fᵢ/∂xⱼ`, the Fréchet derivative of
`x ↦ f(x, ubar)` at `xbar` applied to the `j`-th unit vector. Junk value `0` where
`f(·, ubar)` is not differentiable. -/
noncomputable def jacX {ι κ : Type*} (f : (Fin n → ℝ) → (ι → ℝ) → κ → ℝ)
    (xbar : Fin n → ℝ) (ubar : ι → ℝ) : Matrix κ (Fin n) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun x => f x ubar) xbar (Pi.single j 1) i

/-- Dictionary entry `jacU` (book l05:thm:linearization; module `Model/Linearization`): the
Jacobian `∂f/∂u (xbar, ubar)`, entry `(i, j)` = `∂fᵢ/∂uⱼ`, the Fréchet derivative of
`u ↦ f(xbar, u)` at `ubar` applied to the `j`-th unit vector. Junk value `0` where
`f(xbar, ·)` is not differentiable. -/
noncomputable def jacU {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (Fin n → ℝ) → (ι → ℝ) → κ → ℝ) (xbar : Fin n → ℝ) (ubar : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun u => f xbar u) ubar (Pi.single j 1) i

/-- `l05:def:equilibrium` `(x̄, ū)` is an equilibrium (operating point) of `ẋ = f(x, u)` if
`f(x̄, ū) = 0`; equivalently the constant input `u ≡ ū` keeps the state at `x ≡ x̄` for all time.
DECISION: "keeps the state at `x̄`" is "the constant pair `(x̄, ū)` is a trajectory"
(`IsTrajectory`); no uniqueness of solutions is claimed. "A solution" is the right reading of
"Equivalently". -/
theorem equilibrium_spec (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (xbar : Fin n → ℝ)
    (ubar : Fin m → ℝ) :
    (IsEquilibrium f xbar ubar ↔ f xbar ubar = 0) ∧
    (IsEquilibrium f xbar ubar ↔ IsTrajectory f (fun _ => xbar) (fun _ => ubar)) := by
  refine ⟨Iff.rfl, fun h t => ?_, fun h => ?_⟩
  · have h' : f xbar ubar = 0 := h
    rw [h']
    exact hasDerivAt_const t xbar
  · exact (h 0).unique (hasDerivAt_const 0 xbar)

/-- Helper (no book label, l05:thm:linearization): `∂f/∂x` acts as the Fréchet derivative. -/
theorem jacX_mulVec_eq_fderiv {ι : Type*} (f : (Fin n → ℝ) → (ι → ℝ) → Fin p → ℝ)
    (xbar : Fin n → ℝ) (ubar : ι → ℝ) (v : Fin n → ℝ) :
    jacX f xbar ubar *ᵥ v = fderiv ℝ (fun x => f x ubar) xbar v := by
  have : jacX f xbar ubar = LinearMap.toMatrix'
      (fderiv ℝ (fun x => f x ubar) xbar : (Fin n → ℝ) →ₗ[ℝ] Fin p → ℝ) := by
    ext i j
    simp only [jacX, of_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  rw [this, LinearMap.toMatrix'_mulVec]
  rfl

/-- Helper (no book label, l05:thm:linearization): `∂f/∂u` acts as the Fréchet derivative. -/
theorem jacU_mulVec_eq_fderiv (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (v : Fin m → ℝ) :
    jacU f xbar ubar *ᵥ v = fderiv ℝ (fun u => f xbar u) ubar v := by
  have : jacU f xbar ubar = LinearMap.toMatrix'
      (fderiv ℝ (fun u => f xbar u) ubar : (Fin m → ℝ) →ₗ[ℝ] Fin p → ℝ) := by
    ext i j
    simp only [jacU, of_apply, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  rw [this, LinearMap.toMatrix'_mulVec]
  rfl

/-- Helper (no book label, l05:thm:linearization): a Fréchet derivative on a unit vector is a
one-variable partial derivative along `Function.update`. -/
theorem fderiv_pi_single_apply_eq_deriv_update {k : ℕ} (φ : (Fin k → ℝ) → Fin p → ℝ) (x₀ : Fin k →
    ℝ)
    (hφ : DifferentiableAt ℝ φ x₀) (i : Fin p) (j : Fin k) :
    fderiv ℝ φ x₀ (Pi.single j 1) i = deriv (fun s => φ (Function.update x₀ j s) i) (x₀ j) := by
  have h := hφ.hasFDerivAt.comp_hasDerivAt_of_eq (x₀ j) (hasDerivAt_update x₀ j (x₀ j))
    (by simp)
  exact ((hasDerivAt_pi.1 h i).deriv).symm

/-- Helper (no book label, l05:thm:linearization): the sup norm is at most the Euclidean norm. -/
theorem norm_le_sqrt_dotProduct_self {k : ℕ} (v : Fin k → ℝ) : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

/-- Helper (no book label, l05:thm:linearization): the Euclidean norm is at most `√k` times the
sup norm. -/
theorem sqrt_dotProduct_self_le_sqrt_card_mul_norm {k : ℕ} (v : Fin k → ℝ) :
    Real.sqrt (v ⬝ᵥ v) ≤ Real.sqrt k * ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg k)]
  refine Real.sqrt_le_sqrt ?_
  calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
    _ ≤ ∑ _i : Fin k, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = k * ‖v‖ ^ 2 := by simp

/-- Helper (no book label, l05:thm:linearization): for a `C¹` map `h(x, u)` the linearization
remainder at any point is `o(‖x̂‖₂ + ‖û‖₂)`. -/
theorem linearization_remainder_tendsto (h : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hh : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (r : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hr : ∀ xh uh, r xh uh = h (xbar + xh) (ubar + uh) - h xbar ubar -
      jacX h xbar ubar *ᵥ xh - jacU h xbar ubar *ᵥ uh) :
    Tendsto (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
        Real.sqrt (r z.1 z.2 ⬝ᵥ r z.1 z.2) /
          (Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2)))
      (𝓝[≠] 0) (𝓝 0) := by
  set g : (Fin n → ℝ) × (Fin m → ℝ) → Fin p → ℝ := fun z => h z.1 z.2 with hg
  have hgd : Differentiable ℝ g := hh.differentiable (by simp)
  set L := fderiv ℝ g (xbar, ubar)
  have hL : HasFDerivAt g L (xbar, ubar) := (hgd _).hasFDerivAt
  have hC : ∀ v, jacX h xbar ubar *ᵥ v = L (v, 0) := by
    intro v
    have h1 := hL.comp xbar (hasFDerivAt_prodMk_left (𝕜 := ℝ) xbar ubar)
    rw [jacX_mulVec_eq_fderiv, show (fun x => h x ubar) = g ∘ fun e => (e, ubar) from rfl,
        h1.fderiv]
    rfl
  have hD : ∀ v, jacU h xbar ubar *ᵥ v = L (0, v) := by
    intro v
    have h1 := hL.comp ubar (hasFDerivAt_prodMk_right (𝕜 := ℝ) xbar ubar)
    rw [jacU_mulVec_eq_fderiv, show (fun u => h xbar u) = g ∘ fun f => (xbar, f) from rfl,
        h1.fderiv]
    rfl
  have hsplit : ∀ z : (Fin n → ℝ) × (Fin m → ℝ),
      r z.1 z.2 = g ((xbar, ubar) + z) - g (xbar, ubar) - L z := by
    intro z
    have hLz : L z = L (z.1, 0) + L (0, z.2) := by
      rw [← map_add]
      simp
    rw [hr, hC, hD, hLz, sub_sub _ (L (z.1, 0))]
    rfl
  have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.1 hL
  have ht : Tendsto (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
      ‖g ((xbar, ubar) + z) - g (xbar, ubar) - L z‖ / ‖z‖) (𝓝[≠] 0) (𝓝 0) :=
    hlo.norm_norm.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds
  have hup := ht.const_mul (Real.sqrt p)
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun z => div_nonneg (Real.sqrt_nonneg _) (by positivity))
    (eventually_nhdsWithin_of_forall fun z hz => ?_)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hzS : ‖z‖ ≤ Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2) := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_le_of_nonneg (norm_le_sqrt_dotProduct_self _) (Real.sqrt_nonneg _))
      (le_add_of_nonneg_of_le (Real.sqrt_nonneg _) (norm_le_sqrt_dotProduct_self _))
  rw [← hsplit, ← mul_div_assoc]
  calc Real.sqrt (r z.1 z.2 ⬝ᵥ r z.1 z.2) / (Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2))
      ≤ Real.sqrt (r z.1 z.2 ⬝ᵥ r z.1 z.2) / ‖z‖ :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hz0 hzS
    _ ≤ Real.sqrt p * ‖r z.1 z.2‖ / ‖z‖ :=
        div_le_div_of_nonneg_right (sqrt_dotProduct_self_le_sqrt_card_mul_norm _) hz0.le

/-- Helper (no book label, l05:thm:linearization): the entries of `∂h/∂x` and `∂h/∂u` of a `C¹`
map are the one-variable partial derivatives. -/
theorem jacX_jacU_apply_eq_deriv (h : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hh : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) :
    (∀ i j, jacX h xbar ubar i j =
      deriv (fun s => h (Function.update xbar j s) ubar i) (xbar j)) ∧
    (∀ i j, jacU h xbar ubar i j =
      deriv (fun s => h xbar (Function.update ubar j s) i) (ubar j)) := by
  have hgd : Differentiable ℝ (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2) :=
    hh.differentiable (by simp)
  have hx' := (hgd (xbar, ubar)).comp xbar
    (differentiableAt_id.prodMk (differentiableAt_const (𝕜 := ℝ) (x := xbar) ubar))
  have hu' := (hgd (xbar, ubar)).comp ubar
    ((differentiableAt_const (𝕜 := ℝ) (x := ubar) xbar).prodMk differentiableAt_id)
  have hx : DifferentiableAt ℝ (fun x => h x ubar) xbar := hx'
  have hu : DifferentiableAt ℝ (fun u => h xbar u) ubar := hu'
  exact ⟨fun i j => fderiv_pi_single_apply_eq_deriv_update _ xbar hx i j,
    fun i j => fderiv_pi_single_apply_eq_deriv_update _ ubar hu i j⟩

/-- `l05:thm:linearization` Let `f` be continuously differentiable and `(x̄, ū)` an equilibrium;
`A = ∂f/∂x(x̄, ū)`, `B = ∂f/∂u(x̄, ū)` with `Aᵢⱼ = ∂fᵢ/∂xⱼ`, `Bᵢⱼ = ∂fᵢ/∂uⱼ`. Then the
deviations `x̂ = x - x̄`, `û = u - ū` of every solution satisfy `dx̂/dt = Ax̂ + Bû + r(x̂, û)`, and
`‖r(x̂, û)‖₂ / (‖x̂‖₂ + ‖û‖₂) → 0` as `(x̂, û) → 0`.
DECISION: `f` is curried; "continuously differentiable" is `ContDiff ℝ 1` of the uncurried map.
DECISION: the remainder is defined as `r(x̂, û) = f(x̄ + x̂, ū + û) - Ax̂ - Bû`; the Euclidean norm
is `√(v ⬝ᵥ v)`; the limit is over `(x̂, û) ≠ 0` (`𝓝[≠] 0`). DECISION: the partial derivatives
`∂fᵢ/∂xⱼ` are one-variable derivatives along `Function.update`. -/
theorem linearization (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (hf : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => f z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (heq : IsEquilibrium f xbar ubar) :
    let A := jacX f xbar ubar
    let B := jacU f xbar ubar
    let r : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ :=
      fun xh uh => f (xbar + xh) (ubar + uh) - A *ᵥ xh - B *ᵥ uh
    (∀ i j, A i j = deriv (fun s => f (Function.update xbar j s) ubar i) (xbar j)) ∧
    (∀ i j, B i j = deriv (fun s => f xbar (Function.update ubar j s) i) (ubar j)) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsTrajectory f x u →
      ∀ t, HasDerivAt (fun s => x s - xbar)
        (A *ᵥ (x t - xbar) + B *ᵥ (u t - ubar) + r (x t - xbar) (u t - ubar)) t) ∧
    Tendsto (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
        Real.sqrt (r z.1 z.2 ⬝ᵥ r z.1 z.2) /
          (Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2)))
      (𝓝[≠] 0) (𝓝 0) := by
  intro A B r
  have heq' : f xbar ubar = 0 := heq
  refine ⟨(jacX_jacU_apply_eq_deriv f hf xbar ubar).1, (jacX_jacU_apply_eq_deriv f hf xbar ubar).2,
    fun x u hxu t => ((hxu t).sub_const xbar).congr_deriv ?_,
    linearization_remainder_tendsto f hf xbar ubar r fun xh uh => ?_⟩
  · simp only [r, add_sub_cancel]
    abel
  · simp only [r, heq', sub_zero, A, B]

/-- `l05:thm:linearization` (part: output) If `y = h(x, u)` with `h` continuously
differentiable, the output deviation `ŷ = y - h(x̄, ū)` is approximated by `Cx̂ + Dû` with
`C = ∂h/∂x`, `D = ∂h/∂u` at `(x̄, ū)`, in the same sense as the state equation: the remainder
`h(x̄ + x̂, ū + û) - h(x̄, ū) - Cx̂ - Dû` is `o(‖x̂‖₂ + ‖û‖₂)`.
DECISION: "likewise approximated" is the same little-o limit as for `r`; the equilibrium
hypothesis is not needed for this part and is omitted. -/
theorem linearization_output (h : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ)
    (hh : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => h z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) :
    let C := jacX h xbar ubar
    let D := jacU h xbar ubar
    let rh : (Fin n → ℝ) → (Fin m → ℝ) → Fin p → ℝ :=
      fun xh uh => h (xbar + xh) (ubar + uh) - h xbar ubar - C *ᵥ xh - D *ᵥ uh
    (∀ i j, C i j = deriv (fun s => h (Function.update xbar j s) ubar i) (xbar j)) ∧
    (∀ i j, D i j = deriv (fun s => h xbar (Function.update ubar j s) i) (ubar j)) ∧
    Tendsto (fun z : (Fin n → ℝ) × (Fin m → ℝ) =>
        Real.sqrt (rh z.1 z.2 ⬝ᵥ rh z.1 z.2) /
          (Real.sqrt (z.1 ⬝ᵥ z.1) + Real.sqrt (z.2 ⬝ᵥ z.2)))
      (𝓝[≠] 0) (𝓝 0) := by
  intro C D rh
  exact ⟨(jacX_jacU_apply_eq_deriv h hh xbar ubar).1, (jacX_jacU_apply_eq_deriv h hh xbar ubar).2,
    linearization_remainder_tendsto h hh xbar ubar rh fun _ _ => rfl⟩

/-- `l05:def:trajlin` Let `(x̄(t), ū(t))` be a solution of `ẋ = f(x, u)`. The linearization along
the trajectory is the LTV model `dx̂/dt = A(t)x̂ + B(t)û` with `A(t) = ∂f/∂x(x̄(t), ū(t))`,
`B(t) = ∂f/∂u(x̄(t), ū(t))`.
DECISION: the LTV model is `IsCTSolution` with `A(t) = jacX f (x̄ t) (ū t)`,
`B(t) = jacU f (x̄ t) (ū t)`; no differentiability of `f` is assumed by the definition (the
Jacobians are junk `0` where `f` is not differentiable); `∂f` presupposes differentiability, and
`C¹` is assumed in the preceding theorem. -/
theorem trajlin_spec (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ) (xbar : ℝ → Fin n → ℝ)
    (ubar : ℝ → Fin m → ℝ) (htraj : IsTrajectory f xbar ubar) :
    (∀ t, HasDerivAt xbar (f (xbar t) (ubar t)) t) ∧
    ∀ (xh : ℝ → Fin n → ℝ) (uh : ℝ → Fin m → ℝ),
      IsCTSolution (fun t => jacX f (xbar t) (ubar t)) (fun t => jacU f (xbar t) (ubar t)) uh xh ↔
        ∀ t, HasDerivAt xh
          (jacX f (xbar t) (ubar t) *ᵥ xh t + jacU f (xbar t) (ubar t) *ᵥ uh t) t :=
  ⟨htraj, fun _ _ => Iff.rfl⟩

/-- `l05:def:dtlin` Let `f` be continuously differentiable and `(x̄, ū)` a fixed point of
`x(k+1) = f(x(k), u(k))`, `f(x̄, ū) = x̄`. The linearization at `(x̄, ū)` is the DT LTI model
`x̂(k+1) = Ax̂(k) + Bû(k)`, `A = ∂f/∂x(x̄, ū)`, `B = ∂f/∂u(x̄, ū)`, in the deviations
`x̂(k) = x(k) - x̄`, `û(k) = u(k) - ū`.
DECISION: the linear model is `IsDTSolution` with the constant `jacX`, `jacU`; stated for
deviation sequences of arbitrary `x`, `u`. -/
theorem dtlin_spec (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin n → ℝ)
    (hf : ContDiff ℝ 1 (fun z : (Fin n → ℝ) × (Fin m → ℝ) => f z.1 z.2))
    (xbar : Fin n → ℝ) (ubar : Fin m → ℝ) (hfix : f xbar ubar = xbar) :
    ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      IsDTSolution (fun _ => jacX f xbar ubar) (fun _ => jacU f xbar ubar)
          (fun k => u k - ubar) (fun k => x k - xbar) ↔
        ∀ k, x (k + 1) - xbar =
          jacX f xbar ubar *ᵥ (x k - xbar) + jacU f xbar ubar *ᵥ (u k - ubar) := by
  -- `hf` and `hfix` are the book's standing hypotheses; the equivalence is definitional.
  have _ := hf
  have _ := hfix
  exact fun _ _ => Iff.rfl

/-- Dictionary entry `IsEquilibriumFrom` (book l09:def:equilibrium; module
`Model/Linearization`): `xstar` is an equilibrium of the time-varying equation `ẋ = f(t, x)` from
the initial time `t₀`: for every `t ≥ t₀`, `xstar` is an equilibrium (`IsEquilibrium`, Ch. 5) of
the input-free system `ẋ = f(t, x)` frozen at `t`, i.e. `f(t, xstar) = 0`. Values of `f` before
`t₀` play no role; an autonomous system `ẋ = f(x)` is `fun _ => f`. DECISION: defined through
the Ch. 5 `IsEquilibrium` with no input (`Fin 0`), as `Model/PhasePortrait` does for `ẋ = Ax`, so
that there is one notion of equilibrium. -/
def IsEquilibriumFrom (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t₀ : ℝ) (xstar : Fin n → ℝ) : Prop :=
  ∀ t, t₀ ≤ t → IsEquilibrium (fun x (_ : Fin 0 → ℝ) => f t x) xstar 0

/-- Dictionary entry `IsDTEquilibriumFrom` (book l09:def:equilibrium; module
`Model/Linearization`): `xstar` is an equilibrium of the discrete-time equation
`x(t+1) = f(t, x(t))` from `t₀`: `f(t, xstar) = xstar` for all integers `t ≥ t₀` (a fixed point; the
discrete-time counterpart of `IsEquilibriumFrom`). DECISION: integer times, as the approved Ch. 8
convention `conv-dtltv-solution`. -/
def IsDTEquilibriumFrom (f : ℤ → (Fin n → ℝ) → Fin n → ℝ) (t₀ : ℤ) (xstar : Fin n → ℝ) : Prop :=
  ∀ t, t₀ ≤ t → f t xstar = xstar

/-- Dictionary entry `IsODESolutionOn` (book l09:standing:169 and §9.2 ("we write `x(t)` for the
solution with `x(0) = x₀`"), l09:def:invariant; module `Model/Linearization`): `x` solves the
autonomous equation `ẋ = f(x)` on the set of times `I` (an interval in use) without leaving the
domain `D` of `f`: for every `t ∈ I`, `x(t) ∈ D` and `x` has derivative `f(x(t))` within `I` at `t`
(one-sided at an endpoint of `I`, two-sided inside). Values of `x` outside `I` and of `f` outside
`D` play no role. A forward solution is the case `I = [0, ∞)`; a solution "for all `t ≤ 0`" is
`I = (-∞, 0]`. For `D = I = ℝ` it is the Ch. 5 `IsTrajectory` of the input-free system:
`IsTrajectory` asks for a two-sided derivative at every real `t`, which a solution of `ẋ = -x³` from
`x₀ ≠ 0` does not have, hence the time set `I` and the domain `D`. -/
def IsODESolutionOn (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) (I : Set ℝ)
    (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) I t

/-- `l09:def:equilibrium` A state `x*` is an equilibrium of `ẋ = f(t, x)`, `t ≥ t₀`, if
`f(t, x*) = 0` for all `t ≥ t₀`; of `x(t+1) = f(t, x(t))` if `f(t, x*) = x*` for all `t ≥ t₀`.
DECISION: continuous time `ℝ`, discrete time `ℤ` (as Ch. 8); `f` is defined for all times and its
values before `t₀` play no role. -/
theorem isEquilibriumFrom_iff (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (g : ℤ → (Fin n → ℝ) → Fin n → ℝ)
    (t₀ : ℝ) (k₀ : ℤ) (xstar : Fin n → ℝ) :
    (IsEquilibriumFrom f t₀ xstar ↔ ∀ t, t₀ ≤ t → f t xstar = 0) ∧
    (IsDTEquilibriumFrom g k₀ xstar ↔ ∀ t, k₀ ≤ t → g t xstar = xstar) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `l09:pro:shift` (part: continuous time) If `x*` is an equilibrium of `ẋ = f(t, x)` and
`z = x - x*`, then `ż = g(t, z)` with `g(t, z) = f(t, z + x*)`, and `z = 0` is an equilibrium of
the new system.
DECISION: "`z` satisfies `ż = g(t, z)`" is pointwise: wherever `x` has derivative `f(t, x(t))`
(within any set of times `S`), `z` has derivative `g(t, z(t))`. -/
theorem isEquilibriumFrom_shift (f : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t₀ : ℝ) (xstar : Fin n → ℝ)
    (h : IsEquilibriumFrom f t₀ xstar) :
    let g : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t z => f t (z + xstar)
    IsEquilibriumFrom g t₀ 0 ∧
    ∀ (x : ℝ → Fin n → ℝ) (S : Set ℝ) (t : ℝ), HasDerivWithinAt x (f t (x t)) S t →
      HasDerivWithinAt (fun s => x s - xstar) (g t (x t - xstar)) S t := by
  intro g
  refine ⟨fun t ht => ?_, fun x S t hx => ?_⟩
  · change f t (0 + xstar) = 0
    rw [zero_add]; exact h t ht
  · simpa [g] using hx.sub_const xstar

/-- `l09:pro:shift` (part: discrete time) The same in discrete time with
`g(t, z) = f(t, z + x*) - x*`.
DECISION: integer times; pointwise in `t`. -/
theorem isDTEquilibriumFrom_shift (f : ℤ → (Fin n → ℝ) → Fin n → ℝ) (t₀ : ℤ) (xstar : Fin n → ℝ)
    (h : IsDTEquilibriumFrom f t₀ xstar) :
    let g : ℤ → (Fin n → ℝ) → Fin n → ℝ := fun t z => f t (z + xstar) - xstar
    IsDTEquilibriumFrom g t₀ 0 ∧
    ∀ (x : ℤ → Fin n → ℝ) (t : ℤ), x (t + 1) = f t (x t) →
      x (t + 1) - xstar = g t (x t - xstar) := by
  intro g
  refine ⟨fun t ht => ?_, fun x t hx => ?_⟩
  · simp only [g, zero_add, h t ht, sub_self]
  · simp only [g, sub_add_cancel, hx]

/-- Helper (no book label, l09:standing:169): solutions of `ẋ = f(x)` on `[0, ∞)` inside `D` are
unique when `f` is locally Lipschitz on `D`. -/
theorem IsODESolutionOn.eq_of_locallyLipschitzOn {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {x y : ℝ → Fin n → ℝ} (hf : LocallyLipschitzOn D f)
    (hx : IsODESolutionOn f D (Set.Ici 0) x) (hy : IsODESolutionOn f D (Set.Ici 0) y)
    (h0 : x 0 = y 0) : ∀ t, 0 ≤ t → x t = y t := by
  intro T hT
  have hxc : ContinuousOn x (Set.Icc 0 T) := fun s hs =>
    ((hx s hs.1).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hyc : ContinuousOn y (Set.Icc 0 T) := fun s hs =>
    ((hy s hs.1).2.continuousWithinAt).mono Set.Icc_subset_Ici_self
  set K := x '' Set.Icc 0 T ∪ y '' Set.Icc 0 T
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  have hKD : K ⊆ D := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (hx s hs.1).1
    · exact (hy s hs.1).1
  obtain ⟨C, hC⟩ := (hf.mono hKD).exists_lipschitzOnWith_of_compact hK
  have h := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => K)
    (fun _ _ => hC) hxc
    (fun s hs => (hx s hs.1).2.mono (Set.Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inl ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩) hyc
    (fun s hs => (hy s hs.1).2.mono (Set.Ici_subset_Ici.2 hs.1))
    (fun s hs => Or.inr ⟨s, Set.Ico_subset_Icc_self hs, rfl⟩) h0
  exact h ⟨hT, le_rfl⟩

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Integrals
import LinearSystems.Model.LTI
import LinearSystems.OptimalControl.Riccati
import LinearSystems.Foundations.Spectrum
import LinearSystems.Structure.Stabilizability
import LinearSystems.Structure.Observability
import LinearSystems.OptimalControl.LQRInfinite

/-!
# LQRContinuous

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 22 statements (`LinearSystemsBook/Ch22.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `lqrValueCT` (book l22:thm:finite, l22:thm:care; module
`OptimalControl/LQRContinuous`): the least continuous-time LQR cost-to-go from state `z` at time
`t` over `[t, T]`, `inf_u ∫_t^T (xᵀQx + uᵀRu) ds + x(T)ᵀQ_f x(T)`, over piecewise-continuous
inputs and the trajectories of `ẋ = Ax + Bu` from `x(t) = z`.
DECISION: inputs are the approved `IsPiecewiseContinuous t u`, trajectories the approved
`IsCTSolutionOn A B t u x` (on `[t, ∞)`; only `[t, T]` enters the cost); the infimum is a real
`sInf` (meaningful for `t ≤ T` and nonnegative weights, as Ch. 20's `lqrValue`). -/
noncomputable def lqrValueCT (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (T t : ℝ) (z : Fin n → ℝ) :
    ℝ :=
  sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous t u ∧
    IsCTSolutionOn A B t u x ∧ x t = z ∧
    c = (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T)}

/-- Dictionary entry `ihlqrCostCT` (book l22:def:infinite;
module `OptimalControl/LQRContinuous`): the
continuous-time infinite-horizon cost `J(u) = ∫_0^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t)) dt`, in `EReal`, as
the supremum over `T ≥ 0` of `∫_0^T`.
DECISION: as Ch. 21's `ihlqrCost` (`⊤` when the integral diverges; no junk value). -/
noncomputable def ihlqrCostCT (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : EReal :=
  ⨆ T : Set.Ici (0 : ℝ),
    (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)

/-- Dictionary entry `ihlqrValueCT` (book l22:def:infinite;
module `OptimalControl/LQRContinuous`): the
value function `V(z) = inf_u J(u)` subject to `x(0) = z`, in `EReal`, over piecewise-continuous
inputs on `[0, ∞)` and their trajectories (approved `IsCTSolutionOn` from `0`). -/
noncomputable def ihlqrValueCT (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) : EReal :=
  sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
    IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧ c = ihlqrCostCT Q R x u}

/-- Dictionary entry `IsRiccatiDESolution` (book l22:lem:square, l22:thm:finite; module
`OptimalControl/LQRContinuous`): `P` solves the Riccati differential equation
`-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP` on `[t₁, T]`: `P` is continuous on `[t₁, T]` and has that
derivative within `[t₁, T]` at every point (one-sided at the ends).
DECISION: a continuous `P` with this derivative is continuously differentiable on `[t₁, T]`; the
terminal condition `P(T) = Q_f` and symmetry are stated separately where the book uses them. -/
def IsRiccatiDESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (t₁ T : ℝ)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContinuousOn P (Set.Icc t₁ T) ∧ ∀ t ∈ Set.Icc t₁ T,
    HasDerivWithinAt P (-(Q + Aᵀ * P t + P t * A - P t * B * R⁻¹ * Bᵀ * P t)) (Set.Icc t₁ T) t

/-- Dictionary entry `IsCARESolution` (book l22:def:infinite;
module `OptimalControl/LQRContinuous`):
`P = Pᵀ` solves the continuous-time algebraic Riccati equation `AᵀP + PA - PBR⁻¹BᵀP + Q = 0`. -/
def IsCARESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0

/-- Helper (no book label, l22:pro:euler): the Euler step of the Riccati recursion, written
through `M(h) = R + h BᵀPB`. -/
lemma riccatiStep_euler_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (hh : h ≠ 0) (hM : IsUnit (R + h • (Bᵀ * P * B)).det) :
    riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P - P =
      h • (Q + Aᵀ * P + P * A + h • (Aᵀ * P * A) -
        (P * B + h • (Aᵀ * P * B)) * (R + h • (Bᵀ * P * B))⁻¹ * (Bᵀ * P + h • (Bᵀ * P * A))) := by
  have hR' : h • R + (h • B)ᵀ * P * (h • B) = h • (R + h • (Bᵀ * P * B)) := by
    simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  have hinv : (h • R + (h • B)ᵀ * P * (h • B))⁻¹ = h⁻¹ • (R + h • (Bᵀ * P * B))⁻¹ := by
    rw [hR']
    have := Matrix.inv_smul' (k := Units.mk0 h hh) (h := hM)
    rw [Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0] at this
    exact this
  unfold riccatiStep
  rw [hinv]
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub,
    smul_smul]
  simp only [Matrix.mul_assoc]
  match_scalars <;> field_simp
  ring

/-- Helper (no book label, l22:pro:euler): the resolvent identity
`M⁻¹ = R⁻¹ - h M⁻¹ N R⁻¹` for `M = R + hN`. -/
lemma inv_add_smul_eq {R N : Matrix (Fin m) (Fin m) ℝ} {h : ℝ} (hR : IsUnit R.det)
    (hM : IsUnit (R + h • N).det) :
    (R + h • N)⁻¹ = R⁻¹ - h • ((R + h • N)⁻¹ * N * R⁻¹) := by
  have e1 : (R + h • N)⁻¹ * (R + h • N) = 1 := Matrix.nonsing_inv_mul _ hM
  have e2 : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hR
  calc (R + h • N)⁻¹ = (R + h • N)⁻¹ * (R * R⁻¹) := by rw [e2, Matrix.mul_one]
    _ = ((R + h • N)⁻¹ * (R + h • N)) * R⁻¹ - h • ((R + h • N)⁻¹ * N * R⁻¹) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        abel
    _ = R⁻¹ - h • ((R + h • N)⁻¹ * N * R⁻¹) := by rw [e1, Matrix.one_mul]

/-- Helper (no book label, l22:def:infinite): `t ↦ g(t, x(t), u(t))` is integrable on every
`Ioc t₀ T` for continuous `g`, `x` continuous on `[t₀, ∞)` and `u` piecewise continuous. -/
lemma integrableOn_Ioc_comp_of_isPiecewiseContinuous {t₀ : ℝ} {x : ℝ → Fin n → ℝ}
    {u : ℝ → Fin m → ℝ} (hx : ContinuousOn x (Ici t₀)) (hu : IsPiecewiseContinuous t₀ u)
    {g : ℝ × (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hg : Continuous g) (T : ℝ) :
    IntegrableOn (fun t => g (t, x t, u t)) (Ioc t₀ T) := by
  have hxm : AEStronglyMeasurable x (volume.restrict (Ioc t₀ T)) :=
    (hx.mono fun t (ht : t ∈ Ioc t₀ T) => le_of_lt ht.1).aestronglyMeasurable measurableSet_Ioc
  have hum : AEStronglyMeasurable u (volume.restrict (Ioc t₀ T)) := by
    have := aestronglyMeasurable_Ioc_of_isPiecewiseContinuous hu T
    exact this
  have hm : AEStronglyMeasurable (fun t => g (t, x t, u t)) (volume.restrict (Ioc t₀ T)) :=
    hg.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk (hxm.prodMk hum))
  obtain ⟨Kx, hKx⟩ := (isCompact_Icc (a := t₀) (b := T)).exists_bound_of_continuousOn
    (hx.mono Icc_subset_Ici_self)
  obtain ⟨Ku, hKu⟩ := exists_norm_le_Icc_of_isPiecewiseContinuous hu T
  have hK : IsCompact (Icc t₀ T ×ˢ (Metric.closedBall (0 : Fin n → ℝ) Kx ×ˢ
      Metric.closedBall (0 : Fin m → ℝ) Ku)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc t₀ T)) := ⟨by simp⟩
  refine Integrable.of_bound hm M ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hM _ ?_
  exact ⟨Ioc_subset_Icc_self ht, mem_closedBall_zero_iff.mpr (hKx t (Ioc_subset_Icc_self ht)),
    mem_closedBall_zero_iff.mpr (hKu t (Ioc_subset_Icc_self ht))⟩

/-- Helper (no book label, l22:def:infinite): the LQR stage cost `xᵀQx + uᵀRu`. -/
lemma continuous_lqrStage (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun p : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
      p.2.1 ⬝ᵥ (Q *ᵥ p.2.1) + p.2.2 ⬝ᵥ (R *ᵥ p.2.2) := by
  fun_prop

/-- Helper (no book label, l22:def:infinite): the stage cost is interval integrable on
`[t₀, T]`. -/
lemma intervalIntegrable_lqrStage {t₀ : ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx : ContinuousOn x (Ici t₀)) (hu : IsPiecewiseContinuous t₀ u)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) {T : ℝ} (hT : t₀ ≤ T) :
    IntervalIntegrable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) volume t₀ T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (integrableOn_Ioc_comp_of_isPiecewiseContinuous hx hu (continuous_lqrStage Q R) T)

/-- Helper (no book label, l22:def:infinite): a real function monotone on `[0, ∞)` with limit
`L` has `EReal` supremum `L` over `T ≥ 0`. -/
lemma ereal_iSup_Ici_eq_of_tendsto {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 0)) {L : ℝ}
    (h : Tendsto f atTop (𝓝 L)) : ⨆ T : Ici (0 : ℝ), (f T : EReal) = L := by
  apply le_antisymm
  · refine iSup_le fun T => EReal.coe_le_coe_iff.mpr ?_
    exact ge_of_tendsto h (eventually_atTop.2 ⟨T, fun s hs => hf T.2 (T.2.trans hs) hs⟩)
  · refine le_of_tendsto ((continuous_coe_real_ereal.tendsto L).comp h)
      (eventually_atTop.2 ⟨0, fun T hT => ?_⟩)
    exact le_iSup_of_le (⟨T, hT⟩ : Ici (0 : ℝ)) le_rfl

/-- Helper (no book label, l22:def:infinite): an `EReal` supremum over `T ≥ 0` of reals that
exceed every bound is `⊤`. -/
lemma ereal_iSup_Ici_eq_top {f : ℝ → ℝ} (h : ∀ c : ℝ, ∃ T, 0 ≤ T ∧ c < f T) :
    ⨆ T : Ici (0 : ℝ), (f T : EReal) = ⊤ := by
  refine EReal.eq_top_iff_forall_lt _ |>.mpr fun c => ?_
  obtain ⟨T, hT, hc⟩ := h c
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hc)
    (le_iSup_of_le (⟨T, hT⟩ : Ici (0 : ℝ)) le_rfl)

/-- Helper (no book label, l22:def:infinite): the LQR stage cost is nonnegative. -/
lemma lqrStage_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  add_nonneg (quad_nonneg hQ x) (lqr_res_nonneg hR u)

/-- Helper (no book label, l22:def:infinite): for a nonnegative `f` integrable on every
`Ioc 0 T`, the `EReal` supremum of `∫_0^T f` is `∫_{[0,∞)} f` if `f` is integrable on `[0, ∞)`,
and `⊤` otherwise. -/
lemma ereal_iSup_integral_eq {f : ℝ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hfi : ∀ T, IntegrableOn f (Ioc 0 T)) :
    (IntegrableOn f (Ici 0) →
      ⨆ T : Ici (0 : ℝ), (((∫ t in (0 : ℝ)..T, f t) : ℝ) : EReal) =
        (((∫ t in Ici (0 : ℝ), f t) : ℝ) : EReal)) ∧
    (¬ IntegrableOn f (Ici 0) →
      ⨆ T : Ici (0 : ℝ), (((∫ t in (0 : ℝ)..T, f t) : ℝ) : EReal) = ⊤) := by
  have hmono : MonotoneOn (fun T => ∫ t in (0 : ℝ)..T, f t) (Ici 0) := by
    intro a ha b _ hab
    exact intervalIntegral.integral_mono_interval le_rfl ha hab
      (Eventually.of_forall fun t => hf0 t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hab)).mpr (hfi b))
  refine ⟨fun hint => ?_, fun hint => ?_⟩
  · rw [integral_Ici_eq_integral_Ioi]
    exact ereal_iSup_Ici_eq_of_tendsto hmono
      (intervalIntegral_tendsto_integral_Ioi 0
        ((integrableOn_Ici_iff_integrableOn_Ioi (f := f)).mp hint)
        tendsto_id)
  · refine ereal_iSup_Ici_eq_top (f := fun T => ∫ t in (0 : ℝ)..T, f t) fun c => ?_
    by_contra hcon
    push Not at hcon
    apply hint
    rw [integrableOn_Ici_iff_integrableOn_Ioi (f := f)]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := id) c 0 hfi tendsto_id
      (eventually_atTop.2 ⟨0, fun T hT => ?_⟩)
    have : (∫ x in (0 : ℝ)..id T, ‖f x‖) = ∫ x in (0 : ℝ)..T, f x := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    rw [this]; exact hcon T hT

/-- Helper (no book label, l22:pro:finitecost): for Hurwitz `F`, the homogeneous Lyapunov
equation `FᵀX + XF = 0` has only `X = 0` (no symmetry assumed). -/
lemma eq_zero_of_lyap_hom {F X : Matrix (Fin n) (Fin n) ℝ} (hF : IsHurwitz F)
    (h : Fᵀ * X + X * F = 0) : X = 0 := by
  have hconst : ∀ t, expm Fᵀ t * X * expm F t = X := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => expm Fᵀ s * X * expm F s) 0 s := by
      intro s
      have := hasDerivAt_expm_transpose_conj F X s
      rwa [h, Matrix.mul_zero, Matrix.zero_mul] at this
    have := is_const_of_deriv_eq_zero (f := fun s => expm Fᵀ s * X * expm F s)
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
    simpa [expm_zero] using this
  obtain ⟨K, β, hβ, hb⟩ := expm_transpose_conj_decay F hF X
  ext i j
  have hlim : Tendsto (fun t => K * Real.exp (-β * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => -β * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul K
  have hle : ∀ t, 0 ≤ t → |X i j| ≤ K * Real.exp (-β * t) := fun t ht => by
    simpa [hconst t] using hb t ht i j
  have : |X i j| ≤ 0 := ge_of_tendsto hlim (eventually_atTop.2 ⟨0, hle⟩)
  simpa using abs_nonpos_iff.mp this

/-- Helper (no book label, l22:pro:finitecost): for Hurwitz `F` and symmetric `W`, a solution of
`FᵀP + PF = -W` is symmetric. -/
lemma lyap_transpose_eq {F P W : Matrix (Fin n) (Fin n) ℝ} (hF : IsHurwitz F) (hW : Wᵀ = W)
    (h : Fᵀ * P + P * F = -W) : Pᵀ = P := by
  have ht : Fᵀ * Pᵀ + Pᵀ * F = -W := by
    have := congrArg Matrix.transpose h
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_neg, hW]
      at this
    rw [← this]; abel
  have key : Fᵀ * (Pᵀ - P) + (Pᵀ - P) * F = (Fᵀ * Pᵀ + Pᵀ * F) - (Fᵀ * P + P * F) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have := eq_zero_of_lyap_hom (X := Pᵀ - P) hF (by rw [key, ht, h, sub_self])
  exact sub_eq_zero.mp this

/-- Helper (no book label, l22:pro:finitecost): `xᵀQx + (Kx)ᵀR(Kx) = xᵀ(Q + KᵀRK)x`. -/
lemma stage_feedback_eq (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x) := by
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Kᵀ, Matrix.vecMul_transpose]

/-- Helper (no book label, l22:pro:finitecost): a trajectory of `u = Kx` is `e^{(A+BK)t}x(0)`. -/
lemma eq_expm_of_isCTSolutionOn_feedback {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x) :
    ∀ t, 0 ≤ t → x t = expm (A + B * K) t *ᵥ x 0 := by
  refine eq_expm_mulVec_of_isODESolutionOn fun t ht => ⟨mem_univ _, ?_⟩
  have hc : ContinuousWithinAt (fun t => K *ᵥ x t) (Ici 0) t :=
    (Matrix.mulVecLin K).continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
      (hx.1 t ht)
  convert hx.2 t ht hc using 1
  simp [Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Helper (no book label, l22:pro:finitecost): `e^{Ft}x₀` is a trajectory of `u = Kx`. -/
lemma isCTSolutionOn_expm_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    IsCTSolutionOn A B 0 (fun t => K *ᵥ (expm (A + B * K) t *ᵥ z))
      (fun t => expm (A + B * K) t *ᵥ z) := by
  refine ⟨((continuous_expm _).matrix_mulVec continuous_const).continuousOn, fun t _ _ => ?_⟩
  have := (isODESolutionOn_expm_mulVec (A + B * K) z t (by assumption)).2
  convert this using 1
  simp only [Matrix.mulVec_mulVec]
  rw [Matrix.add_mul, Matrix.add_mulVec, Matrix.mul_assoc]

/-- Helper (no book label, l22:pro:finitecost): a continuous input is piecewise continuous. -/
lemma isPiecewiseContinuous_of_continuous {ι : Type*} {t₀ : ℝ} {u : ℝ → ι → ℝ}
    (hu : Continuous u) : IsPiecewiseContinuous t₀ u :=
  fun _ => ⟨∅, fun _ _ _ => hu.continuousWithinAt, fun s hs => absurd hs (Finset.notMem_empty s)⟩

/-- Helper (no book label, l22:pro:finitecost): `W = Q + KᵀRK` is symmetric positive
semidefinite. -/
lemma feedbackWeight_posSemidef {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ) :
    (Q + Kᵀ * R * K).PosSemidef := by
  have := hR.posSemidef.conjTranspose_mul_mul_same K
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact hQ.add this

/-- Helper (no book label, l22:lem:square): `v ⬝ (M w) = (Mᵀ v) ⬝ w`. -/
lemma dotProduct_mulVec_eq_transpose {k l : ℕ} (v : Fin k → ℝ) (M : Matrix (Fin k) (Fin l) ℝ)
    (w : Fin l → ℝ) : v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose]

/-- Helper (no book label, l22:lem:square): the pointwise completion of squares along
`ẋ = Ax + Bu` for a symmetric `P` with `Ṗ = -(Q + AᵀP + PA - PBR⁻¹BᵀP)`. -/
lemma riccati_square_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) =
      (u + (R⁻¹ * Bᵀ * P) *ᵥ x) ⬝ᵥ (R *ᵥ (u + (R⁻¹ * Bᵀ * P) *ᵥ x)) -
        ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ
          ((-(Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P)) *ᵥ x + P *ᵥ (A *ᵥ x + B *ᵥ u))) := by
  have hRs : Rᵀ = R := transpose_eq_of_posSemidef hR.posSemidef
  have hRu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRi : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRs]
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRu
  set y := (R⁻¹ * Bᵀ * P) *ᵥ x with hy
  have hRy : R *ᵥ y = Bᵀ *ᵥ (P *ᵥ x) := by
    rw [hy, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.one_mul,
      mulVec_mulVec]
  have e1 : y ⬝ᵥ (R *ᵥ u) = (B *ᵥ u) ⬝ᵥ (P *ᵥ x) := by
    rw [dotProduct_mulVec_eq_transpose, hRs, hRy, dotProduct_comm, dotProduct_mulVec_eq_transpose,
      transpose_transpose]
  have e2 : u ⬝ᵥ (R *ᵥ y) = (B *ᵥ u) ⬝ᵥ (P *ᵥ x) := by
    rw [hRy, dotProduct_mulVec_eq_transpose, transpose_transpose]
  have e3 : y ⬝ᵥ (R *ᵥ y) = x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) := by
    rw [hRy, dotProduct_mulVec_eq_transpose y Bᵀ, transpose_transpose, hy, mulVec_mulVec,
      show P * B * R⁻¹ * Bᵀ * P = P * (B * (R⁻¹ * Bᵀ * P)) by simp only [Matrix.mul_assoc],
      ← mulVec_mulVec x P, dotProduct_mulVec_eq_transpose x P, hP, dotProduct_comm]
  have e4 : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_eq_transpose, transpose_transpose]
  have e5 : x ⬝ᵥ ((P * A) *ᵥ x) = (A *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_eq_transpose, hP, dotProduct_comm]
  have e6 : ∀ v : Fin n → ℝ, x ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ x) := fun v => by
    rw [dotProduct_mulVec_eq_transpose, hP, dotProduct_comm]
  simp only [mulVec_add, add_dotProduct, dotProduct_add, neg_mulVec, sub_mulVec, add_mulVec,
    dotProduct_neg, dotProduct_sub]
  rw [e1, e2, e3, e4, e5, e6 (A *ᵥ x), e6 (B *ᵥ u)]
  ring

/-- Helper (no book label, l22:lem:square): product rule for `f ⬝ g`. -/
lemma hasDerivAt_dotProduct_fun {k : ℕ} {f g : ℝ → Fin k → ℝ} {f' g' : Fin k → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => f r ⬝ᵥ g r) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  have := HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => (hasDerivAt_pi.1 hf i).fun_mul (hasDerivAt_pi.1 hg i)
  simpa only [dotProduct, Finset.sum_add_distrib] using this

/-- Helper (no book label, l22:lem:square, l22:lem:aresquare): the integrated completion of
squares on `[t₁, T]` for a symmetric `P` with `Ṗ = -(Q + AᵀP + PA - PBR⁻¹BᵀP)` inside. -/
lemma riccati_square_integral (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (hR : R.PosDef) {t₁ T : ℝ}
    (hT : t₁ ≤ T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (hPc : ContinuousOn P (Icc t₁ T))
    (hPd : ∀ t ∈ Ioo t₁ T,
      HasDerivAt P (-(Q + Aᵀ * P t + P t * A - P t * B * R⁻¹ * Bᵀ * P t)) t)
    (hsym : ∀ t ∈ Icc t₁ T, (P t)ᵀ = P t) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₁ u) (hx : IsCTSolutionOn A B t₁ u x) :
    (∫ t in t₁..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      x t₁ ⬝ᵥ (P t₁ *ᵥ x t₁) - x T ⬝ᵥ (P T *ᵥ x T) + ∫ t in t₁..T,
        (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) := by
  set sq : ℝ → ℝ := fun t =>
    (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) with hsq
  set st : ℝ → ℝ := fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) with hst
  -- a continuous extension of `P` off `[t₁, T]`
  set Pe : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => P (max t₁ (min t T)) with hPe
  have hmem : ∀ t, max t₁ (min t T) ∈ Icc t₁ T := fun t =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hPec : Continuous Pe :=
    hPc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hmem
  have hPeq : ∀ t ∈ Icc t₁ T, Pe t = P t := fun t ht => by
    simp only [hPe, min_eq_left ht.2, max_eq_right ht.1]
  have hsqi : IntervalIntegrable sq volume t₁ T := by
    have hg : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
        (q.2.2 + (R⁻¹ * Bᵀ * Pe q.1) *ᵥ q.2.1) ⬝ᵥ
          (R *ᵥ (q.2.2 + (R⁻¹ * Bᵀ * Pe q.1) *ᵥ q.2.1)) := by
      have hv : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
          q.2.2 + (R⁻¹ * Bᵀ * Pe q.1) *ᵥ q.2.1 :=
        continuous_snd.snd.add
          ((continuous_const.matrix_mul (hPec.comp continuous_fst)).matrix_mulVec
            continuous_snd.fst)
      exact hv.dotProduct (continuous_const.matrix_mulVec hv)
    have := integrableOn_Ioc_comp_of_isPiecewiseContinuous hx.1 hu hg T
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (this.congr_fun (fun t ht => ?_) measurableSet_Ioc)
    simp only [hsq, hPeq t (Ioc_subset_Icc_self ht)]
  have hsti : IntervalIntegrable st volume t₁ T := intervalIntegrable_lqrStage hx.1 hu Q R hT
  obtain ⟨S, hS, -⟩ := hu T
  have hFc : ContinuousOn (fun t => x t ⬝ᵥ (P t *ᵥ x t)) (Icc t₁ T) := by
    have hg : Continuous fun q : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ => q.1 ⬝ᵥ (q.2 *ᵥ q.1) :=
      continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
    exact fun t ht => hg.continuousAt.comp_continuousWithinAt (f := fun t => (x t, P t))
      (((hx.1.mono Icc_subset_Ici_self) t ht).prodMk (hPc t ht))
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => x t ⬝ᵥ (P t *ᵥ x t)) (fun t => sq t - st t) hT S.countable_toSet hFc
    (fun t ht => by
      have htI : t ∈ Icc t₁ T := Ioo_subset_Icc_self ht.1
      have hxd : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t :=
        (hx.2 t htI.1 (hS t htI ht.2)).hasDerivAt (Ici_mem_nhds ht.1.1)
      have hPx := (hasDerivWithinAt_mulVec (s := univ) (hPd t ht.1).hasDerivWithinAt
        hxd.hasDerivWithinAt).hasDerivAt Filter.univ_mem
      have := hasDerivAt_dotProduct_fun hxd hPx
      convert this using 1
      have hpt := riccati_square_pointwise A B Q R hR (P t) (hsym t htI) (x t) (u t)
      simp only [hsq, hst]
      linarith)
    (hsqi.sub hsti)
  rw [intervalIntegral.integral_sub hsqi hsti] at hFTC
  linarith

/-- Helper (no book label, l22:thm:finite): the forward Riccati vector field
`M ↦ Q + AᵀM + MA - MBR⁻¹BᵀM` (time-reversed Riccati differential equation). -/
noncomputable def ricF (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q + Aᵀ * M + M * A - M * B * R⁻¹ * Bᵀ * M

/-- Helper (no book label, l22:thm:finite): unfolding `ricF`. -/
lemma ricF_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ricF A B Q R M = Q + Aᵀ * M + M * A - M * B * R⁻¹ * Bᵀ * M := rfl

/-- Helper (no book label, l22:thm:finite): the forward Riccati field is locally Lipschitz. -/
lemma ricF_locallyLipschitzOn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (D : Set _) :
    LocallyLipschitzOn D (ricF A B Q R) := by
  have h : ricF A B Q R = fun M => Q + Aᵀ * M + M * A - M * (B * R⁻¹ * Bᵀ) * M := by
    funext M; simp only [ricF, Matrix.mul_assoc]
  have hc : ContDiff ℝ 1 (ricF A B Q R) := by
    rw [h]
    exact ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
      (contDiff_id.mul contDiff_const)).sub ((contDiff_id.mul contDiff_const).mul contDiff_id)
  exact (hc.locallyLipschitz).locallyLipschitzOn

/-- Helper (no book label, l22:thm:finite): a solution of the Riccati differential equation on
`[t₁, T]`, read backward from `T`, solves the forward equation `Ẇ = ricF W` on `[0, T - t₁]`. -/
lemma riccatiDE_forward {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ T : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) :
    ∀ τ ∈ Icc 0 (T - t₁), HasDerivWithinAt (fun τ => P (T - τ)) (ricF A B Q R (P (T - τ)))
      (Icc 0 (T - t₁)) τ := by
  intro τ hτ
  have hmaps : MapsTo (fun τ : ℝ => T - τ) (Icc 0 (T - t₁)) (Icc t₁ T) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hh : HasDerivWithinAt (fun τ : ℝ => T - τ) (-1) (Icc 0 (T - t₁)) τ :=
    ((hasDerivAt_id τ).const_sub T).hasDerivWithinAt
  have := (hP.2 (T - τ) (hmaps hτ)).scomp τ hh hmaps
  exact this.congr_deriv (by rw [ricF_def, neg_one_smul, neg_neg])

/-- Helper (no book label, l22:thm:finite): a forward solution on `[0, L]` read backward from
`T` solves the Riccati differential equation on `[T - L, T]`. -/
lemma riccatiDE_of_forward {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {L T : ℝ}
    {W : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ τ ∈ Icc 0 L, HasDerivWithinAt W (ricF A B Q R (W τ)) (Icc 0 L) τ) :
    IsRiccatiDESolution A B Q R (T - L) T (fun t => W (T - t)) := by
  have hmaps : MapsTo (fun t : ℝ => T - t) (Icc (T - L) T) (Icc 0 L) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd : ∀ t ∈ Icc (T - L) T, HasDerivWithinAt (fun t => W (T - t))
      (-(Q + Aᵀ * W (T - t) + W (T - t) * A - W (T - t) * B * R⁻¹ * Bᵀ * W (T - t)))
      (Icc (T - L) T) t := by
    intro t ht
    have hh : HasDerivWithinAt (fun t : ℝ => T - t) (-1) (Icc (T - L) T) t :=
      ((hasDerivAt_id t).const_sub T).hasDerivWithinAt
    have := (hW (T - t) (hmaps ht)).scomp t hh hmaps
    exact this.congr_deriv (by rw [ricF_def, neg_one_smul])
  exact ⟨fun t ht => (hd t ht).continuousWithinAt, hd⟩

/-- Helper (no book label, l22:thm:finite): uniqueness for the Riccati differential equation
with a given terminal value. -/
lemma riccatiDE_unique {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ T : ℝ}
    {P P' : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P)
    (hP' : IsRiccatiDESolution A B Q R t₁ T P') (hT : P T = P' T) :
    ∀ t ∈ Icc t₁ T, P t = P' t := by
  intro t ht
  have h := eqOn_Icc_of_locallyLipschitzOn (ricF_locallyLipschitzOn A B Q R univ)
    (fun τ hτ => ⟨mem_univ _, riccatiDE_forward hP τ hτ⟩)
    (fun τ hτ => ⟨mem_univ _, riccatiDE_forward hP' τ hτ⟩) (by simpa using hT)
  have := h ⟨by linarith [ht.2], by linarith [ht.1]⟩ (x := T - t)
  simpa using this

/-- Helper (no book label, l22:thm:finite): the transpose of a solution of the Riccati
differential equation is a solution. -/
lemma riccatiDE_transpose {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ = Q) (hR : Rᵀ = R)
    {t₁ T : ℝ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) :
    IsRiccatiDESolution A B Q R t₁ T (fun t => (P t)ᵀ) := by
  refine ⟨fun t ht => continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt
    (hP.1 t ht), fun t ht => ?_⟩
  have h := (hP.2 t ht)
  have hT : HasDerivWithinAt (fun t => (P t)ᵀ)
      (-(Q + Aᵀ * P t + P t * A - P t * B * R⁻¹ * Bᵀ * P t))ᵀ (Icc t₁ T) t :=
    (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv.hasFDerivAt
      |>.comp_hasDerivWithinAt t h
  convert hT using 1
  have hRi : R⁻¹ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hR]
  simp only [transpose_neg, transpose_sub, transpose_add, transpose_mul, transpose_transpose,
    hQ, hRi, Matrix.mul_assoc]
  abel

/-- `l22:pro:euler` For symmetric `P`, let `P⁻` be one step of the Riccati recursion of
l20:thm:riccati with `A_h = I + hA`, `B_h = hB`, `Q_h = hQ`, `R_h = hR`. Then
`(P⁻ - P)/h = Q + AᵀP + PA - PBR⁻¹BᵀP + hE(h)` with `E(h)` bounded as `h → 0`.
DECISION: `P⁻` is the approved `riccatiStep (1 + hA) (hB) (hQ) (hR) P`; `E(h)` is defined by the
displayed identity, so the claim is its boundedness: entrywise `|E(h)ᵢⱼ| ≤ C` for all
`0 < h < δ`, some `C` and `δ > 0` (as `h → 0⁺`, the Euler step size). -/
theorem riccatiStep_euler (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    let Pminus : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      riccatiStep (1 + h • A) (h • B) (h • Q) (h • R) P
    let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
      h⁻¹ • (h⁻¹ • (Pminus h - P) - (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P))
    ∃ C δ : ℝ, 0 < δ ∧ ∀ h, 0 < h → h < δ →
      h⁻¹ • (Pminus h - P) = Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + h • E h ∧
      ∀ i j, |E h i j| ≤ C := by
  intro Pminus E
  set N := Bᵀ * P * B with hN
  let Mi : ℝ → Matrix (Fin m) (Fin m) ℝ := fun h => (R + h • N)⁻¹
  let F : ℝ → Matrix (Fin n) (Fin n) ℝ := fun h =>
    Aᵀ * P * A + P * B * (Mi h * N * R⁻¹) * (Bᵀ * P) - Aᵀ * P * B * Mi h * (Bᵀ * P) -
      P * B * Mi h * (Bᵀ * P * A) - h • (Aᵀ * P * B * Mi h * (Bᵀ * P * A))
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp _hR.isUnit
  have hcM : Continuous fun h : ℝ => R + h • N := continuous_const.add (continuous_id.smul
    continuous_const)
  have hMi : ContinuousAt Mi 0 := by
    have hinv : ContinuousAt (Inv.inv : Matrix (Fin m) (Fin m) ℝ → _) (R + (0 : ℝ) • N) := by
      rw [zero_smul, add_zero]
      refine continuousAt_matrix_inv R ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hRdet.ne_zero
    exact hinv.comp (f := fun h : ℝ => R + h • N) hcM.continuousAt
  have hF : ContinuousAt F 0 := by
    have hc : ∀ (X : Matrix (Fin n) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ),
        ContinuousAt (fun h => X * Mi h * Y) 0 := fun X Y =>
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).continuousAt.comp
        (f := Mi) (g := fun Z => X * Z * Y) hMi
    have hc2 : ContinuousAt (fun h => P * B * (Mi h * N * R⁻¹) * (Bᵀ * P)) 0 :=
      ((continuous_const.matrix_mul ((continuous_id.matrix_mul continuous_const).matrix_mul
        continuous_const)).matrix_mul continuous_const).continuousAt.comp
        (f := Mi) (g := fun Z => P * B * (Z * N * R⁻¹) * (Bᵀ * P)) hMi
    exact (((continuousAt_const.add hc2).sub (hc _ _)).sub (hc _ _)).sub
      (continuousAt_id.smul (hc _ _))
  have hev1 : ∀ᶠ h in 𝓝 (0 : ℝ), IsUnit (R + h • N).det := by
    have : ContinuousAt (fun h : ℝ => (R + h • N).det) 0 := hcM.matrix_det.continuousAt
    have hne : ∀ᶠ h in 𝓝 (0 : ℝ), (R + h • N).det ≠ 0 :=
      this.eventually_ne (by simpa using hRdet.ne_zero)
    exact hne.mono fun h hh => isUnit_iff_ne_zero.mpr hh
  have hev2 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i j, |F h i j - F 0 i j| < 1 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hcij : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    have hij : ContinuousAt (fun h => F h i j) 0 := hcij.continuousAt.comp (f := F) hF
    have := hij.eventually (Metric.ball_mem_nhds (F 0 i j) one_pos)
    exact this.mono fun h hh => by simpa [Real.dist_eq] using hh
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  refine ⟨∑ i, ∑ j, |F 0 i j| + 1, δ, hδ, fun h hh0 hhδ => ?_⟩
  have hdist : dist h 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hh0]; exact hhδ
  obtain ⟨hMu, hclose⟩ := hball hdist
  have hne : h ≠ 0 := hh0.ne'
  have hstep := riccatiStep_euler_eq A B Q R P h hne hMu
  have hres := inv_add_smul_eq (N := N) (h := h) hRdet hMu
  have hEF : E h = F h := by
    change h⁻¹ • (h⁻¹ • (Pminus h - P) - _) = F h
    have hPm : Pminus h - P = _ := hstep
    rw [hPm, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have key : P * B * Mi h * (Bᵀ * P) =
        P * B * R⁻¹ * (Bᵀ * P) - h • (P * B * (Mi h * N * R⁻¹) * (Bᵀ * P)) := by
      change P * B * (R + h • N)⁻¹ * (Bᵀ * P) = _
      conv_lhs => rw [hres]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rfl
    have expand : (P * B + h • (Aᵀ * P * B)) * Mi h * (Bᵀ * P + h • (Bᵀ * P * A)) =
        P * B * Mi h * (Bᵀ * P) + h • (Aᵀ * P * B * Mi h * (Bᵀ * P) +
          P * B * Mi h * (Bᵀ * P * A)) + (h * h) • (Aᵀ * P * B * Mi h * (Bᵀ * P * A)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
        smul_smul]
      abel
    change h⁻¹ • (Q + Aᵀ * P + P * A + h • (Aᵀ * P * A) -
        (P * B + h • (Aᵀ * P * B)) * Mi h * (Bᵀ * P + h • (Bᵀ * P * A)) -
        (Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P)) = F h
    rw [expand, key]
    simp only [F, Matrix.mul_assoc]
    rw [← sub_eq_zero]
    match_scalars <;> field_simp
    all_goals ring
  refine ⟨?_, fun i j => ?_⟩
  · simp only [E]
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel
  · rw [hEF]
    have h1 := hclose i j
    have h2 : |F h i j| ≤ |F 0 i j| + 1 := by
      have := abs_sub_abs_le_abs_sub (F h i j) (F 0 i j); linarith
    have h3 : |F 0 i j| ≤ ∑ i, ∑ j, |F 0 i j| :=
      (Finset.single_le_sum (f := fun j => |F 0 i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, |F 0 i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    linarith

/-- `l22:lem:square` Let `P : [t₁, T] → ℝ^{n×n}` be continuously differentiable, symmetric, and
solve the Riccati differential equation on `[t₁, T]` with `P(T) = Q_f`. Then for every piecewise
continuous `u` and the trajectory from `x(t₁) = z`,
`∫_{t₁}^T (xᵀQx + uᵀRu) dt + x(T)ᵀQ_f x(T) = zᵀP(t₁)z + ∫_{t₁}^T (u + R⁻¹BᵀPx)ᵀR(u + R⁻¹BᵀPx) dt`.
DECISION: `t₁ ≤ T`; "continuously differentiable and satisfies the equation" is the
`IsRiccatiDESolution` (continuity plus the derivative on `[t₁, T]`); symmetry on `[t₁, T]`. -/
theorem riccatiDE_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (t₁ T : ℝ) (_hT : t₁ ≤ T)
    (P : ℝ → Matrix (Fin n) (Fin n) ℝ) (_hP : IsRiccatiDESolution A B Q R t₁ T P)
    (_hsym : ∀ t ∈ Set.Icc t₁ T, (P t)ᵀ = P t) (_hPT : P T = Qf)
    (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (_hu : IsPiecewiseContinuous t₁ u)
    (_hx : IsCTSolutionOn A B t₁ u x) (_hx₀ : x t₁ = z) :
    (∫ t in t₁..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t₁ *ᵥ z) + ∫ t in t₁..T,
        (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t)) := by
  have h := riccati_square_integral A B Q R _hR _hT P _hP.1
    (fun t ht => (_hP.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    _hsym x u _hu _hx
  rw [h, _hPT, _hx₀]; ring

/-- Helper (no book label, l22:thm:finite): `ẋ = F(r)x` with continuous `F` has a solution on
`ℝ` through any `(t, z)` (the state transition matrix of l08). -/
lemma exists_ltv_solution (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (hF : Continuous F) (t : ℝ)
    (z : Fin n → ℝ) : ∃ x : ℝ → Fin n → ℝ, x t = z ∧ ∀ r, HasDerivAt x (F r *ᵥ x r) r := by
  have hpc : IsPiecewiseContinuousOn univ F := isPiecewiseContinuousOn_of_continuousOn
    hF.continuousOn
  obtain ⟨-, -, hd⟩ := stm_global ordConnected_univ hpc (mem_univ t)
  refine ⟨fun r => stm F r t *ᵥ z, by simp [stm_self], fun r => ?_⟩
  have hX : HasDerivWithinAt (fun r => stm F r t) (F r * stm F r t) univ r :=
    hasDerivWithinAt_matrix_of_entries fun i j => by
      simpa [Matrix.mul_apply] using hd r (mem_univ r) hF.continuousWithinAt i j
  have := hasDerivWithinAt_mulVec hX (hasDerivWithinAt_const r univ z)
  rw [hasDerivWithinAt_univ] at this
  simpa [Matrix.mulVec_mulVec] using this

/-- Helper (no book label, l22:thm:finite): the continuous extension `P(clamp r)` of a matrix
function continuous on `[t₁, T]`. -/
lemma continuous_clampExt {t₁ T : ℝ} (hT : t₁ ≤ T) {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContinuousOn P (Icc t₁ T)) : Continuous fun r => P (max t₁ (min r T)) :=
  hP.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    fun _ => ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

/-- Helper (no book label, l22:thm:finite): the clamp extension agrees on `[t₁, T]`. -/
lemma clampExt_eq {t₁ T r : ℝ} (hr : r ∈ Icc t₁ T) (P : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    P (max t₁ (min r T)) = P r := by
  rw [min_eq_left hr.2, max_eq_right hr.1]

/-- Helper (no book label, l22:thm:finite): the feedback `u = -R⁻¹BᵀP(t)x` (with `P` frozen at
its end values off `[t₁, T]`) has a trajectory from any `(t, z)`; its input is continuous. -/
lemma exists_feedback_trajectory (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) {t₁ T : ℝ} (hT : t₁ ≤ T) {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContinuousOn P (Icc t₁ T)) (t : ℝ) (z : Fin n → ℝ) :
    ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous u ∧ IsCTSolutionOn A B t u x ∧
      x t = z ∧ ∀ r ∈ Icc t₁ T, u r = -(R⁻¹ * Bᵀ * P r) *ᵥ x r := by
  have hPe := continuous_clampExt hT hP
  set M : ℝ → Matrix (Fin m) (Fin n) ℝ := fun r => R⁻¹ * Bᵀ * P (max t₁ (min r T)) with hM
  have hMc : Continuous M := continuous_const.matrix_mul hPe
  obtain ⟨x, hx0, hx⟩ := exists_ltv_solution (fun r => A - B * M r)
    (continuous_const.sub (continuous_const.matrix_mul hMc)) t z
  have huc : Continuous fun r => -M r *ᵥ x r :=
    hMc.neg.matrix_mulVec (continuous_iff_continuousAt.2 fun r => (hx r).continuousAt)
  refine ⟨x, fun r => -M r *ᵥ x r, huc, ⟨fun r _ => (hx r).continuousAt.continuousWithinAt,
    fun r _ _ => ?_⟩, hx0, fun r hr => by simp only [hM, clampExt_eq hr]⟩
  have := (hx r).hasDerivWithinAt (s := Ici t)
  convert this using 1
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, sub_eq_add_neg]

/-- Helper (no book label, l22:thm:finite): a Riccati solution on `[t₁, T]` solves it on every
`[t, T] ⊆ [t₁, T]`. -/
lemma IsRiccatiDESolution.mono_left {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ t T : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) (ht : t₁ ≤ t) :
    IsRiccatiDESolution A B Q R t T P :=
  ⟨hP.1.mono (Icc_subset_Icc_left ht), fun r hr =>
    (hP.2 r ⟨ht.trans hr.1, hr.2⟩).mono (Icc_subset_Icc_left ht)⟩

/-- Helper (no book label, l22:thm:finite): the completed square `(u + R⁻¹BᵀPx)ᵀR(·)` is interval
integrable on `[t₁, T]` for `P` continuous there. -/
lemma intervalIntegrable_riccatiSquare (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) {t₁ T : ℝ} (hT : t₁ ≤ T) {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : ContinuousOn P (Icc t₁ T)) {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hx : ContinuousOn x (Ici t₁)) (hu : IsPiecewiseContinuous t₁ u) :
    IntervalIntegrable (fun t =>
      (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + (R⁻¹ * Bᵀ * P t) *ᵥ x t))) volume t₁ T := by
  have hPec := continuous_clampExt hT hP
  have hv : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
      q.2.2 + (R⁻¹ * Bᵀ * P (max t₁ (min q.1 T))) *ᵥ q.2.1 :=
    continuous_snd.snd.add
      ((continuous_const.matrix_mul (hPec.comp continuous_fst)).matrix_mulVec continuous_snd.fst)
  have := integrableOn_Ioc_comp_of_isPiecewiseContinuous hx hu
    (hv.dotProduct ((continuous_const (y := R)).matrix_mulVec hv)) T
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (this.congr_fun (fun t ht => ?_) measurableSet_Ioc)
  simp only [clampExt_eq (Ioc_subset_Icc_self ht)]

/-- Helper (no book label, l22:thm:finite): a nonnegative integrand with zero integral over
`[a, b]` vanishes at each of its points of continuity. -/
lemma eq_zero_of_integral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf0 : ∀ s ∈ Icc a b, 0 ≤ f s) (hfi : IntervalIntegrable f volume a b)
    (hint : ∫ s in a..b, f s = 0) {r : ℝ} (hr : r ∈ Icc a b)
    (hc : ContinuousWithinAt f (Icc a b) r) : f r = 0 := by
  by_contra hne
  have hpos : 0 < f r := lt_of_le_of_ne (hf0 r hr) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc (f r / 2) (half_pos hpos)
  set c := max a (r - δ / 2)
  set d := min b (r + δ / 2)
  have hcd : c < d := by
    rcases lt_or_eq_of_le hr.2 with h | h
    · exact max_lt (lt_min hab (by linarith [hr.1])) (lt_min (by linarith) (by linarith))
    · exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith [hr.1, h]) (by linarith))
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  have hpos' : 0 < ∫ s in c..d, f s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hfi.mono_set (by rw [uIcc_of_le hcd.le, uIcc_of_le hab.le]; exact hsub))
      (fun s hs => ?_) hcd
    have hsI : s ∈ Icc a b := hsub (Ioo_subset_Icc_self hs)
    have hd : dist s r < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, le_max_right a (r - δ / 2), min_le_right b (r + δ / 2)]
    have := hball hsI hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have hle : (∫ s in c..d, f s) ≤ ∫ s in a..b, f s :=
    intervalIntegral.integral_mono_interval hac hcd.le hdb
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hf0 s (Ioc_subset_Icc_self hs)) hfi
  linarith

/-- Helper (no book label, l22:thm:finite): with `P` solving the Riccati differential equation on
`[t₁, T]`, symmetric, `P(T) = Q_f`, the least cost-to-go from `z` at `t ∈ [t₁, T]` is `zᵀP(t)z`:
every input costs at least that much and the feedback `u = -R⁻¹BᵀPx` attains it. -/
lemma lqrValueCT_eq_of_riccatiDE (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {t₁ T : ℝ} (hT : t₁ ≤ T)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P)
    (hsym : ∀ t ∈ Icc t₁ T, (P t)ᵀ = P t) (hPT : P T = Qf) {t : ℝ} (ht : t ∈ Icc t₁ T)
    (z : Fin n → ℝ) :
    lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous t u →
      IsCTSolutionOn A B t u x → x t = z →
      (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
        z ⬝ᵥ (P t *ᵥ z) + ∫ s in t..T,
          (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s))) ∧
    ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous u ∧ IsCTSolutionOn A B t u x ∧
      x t = z ∧ (∀ r ∈ Icc t₁ T, u r = -(R⁻¹ * Bᵀ * P r) *ᵥ x r) ∧
      (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
        z ⬝ᵥ (P t *ᵥ z) := by
  have hPt := hP.mono_left ht.1
  have hsq : ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous t u →
      IsCTSolutionOn A B t u x → x t = z →
      (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
        z ⬝ᵥ (P t *ᵥ z) + ∫ s in t..T,
          (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s)) :=
    fun x u hu hx hx0 => riccatiDE_completion_of_squares A B Q Qf R hQ hQf hR t T ht.2 P hPt
      (fun s hs => hsym s ⟨ht.1.trans hs.1, hs.2⟩) hPT z x u hu hx hx0
  obtain ⟨x, u, huc, hx, hx0, hfb⟩ := exists_feedback_trajectory A B R hT hP.1 t z
  have hopt : (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t *ᵥ z) := by
    rw [hsq x u (isPiecewiseContinuous_of_continuous huc) hx hx0]
    have : (∫ s in t..T,
        (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s))) = 0 := by
      rw [← intervalIntegral.integral_zero (a := t) (b := T)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.2] at hs
      simp only [hfb s ⟨ht.1.trans hs.1, hs.2⟩, neg_mulVec, neg_add_cancel, zero_dotProduct]
    rw [this, add_zero]
  refine ⟨?_, hsq, x, u, huc, hx, hx0, hfb, hopt⟩
  refine IsLeast.csInf_eq ⟨⟨x, u, isPiecewiseContinuous_of_continuous huc, hx, hx0, hopt.symm⟩,
    ?_⟩
  rintro c ⟨x', u', hu', hx', hx0', rfl⟩
  rw [hsq x' u' hu' hx' hx0']
  have : 0 ≤ ∫ s in t..T,
      (u' s + (R⁻¹ * Bᵀ * P s) *ᵥ x' s) ⬝ᵥ (R *ᵥ (u' s + (R⁻¹ * Bᵀ * P s) *ᵥ x' s)) :=
    intervalIntegral.integral_nonneg ht.2 fun s _ => lqr_res_nonneg hR _
  linarith

/-- Helper (no book label, l22:thm:finite): an input attaining `zᵀP(t)z` from `(t, z)` agrees with
the feedback `-R⁻¹BᵀPx` on `[t, T]` outside a finite set. -/
lemma riccatiDE_optimal_eq_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {t₁ T : ℝ} (hT : t₁ ≤ T)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P)
    (hsym : ∀ t ∈ Icc t₁ T, (P t)ᵀ = P t) (hPT : P T = Qf) {t : ℝ} (ht : t ∈ Icc t₁ T)
    (htT : t < T) {z : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hu : IsPiecewiseContinuous t u) (hx : IsCTSolutionOn A B t u x) (hx0 : x t = z)
    (hcost : (∫ s in t..T, (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) + x T ⬝ᵥ (Qf *ᵥ x T) =
      z ⬝ᵥ (P t *ᵥ z)) :
    ∃ S : Finset ℝ, ∀ r ∈ Icc t T, r ∉ S → u r = -(R⁻¹ * Bᵀ * P r) *ᵥ x r := by
  have h := (lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ hQf hR hT hP hsym hPT ht z).2.1 x u hu hx
    hx0
  have hzero : (∫ s in t..T,
      (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * P s) *ᵥ x s))) = 0 := by
    linarith
  have hPc : ContinuousOn P (Icc t T) := hP.1.mono (Icc_subset_Icc_left ht.1)
  obtain ⟨S, hS, -⟩ := hu T
  refine ⟨S, fun r hr hrS => ?_⟩
  have hF : Continuous fun q : (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
      (q.1 + (R⁻¹ * Bᵀ * q.2.1) *ᵥ q.2.2) ⬝ᵥ (R *ᵥ (q.1 + (R⁻¹ * Bᵀ * q.2.1) *ᵥ q.2.2)) := by
    have hv : Continuous fun q : (Fin m → ℝ) × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) =>
        q.1 + (R⁻¹ * Bᵀ * q.2.1) *ᵥ q.2.2 :=
      continuous_fst.add ((continuous_const.matrix_mul continuous_snd.fst).matrix_mulVec
        continuous_snd.snd)
    exact hv.dotProduct ((continuous_const (y := R)).matrix_mulVec hv)
  have hcont := hF.continuousAt.comp_continuousWithinAt (f := fun s => (u s, P s, x s))
    (((hS r hr hrS).mono Icc_subset_Ici_self).prodMk
      ((hPc r hr).prodMk ((hx.1 r hr.1).mono Icc_subset_Ici_self)))
  have hg0 := eq_zero_of_integral_eq_zero htT (fun s _ => lqr_res_nonneg hR _)
    (intervalIntegrable_riccatiSquare B R ht.2 hPc hx.1 hu) hzero hr hcont
  have hv0 := (lqr_res_eq_zero hR _).mp hg0
  rw [neg_mulVec]
  exact eq_neg_of_add_eq_zero_left hv0

/-- Helper (no book label, l22:thm:finite): existence on `[0, L]` for a locally Lipschitz
autonomous field when every solution on `[0, a]`, `a ≤ L`, from `x₀` ends in a fixed compact
set (stepping with the uniform local existence time and gluing). -/
lemma exists_solution_Icc_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → E} (hf : LocallyLipschitzOn univ f) {K : Set E} (hK : IsCompact K)
    {x₀ : E} (hx₀ : x₀ ∈ K) {L : ℝ}
    (hconf : ∀ a ∈ Icc 0 L, ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 a, HasDerivWithinAt x (f (x t)) (Icc 0 a) t) → x a ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 L, HasDerivWithinAt x (f (x t)) (Icc 0 L) t := by
  obtain ⟨ε, hε, hloc⟩ := exists_forall_mem_exists_solution_Icc isOpen_univ hf hK (subset_univ K)
  have claim : ∀ k : ℕ, ∃ a, 0 ≤ a ∧ ((k : ℝ) * ε ≤ a ∨ L ≤ a) ∧ ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Icc 0 a, HasDerivWithinAt x (f (x t)) (Icc 0 a) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hloc x₀ hx₀ 0
      refine ⟨ε, hε.le, Or.inl (by simp [hε.le]), y, hy0, fun t ht => ?_⟩
      simpa using (hy t (by simpa using ht)).2
    | succ k ih =>
      obtain ⟨a, ha0, hka, x, hx0, hx⟩ := ih
      by_cases hLa : L ≤ a
      · exact ⟨a, ha0, Or.inr hLa, x, hx0, hx⟩
      · push Not at hLa
        have hka' : (k : ℝ) * ε ≤ a := hka.resolve_right (not_le.mpr hLa)
        have hxa : x a ∈ K := hconf a ⟨ha0, hLa.le⟩ x hx0 hx
        obtain ⟨y, hya, hy⟩ := hloc (x a) hxa a
        have hg := solution_Icc_glue (D := univ) ha0 hε.le
          (fun t ht => ⟨mem_univ _, hx t ht⟩) hy hya
        refine ⟨a + ε, by linarith, Or.inl (by push_cast; linarith), _, by simp [ha0, hx0],
          fun t ht => (hg t ht).2⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (L / ε)
  obtain ⟨a, ha0, hka, x, hx0, hx⟩ := claim k
  have hLa : L ≤ a := by
    rcases hka with h | h
    · have : L ≤ (k : ℝ) * ε := by rwa [div_le_iff₀ hε] at hk
      linarith
    · exact h
  exact ⟨x, hx0, fun t ht => (hx t ⟨ht.1, ht.2.trans hLa⟩).mono (Icc_subset_Icc_right hLa)⟩

/-- Helper (no book label, l22:thm:finite): the cost of `u = 0` from `z` over `[0, a]`. -/
noncomputable def zeroInputCost (A Q Qf : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..a, (expm A r *ᵥ z) ⬝ᵥ (Q *ᵥ (expm A r *ᵥ z))) +
    (expm A a *ᵥ z) ⬝ᵥ (Qf *ᵥ (expm A a *ᵥ z))

/-- Helper (no book label, l22:thm:finite): the zero-input cost is continuous in the horizon. -/
lemma continuous_zeroInputCost (A Q Qf : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    Continuous fun a => zeroInputCost A Q Qf a z := by
  have hx : Continuous fun r => expm A r *ᵥ z := (continuous_expm A).matrix_mulVec continuous_const
  have hg : Continuous fun r => (expm A r *ᵥ z) ⬝ᵥ (Q *ᵥ (expm A r *ᵥ z)) :=
    hx.dotProduct (continuous_const.matrix_mulVec hx)
  exact (intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0).add
    (hx.dotProduct (continuous_const.matrix_mulVec hx))

/-- Helper (no book label, l22:thm:finite): a priori bounds for the Riccati differential equation
on `[0, a]` with `P(a) = Q_f`: `P(0)` is symmetric and `0 ≤ zᵀP(0)z ≤` the zero-input cost. -/
lemma riccatiDE_quad_bounds (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {a : ℝ} (ha : 0 ≤ a)
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R 0 a P) (hPa : P a = Qf) :
    (∀ t ∈ Icc 0 a, (P t)ᵀ = P t) ∧
      ∀ z, 0 ≤ z ⬝ᵥ (P 0 *ᵥ z) ∧ z ⬝ᵥ (P 0 *ᵥ z) ≤ zeroInputCost A Q Qf a z := by
  have hQs := transpose_eq_of_posSemidef hQ
  have hQfs := transpose_eq_of_posSemidef hQf
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hsym : ∀ t ∈ Icc 0 a, (P t)ᵀ = P t :=
    riccatiDE_unique (riccatiDE_transpose hQs hRs hP) hP (by simp [hPa, hQfs])
  refine ⟨hsym, fun z => ?_⟩
  obtain ⟨-, hsq, x, u, -, -, -, -, hopt⟩ :=
    lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ hQf hR ha hP hsym hPa (t := 0) ⟨le_rfl, ha⟩ z
  constructor
  · rw [← hopt]
    exact add_nonneg (intervalIntegral.integral_nonneg ha fun s _ => lqrStage_nonneg hQ hR _ _)
      (quad_nonneg hQf _)
  · have hsol : IsCTSolutionOn A B 0 (fun _ => (0 : Fin m → ℝ)) (fun r => expm A r *ᵥ z) := by
      refine ⟨((continuous_expm A).matrix_mulVec continuous_const).continuousOn,
        fun t ht _ => ?_⟩
      have := (isODESolutionOn_expm_mulVec A z t ht).2
      simpa using this
    have h0 := hsq _ _ (isPiecewiseContinuous_of_continuous continuous_const) hsol
      (by simp [expm_zero])
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..a, ((fun _ => (0 : Fin m → ℝ)) s +
        (R⁻¹ * Bᵀ * P s) *ᵥ (expm A s *ᵥ z)) ⬝ᵥ (R *ᵥ ((fun _ => (0 : Fin m → ℝ)) s +
          (R⁻¹ * Bᵀ * P s) *ᵥ (expm A s *ᵥ z))) :=
      intervalIntegral.integral_nonneg ha fun s _ => lqr_res_nonneg hR _
    have hJ : zeroInputCost A Q Qf a z = (∫ s in (0 : ℝ)..a, ((expm A s *ᵥ z) ⬝ᵥ (Q *ᵥ
        (expm A s *ᵥ z)) + (fun _ => (0 : Fin m → ℝ)) s ⬝ᵥ (R *ᵥ (fun _ => (0 : Fin m → ℝ)) s))) +
        (expm A a *ᵥ z) ⬝ᵥ (Qf *ᵥ (expm A a *ᵥ z)) := by
      simp [zeroInputCost]
    linarith

/-- Helper (no book label, l22:thm:finite): a symmetric `X` with `0 ≤ zᵀXz ≤ J(z)` has entries
bounded by `J(eᵢ + eⱼ) + J(eᵢ) + J(eⱼ)`. -/
lemma abs_entry_le_of_quad_bounds {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X)
    {J : (Fin n → ℝ) → ℝ} (h : ∀ z, 0 ≤ z ⬝ᵥ (X *ᵥ z) ∧ z ⬝ᵥ (X *ᵥ z) ≤ J z) (i j : Fin n) :
    |X i j| ≤ J (Pi.single i 1 + Pi.single j 1) + J (Pi.single i 1) + J (Pi.single j 1) := by
  rw [polar_entry X hX i j, abs_le]
  obtain ⟨a1, b1⟩ := h (Pi.single i 1 + Pi.single j 1)
  obtain ⟨a2, b2⟩ := h (Pi.single i 1)
  obtain ⟨a3, b3⟩ := h (Pi.single j 1)
  constructor <;> linarith

/-- Helper (no book label, l22:thm:finite): the Riccati differential equation has a solution on
`[0, T]` with `P(T) = Q_f` (the a priori bounds keep the forward solution in a compact set). -/
lemma exists_riccatiDE_solution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {T : ℝ} (hT : 0 ≤ T) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P ∧ P T = Qf := by
  set G : ℝ → ℝ := fun a => ∑ i, ∑ j, (zeroInputCost A Q Qf a (Pi.single i 1 + Pi.single j 1) +
    zeroInputCost A Q Qf a (Pi.single i 1) + zeroInputCost A Q Qf a (Pi.single j 1)) with hG
  have hz : ∀ z, Continuous fun a => zeroInputCost A Q Qf a z := continuous_zeroInputCost A Q Qf
  have hGc : Continuous G := by simp only [hG]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    hGc.continuousOn
  -- entry bound for any `X` squeezed by the zero-input cost of some horizon `a ∈ [0, T]`
  have hbound : ∀ a ∈ Icc 0 (T), ∀ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ = X →
      (∀ z, 0 ≤ z ⬝ᵥ (X *ᵥ z) ∧ z ⬝ᵥ (X *ᵥ z) ≤ zeroInputCost A Q Qf a z) →
      ∀ i j, |X i j| ≤ C := by
    intro a ha X hX h i j
    have hD : ∀ i j, 0 ≤ zeroInputCost A Q Qf a (Pi.single i 1 + Pi.single j 1) +
        zeroInputCost A Q Qf a (Pi.single i 1) + zeroInputCost A Q Qf a (Pi.single j 1) :=
      fun i j => add_nonneg (add_nonneg ((h _).1.trans (h _).2) ((h _).1.trans (h _).2))
        ((h _).1.trans (h _).2)
    calc |X i j| ≤ _ := abs_entry_le_of_quad_bounds hX h i j
      _ ≤ ∑ j, (zeroInputCost A Q Qf a (Pi.single i 1 + Pi.single j 1) +
          zeroInputCost A Q Qf a (Pi.single i 1) + zeroInputCost A Q Qf a (Pi.single j 1)) :=
        Finset.single_le_sum (f := fun j => _) (fun j _ => hD i j) (Finset.mem_univ j)
      _ ≤ G a := Finset.single_le_sum (f := fun i => ∑ j, _)
          (fun i _ => Finset.sum_nonneg fun j _ => hD i j) (Finset.mem_univ i)
      _ ≤ C := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC a ha)
  set K : Set (Matrix (Fin n) (Fin n) ℝ) := {M | ∀ i j, |M i j| ≤ C} with hK
  have hKc : IsCompact K := by
    have : K = univ.pi fun _ : Fin n => univ.pi fun _ : Fin n => Icc (-C) C := by
      ext M
      simp only [hK, mem_ofPred_eq, abs_le]
      exact ⟨fun h i _ j _ => h i j, fun h i j => h i (mem_univ _) j (mem_univ _)⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hQfs := transpose_eq_of_posSemidef hQf
  have hQfK : Qf ∈ K := hbound 0 ⟨le_rfl, hT⟩ Qf hQfs fun z =>
    ⟨quad_nonneg hQf z, by simp [zeroInputCost, expm_zero]⟩
  have hconf : ∀ a ∈ Icc 0 (T), ∀ W : ℝ → Matrix (Fin n) (Fin n) ℝ, W 0 = Qf →
      (∀ t ∈ Icc 0 a, HasDerivWithinAt W (ricF A B Q R (W t)) (Icc 0 a) t) → W a ∈ K := by
    intro a ha W hW0 hW
    have hP : IsRiccatiDESolution A B Q R 0 a (fun t => W (a - t)) := by
      simpa using riccatiDE_of_forward (L := a) (T := a) hW
    obtain ⟨hsym, hq⟩ := riccatiDE_quad_bounds A B Q Qf R hQ hQf hR ha.1 hP (by simpa using hW0)
    have := hbound a ha (W a) (by simpa using hsym 0 ⟨le_rfl, ha.1⟩) (by simpa using hq)
    exact this
  obtain ⟨W, hW0, hW⟩ := exists_solution_Icc_of_bound (ricF_locallyLipschitzOn A B Q R univ)
    hKc hQfK hconf
  refine ⟨fun t => W (T - t), ?_, by simpa using hW0⟩
  simpa using riccatiDE_of_forward (L := T) (T := T) hW

/-- `l22:thm:finite` The Riccati differential equation `-Ṗ = Q + AᵀP + PA - PBR⁻¹BᵀP`,
`P(T) = Q_f`, has a unique solution on `[0, T]`, symmetric and positive semidefinite for every `t`.
The optimal input, unique up to its values at finitely many points, is `u(t) = K(t)x(t)`,
`K(t) = -R⁻¹BᵀP(t)`; `J⋆ = x₀ᵀP(0)x₀`, and the least cost-to-go from `z` at `t` is `zᵀP(t)z`.
DECISION: `T > 0` (the horizon of §22.1); uniqueness is equality on `[0, T]`; "the optimal input"
is the standing reading: an optimal trajectory from `x₀` with `u(t) = K(t)x(t)` on `[0, T]` exists,
and every optimal one agrees with `K(t)x(t)` on `[0, T]` outside a finite set; the minimum cost is
the `lqrValueCT`. -/
theorem lqrValueCT_riccatiDE (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (T : ℝ) (_hT : 0 < T)
    (x₀ : Fin n → ℝ) :
    ∃ P : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P ∧ P T = Qf ∧
      (∀ P' : ℝ → Matrix (Fin n) (Fin n) ℝ, IsRiccatiDESolution A B Q R 0 T P' → P' T = Qf →
        ∀ t ∈ Set.Icc 0 T, P' t = P t) ∧
      (∀ t ∈ Set.Icc 0 T, (P t).PosSemidef) ∧
      (∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = x₀ ∧
        (∀ t ∈ Set.Icc 0 T, u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀) ∧
      (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
        IsCTSolutionOn A B 0 u x → x 0 = x₀ →
        (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x T ⬝ᵥ (Qf *ᵥ x T) =
          lqrValueCT A B Q Qf R T 0 x₀ →
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T, t ∉ S → u t = -(R⁻¹ * Bᵀ * P t) *ᵥ x t) ∧
      lqrValueCT A B Q Qf R T 0 x₀ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ z, lqrValueCT A B Q Qf R T t z = z ⬝ᵥ (P t *ᵥ z) := by
  obtain ⟨P, hP, hPT⟩ := exists_riccatiDE_solution A B Q Qf R _hQ _hQf _hR _hT.le
  have hQs := transpose_eq_of_posSemidef _hQ
  have hQfs := transpose_eq_of_posSemidef _hQf
  have hRs := transpose_eq_of_posSemidef _hR.posSemidef
  have hsym : ∀ t ∈ Icc 0 T, (P t)ᵀ = P t :=
    riccatiDE_unique (riccatiDE_transpose hQs hRs hP) hP (by simp [hPT, hQfs])
  have hval := fun t (ht : t ∈ Icc 0 T) z =>
    lqrValueCT_eq_of_riccatiDE A B Q Qf R _hQ _hQf _hR _hT.le hP hsym hPT ht z
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, _hT.le⟩
  obtain ⟨hv0, -, x, u, huc, hx, hx0, hfb, hopt⟩ := hval 0 h0 x₀
  refine ⟨P, hP, hPT, fun P' hP' hP'T t ht => riccatiDE_unique hP' hP (hP'T.trans hPT.symm) t ht,
    fun t ht => psd_of_quad (hsym t ht) fun z => ?_,
    ⟨x, u, isPiecewiseContinuous_of_continuous huc, hx, hx0, fun t ht => hfb t ht,
      by rw [hopt, hv0]⟩,
    fun x' u' hu' hx' hx0' hc => ?_, hv0, fun t ht z => (hval t ht z).1⟩
  · obtain ⟨-, -, y, v, -, -, -, -, hopt'⟩ := hval t ht z
    rw [← hopt']
    exact add_nonneg (intervalIntegral.integral_nonneg ht.2 fun s _ => lqrStage_nonneg _hQ _hR _ _)
      (quad_nonneg _hQf _)
  · exact riccatiDE_optimal_eq_feedback A B Q Qf R _hQ _hQf _hR _hT.le hP hsym hPT h0 _hT hu' hx'
      hx0' (hc.trans hv0)

/-- `l22:def:infinite` For `ẋ = Ax + Bu`, `x(0) = x₀`, `Q ≥ 0`, `R > 0` and piecewise-continuous
`u` on `[0, ∞)`, `J(u) = ∫_0^∞ (xᵀQx + uᵀRu) dt`; `V(z) = inf_u J(u)` subject to `x(0) = z`; the
CARE is `AᵀP + PA - PBR⁻¹BᵀP + Q = 0` in `P = Pᵀ`, with gain `K = -R⁻¹BᵀP` and closed-loop matrix
`A + BK`.
DECISION: the `ihlqrCostCT` (stated: the supremum of `∫_0^T`, the integral's value when
`t ↦ xᵀQx + uᵀRu` is integrable on `[0, ∞)`, and `⊤` when it is not), `ihlqrValueCT` and
`IsCARESolution`, as their unfoldings; gain and closed-loop matrix are names. -/
theorem ihlqrCT_problem_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), ihlqrCostCT Q R x u =
      ⨆ T : Set.Ici (0 : ℝ),
        (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x →
      (MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0) →
        ihlqrCostCT Q R x u =
          (((∫ t in Set.Ici (0 : ℝ), (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
      (¬ MeasureTheory.IntegrableOn (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
          (Set.Ici 0) → ihlqrCostCT Q R x u = ⊤)) ∧
    (∀ z, ihlqrValueCT A B Q R z =
      sInf {c | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧
        IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧ c = ihlqrCostCT Q R x u}) ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ,
      IsCARESolution A B Q R P ↔ Pᵀ = P ∧ Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q = 0 := by
  refine ⟨fun _ _ => rfl, fun x u hu hx => ?_, fun _ => rfl, fun _ => Iff.rfl⟩
  exact ereal_iSup_integral_eq (fun t => lqrStage_nonneg _hQ _hR (x t) (u t))
    (fun T => integrableOn_Ioc_comp_of_isPiecewiseContinuous hx.1 hu (continuous_lqrStage Q R) T)

/-- `l22:pro:finitecost` Let `A + BK` be Hurwitz and `P_K` solve
`(A + BK)ᵀP_K + P_K(A + BK) = -(Q + KᵀRK)`. Then `P_K = P_Kᵀ ≥ 0` and `u = Kx` has cost
`J = x₀ᵀP_Kx₀`.
DECISION: `P_K` is any solution (unique for Hurwitz `A + BK`, Ch. 12); the cost is that of every
trajectory of `u = Kx` from `x₀`; the consequence is `finitecost_stabilizable`. -/
theorem ihlqrCostCT_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (_hK : IsHurwitz (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (_hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) :
    PK.PosSemidef ∧
    ∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ), IsCTSolutionOn A B 0 (fun t => K *ᵥ x t) x →
      x 0 = x₀ → ihlqrCostCT Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) := by
  have hW := feedbackWeight_posSemidef _hQ _hR K
  have hWs := transpose_eq_of_posSemidef hW
  have hsym := lyap_transpose_eq _hK hWs _hPK
  have hI := (integral_quadForm_expm_eq (A + B * K) PK (Q + Kᵀ * R * K) _hK hWs _hPK).1
  refine ⟨psd_of_quad hsym fun z => ?_, fun x₀ x hx hx0 => ?_⟩
  · rw [← (hI z).2]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => quad_nonneg hW _
  · have hxe := eq_expm_of_isCTSolutionOn_feedback hx
    let f : ℝ → ℝ := fun t => x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))
    let g : ℝ → ℝ := fun t =>
      (expm (A + B * K) t *ᵥ x₀) ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ (expm (A + B * K) t *ᵥ x₀))
    have hfg : EqOn f g (Ici 0) := fun t ht => by
      simp only [f, g]; rw [stage_feedback_eq, hxe t ht, hx0]
    have hgi : IntegrableOn g (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (f := g)).mpr (hI x₀).1
    have hfi : IntegrableOn f (Ici 0) := hgi.congr_fun hfg.symm measurableSet_Ici
    have h0 : ∀ t, 0 ≤ f t := fun t => lqrStage_nonneg _hQ _hR _ _
    have key := (ereal_iSup_integral_eq h0
      (fun T => hfi.mono_set fun _ (ht : _ ∈ Ioc 0 T) => le_of_lt ht.1)).1 hfi
    change (⨆ T : Ici (0 : ℝ), (((∫ t in (0 : ℝ)..T, f t) : ℝ) : EReal)) = _
    rw [key, setIntegral_congr_fun measurableSet_Ici hfg, integral_Ici_eq_integral_Ioi,
      (hI x₀).2]

/-- `l22:pro:finitecost` (part: consequence) If `(A, B)` is stabilizable then `V(z) < ∞` for every
`z`. -/
theorem ihlqrValueCT_lt_top_of_stabilizable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B) :
    ∀ z : Fin n → ℝ, ihlqrValueCT A B Q R z < ⊤ := by
  obtain ⟨K, hK⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).1.mp _hAB
  have hAS := isAsymptoticallyStable_linear_of_isHurwitz _ hK
  have hW := feedbackWeight_posSemidef _hQ _hR K
  obtain ⟨P1, h1⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + Kᵀ * R * K + 1) :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) _ hAS
      (Matrix.PosDef.posSemidef_add hW PosDef.one)).2.2.1⟩
  obtain ⟨P2, h2⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -1 :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) 1 hAS PosDef.one).2.2.1⟩
  have hPK : (A + B * K)ᵀ * (P1 - P2) + (P1 - P2) * (A + B * K) = -(Q + Kᵀ * R * K) := by
    have e : (A + B * K)ᵀ * (P1 - P2) + (P1 - P2) * (A + B * K) =
        ((A + B * K)ᵀ * P1 + P1 * (A + B * K)) - ((A + B * K)ᵀ * P2 + P2 * (A + B * K)) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e, h1, h2]; abel
  intro z
  have hsol := isCTSolutionOn_expm_feedback A B K z
  have hcost := (ihlqrCostCT_stateFeedback A B Q R _hQ _hR K hK _ hPK).2 z _ hsol
    (by simp [expm_zero])
  have hpc : IsPiecewiseContinuous 0 fun t => K *ᵥ (expm (A + B * K) t *ᵥ z) :=
    isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
  calc ihlqrValueCT A B Q R z ≤ ihlqrCostCT Q R (fun t => expm (A + B * K) t *ᵥ z)
        (fun t => K *ᵥ (expm (A + B * K) t *ᵥ z)) :=
      sInf_le ⟨_, _, hpc, hsol, by simp [expm_zero], rfl⟩
    _ < ⊤ := by rw [hcost]; exact EReal.coe_lt_top _

/-- `l22:lem:aresquare` Let `P = Pᵀ` solve the CARE and `K = -R⁻¹BᵀP`. For every `T > 0`, every
piecewise continuous `u` on `[0, T]` and the trajectory from `x(0) = z`,
`∫_0^T (xᵀQx + uᵀRu) dt = zᵀPz - x(T)ᵀPx(T) + ∫_0^T (u - Kx)ᵀR(u - Kx) dt`. -/
theorem care_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : IsCARESolution A B Q R P) :
    let K := -(R⁻¹ * Bᵀ * P)
    ∀ (T : ℝ), 0 < T → ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → x 0 = z →
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x T ⬝ᵥ (P *ᵥ x T) +
          ∫ t in (0 : ℝ)..T, (u t - K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t - K *ᵥ x t)) := by
  intro K T hT z x u hu hx hx0
  have h0 : Q + Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P = 0 := by rw [← _hP.2]; abel
  have h := riccati_square_integral A B Q R _hR hT.le (fun _ => P) continuousOn_const
    (fun t _ => by rw [h0, neg_zero]; exact hasDerivAt_const t P) (fun _ _ => _hP.1) x u hu hx
  simp only [K, neg_mulVec, sub_neg_eq_add]
  rw [h, hx0]

/-- Helper (no book label, l22:thm:care): a time shift of a solution of the Riccati differential
equation is a solution. -/
lemma IsRiccatiDESolution.shift {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {t₁ T : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} (hP : IsRiccatiDESolution A B Q R t₁ T P) (c : ℝ) :
    IsRiccatiDESolution A B Q R (t₁ - c) (T - c) (fun r => P (r + c)) := by
  have hmaps : MapsTo (fun r : ℝ => r + c) (Icc (t₁ - c) (T - c)) (Icc t₁ T) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hd : ∀ r ∈ Icc (t₁ - c) (T - c), HasDerivWithinAt (fun r => P (r + c))
      (-(Q + Aᵀ * P (r + c) + P (r + c) * A - P (r + c) * B * R⁻¹ * Bᵀ * P (r + c)))
      (Icc (t₁ - c) (T - c)) r := by
    intro r hr
    have hh : HasDerivWithinAt (fun r : ℝ => r + c) 1 (Icc (t₁ - c) (T - c)) r :=
      ((hasDerivAt_id r).add_const c).hasDerivWithinAt
    have := (hP.2 (r + c) (hmaps hr)).scomp r hh hmaps
    exact this.congr_deriv (one_smul _ _)
  exact ⟨fun r hr => (hd r hr).continuousWithinAt, hd⟩

/-- Helper (no book label, l22:thm:care): time invariance of the Riccati family with zero terminal
value: `P(t; T) = P(0; T - t)` for `0 ≤ t < T`. -/
lemma riccatiDE_family_shift {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = Qf) {T t : ℝ}
    (ht : 0 ≤ t) (htT : t < T) : Pf T t = Pf (T - t) 0 := by
  have h1 := ((hPf T (by linarith)).1.mono_left ht).shift t
  rw [sub_self] at h1
  have := riccatiDE_unique h1 (hPf (T - t) (by linarith)).1
    (by simp [(hPf T (by linarith)).2, (hPf (T - t) (by linarith)).2]) 0
    ⟨le_rfl, by linarith⟩
  simpa using this

/-- Helper (no book label, l22:thm:care): facts on the zero-terminal Riccati family at horizon
`T > 0`: symmetry, the lower bound `zᵀP(0; T)z ≤ ∫_0^T (xᵀQx + uᵀRu)` for every input, and its
attainment by the feedback. -/
lemma riccati_family_facts {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) {T : ℝ}
    (hT : 0 < T) :
    (∀ t ∈ Icc 0 T, (Pf T t)ᵀ = Pf T t) ∧
    (∀ z, lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (Pf T 0 *ᵥ z)) ∧
    (∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x → x 0 = z →
      z ⬝ᵥ (Pf T 0 *ᵥ z) ≤ ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) ∧
    ∀ z : Fin n → ℝ, ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), Continuous u ∧
      IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) = z ⬝ᵥ (Pf T 0 *ᵥ z) := by
  obtain ⟨hP, hPT⟩ := hPf T hT
  have hQs := transpose_eq_of_posSemidef hQ
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hsym : ∀ t ∈ Icc 0 T, (Pf T t)ᵀ = Pf T t :=
    riccatiDE_unique (riccatiDE_transpose hQs hRs hP) hP (by simp [hPT])
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hv := fun z => lqrValueCT_eq_of_riccatiDE A B Q 0 R hQ PosSemidef.zero hR hT.le hP hsym
    hPT h0 z
  refine ⟨hsym, fun z => (hv z).1, fun z x u hu hx hx0 => ?_, fun z => ?_⟩
  · have h := (hv z).2.1 x u hu hx hx0
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T,
        (u s + (R⁻¹ * Bᵀ * Pf T s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * Pf T s) *ᵥ x s)) :=
      intervalIntegral.integral_nonneg hT.le fun s _ => lqr_res_nonneg hR _
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h
    linarith
  · obtain ⟨-, -, x, u, huc, hx, hx0, -, hopt⟩ := hv z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at hopt
    exact ⟨x, u, huc, hx, hx0, hopt⟩

/-- Helper (no book label, l22:thm:care): a real-indexed family of symmetric matrices whose
quadratic forms increase and are bounded converges, to a symmetric limit above every member. -/
lemma exists_tendsto_of_quad_mono {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ T, 0 < T → (X T)ᵀ = X T)
    (hmono : ∀ z T₁ T₂, 0 < T₁ → T₁ ≤ T₂ → z ⬝ᵥ (X T₁ *ᵥ z) ≤ z ⬝ᵥ (X T₂ *ᵥ z))
    (hbdd : ∀ z, ∃ c, ∀ T, 0 < T → z ⬝ᵥ (X T *ᵥ z) ≤ c) :
    ∃ P, Tendsto X atTop (𝓝 P) ∧ Pᵀ = P ∧
      ∀ z, Tendsto (fun T => z ⬝ᵥ (X T *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) ∧
        ∀ T, 0 < T → z ⬝ᵥ (X T *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
  have hlim : ∀ z, ∃ c, Tendsto (fun T => z ⬝ᵥ (X T *ᵥ z)) atTop (𝓝 c) := by
    intro z
    obtain ⟨c, hc⟩ := hbdd z
    have hm : Monotone fun T => z ⬝ᵥ (X (max T 1) *ᵥ z) := fun a b hab =>
      hmono z _ _ (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max hab le_rfl)
    have hb : BddAbove (range fun T => z ⬝ᵥ (X (max T 1) *ᵥ z)) :=
      ⟨c, by rintro _ ⟨T, rfl⟩; exact hc _ (lt_of_lt_of_le one_pos (le_max_right _ _))⟩
    refine ⟨_, (tendsto_atTop_ciSup hm hb).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    rw [max_eq_left hT]
  choose c hc using hlim
  set P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (c (Pi.single i 1 + Pi.single j 1) - c (Pi.single i 1) - c (Pi.single j 1)) / 2 with hPdef
  have hX : Tendsto X atTop (𝓝 P) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := (((hc (Pi.single i 1 + Pi.single j 1)).sub (hc (Pi.single i 1))).sub
      (hc (Pi.single j 1))).div_const 2
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [polar_entry (X T) (hs T hT) i j]
  have hPs : Pᵀ = P := by
    ext i j
    simp only [hPdef, transpose_apply, of_apply]
    rw [add_comm (Pi.single j (1 : ℝ) : Fin n → ℝ)]
    ring
  have hq : ∀ z, Tendsto (fun T => z ⬝ᵥ (X T *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) := fun z =>
    ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).tendsto P).comp
      hX
  refine ⟨P, hX, hPs, fun z => ⟨hq z, fun T hT => ?_⟩⟩
  exact ge_of_tendsto (hq z) (eventually_atTop.2 ⟨T, fun T' hT' => hmono z T T' hT hT'⟩)

/-- Helper (no book label, l22:thm:care): `Π(τ) = P(0; τ)` solves the forward equation
`Π̇ = ricF Π` on `(0, ∞)`. -/
lemma riccati_family_hasDerivAt {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = Qf) {τ : ℝ}
    (hτ : 0 < τ) : HasDerivAt (fun s => Pf s 0) (ricF A B Q R (Pf τ 0)) τ := by
  set T := τ + 1
  have hT : 0 < T := by linarith
  have hg := riccatiDE_forward (hPf T hT).1 τ ⟨hτ.le, by simp; linarith⟩
  have hshift : ∀ s, 0 < s → s ≤ T → Pf T (T - s) = Pf s 0 := fun s hs hsT => by
    rw [riccatiDE_family_shift hPf (by linarith) (by linarith), sub_sub_cancel]
  rw [← hshift τ hτ (by linarith)]
  refine (hg.hasDerivAt (Icc_mem_nhds (by linarith) (by simp; linarith))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ (show τ < T by linarith)] with s hs
  exact (hshift s hs.1 hs.2.le).symm

/-- Helper (no book label, l22:thm:care): the limit of `P(0; T)` as `T → ∞` is a zero of the
Riccati field, i.e. solves the CARE. -/
lemma ricF_eq_zero_of_tendsto {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = Qf)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    ricF A B Q R P = 0 := by
  have hcont : Continuous (ricF A B Q R) :=
    continuousOn_univ.1 (ricF_locallyLipschitzOn A B Q R univ).continuousOn
  ext i j
  set f : ℝ → ℝ := fun s => Pf s 0 i j
  have hent : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j :=
    (continuous_apply j).comp (continuous_apply i)
  have hf' : ∀ s, 0 < s → HasDerivAt f (ricF A B Q R (Pf s 0) i j) s := fun s hs => by
    have := hasDerivWithinAt_entries_of_matrix
      ((riccati_family_hasDerivAt hPf hs).hasDerivWithinAt (s := univ)) i j
    exact this.hasDerivAt Filter.univ_mem
  have hZ : Tendsto (fun s => ricF A B Q R (Pf s 0) i j) atTop (𝓝 (ricF A B Q R P i j)) :=
    (hent.tendsto _).comp ((hcont.tendsto P).comp hP)
  have hfP : Tendsto f atTop (𝓝 (P i j)) := (hent.tendsto P).comp hP
  by_contra hne
  set Z := ricF A B Q R P i j
  have hε : 0 < |Z| / 2 := half_pos (abs_pos.mpr hne)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hZ.eventually (Metric.ball_mem_nhds _ hε)).and
    ((hfP.eventually (Metric.ball_mem_nhds _ (half_pos hε))).and (eventually_gt_atTop 0)))
  have ha := hs₀ s₀ le_rfl
  have hb := hs₀ (s₀ + 1) (by linarith)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun s => ricF A B Q R (Pf s 0) i j)
    (show s₀ < s₀ + 1 by linarith)
    (fun s hs => (hf' s (by linarith [ha.2.2, hs.1])).continuousAt.continuousWithinAt)
    (fun s hs => hf' s (by linarith [ha.2.2, hs.1]))
  have hξZ := (hs₀ ξ hξ.1.le).1
  have h1 := ha.2.1; have h2 := hb.2.1
  rw [Real.dist_eq] at hξZ h1 h2
  rw [hslope, add_sub_cancel_left, div_one] at hξZ
  have : |Z| < |Z| := by
    calc |Z| = |(f (s₀ + 1) - f s₀) - ((f (s₀ + 1) - f s₀) - Z)| := by ring_nf
      _ ≤ |f (s₀ + 1) - f s₀| + |(f (s₀ + 1) - f s₀) - Z| := abs_sub _ _
      _ < |Z| / 2 + |Z| / 2 := by
          gcongr
          · calc |f (s₀ + 1) - f s₀| = |(f (s₀ + 1) - P i j) - (f s₀ - P i j)| := by ring_nf
              _ ≤ |f (s₀ + 1) - P i j| + |f s₀ - P i j| := abs_sub _ _
              _ < |Z| / 2 / 2 + |Z| / 2 / 2 := add_lt_add h2 h1
              _ = |Z| / 2 := by ring
      _ = |Z| := by ring
  exact lt_irrefl _ this

/-- Helper (no book label, l22:thm:care): for Hurwitz `A + BK` the Lyapunov equation
`(A + BK)ᵀP + P(A + BK) = -(Q + KᵀRK)` has a solution. -/
lemma exists_lyap_feedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {K : Matrix (Fin m) (Fin n) ℝ} (hK : IsHurwitz (A + B * K)) :
    ∃ PK : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K) := by
  have hAS := isAsymptoticallyStable_linear_of_isHurwitz _ hK
  have hW := feedbackWeight_posSemidef hQ hR K
  obtain ⟨P1, h1⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + Kᵀ * R * K + 1) :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) _ hAS
      (Matrix.PosDef.posSemidef_add hW PosDef.one)).2.2.1⟩
  obtain ⟨P2, h2⟩ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (A + B * K)ᵀ * P + P * (A + B * K) = -1 :=
    ⟨_, (lyapunov_eq_solution_integral (A + B * K) 1 hAS PosDef.one).2.2.1⟩
  refine ⟨P1 - P2, ?_⟩
  have e : (A + B * K)ᵀ * (P1 - P2) + (P1 - P2) * (A + B * K) =
      ((A + B * K)ᵀ * P1 + P1 * (A + B * K)) - ((A + B * K)ᵀ * P2 + P2 * (A + B * K)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e, h1, h2]; abel

/-- Helper (no book label, l22:thm:care): over `[0, T]` a trajectory costs at most its
infinite-horizon cost. -/
lemma integral_le_ihlqrCostCT {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (((∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) ≤
      ihlqrCostCT Q R x u :=
  le_iSup_of_le (⟨T, hT⟩ : Ici (0 : ℝ)) le_rfl

/-- Helper (no book label, l22:thm:care): `zᵀP(0; T)z ≤ zᵀP_Kz` for every stabilizing `K` and
solution `P_K` of its Lyapunov equation. -/
lemma riccati_family_le_lyap {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : IsHurwitz (A + B * K)) {PK : Matrix (Fin n) (Fin n) ℝ}
    (hPK : (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K)) {T : ℝ} (hT : 0 < T)
    (z : Fin n → ℝ) : z ⬝ᵥ (Pf T 0 *ᵥ z) ≤ z ⬝ᵥ (PK *ᵥ z) := by
  have hsol := isCTSolutionOn_expm_feedback A B K z
  have hpc : IsPiecewiseContinuous 0 fun t => K *ᵥ (expm (A + B * K) t *ᵥ z) :=
    isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
  have hx0 : expm (A + B * K) 0 *ᵥ z = z := by simp [expm_zero]
  have h1 := (riccati_family_facts hQ hR hPf hT).2.2.1 z _ _ hpc hsol hx0
  have h2 := integral_le_ihlqrCostCT (Q := Q) (R := R) (fun t => expm (A + B * K) t *ᵥ z)
    (fun t => K *ᵥ (expm (A + B * K) t *ᵥ z)) hT.le
  rw [(ihlqrCostCT_stateFeedback A B Q R hQ hR K hK PK hPK).2 z _ hsol hx0,
    EReal.coe_le_coe_iff] at h2
  linarith

/-- Helper (no book label, l22:thm:care): a piecewise-continuous input from `t₀` is piecewise
continuous from any later `t₁`. -/
lemma IsPiecewiseContinuous.mono_start {ι : Type*} {t₀ t₁ : ℝ} {u : ℝ → ι → ℝ}
    (hu : IsPiecewiseContinuous t₀ u) (h : t₀ ≤ t₁) : IsPiecewiseContinuous t₁ u := by
  intro T
  obtain ⟨S, hc, hl⟩ := hu T
  refine ⟨S, fun t ht htS => (hc t ⟨h.trans ht.1, ht.2⟩ htS).mono (Ici_subset_Ici.2 h),
    fun s hs hsI => ⟨fun hs' => (hl s hs ⟨h.trans hsI.1, hsI.2⟩).1 (by linarith),
      (hl s hs ⟨h.trans hsI.1, hsI.2⟩).2⟩⟩

/-- Helper (no book label, l22:thm:care): a trajectory from `t₀` is a trajectory from any later
`T` at which the input is continuous. -/
lemma IsCTSolutionOn.restrict_start {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {t₀ T : ℝ} {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsCTSolutionOn A B t₀ u x)
    (h : t₀ ≤ T) (huT : ContinuousWithinAt u (Ici t₀) T) : IsCTSolutionOn A B T u x := by
  refine ⟨hx.1.mono (Ici_subset_Ici.2 h), fun t ht hc => ?_⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact (hx.2 T h huT).mono (Ici_subset_Ici.2 h)
  · have hca : ContinuousAt u t := (continuousWithinAt_iff_continuousAt (Ici_mem_nhds hlt)).1 hc
    exact (hx.2 t (h.trans ht) hca.continuousWithinAt).mono (Ici_subset_Ici.2 h)

/-- Helper (no book label, l22:thm:care): an input continuous on `[t₀, ∞)` is piecewise
continuous from `t₀`. -/
lemma isPiecewiseContinuous_of_continuousOn {ι : Type*} {t₀ : ℝ} {u : ℝ → ι → ℝ}
    (hu : ContinuousOn u (Ici t₀)) : IsPiecewiseContinuous t₀ u :=
  fun _ => ⟨∅, fun t ht _ => hu t ht.1, fun s hs => absurd hs (Finset.notMem_empty s)⟩

/-- Helper (no book label, l22:thm:care): for the limit `P` of `P(0; T)` (a positive
semidefinite CARE solution), every input costs at least `zᵀPz`, the feedback `-R⁻¹BᵀPx` costs
exactly `zᵀPz`, and `V(z) = zᵀPz`. -/
lemma care_limit_value {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    {P : Matrix (Fin n) (Fin n) ℝ} (hpsd : P.PosSemidef) (hcare : IsCARESolution A B Q R P)
    (hq : ∀ z, Tendsto (fun T => z ⬝ᵥ (Pf T 0 *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z)))) :
    (∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
      IsCTSolutionOn A B 0 u x → x 0 = z → ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) ≤ ihlqrCostCT Q R x u) ∧
    (∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x → x 0 = z →
      ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
    ∀ z, ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
  have hlow : ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
      IsPiecewiseContinuous 0 u → IsCTSolutionOn A B 0 u x → x 0 = z →
      ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) ≤ ihlqrCostCT Q R x u := by
    intro z x u hu hx hx0
    refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp (hq z)) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (EReal.coe_le_coe_iff.mpr
      ((riccati_family_facts hQ hR hPf hT).2.2.1 z x u hu hx hx0)).trans
      (integral_le_ihlqrCostCT x u hT.le)
  have hfb : ∀ (z : Fin n → ℝ) (x : ℝ → Fin n → ℝ),
      IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x → x 0 = z →
      ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
    intro z x hx hx0
    have hpc : IsPiecewiseContinuous 0 fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t :=
      isPiecewiseContinuous_of_continuousOn
        (continuous_const.matrix_mulVec continuous_id |>.comp_continuousOn hx.1)
    refine le_antisymm (iSup_le fun T => ?_) (hlow z x _ hpc hx hx0)
    rw [EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ T from T.2) with h | h
    · rw [← h, intervalIntegral.integral_same]; exact quad_nonneg hpsd z
    · have hsq := care_completion_of_squares A B Q R hQ hR P hcare T h z x _ hpc hx hx0
      simp only [sub_self, zero_dotProduct, intervalIntegral.integral_zero, add_zero] at hsq
      rw [hsq]
      linarith [quad_nonneg hpsd (x T)]
  refine ⟨hlow, hfb, fun z => ?_⟩
  obtain hsol := isCTSolutionOn_expm_feedback A B (-(R⁻¹ * Bᵀ * P)) z
  have hpc : IsPiecewiseContinuous 0
      fun t => -(R⁻¹ * Bᵀ * P) *ᵥ (expm (A + B * -(R⁻¹ * Bᵀ * P)) t *ᵥ z) :=
    isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
  have hx0 : expm (A + B * -(R⁻¹ * Bᵀ * P)) 0 *ᵥ z = z := by simp [expm_zero]
  refine IsLeast.csInf_eq ⟨⟨_, _, hpc, hsol, hx0, (hfb z _ hsol hx0).symm⟩, ?_⟩
  rintro c ⟨x, u, hu, hx, hx0', rfl⟩
  exact hlow z x u hu hx hx0'

/-- Helper (no book label, l22:thm:care): an optimal input for the limit `P` agrees with
`-R⁻¹BᵀPx` on every `[0, T']` outside a finite set. -/
lemma care_limit_optimal_unique {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) {Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    {P : Matrix (Fin n) (Fin n) ℝ} (hcare : IsCARESolution A B Q R P)
    (hq : ∀ z, Tendsto (fun T => z ⬝ᵥ (Pf T 0 *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))))
    {z : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuous 0 u)
    (hx : IsCTSolutionOn A B 0 u x) (hx0 : x 0 = z)
    (hopt : ihlqrCostCT Q R x u = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) (T' : ℝ) :
    ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t := by
  set a := max T' 0
  obtain ⟨S₁, hS₁, -⟩ := hu (a + 1)
  obtain ⟨T, hT, hTS⟩ := (Ioo_infinite (show a < a + 1 by linarith)).exists_notMem_finset S₁
  have ha0 : 0 ≤ a := le_max_right _ _
  have hTpos : 0 < T := by linarith [hT.1]
  have huT : ContinuousWithinAt u (Ici 0) T := hS₁ T ⟨hTpos.le, hT.2.le⟩ hTS
  set K := -(R⁻¹ * Bᵀ * P) with hK
  set g : ℝ → ℝ := fun t => (u t - K *ᵥ x t) ⬝ᵥ (R *ᵥ (u t - K *ᵥ x t)) with hg
  have hsq : (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) =
      z ⬝ᵥ (P *ᵥ z) - x T ⬝ᵥ (P *ᵥ x T) + ∫ t in (0 : ℝ)..T, g t :=
    care_completion_of_squares A B Q R hQ hR P hcare T hTpos z x u hu hx hx0
  -- the tail bound from the finite-horizon values started at `T`
  have htail : ∀ T₂, T < T₂ → (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
      x T ⬝ᵥ (Pf (T₂ - T) 0 *ᵥ x T) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro T₂ hT₂
    have hT₂0 : 0 < T₂ := by linarith
    obtain ⟨hP₂, hP₂T⟩ := hPf T₂ hT₂0
    have hv := (lqrValueCT_eq_of_riccatiDE A B Q 0 R hQ PosSemidef.zero hR hT₂0.le hP₂
      (riccati_family_facts hQ hR hPf hT₂0).1 hP₂T (t := T) ⟨hTpos.le, hT₂.le⟩ (x T)).2.1 x u
      (hu.mono_start hTpos.le) (hx.restrict_start hTpos.le huT) rfl
    simp only [zero_mulVec, dotProduct_zero, add_zero] at hv
    have hnn : 0 ≤ ∫ s in T..T₂,
        (u s + (R⁻¹ * Bᵀ * Pf T₂ s) *ᵥ x s) ⬝ᵥ (R *ᵥ (u s + (R⁻¹ * Bᵀ * Pf T₂ s) *ᵥ x s)) :=
      intervalIntegral.integral_nonneg hT₂.le fun s _ => lqr_res_nonneg hR _
    rw [riccatiDE_family_shift hPf hTpos.le hT₂] at hv
    have hint := intervalIntegrable_lqrStage hx.1 hu Q R hT₂0.le
    have h1 : uIcc 0 T ⊆ uIcc 0 T₂ := by
      rw [uIcc_of_le hTpos.le, uIcc_of_le hT₂0.le]; exact Icc_subset_Icc le_rfl hT₂.le
    have h2 : uIcc T T₂ ⊆ uIcc 0 T₂ := by
      rw [uIcc_of_le hT₂.le, uIcc_of_le hT₂0.le]; exact Icc_subset_Icc hTpos.le le_rfl
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set h1)
      (hint.mono_set h2)
    have hle := integral_le_ihlqrCostCT (Q := Q) (R := R) x u hT₂0.le
    rw [hopt, EReal.coe_le_coe_iff] at hle
    linarith
  have hsub : Tendsto (fun T₂ : ℝ => T₂ - T) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
  have hlimT : Tendsto (fun T₂ => x T ⬝ᵥ (Pf (T₂ - T) 0 *ᵥ x T)) atTop
      (𝓝 (x T ⬝ᵥ (P *ᵥ x T))) := (hq (x T)).comp hsub
  have hbound : (∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
      x T ⬝ᵥ (P *ᵥ x T) ≤ z ⬝ᵥ (P *ᵥ z) :=
    le_of_tendsto (tendsto_const_nhds.add hlimT) (eventually_gt_atTop T |>.mono htail)
  have hgnn : ∀ t ∈ Icc 0 T, 0 ≤ g t := fun t _ => lqr_res_nonneg hR _
  have hzero : ∫ t in (0 : ℝ)..T, g t = 0 :=
    le_antisymm (by linarith) (intervalIntegral.integral_nonneg hTpos.le hgnn)
  have hF : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) =>
      (q.2.2 - K *ᵥ q.2.1) ⬝ᵥ (R *ᵥ (q.2.2 - K *ᵥ q.2.1)) := by
    have hv : Continuous fun q : ℝ × (Fin n → ℝ) × (Fin m → ℝ) => q.2.2 - K *ᵥ q.2.1 :=
      continuous_snd.snd.sub (continuous_const.matrix_mulVec continuous_snd.fst)
    exact hv.dotProduct ((continuous_const (y := R)).matrix_mulVec hv)
  have hgi : IntervalIntegrable g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTpos.le).mpr
      (integrableOn_Ioc_comp_of_isPiecewiseContinuous hx.1 hu hF T)
  obtain ⟨S, hS, -⟩ := hu T
  refine ⟨S, fun t ht htS => ?_⟩
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans ((le_max_left _ _).trans hT.1.le)⟩
  have hcont : ContinuousWithinAt g (Icc 0 T) t :=
    hF.continuousAt.comp_continuousWithinAt (f := fun s => (s, x s, u s))
      (continuousWithinAt_id.prodMk (((hx.1 t htT.1).mono Icc_subset_Ici_self).prodMk
        ((hS t htT htS).mono Icc_subset_Ici_self)))
  have hg0 := eq_zero_of_integral_eq_zero hTpos hgnn hgi hzero htT hcont
  exact sub_eq_zero.mp ((lqr_res_eq_zero hR _).mp hg0)

/-- `l22:thm:care` Let `(A, B)` be stabilizable; for `T > 0` let `P(·; T)` solve the Riccati
differential equation on `[0, T]` with `P(T; T) = 0`, and `Π(T) = P(0; T)`, so that `zᵀΠ(T)z` is
the least cost over `[0, T]` from `z` with no terminal cost. (i) `0 ≤ Π(T₁) ≤ Π(T₂) ≤ P_K` for
`0 < T₁ ≤ T₂` and every `K` with `A + BK` Hurwitz, and `Π(T) → P = Pᵀ ≥ 0`; (ii) `P` solves the
CARE; (iii) `V(z) = zᵀPz`, and `u = Kx`, `K = -R⁻¹BᵀP`, is the unique optimal input (up to its
values at isolated points).
DECISION: the family `P(·; T)` is a hypothesis (it exists and is unique by l22:thm:finite);
"the least cost" is the `lqrValueCT` with `Q_f = 0` (a stated conjunct); `P_K` is any
solution of the Lyapunov equation of l22:pro:finitecost; the limit is `T → ∞` in the matrix
topology; uniqueness "up to isolated points" is: every optimal input agrees with `Kx` on each
`[0, T']` outside a finite set. -/
theorem riccatiDE_tendsto_care (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizable A B)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0) :
    let PiT : ℝ → Matrix (Fin n) (Fin n) ℝ := fun T => Pf T 0
    (∀ T, 0 < T → ∀ z, lqrValueCT A B Q 0 R T 0 z = z ⬝ᵥ (PiT T *ᵥ z)) ∧
    (∀ T, 0 < T → (PiT T).PosSemidef) ∧
    (∀ T₁ T₂, 0 < T₁ → T₁ ≤ T₂ → (PiT T₂ - PiT T₁).PosSemidef) ∧
    (∀ (K : Matrix (Fin m) (Fin n) ℝ) (PK : Matrix (Fin n) (Fin n) ℝ), IsHurwitz (A + B * K) →
      (A + B * K)ᵀ * PK + PK * (A + B * K) = -(Q + Kᵀ * R * K) →
      ∀ T, 0 < T → (PK - PiT T).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto PiT atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsCARESolution A B Q R P ∧
      (∀ z, ihlqrValueCT A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) x →
          x 0 = z →
          ihlqrCostCT Q R x (fun t => -(R⁻¹ * Bᵀ * P) *ᵥ x t) = ihlqrValueCT A B Q R z) ∧
        ∀ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u →
          IsCTSolutionOn A B 0 u x → x 0 = z → ihlqrCostCT Q R x u = ihlqrValueCT A B Q R z →
          ∀ T', ∃ S : Finset ℝ, ∀ t ∈ Set.Icc 0 T', t ∉ S → u t = -(R⁻¹ * Bᵀ * P) *ᵥ x t := by
  intro PiT
  have facts := fun T (hT : 0 < T) => riccati_family_facts _hQ _hR _hPf hT
  have hmono : ∀ z T₁ T₂, 0 < T₁ → T₁ ≤ T₂ →
      z ⬝ᵥ (PiT T₁ *ᵥ z) ≤ z ⬝ᵥ (PiT T₂ *ᵥ z) := by
    intro z T₁ T₂ h₁ h₁₂
    have h₂ : 0 < T₂ := lt_of_lt_of_le h₁ h₁₂
    obtain ⟨x, u, huc, hx, hx0, hopt⟩ := (facts T₂ h₂).2.2.2 z
    have hlow := (facts T₁ h₁).2.2.1 z x u (isPiecewiseContinuous_of_continuous huc) hx hx0
    have hint := intervalIntegrable_lqrStage hx.1 (isPiecewiseContinuous_of_continuous huc) Q R
      h₂.le
    have hle : (∫ t in (0 : ℝ)..T₁, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) ≤
        ∫ t in (0 : ℝ)..T₂, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) :=
      intervalIntegral.integral_mono_interval le_rfl h₁.le h₁₂
        (Eventually.of_forall fun t => lqrStage_nonneg _hQ _hR _ _) hint
    change _ ≤ z ⬝ᵥ (Pf T₂ 0 *ᵥ z)
    linarith
  have hsymT : ∀ T, 0 < T → (PiT T)ᵀ = PiT T := fun T hT => (facts T hT).1 0 ⟨le_rfl, hT.le⟩
  obtain ⟨K₀, hK₀⟩ := (isStabilizable_iff_exists_hurwitz_feedback A B).1.mp _hAB
  obtain ⟨PK₀, hPK₀⟩ := exists_lyap_feedback A B _hQ _hR hK₀
  obtain ⟨P, hlim, hPs, hq⟩ := exists_tendsto_of_quad_mono hsymT hmono fun z =>
    ⟨z ⬝ᵥ (PK₀ *ᵥ z), fun T hT => riccati_family_le_lyap _hQ _hR _hPf hK₀ hPK₀ hT z⟩
  have hpsdT : ∀ T, 0 < T → (PiT T).PosSemidef := fun T hT => psd_of_quad (hsymT T hT) fun z => by
    obtain ⟨x, u, -, -, -, hopt⟩ := (facts T hT).2.2.2 z
    change 0 ≤ z ⬝ᵥ (Pf T 0 *ᵥ z)
    rw [← hopt]
    exact intervalIntegral.integral_nonneg hT.le fun s _ => lqrStage_nonneg _hQ _hR _ _
  have hpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    (quad_nonneg (hpsdT 1 one_pos) z).trans ((hq z).2 1 one_pos)
  have hcare : IsCARESolution A B Q R P := by
    refine ⟨hPs, ?_⟩
    have h := ricF_eq_zero_of_tendsto _hPf hlim
    rw [ricF_def] at h
    rw [← h]; abel
  obtain ⟨-, hfb, hV⟩ := care_limit_value _hQ _hR _hPf hpsd hcare fun z => (hq z).1
  refine ⟨fun T hT z => (facts T hT).2.1 z, hpsdT, fun T₁ T₂ h₁ h₁₂ => ?_,
    fun K PK hK hPK T hT => ?_, P, hlim, hpsd, hcare, hV, fun z => ⟨fun x hx hx0 => ?_,
      fun x u hu hx hx0 hopt T' => ?_⟩⟩
  · have hs : (PiT T₂ - PiT T₁)ᵀ = PiT T₂ - PiT T₁ := by
      rw [transpose_sub, hsymT T₂ (lt_of_lt_of_le h₁ h₁₂), hsymT T₁ h₁]
    exact psd_of_quad hs fun z => by
      rw [sub_mulVec, dotProduct_sub, sub_nonneg]; exact hmono z T₁ T₂ h₁ h₁₂
  · have hW := feedbackWeight_posSemidef _hQ _hR K
    have hs : (PK - PiT T)ᵀ = PK - PiT T := by
      rw [transpose_sub, lyap_transpose_eq hK (transpose_eq_of_posSemidef hW) hPK, hsymT T hT]
    exact psd_of_quad hs fun z => by
      rw [sub_mulVec, dotProduct_sub, sub_nonneg]
      exact riccati_family_le_lyap _hQ _hR _hPf hK hPK hT z
  · rw [hfb z x hx hx0, hV]
  · rw [hV] at hopt
    exact care_limit_optimal_unique _hQ _hR _hPf hcare (fun z => (hq z).1) hu hx hx0 hopt T'

/-- Helper (no book label, l22:thm:stability): a CARE solution solves the Lyapunov equation of
its own closed loop: with `K = -R⁻¹BᵀP`, `(A + BK)ᵀP + P(A + BK) = -(Q + KᵀRK)`. -/
lemma care_lyap_feedback {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsCARESolution A B Q R P) :
    (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P + P * (A + B * -(R⁻¹ * Bᵀ * P)) =
      -(Q + (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P)) := by
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hGs : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRs]
  have hGR : R⁻¹ * R = 1 := nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR.det_pos.ne')
  have hKt : (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) := by
    rw [transpose_neg, transpose_mul, transpose_mul, hP.1, hGs, transpose_transpose,
      Matrix.mul_assoc]
  have hKRK : (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P) = P * B * R⁻¹ * Bᵀ * P := by
    rw [hKt]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R⁻¹ R, hGR, Matrix.one_mul]
  have hQ : Q = -(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P) := eq_neg_of_add_eq_zero_right hP.2
  rw [hKRK, transpose_add, transpose_mul, hKt, hQ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-- Helper (no book label, l22:thm:stability): for Hurwitz `M`, `e^{Mt}c → 0` (as
`Feedback/OutputRegulation`'s `tendsto_expm_mulVec`, which this layer does not import). -/
lemma expm_mulVec_tendsto_zero_of_isHurwitz {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsHurwitz M)
    (c : Fin n → ℝ) : Tendsto (fun t => expm M t *ᵥ c) atTop (𝓝 0) := by
  obtain ⟨K, β, hβ, hK⟩ := expm_decay M hM
  have hent : ∀ i j, Tendsto (fun t => expm M t i j) atTop (𝓝 0) := fun i j =>
    tendsto_zero_of_bound hβ fun t ht => hK t ht i j
  rw [tendsto_pi_nhds]
  intro i
  have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => (hent i j).mul_const (c j)
  simpa [mulVec, dotProduct] using this

/-- Helper (no book label, l22:thm:stability): if `(A + BK)ᵀP + P(A + BK) = -(CᵀC + KᵀRK)` with
`P = Pᵀ ≥ 0`, `R > 0` and `(A, C)` detectable, then `A + BK` is Hurwitz. -/
lemma isHurwitz_of_lyap_detectable {p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hAC : IsDetectable A C) (hPs : Pᵀ = P) (hPn : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v))
    (hL : (A + B * K)ᵀ * P + P * (A + B * K) = -(Cᵀ * C + Kᵀ * R * K)) :
    IsHurwitz (A + B * K) := by
  intro μ hμ
  by_contra hre
  push Not at hre
  set F := A + B * K with hF
  obtain ⟨η, hη0, hη⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ F) μ).2 ((mem_spectrum_iff_det (toℂ F) μ).1 hμ)
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hFa : F *ᵥ a = μ.re • a - μ.im • b := by
    ext i
    have h := congrArg (fun v => (v i).re) hη
    simp only [obsg_re_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
    exact h
  have hFb : F *ᵥ b = μ.im • a + μ.re • b := by
    ext i
    have h := congrArg (fun v => (v i).im) hη
    simp only [obsg_im_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_im] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    rw [h]
    ring
  have hq : ∀ v, 2 * (v ⬝ᵥ (P *ᵥ (F *ᵥ v))) =
      -((C *ᵥ v) ⬝ᵥ (C *ᵥ v) + (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v))) := fun v => by
    rw [← obsg_quad_lyap F P hPs v, hL, neg_mulVec, dotProduct_neg, add_mulVec, dotProduct_add,
      obsg_quad_gram, lqr_bil]
  have hqa := hq a
  have hqb := hq b
  rw [hFa] at hqa
  rw [hFb] at hqb
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hqa hqb
  rw [obsg_dot_symm P hPs b a] at hqb
  have hca := dotProduct_self_nonneg' (C *ᵥ a)
  have hcb := dotProduct_self_nonneg' (C *ᵥ b)
  have hka := lqr_res_nonneg hR (K *ᵥ a)
  have hkb := lqr_res_nonneg hR (K *ᵥ b)
  have hprod : 0 ≤ μ.re * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) :=
    mul_nonneg hre (add_nonneg (hPn a) (hPn b))
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hKa : K *ᵥ a = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
  have hKb : K *ᵥ b = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
  have hAa : A *ᵥ a = F *ᵥ a := by rw [hF, add_mulVec, ← mulVec_mulVec, hKa, mulVec_zero, add_zero]
  have hAb : A *ᵥ b = F *ᵥ b := by rw [hF, add_mulVec, ← mulVec_mulVec, hKb, mulVec_zero, add_zero]
  have hAη : toℂ A *ᵥ η = μ • η := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec, hAa, ← obsg_re_mulVec, hη]
    · rw [obsg_im_mulVec, hAb, ← obsg_im_mulVec, hη]
  have hCη : toℂ C *ᵥ η = 0 := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec]
      exact congrFun hCa i
    · rw [obsg_im_mulVec]
      exact congrFun hCb i
  exact (pbh_detectable A C).2.1 hAC ⟨η, μ, hη0, hAη, hre, hCη⟩

/-- `l22:thm:stability` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
limit of l22:thm:care and `K = -R⁻¹BᵀP`. (i) `A + BK` is Hurwitz; (ii) `P` is the only positive
semidefinite solution of the CARE and the only stabilizing one; (iii) `P > 0` iff `(A, C)` is
observable.
DECISION: "the limit of l22:thm:care" is the hypothesis `P(0; T) → P` for a family as there;
"stabilizing" is: the gain's closed-loop matrix is Hurwitz; "observable" is
`∀ T > 0, ObservableOn A C T`. -/
theorem ihlqrCT_stabilizing_solution {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q R 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P)) :
    IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) → P' = P) ∧
    (P.PosDef ↔ ∀ T, 0 < T → ObservableOn A C T) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hc := riccatiDE_tendsto_care A B Q R hQ _hR _hAB Pf _hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, hpsd, hcare, hV, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hlim
  have hPs : Pᵀ = P := hcare.1
  -- every positive semidefinite CARE solution is stabilizing
  have hHur : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      (∀ v, 0 ≤ v ⬝ᵥ (P' *ᵥ v)) → IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) := fun P' hP' hn => by
    have h := care_lyap_feedback _hR hP'
    rw [_hQC] at h
    exact isHurwitz_of_lyap_detectable _hR _hAC hP'.1 hn h
  have hS := hHur P hcare (quad_nonneg hpsd)
  -- the feedback trajectory of a gain
  have hloop : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ),
      IsPiecewiseContinuous 0 (fun t => G *ᵥ (expm (A + B * G) t *ᵥ z)) ∧
      IsCTSolutionOn A B 0 (fun t => G *ᵥ (expm (A + B * G) t *ᵥ z))
        (fun t => expm (A + B * G) t *ᵥ z) ∧ expm (A + B * G) 0 *ᵥ z = z := fun G z =>
    ⟨isPiecewiseContinuous_of_continuous
      (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const)),
      isCTSolutionOn_expm_feedback A B G z, by simp [expm_zero]⟩
  -- every CARE solution is below `P`
  have hle : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      ∀ z, z ⬝ᵥ (P' *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro P' hP' z
    set K := -(R⁻¹ * Bᵀ * P)
    obtain ⟨hpc, hsol, hx0⟩ := hloop K z
    set x : ℝ → Fin n → ℝ := fun t => expm (A + B * K) t *ᵥ z with hxdef
    have hcost := (ihlqrCostCT_stateFeedback A B Q R hQ _hR K hS P
      (care_lyap_feedback _hR hcare)).2 z _ hsol hx0
    have hxT : Tendsto x atTop (𝓝 0) := expm_mulVec_tendsto_zero_of_isHurwitz hS z
    have hq0 : Tendsto (fun T => x T ⬝ᵥ (P' *ᵥ x T)) atTop (𝓝 0) := by
      have hc : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (P' *ᵥ v) :=
        continuous_id.dotProduct ((continuous_const (y := P')).matrix_mulVec continuous_id)
      have h0 := (hc.tendsto 0).comp hxT
      rw [mulVec_zero, dotProduct_zero] at h0
      exact h0
    have hbound : ∀ T, 0 < T → z ⬝ᵥ (P' *ᵥ z) - x T ⬝ᵥ (P' *ᵥ x T) ≤ z ⬝ᵥ (P *ᵥ z) := by
      intro T hT
      have hsq := care_completion_of_squares A B Q R hQ _hR P' hP' T hT z x _ hpc hsol hx0
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, (K *ᵥ x t - -(R⁻¹ * Bᵀ * P') *ᵥ x t) ⬝ᵥ
          (R *ᵥ (K *ᵥ x t - -(R⁻¹ * Bᵀ * P') *ᵥ x t)) :=
        intervalIntegral.integral_nonneg hT.le fun s _ => lqr_res_nonneg _hR _
      have h2 := integral_le_ihlqrCostCT (Q := Q) (R := R) x (fun t => K *ᵥ x t) hT.le
      rw [hcost, EReal.coe_le_coe_iff] at h2
      linarith
    have := le_of_tendsto (tendsto_const_nhds.sub hq0)
      ((eventually_gt_atTop 0).mono hbound)
    simpa using this
  -- `P` is below every stabilizing CARE solution
  have hge : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsCARESolution A B Q R P' →
      IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P')) → ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (P' *ᵥ z) := by
    intro P' hP' hS' z
    obtain ⟨hpc, hsol, hx0⟩ := hloop (-(R⁻¹ * Bᵀ * P')) z
    have hcost := (ihlqrCostCT_stateFeedback A B Q R hQ _hR _ hS' P'
      (care_lyap_feedback _hR hP')).2 z _ hsol hx0
    have h := sInf_le (show ihlqrCostCT Q R _ _ ∈ {c | ∃ (x : ℝ → Fin n → ℝ)
      (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧ IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧
        c = ihlqrCostCT Q R x u} from ⟨_, _, hpc, hsol, hx0, rfl⟩)
    rw [← ihlqrValueCT, hV, hcost, EReal.coe_le_coe_iff] at h
    exact h
  refine ⟨hS, fun P' hP' hP'psd => eq_of_quad_eq hP'.1 hPs fun z =>
      le_antisymm (hle P' hP' z) (hge P' hP' (hHur P' hP' (quad_nonneg hP'psd)) z),
    fun P' hP' hS' => eq_of_quad_eq hP'.1 hPs fun z =>
      le_antisymm (hle P' hP' z) (hge P' hP' hS' z), ⟨fun hPd T hT => ?_, fun hobs => ?_⟩⟩
  · rw [observableOn_iff_rank A C hT, rank_eq_iff_mulVec]
    intro z hz
    by_contra hz0
    have hCk := (obsMatrix_mulVec_eq_zero_iff A C z).1 hz
    have hCt : ∀ t, 0 ≤ t → C *ᵥ (expm A t *ᵥ z) = 0 := fun t ht =>
      (obs_expm_iff_pow A C (T := t + 1) (by linarith) z).2 hCk t ⟨ht, by linarith⟩
    obtain ⟨hpc, hsol, hx0⟩ := hloop 0 z
    have hA0 : A + B * (0 : Matrix (Fin m) (Fin n) ℝ) = A := by simp
    rw [hA0] at hpc hsol hx0
    have hcost : ihlqrCostCT Q R (fun t => expm A t *ᵥ z)
        (fun t => (0 : Matrix (Fin m) (Fin n) ℝ) *ᵥ (expm A t *ᵥ z)) ≤ ((0 : ℝ) : EReal) := by
      refine iSup_le fun T => EReal.coe_le_coe_iff.2 (le_of_eq ?_)
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      have ht0 : 0 ≤ t := by
        have := T.2; rw [uIcc_of_le this] at ht; exact ht.1
      simp only [zero_mulVec, mulVec_zero, dotProduct_zero, add_zero, _hQC, obsg_quad_gram,
        hCt t ht0]
    have h := sInf_le (show ihlqrCostCT Q R _ _ ∈ {c | ∃ (x : ℝ → Fin n → ℝ)
      (u : ℝ → Fin m → ℝ), IsPiecewiseContinuous 0 u ∧ IsCTSolutionOn A B 0 u x ∧ x 0 = z ∧
        c = ihlqrCostCT Q R x u} from ⟨_, _, hpc, hsol, hx0, rfl⟩)
    rw [← ihlqrValueCT, hV] at h
    have h1 := EReal.coe_le_coe_iff.1 (h.trans hcost)
    have h2 := hPd.dotProduct_mulVec_pos hz0
    simp only [star_trivial] at h2
    linarith
  · refine PosDef.of_dotProduct_mulVec_pos
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPs]) fun z hz0 => ?_
    simp only [star_trivial]
    by_contra hle0
    have hz : z ⬝ᵥ (P *ᵥ z) = 0 := le_antisymm (not_lt.1 hle0) (quad_nonneg hpsd z)
    have hker : ∀ v, P *ᵥ v = 0 → C *ᵥ v = 0 ∧ P *ᵥ (A *ᵥ v) = 0 := by
      intro v hv
      have h := congrArg (· *ᵥ v) hcare.2
      simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, hv, mulVec_zero, zero_add, sub_zero,
        zero_mulVec, _hQC] at h
      have h2 := congrArg (v ⬝ᵥ ·) h
      simp only [dotProduct_add, dotProduct_zero] at h2
      rw [obsg_dot_symm P hPs v, hv, dotProduct_zero, zero_add, mulVec_mulVec,
        obsg_quad_gram] at h2
      have hCv : C *ᵥ v = 0 := dotProduct_self_eq_zero.1 h2
      refine ⟨hCv, ?_⟩
      rw [hCv, mulVec_zero, add_zero] at h
      exact h
    have hpow : ∀ k : ℕ, P *ᵥ (A ^ k *ᵥ z) = 0 := by
      intro k
      induction k with
      | zero => simpa using (hpsd.dotProduct_mulVec_zero_iff (x := z)).1 (by simpa using hz)
      | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact (hker _ ih).2
    have hz0' : obsMatrix A C *ᵥ z = 0 :=
      (obsMatrix_mulVec_eq_zero_iff A C z).2 fun k => (hker _ (hpow k)).1
    exact hz0 ((rank_eq_iff_mulVec _).1 ((observableOn_iff_rank A C one_pos).1 (hobs 1 one_pos))
      z hz0')

/-- Helper (no book label, l22:cor:anyterminal): a real-indexed family of matrices, symmetric for
positive index, whose quadratic forms converge to those of a symmetric `P`, converges to `P`. -/
lemma tendsto_of_quad_tendsto_atTop {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hs : ∀ s, 0 < s → (X s)ᵀ = X s) (hP : Pᵀ = P)
    (h : ∀ z, Tendsto (fun s => z ⬝ᵥ (X s *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z)))) :
    Tendsto X atTop (𝓝 P) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [polar_entry P hP i j]
  refine ((((h _).sub (h _)).sub (h _)).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs'
  exact (polar_entry (X s) (hs s hs') i j).symm

/-- `l22:cor:anyterminal` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, and `P` the
stabilizing solution of the CARE. For `Q_f = Q_fᵀ ≥ 0` and `t < T` let `P(t; T, Q_f)` solve the
Riccati differential equation with `P(T; T, Q_f) = Q_f`. Then `P(t; T, Q_f) → P` as
`T - t → ∞`.
DECISION: the family `P(·; T, Q_f)` is a hypothesis (solution on `[t, T]` for every `t < T`);
"the stabilizing solution" is a CARE solution whose gain's closed loop is Hurwitz; the limit
`T - t → ∞` is uniform in `(t, T)`: for every `ε > 0` some `L` with entrywise error `< ε` whenever
`T - t ≥ L`. -/
theorem riccatiDE_tendsto_of_terminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef)
    (Pq : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPq : ∀ T t, t < T → IsRiccatiDESolution A B Q R t T (Pq T) ∧ Pq T T = Qf) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ T t, t < T → L ≤ T - t → ∀ i j, |Pq T t i j - P i j| < ε := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hQs := transpose_eq_of_posSemidef hQ
  have hRs := transpose_eq_of_posSemidef _hR.posSemidef
  have hQfs := transpose_eq_of_posSemidef _hQf
  -- time invariance: `P(t; T, Q_f) = P(0; T - t, Q_f)`
  have hshift : ∀ T t, t < T → Pq T t = Pq (T - t) 0 := by
    intro T t htT
    have h1 := (_hPq T t htT).1.shift t
    rw [sub_self] at h1
    have h2 := _hPq (T - t) 0 (by linarith)
    have := riccatiDE_unique h1 h2.1 (by simp [(_hPq T t htT).2, h2.2]) 0 ⟨le_rfl, by linarith⟩
    simpa using this
  have hsymq : ∀ s, 0 < s → ∀ r ∈ Icc 0 s, (Pq s r)ᵀ = Pq s r := fun s hs =>
    riccatiDE_unique (riccatiDE_transpose hQs hRs (_hPq s 0 hs).1) (_hPq s 0 hs).1
      (by simp [(_hPq s 0 hs).2, hQfs])
  -- the zero-terminal family converges to `P`
  have hex : ∀ T : ℝ, ∃ P' : ℝ → Matrix (Fin n) (Fin n) ℝ,
      0 < T → IsRiccatiDESolution A B Q R 0 T P' ∧ P' T = 0 := fun T => by
    by_cases hT : 0 < T
    · obtain ⟨P', hP'⟩ := exists_riccatiDE_solution A B Q 0 R hQ PosSemidef.zero _hR hT.le
      exact ⟨P', fun _ => hP'⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose Pf hPf using hex
  have hc := riccatiDE_tendsto_care A B Q R hQ _hR _hAB Pf hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, -, -, -, -⟩ := hc
  obtain ⟨-, -, huniq, -⟩ := ihlqrCT_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC Pf hPf P0
    hlim
  obtain rfl : P = P0 := huniq P _hP _hPs
  have hqc : ∀ z : Fin n → ℝ, Continuous fun X : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (X *ᵥ z) :=
    fun z => continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  -- lower bound
  have hlow : ∀ s, 0 < s → ∀ z, z ⬝ᵥ (Pf s 0 *ᵥ z) ≤ z ⬝ᵥ (Pq s 0 *ᵥ z) := by
    intro s hs z
    obtain ⟨-, -, x, u, huc, hx, hx0, -, hopt⟩ := lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ _hQf
      _hR hs.le (_hPq s 0 hs).1 (hsymq s hs) (_hPq s 0 hs).2 (t := 0) ⟨le_rfl, hs.le⟩ z
    have := (riccati_family_facts hQ _hR hPf hs).2.2.1 z x u
      (isPiecewiseContinuous_of_continuous huc) hx hx0
    linarith [quad_nonneg _hQf (x s)]
  -- upper bound along the stabilizing feedback
  set K := -(R⁻¹ * Bᵀ * P)
  have hup : ∀ s, 0 < s → ∀ z, z ⬝ᵥ (Pq s 0 *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) -
      (expm (A + B * K) s *ᵥ z) ⬝ᵥ (P *ᵥ (expm (A + B * K) s *ᵥ z)) +
      (expm (A + B * K) s *ᵥ z) ⬝ᵥ (Qf *ᵥ (expm (A + B * K) s *ᵥ z)) := by
    intro s hs z
    have hpc : IsPiecewiseContinuous 0 fun t => K *ᵥ (expm (A + B * K) t *ᵥ z) :=
      isPiecewiseContinuous_of_continuous
        (continuous_const.matrix_mulVec ((continuous_expm _).matrix_mulVec continuous_const))
    have hsol := isCTSolutionOn_expm_feedback A B K z
    have hx0 : expm (A + B * K) 0 *ᵥ z = z := by simp [expm_zero]
    have hsq := (lqrValueCT_eq_of_riccatiDE A B Q Qf R hQ _hQf _hR hs.le (_hPq s 0 hs).1
      (hsymq s hs) (_hPq s 0 hs).2 (t := 0) ⟨le_rfl, hs.le⟩ z).2.1 _ _ hpc hsol hx0
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..s, (K *ᵥ (expm (A + B * K) r *ᵥ z) +
        (R⁻¹ * Bᵀ * Pq s r) *ᵥ (expm (A + B * K) r *ᵥ z)) ⬝ᵥ (R *ᵥ (K *ᵥ (expm (A + B * K) r *ᵥ z) +
        (R⁻¹ * Bᵀ * Pq s r) *ᵥ (expm (A + B * K) r *ᵥ z))) :=
      intervalIntegral.integral_nonneg hs.le fun r _ => lqr_res_nonneg _hR _
    have hcs := care_completion_of_squares A B Q R hQ _hR P _hP s hs z _ _ hpc hsol hx0
    have h0 : ∫ r in (0 : ℝ)..s, (K *ᵥ (expm (A + B * K) r *ᵥ z) - K *ᵥ (expm (A + B * K) r *ᵥ z))
        ⬝ᵥ (R *ᵥ (K *ᵥ (expm (A + B * K) r *ᵥ z) - K *ᵥ (expm (A + B * K) r *ᵥ z))) = 0 := by
      simp
    rw [h0, add_zero] at hcs
    linarith
  have hupl : ∀ z, Tendsto (fun s => z ⬝ᵥ (P *ᵥ z) -
      (expm (A + B * K) s *ᵥ z) ⬝ᵥ (P *ᵥ (expm (A + B * K) s *ᵥ z)) +
      (expm (A + B * K) s *ᵥ z) ⬝ᵥ (Qf *ᵥ (expm (A + B * K) s *ᵥ z))) atTop
        (𝓝 (z ⬝ᵥ (P *ᵥ z))) := by
    intro z
    have hy := expm_mulVec_tendsto_zero_of_isHurwitz _hPs z
    have hc : ∀ M : Matrix (Fin n) (Fin n) ℝ, Continuous fun v : Fin n → ℝ => v ⬝ᵥ (M *ᵥ v) :=
      fun M => continuous_id.dotProduct ((continuous_const (y := M)).matrix_mulVec continuous_id)
    have h1 := ((hc P).tendsto 0).comp hy
    have h2 := ((hc Qf).tendsto 0).comp hy
    rw [mulVec_zero, dotProduct_zero] at h1 h2
    simpa using (tendsto_const_nhds (x := z ⬝ᵥ (P *ᵥ z))).sub h1 |>.add h2
  have hquad : ∀ z, Tendsto (fun s => z ⬝ᵥ (Pq s 0 *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) := fun z =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (((hqc z).tendsto P).comp hlim) (hupl z)
      ((eventually_gt_atTop 0).mono fun s hs => hlow s hs z)
      ((eventually_gt_atTop 0).mono fun s hs => hup s hs z)
  have hconv : Tendsto (fun s => Pq s 0) atTop (𝓝 P) :=
    tendsto_of_quad_tendsto_atTop (fun s hs => hsymq s hs 0 ⟨le_rfl, hs.le⟩) _hP.1 hquad
  intro ε hε
  have hall : ∀ᶠ s in atTop, ∀ i j, |Pq s 0 i j - P i j| < ε :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hconv i) j
      filter_upwards [Metric.tendsto_nhds.1 h ε hε] with s hs
      rwa [Real.dist_eq] at hs
  obtain ⟨L, hL⟩ := eventually_atTop.1 hall
  exact ⟨L, fun T t htT hLT i j => by rw [hshift T t htT]; exact hL _ hLT i j⟩



/-- `l22:pro:margin` Under the hypotheses of l22:thm:stability with `R = diag(r₁, …, rₘ)` and
`K = -R⁻¹BᵀP`: if `Γ = diag(γ₁, …, γₘ)` with every `γᵢ > ½`, then `A + BΓK` is Hurwitz.
DECISION: `R = diagonal r` (positive definite, so every `rᵢ > 0`); `P` is the limit of
l22:thm:care, as in `stability`. -/
theorem lqrCT_gain_margin {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin m → ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : (diagonal r).PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B)
    (_hAC : IsDetectable A C) (Pf : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hPf : ∀ T, 0 < T → IsRiccatiDESolution A B Q (diagonal r) 0 T (Pf T) ∧ Pf T T = 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Tendsto (fun T => Pf T 0) atTop (𝓝 P))
    (γ : Fin m → ℝ) (_hγ : ∀ i, 1 / 2 < γ i) :
    IsHurwitz (A + B * diagonal γ * -((diagonal r)⁻¹ * Bᵀ * P)) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hc := riccatiDE_tendsto_care A B Q (diagonal r) hQ _hR _hAB Pf _hPf
  dsimp only at hc
  obtain ⟨-, -, -, -, P0, hlim, hpsd, hcare, -, -⟩ := hc
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hlim
  have hr : ∀ i, 0 < r i := Matrix.posDef_diagonal_iff.1 _hR
  have hγ0 : ∀ i, 0 < γ i := fun i => by linarith [_hγ i]
  set g : Fin m → ℝ := fun i => (r i)⁻¹ with hg
  have hG : (diagonal r)⁻¹ = diagonal g := by
    refine inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; simp [hg, inv_mul_cancel₀ (hr i).ne']
  set w : Fin m → ℝ := fun i => r i * (2 * γ i - 1) / γ i ^ 2 with hw
  have hwpos : (diagonal w).PosDef := Matrix.posDef_diagonal_iff.2 fun i => by
    have := _hγ i
    exact div_pos (mul_pos (hr i) (by linarith)) (pow_pos (hγ0 i) 2)
  have hcare2 := hcare.2
  rw [hG] at hcare2 ⊢
  set G := diagonal g
  set Γ := diagonal γ
  have hPs : Pᵀ = P := hcare.1
  have hD : G * Γ * diagonal w * Γ * G = -(G - G * Γ - Γ * G) := by
    simp only [G, Γ, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have := (hr i).ne'; have := (hγ0 i).ne'
      simp only [Matrix.neg_apply, Matrix.sub_apply, diagonal_apply_eq, hg, hw]
      field_simp
      ring
    · simp [diagonal_apply_ne _ hij]
  set K' := Γ * -(G * Bᵀ * P) with hK'
  have hK't : K'ᵀ = -(P * B * G * Γ) := by
    simp only [hK', G, Γ, transpose_mul, transpose_neg, diagonal_transpose, hPs,
      transpose_transpose, Matrix.mul_neg, Matrix.mul_assoc]
  have hKRK : K'ᵀ * diagonal w * K' = P * B * (G * Γ * diagonal w * Γ * G) * Bᵀ * P := by
    rw [hK't, hK']
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hQe : Cᵀ * C = -(Aᵀ * P + P * A - P * B * G * Bᵀ * P) := by
    rw [← _hQC]; exact eq_neg_of_add_eq_zero_right hcare2
  have hL : (A + B * K')ᵀ * P + P * (A + B * K') = -(Cᵀ * C + K'ᵀ * diagonal w * K') := by
    rw [hKRK, hD, hQe, transpose_add, transpose_mul, hK't, hK']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  rw [Matrix.mul_assoc B]
  exact isHurwitz_of_lyap_detectable hwpos _hAC hPs (quad_nonneg hpsd) hL

/-- Helper (no book label, l22:thm:kleinman): for symmetric `P` and `K = -R⁻¹BᵀP`:
`Kᵀ = -PBR⁻¹`, `BᵀP = -RK`, `PB = -KᵀR`, `R⁻¹(RX) = X`. -/
lemma lqr_gain_facts {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosDef) {P : Matrix (Fin n) (Fin n) ℝ} (hPs : Pᵀ = P) :
    (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) ∧ Bᵀ * P = -(R * -(R⁻¹ * Bᵀ * P)) ∧
      P * B = -((-(R⁻¹ * Bᵀ * P))ᵀ * R) ∧ ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ),
        R⁻¹ * (R * X) = X := by
  have hRs := transpose_eq_of_posSemidef hR.posSemidef
  have hGs : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRs]
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  have hGR : R⁻¹ * R = 1 := nonsing_inv_mul R hu
  have hRG : R * R⁻¹ = 1 := mul_nonsing_inv R hu
  have hKt : (-(R⁻¹ * Bᵀ * P))ᵀ = -(P * B * R⁻¹) := by
    rw [transpose_neg, transpose_mul, transpose_mul, hPs, hGs, transpose_transpose,
      Matrix.mul_assoc]
  refine ⟨hKt, ?_, ?_, fun X => by rw [← Matrix.mul_assoc, hGR, Matrix.one_mul]⟩
  · rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRG, Matrix.one_mul]
  · rw [hKt, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hGR, Matrix.mul_one]

/-- Helper (no book label, l22:thm:kleinman): for a CARE solution `P` with gain
`K = -R⁻¹BᵀP` and any gain `K'`:
`(A + BK')ᵀP + P(A + BK') = -(Q + K'ᵀRK') + (K' - K)ᵀR(K' - K)`. -/
lemma care_lyap_any_gain {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsCARESolution A B Q R P)
    (K' : Matrix (Fin m) (Fin n) ℝ) :
    (A + B * K')ᵀ * P + P * (A + B * K') =
      -(Q + K'ᵀ * R * K') + (K' - -(R⁻¹ * Bᵀ * P))ᵀ * R * (K' - -(R⁻¹ * Bᵀ * P)) := by
  obtain ⟨-, hBP, hPB, hRRK⟩ := lqr_gain_facts (B := B) hR hP.1
  set K := -(R⁻¹ * Bᵀ * P)
  have hPB' : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ), P * (B * X) = -(Kᵀ * (R * X)) :=
    fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.neg_mul, Matrix.mul_assoc]
  have hQ : Q = -(Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P) := eq_neg_of_add_eq_zero_right hP.2
  rw [hQ, transpose_add, transpose_mul, transpose_sub]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc, hBP, hPB', hRRK, neg_neg]
  abel

/-- Helper (no book label, l22:thm:kleinman): a symmetric `P` solving the Lyapunov equation of its
own gain `K = -R⁻¹BᵀP` solves the CARE. -/
lemma care_of_lyap_feedback {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {P : Matrix (Fin n) (Fin n) ℝ} (hPs : Pᵀ = P)
    (h : (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P + P * (A + B * -(R⁻¹ * Bᵀ * P)) =
      -(Q + (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P))) : IsCARESolution A B Q R P := by
  obtain ⟨-, hBP, hPB, hRRK⟩ := lqr_gain_facts (B := B) hR hPs
  set K := -(R⁻¹ * Bᵀ * P)
  have hPB' : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ), P * (B * X) = -(Kᵀ * (R * X)) :=
    fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.neg_mul, Matrix.mul_assoc]
  refine ⟨hPs, ?_⟩
  have e : Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P + Q =
      ((A + B * K)ᵀ * P + P * (A + B * K)) + (Q + Kᵀ * R * K) := by
    rw [transpose_add, transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      hBP, hPB', hRRK, neg_neg]
    abel
  rw [e, h, neg_add_cancel]

/-- Helper (no book label, l22:thm:kleinman): for Hurwitz `F` and `W ≥ 0`, a solution of
`FᵀX + XF = -W` is positive semidefinite. -/
lemma posSemidef_of_lyap {F X W : Matrix (Fin n) (Fin n) ℝ} (hF : IsHurwitz F)
    (hW : W.PosSemidef) (h : Fᵀ * X + X * F = -W) : X.PosSemidef := by
  have hF0 : F + (0 : Matrix (Fin n) (Fin 1) ℝ) * (0 : Matrix (Fin 1) (Fin n) ℝ) = F := by simp
  refine (ihlqrCostCT_stateFeedback F 0 W 1 hW PosDef.one 0 (by rw [hF0]; exact hF) X
    (by rw [hF0, h]; simp)).1

/-- Helper (no book label, l22:thm:kleinman): if `(A + BK)ᵀP + P(A + BK) = -(CᵀC + KᵀRK + N)`
with `P = Pᵀ ≥ 0`, `N ≥ 0`, `R > 0` and `(A, C)` detectable, then `A + BK` is Hurwitz. -/
lemma isHurwitz_of_lyap_detectable_add {p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {P N : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hAC : IsDetectable A C) (hPs : Pᵀ = P) (hPn : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v))
    (hN : ∀ v, 0 ≤ v ⬝ᵥ (N *ᵥ v))
    (hL : (A + B * K)ᵀ * P + P * (A + B * K) = -(Cᵀ * C + Kᵀ * R * K + N)) :
    IsHurwitz (A + B * K) := by
  intro μ hμ
  by_contra hre
  push Not at hre
  set F := A + B * K with hF
  obtain ⟨η, hη0, hη⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ F) μ).2 ((mem_spectrum_iff_det (toℂ F) μ).1 hμ)
  set a : Fin n → ℝ := fun i => (η i).re
  set b : Fin n → ℝ := fun i => (η i).im
  have hFa : F *ᵥ a = μ.re • a - μ.im • b := by
    ext i
    have h := congrArg (fun v => (v i).re) hη
    simp only [obsg_re_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_re] at h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, b]
    exact h
  have hFb : F *ᵥ b = μ.im • a + μ.re • b := by
    ext i
    have h := congrArg (fun v => (v i).im) hη
    simp only [obsg_im_mulVec, Pi.smul_apply, smul_eq_mul, Complex.mul_im] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    rw [h]
    ring
  have hq : ∀ v, 2 * (v ⬝ᵥ (P *ᵥ (F *ᵥ v))) =
      -((C *ᵥ v) ⬝ᵥ (C *ᵥ v) + (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) + v ⬝ᵥ (N *ᵥ v)) := fun v => by
    rw [← obsg_quad_lyap F P hPs v, hL, neg_mulVec, dotProduct_neg, add_mulVec, add_mulVec,
      dotProduct_add, dotProduct_add, obsg_quad_gram, lqr_bil]
  have hqa := hq a
  have hqb := hq b
  rw [hFa] at hqa
  rw [hFb] at hqb
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hqa hqb
  rw [obsg_dot_symm P hPs b a] at hqb
  have hca := dotProduct_self_nonneg' (C *ᵥ a)
  have hcb := dotProduct_self_nonneg' (C *ᵥ b)
  have hka := lqr_res_nonneg hR (K *ᵥ a)
  have hkb := lqr_res_nonneg hR (K *ᵥ b)
  have hna := hN a
  have hnb := hN b
  have hprod : 0 ≤ μ.re * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) :=
    mul_nonneg hre (add_nonneg (hPn a) (hPn b))
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by nlinarith)
  have hKa : K *ᵥ a = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
  have hKb : K *ᵥ b = 0 := (lqr_res_eq_zero hR _).1 (by nlinarith)
  have hAa : A *ᵥ a = F *ᵥ a := by rw [hF, add_mulVec, ← mulVec_mulVec, hKa, mulVec_zero, add_zero]
  have hAb : A *ᵥ b = F *ᵥ b := by rw [hF, add_mulVec, ← mulVec_mulVec, hKb, mulVec_zero, add_zero]
  have hAη : toℂ A *ᵥ η = μ • η := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec, hAa, ← obsg_re_mulVec, hη]
    · rw [obsg_im_mulVec, hAb, ← obsg_im_mulVec, hη]
  have hCη : toℂ C *ᵥ η = 0 := by
    funext i
    apply Complex.ext
    · rw [obsg_re_mulVec]
      exact congrFun hCa i
    · rw [obsg_im_mulVec]
      exact congrFun hCb i
  exact (pbh_detectable A C).2.1 hAC ⟨η, μ, hη0, hAη, hre, hCη⟩

/-- Helper (no book label, l22:thm:kleinman): one policy-iteration step. If `Pⱼ = Pⱼᵀ` solves
the Lyapunov equation of `Kⱼ` and `Kⱼ₊₁ = -R⁻¹BᵀPⱼ`, then for `Fⱼ₊₁ = A + BKⱼ₊₁`:
`Fⱼ₊₁ᵀPⱼ + PⱼFⱼ₊₁ = -(Q + Kⱼ₊₁ᵀRKⱼ₊₁ + (Kⱼ - Kⱼ₊₁)ᵀR(Kⱼ - Kⱼ₊₁))`. -/
lemma kleinman_step {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.PosDef)
    {K : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hPs : Pᵀ = P)
    (h : (A + B * K)ᵀ * P + P * (A + B * K) = -(Q + Kᵀ * R * K)) :
    (A + B * -(R⁻¹ * Bᵀ * P))ᵀ * P + P * (A + B * -(R⁻¹ * Bᵀ * P)) =
      -(Q + (-(R⁻¹ * Bᵀ * P))ᵀ * R * -(R⁻¹ * Bᵀ * P) +
        (K - -(R⁻¹ * Bᵀ * P))ᵀ * R * (K - -(R⁻¹ * Bᵀ * P))) := by
  obtain ⟨-, hBP, hPB, -⟩ := lqr_gain_facts (B := B) hR hPs
  set K' := -(R⁻¹ * Bᵀ * P)
  have hPB' : ∀ {k : ℕ} (X : Matrix (Fin m) (Fin k) ℝ), P * (B * X) = -(K'ᵀ * (R * X)) :=
    fun X => by rw [← Matrix.mul_assoc, hPB, Matrix.neg_mul, Matrix.mul_assoc]
  have hQ : Q = -((A + B * K)ᵀ * P + P * (A + B * K)) - Kᵀ * R * K := by
    rw [h]; abel
  rw [hQ]
  simp only [transpose_add, transpose_mul, transpose_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_assoc, hBP, hPB']
  abel

/-- `l22:thm:kleinman` Policy iteration: `(A, B)` stabilizable, `(A, C)` detectable, `Q = CᵀC`,
`P` the stabilizing CARE solution, `K₀` with `A + BK₀` Hurwitz; `P_j` solves
`(A + BK_j)ᵀP_j + P_j(A + BK_j) = -(Q + K_jᵀRK_j)` and `K_{j+1} = -R⁻¹BᵀP_j`. Then for every `j`:
(i) `A + BK_{j+1}` is Hurwitz, so the iteration is well defined; (ii) `P ≤ P_{j+1} ≤ P_j`;
(iii) `P_j → P`, `K_j → K = -R⁻¹BᵀP`.
DECISION: the sequences are hypotheses (`K₀ = K₀`, the Lyapunov equation for each `j`, the gain
update); "well defined" is stated: for every `j` the Lyapunov equation has exactly one solution. -/
theorem kleinman_policy_iteration {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizable A B) (_hAC : IsDetectable A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hP : IsCARESolution A B Q R P)
    (_hPs : IsHurwitz (A + B * -(R⁻¹ * Bᵀ * P)))
    (Kj : ℕ → Matrix (Fin m) (Fin n) ℝ) (Pj : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (_hK0 : IsHurwitz (A + B * Kj 0))
    (_hPj : ∀ j, (A + B * Kj j)ᵀ * Pj j + Pj j * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j))
    (_hKj : ∀ j, Kj (j + 1) = -(R⁻¹ * Bᵀ * Pj j)) :
    (∀ j, IsHurwitz (A + B * Kj (j + 1))) ∧
    (∀ j, ∃! X : Matrix (Fin n) (Fin n) ℝ,
      (A + B * Kj j)ᵀ * X + X * (A + B * Kj j) = -(Q + (Kj j)ᵀ * R * Kj j)) ∧
    (∀ j, (Pj (j + 1) - P).PosSemidef ∧ (Pj j - Pj (j + 1)).PosSemidef) ∧
    Tendsto Pj atTop (𝓝 P) ∧ Tendsto Kj atTop (𝓝 (-(R⁻¹ * Bᵀ * P))) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ
  have hW : ∀ K : Matrix (Fin m) (Fin n) ℝ, (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := fun K =>
    transpose_eq_of_posSemidef (feedbackWeight_posSemidef hQ _hR K)
  have hsub : ∀ F X Y : Matrix (Fin n) (Fin n) ℝ,
      Fᵀ * (X - Y) + (X - Y) * F = (Fᵀ * X + X * F) - (Fᵀ * Y + Y * F) := fun F X Y => by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hD : ∀ D : Matrix (Fin m) (Fin n) ℝ, ∀ v, 0 ≤ v ⬝ᵥ ((Dᵀ * R * D) *ᵥ v) := fun D v => by
    rw [← lqr_bil]; exact lqr_res_nonneg _hR _
  -- every closed loop is Hurwitz
  have hHj : ∀ j, IsHurwitz (A + B * Kj j) := by
    intro j
    induction j with
    | zero => exact _hK0
    | succ j ih =>
      have hPs : (Pj j)ᵀ = Pj j := lyap_transpose_eq ih (hW _) (_hPj j)
      have hpsd := posSemidef_of_lyap ih (feedbackWeight_posSemidef hQ _hR _) (_hPj j)
      have hs := kleinman_step _hR hPs (_hPj j)
      rw [← _hKj j, _hQC] at hs
      rw [_hKj j]
      rw [_hKj j] at hs
      exact isHurwitz_of_lyap_detectable_add _hR _hAC hPs (quad_nonneg hpsd) (hD _) hs
  have hPs : ∀ j, (Pj j)ᵀ = Pj j := fun j => lyap_transpose_eq (hHj j) (hW _) (_hPj j)
  have hP : Pᵀ = P := _hP.1
  -- `Pⱼ₊₁ ≤ Pⱼ`
  have hdec : ∀ j, (Pj j - Pj (j + 1)).PosSemidef := by
    intro j
    have hs := kleinman_step _hR (hPs j) (_hPj j)
    rw [← _hKj j] at hs
    have h1 := _hPj (j + 1)
    refine posSemidef_of_lyap (hHj (j + 1)) (W := (Kj j - Kj (j + 1))ᵀ * R * (Kj j - Kj (j + 1)))
      (psd_of_quad (by simp [transpose_mul, transpose_eq_of_posSemidef _hR.posSemidef,
        Matrix.mul_assoc]) (hD _)) ?_
    rw [hsub, hs, h1]
    abel
  -- `P ≤ Pⱼ`
  have hge : ∀ j, (Pj j - P).PosSemidef := by
    intro j
    have hs := care_lyap_any_gain _hR _hP (Kj j)
    refine posSemidef_of_lyap (hHj j)
      (W := (Kj j - -(R⁻¹ * Bᵀ * P))ᵀ * R * (Kj j - -(R⁻¹ * Bᵀ * P)))
      (psd_of_quad (by simp [transpose_mul, transpose_eq_of_posSemidef _hR.posSemidef,
        Matrix.mul_assoc]) (hD _)) ?_
    rw [hsub, hs, _hPj j]
    abel
  have hquad : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ}, (X - Y).PosSemidef →
      ∀ z, z ⬝ᵥ (Y *ᵥ z) ≤ z ⬝ᵥ (X *ᵥ z) := fun h z => by
    have := quad_nonneg h z
    rw [sub_mulVec, dotProduct_sub] at this
    linarith
  -- the quadratic forms decrease and are bounded below by those of `P`
  have hanti : ∀ z, Antitone fun j => z ⬝ᵥ (Pj j *ᵥ z) := fun z =>
    antitone_nat_of_succ_le fun j => hquad (hdec j) z
  have hlimq : ∀ z, Tendsto (fun j => z ⬝ᵥ (Pj j *ᵥ z)) atTop (𝓝 (⨅ j, z ⬝ᵥ (Pj j *ᵥ z))) :=
    fun z => tendsto_atTop_ciInf (hanti z) ⟨z ⬝ᵥ (P *ᵥ z), by
      rintro _ ⟨j, rfl⟩; exact hquad (hge j) z⟩
  obtain ⟨Pinf, hlim⟩ := exists_tendsto_of_quad hPs fun z => ⟨_, hlimq z⟩
  have hPinfs : Pinfᵀ = Pinf := by
    have h1 : Tendsto (fun j => (Pj j)ᵀ) atTop (𝓝 Pinfᵀ) :=
      ((continuous_id.matrix_transpose).tendsto Pinf).comp hlim
    simp only [hPs] at h1
    exact tendsto_nhds_unique h1 hlim
  have hqc : ∀ z : Fin n → ℝ, Continuous fun X : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (X *ᵥ z) :=
    fun z => continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  have hge_inf : ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (Pinf *ᵥ z) := fun z =>
    ge_of_tendsto (((hqc z).tendsto Pinf).comp hlim) (Eventually.of_forall fun j => hquad (hge j) z)
  -- the limit solves the Lyapunov equation of its own gain, hence the CARE
  set Kinf := -(R⁻¹ * Bᵀ * Pinf)
  have hKlim : Tendsto (fun j => Kj (j + 1)) atTop (𝓝 Kinf) := by
    have hc : Continuous fun X : Matrix (Fin n) (Fin n) ℝ => -(R⁻¹ * Bᵀ * X) :=
      ((continuous_const (y := R⁻¹ * Bᵀ)).matrix_mul continuous_id).neg
    refine ((hc.tendsto Pinf).comp hlim).congr fun j => ?_
    rw [_hKj j]; rfl
  have h1 : Continuous fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      A + B * q.1 := continuous_const.add (continuous_const.matrix_mul continuous_fst)
  set Φ : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun q => (A + B * q.1)ᵀ * q.2 + q.2 * (A + B * q.1) + (Q + q.1ᵀ * R * q.1) with hΦdef
  have hΦ : Continuous Φ :=
    ((h1.matrix_transpose.matrix_mul continuous_snd).add (continuous_snd.matrix_mul h1)).add
      (continuous_const.add
        ((continuous_fst.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_fst))
  have hpair : Tendsto (fun j => (Kj (j + 1), Pj (j + 1))) atTop (𝓝 (Kinf, Pinf)) :=
    hKlim.prodMk_nhds (hlim.comp (tendsto_add_atTop_nat 1))
  have hzero : (A + B * Kinf)ᵀ * Pinf + Pinf * (A + B * Kinf) + (Q + Kinfᵀ * R * Kinf) = 0 := by
    have hT : Tendsto (fun j => Φ (Kj (j + 1), Pj (j + 1))) atTop (𝓝 (Φ (Kinf, Pinf))) :=
      (hΦ.tendsto (Kinf, Pinf)).comp hpair
    have hv : ∀ j, Φ (Kj (j + 1), Pj (j + 1)) = 0 := fun j => by
      simp only [hΦdef]; rw [_hPj (j + 1), neg_add_cancel]
    simp only [hv] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  have hcare : IsCARESolution A B Q R Pinf :=
    care_of_lyap_feedback _hR hPinfs (eq_neg_of_add_eq_zero_left hzero)
  -- `Pinf ≤ P`, using that `P` is stabilizing
  have hle_inf : (P - Pinf).PosSemidef := by
    have hs := care_lyap_any_gain _hR hcare (-(R⁻¹ * Bᵀ * P))
    have hown := care_lyap_feedback _hR _hP
    refine posSemidef_of_lyap _hPs
      (W := (-(R⁻¹ * Bᵀ * P) - Kinf)ᵀ * R * (-(R⁻¹ * Bᵀ * P) - Kinf))
      (psd_of_quad (by simp [transpose_mul, transpose_eq_of_posSemidef _hR.posSemidef,
        Matrix.mul_assoc]) (hD _)) ?_
    rw [hsub, hown, hs]
    abel
  have hPeq : Pinf = P := eq_of_quad_eq hPinfs hP fun z =>
    le_antisymm (hquad hle_inf z) (hge_inf z)
  subst hPeq
  refine ⟨fun j => hHj (j + 1), fun j => ⟨Pj j, _hPj j, fun X hX => ?_⟩, fun j => ⟨hge (j + 1),
    hdec j⟩, hlim, (tendsto_add_atTop_iff_nat 1).1 hKlim⟩
  have h0 := eq_zero_of_lyap_hom (hHj j) (X := X - Pj j) (by rw [hsub, hX, _hPj j, sub_self])
  exact sub_eq_zero.1 h0

end LinearSystems

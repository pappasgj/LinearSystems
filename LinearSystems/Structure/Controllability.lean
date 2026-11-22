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
import LinearSystems.Model.LTV
import LinearSystems.Model.DT

/-!
# Controllability (continuous and discrete time)

When a system can be steered between any two states: the reachability operator, the controllability
Gramian, the Kalman rank test and the minimum-energy input.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`) by the library refactor, in namespace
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

/-- Final state `x(T) = e^{AT}x(0) + ∫₀ᵀ e^{A(T-τ)} B u(τ) dτ`. -/
noncomputable def finalState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → ι → ℝ) : Fin n → ℝ :=
  expm A T *ᵥ x₀ + ∫ τ in (0)..T, expm A (T - τ) *ᵥ (B *ᵥ u τ)

/-- `l13:def:controllable` — controllable on `[0,T]`: every state can be
steered to every state by an admissible input. -/
def ControllableOn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) : Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T x₀ u = x₁

/-- `l13:def:gramian` — `W_c(0,T) = ∫₀ᵀ e^{At} B Bᵀ e^{Aᵀt} dt`, entrywise. -/
noncomputable def gramian (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in (0)..T, (expm A t * B * Bᵀ * (expm A t)ᵀ) i j

/-- The minimum-energy input `uStar(t) = Bᵀ e^{Aᵀ(T-t)} W_c(0,T)⁻¹ z`. -/
noncomputable def minEnergyInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (z : Fin n → ℝ) : ℝ → ι → ℝ :=
  fun t => Bᵀ *ᵥ ((expm A (T - t))ᵀ *ᵥ ((gramian A B T)⁻¹ *ᵥ z))

/-- `l13:def:kalmanmatrix` — `𝒞(A,B) = [B  AB  ⋯  A^{n-1}B]`, columns indexed by
`(k, j)` = column `j` of `A^k B`. -/
def ctrbMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) :
    Matrix (Fin n) (Fin n × ι) ℝ :=
  Matrix.of fun i p => (A ^ (p.1 : ℕ) * B) i p.2

/-- `W_{c,∞} = ∫₀^∞ e^{At} B Bᵀ e^{Aᵀt} dt`, entrywise. -/
noncomputable def gramianInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm A t * B * Bᵀ * (expm A t)ᵀ) i j

/-- `N`-step controllability matrix `𝒞_N = [B  AB  ⋯  A^{N-1}B]`. -/
def ctrbMatrixN (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (N : ℕ) :
    Matrix (Fin n) (Fin N × ι) ℝ :=
  Matrix.of fun i p => (A ^ (p.1 : ℕ) * B) i p.2

/-- Dictionary entry (`reachOp`, book l13:def:operator): the reachability operator
`𝓛_r u = ∫₀ᵀ e^{A(T-τ)} B u(τ) dτ`.

DECISION: a function on all signals `ℝ → Fin m → ℝ` (not a linear map on a
subspace); it is linear on admissible inputs, and its value on a non-integrable
input is the junk value of the interval integral. -/
noncomputable def reachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (u : ℝ → ι → ℝ) : Fin n → ℝ :=
  ∫ τ in (0)..T, expm A (T - τ) *ᵥ (B *ᵥ u τ)

/-- Dictionary entry (`reachAdj`, book l13:pro:adjoint): the map `z ↦ (t ↦ Bᵀ e^{Aᵀ(T-t)} z)`,
the candidate adjoint `𝓛_r^*` of the reachability operator. -/
noncomputable def reachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (T : ℝ) (z : Fin n → ℝ) : ℝ → ι → ℝ :=
  fun t => Bᵀ *ᵥ ((expm A (T - t))ᵀ *ᵥ z)

/-- Dictionary entry (`reachableIn`, book l13:def:dt): `x(t+1) = Ax(t) + Bu(t)` is reachable in
`N` steps: every `x(N)` is reached from `x(0) = 0`.
DECISION: input sequences are `ℕ → Fin m → ℝ`; only `u 0, …, u (N-1)` affect `x(N)`. -/
def ReachableIn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (N : ℕ) :
    Prop :=
  ∀ x₁ : Fin n → ℝ, ∃ u : ℕ → ι → ℝ, dtState A B 0 u N = x₁

/-- Dictionary entry (`controllableIn`, book l13:def:dt): controllable in `N` steps: every `x(0)`
can be carried to every `x(N)`. -/
def ControllableIn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (N : ℕ) :
    Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, ∃ u : ℕ → ι → ℝ, dtState A B x₀ u N = x₁

/-- Dictionary entry (`controllableToOriginIn`, book l13:def:dt): controllable to the origin in
`N` steps: every `x(0)` can be carried to `x(N) = 0`. -/
def ControllableToOriginIn (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (N : ℕ) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ u : ℕ → ι → ℝ, dtState A B x₀ u N = 0

/-- prose after `l13:def:gramian` (no label) — the Gramian is symmetric positive semidefinite. -/
theorem gramian_posSemidef (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) : (gramian A B T).PosSemidef := by
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => expm A t * B * Bᵀ * (expm A t)ᵀ with hf
  have hfT : ∀ t, (f t)ᵀ = f t := by
    intro t; simp only [hf, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hcont : Continuous f :=
    ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hint : ∀ i j, IntervalIntegrable (fun t => f t i j) MeasureTheory.volume 0 T :=
    fun i j => (hcont.matrix_elem i j).intervalIntegrable 0 T
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, gramian, of_apply]
    congr 1; ext t
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hfT t)
  · have hq : star x ⬝ᵥ (gramian A B T *ᵥ x) = ∫ t in (0)..T, x ⬝ᵥ (f t *ᵥ x) := by
      simp only [star_trivial, dotProduct, mulVec, gramian, of_apply]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        · simp only [intervalIntegral.integral_mul_const]; rfl
        · exact fun j _ => (hint i j).mul_const _
      · intro i _
        have h := (IntervalIntegrable.sum Finset.univ fun j _ => (hint i j).mul_const (x j))
        simpa only [Finset.sum_fn] using h.const_mul (x i)
    rw [hq]
    refine intervalIntegral.integral_nonneg hT fun t _ => ?_
    have : f t = (expm A t * B) * (expm A t * B)ᵀ := by
      simp only [hf, transpose_mul, Matrix.mul_assoc]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Helper: if `xᵀA^kB = 0` for every `k`, then `xᵀe^{At}B = 0` for every `t`. -/
lemma vecMul_expm_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (h : ∀ k : ℕ, x ᵥ* (A ^ k * B) = 0) (t : ℝ) :
    x ᵥ* (expm A t * B) = 0 := by
  have hs := (vecMulCLM x B).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have h0 : (fun k : ℕ => vecMulCLM x B (((k.factorial : ℝ)⁻¹) • (t • A) ^ k)) = 0 := by
    funext k
    rw [vecMulCLM_apply, smul_pow, smul_smul, Matrix.smul_mul, Matrix.vecMul_smul, h k,
      smul_zero, Pi.zero_apply]
  rw [h0] at hs
  exact hs.unique hasSum_zero

/-- Helper: if `xᵀe^{At}B = 0` on `[0,T]` with `T > 0`, then `xᵀA^kB = 0` for every `k`. -/
lemma vecMul_pow_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Set.Icc 0 T, x ᵥ* (expm A t * B) = 0) (k : ℕ) :
    x ᵥ* (A ^ k * B) = 0 := by
  have key : ∀ k : ℕ, ∀ t ∈ Set.Ioo 0 T, vecMulCLM x (A ^ k * B) (expm A t) = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simpa [vecMulCLM_apply] using h t (Set.Ioo_subset_Icc_self ht)
    | succ k ih =>
      intro t ht
      have hd : HasDerivAt (fun s => vecMulCLM x (A ^ k * B) (expm A s))
          (vecMulCLM x (A ^ k * B) (expm A t * A)) t :=
        (vecMulCLM x (A ^ k * B)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm A t)
      have hev : (fun s => vecMulCLM x (A ^ k * B) (expm A s)) =ᶠ[nhds t] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => ih s hs
      have h0 : HasDerivAt (fun s => vecMulCLM x (A ^ k * B) (expm A s)) 0 t :=
        (hasDerivAt_const t (0 : Fin m → ℝ)).congr_of_eventuallyEq hev
      have := hd.unique h0
      rwa [vecMulCLM_apply, Matrix.mul_assoc, ← Matrix.mul_assoc A, ← pow_succ'] at this
  have hcont : Continuous fun s => vecMulCLM x (A ^ k * B) (expm A s) :=
    (vecMulCLM x (A ^ k * B)).continuous.comp (continuous_expm A)
  have hcl := (Set.EqOn.closure (f := fun s => vecMulCLM x (A ^ k * B) (expm A s))
    (g := fun _ => 0) (key k) hcont continuous_const)
  rw [closure_Ioo hT.ne] at hcl
  have := hcl (Set.left_mem_Icc.mpr hT.le)
  simpa [vecMulCLM_apply, expm_zero] using this

/-- Helper: `xᵀ W_c x = ∫₀ᵀ ‖Bᵀe^{Aᵀt}x‖² dt`. -/
lemma gramian_quad (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (gramian A B T *ᵥ x) =
      ∫ t in (0)..T, (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B)) := by
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => expm A t * B * Bᵀ * (expm A t)ᵀ with hf
  have hcont : Continuous f :=
    ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hint : ∀ i j, IntervalIntegrable (fun t => f t i j) MeasureTheory.volume 0 T :=
    fun i j => (hcont.matrix_elem i j).intervalIntegrable 0 T
  have hq : x ⬝ᵥ (gramian A B T *ᵥ x) = ∫ t in (0)..T, x ⬝ᵥ (f t *ᵥ x) := by
    simp only [dotProduct, mulVec, gramian, of_apply]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_mul_const]; rfl
      · exact fun j _ => (hint i j).mul_const _
    · intro i _
      have h := (IntervalIntegrable.sum Finset.univ fun j _ => (hint i j).mul_const (x j))
      simpa only [Finset.sum_fn] using h.const_mul (x i)
  rw [hq]
  congr 1; ext t
  have : f t = (expm A t * B) * (expm A t * B)ᵀ := by
    simp only [hf, transpose_mul, Matrix.mul_assoc]
  rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_transpose]

/-- Helper: for `T > 0`, `xᵀ W_c x = 0` iff `xᵀ e^{At} B = 0` on `[0,T]`. -/
lemma gramian_quad_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    x ⬝ᵥ (gramian A B T *ᵥ x) = 0 ↔ ∀ t ∈ Set.Icc 0 T, x ᵥ* (expm A t * B) = 0 := by
  have hv : Continuous fun t => x ᵥ* (expm A t * B) :=
    (vecMulCLM x B).continuous.comp (continuous_expm A)
  have hg : Continuous fun t => (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B)) :=
    hv.dotProduct hv
  rw [gramian_quad]
  constructor
  · intro h0
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      (f := fun t => (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B))) hT.le
      (Filter.Eventually.of_forall fun t => by
        exact Fintype.sum_nonneg fun i => mul_self_nonneg _)
      (hg.intervalIntegrable 0 T)] at h0
    have hIcc := Measure.restrict_congr_set (μ := volume) (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := T))
    rw [hIcc] at h0
    have := Measure.eqOn_Icc_of_ae_eq volume hT.ne h0 hg.continuousOn continuousOn_const
    intro t ht
    exact dotProduct_self_eq_zero.mp (this ht)
  · intro h
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp [h t ht]

/-- Helper: `W_c w = ∫₀ᵀ e^{At}BBᵀe^{Aᵀt} w dt`. -/
lemma gramian_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (w : Fin n → ℝ) :
    gramian A B T *ᵥ w = ∫ t in (0)..T, (expm A t * B * Bᵀ * (expm A t)ᵀ) *ᵥ w := by
  have hF : Continuous fun t => expm A t * B * Bᵀ * (expm A t)ᵀ :=
    ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      (continuous_expm A).matrix_transpose)
  have hg : Continuous fun t => (expm A t * B * Bᵀ * (expm A t)ᵀ) *ᵥ w :=
    hF.matrix_mulVec continuous_const
  ext i
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).intervalIntegral_comp_comm
    (hg.intervalIntegrable (μ := volume) 0 T)
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  simp only [mulVec, dotProduct, gramian, of_apply]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const]
  · exact fun j _ => ((hF.matrix_elem i j).intervalIntegrable 0 T).mul_const _

/-- Helper: if `W_c` is invertible, `u(t) = Bᵀe^{Aᵀ(T-t)}W_c⁻¹(x₁ - e^{AT}x₀)` steers
`x₀` to `x₁`. -/
lemma finalState_steer (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hW : IsUnit (gramian A B T).det) (x₀ x₁ : Fin n → ℝ) :
    finalState A B T x₀ (fun t => Bᵀ *ᵥ ((expm A (T - t))ᵀ *ᵥ
      ((gramian A B T)⁻¹ *ᵥ (x₁ - expm A T *ᵥ x₀)))) = x₁ := by
  set w := (gramian A B T)⁻¹ *ᵥ (x₁ - expm A T *ᵥ x₀)
  have hint : (∫ τ in (0)..T, expm A (T - τ) *ᵥ (B *ᵥ (Bᵀ *ᵥ ((expm A (T - τ))ᵀ *ᵥ w)))) =
      gramian A B T *ᵥ w := by
    rw [gramian_mulVec]
    have := intervalIntegral.integral_comp_sub_left
      (fun s => (expm A s * B * Bᵀ * (expm A s)ᵀ) *ᵥ w) (a := 0) (b := T) T
    simp only [sub_self, sub_zero] at this
    rw [← this]
    congr 1; ext τ
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [finalState, hint, mulVec_mulVec, Matrix.mul_nonsing_inv _ hW, one_mulVec,
    add_sub_cancel]

/-- `l13:thm:gramian` — controllable on `[0,T]` iff `W_c(0,T)` is invertible
(equivalently positive definite). -/
theorem controllableOn_iff_gramian_posDef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ (gramian A B T).PosDef := by
  constructor
  · intro hc
    have hpsd := gramian_posSemidef A B hT.le
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun x hx => ?_
    refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => hx ?_
    rw [star_trivial] at h0
    have hz := (gramian_quad_eq_zero_iff A B hT x).mp h0.symm
    obtain ⟨u, -, hu⟩ := hc 0 x
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun v => x ⬝ᵥ v
        map_add' := dotProduct_add x
        map_smul' := fun c v => dotProduct_smul c x v }
    have hxx : x ⬝ᵥ x = 0 := by
      conv_lhs => arg 2; rw [← hu]
      rw [finalState, mulVec_zero, zero_add]
      by_cases hi : IntervalIntegrable (fun τ => expm A (T - τ) *ᵥ (B *ᵥ u τ)) volume 0 T
      · have h1 : x ⬝ᵥ (∫ τ in (0)..T, expm A (T - τ) *ᵥ (B *ᵥ u τ)) =
            ∫ τ in (0)..T, x ⬝ᵥ (expm A (T - τ) *ᵥ (B *ᵥ u τ)) :=
          (L.intervalIntegral_comp_comm hi).symm
        rw [h1, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
          intervalIntegral.integral_zero]
        intro τ hτ
        rw [Set.uIcc_of_le hT.le] at hτ
        simp only [mulVec_mulVec, dotProduct_mulVec]
        rw [hz (T - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, zero_dotProduct]
      · rw [intervalIntegral.integral_undef hi, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hxx
  · intro hW x₀ x₁
    refine ⟨_, admissible_of_continuous ?_ T,
      finalState_steer A B T (isUnit_iff_ne_zero.mpr hW.det_pos.ne') x₀ x₁⟩
    have hE : Continuous fun t => (expm A (T - t))ᵀ :=
      ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose
    exact continuous_const.matrix_mulVec (hE.matrix_mulVec continuous_const)

/-- Helper: for `T > 0`, `W_c(0,T) > 0` iff no `x ≠ 0` has `xᵀA^kB = 0` for all `k`. -/
lemma gramian_posDef_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    (gramian A B T).PosDef ↔ ∀ x : Fin n → ℝ, (∀ k : ℕ, x ᵥ* (A ^ k * B) = 0) → x = 0 := by
  have hpsd := gramian_posSemidef A B hT.le
  constructor
  · intro hW x hx
    by_contra hne
    have hpos := hW.dotProduct_mulVec_pos hne
    rw [star_trivial, (gramian_quad_eq_zero_iff A B hT x).mpr
      fun t _ => vecMul_expm_eq_zero A B x hx t] at hpos
    exact lt_irrefl _ hpos
  · intro H
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.1 fun x hx => ?_
    refine lt_of_le_of_ne (hpsd.dotProduct_mulVec_nonneg x) fun h0 => hx (H x ?_)
    rw [star_trivial] at h0
    exact vecMul_pow_eq_zero A B x hT ((gramian_quad_eq_zero_iff A B hT x).mp h0.symm)

/-- Helper: `uStar(τ) = (W_c⁻¹ z)ᵀ e^{A(T-τ)} B`. -/
lemma minEnergyInput_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (z : Fin n → ℝ) (τ : ℝ) :
    minEnergyInput A B T z τ = ((gramian A B T)⁻¹ *ᵥ z) ᵥ* (expm A (T - τ) * B) := by
  rw [minEnergyInput, mulVec_mulVec, ← transpose_mul, mulVec_transpose]

/-- Helper. -/
lemma continuous_minEnergyInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) : Continuous (minEnergyInput A B T z) := by
  have hE : Continuous fun t => (expm A (T - t))ᵀ :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose
  exact continuous_const.matrix_mulVec (hE.matrix_mulVec continuous_const)

/-- Helper: the energy of `uStar` is `zᵀ W_c⁻¹ z`. -/
lemma energy_minEnergyInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hW : IsUnit (gramian A B T).det) (z : Fin n → ℝ) :
    energy T (minEnergyInput A B T z) = z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) := by
  set w := (gramian A B T)⁻¹ *ᵥ z
  have h1 := intervalIntegral.integral_comp_sub_left
    (fun s => (w ᵥ* (expm A s * B)) ⬝ᵥ (w ᵥ* (expm A s * B))) (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at h1
  rw [energy]
  simp only [minEnergyInput_eq]
  rw [h1, ← gramian_quad, mulVec_mulVec, Matrix.mul_nonsing_inv _ hW, one_mulVec,
    dotProduct_comm]

/-- Helper: every admissible input steering `x₀` to `x₁` has energy
`energy uStar + ∫ ‖u - uStar‖²` (the cross term vanishes). -/
lemma energy_eq_add (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hW : IsUnit (gramian A B T).det) (x₀ x₁ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (hu : Admissible T u) (hfu : finalState A B T x₀ u = x₁) :
    let uStar := minEnergyInput A B T (x₁ - expm A T *ᵥ x₀)
    energy T u = energy T uStar + ∫ τ in (0)..T, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) ∧
      IntervalIntegrable (fun τ => (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ)) volume 0 T := by
  intro uStar
  set z := x₁ - expm A T *ᵥ x₀
  set w := (gramian A B T)⁻¹ *ᵥ z
  have hsc : Continuous uStar := continuous_minEnergyInput A B T z
  have hsA : Admissible T uStar := admissible_of_continuous hsc T
  set v : ℝ → Fin m → ℝ := fun τ => u τ - uStar τ with hv
  have hvL2 : MemLp v 2 (volume.restrict (Set.Ioc 0 T)) := hu.sub hsA
  have hvI : IntegrableOn v (Set.Ioc 0 T) := hvL2.integrable one_le_two
  have hiSS : IntervalIntegrable (fun τ => uStar τ ⬝ᵥ uStar τ) volume 0 T :=
    (hsc.dotProduct hsc).intervalIntegrable 0 T
  have hiSv : IntervalIntegrable (fun τ => uStar τ ⬝ᵥ v τ) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (integrableOn_dotProduct hsc hvI)
  have hivv : IntervalIntegrable (fun τ => v τ ⬝ᵥ v τ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    have : (fun τ => v τ ⬝ᵥ v τ) = fun τ => ∑ j, v τ j ^ 2 := by
      ext τ; simp [dotProduct, sq]
    rw [this]
    exact integrable_finsetSum _ fun j _ => (hvL2.eval j).integrable_sq
  -- the cross term vanishes
  have hG : Continuous fun τ => expm A (T - τ) * B :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mul continuous_const
  have hdrive : ∀ u' : ℝ → Fin m → ℝ, finalState A B T x₀ u' = x₁ →
      (∫ τ in (0)..T, (expm A (T - τ) * B) *ᵥ u' τ) = z := by
    intro u' h'
    rw [finalState] at h'
    simp only [← mulVec_mulVec]
    change _ = x₁ - expm A T *ᵥ x₀
    rw [← h', add_sub_cancel_left]
  have hcross : (∫ τ in (0)..T, uStar τ ⬝ᵥ v τ) = 0 := by
    have hGv : IntervalIntegrable (fun τ => (expm A (T - τ) * B) *ᵥ v τ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (integrableOn_mulVec hG hvI)
    let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun y => w ⬝ᵥ y
        map_add' := dotProduct_add w
        map_smul' := fun c y => dotProduct_smul c w y }
    have h1 : (∫ τ in (0)..T, uStar τ ⬝ᵥ v τ) =
        w ⬝ᵥ ∫ τ in (0)..T, (expm A (T - τ) * B) *ᵥ v τ := by
      rw [← show (∫ τ in (0)..T, w ⬝ᵥ ((expm A (T - τ) * B) *ᵥ v τ)) =
          w ⬝ᵥ ∫ τ in (0)..T, (expm A (T - τ) * B) *ᵥ v τ from L.intervalIntegral_comp_comm hGv]
      congr 1; ext τ
      change minEnergyInput A B T z τ ⬝ᵥ v τ = _
      rw [minEnergyInput_eq, dotProduct_mulVec]
    have hiu : IntervalIntegrable (fun τ => (expm A (T - τ) * B) *ᵥ u τ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (integrableOn_mulVec hG (admissible_integrableOn hu))
    have his : IntervalIntegrable (fun τ => (expm A (T - τ) * B) *ᵥ uStar τ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (integrableOn_mulVec hG (admissible_integrableOn hsA))
    rw [h1]
    simp only [hv, mulVec_sub]
    rw [intervalIntegral.integral_sub hiu his, hdrive u hfu,
      hdrive uStar (finalState_steer A B T hW x₀ x₁), sub_self, dotProduct_zero]
  refine ⟨?_, hivv⟩
  have hexp : ∀ τ, u τ ⬝ᵥ u τ = uStar τ ⬝ᵥ uStar τ + 2 * (uStar τ ⬝ᵥ v τ) + v τ ⬝ᵥ v τ := by
    intro τ
    have : u τ = uStar τ + v τ := by simp [hv]
    rw [this]
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (v τ) (uStar τ)]
    ring
  rw [energy, energy]
  simp only [hexp]
  rw [intervalIntegral.integral_add (hiSS.add (hiSv.const_mul 2)) hivv,
    intervalIntegral.integral_add hiSS (hiSv.const_mul 2), intervalIntegral.integral_const_mul,
    hcross, mul_zero, add_zero]

/-- `l13:thm:minenergy` — with `z = x(T) − e^{AT}x(0)`: `uStar` is admissible, steers
`x₀` to `x₁`, has energy `zᵀ W_c⁻¹ z`, and every other admissible input that
steers `x₀` to `x₁` uses at least as much energy. -/
theorem minEnergy (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T) (x₀ x₁ : Fin n → ℝ) :
    let z := x₁ - expm A T *ᵥ x₀
    let uStar := minEnergyInput A B T z
    Admissible T uStar ∧ finalState A B T x₀ uStar = x₁ ∧
      energy T uStar = z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ∧
      ∀ u, Admissible T u → finalState A B T x₀ u = x₁ → energy T uStar ≤ energy T u := by
  intro z uStar
  have hW : IsUnit (gramian A B T).det :=
    isUnit_iff_ne_zero.mpr ((controllableOn_iff_gramian_posDef A B hT).mp hc).det_pos.ne'
  refine ⟨admissible_of_continuous (continuous_minEnergyInput A B T z) T,
    finalState_steer A B T hW x₀ x₁, energy_minEnergyInput A B T hW z, fun u hu hfu => ?_⟩
  obtain ⟨hsplit, -⟩ := energy_eq_add A B hT hW x₀ x₁ u hu hfu
  rw [hsplit]
  have : 0 ≤ ∫ τ in (0)..T, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) :=
    intervalIntegral.integral_nonneg hT.le fun τ _ =>
      Fintype.sum_nonneg fun j => mul_self_nonneg _
  linarith

/-- `l13:thm:minenergy` (part: the least-energy input is unique) — under the
hypotheses of `minEnergy`, every
admissible input that steers `x₀` to `x₁` with the same energy as `uStar` equals `uStar`
almost everywhere on `(0,T]`. -/
theorem minEnergy_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (hc : ControllableOn A B T) (x₀ x₁ : Fin n → ℝ) :
    let z := x₁ - expm A T *ᵥ x₀
    let uStar := minEnergyInput A B T z
    ∀ u, Admissible T u → finalState A B T x₀ u = x₁ → energy T u = energy T uStar →
      u =ᵐ[volume.restrict (Set.Ioc 0 T)] uStar := by
  intro z uStar u hu hfu heq
  have hW : IsUnit (gramian A B T).det :=
    isUnit_iff_ne_zero.mpr ((controllableOn_iff_gramian_posDef A B hT).mp hc).det_pos.ne'
  obtain ⟨hsplit, hint⟩ := energy_eq_add A B hT hW x₀ x₁ u hu hfu
  have h0 : ∫ τ in (0)..T, (u τ - uStar τ) ⬝ᵥ (u τ - uStar τ) = 0 := by linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (Filter.Eventually.of_forall fun τ => by exact Fintype.sum_nonneg fun j => mul_self_nonneg _)
    hint] at h0
  filter_upwards [h0] with τ hτ
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hτ)

/-- Helper: `A^k B w` lies in the range of `𝒞(A,B)` for every `k`. -/
lemma pow_mul_mulVec_mem_range (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) (w : Fin m → ℝ) :
    (A ^ k * B) *ᵥ w ∈ LinearMap.range (ctrbMatrix A B).mulVecLin := by
  have hlow : ∀ i : Fin n, (A ^ (i : ℕ) * B) *ᵥ w ∈ LinearMap.range (ctrbMatrix A B).mulVecLin := by
    intro i
    refine ⟨fun p => if p.1 = i then w p.2 else 0, ?_⟩
    ext r
    simp only [mulVecLin_apply, ctrbMatrix, mulVec, dotProduct, of_apply,
      Fintype.sum_prod_type, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  obtain ⟨c, hc⟩ := pow_eq_sum_range A k
  rw [hc, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (hlow ⟨i, Finset.mem_range.mp hi⟩)

/-- Helper (Cayley–Hamilton): `xᵀA^kB = 0` for `k < n` implies it for all `k`. -/
lemma vecMul_pow_of_lt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (h : ∀ k < n, x ᵥ* (A ^ k * B) = 0) (k : ℕ) : x ᵥ* (A ^ k * B) = 0 := by
  obtain ⟨c, hc⟩ := pow_eq_sum_range A k
  rw [hc, Matrix.sum_mul, vecMul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Matrix.smul_mul, vecMul_smul, h i (Finset.mem_range.mp hi), smul_zero]

/-- Helper. -/
lemma vecMul_ctrbMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (p : Fin n × Fin m) :
    (x ᵥ* ctrbMatrix A B) p = (x ᵥ* (A ^ (p.1 : ℕ) * B)) p.2 := rfl

/-- Helper: `xᵀ𝒞 = 0` iff `xᵀA^kB = 0` for every `k`. -/
lemma vecMul_ctrbMatrix_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) :
    x ᵥ* ctrbMatrix A B = 0 ↔ ∀ k : ℕ, x ᵥ* (A ^ k * B) = 0 := by
  constructor
  · intro h
    refine vecMul_pow_of_lt A B x fun k hk => ?_
    ext j
    have := congrFun h (⟨k, hk⟩, j)
    rwa [vecMul_ctrbMatrix_apply] at this
  · intro h
    ext p
    rw [vecMul_ctrbMatrix_apply, h]
    rfl

/-- `l13:thm:kalman` (part: the rank condition) — controllable on `[0,T]` iff `rank 𝒞(A,B) = n`. -/
theorem controllableOn_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ (ctrbMatrix A B).rank = n := by
  rw [controllableOn_iff_gramian_posDef A B hT, gramian_posDef_iff A B hT, rank_eq_iff_vecMul]
  simp only [vecMul_ctrbMatrix_eq_zero_iff]

/-- `l13:thm:kalman` (part: for some and hence every T) — controllability does not depend on `T`. -/
theorem controllableOn_iff_of_pos (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') :
    ControllableOn A B T ↔ ControllableOn A B T' := by
  rw [controllableOn_iff_gramian_posDef A B hT, controllableOn_iff_gramian_posDef A B hT',
    gramian_posDef_iff A B hT, gramian_posDef_iff A B hT']

/-- `l13:cor:reachable` — `ℛ(W_c(0,T)) = ℛ(𝒞)` for every `T > 0`. -/
theorem range_gramian_eq_range_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    LinearMap.range (gramian A B T).mulVecLin = LinearMap.range (ctrbMatrix A B).mulVecLin := by
  have hpsd := gramian_posSemidef A B hT.le
  have hWT : (gramian A B T)ᵀ = gramian A B T := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hpsd.1
  refine range_mulVecLin_eq_of_ker _ _ fun x => ?_
  rw [hWT, ← hpsd.dotProduct_mulVec_zero_iff, star_trivial, gramian_quad_eq_zero_iff A B hT,
    mulVec_transpose, vecMul_ctrbMatrix_eq_zero_iff]
  exact ⟨fun h => vecMul_pow_eq_zero A B x hT h, fun h t _ => vecMul_expm_eq_zero A B x h t⟩

/-- `l13:pro:invariance` (part: 𝒞(P⁻¹AP, P⁻¹B) = P⁻¹𝒞(A,B)) — `𝒞(P⁻¹AP, P⁻¹B) = P⁻¹ 𝒞(A,B)`. -/
theorem ctrbMatrix_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    ctrbMatrix (P⁻¹ * A * P) (P⁻¹ * B) = P⁻¹ * ctrbMatrix A B := by
  have key : ∀ (k : ℕ) {l : ℕ} (C : Matrix (Fin n) (Fin l) ℝ),
      (P⁻¹ * A * P) ^ k * (P⁻¹ * C) = P⁻¹ * (A ^ k * C) := by
    intro k
    induction k with
    | zero => intro l C; simp
    | succ k ih =>
      intro l C
      have hstep : P⁻¹ * A * P * (P⁻¹ * C) = P⁻¹ * (A * C) := by
        rw [Matrix.mul_assoc (P⁻¹ * A) P, ← Matrix.mul_assoc P P⁻¹ C,
          Matrix.mul_nonsing_inv P hP, Matrix.one_mul, Matrix.mul_assoc]
      rw [pow_succ, Matrix.mul_assoc, hstep, ih, pow_succ, Matrix.mul_assoc]
  ext i p
  simp only [ctrbMatrix, Matrix.of_apply, Matrix.mul_apply]
  simp only [← Matrix.mul_apply]
  rw [key]

/-- Helper: for `T > 0`, controllable iff no `x ≠ 0` has `xᵀA^kB = 0` for all `k`. -/
lemma controllableOn_iff_vecMul (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ ∀ x : Fin n → ℝ, (∀ k : ℕ, x ᵥ* (A ^ k * B) = 0) → x = 0 :=
  (controllableOn_iff_gramian_posDef A B hT).trans (gramian_posDef_iff A B hT)

/-- `l13:thm:pbheig` — NOT controllable iff some nonzero left
eigenvector `η` of `A` (over `ℂ`) satisfies `ηᵀB = 0`. -/
theorem not_controllableOn_iff_exists_left_eigvec (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ¬ ControllableOn A B T ↔
      ∃ (η : Fin n → ℂ) (μ : ℂ), η ≠ 0 ∧ η ᵥ* toℂ A = μ • η ∧ η ᵥ* toℂ B = 0 := by
  rw [controllableOn_iff_vecMul A B hT]
  constructor
  · intro hnc
    push Not at hnc
    obtain ⟨x, hx, hx0⟩ := hnc
    let f : Module.End ℂ (Fin n → ℂ) := (toℂ A)ᵀ.mulVecLin
    let V : Submodule ℂ (Fin n → ℂ) := ⨅ k : ℕ, LinearMap.ker ((toℂ A ^ k * toℂ B)ᵀ.mulVecLin)
    have hmemV : ∀ η, η ∈ V ↔ ∀ k : ℕ, η ᵥ* (toℂ A ^ k * toℂ B) = 0 := by
      intro η
      simp only [V, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
    have hinv : ∀ η ∈ V, f η ∈ V := by
      intro η hη
      rw [hmemV] at hη ⊢
      intro k
      simp only [f, mulVecLin_apply, mulVec_transpose, vecMul_vecMul]
      rw [← Matrix.mul_assoc, ← pow_succ']
      exact hη (k + 1)
    have hxV : (fun i => (x i : ℂ)) ∈ V := by
      rw [hmemV]
      intro k
      rw [← toℂ_pow, ← toℂ_mul, ofReal_vecMul_toℂ, hx k]
      ext j; simp
    have hxne : (fun i => (x i : ℂ)) ≠ 0 := by
      intro h; apply hx0; ext i
      have := congrFun h i
      simpa using this
    have : Nontrivial V := ⟨⟨⟨_, hxV⟩, 0, fun h => hxne (congrArg Subtype.val h)⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (f.restrict hinv)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨v, μ, fun h => hv.2 (Subtype.ext h), ?_, ?_⟩
    · have := congrArg Subtype.val hv.apply_eq_smul
      simpa [f, LinearMap.restrict_apply, mulVec_transpose] using this
    · have := (hmemV v).mp v.2 0
      simpa using this
  · rintro ⟨η, μ, hη, hA, hB⟩ hctrl
    have hpow : ∀ k : ℕ, η ᵥ* toℂ (A ^ k * B) = 0 := by
      intro k
      rw [toℂ_mul, toℂ_pow, ← vecMul_vecMul, vecMul_pow_of_eigen hA, smul_vecMul, hB, smul_zero]
    have hre := hctrl (fun i => (η i).re) fun k => by
      rw [← re_vecMul_toℂ, hpow k]; ext; simp
    have him := hctrl (fun i => (η i).im) fun k => by
      rw [← im_vecMul_toℂ, hpow k]; ext; simp
    apply hη
    ext i
    apply Complex.ext
    · simpa using congrFun hre i
    · simpa using congrFun him i

/-- Helper: `rank [μI − A, B] = n` iff no `η ≠ 0` has `ηᵀA = μηᵀ` and `ηᵀB = 0`. -/
lemma rank_pbh_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (μ : ℂ) :
    (Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n ↔
      ∀ η : Fin n → ℂ, η ᵥ* toℂ A = μ • η → η ᵥ* toℂ B = 0 → η = 0 := by
  rw [rank_eq_iff_vecMul]
  refine forall_congr' fun η => ?_
  have hsplit : η ᵥ* Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B) = 0 ↔
      η ᵥ* toℂ A = μ • η ∧ η ᵥ* toℂ B = 0 := by
    have h1 : η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) = μ • η - η ᵥ* toℂ A := by
      rw [vecMul_sub, vecMul_smul, vecMul_one]
    constructor
    · intro h
      have hl : η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) = 0 := by
        ext j; have := congrFun h (Sum.inl j); simpa [vecMul, dotProduct] using this
      have hr : η ᵥ* toℂ B = 0 := by
        ext j; have := congrFun h (Sum.inr j); simpa [vecMul, dotProduct] using this
      rw [h1, sub_eq_zero] at hl
      exact ⟨hl.symm, hr⟩
    · rintro ⟨hA, hB⟩
      have hl : η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) = 0 := by
        rw [h1, hA, sub_self]
      ext (j | j)
      · have := congrFun hl j; simpa [vecMul, dotProduct] using this
      · have := congrFun hB j; simpa [vecMul, dotProduct] using this
  rw [hsplit]
  exact ⟨fun h hA hB => h ⟨hA, hB⟩, fun h ⟨hA, hB⟩ => h hA hB⟩

/-- `l13:thm:pbhrank` — controllable iff `rank [λI − A, B] = n` for every
eigenvalue `λ` of `A`. -/
theorem controllableOn_iff_pbh_rank (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ μ ∈ spectrum ℂ (toℂ A),
        (Matrix.fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n := by
  constructor
  · intro hc μ _
    rw [rank_pbh_iff]
    intro η hA hB
    by_contra hη
    exact (not_controllableOn_iff_exists_left_eigvec A B hT).mpr ⟨η, μ, hη, hA, hB⟩ hc
  · intro H
    by_contra hnc
    obtain ⟨η, μ, hη, hA, hB⟩ := (not_controllableOn_iff_exists_left_eigvec A B hT).mp hnc
    exact hη ((rank_pbh_iff A B μ).mp (H μ (mem_spectrum_of_left_eigvec hη hA)) η hA hB)

/-- Helper: Lyapunov uniqueness: if `A` is Hurwitz and `AX + XAᵀ = 0` then `X = 0`. -/
lemma lyap_homog_eq_zero (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : A * X + X * Aᵀ = 0) : X = 0 := by
  have hd : ∀ t, HasDerivAt (fun s => expm A s * X * (expm A s)ᵀ) 0 t := by
    intro t
    have := hasDerivAt_conj A X t
    rwa [hX, Matrix.mul_zero, Matrix.zero_mul] at this
  have hconst : ∀ t, expm A t * X * (expm A t)ᵀ = X := by
    intro t
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [this, expm_zero, transpose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  have ht := tendsto_conj A hA X i j
  simp only [hconst] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- Helper (gramianInf_eq). -/
lemma gramianInf_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k l : Fin n) :
    gramianInf A B k l = ∫ t in Set.Ioi 0, (expm A t * (B * Bᵀ) * (expm A t)ᵀ) k l := by
  simp only [gramianInf, of_apply, Matrix.mul_assoc]

/-- Helper (lyap_gramianInf). -/
lemma lyap_gramianInf (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) : A * gramianInf A B + gramianInf A B * Aᵀ = -(B * Bᵀ) := by
  set Y := B * Bᵀ
  set C : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => expm A t * Y * (expm A t)ᵀ with hC
  have hint := integrableOn_conj A hA Y
  have hcomm : ∀ t, A * C t + C t * Aᵀ = expm A t * (A * Y + Y * Aᵀ) * (expm A t)ᵀ := by
    intro t
    have h1 := expm_commute A t
    have h2 : Aᵀ * (expm A t)ᵀ = (expm A t)ᵀ * Aᵀ := by
      rw [← transpose_mul, ← transpose_mul, h1]
    simp only [hC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, h1, h2, Matrix.mul_assoc]
  have hint' : ∀ k l, IntegrableOn (fun t => C t k l) (Set.Ioi 0) := hint
  have hW' : ∀ k l, gramianInf A B k l = ∫ t in Set.Ioi 0, C t k l := gramianInf_eq A B
  set W := gramianInf A B
  ext i j
  have hLHS : (A * W + W * Aᵀ) i j = ∫ t in Set.Ioi 0, (A * C t + C t * Aᵀ) i j := by
    simp only [Matrix.add_apply, Matrix.mul_apply, hW']
    rw [integral_add (integrable_finsetSum _ fun k _ => (hint' k j).const_mul _)
      (integrable_finsetSum _ fun k _ => (hint' i k).mul_const _),
      integral_finsetSum _ fun k _ => (hint' k j).const_mul _,
      integral_finsetSum _ fun k _ => (hint' i k).mul_const _]
    simp only [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => C s i j)
      ((A * C t + C t * Aᵀ) i j) t := by
    intro t _
    rw [hcomm]
    exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_conj A Y t)
  have hf'int : IntegrableOn (fun t => (A * C t + C t * Aᵀ) i j) (Set.Ioi 0) := by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (integrable_finsetSum _ fun k _ => (hint' k j).const_mul _).add
      (integrable_finsetSum _ fun k _ => (hint' i k).mul_const _)
  have hcont : ContinuousWithinAt (fun s => C s i j) (Set.Ici 0) 0 :=
    ((continuous_conj A Y).matrix_elem i j).continuousWithinAt
  have := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hf'int (tendsto_conj A hA Y i j)
  rw [hLHS, this]
  simp [hC, expm_zero, Y]

/-- Helper (gramianInf_unique). -/
lemma gramianInf_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (W : Matrix (Fin n) (Fin n) ℝ) (hW : A * W + W * Aᵀ = -(B * Bᵀ)) :
    W = gramianInf A B := by
  have h := lyap_gramianInf A B hA
  have := lyap_homog_eq_zero A hA (W - gramianInf A B) (by
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hW, h, sub_self])
  exact sub_eq_zero.mp this

/-- Helper (gramianInf_quad). -/
lemma gramianInf_quad (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x : Fin n → ℝ) :
    IntegrableOn (fun t => (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B))) (Set.Ioi 0) ∧
    x ⬝ᵥ (gramianInf A B *ᵥ x) =
      ∫ t in Set.Ioi 0, (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B)) := by
  set f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => expm A t * B * Bᵀ * (expm A t)ᵀ with hf
  have hint : ∀ i j, IntegrableOn (fun t => f t i j) (Set.Ioi 0) := by
    intro i j
    have := integrableOn_conj A hA (B * Bᵀ) i j
    simpa only [hf, Matrix.mul_assoc] using this
  have hpt : ∀ t, x ⬝ᵥ (f t *ᵥ x) = (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B)) := by
    intro t
    have : f t = (expm A t * B) * (expm A t * B)ᵀ := by
      simp only [hf, transpose_mul, Matrix.mul_assoc]
    rw [this, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_transpose]
  have hgi : IntegrableOn (fun t => x ⬝ᵥ (f t *ᵥ x)) (Set.Ioi 0) := by
    simp only [dotProduct, mulVec]
    refine integrable_finsetSum _ fun i _ => ?_
    have h := integrable_finsetSum Finset.univ fun j _ => (hint i j).mul_const (x j)
    simpa only [Finset.sum_fn] using h.const_mul (x i)
  have hq : x ⬝ᵥ (gramianInf A B *ᵥ x) = ∫ t in Set.Ioi 0, x ⬝ᵥ (f t *ᵥ x) := by
    simp only [dotProduct, mulVec, gramianInf, of_apply]
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
      · simp only [MeasureTheory.integral_mul_const]; rfl
      · exact fun j _ => (hint i j).mul_const _
    · intro i _
      have h := integrable_finsetSum Finset.univ fun j _ => (hint i j).mul_const (x j)
      simpa only [Finset.sum_fn] using h.const_mul (x i)
  simp only [hpt] at hgi hq
  exact ⟨hgi, hq⟩

/-- Helper (gramianInf_transpose). -/
lemma gramianInf_transpose (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (gramianInf A B)ᵀ = gramianInf A B := by
  ext i j
  simp only [transpose_apply, gramianInf, of_apply]
  congr 1; ext t
  rw [← transpose_apply (expm A t * B * Bᵀ * (expm A t)ᵀ) i j]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Helper (gramianInf_posDef_iff). -/
lemma gramianInf_posDef_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T := by
  have hH : (gramianInf A B).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, gramianInf_transpose]
  constructor
  · intro hW T hT
    rw [controllableOn_iff_vecMul A B hT]
    intro x hx
    by_contra hne
    have hpos := hW.dotProduct_mulVec_pos hne
    rw [star_trivial, (gramianInf_quad A B hA x).2] at hpos
    simp [vecMul_expm_eq_zero A B x hx] at hpos
  · intro H
    have h1 := (controllableOn_iff_gramian_posDef A B one_pos).mp (H 1 one_pos)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    have hp := h1.dotProduct_mulVec_pos hx
    rw [star_trivial, gramian_quad, intervalIntegral.integral_of_le zero_le_one] at hp
    rw [star_trivial, (gramianInf_quad A B hA x).2]
    refine lt_of_lt_of_le hp (setIntegral_mono_set (gramianInf_quad A B hA x).1 ?_
      Set.Ioc_subset_Ioi_self.eventuallySubset)
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun t _ => Fintype.sum_nonneg fun i => mul_self_nonneg _)

/-- `l13:thm:infinite` — if `A` is Hurwitz, `W_{c,∞}` exists (the integrals
converge), is the unique solution of `AW + WAᵀ = −BBᵀ`, and is positive definite
iff the system is controllable. -/
theorem gramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => (expm A t * B * Bᵀ * (expm A t)ᵀ) i j) (Set.Ioi 0)) ∧
    A * gramianInf A B + gramianInf A B * Aᵀ = -(B * Bᵀ) ∧
    (∀ W, A * W + W * Aᵀ = -(B * Bᵀ) → W = gramianInf A B) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T) := by
  refine ⟨fun i j => ?_, lyap_gramianInf A B hA, gramianInf_unique A B hA,
    gramianInf_posDef_iff A B hA⟩
  simpa only [Matrix.mul_assoc] using integrableOn_conj A hA (B * Bᵀ) i j

/-- Helper: `𝒞_N v = ∑_k A^k B v_k`. -/
lemma ctrbMatrixN_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (v : Fin N × Fin m → ℝ) :
    ctrbMatrixN A B N *ᵥ v = ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ fun j => v (k, j) := by
  ext i
  simp only [ctrbMatrixN, mulVec, dotProduct, of_apply, Finset.sum_apply,
    Fintype.sum_prod_type]

/-- Helper: reversing the time index in the input sum. -/
lemma sum_rev_pow (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ)
    (w : Fin N → Fin m → ℝ) :
    ∑ k : Fin N, (A ^ (N - 1 - (k : ℕ)) * B) *ᵥ w k =
      ∑ k : Fin N, (A ^ (k : ℕ) * B) *ᵥ w k.rev := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 3; have := k.isLt; omega

/-- `l13:thm:dt` (part: controllable in N steps iff rank 𝒞_N = n) — every state
is reachable from every state in `N`
steps iff `rank 𝒞_N = n`. -/
theorem dt_reachable_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (N : ℕ) :
    (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrixN A B N).rank = n := by
  rw [rank_eq_iff_surj]
  constructor
  · intro h y
    obtain ⟨u, hu⟩ := h 0 y
    rw [dtState_eq, mulVec_zero, zero_add,
      sum_rev_pow A B N (fun k => u k)] at hu
    exact ⟨fun p => u p.1.rev p.2, by rw [ctrbMatrixN_mulVec, ← hu]⟩
  · intro h x₀ x₁
    obtain ⟨v, hv⟩ := h (x₁ - A ^ N *ᵥ x₀)
    refine ⟨fun k j => if hk : k < N then v (Fin.rev ⟨k, hk⟩, j) else 0, ?_⟩
    rw [dtState_eq,
      sum_rev_pow A B N (fun k j => if hk : (k : ℕ) < N then v (Fin.rev ⟨k, hk⟩, j) else 0)]
    simp only [Fin.is_lt, dite_true, Fin.eta, Fin.rev_rev]
    rw [← ctrbMatrixN_mulVec, hv, add_sub_cancel]

/-- `l13:thm:dt` (part: rank 𝒞 = n, and then n steps suffice) — if every state
is reachable in some number of steps,
then `n` steps suffice, and this happens iff `rank 𝒞(A,B) = n`. -/
theorem dt_reachable_iff_rank_ctrb (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    ((∃ N, ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrix A B).rank = n) ∧
      ((ctrbMatrix A B).rank = n → ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n = x₁) := by
  have hn : (ctrbMatrix A B).rank = n → ∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u n = x₁ :=
    fun h => (dt_reachable_iff A B n).mpr h
  refine ⟨⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨n, hn h⟩⟩, hn⟩
  rw [dt_reachable_iff, rank_eq_iff_surj] at hN
  rw [rank_eq_iff_surj]
  intro y
  obtain ⟨v, hv⟩ := hN y
  rw [ctrbMatrixN_mulVec] at hv
  have : y ∈ LinearMap.range (ctrbMatrix A B).mulVecLin := by
    rw [← hv]
    exact Submodule.sum_mem _ fun k _ => pow_mul_mulVec_mem_range A B k _
  obtain ⟨w, hw⟩ := this
  exact ⟨w, hw⟩

/-- Helper: `𝓛_r u = ∫₀ᵀ (e^{A(T-τ)}B) u(τ) dτ`. -/
lemma reachOp_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ)
    (u : ℝ → Fin m → ℝ) :
    reachOp A B T u = ∫ τ in (0)..T, (expm A (T - τ) * B) *ᵥ u τ := by
  simp only [reachOp, mulVec_mulVec]

/-- Helper: the integrand of `𝓛_r u` is integrable for admissible `u`. -/
lemma reachOp_integrable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : Admissible T u) :
    IntervalIntegrable (fun τ => (expm A (T - τ) * B) *ᵥ u τ) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (integrableOn_mulVec (continuous_expm_shift_mul A B T) (admissible_integrableOn hu))

/-- Helper: `x(T) = e^{AT}x(0) + 𝓛_r u`. -/
lemma finalState_eq_reachOp (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    finalState A B T x₀ u = expm A T *ᵥ x₀ + reachOp A B T u := rfl

/-- Helper: the shifted form of the Gramian (the proof of `gramian_eq_shifted`). -/
lemma gramian_eq_shifted_aux (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    gramian A B T =
      Matrix.of fun i j => ∫ τ in (0)..T, (expm A (T - τ) * B * Bᵀ * (expm A (T - τ))ᵀ) i j := by
  ext i j
  have := intervalIntegral.integral_comp_sub_left
    (fun s => (expm A s * B * Bᵀ * (expm A s)ᵀ) i j) (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at this
  simp only [gramian, of_apply, this]

/-- Helper: `𝓛_r^* z` is continuous. -/
lemma continuous_reachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) : Continuous (reachAdj A B T z) := by
  have hE : Continuous fun t => (expm A (T - t))ᵀ :=
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose
  exact continuous_const.matrix_mulVec (hE.matrix_mulVec continuous_const)

/-- Helper: `(𝓛_r^* z)(t) = zᵀe^{A(T-t)}B`. -/
lemma reachAdj_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) (t : ℝ) : reachAdj A B T z t = z ᵥ* (expm A (T - t) * B) := by
  rw [reachAdj, mulVec_mulVec, ← transpose_mul, mulVec_transpose]

/-- Helper: `⟨𝓛_r u, z⟩ = ⟨u, 𝓛_r^* z⟩` for admissible `u`. -/
lemma reachOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) {u : ℝ → Fin m → ℝ} (hu : Admissible T u) (z : Fin n → ℝ) :
    reachOp A B T u ⬝ᵥ z = ∫ t in (0)..T, u t ⬝ᵥ reachAdj A B T z t := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => z ⬝ᵥ v
      map_add' := dotProduct_add z
      map_smul' := fun c v => dotProduct_smul c z v }
  rw [dotProduct_comm, reachOp_eq]
  rw [← show (∫ τ in (0)..T, z ⬝ᵥ ((expm A (T - τ) * B) *ᵥ u τ)) =
      z ⬝ᵥ ∫ τ in (0)..T, (expm A (T - τ) * B) *ᵥ u τ from
    L.intervalIntegral_comp_comm (reachOp_integrable A B hT hu)]
  congr 1; ext t
  rw [reachAdj_eq, dotProduct_mulVec, dotProduct_comm]

/-- Helper: `𝓛_r 𝓛_r^* z = W_c(0, T) z`. -/
lemma reachOp_reachAdj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (z : Fin n → ℝ) :
    reachOp A B T (reachAdj A B T z) = gramian A B T *ᵥ z := by
  rw [gramian_eq_shifted_aux, matrix_intervalIntegral_mulVec]
  · simp only [reachOp, reachAdj, mulVec_mulVec, Matrix.mul_assoc]
  · exact (((continuous_expm_shift_mul A B T).matrix_mul continuous_const).matrix_mul
      ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_transpose)

/-- Helper: a vector orthogonal to `𝒩(Mᵀ)` lies in `𝓡(M)`. -/
lemma mem_range_of_orth_ker {ι : Type} [Fintype ι] (M : Matrix (Fin n) ι ℝ)
    (x : Fin n → ℝ) (h : ∀ z, Mᵀ *ᵥ z = 0 → x ⬝ᵥ z = 0) :
    x ∈ LinearMap.range M.mulVecLin := by
  classical
  have key : LinearMap.range (toEuclideanLin M) = (LinearMap.ker (toEuclideanLin Mᴴ))ᗮ := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.orthogonal_range,
      Submodule.orthogonal_orthogonal]
  have hx : WithLp.toLp 2 x ∈ LinearMap.range (toEuclideanLin M) := by
    rw [key, Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu' : Mᵀ *ᵥ WithLp.ofLp u = 0 := by
      have := congrArg WithLp.ofLp hu
      simpa [toLpLin_apply, conjTranspose_eq_transpose_of_trivial] using this
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [star_trivial] using h _ hu'
  obtain ⟨v, hv⟩ := hx
  refine ⟨WithLp.ofLp v, ?_⟩
  have := congrArg WithLp.ofLp hv
  simpa [toLpLin_apply] using this

/-- Helper: `W_c(0, T)` is symmetric (every `T`). -/
lemma gramian_transpose (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) :
    (gramian A B T)ᵀ = gramian A B T := by
  ext i j
  simp only [transpose_apply, gramian, of_apply]
  congr 1; ext t
  rw [← transpose_apply (expm A t * B * Bᵀ * (expm A t)ᵀ) i j]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Helper: `z ∈ 𝒩(W_c)` iff `zᵀe^{At}B = 0` on `[0, T]`. -/
lemma gramian_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (z : Fin n → ℝ) :
    gramian A B T *ᵥ z = 0 ↔ ∀ t ∈ Set.Icc 0 T, z ᵥ* (expm A t * B) = 0 := by
  rw [← (gramian_posSemidef A B hT.le).dotProduct_mulVec_zero_iff, star_trivial,
    gramian_quad_eq_zero_iff A B hT]

/-- Helper: the set reachable from the origin through `𝓛_r` is `𝓡(W_c)`. -/
lemma reachOp_image_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) :
    {x : Fin n → ℝ | ∃ u, Admissible T u ∧ reachOp A B T u = x} =
      (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine mem_range_of_orth_ker _ _ fun z hz => ?_
    rw [gramian_transpose, gramian_mulVec_eq_zero_iff A B hT] at hz
    rw [reachOp_dot A B hT.le hu, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)),
      intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [reachAdj_eq, hz (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, dotProduct_zero]
  · rintro ⟨z, rfl⟩
    exact ⟨reachAdj A B T z, admissible_of_continuous (continuous_reachAdj A B T z) T,
      reachOp_reachAdj A B T z⟩

/-- Helper: for `T > 0`, controllable on `[0, T]` iff `W_c(0, T)` is invertible. -/
lemma controllableOn_iff_isUnit_det (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔ IsUnit (gramian A B T).det := by
  constructor
  · intro hc
    exact isUnit_iff_ne_zero.mpr ((controllableOn_iff_gramian_posDef A B hT).mp hc).det_pos.ne'
  · intro hW x₀ x₁
    exact ⟨_, admissible_of_continuous (continuous_minEnergyInput A B T _) T,
      finalState_steer A B T hW x₀ x₁⟩

/-- Helper: the integrand `e^{At}BBᵀe^{Aᵀt}` of the Gramian is continuous. -/
lemma continuous_gramian_integrand (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    Continuous fun t => expm A t * B * Bᵀ * (expm A t)ᵀ :=
  ((((continuous_expm A).matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
    (continuous_expm A).matrix_transpose)

/-- Helper: `d/dt (e^{At}BBᵀe^{Aᵀt}) = A(e^{At}BBᵀe^{Aᵀt}) + (e^{At}BBᵀe^{Aᵀt})Aᵀ`. -/
lemma hasDerivAt_gramian_integrand (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s => expm A s * B * Bᵀ * (expm A s)ᵀ)
      (A * (expm A t * B * Bᵀ * (expm A t)ᵀ) + (expm A t * B * Bᵀ * (expm A t)ᵀ) * Aᵀ) t := by
  have h := hasDerivAt_conj A (B * Bᵀ) t
  have h1 := expm_commute A t
  have h2 : Aᵀ * (expm A t)ᵀ = (expm A t)ᵀ * Aᵀ := by
    rw [← transpose_mul, ← transpose_mul, h1]
  convert h using 1
  · ext s; simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A, h1, h2, Matrix.mul_assoc]

/-- Helper: `∫ (AC + CAᵀ) = A(∫C) + (∫C)Aᵀ`, entrywise, for continuous `C`. -/
lemma intervalIntegral_lyap (A : Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hC : Continuous C) (a b : ℝ) (i j : Fin n) :
    ∫ t in a..b, (A * C t + C t * Aᵀ) i j =
      (A * Matrix.of (fun k l => ∫ t in a..b, C t k l) +
        Matrix.of (fun k l => ∫ t in a..b, C t k l) * Aᵀ) i j := by
  have hCi : ∀ k l, IntervalIntegrable (fun t => C t k l) volume a b :=
    fun k l => (hC.matrix_elem k l).intervalIntegrable a b
  simp only [Matrix.add_apply, Matrix.mul_apply, of_apply]
  rw [intervalIntegral.integral_add
      ((IntervalIntegrable.sum Finset.univ fun k _ => (hCi k j).const_mul (A i k)).congr
        (fun t _ => by simp [Finset.sum_apply]))
      ((IntervalIntegrable.sum Finset.univ fun k _ => (hCi i k).mul_const (Aᵀ k j)).congr
        (fun t _ => by simp [Finset.sum_apply])),
    intervalIntegral.integral_finsetSum fun k _ => (hCi k j).const_mul _,
    intervalIntegral.integral_finsetSum fun k _ => (hCi i k).mul_const _]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- Helper: the final state in the coordinates `z = P⁻¹x`. -/
lemma finalState_similarity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (T : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) :
    finalState (P⁻¹ * A * P) (P⁻¹ * B) T x₀ u = P⁻¹ *ᵥ finalState A B T (P *ᵥ x₀) u := by
  have hPinv : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hP.ringInverse
  simp only [finalState, expm_similarity A P hP, mulVec_add, mulVec_mulVec,
    mulVec_intervalIntegral P⁻¹ hPinv]
  congr 1
  · rw [Matrix.mul_assoc]
  · congr 1; ext1 τ
    rw [Matrix.mul_assoc (P⁻¹ * expm A (T - τ)) P, ← Matrix.mul_assoc P,
      Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_assoc]

/-- Helper: for `k < N`, `A^k B w` lies in the range of `𝒞_N`. -/
lemma pow_mul_mulVec_mem_range_N (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {N k : ℕ} (hk : k < N) (w : Fin m → ℝ) :
    (A ^ k * B) *ᵥ w ∈ LinearMap.range (ctrbMatrixN A B N).mulVecLin := by
  classical
  refine ⟨fun p => if (p.1 : ℕ) = k then w p.2 else 0, ?_⟩
  rw [mulVecLin_apply, ctrbMatrixN_mulVec, Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
    simp only [this, ite_false]
    exact mulVec_zero _
  · simp

/-- Helper: `x(N) = Aᴺx(0) + 𝒞_N v` with `v` the reversed input sequence. -/
lemma dtState_eq_ctrb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    dtState A B x₀ u N = A ^ N *ᵥ x₀ + ctrbMatrixN A B N *ᵥ fun p => u p.1.rev p.2 := by
  rw [dtState_eq, sum_rev_pow A B N (fun k => u k), ctrbMatrixN_mulVec]

/-- Helper: reachable from the origin in `N` steps iff `rank 𝒞_N = n` (the proof of
`dt_reachableFromZero_iff`). -/
lemma dt_reachableFromZero_iff_aux (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔ (ctrbMatrixN A B N).rank = n := by
  constructor
  · intro h
    rw [rank_eq_iff_surj]
    intro y
    obtain ⟨u, hu⟩ := h y
    rw [dtState_eq_ctrb, mulVec_zero, zero_add] at hu
    exact ⟨_, hu⟩
  · intro h x₁
    exact (dt_reachable_iff A B N).mpr h 0 x₁

/-- Helper: a single-input pair is controllable iff the square controllability matrix is
nonsingular. -/
lemma controllableOn_iff_det_ctrb (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ((ctrbMatrix A B).submatrix id (fun k : Fin n => (k, (0 : Fin 1)))).det ≠ 0 := by
  rw [controllableOn_iff_rank_ctrb A B hT, rank_eq_iff_vecMul, Ne,
    ← Matrix.exists_vecMul_eq_zero_iff]
  push Not
  refine forall_congr' fun η => ?_
  have : η ᵥ* ctrbMatrix A B = 0 ↔
      η ᵥ* (ctrbMatrix A B).submatrix id (fun k : Fin n => (k, (0 : Fin 1))) = 0 := by
    constructor
    · intro h; ext k; exact congrFun h (k, 0)
    · intro h; ext ⟨k, j⟩; fin_cases j; exact congrFun h k
  rw [this]
  tauto

/-- `l13:thm:infinite` (part: symmetric positive semidefinite) — coverage addendum. Omitted
clause, verbatim: "[the limit] is symmetric positive semidefinite".
DECISION: Mathlib's `PosSemidef` includes symmetry (`IsHermitian` over `ℝ`). -/
theorem gramianInf_posSemidef (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    (gramianInf A B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, gramianInf_transpose]
  · rw [star_trivial, (gramianInf_quad A B hA x).2]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ =>
      Fintype.sum_nonneg fun i => mul_self_nonneg _

/-- `l13:thm:infinite` (part: the Loewner bound) — coverage addendum. Omitted clause,
verbatim: "Moreover $W_c(0, T) \le W_{c,\infty}$ for every $T$".
DECISION: `≤` is the Loewner order, `(Q - P).PosSemidef` (dictionary entry `loewner`).
DECISION: stronger than the book: stated for every real `T`,
not only the standing `T > 0`; for `T < 0` the oriented integral `W_c(0, T)` is negative
semidefinite, so the claim still holds. -/
theorem gramian_le_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) (T : ℝ) :
    (gramianInf A B - gramian A B T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, gramianInf_transpose,
      gramian_transpose]
  · rw [star_trivial, sub_mulVec, dotProduct_sub, (gramianInf_quad A B hA x).2, gramian_quad,
      sub_nonneg]
    set g : ℝ → ℝ := fun t => (x ᵥ* (expm A t * B)) ⬝ᵥ (x ᵥ* (expm A t * B)) with hg
    have hg0 : ∀ t, 0 ≤ g t := fun t => Fintype.sum_nonneg fun i => mul_self_nonneg _
    have hI : 0 ≤ ∫ t in Set.Ioi 0, g t := setIntegral_nonneg measurableSet_Ioi fun t _ => hg0 t
    rcases le_or_gt 0 T with hT | hT
    · rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set (gramianInf_quad A B hA x).1
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t _ => hg0 t))
        Set.Ioc_subset_Ioi_self.eventuallySubset
    · rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ t in T..0, g t := intervalIntegral.integral_nonneg hT.le fun t _ => hg0 t
      linarith

/-- `l13:thm:dt` (part: nondecreasing in N) — coverage addendum.
Clause, verbatim: "The reachable subspace $\RR(\CC_N)$ is nondecreasing in $N$". -/
theorem range_ctrbMatrixN_mono (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (N N' : ℕ) (hN : N ≤ N') :
    LinearMap.range (ctrbMatrixN A B N).mulVecLin ≤
      LinearMap.range (ctrbMatrixN A B N').mulVecLin := by
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_apply, ctrbMatrixN_mulVec]
  exact Submodule.sum_mem _ fun k _ =>
    pow_mul_mulVec_mem_range_N A B (lt_of_lt_of_le k.isLt hN) _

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
    gramian (P⁻¹ * A * P) (P⁻¹ * B) T = P⁻¹ * gramian A B T * (P⁻¹)ᵀ := by
  have hpt : ∀ t, expm (P⁻¹ * A * P) t * (P⁻¹ * B) * (P⁻¹ * B)ᵀ * (expm (P⁻¹ * A * P) t)ᵀ =
      P⁻¹ * (expm A t * B * Bᵀ * (expm A t)ᵀ) * (P⁻¹)ᵀ := by
    intro t
    rw [expm_similarity A P hP]
    have hc : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hP
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P⁻¹, hc, Matrix.one_mul, ← Matrix.mul_assoc (P⁻¹)ᵀ Pᵀ,
      ← transpose_mul, hc, transpose_one, Matrix.one_mul]
  simp only [gramian, hpt]
  exact intervalIntegral_conj P⁻¹ (P⁻¹)ᵀ _ (continuous_gramian_integrand A B) 0 T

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
    ControllableOn (P⁻¹ * A * P) (P⁻¹ * B) T ↔ ControllableOn A B T := by
  have hPP : ∀ x, P *ᵥ (P⁻¹ *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hP, one_mulVec]
  have hPP' : ∀ x, P⁻¹ *ᵥ (P *ᵥ x) = x := fun x => by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hP, one_mulVec]
  constructor
  · intro h x₀ x₁
    obtain ⟨u, hu, hx⟩ := h (P⁻¹ *ᵥ x₀) (P⁻¹ *ᵥ x₁)
    refine ⟨u, hu, ?_⟩
    rw [finalState_similarity A B P hP, hPP] at hx
    have := congrArg (P *ᵥ ·) hx
    simpa only [hPP] using this
  · intro h x₀ x₁
    obtain ⟨u, hu, hx⟩ := h (P *ᵥ x₀) (P *ᵥ x₁)
    exact ⟨u, hu, by rw [finalState_similarity A B P hP, hx, hPP']⟩

/-- `l13:pro:invariance` (part: 𝓡(Ĉ) = P⁻¹𝓡(𝒞)) — coverage addendum.
Clause, verbatim: "and the reachable subspaces correspond, $\RR(\hat\CC) = P^{-1}\RR(\CC)$".
`P⁻¹𝓡(𝒞)` is the image of the range of `𝒞(A, B)` under `x ↦ P⁻¹x`. -/
theorem range_ctrbMatrix_similarity (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    LinearMap.range (ctrbMatrix (P⁻¹ * A * P) (P⁻¹ * B)).mulVecLin =
      (LinearMap.range (ctrbMatrix A B).mulVecLin).map P⁻¹.mulVecLin := by
  rw [ctrbMatrix_similarity A B P hP, Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- `l13:thm:dt` (part: fewer than `n` steps) — coverage addendum. Omitted clause, verbatim:
"Reachability in fewer than $n$ steps is possible only if $m > 1$."
DECISION: "reachability" is `l13:def:dt`'s, from `x(0) = 0`. -/
theorem dt_reachable_lt_imp (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : N < n)
    (h : ∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) :
    1 < m := by
  have hr := (dt_reachableFromZero_iff_aux A B N).mp h
  have hle := (ctrbMatrixN A B N).rank_le_card_width
  rw [hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  by_contra hm
  push Not at hm
  have : N * m ≤ N := by nlinarith
  omega

/-- `l13:thm:infinite` (part: the limit) — coverage addendum. Omitted clause, verbatim:
"Then the limit $W_{c,\infty} = \lim_{T\to\infty}W_c(0, T) = \int_0^\infty
e^{At}BB^\T e^{A^\T t}\,dt$ exists".
The approved statement asserts only entrywise integrability on `(0, ∞)`.
DECISION: the limit is taken in the (entrywise) topology of matrices. -/
theorem gramian_tendsto_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    Tendsto (fun T => gramian A B T) atTop (𝓝 (gramianInf A B)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [gramian, gramianInf, of_apply]
  exact intervalIntegral_tendsto_integral_Ioi 0
    (by simpa only [Matrix.mul_assoc] using integrableOn_conj A hA (B * Bᵀ) i j) tendsto_id

/-- `l13:thm:infinite` (part: positive definite iff some, equivalently every, `W_c(0,T)`)
— coverage addendum. Omitted clause, verbatim: "$W_{c,\infty}$ is
positive definite if and
only if $W_c(0, T)$ is positive definite for some (equivalently, every) $T > 0$".
The approved statement has `(gramianInf A B).PosDef ↔ ∀ T, 0 < T → ControllableOn A B T`,
which goes through controllability rather than `W_c(0, T)` and has no "for some". -/
theorem gramianInf_posDef_iff_gramian (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsHurwitz A) :
    ((gramianInf A B).PosDef ↔ ∃ T, 0 < T ∧ (gramian A B T).PosDef) ∧
    ((gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef) := by
  have hall : (gramianInf A B).PosDef ↔ ∀ T, 0 < T → (gramian A B T).PosDef := by
    rw [gramianInf_posDef_iff A B hA]
    exact forall₂_congr fun T hT => controllableOn_iff_gramian_posDef A B hT
  refine ⟨⟨fun h => ⟨1, one_pos, hall.mp h 1 one_pos⟩, fun ⟨T, hT, hW⟩ => ?_⟩, hall⟩
  rw [gramianInf_posDef_iff A B hA]
  intro T' hT'
  exact (controllableOn_iff_of_pos A B hT hT').mp
    ((controllableOn_iff_gramian_posDef A B hT).mpr hW)

/-- `l13:thm:dt` (part: reachable in `N` steps, from the origin) — coverage addendum
(reformulation). Clause, verbatim: "The system $x(t+1) = Ax(t) + Bu(t)$ is reachable in
$N$ steps if and only if $\rank\,\CC_N = n$", with `l13:def:dt`: "reachable in $N$ steps
if for every $x(N) \in \R^n$ there is an input sequence $u(0), \dots, u(N-1)$ carrying
$x(0) = 0$ to $x(N)$". The approved `dt_reachable_iff` uses every-`x(0)`-to-every-`x(N)`
(the book's "controllable in `N` steps"); equivalent, but not the book's wording. -/
theorem dt_reachableFromZero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) :
    (∀ x₁ : Fin n → ℝ, ∃ u, dtState A B 0 u N = x₁) ↔ (ctrbMatrixN A B N).rank = n := by
  exact dt_reachableFromZero_iff_aux A B N

/-- `l13:thm:dt` (part: constant for N ≥ n) — coverage addendum. Clause, verbatim:
"[$\RR(\CC_N)$ is] constant for $N \ge n$", and from the next sentence
"$\rank\,\CC(A, B) = \rank\,\CC_n$". -/
theorem range_ctrbMatrixN_const (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ N, n ≤ N →
      LinearMap.range (ctrbMatrixN A B N).mulVecLin =
        LinearMap.range (ctrbMatrixN A B n).mulVecLin) ∧
    (ctrbMatrix A B).rank = (ctrbMatrixN A B n).rank := by
  refine ⟨fun N hN => le_antisymm ?_ (range_ctrbMatrixN_mono A B n N hN), rfl⟩
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_apply, ctrbMatrixN_mulVec]
  refine Submodule.sum_mem _ fun k _ => ?_
  obtain ⟨c, hc⟩ := pow_eq_sum_range A k
  rw [hc, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [Matrix.smul_mul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (pow_mul_mulVec_mem_range_N A B (Finset.mem_range.mp hi) _)

/-- `l13:thm:dt` (part: controllability in `N ≥ n` steps) — coverage addendum. Omitted clause,
verbatim: "The same condition is equivalent to controllability in $N \ge n$ steps."
"Controllability in `N` steps" is the book's term from `l13:def:dt`: "every $x(0)$ can be
carried to every $x(N)$". -/
theorem dt_controllable_ge_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (hN : n ≤ N) :
    (∀ x₀ x₁ : Fin n → ℝ, ∃ u, dtState A B x₀ u N = x₁) ↔ (ctrbMatrix A B).rank = n := by
  rw [dt_reachable_iff, rank_eq_iff_range_eq_top, rank_eq_iff_range_eq_top,
    (range_ctrbMatrixN_const A B).1 N hN]
  rfl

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
      (∫ t in (0)..T, u t ⬝ᵥ u t = 0 ↔ u =ᵐ[volume.restrict (Set.Ioc 0 T)] 0)) := by
  have hII : ∀ u v : ℝ → Fin m → ℝ, Admissible T u → Admissible T v →
      IntervalIntegrable (fun t => u t ⬝ᵥ v t) volume 0 T := fun u v hu hv =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (admissible_dot_integrable hu hv)
  refine ⟨fun u => rfl, MemLp.zero,
    fun u v a b hu hv => ⟨(hu.const_smul a).add (hv.const_smul b), ?_⟩,
    hII, fun u v _ _ => by simp_rw [dotProduct_comm], fun u v w a b hu hv hw => ?_,
    fun u hu => ⟨intervalIntegral.integral_nonneg hT.le fun t _ =>
      Fintype.sum_nonneg fun j => mul_self_nonneg _, ?_⟩⟩
  · simp only [reachOp_eq, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_add ((reachOp_integrable A B hT.le hu).smul a)
      ((reachOp_integrable A B hT.le hv).smul b)
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [intervalIntegral.integral_add ((hII u w hu hw).const_mul a) ((hII v w hv hw).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (f := fun t => u t ⬝ᵥ u t) hT.le
      (Filter.Eventually.of_forall fun t => by exact Fintype.sum_nonneg fun j => mul_self_nonneg _)
      (hII u u hu hu)]
    constructor
    · intro h; filter_upwards [h] with t ht; exact dotProduct_self_eq_zero.mp ht
    · intro h; filter_upwards [h] with t ht; simp [ht]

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
        (fun y => expm A T *ᵥ x₀ + y) '' {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} := by
  have _ := hT -- `0 < T` is not needed
  refine ⟨⟨fun hc => ?_, fun h x₀ x₁ => ?_⟩, ?_, fun x₀ => ?_⟩
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨u, hu, hx⟩ := hc 0 x
    exact ⟨u, hu, by rwa [finalState_eq_reachOp, mulVec_zero, zero_add] at hx⟩
  · obtain ⟨u, hu, hx⟩ := (Set.eq_univ_iff_forall.mp h) (x₁ - expm A T *ᵥ x₀)
    exact ⟨u, hu, by rw [finalState_eq_reachOp, hx, add_sub_cancel]⟩
  · ext x; simp [finalState_eq_reachOp]
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, finalState_eq_reachOp]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩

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
        *ᵥ z := by
  refine ⟨fun z => admissible_of_continuous (continuous_reachAdj A B T z) T,
    fun u hu z => reachOp_dot A B hT.le hu z, fun z => ?_⟩
  rw [reachOp_reachAdj, gramian_eq_shifted_aux]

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
      Function.Bijective (fun z => reachOp A B T (reachAdj A B T z))) := by
  have hfun : (fun z => reachOp A B T (reachAdj A B T z)) = (gramian A B T).mulVecLin := by
    ext1 z; rw [reachOp_reachAdj]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [reachOp_image_eq A B hT, hfun]; rfl
  · ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro h x ⟨u, hu, rfl⟩
      rw [reachOp_dot A B hT.le hu, intervalIntegral.integral_of_le hT.le,
        setIntegral_congr_ae (g := fun _ => (0 : ℝ)) measurableSet_Ioc, integral_zero]
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h
      filter_upwards [h] with t ht hmem
      simp [ht hmem]
    · intro h
      have h0 := h _ ⟨reachAdj A B T z, admissible_of_continuous (continuous_reachAdj A B T z) T,
        rfl⟩
      rw [reachOp_dot A B hT.le (admissible_of_continuous (continuous_reachAdj A B T z) T),
        intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
          (f := fun t => reachAdj A B T z t ⬝ᵥ reachAdj A B T z t) hT.le
          (Filter.Eventually.of_forall fun t => by
            exact Fintype.sum_nonneg fun j => mul_self_nonneg _)
          ((continuous_reachAdj A B T z).dotProduct
            (continuous_reachAdj A B T z) |>.intervalIntegrable 0 T)] at h0
      filter_upwards [h0] with t ht
      exact dotProduct_self_eq_zero.mp ht
  · rw [reachOp_image_eq A B hT, hfun]
    constructor
    · intro h
      have hs : Function.Surjective (gramian A B T).mulVecLin := fun y => by
        have : y ∈ (LinearMap.range (gramian A B T).mulVecLin : Set (Fin n → ℝ)) := by
          rw [h]; trivial
        exact this
      exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
    · intro h
      exact Set.eq_univ_of_forall fun y => h.2 y

/-- `l13:pro:gramianode` As a function of the final time, `d/dT W_c(0, T) =
A W_c(0, T) + W_c(0, T) Aᵀ + B Bᵀ` for every real `T`, and `W_c(0, 0) = 0`.
DECISION: the derivative is stated entrywise (`HasDerivAt` of each entry), which avoids
choosing a norm on matrices. DECISION: the identity for every real
`T` (it holds at `T = 0` and for `T < 0` as well, not only for `T > 0`). -/
theorem gramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => gramian A B S i j)
        ((A * gramian A B T + gramian A B T * Aᵀ + B * Bᵀ) i j) T) ∧
    gramian A B 0 = 0 := by
  set C : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => expm A t * B * Bᵀ * (expm A t)ᵀ with hC
  have hCc : Continuous C := continuous_gramian_integrand A B
  refine ⟨fun T i j => ?_, by ext i j; simp [gramian]⟩
  have hftc : HasDerivAt (fun S => gramian A B S i j) (C T i j) T := by
    simp only [gramian, of_apply]
    exact ((hCc.matrix_elem i j).integral_hasStrictDerivAt 0 T).hasDerivAt
  convert hftc using 1
  -- `C T = C 0 + ∫₀ᵀ C'` with `C' = AC + CAᵀ`, and `∫₀ᵀ (AC + CAᵀ) = AW + WAᵀ`.
  have hD : ∀ t, HasDerivAt (fun s => C s i j) ((A * C t + C t * Aᵀ) i j) t := fun t =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gramian_integrand A B t)
  have hDc : Continuous fun t => (A * C t + C t * Aᵀ) i j :=
    ((continuous_const.matrix_mul hCc).add (hCc.matrix_mul continuous_const)).matrix_elem i j
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun t _ => hD t) (hDc.intervalIntegrable 0 T)
  have hlin := intervalIntegral_lyap A C hCc 0 T i j
  rw [Matrix.add_apply, show gramian A B T = Matrix.of (fun k l => ∫ t in (0)..T, C t k l) from rfl,
    ← hlin, hF]
  simp [hC, expm_zero]

/-- `l13:pro:notions` On `[0, T]` the following are equivalent: (i) controllability;
(ii) reachability: from `x(0) = 0` every `x(T)` can be reached; (iii) controllability to
the origin: every `x(0)` can be transferred to `x(T) = 0`. -/
theorem controllability_notions_tfae (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (T : ℝ) (hT : 0 < T) :
    List.TFAE [ControllableOn A B T,
      ∀ x₁ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T 0 u = x₁,
      ∀ x₀ : Fin n → ℝ, ∃ u, Admissible T u ∧ finalState A B T x₀ u = 0] := by
  have _ := hT -- `0 < T` is not needed
  have hsurj : (∀ x : Fin n → ℝ, ∃ u, Admissible T u ∧ reachOp A B T u = x) →
      ControllableOn A B T := fun h x₀ x₁ => by
    obtain ⟨u, hu, hx⟩ := h (x₁ - expm A T *ᵥ x₀)
    exact ⟨u, hu, by rw [finalState_eq_reachOp, hx, add_sub_cancel]⟩
  tfae_have 1 → 2 := fun hc x₁ => hc 0 x₁
  tfae_have 2 → 1 := fun h => hsurj fun x => by
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, by rwa [finalState_eq_reachOp, mulVec_zero, zero_add] at hx⟩
  tfae_have 1 → 3 := fun hc x₀ => hc x₀ 0
  tfae_have 3 → 1 := fun h => hsurj fun x => by
    obtain ⟨u, hu, hx⟩ := h (-(expm A (-T) *ᵥ x))
    refine ⟨u, hu, ?_⟩
    rw [finalState_eq_reachOp, mulVec_neg, mulVec_mulVec, expm_mul_expm_neg, one_mulVec] at hx
    exact ((neg_add_eq_zero).mp hx).symm
  tfae_finish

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
          finalState A B T 0 u = x} ↔ |s| ≤ Real.sqrt lam) := by
  have hpd := (controllableOn_iff_gramian_posDef A B hT).mp hc
  have hWu : IsUnit (gramian A B T).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hE : {x : Fin n → ℝ | ∃ u, Admissible T u ∧ energy T u ≤ 1 ∧ finalState A B T 0 u = x} =
      {z | z ⬝ᵥ ((gramian A B T)⁻¹ *ᵥ z) ≤ 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, he, rfl⟩
      obtain ⟨-, -, hE', hmin⟩ := minEnergy A B hT hc 0 (finalState A B T 0 u)
      simp only [mulVec_zero, sub_zero] at hE' hmin
      rw [Set.mem_ofPred_eq]
      rw [← hE']
      exact (hmin u hu rfl).trans he
    · intro hx
      obtain ⟨hadm, hfin, hen, -⟩ := minEnergy A B hT hc 0 x
      simp only [mulVec_zero, sub_zero] at hadm hfin hen
      exact ⟨_, hadm, hen ▸ hx, hfin⟩
  refine ⟨hE, exists_psd_sqrt hpd.posSemidef, fun S hS hSS => ?_, ?_, fun lam v hv hev => ?_⟩
  · have hSt : Sᵀ = S := by
      have := hS.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hSu : IsUnit S.det := by
      have := hWu; rw [← hSS, det_mul] at this; exact isUnit_of_mul_isUnit_left this
    rw [hE]
    ext x
    constructor
    · intro hx
      have hx' : x = S *ᵥ (S⁻¹ *ᵥ x) := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
      refine ⟨S⁻¹ *ᵥ x, ?_, hx'⟩
      rw [← dotProduct_sq_inv_mulVec hSt hSu, ← hx', hSS]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      rw [Set.mem_ofPred_eq]
      rw [← hSS, dotProduct_sq_inv_mulVec hSt hSu]
      exact hv
  · refine ⟨fun i => ⇑(hpd.1.eigenvectorBasis i), hpd.1.eigenvalues, fun i j => ?_,
      fun i => hpd.1.mulVec_eigenvectorBasis i⟩
    have := orthonormal_iff_ite.mp hpd.1.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    exact this
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hlam : 0 < lam := by
      have := hpd.dotProduct_mulVec_pos hv0
      rwa [hev, star_trivial, dotProduct_smul, hv, smul_eq_mul, mul_one] at this
    have hinv : (gramian A B T)⁻¹ *ᵥ v = lam⁻¹ • v := by
      conv_lhs => rw [show v = lam⁻¹ • (lam • v) by
        rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]]
      rw [mulVec_smul, ← hev, mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]
    refine ⟨hlam, fun s => ?_⟩
    rw [hE, Set.mem_ofPred_eq, mulVec_smul, hinv, smul_smul, smul_dotProduct, dotProduct_smul, hv,
      Real.le_sqrt (abs_nonneg _) hlam.le, sq_abs, smul_eq_mul, smul_eq_mul, mul_one,
      ← mul_assoc, ← sq, mul_inv_le_iff₀ hlam, one_mul]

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
      (ControllableOn A B T ↔ W.PosDef)) := by
  refine ⟨?_, fun hA W hW => ?_⟩
  · tfae_have 1 ↔ 2 := controllableOn_iff_isUnit_det A B hT
    tfae_have 1 ↔ 3 := controllableOn_iff_rank_ctrb A B hT
    tfae_have 1 ↔ 4 := by
      rw [← not_iff_not, not_not, not_controllableOn_iff_exists_left_eigvec A B hT]
      exact ⟨fun ⟨η, μ, h⟩ => ⟨μ, η, h⟩, fun ⟨μ, η, h⟩ => ⟨η, μ, h⟩⟩
    tfae_have 1 ↔ 5 := controllableOn_iff_pbh_rank A B hT
    tfae_finish
  · rw [gramianInf_unique A B hA W hW, gramianInf_posDef_iff A B hA]
    exact ⟨fun hc T' hT' => (controllableOn_iff_of_pos A B hT hT').mp hc, fun h => h T hT⟩

/-- `l13:def:gramian` (part: the two forms) Clause, verbatim: "$W_c(0, T) = \int_0^T
e^{A(T-\tau)}BB^\T e^{A^\T(T-\tau)}\,d\tau = \int_0^T e^{At}BB^\T e^{A^\T t}\,dt$, the second form
by the substitution $t = T - \tau$." The approved `gramian` is the second form; this states
that it equals the first.
DECISION: for every real `T` (the substitution is valid for every `T`); entrywise. -/
theorem gramian_eq_shifted (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) :
    gramian A B T =
      Matrix.of fun i j => ∫ τ in (0)..T, (expm A (T - τ) * B * Bᵀ * (expm A (T - τ))ᵀ) i j := by
  exact gramian_eq_shifted_aux A B T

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
      {z | ∀ t ∈ Set.Icc 0 T, z ᵥ* (expm A t * B) = 0} := by
  refine ⟨controllableOn_iff_isUnit_det A B hT, reachOp_image_eq A B hT, ?_, ?_⟩
  · rw [reachOp_image_eq A B hT]
    ext z
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      mulVecLin_apply, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h
      exact ((gramian_posSemidef A B hT.le).dotProduct_mulVec_zero_iff (x := z)).mp
        (by rw [star_trivial, dotProduct_comm]; exact h z)
    · intro h y
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, gramian_transpose, h,
        zero_dotProduct]
  · ext z
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq]
    exact gramian_mulVec_eq_zero_iff A B hT z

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
    Module.finrank ℝ (LinearMap.range (ctrbMatrix A B).mulVecLin) = (ctrbMatrix A B).rank := by
  refine ⟨fun T hT => ⟨?_, ?_⟩, rfl⟩
  · ext z
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    rw [gramian_mulVec_eq_zero_iff A B hT, mulVec_transpose, vecMul_ctrbMatrix_eq_zero_iff]
    exact ⟨fun h => vecMul_pow_eq_zero A B z hT h, fun h t _ => vecMul_expm_eq_zero A B z h t⟩
  · have h1 : {x : Fin n → ℝ | ∃ u, Admissible T u ∧ finalState A B T 0 u = x} =
        {x | ∃ u, Admissible T u ∧ reachOp A B T u = x} := by
      ext x; simp [finalState_eq_reachOp]
    rw [h1, reachOp_image_eq A B hT, range_gramian_eq_range_ctrb A B hT]

/-- `l13:thm:pbhrank` (part: every `s ∈ ℂ`) The approved `controllableOn_iff_pbh_rank` is the
eigenvalue form ("It suffices to check the eigenvalues"). The theorem's main clause:
"controllable if and only if $\rank [sI - A, B] = n$ for every $s \in \C$".
Same convention as the approved statement: controllable on a fixed `[0, T]`, `T > 0`. -/
theorem pbh_rank_all (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ s : ℂ, (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B)).rank = n := by
  rw [controllableOn_iff_pbh_rank A B hT]
  refine ⟨fun h s => ?_, fun h s _ => h s⟩
  rw [rank_pbh_iff]
  intro η hA hB
  by_contra hη
  exact hη ((rank_pbh_iff A B s).mp (h s (mem_spectrum_of_left_eigvec hη hA)) η hA hB)

/-- Helper (no book label, l13:thm:modal): `rank P` plus the dimension of the left null space of
`P` is the number of rows. -/
lemma rank_add_finrank_ker_transpose_mulVecLin_complex (P : Matrix (Fin n) κ ℂ) :
    P.rank + Module.finrank ℂ (LinearMap.ker Pᵀ.mulVecLin) = n := by
  rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fin_fun]

/-- Helper (no book label, l13:thm:modal): for `η` vanishing off `S`, `ηᵀX` only sees the rows
of `X` in `S`. -/
lemma vecMul_eq_vecMul_submatrix_of_support {κ' : Type*} (S : Finset (Fin n)) (X : Matrix (Fin n) κ'
    ℂ)
    (η : Fin n → ℂ) (hη : ∀ i ∉ S, η i = 0) :
    η ᵥ* X = (fun i : S => η i) ᵥ* X.submatrix (fun i : S => (i : Fin n)) id := by
  ext j
  simp only [vecMul, dotProduct, submatrix_apply, id]
  rw [Finset.sum_coe_sort S (fun i => η i * X i j)]
  exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [hη i hi, zero_mul]).symm

/-- Helper (no book label, l13:thm:modal): if the left null space of `Q` consists of the `η`
vanishing off `S` with `ηᵀX = 0`, then `rank Q + |S| = n + rank X_S` (`X_S` the rows of `X`
in `S`). -/
lemma rank_add_card_eq_of_vecMul_eq_zero_iff {κ' : Type*} [Fintype κ'] (Q : Matrix (Fin n) κ ℂ)
    (X : Matrix (Fin n) κ' ℂ) (S : Finset (Fin n))
    (hQ : ∀ η : Fin n → ℂ, η ᵥ* Q = 0 ↔ (∀ i ∉ S, η i = 0) ∧ η ᵥ* X = 0) :
    Q.rank + S.card = n + (X.submatrix (fun i : S => (i : Fin n)) id).rank := by
  set XS := X.submatrix (fun i : S => (i : Fin n)) id
  have h1 := rank_add_finrank_ker_transpose_mulVecLin_complex Q
  have h2 : XS.rank + Module.finrank ℂ (LinearMap.ker XSᵀ.mulVecLin) = S.card := by
    rw [← rank_transpose, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  set K := LinearMap.ker Qᵀ.mulVecLin
  set K' := LinearMap.ker XSᵀ.mulVecLin
  have memK : ∀ η, η ∈ K ↔ (∀ i ∉ S, η i = 0) ∧ η ᵥ* X = 0 := fun η => by
    rw [← hQ, LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
  have memK' : ∀ ζ, ζ ∈ K' ↔ ζ ᵥ* XS = 0 := fun ζ => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]
  let r : (Fin n → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.funLeft ℂ ℂ (fun i : S => (i : Fin n))
  let g : K →ₗ[ℂ] K' := LinearMap.codRestrict K' (r.comp K.subtype) (fun η => by
    have hη := (memK η).1 η.2
    rw [memK']
    have := vecMul_eq_vecMul_submatrix_of_support S X η hη.1
    change (fun i : S => (η : Fin n → ℂ) i) ᵥ* X.submatrix (fun i : S => (i : Fin n)) id = 0
    rw [← this, hη.2])
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hab' : ∀ i : S, (a : Fin n → ℂ) i = (b : Fin n → ℂ) i := fun i =>
        congrFun (congrArg Subtype.val hab) i
      have ha := ((memK a).1 a.2).1
      have hb := ((memK b).1 b.2).1
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · exact hab' ⟨i, hi⟩
      · rw [ha i hi, hb i hi]
    · intro ζ
      let η : Fin n → ℂ := fun i => if h : i ∈ S then (ζ : S → ℂ) ⟨i, h⟩ else 0
      have hsupp : ∀ i ∉ S, η i = 0 := fun i hi => by simp [η, hi]
      have hres : (fun i : S => η i) = (ζ : S → ℂ) := by
        funext i; simp [η, i.2]
      have hηK : η ∈ K := by
        rw [memK]
        refine ⟨hsupp, ?_⟩
        rw [vecMul_eq_vecMul_submatrix_of_support S X η hsupp, hres]
        exact (memK' ζ).1 ζ.2
      exact ⟨⟨η, hηK⟩, Subtype.ext hres⟩
  have hfin : Module.finrank ℂ K = Module.finrank ℂ K' :=
    (LinearEquiv.ofBijective g hg).finrank_eq
  omega

/-- Helper (no book label, l13:thm:modal): for `J` in Jordan form, `ηᵀ(μI - J) = 0` iff `η`
vanishes off the last rows of the Jordan blocks for `μ`. -/
lemma vecMul_smul_one_sub_eq_zero_iff_of_isJordanForm {J : Matrix (Fin n) (Fin n) ℂ} (hJ :
    IsJordanForm J)
    (μ : ℂ) (η : Fin n → ℂ) :
    η ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) = 0 ↔
      ∀ i ∉ jordanLastRows J μ, η i = 0 := by
  have hN : ∀ i j : Fin n, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) i j =
      (if i = j then μ else 0) - J i j := fun i j => by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have memL : ∀ i, i ∈ jordanLastRows J μ ↔
      J i i = μ ∧ ∀ j : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0 := fun i => by
    simp [jordanLastRows]
  constructor
  · intro h
    have hcol : ∀ j, ∑ k, η k * ((if k = j then μ else 0) - J k j) = 0 := fun j => by
      have := congrFun h j
      simpa [vecMul, dotProduct, hN] using this
    suffices H : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → i ∉ jordanLastRows J μ → η i = 0 from
      fun i hi => H i i rfl hi
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro i hik hi
    rw [memL] at hi
    by_cases hii : J i i = μ
    · push Not at hi
      obtain ⟨j, hj, hJij⟩ := hi hii
      have h1 : J i j = 1 ∧ J i i = J j j := (hJ.2 i j hj).resolve_left hJij
      have hij : i ≠ j := fun e => by subst e; omega
      have hc := hcol j
      rw [Finset.sum_eq_single i] at hc
      · simpa [hij, h1.1] using hc
      · intro k _ hki
        by_cases hkj : k = j
        · subst hkj; simp [← h1.2, hii]
        · have h2 : (j : ℕ) ≠ k := fun e => hkj (Fin.ext e.symm)
          have h3 : (j : ℕ) ≠ k + 1 := fun e => hki (Fin.ext (by omega))
          simp [hkj, hJ.1 k j h2 h3]
      · simp
    · have hc := hcol i
      rw [Finset.sum_eq_single i] at hc
      · simp only [ite_true] at hc
        rcases mul_eq_zero.1 hc with h | h
        · exact h
        · exact absurd (sub_eq_zero.1 h).symm hii
      · intro k _ hki
        have hne : (i : ℕ) ≠ k := fun e => hki (Fin.ext e.symm)
        by_cases hk1 : (i : ℕ) = k + 1
        · rcases hJ.2 k i hk1 with h0 | ⟨_, hkk⟩
          · simp [hki, h0]
          · have hkL : k ∉ jordanLastRows J μ := by
              rw [memL]; rintro ⟨hk, -⟩; exact hii (by rw [← hkk]; exact hk)
            rw [ih k (by omega) k rfl hkL, zero_mul]
        · simp [hki, hJ.1 k i hne hk1]
      · simp
  · intro h
    ext j
    simp only [vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ jordanLastRows J μ
    · rw [memL] at hi
      rw [hN]
      by_cases hij : i = j
      · subst hij; simp [hi.1]
      · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · simp [hij, hi.2 j hj1]
        · have hne : (j : ℕ) ≠ i := fun e => hij (Fin.ext e.symm)
          simp [hij, hJ.1 i j hne hj1]
    · rw [h i hi, zero_mul]

/-- Helper (no book label, l13:thm:modal): `ηᵀ[P, X] = 0` iff `ηᵀP = 0` and `ηᵀX = 0`. -/
lemma vecMul_fromCols_eq_zero_iff {κ₁ κ₂ : Type*} (P : Matrix (Fin n) κ₁ ℂ)
    (X : Matrix (Fin n) κ₂ ℂ) (η : Fin n → ℂ) :
    η ᵥ* fromCols P X = 0 ↔ η ᵥ* P = 0 ∧ η ᵥ* X = 0 := by
  rw [vecMul_fromCols]
  constructor
  · intro h
    exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩
    funext j
    rcases j with j | j
    · exact congrFun h1 j
    · exact congrFun h2 j

/-- Helper (no book label, l13:thm:modal): the rows of `X` indexed by `S` are linearly
independent iff the submatrix `X_S` has rank `|S|`. -/
lemma linearIndependent_rows_iff_rank_submatrix (S : Finset (Fin n)) (X : Matrix (Fin n) κ ℂ) :
    LinearIndependent ℂ (fun i : S => X (i : Fin n)) ↔
      (X.submatrix (fun i : S => (i : Fin n)) id).rank = S.card := by
  rw [linearIndependent_iff_card_eq_finrank_span, rank_eq_finrank_span_row, Fintype.card_coe,
    Set.finrank, eq_comm]
  rfl

/-- Helper (no book label, l13:thm:modal): `M⁻¹(μI - A)M = μI - M⁻¹AM` for invertible `M`. -/
lemma conj_smul_one_sub (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    M⁻¹ * (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) * M =
      μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    nonsing_inv_mul _ hM]

/-- Helper (no book label, l13:thm:modal): similarity does not change `rank (μI - A)`. -/
lemma rank_smul_one_sub_conj (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M).rank =
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).rank := by
  rw [← conj_smul_one_sub A M hM μ, rank_mul_eq_left_of_isUnit_det _ _ hM,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det M hM)]

/-- Helper (no book label, l13:thm:modal): similarity does not change `rank [μI - A, B]`
(with `B ↦ M⁻¹B`). -/
lemma rank_fromCols_smul_one_sub_conj (A M : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) κ ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (M⁻¹ * B)).rank =
      (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) B).rank := by
  classical
  have e : fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (M⁻¹ * B) =
      M⁻¹ * fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) B *
        fromBlocks M 0 0 (1 : Matrix κ κ ℂ) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, ← conj_smul_one_sub A M hM μ]
    simp [Matrix.mul_assoc]
  have hdet : IsUnit (fromBlocks M 0 0 (1 : Matrix κ κ ℂ)).det := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact hM
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ hdet,
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_nonsing_inv_det M hM)]

/-- Helper (no book label, l13:thm:modal): `dim 𝒩(P) + rank P = n` for a square `P`. -/
lemma rank_add_finrank_ker_mulVecLin (P : Matrix (Fin n) (Fin n) ℂ) :
    P.rank + Module.finrank ℂ (LinearMap.ker P.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- Helper (no book label, l13:thm:modal): for `J` in Jordan form,
`rank (μI - J) + |last rows for μ| = n`. -/
lemma rank_smul_one_sub_add_card_jordanLastRows {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm J)
    (μ : ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J).rank + (jordanLastRows J μ).card = n := by
  have := rank_add_card_eq_of_vecMul_eq_zero_iff (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J)
    (0 : Matrix (Fin n) (Fin 0) ℂ) (jordanLastRows J μ) fun η => by
      rw [vecMul_smul_one_sub_eq_zero_iff_of_isJordanForm hJ, vecMul_zero]
      simp
  rw [this]
  simp

/-- Helper (no book label, l13:thm:modal): for `J = M⁻¹AM` in Jordan form, the number of
Jordan blocks for `μ` is `dim 𝒩(μI - A)`. -/
lemma card_jordanLastRows_eq_finrank_ker (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (jordanLastRows (M⁻¹ * A * M) μ).card =
      Module.finrank ℂ (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVecLin) := by
  have h1 := rank_smul_one_sub_add_card_jordanLastRows hJ μ
  have h2 := rank_add_finrank_ker_mulVecLin (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
  rw [rank_smul_one_sub_conj A M hM μ] at h1
  omega

/-- Helper (no book label, l13:thm:modal): for `J` in Jordan form,
`rank [μI - J, X] + |L| = n + rank X_L`, `L` the last rows of the blocks for `μ`. -/
lemma rank_fromCols_add_card_jordanLastRows {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm J)
    (μ : ℂ)
    (X : Matrix (Fin n) κ ℂ) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) X).rank + (jordanLastRows J μ).card =
      n + (X.submatrix (fun i : jordanLastRows J μ => (i : Fin n)) id).rank :=
  rank_add_card_eq_of_vecMul_eq_zero_iff _ X _ fun η => by
    rw [vecMul_fromCols_eq_zero_iff, vecMul_smul_one_sub_eq_zero_iff_of_isJordanForm hJ]

/-- Helper (no book label, l13:thm:modal): for a Jordan form `J = M⁻¹AM`, `B̂ = M⁻¹B`:
`rank [μI - A, B] = n` iff the rows of `B̂` at the last rows of the blocks for `μ` are
linearly independent. -/
lemma rank_fromCols_eq_iff_linearIndependent_jordanLastRows (A M : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) κ ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) B).rank = n ↔
      LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * A * M) μ => (M⁻¹ * B) (i : Fin n)) := by
  have h := rank_fromCols_add_card_jordanLastRows hJ μ (M⁻¹ * B)
  have hle := rank_le_card_height
    ((M⁻¹ * B).submatrix (fun i : jordanLastRows (M⁻¹ * A * M) μ => (i : Fin n)) id)
  rw [Fintype.card_coe] at hle
  rw [rank_fromCols_smul_one_sub_conj A M B hM μ] at h
  rw [linearIndependent_rows_iff_rank_submatrix]
  omega

/-- Helper (no book label, l13:thm:modal): for a Jordan form `J = M⁻¹AM` and `T > 0`,
controllable on `[0, T]` iff for every eigenvalue the rows of `M⁻¹B` at the last rows of its
Jordan blocks are linearly independent. -/
lemma controllableOn_iff_linearIndependent_jordanLastRows (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * toℂ A * M)) {T : ℝ} (hT : 0 < T) :
    ControllableOn A B T ↔
      ∀ ν ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
        (fun i : jordanLastRows (M⁻¹ * toℂ A * M) ν => (M⁻¹ * toℂ B) (i : Fin n)) := by
  rw [controllableOn_iff_pbh_rank A B hT]
  exact forall₂_congr fun ν _ => rank_fromCols_eq_iff_linearIndependent_jordanLastRows (toℂ A) M
      (toℂ B) hM hJ ν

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
        (fun i : jordanLastRows (M⁻¹ * toℂ A * M) ν => (M⁻¹ * toℂ B) (i : Fin n))) := by
  -- the counts hold for every `μ`; membership in the spectrum is not needed
  have _ := hμ
  have hcard := card_jordanLastRows_eq_finrank_ker (toℂ A) M hM hJ μ
  refine ⟨hcard, ?_, rank_fromCols_eq_iff_linearIndependent_jordanLastRows (toℂ A) M (toℂ B) hM hJ
      μ, ?_⟩
  · have h := rank_fromCols_add_card_jordanLastRows hJ μ (M⁻¹ * toℂ B)
    have hle := rank_le_card_height
      ((M⁻¹ * toℂ B).submatrix (fun i : jordanLastRows (M⁻¹ * toℂ A * M) μ => (i : Fin n)) id)
    rw [Fintype.card_coe] at hle
    have hL := Finset.card_le_univ (jordanLastRows (M⁻¹ * toℂ A * M) μ)
    rw [Fintype.card_fin] at hL
    rw [← hcard]
    omega
  · constructor
    · intro H
      exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ one_pos).1 (H 1
          one_pos)
    · intro H T hT
      exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ hT).2 H

/-- Helper (no book label, l13:thm:main): the block diagonal `jordanMatrix μ k h` is in Jordan
form (`IsJordanForm`): its `1`s sit inside the blocks, between equal diagonal entries. -/
lemma isJordanForm_jordanMatrix {q : ℕ} (μ : Fin q → ℂ) (k : Fin q → ℕ)
    (h : ∑ b, k b = n) : IsJordanForm (jordanMatrix μ k h) := by
  set e : (Σ b, Fin (k b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h) with he
  have hval : ∀ (b : Fin q) (x y : Fin (k b)),
      ((e ⟨b, y⟩ : Fin n) : ℕ) + x = ((e ⟨b, x⟩ : Fin n) : ℕ) + y := by
    intro b x y
    simp only [he, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
    omega
  have happ : ∀ p p' : Σ b, Fin (k b), jordanMatrix μ k h (e p) (e p') =
      blockDiagonal' (fun b => jordanBlock (k b) (μ b)) p p' := by
    intro p p'
    simp only [jordanMatrix, reindex_apply, submatrix_apply, he, Equiv.symm_apply_apply]
  have hdiag : ∀ (b : Fin q) (x : Fin (k b)), jordanMatrix μ k h (e ⟨b, x⟩) (e ⟨b, x⟩) = μ b := by
    intro b x
    rw [happ, blockDiagonal'_apply_eq]
    simp [jordanBlock]
  refine ⟨fun i j h1 h2 => ?_, fun i j h1 => ?_⟩
  · obtain ⟨⟨b, x⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b', y⟩, rfl⟩ := e.surjective j
    rw [happ]
    by_cases hb : b = b'
    · subst hb
      rw [blockDiagonal'_apply_eq]
      have hv := hval b x y
      have hxy : x ≠ y := fun hxy => h1 (by rw [hxy])
      have hxy' : (y : ℕ) ≠ (x : ℕ) + 1 := fun hh => h2 (by omega)
      simp [jordanBlock, hxy, hxy']
    · exact blockDiagonal'_apply_ne _ _ _ hb
  · obtain ⟨⟨b, x⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b', y⟩, rfl⟩ := e.surjective j
    by_cases hb : b = b'
    · subst hb
      right
      have hv := hval b x y
      have hxy' : (y : ℕ) = (x : ℕ) + 1 := by omega
      have hxy : x ≠ y := fun hxy => by rw [hxy] at hxy'; omega
      refine ⟨?_, by rw [hdiag, hdiag]⟩
      rw [happ, blockDiagonal'_apply_eq]
      simp [jordanBlock, hxy, hxy']
    · left
      rw [happ]
      exact blockDiagonal'_apply_ne _ _ _ hb

/-- Helper (no book label, l13:thm:main): every complex square matrix has a Jordan form in the
sense of `IsJordanForm` (from `l04:thm:jordan`). -/
lemma exists_isJordanForm_conj (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ IsJordanForm (M⁻¹ * A * M) := by
  have hfin : (spectrum ℂ A).Finite := Matrix.finite_spectrum A
  have := hfin.fintype
  let e := Fintype.equivFin (spectrum ℂ A)
  let lam : Fin (Fintype.card (spectrum ℂ A)) → ℂ := fun i => (e.symm i : ℂ)
  have hlam : Function.Injective lam := Subtype.val_injective.comp e.symm.injective
  have hσ : Set.range lam = spectrum ℂ A := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hz; exact ⟨e ⟨z, hz⟩, by simp [lam]⟩
  obtain ⟨q, ev, k, h, M, -, -, hM, -, hJ, -⟩ :=
    jordan_form A lam hlam hσ
  exact ⟨M, hM, hJ ▸ isJordanForm_jordanMatrix _ k h⟩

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
          (fun i : jordanLastRows (M⁻¹ * toℂ A * M) μ => (M⁻¹ * toℂ B) (i : Fin n)) := by
  constructor
  · intro hc M hM hJ
    exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ hT).1 hc
  · intro H
    obtain ⟨M, hM, hJ⟩ := exists_isJordanForm_conj (toℂ A)
    exact (controllableOn_iff_linearIndependent_jordanLastRows A B M hM hJ hT).2 (H M hM hJ)

/-! ### Time-varying systems (l13) -/

/-- Dictionary entry `ltvFinalState` (book l13:def:ltv; module
`Structure/Controllability`): the state at `t₁` of `ẋ = A(t)x + B(t)u` from `x(t₀) = x₀`, by the
variation-of-constants formula `Φ(t₁, t₀)x₀ + ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)u(τ) dτ` (l08:thm:forced). -/
noncomputable def ltvFinalState (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ) (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    Fin n → ℝ :=
  stm A t₁ t₀ *ᵥ x₀ + ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ)

/-- Dictionary entry `LTVControllableOn` (book l13:def:ltv;
module `Structure/Controllability`): `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]`: for every
`x(t₀)` and every `x(t₁)` some input piecewise continuous on `[t₀, t₁]` steers the one to the other.
DECISION: the book's inputs (piecewise continuous on `[t₀, t₁]`), not the `Admissible` (`L²`) inputs
of the time-invariant `ControllableOn`; the piecewise continuity of `A` and `B` is a hypothesis of
each theorem. -/
def LTVControllableOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t₀ t₁ : ℝ) : Prop :=
  ∀ x₀ x₁ : Fin n → ℝ, ∃ u : ℝ → Fin m → ℝ,
    IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u ∧ ltvFinalState A B t₀ t₁ x₀ u = x₁

/-- Dictionary entry `ltvGramian` (book l13:thm:ltv; module
`Structure/Controllability`): the controllability Gramian `W_c(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t₁,
τ)B(τ)B(τ)ᵀΦ(t₁, τ)ᵀ dτ`, entrywise. -/
noncomputable def ltvGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in t₀..t₁, (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): for piecewise continuous `u`, `v` on
`[a, b]`: `∫(u - v)ᵀ(u - v) = ∫uᵀu - 2∫vᵀu + ∫vᵀv`. -/
theorem intervalIntegral_dotProduct_sub_self {k : ℕ} {u v : ℝ → Fin k → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : IsPiecewiseContinuousOn (Icc a b) u)
    (hv : IsPiecewiseContinuousOn (Icc a b) v) :
    ∫ t in a..b, (u t - v t) ⬝ᵥ (u t - v t) =
      (∫ t in a..b, u t ⬝ᵥ u t) - 2 * (∫ t in a..b, v t ⬝ᵥ u t) + ∫ t in a..b, v t ⬝ᵥ v t := by
  have hp := hu.prodMk hv
  have i1 : IntervalIntegrable (fun t => u t ⬝ᵥ u t) volume a b :=
    hp.intervalIntegrable_comp hab (g := fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.1 ⬝ᵥ q.1)
      (by fun_prop)
  have i2 : IntervalIntegrable (fun t => v t ⬝ᵥ u t) volume a b :=
    hp.intervalIntegrable_comp hab (g := fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.2 ⬝ᵥ q.1)
      (by fun_prop)
  have i3 : IntervalIntegrable (fun t => v t ⬝ᵥ v t) volume a b :=
    hp.intervalIntegrable_comp hab (g := fun q : (Fin k → ℝ) × (Fin k → ℝ) => q.2 ⬝ᵥ q.2)
      (by fun_prop)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul 2),
    ← intervalIntegral.integral_add (i1.sub (i2.const_mul 2)) i3]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (u t) (v t)]
  ring

open Set in
/-- Helper (no book label, l13:thm:ltv): `τ ↦ (Φ(t₁, τ), B(τ))` is piecewise continuous on
`[t₀, t₁]`. -/
theorem ltv_pwc_pair (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) :
    IsPiecewiseContinuousOn (Icc t₀ t₁) (fun τ => (stm A t₁ τ, B τ)) :=
  (isPiecewiseContinuousOn_of_continuousOn
    (stm_snd ordConnected_Icc hA ⟨ht, le_rfl⟩).1).prodMk hB

/-- Helper (no book label, l13:thm:ltv): `vᵀΦBu = (BᵀΦᵀv)ᵀu`. -/
theorem dotProduct_stm_mulVec (Φ : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin n → ℝ) (u : Fin m → ℝ) :
    v ⬝ᵥ (Φ *ᵥ (B *ᵥ u)) = (Bᵀ *ᵥ (Φᵀ *ᵥ v)) ⬝ᵥ u := by
  rw [dotProduct_mulVec, dotProduct_mulVec, mulVec_transpose, mulVec_transpose, vecMul_vecMul]

open Set in
/-- Helper (no book label, l13:thm:ltv): `W_c(t₀, t₁)w = ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)B(τ)ᵀΦ(t₁, τ)ᵀw dτ`
(`𝓛_r𝓛_r^* = W_c`). -/
theorem ltvGramian_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) (w : Fin n → ℝ) :
    ltvGramian A B t₀ t₁ *ᵥ w =
      ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ ((B τ)ᵀ *ᵥ ((stm A t₁ τ)ᵀ *ᵥ w))) := by
  have hp := ltv_pwc_pair A B ht hA hB
  ext i
  have hM : ∀ j, IntervalIntegrable
      (fun τ => (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j) volume t₀ t₁ := fun j =>
    hp.intervalIntegrable_comp ht
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
        (q.1 * q.2 * q.2ᵀ * q.1ᵀ) i j) (by fun_prop)
  calc (ltvGramian A B t₀ t₁ *ᵥ w) i
      = ∑ j, (∫ τ in t₀..t₁, (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j) * w j := rfl
    _ = ∫ τ in t₀..t₁, ∑ j, (stm A t₁ τ * B τ * (B τ)ᵀ * (stm A t₁ τ)ᵀ) i j * w j := by
      rw [intervalIntegral.integral_finsetSum fun j _ => (hM j).mul_const (w j)]
      simp only [intervalIntegral.integral_mul_const]
    _ = _ := by
      rw [intervalIntegral_eval (fun i => hp.intervalIntegrable_comp ht
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ =>
          (q.1 *ᵥ (q.2 *ᵥ (q.2ᵀ *ᵥ (q.1ᵀ *ᵥ w)))) i) (by fun_prop))]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rfl

open Set in
/-- Helper (no book label, l13:thm:ltv): `vᵀ𝓛_r(u) = ∫ (𝓛_r^*v)(τ)ᵀu(τ) dτ`, with
`(𝓛_r^*v)(τ) = B(τ)ᵀΦ(t₁, τ)ᵀv`. -/
theorem ltv_dotProduct_integral (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B)
    {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuousOn (Icc t₀ t₁) u) (v : Fin n → ℝ) :
    v ⬝ᵥ (∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ)) =
      ∫ τ in t₀..t₁, ((B τ)ᵀ *ᵥ ((stm A t₁ τ)ᵀ *ᵥ v)) ⬝ᵥ u τ := by
  have hp := (ltv_pwc_pair A B ht hA hB).prodMk hu
  rw [dotProduct_intervalIntegral v (hp.intervalIntegrable_vec ht
    (g := fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) × (Fin m → ℝ) =>
      q.1.1 *ᵥ (q.1.2 *ᵥ q.2)) (by fun_prop))]
  exact intervalIntegral.integral_congr fun τ _ => dotProduct_stm_mulVec _ _ _ _

open Set in
/-- Helper (no book label, l13:thm:ltv): if `W_c(t₀, t₁)` is invertible, the input
`u⋆(t) = B(t)ᵀΦ(t₁, t)ᵀW_c⁻¹(x₁ - Φ(t₁, t₀)x₀)` is piecewise continuous and steers `x₀` to `x₁`. -/
theorem ltv_uStar_spec (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) (hW : IsUnit (ltvGramian A B t₀ t₁).det)
    (x₀ x₁ : Fin n → ℝ) :
    IsPiecewiseContinuousOn (Icc t₀ t₁) (fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ
      ((ltvGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - stm A t₁ t₀ *ᵥ x₀)))) ∧
    ltvFinalState A B t₀ t₁ x₀ (fun t => (B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ
      ((ltvGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - stm A t₁ t₀ *ᵥ x₀)))) = x₁ := by
  refine ⟨(ltv_pwc_pair A B ht hA hB).comp
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ => q.2ᵀ *ᵥ (q.1ᵀ *ᵥ
      ((ltvGramian A B t₀ t₁)⁻¹ *ᵥ (x₁ - stm A t₁ t₀ *ᵥ x₀)))) (by fun_prop), ?_⟩
  rw [ltvFinalState, ← ltvGramian_mulVec A B ht hA hB, mulVec_mulVec, mul_nonsing_inv _ hW,
    one_mulVec]
  abel

open Set in
/-- Helper (no book label, l13:thm:ltv): for every piecewise continuous input `u` steering `x₀` to
`x₁`, `∫ (B(t)ᵀΦ(t₁, t)ᵀw)ᵀu(t) dt = (x₁ - Φ(t₁, t₀)x₀)ᵀw`. -/
theorem ltv_uStar_dot (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Icc t₀ t₁) B) (x₀ x₁ w : Fin n → ℝ)
    {u : ℝ → Fin m → ℝ} (hu : IsPiecewiseContinuousOn (Icc t₀ t₁) u)
    (hux : ltvFinalState A B t₀ t₁ x₀ u = x₁) :
    ∫ t in t₀..t₁, ((B t)ᵀ *ᵥ ((stm A t₁ t)ᵀ *ᵥ w)) ⬝ᵥ u t =
      (x₁ - stm A t₁ t₀ *ᵥ x₀) ⬝ᵥ w := by
  rw [← ltv_dotProduct_integral A B ht hA hB hu w, dotProduct_comm, ← hux, ltvFinalState,
    add_sub_cancel_left]

/-- `l13:def:ltv` Controllability on `[t₀, t₁]` of `ẋ = A(t)x + B(t)u`, unfolded: for every
`x(t₀)` and every `x(t₁)` there is an input `u`, piecewise continuous on `[t₀, t₁]`, with
`x(t₁) = Φ(t₁, t₀)x(t₀) + ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)u(τ) dτ`.
DECISION: the definition is `LTVControllableOn`; the book's piecewise continuity of
`A(·)`, `B(·)` is not needed to unfold it and is a hypothesis of the theorems that use it. -/
theorem ltvControllableOn_iff_formula (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (t₀ t₁ : ℝ) :
    LTVControllableOn A B t₀ t₁ ↔
      ∀ x₀ x₁ : Fin n → ℝ, ∃ u : ℝ → Fin m → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u ∧
        x₁ = stm A t₁ t₀ *ᵥ x₀ + ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ) := by
  exact forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- `l13:thm:ltv` (part: Gramian test) `ẋ = A(t)x + B(t)u` is controllable on `[t₀, t₁]` iff
`W_c(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t₁, τ)B(τ)B(τ)ᵀΦ(t₁, τ)ᵀ dτ` is invertible.
DECISION: `A(·)`, `B(·)` piecewise continuous on `[t₀, t₁]` (l13:def:ltv), `t₀ < t₁`;
invertible = `IsUnit det`. -/
theorem ltvControllableOn_iff_ltvGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hB : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) B) :
    LTVControllableOn A B t₀ t₁ ↔ IsUnit (ltvGramian A B t₀ t₁).det := by
  constructor
  · intro hc
    by_contra hW
    have hdet : (ltvGramian A B t₀ t₁).det = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hW
    obtain ⟨v, hv, hWv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨u, hu, hux⟩ := hc 0 v
    set g : ℝ → Fin m → ℝ := fun τ => (B τ)ᵀ *ᵥ ((stm A t₁ τ)ᵀ *ᵥ v) with hgdef
    have hg : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) g := (ltv_pwc_pair A B ht.le hA hB).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ => q.2ᵀ *ᵥ (q.1ᵀ *ᵥ v))
      (by fun_prop)
    have h1 : ∫ τ in t₀..t₁, g τ ⬝ᵥ g τ = 0 := by
      rw [← ltv_dotProduct_integral A B ht.le hA hB hg v, ← ltvGramian_mulVec A B ht.le hA hB,
        hWv, dotProduct_zero]
    obtain ⟨S, hS⟩ := (hg.comp (g := fun x : Fin m → ℝ => x ⬝ᵥ x)
      (by fun_prop)).eq_zero_of_integral_eq_zero ht
      (fun t _ => dotProduct_self_nonneg' (g t)) h1
    have hL : ∫ τ in t₀..t₁, stm A t₁ τ *ᵥ (B τ *ᵥ u τ) = v := by
      simpa [ltvFinalState] using hux
    have h2 : v ⬝ᵥ v = 0 := by
      conv_lhs => arg 2; rw [← hL]
      rw [ltv_dotProduct_integral A B ht.le hA hB hu v]
      refine intervalIntegral_eq_zero_of_eq_zero_off_finset ht.le S fun t htI htS => ?_
      have := dotProduct_self_eq_zero.1 (hS t htI htS)
      simp only [hgdef] at this
      rw [this, zero_dotProduct]
    exact hv (dotProduct_self_eq_zero.1 h2)
  · intro hW x₀ x₁
    exact ⟨_, ltv_uStar_spec A B ht.le hA hB hW x₀ x₁⟩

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
        ltvFinalState A B t₀ t₁ x₀ u = x₁ → E uStar ≤ E u := by
  intro W z uStar E
  have hW := (ltvControllableOn_iff_ltvGramian A B ht hA hB).1 hc
  obtain ⟨hpc, hfs⟩ := ltv_uStar_spec A B ht.le hA hB hW x₀ x₁
  have key : ∀ u, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) u →
      ltvFinalState A B t₀ t₁ x₀ u = x₁ → ∫ t in t₀..t₁, uStar t ⬝ᵥ u t = z ⬝ᵥ (W⁻¹ *ᵥ z) :=
    fun u hu hux => ltv_uStar_dot A B ht.le hA hB x₀ x₁ _ hu hux
  have hE : E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) := key uStar hpc hfs
  refine ⟨hpc, hfs, hE, fun u hu hux => ?_⟩
  have hnn : 0 ≤ ∫ t in t₀..t₁, (u t - uStar t) ⬝ᵥ (u t - uStar t) :=
    intervalIntegral.integral_nonneg ht.le fun t _ => dotProduct_self_nonneg' _
  rw [intervalIntegral_dotProduct_sub_self ht.le hu hpc, key u hu hux] at hnn
  change 0 ≤ E u - 2 * (z ⬝ᵥ (W⁻¹ *ᵥ z)) + E uStar at hnn
  linarith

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
        ∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S → u t = uStar t := by
  intro W z uStar E u hu hux hEu
  obtain ⟨hpc, hfs, hE, -⟩ := ltv_minEnergy A B ht hA hB hc x₀ x₁
  have h0 : ∫ t in t₀..t₁, (u t - uStar t) ⬝ᵥ (u t - uStar t) = 0 := by
    rw [intervalIntegral_dotProduct_sub_self ht.le hu hpc,
      ltv_uStar_dot A B ht.le hA hB x₀ x₁ _ hu hux]
    change E u - 2 * (z ⬝ᵥ (W⁻¹ *ᵥ z)) + E uStar = 0
    have hE' : E uStar = z ⬝ᵥ (W⁻¹ *ᵥ z) := hE
    rw [hEu, hE']; ring
  obtain ⟨S, hS⟩ := ((hu.prodMk hpc).comp (g := fun q : (Fin m → ℝ) × (Fin m → ℝ) =>
    (q.1 - q.2) ⬝ᵥ (q.1 - q.2)) (by fun_prop)).eq_zero_of_integral_eq_zero ht
    (fun t _ => dotProduct_self_nonneg' _) h0
  exact ⟨S, fun t htI htS => sub_eq_zero.1 (dotProduct_self_eq_zero.1 (hS t htI htS))⟩

/-- Dictionary entry `slidingGramian` (book l17:lem:wdot, defined in the prose of §17.6.1
before it; module `Structure/Controllability`): the sliding-window Gramian
`W̄_T(t) = ∫_t^{t+T} Φ(t, τ)B(τ)B(τ)ᵀΦ(t, τ)ᵀ dτ` of `ẋ = A(t)x + B(t)u`, entrywise (as the approved
`ltvGramian`), with `Φ` the approved `stm`. -/
noncomputable def slidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in t..(t + T), (stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ) i j

/-- Dictionary entry `weightedSlidingGramian` (book l17:cor:rate, defined in the prose before
it; module `Structure/Controllability`): the weighted sliding-window Gramian
`W̄_T^{(γ)}(t) = ∫_t^{t+T} e^{2γ(t - τ)}Φ(t, τ)B(τ)B(τ)ᵀΦ(t, τ)ᵀ dτ`, entrywise. -/
noncomputable def weightedSlidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T γ t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in t..(t + T),
    Real.exp (2 * γ * (t - τ)) * (stm A t τ * B τ * (B τ)ᵀ * (stm A t τ)ᵀ) i j

/-- Dictionary entry `IsUniformlyControllable` (book l17:thm:ltv, defined in the prose of
§17.6.1; module `Structure/Controllability`): `ẋ = A(t)x + B(t)u` is uniformly controllable with
horizon `T` and constants `c₁`, `c₂`: `0 < c₁ ≤ c₂` and `c₁I ≤ W̄_T(t) ≤ c₂I` for all real `t`
(Loewner order, `slidingGramian`).
DECISION: the constants are arguments (the book names them in l17:thm:ltv and l17:cor:rate);
"uniformly controllable with horizon `T`" alone is `∃ c₁ c₂, IsUniformlyControllable A B T c₁ c₂`.
"For all `t`" ranges over all of `ℝ`. -/
def IsUniformlyControllable (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (T c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ t : ℝ,
    (slidingGramian A B T t - c₁ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) - slidingGramian A B T t).PosSemidef

/-- Helper (no book label, l17:lem:wdot): `∫ (X C(τ) Y)ᵢⱼ = (X (∫ C) Y)ᵢⱼ`, entrywise, for
continuous `C`. -/
lemma intervalIntegral_mul_mul_entry (X Y : Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin n) (Fin n) ℝ) (hC : Continuous C) (a b : ℝ) (i j : Fin n) :
    ∫ τ in a..b, (X * C τ * Y) i j =
      (X * Matrix.of (fun k l => ∫ τ in a..b, C τ k l) * Y) i j := by
  have hCe : ∀ k l, Continuous fun τ => C τ k l := fun k l => hC.matrix_elem k l
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun l _ =>
    (continuous_finsetSum _ fun k _ => ((hCe k l).const_mul _).mul_const _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (((hCe k l).const_mul _).mul_const _).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Helper (no book label, l17:lem:wdot): `d/dt ∫_t^{t+T} f = f(t + T) - f(t)` for continuous
`f`. -/
lemma hasDerivAt_integral_sliding {f : ℝ → ℝ} (hf : Continuous f) (T t : ℝ) :
    HasDerivAt (fun u => ∫ τ in u..(u + T), f τ) (f (t + T) - f t) t := by
  have hF : ∀ s, HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, f τ) (f s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have h1 : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..(u + T), f τ) (f (t + T)) t := by
    have := (hF (t + T)).comp t ((hasDerivAt_id t).add_const T)
    simpa [Function.comp_def] using this
  have heq : (fun u => ∫ τ in u..(u + T), f τ) =
      fun u => (∫ τ in (0 : ℝ)..(u + T), f τ) - ∫ τ in (0 : ℝ)..u, f τ := by
    funext u
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
  rw [heq]
  exact h1.sub (hF t)

/-- `l17:lem:wdot` For continuous, bounded `A(·)`, `B(·)` and a horizon `T > 0`, the sliding-window
Gramian `W̄_T(t)` is differentiable and
`(d/dt)W̄_T(t) = A(t)W̄_T(t) + W̄_T(t)A(t)ᵀ + E(t) - B(t)B(t)ᵀ`, where
`E(t) = Φ(t, t + T)B(t + T)B(t + T)ᵀΦ(t, t + T)ᵀ ≥ 0`.
DECISION: the §17.6.1 standing assumption "continuous and bounded" is `Continuous A`,
`Continuous B` and a uniform bound on the entries; the derivative is a matrix derivative in the
local `linftyOp` norm (approved `conv-ltv-coefficients`). -/
theorem hasDerivAt_slidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAb : ∃ M : ℝ, ∀ t i j, |A t i j| ≤ M) (hBb : ∃ M : ℝ, ∀ t i j, |B t i j| ≤ M)
    (T : ℝ) (hT : 0 < T) (t : ℝ) :
    let E := stm A t (t + T) * B (t + T) * (B (t + T))ᵀ * (stm A t (t + T))ᵀ
    HasDerivAt (slidingGramian A B T)
      (A t * slidingGramian A B T t + slidingGramian A B T t * (A t)ᵀ + E - B t * (B t)ᵀ) t ∧
    E.PosSemidef := by
  have _ := hAb
  have _ := hBb
  have _ := hT
  intro E
  have hpc : IsPiecewiseContinuousOn Set.univ A :=
    isPiecewiseContinuousOn_of_continuousOn hA.continuousOn
  have hmul : ∀ a b c : ℝ, stm A a b * stm A b c = stm A a c := fun a b c =>
    stm_mul_stm Set.ordConnected_univ hpc trivial trivial trivial
  have hd0 : ∀ s, HasDerivAt (fun u => stm A u 0) (A s * stm A s 0) s := fun s =>
    hasDerivWithinAt_univ.1 (stm_hasDerivWithinAt_matrix Set.ordConnected_univ hpc trivial
      trivial hA.continuousWithinAt)
  have hc0 : Continuous fun τ => stm A 0 τ :=
    continuousOn_univ.1 (stm_snd Set.ordConnected_univ hpc trivial).1
  set h : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ => stm A 0 τ * (B τ * (B τ)ᵀ) * (stm A 0 τ)ᵀ
  have hhc : Continuous h :=
    (hc0.matrix_mul (hB.matrix_mul hB.matrix_transpose)).matrix_mul hc0.matrix_transpose
  set G : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun u => Matrix.of fun k l => ∫ τ in u..(u + T), h τ k l
  have hconj : ∀ a τ : ℝ, stm A a 0 * h τ * (stm A a 0)ᵀ =
      stm A a τ * B τ * (B τ)ᵀ * (stm A a τ)ᵀ := by
    intro a τ
    rw [← hmul a 0 τ]
    simp only [h, Matrix.transpose_mul, Matrix.mul_assoc]
  have hW : slidingGramian A B T = fun u => stm A u 0 * G u * (stm A u 0)ᵀ := by
    funext u
    ext i j
    rw [← intervalIntegral_mul_mul_entry _ _ h hhc]
    simp only [slidingGramian, Matrix.of_apply, hconj]
  have hG : HasDerivAt G (h (t + T) - h t) t := by
    refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun l => ?_
    exact hasDerivAt_integral_sliding (hhc.matrix_elem k l) T t
  have hT' : HasDerivAt (fun u => (stm A u 0)ᵀ) ((A t * stm A t 0)ᵀ) t :=
    transposeCLM.hasFDerivAt.comp_hasDerivAt t (hd0 t)
  have hder := ((hd0 t).mul hG).mul hT'
  refine ⟨?_, ?_⟩
  · rw [hW]
    convert hder using 1
    all_goals try rfl
    have h1 : stm A t 0 * h (t + T) * (stm A t 0)ᵀ = E := hconj t (t + T)
    have h2 : stm A t 0 * h t * (stm A t 0)ᵀ = B t * (B t)ᵀ := by
      rw [hconj t t, stm_self, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    rw [← h1, ← h2, Matrix.transpose_mul]
    simp only [Pi.mul_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  · have hE : E = (stm A t (t + T) * B (t + T)) * (stm A t (t + T) * B (t + T))ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp only [E, Matrix.mul_assoc]
    rw [hE]
    exact Matrix.posSemidef_self_mul_conjTranspose _

end LinearSystems

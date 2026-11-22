/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Probability
import LinearSystems.OptimalControl.LQRFinite
import LinearSystems.OptimalControl.LQRInfinite
import LinearSystems.Foundations.Spectrum
import LinearSystems.OptimalControl.Riccati
import LinearSystems.Structure.Stabilizability

/-!
# LQStochastic

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 23 statements (`LinearSystemsBook/Ch23.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

open ProbabilityTheory

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsLinStochSystem` (book l23:def:system;
module `OptimalControl/LQStochastic`): the
noise data of a linear stochastic system on the horizon `{0, …, N}`: `W ≥ 0`; `w(0), …, w(N-1)`
have finite second moments, mean `0` and covariance `W`; `x(0)` has finite second moments, mean
`μ₀` and covariance `S₀ = Σ₀`; and the family `x(0), w(0), …, w(N-1)` is independent.
DECISION: the noise is a sequence `w : ℕ → Ω → ℝⁿ` of which only `w 0, …, w (N-1)` are
constrained; the dynamics are `stochTraj`. -/
def IsLinStochSystem (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) : Prop :=
  W.PosSemidef ∧
  (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
  HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
  iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)

/-- Dictionary entry `stochTraj` (book l23:def:system, l23:def:value; module
`OptimalControl/LQStochastic`): the states of `x(j + 1) = Ax(j) + Bu(j) + w(j)` started at time `t`
from the random vector `ξ`: `x(j) = ξ` for `j ≤ t`, and the recursion for `j ≥ t`. A deterministic
start `z` is `ξ = fun _ => z`; the system of l23:def:system is `t = 0`, `ξ = x(0)`. -/
noncomputable def stochTraj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    ℕ → Ω → Fin n → ℝ
  | 0 => ξ
  | j + 1 => fun ω => if j < t then ξ ω else
      A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω

/-- Dictionary entry `IsNonanticipativeInput` (book l23:def:policy (ii), l23:def:value; module
`OptimalControl/LQStochastic`): for `t ≤ j < N`, `u(j) = ψ_j(ξ, w(t), …, w(j-1))` for a
measurable `ψ_j`, and `u(j)` has finite second moments. From time `0` with `ξ = x(0)` this is the
book's nonanticipative input; from `(t, z)` with `ξ = fun _ => z` it is the class of l23:def:value.
DECISION: the functions `ψ_j` are (Borel) measurable, so that `u(j)` is a random vector. -/
def IsNonanticipativeInput (t N : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (u j) ∧
    ∃ ψ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u j ω = ψ (ξ ω, fun i => w (t + i) ω)

/-- Dictionary entry `IsOpenLoopInput` (book l23:def:policy (iii);
module `OptimalControl/LQStochastic`):
`u(t) = ψ_t(x(0))` with `ψ_t` measurable and finite second moments, `t < N`. -/
def IsOpenLoopInput (N : ℕ) (x₀ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ t < N, HasFiniteSecondMoments (u t) ∧
    ∃ ψ : (Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω)

/-- Dictionary entry `IsPrescientInput` (book l23:def:policy (iv);
module `OptimalControl/LQStochastic`):
`u(t) = ψ_t(x(0), w(0), …, w(N-1))` with `ψ_t` measurable and finite second moments, `t < N`. -/
def IsPrescientInput (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∀ t < N, HasFiniteSecondMoments (u t) ∧
    ∃ ψ : (Fin n → ℝ) × (Fin N → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u t ω = ψ (x₀ ω, fun k => w k ω)

/-- Dictionary entry `IsStateFeedbackInput` (book l23:def:policy (i); module
`OptimalControl/LQStochastic`): `u(t) = π_t(x(t))` along the states of `stochTraj` from
`(t₀, ξ)`, for measurable control laws `π_t : ℝⁿ → ℝᵐ`, with finite second moments, `t₀ ≤ t < N`.
(`x(t)` depends on `u` only before `t`, so the condition is not circular.) -/
def IsStateFeedbackInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t₀ N : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) : Prop :=
  ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
    ∀ t, t₀ ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
      ∀ ω, u t ω = π t (stochTraj A B t₀ ξ w u t ω)

/-- Dictionary entry `stochCost` (book l23:def:problem, l23:def:value; module
`OptimalControl/LQStochastic`): the expected cost-to-go
`E[∑_{j=t}^{N-1} (x(j)ᵀQx(j) + u(j)ᵀRu(j)) + x(N)ᵀQ_f x(N)]`, the expectation of the approved
Ch. 20 path cost `lqrCost`. -/
noncomputable def stochCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Qf : Matrix (Fin n) (Fin n) ℝ) (t N : ℕ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : ℝ :=
  ∫ ω, lqrCost (fun _ => Q) (fun _ => R) Qf t N (fun j => x j ω) (fun j => u j ω)

/-- Dictionary entry `lqsMinCost` (book l23:def:problem, §23.5 (`J⋆`, `J_ol`, `J_pre`); module
`OptimalControl/LQStochastic`): the least expected cost from `x(0) = x₀` over the inputs of a
class `C`: `J⋆` for `C = IsNonanticipativeInput 0 N x₀ w`, `J_ol` for `IsOpenLoopInput N x₀`,
`J_pre` for `IsPrescientInput N x₀ w`. A real `sInf`, like Ch. 20's `lqrValue`. -/
noncomputable def lqsMinCost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (C : (ℕ → Ω → Fin m → ℝ) → Prop) : ℝ :=
  sInf {J | ∃ u, C u ∧ J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u}

/-- Dictionary entry `lqsValue` (book l23:def:value;
module `OptimalControl/LQStochastic`): `V_t(z)`, the
least expected cost-to-go from the deterministic state `x(t) = z` over the nonanticipative inputs
from time `t` on. -/
noncomputable def lqsValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Qf : Matrix (Fin n) (Fin n) ℝ)
    (N : ℕ) (w : ℕ → Ω → Fin n → ℝ) (t : ℕ) (z : Fin n → ℝ) : ℝ :=
  sInf {J | ∃ u, IsNonanticipativeInput t N (fun _ => z) w u ∧
    J = stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u}

/-- Dictionary entry `avgCost` (book l23:def:average;
module `OptimalControl/LQStochastic`): the average
cost `limsup_N (1/N) E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]`, in `EReal` (`⊤` when the averages are
unbounded). -/
noncomputable def avgCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) : EReal :=
  limsup (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
    (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) : EReal)) atTop

/-- Helper (no book label, l23:lem:noisysquare): if `ξ` is independent of the vector
`(W 0, …, W (K-1))` and the `W k` are independent, then `ξ, W 0, …, W (K-1)` are independent. -/
theorem iIndepFun_cons [IsProbabilityMeasure (volume : Measure Ω)] {E : Type*}
    [MeasurableSpace E] {K : ℕ} (ξ : Ω → E) (W : Fin K → Ω → E) (hξ : AEMeasurable ξ)
    (hW : ∀ k, AEMeasurable (W k)) (h1 : IndepFun ξ (fun ω k => W k ω)) (h2 : iIndepFun W) :
    iIndepFun (Fin.cons ξ W : Fin (K + 1) → Ω → E) := by
  have hF : ∀ i, AEMeasurable ((Fin.cons ξ W : Fin (K + 1) → Ω → E) i) :=
    fun i => Fin.cases hξ hW i
  rw [iIndepFun_iff_map_fun_eq_pi_map hF]
  rw [iIndepFun_iff_map_fun_eq_pi_map hW] at h2
  have hWv : AEMeasurable (fun ω k => W k ω) := AEMeasurable.of_eval hW
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hξ hWv).1 h1
  set μs : Fin (K + 1) → Measure E :=
    fun i => (volume : Measure Ω).map ((Fin.cons ξ W : Fin (K + 1) → Ω → E) i)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => E) 0
  have hmp := measurePreserving_piFinSuccAbove μs 0
  have h0 : μs 0 = volume.map ξ := rfl
  have hs : (fun j => μs (Fin.succAbove 0 j)) = fun j => volume.map (W j) := by
    funext j; simp [μs]
  have hpi : Measure.pi μs = (((volume : Measure Ω).map (fun ω => (ξ ω, fun k => W k ω)))).map
      e.symm := by
    rw [hlaw, h2, ← h0, ← hs, ← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp
  rw [hpi, AEMeasurable.map_map_of_aemeasurable e.symm.measurable.aemeasurable (hξ.prodMk hWv)]
  congr 1
  funext ω i
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [e, MeasurableEquiv.piFinSuccAbove,
    Fin.insertNthEquiv]

/-- Helper (no book label, l23:def:system): the noise `w(t), …, w(N-1)` of a linear stochastic
system is an independent family. -/
theorem IsLinStochSystem.iIndepFun_noise [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    (t : ℕ) : iIndepFun (fun k : Fin (N - t) => w (t + k)) := by
  have h := hsys.2.2.2.2.2.precomp (g := fun k : Fin (N - t) => (⟨t + k, by omega⟩ : Fin N).succ)
    (fun a b hab => by simp only [Fin.succ_inj, Fin.mk.injEq] at hab; exact Fin.ext (by omega))
  convert h using 1
  funext k; rw [Fin.cons_succ]

/-- Helper (no book label, l23:def:system): `x(0)` is independent of `(w(0), …, w(N-1))`. -/
theorem IsLinStochSystem.indepFun_init [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    IndepFun x₀ (fun ω (k : Fin (N - 0)) => w (0 + k) ω) := by
  have hF := hsys.2.2.2.2.2
  have hm : ∀ i, AEMeasurable ((Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → _) i) :=
    fun i => Fin.cases
      (AEMeasurable.of_eval fun j => (hsys.2.2.1 j).aestronglyMeasurable.aemeasurable)
      (fun k => AEMeasurable.of_eval fun j =>
        ((hsys.2.1 k k.2).1 j).aestronglyMeasurable.aemeasurable) i
  have h := hF.indepFun_finset₀ {0} (Finset.univ.erase 0) (by simp) hm
  have g1 : Measurable fun v : ({0} : Finset (Fin (N + 1))) → Fin n → ℝ => v ⟨0, by simp⟩ :=
    measurable_pi_apply _
  have g2 : Measurable fun (v : (Finset.univ.erase (0 : Fin (N + 1))) → Fin n → ℝ)
      (k : Fin (N - 0)) => v ⟨(⟨k, by omega⟩ : Fin N).succ, by simp [Fin.succ_ne_zero]⟩ :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have := h.comp g1 g2
  convert this using 1
  · funext ω; simp only [Function.comp_apply, Fin.cons_zero]
  · funext ω k; simp only [Function.comp_apply, Fin.cons_succ, zero_add]

section Traj
variable (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:system): before the start time the state is `ξ`. -/
theorem stochTraj_of_le {t j : ℕ} (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hj : j ≤ t) : stochTraj A B t ξ w u j = ξ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext ω
    simp only [stochTraj, show j < t by omega, ite_true]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:system): the recursion from the start time on. -/
theorem stochTraj_succ {t j : ℕ} (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (hj : t ≤ j) (ω : Ω) :
    stochTraj A B t ξ w u (j + 1) ω =
      A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω := by
  simp only [stochTraj, show ¬ j < t by omega, ite_false]

end Traj

section Det
variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): what is determined by `ξ, w(t), …, w(j-1)` is
determined by `ξ, w(t), …, w(j)`. -/
theorem noiseDet_succ {t j : ℕ} (htj : t ≤ j) {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {Y : Ω → β} (h : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω)) :
    ∃ φ : (Fin n → ℝ) × (Fin (j + 1 - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω) := by
  obtain ⟨φ, hφ, hY⟩ := h
  refine ⟨fun v => φ (v.1, fun i => v.2 (Fin.castLE (by omega) i)), ?_, fun ω => hY ω⟩
  exact hφ.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp measurable_snd))

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): `w(j)` is determined by `ξ, w(t), …, w(j)`. -/
theorem noiseDet_noise {t j : ℕ} (htj : t ≤ j) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    ∃ φ : (Fin n → ℝ) × (Fin (j + 1 - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
      ∀ ω, w j ω = φ (ξ ω, fun i => w (t + i) ω) := by
  refine ⟨fun v => v.2 ⟨j - t, by omega⟩, (measurable_pi_apply _).comp measurable_snd,
    fun ω => ?_⟩
  simp only [Nat.add_sub_cancel' htj]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): `ξ` is determined by `ξ, w(t), …, w(j-1)`. -/
theorem noiseDet_init (t j : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
      ∀ ω, ξ ω = φ (ξ ω, fun i => w (t + i) ω) :=
  ⟨Prod.fst, measurable_fst, fun _ => rfl⟩

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): measurable images of determined quantities. -/
theorem noiseDet_map {t j : ℕ} {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {Y : Ω → β} (h : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω)) {g : β → γ} (hg : Measurable g) :
    ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → γ, Measurable φ ∧
      ∀ ω, g (Y ω) = φ (ξ ω, fun i => w (t + i) ω) := by
  obtain ⟨φ, hφ, hY⟩ := h
  exact ⟨g ∘ φ, hg.comp hφ, fun ω => by rw [hY]; rfl⟩

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): pairs of determined quantities. -/
theorem noiseDet_pair {t j : ℕ} {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {Y : Ω → β} {Z : Ω → γ}
    (h : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β, Measurable φ ∧
      ∀ ω, Y ω = φ (ξ ω, fun i => w (t + i) ω))
    (h' : ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → γ, Measurable φ ∧
      ∀ ω, Z ω = φ (ξ ω, fun i => w (t + i) ω)) :
    ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → β × γ, Measurable φ ∧
      ∀ ω, (Y ω, Z ω) = φ (ξ ω, fun i => w (t + i) ω) := by
  obtain ⟨φ, hφ, hY⟩ := h
  obtain ⟨φ', hφ', hZ⟩ := h'
  exact ⟨fun v => (φ v, φ' v), hφ.prodMk hφ', fun ω => by rw [hY, hZ]⟩

end Det

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): along any input that is a measurable function of
`ξ, w(t), …, w(j-1)` at each `j`, every state `x(j)`, `t ≤ j ≤ N`, is one too. -/
theorem stochTraj_noiseDet (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {t N : ℕ} (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ)
    (hu : ∀ j, t ≤ j → j < N →
      ∃ ψ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u j ω = ψ (ξ ω, fun i => w (t + i) ω)) :
    ∀ j, t ≤ j → j ≤ N →
      ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, stochTraj A B t ξ w u j ω = φ (ξ ω, fun i => w (t + i) ω) := by
  intro j htj hjN
  induction j, htj using Nat.le_induction with
  | base =>
    rw [stochTraj_of_le A B ξ w u le_rfl]; exact noiseDet_init t t ξ w
  | succ j htj ih =>
    have h1 := noiseDet_succ htj (ih (by omega))
    have h2 := noiseDet_succ htj (hu j htj (by omega))
    have h3 := noiseDet_noise htj ξ w
    have h12 := noiseDet_pair (noiseDet_pair h1 h2) h3
    have hg : Measurable fun q : ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) =>
        A *ᵥ q.1.1 + B *ᵥ q.1.2 + q.2 := by fun_prop
    obtain ⟨φ, hφ, hY⟩ := noiseDet_map h12 hg
    exact ⟨φ, hφ, fun ω => by rw [stochTraj_succ A B ξ w u htj ω]; exact hY ω⟩

/-- Helper (no book label, l23:lem:noisysquare): for a start `ξ` independent of
`w(t), …, w(N-1)`, the history `ξ, w(t), …, w(j-1)` is independent of `w(j)`, `t ≤ j < N`. -/
theorem noise_history_indep [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} {ξ : Ω → Fin n → ℝ} (hξ : AEMeasurable ξ)
    (hind : IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω)) {j : ℕ} (htj : t ≤ j)
    (hjN : j < N) :
    IndepFun (fun ω => (ξ ω, fun i : Fin (j - t) => w (t + i) ω)) (w j) := by
  have hW : ∀ k : Fin (N - t), AEMeasurable (w (t + k)) := fun k =>
    AEMeasurable.of_eval fun i =>
      ((hsys.2.1 (t + k) (by omega)).1 i).aestronglyMeasurable.aemeasurable
  have hF := iIndepFun_cons ξ (fun k : Fin (N - t) => w (t + k)) hξ hW hind
    (hsys.iIndepFun_noise t)
  set F : Fin (N - t + 1) → Ω → Fin n → ℝ := Fin.cons ξ (fun k : Fin (N - t) => w (t + k))
  have hm : ∀ i, AEMeasurable (F i) := fun i => Fin.cases hξ hW i
  let S : Finset (Fin (N - t + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ j - t
  let e : Fin (N - t + 1) := (⟨j - t, by omega⟩ : Fin (N - t)).succ
  have hST : Disjoint S {e} := by
    simp only [Finset.disjoint_singleton_right, S, Finset.mem_filter, Finset.mem_univ, true_and,
      e, Fin.val_succ, not_le]
    omega
  have h := hF.indepFun_finset₀ S {e} hST hm
  have g1 : Measurable fun v : S → Fin n → ℝ =>
      ((v ⟨0, by simp [S]⟩ : Fin n → ℝ), fun i : Fin (j - t) =>
        v ⟨(⟨i, by omega⟩ : Fin (N - t)).succ, by simp [S]⟩) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  have g2 : Measurable fun v : ({e} : Finset (Fin (N - t + 1))) → Fin n → ℝ =>
      v ⟨e, Finset.mem_singleton_self e⟩ := measurable_pi_apply _
  have := h.comp g1 g2
  convert this using 1
  · funext ω
    simp only [Function.comp_apply, F, Fin.cons_zero, Fin.cons_succ]
  · funext ω
    simp only [Function.comp_apply, F, e, Fin.cons_succ, Nat.add_sub_cancel' htj]

section Moments
variable [IsProbabilityMeasure (volume : Measure Ω)]

/-- Helper (no book label, l23:def:randomvector): matrix images keep finite second moments. -/
theorem HasFiniteSecondMoments.matMulVec {k : ℕ} {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (M : Matrix (Fin k) (Fin n) ℝ) : HasFiniteSecondMoments (fun ω => M *ᵥ x ω) := fun i =>
  hx.dot (M i)

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:def:randomvector): sums keep finite second moments. -/
theorem HasFiniteSecondMoments.addVec {x y : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω + y ω) :=
  fun i => (hx i).add (hy i)

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:def:randomvector): differences keep finite second moments. -/
theorem HasFiniteSecondMoments.subVec {x y : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω - y ω) :=
  fun i => (hx i).sub (hy i)

/-- Helper (no book label, l23:def:randomvector): a constant has finite second moments. -/
theorem hasFiniteSecondMoments_const (z : Fin n → ℝ) :
    HasFiniteSecondMoments (fun _ : Ω => z) := fun _ => memLp_const _

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:pro:trace): `aᵀMb` is integrable for `a`, `b` with finite second
moments. -/
theorem HasFiniteSecondMoments.integrable_bilin {k l : ℕ} {a : Ω → Fin k → ℝ}
    {b : Ω → Fin l → ℝ} (ha : HasFiniteSecondMoments a) (hb : HasFiniteSecondMoments b)
    (M : Matrix (Fin k) (Fin l) ℝ) : Integrable (fun ω => a ω ⬝ᵥ (M *ᵥ b ω)) := by
  have hI : ∀ i j, Integrable fun ω => a ω i * (M i j * b ω j) := fun i j =>
    (((ha i).integrable_mul (hb j)).const_mul (M i j)).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  have e : ∀ ω, a ω ⬝ᵥ (M *ᵥ b ω) = ∑ i, ∑ j, a ω i * (M i j * b ω j) := fun ω => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [e]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j

omit [IsProbabilityMeasure (volume : Measure Ω)] in
/-- Helper (no book label, l23:lem:noisysquare): `E[aᵀMb] = 0` for independent `a`, `b` with
finite second moments and `E[a] = 0`. -/
theorem integral_bilin_indep_eq_zero {k l : ℕ} {a : Ω → Fin k → ℝ} {b : Ω → Fin l → ℝ}
    (ha : HasFiniteSecondMoments a) (hb : HasFiniteSecondMoments b) (hab : IndepFun a b)
    (h0 : meanVec a = 0) (M : Matrix (Fin k) (Fin l) ℝ) :
    ∫ ω, a ω ⬝ᵥ (M *ᵥ b ω) = 0 := by
  have hI : ∀ i j, Integrable fun ω => a ω i * (M i j * b ω j) := fun i j =>
    (((ha i).integrable_mul (hb j)).const_mul (M i j)).congr
      (Eventually.of_forall fun ω => by simp only [Pi.mul_apply]; ring)
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hij : IndepFun (fun ω => a ω i) (fun ω => b ω j) :=
    hab.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have := hij.integral_mul_eq_mul_integral (ha i).aestronglyMeasurable
    (hb j).aestronglyMeasurable
  have hai : ∫ ω, a ω i = 0 := congrFun h0 i
  simp only [Pi.mul_apply] at this
  calc ∫ ω, a ω i * (M i j * b ω j) = M i j * ∫ ω, a ω i * b ω j := by
        rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring
    _ = 0 := by rw [this, hai]; ring

/-- Helper (no book label, l23:pro:onestep): `E[wᵀPw] = Tr(WP)` for `w` of mean `0` and
covariance `W`, `P = Pᵀ`. -/
theorem integral_quad_noise {w : Ω → Fin n → ℝ} (hw : HasFiniteSecondMoments w)
    (h0 : meanVec w = 0) {W P : Matrix (Fin n) (Fin n) ℝ} (hW : covMat w = W) (hP : Pᵀ = P) :
    ∫ ω, w ω ⬝ᵥ (P *ᵥ w ω) = trace (W * P) := by
  rw [(expectation_quadratic_trace w hw P hP).2.2 h0, hW, trace_mul_comm]

end Moments

/-- Helper (no book label, l23:def:system): along an input with finite second moments, every state
`x(j)`, `j ≤ N`, of the system started at `(t, ξ)` has finite second moments. -/
theorem stochTraj_hasFiniteSecondMoments [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t N : ℕ}
    {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hξ : HasFiniteSecondMoments ξ) (hw : ∀ j < N, HasFiniteSecondMoments (w j))
    (hu : ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (u j)) :
    ∀ j ≤ N, HasFiniteSecondMoments (stochTraj A B t ξ w u j) := by
  intro j hj
  induction j with
  | zero => exact hξ
  | succ j ih =>
    by_cases htj : t ≤ j
    · have e : stochTraj A B t ξ w u (j + 1) =
          fun ω => A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω :=
        funext (stochTraj_succ A B ξ w u htj)
      rw [e]
      exact (((ih (by omega)).matMulVec A).addVec ((hu j htj (by omega)).matMulVec B)).addVec
        (hw j (by omega))
    · rw [stochTraj_of_le A B ξ w u (by omega)]; exact hξ

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): one step of the noisy completion of squares,
`xᵀQx + uᵀRu + (y + w)ᵀP'(y + w) = xᵀPx + (u - Kx)ᵀS(u - Kx) + 2wᵀP'y + wᵀP'w`, `y = Ax + Bu`. -/
theorem lqs_step_identity (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P' : Matrix (Fin n) (Fin n) ℝ)
    (hR : Rᵀ = R) (hP : P'ᵀ = P') (hS : IsUnit (R + Bᵀ * P' * B).det) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u + v) ⬝ᵥ (P' *ᵥ (A *ᵥ x + B *ᵥ u + v)) =
      x ⬝ᵥ (riccatiStep A B Q R P' *ᵥ x) +
        (u - lqrGain A B R P' *ᵥ x) ⬝ᵥ ((R + Bᵀ * P' * B) *ᵥ (u - lqrGain A B R P' *ᵥ x)) +
        (2 * (v ⬝ᵥ (P' *ᵥ (A *ᵥ x + B *ᵥ u))) + v ⬝ᵥ (P' *ᵥ v)) := by
  have e := lqr_step_identity A B Q R P' hR hP hS x u
  have key : ∀ y : Fin n → ℝ, (y + v) ⬝ᵥ (P' *ᵥ (y + v)) =
      y ⬝ᵥ (P' *ᵥ y) + 2 * (v ⬝ᵥ (P' *ᵥ y)) + v ⬝ᵥ (P' *ᵥ v) := by
    intro y
    have hsw : y ⬝ᵥ (P' *ᵥ v) = v ⬝ᵥ (P' *ᵥ y) := by rw [lqr_dot_swap, hP]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsw]; ring
  rw [key]; linear_combination e

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): along any path of `x(j+1) = Ax(j) + Bu(j) + v(j)`
from time `t`, the cost-to-go is `x(t)ᵀP_t x(t) + ∑_j [(u - K_jx)ᵀS_j(u - K_jx) + 2vᵀP_{j+1}y
+ vᵀP_{j+1}v]`. -/
theorem lqrCost_noisy_riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) {N t : ℕ} (ht : t ≤ N) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ)
    (hx : ∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j + v j) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = x t ⬝ᵥ (P t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        ((u j - lqrGain A B R (P (j + 1)) *ᵥ x j) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j - lqrGain A B R (P (j + 1)) *ᵥ x j)) +
          (2 * (v j ⬝ᵥ (P (j + 1) *ᵥ (A *ᵥ x j + B *ᵥ u j))) + v j ⬝ᵥ (P (j + 1) *ᵥ v j))) := by
  intro P
  suffices h : ∀ k t, t + k = N → (∀ j, t ≤ j → j < N → x (j + 1) = A *ᵥ x j + B *ᵥ u j + v j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t N x u = x t ⬝ᵥ (P t *ᵥ x t) +
      ∑ j ∈ Finset.Ico t N,
        ((u j - lqrGain A B R (P (j + 1)) *ᵥ x j) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j - lqrGain A B R (P (j + 1)) *ᵥ x j)) +
          (2 * (v j ⬝ᵥ (P (j + 1) *ᵥ (A *ᵥ x j + B *ᵥ u j))) + v j ⬝ᵥ (P (j + 1) *ᵥ v j))) from
    h (N - t) t (by omega) hx
  intro k
  induction k with
  | zero =>
    intro t ht _
    obtain rfl : t = N := by omega
    simp [lqrCost, P, riccatiSeq_self]
  | succ k ih =>
    intro t ht hx
    have htN : t < N := by omega
    have hP1 := riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ)
      (fun _ => hR) hQf (t + 1) htN
    have hS := riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ)
      (fun _ => hR) hQf htN
    have e := lqs_step_identity A B Q R (P (t + 1))
      (lqr_transpose_of_psd hR.posSemidef) (lqr_transpose_of_psd hP1)
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne') (x t) (u t) (v t)
    rw [lqrCost_succ htN, ih (t + 1) (by omega) (fun j hj hj' => hx j (by omega) hj'),
      hx t le_rfl htN, Finset.sum_eq_sum_Ico_succ_bot htN]
    have hPt : P t = riccatiStep A B Q R (P (t + 1)) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N htN
    rw [hPt]
    linear_combination e

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:lem:noisysquare): `∑_{j=t}^{N-1} f(j+1) = ∑_{j=t+1}^{N} f(j)`. -/
theorem sum_Ico_succ_eq_sum_Ioc (f : ℕ → ℝ) (t N : ℕ) :
    ∑ j ∈ Finset.Ico t N, f (j + 1) = ∑ j ∈ Finset.Ioc t N, f j := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_add']

/-- Helper (no book label, l23:lem:noisysquare): the noisy completion of squares from a random
start `ξ` independent of `w(t), …, w(N-1)`. -/
theorem lqs_cost_decomp [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} (ht : t ≤ N) {ξ : Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hξ : HasFiniteSecondMoments ξ) (hind : IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω))
    (hu : IsNonanticipativeInput t N ξ w u) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let x := stochTraj A B t ξ w u
    stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) +
      (∑ j ∈ Finset.Ioc t N, trace (W * P j)) +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) := by
  intro P K S x
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (hsys.2.1 j hj).1
  have hxF : ∀ j ≤ N, HasFiniteSecondMoments (x j) :=
    stochTraj_hasFiniteSecondMoments A B hξ hw fun j h1 h2 => (hu j h1 h2).1
  have hPs : ∀ j ≤ N, (P j)ᵀ = P j := fun j hj => lqr_transpose_of_psd
    (riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ) (fun _ => hR) hQf j hj)
  -- the pathwise identity
  set r : ℕ → Ω → ℝ := fun j ω => (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))
  set y : ℕ → Ω → Fin n → ℝ := fun j ω => A *ᵥ x j ω + B *ᵥ u j ω
  set e : ℕ → Ω → ℝ := fun j ω =>
    2 * (w j ω ⬝ᵥ (P (j + 1) *ᵥ y j ω)) + w j ω ⬝ᵥ (P (j + 1) *ᵥ w j ω)
  have hpath : ∀ ω, lqrCost (fun _ => Q) (fun _ => R) Qf t N (fun j => x j ω) (fun j => u j ω) =
      ξ ω ⬝ᵥ (P t *ᵥ ξ ω) + ∑ j ∈ Finset.Ico t N, (r j ω + e j ω) := by
    intro ω
    have := lqrCost_noisy_riccati A B hQ hQf hR ht (fun j => x j ω) (fun j => u j ω)
      (fun j => w j ω) fun j h1 _ => stochTraj_succ A B ξ w u h1 ω
    have hxt : x t = ξ := stochTraj_of_le A B ξ w u le_rfl
    rw [this, hxt]
  -- integrability
  have ir : ∀ j ∈ Finset.Ico t N, Integrable (r j) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    have h1 : HasFiniteSecondMoments fun ω => u j ω - K j *ᵥ x j ω :=
      (hu j hj.1 hj.2).1.subVec ((hxF j hj.2.le).matMulVec _)
    exact h1.integrable_bilin h1 _
  have hyF : ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (y j) := fun j h1 hj =>
    ((hxF j hj.le).matMulVec A).addVec (((hu j h1 hj).1).matMulVec B)
  have ie : ∀ j ∈ Finset.Ico t N, Integrable (e j) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    exact (((hw j hj.2).integrable_bilin (hyF j hj.1 hj.2) _).const_mul 2).add
      ((hw j hj.2).integrable_bilin (hw j hj.2) _)
  have ia : Integrable fun ω => ξ ω ⬝ᵥ (P t *ᵥ ξ ω) := hξ.integrable_bilin hξ _
  have hξae : AEMeasurable ξ :=
    AEMeasurable.of_eval fun i => (hξ i).aestronglyMeasurable.aemeasurable
  -- the noise terms
  have hie : ∀ j ∈ Finset.Ico t N, ∫ ω, e j ω = trace (W * P (j + 1)) := fun j hj => by
    have hj := Finset.mem_Ico.1 hj
    obtain ⟨φ, hφ, hyφ⟩ := noiseDet_map (noiseDet_pair
      (stochTraj_noiseDet A B ξ w u (fun j h1 h2 => (hu j h1 h2).2) j hj.1 hj.2.le)
      (hu j hj.1 hj.2).2) (g := fun q : (Fin n → ℝ) × (Fin m → ℝ) => A *ᵥ q.1 + B *ᵥ q.2)
      (by fun_prop)
    have hind' : IndepFun (w j) (y j) := by
      have := (noise_history_indep hsys hξae hind hj.1 hj.2).comp hφ measurable_id
      have hy : y j = φ ∘ (fun ω => (ξ ω, fun i : Fin (j - t) => w (t + i) ω)) :=
        funext fun ω => hyφ ω
      rw [hy]; exact this.symm
    have h0 := (hsys.2.1 j hj.2).2.1
    have hW := (hsys.2.1 j hj.2).2.2
    simp only [e]
    rw [MeasureTheory.integral_add
      (((hw j hj.2).integrable_bilin (hyF j hj.1 hj.2) _).const_mul 2)
      ((hw j hj.2).integrable_bilin (hw j hj.2) _), MeasureTheory.integral_const_mul,
      integral_bilin_indep_eq_zero (hw j hj.2) (hyF j hj.1 hj.2) hind' h0,
      integral_quad_noise (hw j hj.2) h0 hW (hPs (j + 1) hj.2)]
    ring
  -- assemble
  have hsum : ∑ j ∈ Finset.Ico t N, ∫ ω, (r j ω + e j ω) =
      (∑ j ∈ Finset.Ico t N, ∫ ω, r j ω) + ∑ j ∈ Finset.Ioc t N, trace (W * P j) := by
    rw [← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [MeasureTheory.integral_add (ir j hj) (ie j hj), hie j hj]
  have ire : ∀ j ∈ Finset.Ico t N, Integrable (fun ω => r j ω + e j ω) :=
    fun j hj => (ir j hj).add (ie j hj)
  have isum : Integrable (fun ω => ∑ j ∈ Finset.Ico t N, (r j ω + e j ω)) :=
    integrable_finsetSum _ ire
  unfold stochCost
  simp_rw [hpath]
  rw [MeasureTheory.integral_add ia isum, MeasureTheory.integral_finsetSum _ ire, hsum,
    MeasureTheory.integral_finsetSum _ ir]
  ring

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:thm:solution): for any gains `G_j` there is an input following
`u(j) = G_j x(j)` along its own states from `(t, ξ)`. -/
theorem exists_feedback_input (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (t : ℕ) (ξ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (G : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    ∃ u : ℕ → Ω → Fin m → ℝ, ∀ j ω, u j ω = G j *ᵥ stochTraj A B t ξ w u j ω := by
  let y : ℕ → Ω → Fin n → ℝ := fun j => Nat.rec ξ
    (fun j yj ω => if j < t then ξ ω else (A + B * G j) *ᵥ yj ω + w j ω) j
  let u : ℕ → Ω → Fin m → ℝ := fun j ω => G j *ᵥ y j ω
  have hy : ∀ j, stochTraj A B t ξ w u j = y j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      funext ω
      change (if j < t then ξ ω else A *ᵥ stochTraj A B t ξ w u j ω + B *ᵥ u j ω + w j ω) =
        (if j < t then ξ ω else (A + B * G j) *ᵥ y j ω + w j ω)
      rw [ih]
      split_ifs
      · rfl
      · simp only [u, add_mulVec, mulVec_mulVec]
  exact ⟨u, fun j ω => by rw [hy]⟩

/-- Helper (no book label, l23:thm:solution): a linear state feedback `u(j) = G_j x(j)` from
`(t, ξ)` is a nonanticipative input. -/
theorem feedback_isNonanticipative [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) {t N : ℕ}
    {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {G : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {u : ℕ → Ω → Fin m → ℝ} (hξ : HasFiniteSecondMoments ξ)
    (hw : ∀ j < N, HasFiniteSecondMoments (w j))
    (hu : ∀ j, t ≤ j → j < N → ∀ ω, u j ω = G j *ᵥ stochTraj A B t ξ w u j ω) :
    IsNonanticipativeInput t N ξ w u := by
  have key : ∀ j, t ≤ j → j ≤ N → HasFiniteSecondMoments (stochTraj A B t ξ w u j) ∧
      ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, stochTraj A B t ξ w u j ω = φ (ξ ω, fun i => w (t + i) ω) := by
    intro j htj hjN
    induction j, htj using Nat.le_induction with
    | base => rw [stochTraj_of_le A B ξ w u le_rfl]; exact ⟨hξ, noiseDet_init t t ξ w⟩
    | succ j htj ih =>
      obtain ⟨hF, hD⟩ := ih (by omega)
      have e : stochTraj A B t ξ w u (j + 1) =
          fun ω => (A + B * G j) *ᵥ stochTraj A B t ξ w u j ω + w j ω := by
        funext ω
        rw [stochTraj_succ A B ξ w u htj ω, hu j htj (by omega) ω, add_mulVec, mulVec_mulVec]
      rw [e]
      refine ⟨(hF.matMulVec _).addVec (hw j (by omega)), ?_⟩
      have h12 := noiseDet_pair (noiseDet_succ htj hD) (noiseDet_noise htj ξ w)
      exact noiseDet_map h12 (g := fun q : (Fin n → ℝ) × (Fin n → ℝ) => (A + B * G j) *ᵥ q.1 + q.2)
        (by fun_prop)
  intro j htj hjN
  obtain ⟨hF, φ, hφ, hx⟩ := key j htj hjN.le
  refine ⟨?_, fun v => G j *ᵥ φ v, (by fun_prop : Measurable fun x : Fin n → ℝ => G j *ᵥ x).comp hφ,
    fun ω => by rw [hu j htj hjN ω, hx ω]⟩
  have : u j = fun ω => G j *ᵥ stochTraj A B t ξ w u j ω := funext (hu j htj hjN)
  rw [this]; exact hF.matMulVec _

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:problem): the LQ path cost is nonnegative. -/
theorem lqrCost_const_nonneg {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t N : ℕ) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) : 0 ≤ lqrCost (fun _ => Q) (fun _ => R) Qf t N x u := by
  unfold lqrCost
  have hq : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.PosSemidef → ∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v) :=
    fun M hM v => by simpa using hM.dotProduct_mulVec_nonneg v
  exact add_nonneg (Finset.sum_nonneg fun j _ => add_nonneg (hq Q hQ _)
    (lqr_res_nonneg hR _)) (hq Qf hQf _)

/-- Helper (no book label, l23:def:problem): expected costs are nonnegative. -/
theorem stochCost_nonneg {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQf : Qf.PosSemidef) (hR : R.PosDef) (t N : ℕ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) : 0 ≤ stochCost Q R Qf t N x u :=
  integral_nonneg fun _ => lqrCost_const_nonneg hQ hQf hR t N _ _

/-- Helper (no book label, l23:def:policy, l23:def:problem): an input `u(j) = π_j(x(j))` with
measurable laws and finite second moments from `(t, ξ)` is nonanticipative. -/
theorem stateFeedback_isNonanticipative (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {t N : ℕ} {ξ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    {π : ℕ → (Fin n → ℝ) → Fin m → ℝ} {u : ℕ → Ω → Fin m → ℝ} (hπ : ∀ j, Measurable (π j))
    (hF : ∀ j, t ≤ j → j < N → HasFiniteSecondMoments (u j))
    (hu : ∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t ξ w u j ω)) :
    IsNonanticipativeInput t N ξ w u := by
  have key : ∀ j, t ≤ j → j ≤ N →
      ∃ φ : (Fin n → ℝ) × (Fin (j - t) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, stochTraj A B t ξ w u j ω = φ (ξ ω, fun i => w (t + i) ω) := by
    intro j htj hjN
    induction j, htj using Nat.le_induction with
    | base => rw [stochTraj_of_le A B ξ w u le_rfl]; exact noiseDet_init t t ξ w
    | succ j htj ih =>
      have hD := ih (by omega)
      have hU := noiseDet_map hD (hπ j)
      have h12 := noiseDet_pair (noiseDet_pair (noiseDet_succ htj hD) (noiseDet_succ htj hU))
        (noiseDet_noise htj ξ w)
      obtain ⟨φ, hφ, hY⟩ := noiseDet_map h12
        (g := fun q : ((Fin n → ℝ) × (Fin m → ℝ)) × (Fin n → ℝ) =>
          A *ᵥ q.1.1 + B *ᵥ q.1.2 + q.2) (by fun_prop)
      refine ⟨φ, hφ, fun ω => ?_⟩
      rw [stochTraj_succ A B ξ w u htj ω, hu j htj (by omega) ω]
      exact hY ω
  intro j htj hjN
  obtain ⟨φ, hφ, hx⟩ := key j htj hjN.le
  exact ⟨hF j htj hjN, π j ∘ φ, (hπ j).comp hφ, fun ω => by
    rw [hu j htj hjN ω, hx ω]; rfl⟩

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:thm:bellman): an infimum attained at `v₀`. -/
theorem ciInf_eq_of_le {ι : Type*} {G : ι → ℝ} (v₀ : ι) (h : ∀ v, G v₀ ≤ G v) :
    ⨅ v, G v = G v₀ :=
  haveI : Nonempty ι := ⟨v₀⟩
  le_antisymm (ciInf_le ⟨G v₀, by rintro _ ⟨v, rfl⟩; exact h v⟩ v₀) (le_ciInf h)

/-- Helper (no book label, l23:pro:propagation): the past `x(0), w(0), …, w(t-1)` is independent
of the future noise `w(t), …, w(N-1)`, `t ≤ N`. -/
theorem noise_past_future_indep [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} (htN : t ≤ N) :
    IndepFun (fun ω => (x₀ ω, fun i : Fin (t - 0) => w (0 + i) ω))
      (fun ω (k : Fin (N - t)) => w (t + k) ω) := by
  have hξ : AEMeasurable x₀ :=
    AEMeasurable.of_eval fun i => (hsys.2.2.1 i).aestronglyMeasurable.aemeasurable
  have hW : ∀ k : Fin (N - 0), AEMeasurable (w (0 + k)) := fun k =>
    AEMeasurable.of_eval fun i =>
      ((hsys.2.1 (0 + k) (by omega)).1 i).aestronglyMeasurable.aemeasurable
  have hF := iIndepFun_cons x₀ (fun k : Fin (N - 0) => w (0 + k)) hξ hW hsys.indepFun_init
    (hsys.iIndepFun_noise 0)
  set F : Fin (N - 0 + 1) → Ω → Fin n → ℝ := Fin.cons x₀ (fun k : Fin (N - 0) => w (0 + k))
  have hm : ∀ i, AEMeasurable (F i) := fun i => Fin.cases hξ hW i
  let S : Finset (Fin (N - 0 + 1)) := Finset.univ.filter fun i => (i : ℕ) ≤ t
  let T : Finset (Fin (N - 0 + 1)) := Finset.univ.filter fun i => t < (i : ℕ)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_filter]; intro i _ h; omega
  have h := hF.indepFun_finset₀ S T hST hm
  have g1 : Measurable fun v : S → Fin n → ℝ =>
      ((v ⟨0, by simp [S]⟩ : Fin n → ℝ), fun i : Fin (t - 0) =>
        v ⟨(⟨i, by omega⟩ : Fin (N - 0)).succ, by simp [S]⟩) :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply _)
  have g2 : Measurable fun (v : T → Fin n → ℝ) (k : Fin (N - t)) =>
      v ⟨(⟨t + k, by omega⟩ : Fin (N - 0)).succ, by simp [T]⟩ :=
    Measurable.of_eval fun k => measurable_pi_apply _
  have := h.comp g1 g2
  convert this using 1
  · funext ω
    simp only [Function.comp_apply, F, Fin.cons_zero, Fin.cons_succ]
  · funext ω k
    simp only [Function.comp_apply, F, Fin.cons_succ, zero_add]

theorem isSchur_pow_bound {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A) :
    ∃ M ρ : ℝ, 1 ≤ M ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t := by
  have h23 := (tfae_isAsymptoticallyStableDT_linear A).1.out 2 3
  exact (tfae_isAsymptoticallyStableDT_linear A).2 (h23.2 hA)

/-- Helper (no book label, l23:pro:propagation): one step of the mean and covariance recursion
for an input determined by the past: `x(t+1) = Ax(t) + Bu(t) + w(t)` has mean `Aμ + Bū` and, when
`u(t)` is deterministic, covariance `AΣAᵀ + W`. -/
theorem stochTraj_step_moments [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w)
    {t : ℕ} (ht : t < N) (y : Ω → Fin n → ℝ) (hy : HasFiniteSecondMoments y)
    (hdet : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
      ∀ ω, y ω = φ (x₀ ω, fun i => w (0 + i) ω)) :
    HasFiniteSecondMoments (y + w t) ∧ meanVec (y + w t) = meanVec y ∧
      covMat (y + w t) = covMat y + W := by
  obtain ⟨φ, hφ, hyφ⟩ := hdet
  have hw := hsys.2.1 t ht
  have hξ : AEMeasurable x₀ :=
    AEMeasurable.of_eval fun i => (hsys.2.2.1 i).aestronglyMeasurable.aemeasurable
  have hind : IndepFun y (w t) := by
    have := (noise_history_indep hsys hξ hsys.indepFun_init (Nat.zero_le t) ht).comp hφ
      measurable_id
    have e : y = φ ∘ (fun ω => (x₀ ω, fun i : Fin (t - 0) => w (0 + i) ω)) := funext hyφ
    rw [e]; exact this
  obtain ⟨h1, h2⟩ := covMat_add_of_uncorrelated y (w t) hy hw.1
  obtain ⟨hm, hc⟩ := h1 (h2 hind)
  refine ⟨hy.addVec hw.1, by rw [hm, hw.2.1, add_zero], by rw [hc, hw.2.2]⟩

/-- Helper (no book label, l23:pro:steady): for `‖Aᵗ‖₂ ≤ Mρᵗ`, the entries of `AᵏY(Aᵀ)ᵏ` decay
like `(ρ²)ᵏ`. -/
theorem pow_conj_entry_le {A : Matrix (Fin n) (Fin n) ℝ} {M ρ : ℝ}
    (hb : ∀ t : ℕ, matNorm2 (A ^ t) ≤ M * ρ ^ t) (Y : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (i j : Fin n) :
    |(A ^ k * Y * Aᵀ ^ k) i j| ≤ n * (n * (M ^ 2 * matNorm2 Y)) * (ρ ^ 2) ^ k := by
  have hent : ∀ a b, |(A ^ k) a b| ≤ M * ρ ^ k := fun a b =>
    (abs_apply_le_matNorm2 _ a b).trans (hb k)
  have hentT : ∀ a b, |(Aᵀ ^ k) a b| ≤ M * ρ ^ k := fun a b => by
    rw [← transpose_pow, transpose_apply]; exact hent b a
  refine (abs_mul_apply_le_of_abs_le _ _ _ _ (abs_mul_apply_le_of_abs_le _ _ _ _ hent
    (fun a b => abs_apply_le_matNorm2 Y a b)) hentT i j).trans (le_of_eq ?_)
  ring

/-- Helper (no book label, l23:pro:steady): for `A` Schur, `AᵗY(Aᵀ)ᵗ → 0`. -/
theorem tendsto_pow_conj_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun t : ℕ => A ^ t * Y * Aᵀ ^ t) atTop (𝓝 0) := by
  obtain ⟨M, ρ, -, hρ0, hρ1, hb⟩ := isSchur_pow_bound hA
  have hlim : Tendsto (fun k : ℕ => n * (n * (M ^ 2 * matNorm2 Y)) * (ρ ^ 2) ^ k) atTop
      (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by nlinarith : ρ ^ 2 < 1)).const_mul (n * (n * (M ^ 2 * matNorm2 Y)))
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  exact squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact pow_conj_entry_le hb Y k i j)
    hlim

/-- Helper (no book label, l23:pro:steady, l23:pro:feedback): for `A` Schur and `W ≥ 0`,
`∑ AʲW(Aᵀ)ʲ` converges to the unique solution of `Σ = AΣAᵀ + W`, which is positive
semidefinite. -/
theorem stein_series {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsSchur A)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosSemidef) :
    HasSum (fun j : ℕ => A ^ j * W * Aᵀ ^ j) (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) ∧
    (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) = A * (∑' j : ℕ, A ^ j * W * Aᵀ ^ j) * Aᵀ + W ∧
    (∀ S, S = A * S * Aᵀ + W → S = ∑' j : ℕ, A ^ j * W * Aᵀ ^ j) ∧
    (∑' j : ℕ, A ^ j * W * Aᵀ ^ j).PosSemidef := by
  obtain ⟨M, ρ, -, hρ0, hρ1, hb⟩ := isSchur_pow_bound hA
  set f : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k => A ^ k * W * Aᵀ ^ k with hf
  set Sss := ∑' j : ℕ, f j
  have hgeom : Summable fun k : ℕ => (n * (n * (M ^ 2 * matNorm2 W))) * (ρ ^ 2) ^ k :=
    (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hsum : Summable f := by
    refine Pi.summable.2 fun i => Pi.summable.2 fun j => ?_
    exact Summable.of_norm_bounded hgeom fun k => by
      rw [Real.norm_eq_abs]; exact pow_conj_entry_le hb W k i j
  have hP : HasSum f Sss := hsum.hasSum
  have hshift : HasSum (fun k => f (k + 1)) (Sss - W) := by
    have := (hasSum_nat_add_iff' 1).2 hP
    simpa [hf] using this
  have hASA : A * Sss * Aᵀ = Sss - W := by
    refine ((hP.mul_left A).mul_right Aᵀ).unique ?_
    convert hshift using 1
    funext k
    simp only [hf]
    rw [pow_succ' A, pow_succ Aᵀ]
    simp only [mul_assoc]
  have hStein : Sss = A * Sss * Aᵀ + W := by rw [hASA]; abel
  refine ⟨hP, hStein, fun S hS => ?_, ?_⟩
  · set D := S - Sss
    have hD : A * D * Aᵀ = D := by
      simp only [D, Matrix.mul_sub, Matrix.sub_mul, hASA]
      conv_rhs => rw [hS]
      abel
    have hDk : ∀ k, A ^ k * D * Aᵀ ^ k = D := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ, show A * A ^ k * D * (Aᵀ ^ k * Aᵀ) =
          A * (A ^ k * D * Aᵀ ^ k) * Aᵀ by simp only [mul_assoc], ih, hD]
    have hlim := tendsto_pow_conj_zero hA D
    simp only [hDk] at hlim
    have : D = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact sub_eq_zero.1 this
  · have hWs : Wᵀ = W := lqr_transpose_of_psd hW
    have hterm : ∀ k, (f k).PosSemidef := fun k => by
      have := lqr_psd_conj hW (Aᵀ ^ k)
      rwa [transpose_pow, transpose_transpose] at this
    have hPs : Sssᵀ = Sss := by
      refine (hP.matrix_transpose.unique ?_).symm ▸ rfl
      convert hP using 1
      funext k
      simp only [hf, transpose_mul, transpose_pow, transpose_transpose, hWs, mul_assoc]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [IsHermitian] using hPs)
      fun x => ?_
    let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => x ⬝ᵥ (Y *ᵥ x)
        map_add' := fun Y Z => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Y => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have hL := hP.map L L.continuous_of_finiteDimensional
    simp only [star_trivial]
    exact hL.nonneg fun k => quad_nonneg (hterm k) x

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:feedback): `(Fv)(Fv)ᵀ = F(vvᵀ)Fᵀ`. -/
theorem vecMulVec_mulVec_self {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ) :
    vecMulVec (F *ᵥ v) (F *ᵥ v) = F * vecMulVec v v * Fᵀ := by
  ext i j
  simp only [vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:feedback): a solution of `X(t+1) = FX(t)Fᵀ + W` is
`X(t) = FᵗX(0)(Fᵀ)ᵗ + ∑_{j<t} FʲW(Fᵀ)ʲ`. -/
theorem stein_recursion_closed {F W : Matrix (Fin n) (Fin n) ℝ} {X : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {T : ℕ} (hX : ∀ t < T, X (t + 1) = F * X t * Fᵀ + W) :
    ∀ t ≤ T, X t = F ^ t * X 0 * Fᵀ ^ t + ∑ j ∈ Finset.range t, F ^ j * W * Fᵀ ^ j := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hX t (by omega), ih (by omega), Finset.sum_range_succ', Matrix.mul_add, Matrix.add_mul,
      Finset.mul_sum, Finset.sum_mul]
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, pow_succ']
    simp only [Matrix.mul_assoc, pow_mul_comm']
    abel

/-- `l23:def:system` A linear stochastic system on `{0, …, N}`: `x(t+1) = Ax(t) + Bu(t) + w(t)`,
`t = 0, …, N-1`, with (i) noise `w(0), …, w(N-1)` of mean zero and covariance `W = Wᵀ ≥ 0`;
(ii) `x(0)` of mean `μ₀`, covariance `Σ₀` and second-moment matrix `X = Σ₀ + μ₀μ₀ᵀ`; (iii)
`x(0), w(0), …, w(N-1)` independent. An input sequence makes `x(1), …, x(N)` random vectors.
DECISION: the `IsLinStochSystem` (noise and initial state have finite second moments) and
`stochTraj` (stated: its recursion); "random vectors" for inputs with finite second moments is:
the states have finite second moments. -/
theorem isLinStochSystem_spec [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) :
    (IsLinStochSystem N W μ₀ S₀ x₀ w ↔ W.PosSemidef ∧
      (∀ t < N, HasFiniteSecondMoments (w t) ∧ meanVec (w t) = 0 ∧ covMat (w t) = W) ∧
      HasFiniteSecondMoments x₀ ∧ meanVec x₀ = μ₀ ∧ covMat x₀ = S₀ ∧
      iIndepFun (Fin.cons x₀ (fun k : Fin N => w k) : Fin (N + 1) → Ω → Fin n → ℝ)) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, stochTraj A B 0 x₀ w u 0 = x₀ ∧
      ∀ t ω, stochTraj A B 0 x₀ w u (t + 1) ω =
        A *ᵥ stochTraj A B 0 x₀ w u t ω + B *ᵥ u t ω + w t ω) ∧
    (IsLinStochSystem N W μ₀ S₀ x₀ w →
      Wᵀ = W ∧ secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ ∧
      ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t < N, HasFiniteSecondMoments (u t)) →
        ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t)) := by
  refine ⟨Iff.rfl, fun u => ⟨rfl, fun t ω => stochTraj_succ A B x₀ w u (Nat.zero_le t) ω⟩,
    fun hsys => ⟨lqr_transpose_of_psd hsys.1, ?_, fun u hu => ?_⟩⟩
  · have := (covMat_eq_secondMoment_sub x₀ hsys.2.2.1).1
    rw [this, hsys.2.2.2.2.1, hsys.2.2.2.1]
  · exact stochTraj_hasFiniteSecondMoments A B hsys.2.2.1 (fun j hj => (hsys.2.1 j hj).1)
      fun j _ hj => hu j hj

/-- `l23:pro:propagation` For a deterministic input `u(0), …, u(N-1)`, with `μ(t)`, `Σ(t)` the mean
and covariance of `x(t)`: `x(t)` is independent of `w(t), …, w(N-1)`, and for `t < N`,
`μ(t+1) = Aμ(t) + Bu(t)`, `Σ(t+1) = AΣ(t)Aᵀ + W`; consequently
`μ(t) = Aᵗμ₀ + ∑_{j<t} A^{t-1-j}Bu(j)` and `Σ(t) = AᵗΣ₀(Aᵀ)ᵗ + ∑_{j<t} AʲW(Aᵀ)ʲ`.
DECISION: "independent of `w(t), …, w(N-1)`" is independence of `x(t)` and the vector
`(w(t), …, w(N-1))`, for `t ≤ N`; the closed forms for `t ≤ N`. -/
theorem stochSystem_mean_cov_propagation [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Fin m → ℝ) :
    let x := stochTraj A B 0 x₀ w (fun t _ => u t)
    (∀ t ≤ N, IndepFun (x t) (fun ω (k : Fin (N - t)) => w (t + k) ω)) ∧
    meanVec (x 0) = μ₀ ∧ covMat (x 0) = S₀ ∧
    (∀ t < N, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t ∧
      covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W) ∧
    ∀ t ≤ N, meanVec (x t) = (A ^ t) *ᵥ μ₀ + ∑ j ∈ Finset.range t, (A ^ (t - 1 - j) * B) *ᵥ u j ∧
      covMat (x t) = A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j := by
  intro x
  have hdet : ∀ t ≤ N, ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ,
      Measurable φ ∧ ∀ ω, x t ω = φ (x₀ ω, fun i => w (0 + i) ω) := fun t ht =>
    stochTraj_noiseDet A B x₀ w (fun t _ => u t)
      (fun j _ _ => ⟨fun _ => u j, measurable_const, fun _ => rfl⟩) t (Nat.zero_le t) ht
  have hxF : ∀ t ≤ N, HasFiniteSecondMoments (x t) :=
    stochTraj_hasFiniteSecondMoments A B _hsys.2.2.1 (fun j hj => (_hsys.2.1 j hj).1)
      fun j _ _ => hasFiniteSecondMoments_const (u j)
  have hstep : ∀ t < N, meanVec (x (t + 1)) = A *ᵥ meanVec (x t) + B *ᵥ u t ∧
      covMat (x (t + 1)) = A * covMat (x t) * Aᵀ + W := by
    intro t ht
    obtain ⟨hyF, hym, hyc⟩ := meanVec_covMat_affine (x t) (hxF t ht.le) A (B *ᵥ u t)
    obtain ⟨φ, hφ, hxφ⟩ := hdet t ht.le
    have hd : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, A *ᵥ x t ω + B *ᵥ u t = φ (x₀ ω, fun i => w (0 + i) ω) :=
      ⟨fun v => A *ᵥ φ v + B *ᵥ u t, by fun_prop, fun ω => by rw [hxφ]⟩
    obtain ⟨-, hm, hc⟩ := stochTraj_step_moments _hsys ht _ hyF hd
    have e : x (t + 1) = (fun ω => A *ᵥ x t ω + B *ᵥ u t) + w t := by
      funext ω; exact stochTraj_succ A B x₀ w _ (Nat.zero_le t) ω
    rw [e, hm, hc, hym, hyc]
    exact ⟨rfl, rfl⟩
  have h0m : meanVec (x 0) = μ₀ := _hsys.2.2.2.1
  have h0c : covMat (x 0) = S₀ := _hsys.2.2.2.2.1
  refine ⟨fun t ht => ?_, h0m, h0c, hstep, fun t ht => ?_⟩
  · obtain ⟨φ, hφ, hxφ⟩ := hdet t ht
    have := (noise_past_future_indep _hsys ht).comp hφ measurable_id
    have e : x t = φ ∘ (fun ω => (x₀ ω, fun i : Fin (t - 0) => w (0 + i) ω)) := funext hxφ
    rw [e]; exact this
  · induction t with
    | zero => simp [h0m, h0c]
    | succ t ih =>
      obtain ⟨ihm, ihc⟩ := ih (by omega)
      obtain ⟨hm, hc⟩ := hstep t (by omega)
      refine ⟨?_, ?_⟩
      · rw [hm, ihm, mulVec_add, mulVec_mulVec, ← pow_succ', Finset.sum_range_succ,
          mulVec_sum]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
        rw [add_assoc]
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
          show t - 1 - j + 1 = t - j by omega]
      · rw [hc, ihc, Finset.sum_range_succ', Matrix.mul_add, Matrix.add_mul, Finset.mul_sum,
          Finset.sum_mul]
        simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, pow_succ']
        simp only [Matrix.mul_assoc, pow_mul_comm']
        abel

/-- `l23:pro:steady` If `A` is Schur, the Stein equation `Σ = AΣAᵀ + W` has exactly one solution,
`Σ_ss = ∑_{j≥0} AʲW(Aᵀ)ʲ`, symmetric and positive semidefinite, and for every `Σ₀` the covariances
of l23:pro:propagation (any deterministic input) satisfy `Σ(t) → Σ_ss`.
DECISION: `W = Wᵀ ≥ 0` (the noise covariance); the series is summable with sum `Σ_ss`; the
covariances are those of every system on the infinite horizon (`∀ N, IsLinStochSystem N …`) with
initial covariance `Σ₀`, under every deterministic input. -/
theorem stochSystem_steady_covariance [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (_hA : IsSchur A) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : W.PosSemidef) :
    let Sss := ∑' j : ℕ, A ^ j * W * Aᵀ ^ j
    Summable (fun j : ℕ => A ^ j * W * Aᵀ ^ j) ∧ Sss = A * Sss * Aᵀ + W ∧
    (∀ S, S = A * S * Aᵀ + W → S = Sss) ∧ Sss.PosSemidef ∧
    ∀ (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
      (w : ℕ → Ω → Fin n → ℝ), (∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) →
      ∀ u : ℕ → Fin m → ℝ,
        Tendsto (fun t => covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t)) atTop (𝓝 Sss) := by
  intro Sss
  obtain ⟨hP, hStein, huniq, hpsd⟩ := stein_series _hA _hW
  refine ⟨hP.summable, hStein, huniq, hpsd, fun μ₀ S₀ x₀ w hsys u => ?_⟩
  have hc : ∀ t, covMat (stochTraj A B 0 x₀ w (fun t _ => u t) t) =
      A ^ t * S₀ * Aᵀ ^ t + ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j := fun t =>
    ((stochSystem_mean_cov_propagation A B t W μ₀ S₀ x₀ w (hsys t) u).2.2.2.2 t le_rfl).2
  simp_rw [hc]
  simpa using (tendsto_pow_conj_zero _hA S₀).add hP.tendsto_sum_nat

/-- `l23:pro:feedback` Under `u(t) = Kx(t)`, `A_K = A + BK`, the closed-loop mean, covariance and
second-moment matrix satisfy `μ(t+1) = A_Kμ(t)`, `Σ(t+1) = A_KΣ(t)A_Kᵀ + W`,
`M(t+1) = A_KM(t)A_Kᵀ + W`, and for `Q ≥ 0`, `R > 0` the expected stage cost is
`E[xᵀQx + uᵀRu] = Tr((Q + KᵀRK)M(t))`.
DECISION: `u` is the input process with `u(t) = Kx(t)` along its own states (`stochTraj`); the
recursions for `t < N`, the stage cost for `t ≤ N`; the Schur part is `feedback_steady`. -/
theorem stochSystem_feedback_covariance [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (K : Matrix (Fin m) (Fin n) ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    (∀ t < N, meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) ∧
      covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W ∧
      secondMomentMat (x (t + 1)) = AK * secondMomentMat (x t) * AKᵀ + W) ∧
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ), Q.PosSemidef → R.PosDef →
      ∀ t ≤ N, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) := by
  intro x AK
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (_hsys.2.1 j hj).1
  have hna : IsNonanticipativeInput 0 N x₀ w u :=
    feedback_isNonanticipative A B (G := fun _ => K) _hsys.2.2.1 hw fun j _ _ ω => _hu j ω
  have hxF : ∀ t ≤ N, HasFiniteSecondMoments (x t) :=
    stochTraj_hasFiniteSecondMoments A B _hsys.2.2.1 hw fun j h1 h2 => (hna j h1 h2).1
  have hdet := stochTraj_noiseDet A B x₀ w u (fun j h1 h2 => (hna j h1 h2).2)
  refine ⟨fun t ht => ?_, fun Q R hQ hR t ht => ?_⟩
  · obtain ⟨hyF, hym, hyc⟩ := meanVec_covMat_affine (x t) (hxF t ht.le) AK 0
    obtain ⟨φ, hφ, hxφ⟩ := hdet t (Nat.zero_le t) ht.le
    have hd : ∃ φ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin n → ℝ, Measurable φ ∧
        ∀ ω, AK *ᵥ x t ω + 0 = φ (x₀ ω, fun i => w (0 + i) ω) :=
      ⟨fun v => AK *ᵥ φ v + 0, by fun_prop, fun ω => by
        change AK *ᵥ stochTraj A B 0 x₀ w u t ω + 0 = _; rw [hxφ]⟩
    obtain ⟨hF1, hm, hc⟩ := stochTraj_step_moments _hsys ht _ hyF hd
    have e : x (t + 1) = (fun ω => AK *ᵥ x t ω + 0) + w t := by
      funext ω
      simp only [Pi.add_apply, add_zero, x, stochTraj_succ A B x₀ w u (Nat.zero_le t) ω,
        _hu t ω, AK, add_mulVec, mulVec_mulVec]
    have hmean : meanVec (x (t + 1)) = AK *ᵥ meanVec (x t) := by
      rw [e, hm, hym, add_zero]
    have hcov : covMat (x (t + 1)) = AK * covMat (x t) * AKᵀ + W := by
      rw [e, hc, hyc]
    refine ⟨hmean, hcov, ?_⟩
    rw [(covMat_eq_secondMoment_sub _ (hxF (t + 1) ht)).1, (covMat_eq_secondMoment_sub _
      (hxF t ht.le)).1, hcov, hmean, vecMulVec_mulVec_self, Matrix.mul_add AK,
      Matrix.add_mul (AK * covMat (x t))]
    abel
  · have e : ∀ ω, x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω) =
        x t ω ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x t ω) := fun ω => by
      rw [_hu t ω]; exact feedback_stage Q R K _
    simp_rw [e]
    have hs : (Q + Kᵀ * R * K)ᵀ = Q + Kᵀ * R * K := by
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
        lqr_transpose_of_psd hQ, lqr_transpose_of_psd hR.posSemidef, Matrix.mul_assoc]
    exact (expectation_quadratic_trace (x t) (hxF t ht) _ hs).1

/-- `l23:pro:feedback` (part: steady) If `A_K` is Schur, then `M(t) → Σ_ss^K`, the unique solution
of `Σ = A_KΣA_Kᵀ + W`, and the expected stage cost converges to `Tr((Q + KᵀRK)Σ_ss^K)`.
DECISION: on the infinite horizon (`∀ N, IsLinStochSystem N …`). -/
theorem stochSystem_feedback_steady [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ)
    (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w)
    (K : Matrix (Fin m) (Fin n) ℝ) (_hK : IsSchur (A + B * K)) (u : ℕ → Ω → Fin m → ℝ)
    (_hu : ∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let x := stochTraj A B 0 x₀ w u
    let AK := A + B * K
    ∃ SK : Matrix (Fin n) (Fin n) ℝ, SK = AK * SK * AKᵀ + W ∧
      (∀ S, S = AK * S * AKᵀ + W → S = SK) ∧
      Tendsto (fun t => secondMomentMat (x t)) atTop (𝓝 SK) ∧
      Tendsto (fun t => ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop
        (𝓝 (trace ((Q + Kᵀ * R * K) * SK))) := by
  intro x AK
  obtain ⟨hP, hStein, huniq, -⟩ := stein_series _hK (_hsys 0).1
  have hMt : Tendsto (fun t => secondMomentMat (x t)) atTop
      (𝓝 (∑' j : ℕ, AK ^ j * W * AKᵀ ^ j)) := by
    have hM : ∀ t, secondMomentMat (x t) = AK ^ t * secondMomentMat (x 0) * AKᵀ ^ t +
        ∑ j ∈ Finset.range t, AK ^ j * W * AKᵀ ^ j := fun t =>
      stein_recursion_closed (F := AK) (W := W) (X := fun t => secondMomentMat (x t)) (T := t)
        (fun s _ => ((stochSystem_feedback_covariance A B (s + 1) W μ₀ S₀ x₀ w (_hsys (s + 1)) K
          u _hu).1 s (Nat.lt_succ_self s)).2.2) t le_rfl
    have h := (tendsto_pow_conj_zero _hK (secondMomentMat (x 0))).add hP.tendsto_sum_nat
    rw [zero_add] at h
    exact h.congr fun t => (hM t).symm
  refine ⟨_, hStein, huniq, hMt, ?_⟩
  · have hc : ∀ t, ∫ ω, (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω)) =
        trace ((Q + Kᵀ * R * K) * secondMomentMat (x t)) := fun t =>
      (stochSystem_feedback_covariance A B t W μ₀ S₀ x₀ w (_hsys t) K u _hu).2 Q R _hQ _hR t
        le_rfl
    simp_rw [hc]
    exact ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto _).comp hMt

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:policy): a nonanticipative input is a measurable function of
the state history `x(0), …, x(t)`. -/
theorem stateHist_of_nonanticipative (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {N : ℕ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hu : ∀ t, 0 ≤ t → t < N → ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω)) :
    ∀ t < N, ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω) := by
  suffices h : ∀ T, ∀ s < T, s < N → ∃ ψ : (Fin (s + 1) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u s ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω) from
    fun t ht => h (t + 1) t (Nat.lt_succ_self t) ht
  intro T
  induction T with
  | zero => intro s hs; omega
  | succ t ih =>
    intro s hs hsN
    rcases Nat.lt_or_ge s t with hst | hst
    · exact ih s hst hsN
    obtain rfl : s = t := by omega
    choose g hg hgeq using ih
    obtain ⟨ψ, hψ, hψeq⟩ := hu s (Nat.zero_le s) hsN
    refine ⟨fun X => ψ (X 0, fun i : Fin (s - 0) => X ⟨i + 1, by omega⟩ - A *ᵥ X ⟨i, by omega⟩ -
      B *ᵥ g i (by omega) (by omega) (fun j : Fin (i + 1) => X ⟨j, by omega⟩)), ?_, fun ω => ?_⟩
    · refine hψ.comp ((measurable_pi_apply _).prodMk (Measurable.of_eval fun i => ?_))
      have hmv : ∀ {k : ℕ} (M : Matrix (Fin n) (Fin k) ℝ), Measurable fun v : Fin k → ℝ => M *ᵥ v :=
        fun M => (continuous_const.matrix_mulVec continuous_id).measurable
      exact ((measurable_pi_apply _).sub ((hmv A).comp (measurable_pi_apply _))).sub
        ((hmv B).comp ((hg i _ _).comp (Measurable.of_eval fun j => measurable_pi_apply _)))
    · rw [hψeq ω]
      congr 1
      refine Prod.ext rfl ?_
      funext i
      have h1 := stochTraj_succ A B x₀ w u (Nat.zero_le (i : ℕ)) ω
      rw [hgeq i (by omega) (by omega) ω] at h1
      simp only [zero_add]
      rw [h1]
      change w i ω = A *ᵥ stochTraj A B 0 x₀ w u i ω +
        B *ᵥ g i _ _ (fun j : Fin (i + 1) => stochTraj A B 0 x₀ w u j ω) + w i ω -
        A *ᵥ stochTraj A B 0 x₀ w u i ω -
        B *ᵥ g i _ _ (fun j : Fin (i + 1) => stochTraj A B 0 x₀ w u j ω)
      abel

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:def:policy): a measurable function of the state history is
nonanticipative. -/
theorem nonanticipative_of_stateHist (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {N : ℕ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hu : ∀ t < N, ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
      ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω)) :
    ∀ t, 0 ≤ t → t < N → ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω) := by
  suffices h : ∀ T, ∀ s < T, s < N → ∃ ψ : (Fin n → ℝ) × (Fin (s - 0) → Fin n → ℝ) → Fin m → ℝ,
      Measurable ψ ∧ ∀ ω, u s ω = ψ (x₀ ω, fun i => w (0 + i) ω) from
    fun t _ ht => h (t + 1) t (Nat.lt_succ_self t) ht
  intro T
  induction T with
  | zero => intro s hs; omega
  | succ t ih =>
    intro s hs hsN
    rcases Nat.lt_or_ge s t with hst | hst
    · exact ih s hst hsN
    obtain rfl : s = t := by omega
    have hdet := stochTraj_noiseDet A B (N := s) x₀ w u
      (fun j _ hj => ih j hj (by omega))
    choose φ hφ hφeq using hdet
    obtain ⟨ψ, hψ, hψeq⟩ := hu s hsN
    refine ⟨fun v => ψ (fun j : Fin (s + 1) => φ j (Nat.zero_le _) (by omega)
      (v.1, fun i : Fin (j - 0) => v.2 ⟨i, by omega⟩)), ?_, fun ω => ?_⟩
    · exact hψ.comp (Measurable.of_eval fun j => (hφ j _ _).comp (measurable_fst.prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply _).comp measurable_snd)))
    · rw [hψeq ω]
      congr 1
      funext j
      exact hφeq j _ _ ω

/-- `l23:def:policy` Information patterns: (i) state feedback `u(t) = π_t(x(t))`; (ii)
nonanticipative `u(t) = ψ_t(x(0), w(0), …, w(t-1))`, equivalently a function of
`x(0), …, x(t)`; (iii) open-loop `u(t) = ψ_t(x(0))`; (iv) prescient, a function of
`x(0), w(0), …, w(N-1)`; each `u(t)` must have finite second moments.
DECISION: the `IsStateFeedbackInput`, `IsNonanticipativeInput`, `IsOpenLoopInput`,
`IsPrescientInput` (measurable laws), stated as unfoldings; the equivalence in (ii) is stated for
the system's states; the names (policy, control law) are not formalized. -/
theorem stochPolicy_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (N : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ)
    (S₀ : Matrix (Fin n) (Fin n) ℝ) (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ)
    (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) (u : ℕ → Ω → Fin m → ℝ) :
    (IsStateFeedbackInput A B 0 N x₀ w u ↔ ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      (∀ t, Measurable (π t)) ∧ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
        ∀ ω, u t ω = π t (stochTraj A B 0 x₀ w u t ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t, 0 ≤ t → t < N → HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun i => w (0 + i) ω)) ∧
    (IsNonanticipativeInput 0 N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin (t + 1) → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (fun j => stochTraj A B 0 x₀ w u j ω)) ∧
    (IsOpenLoopInput N x₀ u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧ ∀ ω, u t ω = ψ (x₀ ω)) ∧
    (IsPrescientInput N x₀ w u ↔ ∀ t < N, HasFiniteSecondMoments (u t) ∧
      ∃ ψ : (Fin n → ℝ) × (Fin N → Fin n → ℝ) → Fin m → ℝ, Measurable ψ ∧
        ∀ ω, u t ω = ψ (x₀ ω, fun k => w k ω)) := by
  refine ⟨Iff.rfl, Iff.rfl, ⟨fun h t ht => ⟨(h t (Nat.zero_le t) ht).1,
    stateHist_of_nonanticipative A B (fun s _ hs => (h s (Nat.zero_le s) hs).2) t ht⟩,
    fun h t _ ht => ⟨(h t ht).1, nonanticipative_of_stateHist A B (fun s hs => (h s hs).2) t
      (Nat.zero_le t) ht⟩⟩, Iff.rfl, Iff.rfl⟩

/-- `l23:def:value` `V_t(z)`, the least expected cost-to-go from the deterministic `x(t) = z` over
nonanticipative inputs from time `t` on, `u(j) = ψ_j(w(t), …, w(j-1))`; in particular
`V_N(z) = zᵀQ_f z`.
DECISION: the `lqsValue` (stated: its unfolding). -/
theorem lqsValue_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (w : ℕ → Ω → Fin n → ℝ) :
    (∀ t z, lqsValue A B Q R Qf N w t z =
      sInf {J | ∃ u, IsNonanticipativeInput t N (fun _ => z) w u ∧
        J = stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u}) ∧
    ∀ z, lqsValue A B Q R Qf N w N z = z ⬝ᵥ (Qf *ᵥ z) := by
  refine ⟨fun _ _ => rfl, fun z => ?_⟩
  have : {J | ∃ u, IsNonanticipativeInput N N (fun _ => z) w u ∧
      J = stochCost Q R Qf N N (stochTraj A B N (fun _ => z) w u) u} = {z ⬝ᵥ (Qf *ᵥ z)} := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hc : ∀ u : ℕ → Ω → Fin m → ℝ,
        stochCost Q R Qf N N (stochTraj A B N (fun _ => z) w u) u = z ⬝ᵥ (Qf *ᵥ z) := by
      intro u
      simp [stochCost, lqrCost, stochTraj_of_le A B (fun _ => z) w u le_rfl]
    constructor
    · rintro ⟨u, -, rfl⟩; exact hc u
    · rintro rfl
      exact ⟨fun _ _ => 0, fun j h1 h2 => absurd h2 (by omega), (hc _).symm⟩
  rw [lqsValue, this, csInf_singleton]

/-- `l23:pro:onestep` For `P = Pᵀ`, `c ∈ ℝ`, and `w` of mean zero and covariance `W`:
`E[(y + w)ᵀP(y + w) + c] = yᵀPy + Tr(WP) + c` for every `y`.
DECISION: `w` has finite second moments. -/
theorem expectation_quadratic_onestep [IsProbabilityMeasure (volume : Measure Ω)]
    (w : Ω → Fin n → ℝ)
    (_hw : HasFiniteSecondMoments w) (_hμ : meanVec w = 0) (W : Matrix (Fin n) (Fin n) ℝ)
    (_hW : covMat w = W) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) (c : ℝ) :
    ∀ y : Fin n → ℝ, ∫ ω, ((y + w ω) ⬝ᵥ (P *ᵥ (y + w ω)) + c) =
      y ⬝ᵥ (P *ᵥ y) + trace (W * P) + c := by
  intro y
  have e : ∀ ω, (y + w ω) ⬝ᵥ (P *ᵥ (y + w ω)) + c =
      (y ⬝ᵥ (P *ᵥ y) + c) + (2 * ((P *ᵥ y) ⬝ᵥ w ω) + w ω ⬝ᵥ (P *ᵥ w ω)) := fun ω => by
    have hsw : y ⬝ᵥ (P *ᵥ w ω) = (P *ᵥ y) ⬝ᵥ w ω := by
      rw [lqr_dot_swap, _hP, dotProduct_comm]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsw,
      dotProduct_comm (w ω) (P *ᵥ y)]
    ring
  simp_rw [e]
  have i1 : Integrable fun ω => (P *ᵥ y) ⬝ᵥ w ω := by
    simpa using (hasFiniteSecondMoments_const (Ω := Ω) (P *ᵥ y)).integrable_bilin _hw 1
  have i2 : Integrable fun ω => w ω ⬝ᵥ (P *ᵥ w ω) := _hw.integrable_bilin _hw P
  have i3 : Integrable fun ω => 2 * ((P *ᵥ y) ⬝ᵥ w ω) := i1.const_mul 2
  have i4 : Integrable fun ω => 2 * ((P *ᵥ y) ⬝ᵥ w ω) + w ω ⬝ᵥ (P *ᵥ w ω) := i3.add i2
  rw [MeasureTheory.integral_add (integrable_const _) i4,
    MeasureTheory.integral_add i3 i2, MeasureTheory.integral_const_mul,
    meanVec_dot _hw, _hμ, integral_quad_noise _hw _hμ _hW _hP]
  simp; ring

/-- `l23:lem:square` For `P' = P'ᵀ ≥ 0`, `S = R + BᵀP'B` (so `S > 0`), `K = -S⁻¹BᵀP'A` and
`P = Q + AᵀP'A - AᵀP'BS⁻¹BᵀP'A`: for all `z`, `v`,
`zᵀQz + vᵀRv + (Az + Bv)ᵀP'(Az + Bv) = zᵀPz + (v - Kz)ᵀS(v - Kz)`; so the left side is minimized
uniquely at `v = Kz`, with minimum `zᵀPz`, and `P = Pᵀ ≥ 0`.
DECISION: the chapter's weights `Q ≥ 0`, `R > 0`; `K` and `P` are also stated to be the approved
`lqrGain A B R P'` and `riccatiStep A B Q R P'`. -/
theorem riccatiStep_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (_hQ : Q.PosSemidef)
    (_hR : R.PosDef) (P' : Matrix (Fin n) (Fin n) ℝ) (_hP' : P'.PosSemidef) :
    let S := R + Bᵀ * P' * B
    let K := -(S⁻¹ * Bᵀ * P' * A)
    let P := Q + Aᵀ * P' * A - Aᵀ * P' * B * S⁻¹ * Bᵀ * P' * A
    let L : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun z v =>
      z ⬝ᵥ (Q *ᵥ z) + v ⬝ᵥ (R *ᵥ v) + (A *ᵥ z + B *ᵥ v) ⬝ᵥ (P' *ᵥ (A *ᵥ z + B *ᵥ v))
    S.PosDef ∧
    (∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z))) ∧
    (∀ z, L z (K *ᵥ z) = z ⬝ᵥ (P *ᵥ z)) ∧ (∀ z v, v ≠ K *ᵥ z → z ⬝ᵥ (P *ᵥ z) < L z v) ∧
    P.PosSemidef ∧ K = lqrGain A B R P' ∧ P = riccatiStep A B Q R P' := by
  intro S K P L
  have hS : S.PosDef := _hR.add_posSemidef (lqr_psd_conj _hP' B)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hK : K = lqrGain A B R P' := rfl
  have hP : P = riccatiStep A B Q R P' := rfl
  have hL : ∀ z v, L z v = z ⬝ᵥ (P *ᵥ z) + (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z)) := fun z v =>
    lqr_step_identity A B Q R P' (lqr_transpose_of_psd _hR.posSemidef)
      (lqr_transpose_of_psd _hP') hu z v
  refine ⟨hS, hL, fun z => by rw [hL]; simp, fun z v hv => ?_, ?_, hK, hP⟩
  · rw [hL]
    have : 0 < (v - K *ᵥ z) ⬝ᵥ (S *ᵥ (v - K *ᵥ z)) := by
      have := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hv)
      simpa using this
    linarith
  · rw [hP, (riccatiStep_eq_gain A B Q R P' hu).2.2]
    exact (_hQ.add (lqr_psd_conj _hR.posSemidef _)).add (lqr_psd_conj _hP' _)

/-- `l23:lem:noisysquare` With `P_t`, `K_t` of l20:thm:riccati (`P_N = Q_f`),
`S_t = R + BᵀP_{t+1}B`, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})` (the sum of `Tr(WP_j)`,
`j = t+1, …, N`): for every nonanticipative input from time `t` and deterministic `x(t) = z`,
`E[∑_{j=t}^{N-1} (xᵀQx + uᵀRu) + x(N)ᵀQ_f x(N)]`
`= zᵀP_tz + c_t + E[∑_{j=t}^{N-1} (u - K_jx)ᵀS_j(u - K_jx)]`.
The same holds from a random `x(t)` independent of `w(t), …, w(N-1)`, with `E[x(t)ᵀP_tx(t)]`.
DECISION: under the system's noise hypotheses and the chapter's weights; `P_t` is the approved
`riccatiSeq`, `K_t` the approved `lqrGain A B R P_{t+1}`; the random `x(t)` has finite second
moments and the inputs are nonanticipative from `(t, x(t))`. -/
theorem lqs_noisy_completion_of_squares [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let S : ℕ → Matrix (Fin m) (Fin m) ℝ := fun t => R + Bᵀ * P (t + 1) * B
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    c N = 0 ∧ (∀ t < N, c t = c (t + 1) + trace (W * P (t + 1))) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      IsNonanticipativeInput t N (fun _ => z) w u →
      let x := stochTraj A B t (fun _ => z) w u
      stochCost Q R Qf t N x u = z ⬝ᵥ (P t *ᵥ z) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω))) ∧
    ∀ t ≤ N, ∀ (ξ : Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ), HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      IsNonanticipativeInput t N ξ w u →
      let x := stochTraj A B t ξ w u
      stochCost Q R Qf t N x u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t +
        ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - K j *ᵥ x j ω) ⬝ᵥ (S j *ᵥ (u j ω - K j *ᵥ x j ω)) := by
  intro P K S c
  refine ⟨by simp [c], fun t ht => ?_, fun t ht z u hu => ?_,
    fun t ht ξ u hξ hind hu => lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hu⟩
  · simp only [c]
    rw [← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)),
      ← sum_Ico_succ_eq_sum_Ioc (fun j => trace (W * P j)), Finset.sum_eq_sum_Ico_succ_bot ht]
    ring
  · have := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _) hu
    simpa using this

/-- `l23:thm:solution` With `P_N = Q_f`, `S_t`, `K_t`, `P_t` the Riccati recursion and gains of
l20:thm:riccati, `c_N = 0`, `c_t = c_{t+1} + Tr(WP_{t+1})`: (i) `V_t(z) = zᵀP_tz + c_t`,
`t = 0, …, N`; (ii) `u(t) = K_tx(t)` is optimal from every state at every time, and any optimal
nonanticipative input has `u(t) = K_tx(t)` with probability one for each `t`; (iii)
`J⋆ = E[x(0)ᵀP_0x(0)] + c_0 = Tr(XP_0) + ∑_{t=1}^N Tr(WP_t)`, `X = E[x(0)x(0)ᵀ] = Σ₀ + μ₀μ₀ᵀ`.
DECISION: `P_t`, `K_t` as in `noisysquare`; "optimal from every state at every time" is: from
every `(t, z)` (value `V_t(z)`) and from `x(0)` (value `J⋆`), every input following `K_t x(t)`
along its own states is nonanticipative and attains the optimum; "any optimal input" is one from
`x(0)` attaining `J⋆`; certainty equivalence (the gains do not involve `W`, `μ₀`, `Σ₀`) is the
form of `K_t`. -/
theorem lqs_riccati_solution [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let c : ℕ → ℝ := fun t => ∑ j ∈ Finset.Ioc t N, trace (W * P j)
    let Jstar := lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w)
    (∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t) ∧
    (∀ t ≤ N, ∀ (z : Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ),
      (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t (fun _ => z) w u j ω) →
      IsNonanticipativeInput t N (fun _ => z) w u ∧
        stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u =
          lqsValue A B Q R Qf N w t z) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ j < N, ∀ ω, u j ω = K j *ᵥ stochTraj A B 0 x₀ w u j ω) →
      IsNonanticipativeInput 0 N x₀ w u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = Jstar →
      ∀ t < N, ∀ᵐ ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ w u t ω) ∧
    Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 ∧
    (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 =
      trace (secondMomentMat x₀ * P 0) + ∑ t ∈ Finset.Icc 1 N, trace (W * P t) ∧
    secondMomentMat x₀ = S₀ + vecMulVec μ₀ μ₀ := by
  intro P K c Jstar
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (_hsys.2.1 j hj).1
  have hSpd : ∀ j < N, (R + Bᵀ * P (j + 1) * B).PosDef := fun j hj =>
    riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
      _hQf hj
  -- the decomposition, its lower bound and the feedback that attains it
  have claim : ∀ t ≤ N, ∀ ξ : Ω → Fin n → ℝ, HasFiniteSecondMoments ξ →
      IndepFun ξ (fun ω (k : Fin (N - t)) => w (t + k) ω) →
      (∀ u, IsNonanticipativeInput t N ξ w u →
        (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t ≤ stochCost Q R Qf t N (stochTraj A B t ξ w u) u) ∧
      (∀ u, (∀ j, t ≤ j → j < N → ∀ ω, u j ω = K j *ᵥ stochTraj A B t ξ w u j ω) →
        IsNonanticipativeInput t N ξ w u ∧
          stochCost Q R Qf t N (stochTraj A B t ξ w u) u = (∫ ω, ξ ω ⬝ᵥ (P t *ᵥ ξ ω)) + c t) := by
    intro t ht ξ hξ hind
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hu
      dsimp only at h
      rw [h]
      have : 0 ≤ ∫ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ
              (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω)) :=
        integral_nonneg fun ω => Finset.sum_nonneg fun j hj =>
          lqr_res_nonneg (hSpd j (Finset.mem_Ico.1 hj).2) _
      linarith
    · have hna := feedback_isNonanticipative A B hξ hw hu
      refine ⟨hna, ?_⟩
      have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys ht hξ hind hna
      dsimp only at h
      rw [h]
      have : ∀ ω, ∑ j ∈ Finset.Ico t N,
          (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω) ⬝ᵥ
            ((R + Bᵀ * P (j + 1) * B) *ᵥ
              (u j ω - lqrGain A B R (P (j + 1)) *ᵥ stochTraj A B t ξ w u j ω)) = 0 :=
        fun ω => Finset.sum_eq_zero fun j hj => by
          have hj := Finset.mem_Ico.1 hj
          rw [hu j hj.1 hj.2 ω]; simp [K]
      rw [MeasureTheory.integral_congr_ae (g := fun _ => (0 : ℝ)) (Eventually.of_forall this),
        MeasureTheory.integral_zero, add_zero]
  -- the value function
  have hV : ∀ t ≤ N, ∀ z, lqsValue A B Q R Qf N w t z = z ⬝ᵥ (P t *ᵥ z) + c t := by
    intro t ht z
    obtain ⟨hlow, hatt⟩ := claim t ht (fun _ => z) (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _)
    obtain ⟨u, hu⟩ := exists_feedback_input A B t (fun _ => z) w K
    obtain ⟨hna, hcost⟩ := hatt u fun j _ _ ω => hu j ω
    simp only [MeasureTheory.integral_const, probReal_univ, one_smul] at hlow hcost
    refine IsLeast.csInf_eq ⟨⟨u, hna, hcost.symm⟩, ?_⟩
    rintro J ⟨u', hu', rfl⟩
    exact hlow u' hu'
  -- from x(0)
  obtain ⟨hlow0, hatt0⟩ := claim 0 (Nat.zero_le N) x₀ _hsys.2.2.1 _hsys.indepFun_init
  have hJ : Jstar = (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω)) + c 0 := by
    obtain ⟨u, hu⟩ := exists_feedback_input A B 0 x₀ w K
    obtain ⟨hna, hcost⟩ := hatt0 u fun j _ _ ω => hu j ω
    refine IsLeast.csInf_eq ⟨⟨u, hna, hcost.symm⟩, ?_⟩
    rintro J ⟨u', hu', rfl⟩
    exact hlow0 u' hu'
  refine ⟨hV, fun t ht z u hu => ?_, fun u hu => ?_, fun u hu hcost => ?_, hJ, ?_, ?_⟩
  · obtain ⟨hna, hcost⟩ := (claim t ht (fun _ => z) (hasFiniteSecondMoments_const z)
      (indepFun_const_left z _)).2 u hu
    refine ⟨hna, ?_⟩
    rw [hcost, hV t ht z]; simp
  · obtain ⟨hna, hcost⟩ := hatt0 u fun j _ hj ω => hu j hj ω
    exact ⟨hna, by rw [hcost, hJ]⟩
  · have hx0 := _hsys.2.2.1
    have h := lqs_cost_decomp A B _hQ _hQf _hR _hsys (Nat.zero_le N) hx0 _hsys.indepFun_init hu
    dsimp only at h
    rw [hJ] at hcost
    have hxF : ∀ j ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u j) :=
      stochTraj_hasFiniteSecondMoments A B hx0 hw fun j h1 h2 => (hu j h1 h2).1
    set f : Ω → ℝ := fun ω => ∑ j ∈ Finset.Ico 0 N,
      (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
        ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω)) with hf
    have hI : ∫ ω, f ω = 0 := by linarith
    have hfi : Integrable f := integrable_finsetSum _ fun j hj => by
      have hj := Finset.mem_Ico.1 hj
      have h1 : HasFiniteSecondMoments fun ω => u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω :=
        (hu j hj.1 hj.2).1.subVec ((hxF j hj.2.le).matMulVec _)
      exact h1.integrable_bilin h1 _
    have hnn : ∀ ω, ∀ j ∈ Finset.Ico 0 N, 0 ≤
        (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - K j *ᵥ stochTraj A B 0 x₀ w u j ω)) :=
      fun ω j hj => lqr_res_nonneg (hSpd j (Finset.mem_Ico.1 hj).2) _
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => Finset.sum_nonneg (hnn ω)) hfi).1 hI
    intro t ht
    filter_upwards [hae] with ω hω
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (hnn ω)).1 hω t
      (Finset.mem_Ico.2 ⟨Nat.zero_le t, ht⟩)
    exact sub_eq_zero.1 ((lqr_res_eq_zero (hSpd t ht) _).1 h0)
  · rw [(expectation_quadratic_trace x₀ _hsys.2.2.1 (P 0) (lqr_transpose_of_psd
      (riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
        _hQf 0 (Nat.zero_le N)))).1, trace_mul_comm]
    congr 1
  · exact (covMat_eq_secondMoment_sub x₀ _hsys.2.2.1).1.trans
      (by rw [_hsys.2.2.2.2.1, _hsys.2.2.2.1])

/-- `l23:def:problem` For weights `Q, Q_f ≥ 0`, `R > 0`, the expected cost of an input is
`J = E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) + x(N)ᵀQ_f x(N)]`; the LQ stochastic control problem is to
minimize `J` over nonanticipative inputs, equivalently state-feedback policies; `J⋆` is the
minimum value.
DECISION: `J` is the `stochCost` (stated: its unfolding), `J⋆` the `lqsMinCost`
over `IsNonanticipativeInput 0 N x₀ w`; "equivalently the state-feedback policy" is stated: the
infimum over state-feedback inputs is the same. -/
theorem lqsProblem_spec [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    (∀ u : ℕ → Ω → Fin m → ℝ, stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      ∫ ω, ((∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) +
        stochTraj A B 0 x₀ w u N ω ⬝ᵥ (Qf *ᵥ stochTraj A B 0 x₀ w u N ω))) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      sInf {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
        J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) =
      lqsMinCost A B Q R Qf N x₀ w (IsStateFeedbackInput A B 0 N x₀ w) := by
  refine ⟨fun u => by simp only [stochCost, lqrCost, Finset.range_eq_Ico], rfl, ?_⟩
  obtain ⟨-, -, hatt, -⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys
  set K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R
    (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N (t + 1))
  obtain ⟨u, hu⟩ := exists_feedback_input A B 0 x₀ w K
  obtain ⟨hna, hcost⟩ := hatt u fun j _ ω => hu j ω
  have hbdd : BddBelow {J | ∃ u, IsNonanticipativeInput 0 N x₀ w u ∧
      J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  symm
  refine IsLeast.csInf_eq ⟨⟨u, ⟨fun t => fun z => K t *ᵥ z, fun t => by fun_prop,
    fun t _ ht => ⟨(hna t (Nat.zero_le t) ht).1, hu t⟩⟩, hcost.symm⟩, ?_⟩
  rintro J ⟨u', ⟨π, hπ, hu'⟩, rfl⟩
  have hna' := stateFeedback_isNonanticipative A B hπ (fun j h1 h2 => (hu' j h1 h2).1)
    fun j h1 h2 => (hu' j h1 h2).2
  exact csInf_le hbdd ⟨u', hna', rfl⟩

/-- `l23:thm:bellman` For `t = N-1, …, 0` and every `z`,
`V_t(z) = zᵀQz + inf_v (vᵀRv + E[V_{t+1}(Az + Bv + w(t))])`, the expectation over `w(t)` alone;
the infimum is attained, and the state-feedback policy whose law `π_t(z)` is the minimizer attains
`V_t(z)` from every `(t, z)`.
DECISION: under the system's noise hypotheses; the infimum is `⨅ v`; "the minimizer" is a
measurable selection `π` of minimizers (stated to exist); "attains from every `(t, z)`" is: every
input that follows `π` along its own states from `(t, z)` is nonanticipative and has cost
`V_t(z)`. -/
theorem lqsValue_bellman [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let V := lqsValue A B Q R Qf N w
    let G : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun t z v =>
      v ⬝ᵥ (R *ᵥ v) + ∫ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω)
    (∀ t < N, ∀ z, V t z = z ⬝ᵥ (Q *ᵥ z) + ⨅ v, G t z v) ∧
    (∀ t < N, ∀ z, ∃ v, G t z v = ⨅ v', G t z v') ∧
    ∃ π : ℕ → (Fin n → ℝ) → Fin m → ℝ, (∀ t, Measurable (π t)) ∧
      (∀ t < N, ∀ z, G t z (π t z) = ⨅ v, G t z v) ∧
      ∀ t ≤ N, ∀ z (u : ℕ → Ω → Fin m → ℝ),
        (∀ j, t ≤ j → j < N → ∀ ω, u j ω = π j (stochTraj A B t (fun _ => z) w u j ω)) →
        IsNonanticipativeInput t N (fun _ => z) w u ∧
          stochCost Q R Qf t N (stochTraj A B t (fun _ => z) w u) u = V t z := by
  intro V G
  obtain ⟨hV, hfb, -⟩ := lqs_riccati_solution A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w _hsys
  obtain ⟨-, hc, -⟩ := lqs_noisy_completion_of_squares A B Q Qf R _hQ _hQf _hR N W μ₀ S₀ x₀ w
    _hsys
  set P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N with hPdef
  have hPsd : ∀ j ≤ N, (P j).PosSemidef := fun j hj =>
    riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ) (fun _ => _hR)
      _hQf j hj
  -- `G` in closed form
  have hG : ∀ t < N, ∀ z v, G t z v = z ⬝ᵥ (P t *ᵥ z) - z ⬝ᵥ (Q *ᵥ z) +
      (v - lqrGain A B R (P (t + 1)) *ᵥ z) ⬝ᵥ
        ((R + Bᵀ * P (t + 1) * B) *ᵥ (v - lqrGain A B R (P (t + 1)) *ᵥ z)) +
      trace (W * P (t + 1)) + ∑ j ∈ Finset.Ioc (t + 1) N, trace (W * P j) := by
    intro t ht z v
    have hw := _hsys.2.1 t ht
    have e1 : ∀ ω, V (t + 1) (A *ᵥ z + B *ᵥ v + w t ω) =
        (A *ᵥ z + B *ᵥ v + w t ω) ⬝ᵥ (P (t + 1) *ᵥ (A *ᵥ z + B *ᵥ v + w t ω)) +
          ∑ j ∈ Finset.Ioc (t + 1) N, trace (W * P j) := fun ω => hV (t + 1) ht _
    have e2 := expectation_quadratic_onestep (w t) hw.1 hw.2.1 W hw.2.2 (P (t + 1))
      (lqr_transpose_of_psd (hPsd (t + 1) ht)) (∑ j ∈ Finset.Ioc (t + 1) N, trace (W * P j))
      (A *ᵥ z + B *ᵥ v)
    have e3 := (riccatiStep_completion_of_squares A B Q R _hQ _hR (P (t + 1))
      (hPsd (t + 1) ht)).2.1 z v
    have hPt : P t = riccatiStep A B Q R (P (t + 1)) :=
      riccatiSeq_of_lt (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N ht
    simp only [G]
    simp_rw [e1]
    rw [e2, hPt]
    simp only [riccatiStep, lqrGain] at e3 ⊢
    linear_combination e3
  have hmin : ∀ t < N, ∀ z, ⨅ v, G t z v = G t z (lqrGain A B R (P (t + 1)) *ᵥ z) := by
    intro t ht z
    refine ciInf_eq_of_le _ fun v => ?_
    rw [hG t ht, hG t ht]
    have := lqr_res_nonneg (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B)
      (fun _ => _hQ) (fun _ => _hR) _hQf ht) (v - lqrGain A B R (P (t + 1)) *ᵥ z)
    simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero]
    linarith
  refine ⟨fun t ht z => ?_, fun t ht z => ⟨_, (hmin t ht z).symm⟩,
    fun t z => lqrGain A B R (P (t + 1)) *ᵥ z, fun t => by fun_prop,
    fun t ht z => (hmin t ht z).symm, fun t ht z u hu => hfb t ht z u hu⟩
  rw [hmin t ht z, hG t ht]
  change lqsValue A B Q R Qf N w t z = _
  rw [hV t ht.le, hc t ht]
  simp only [sub_self, mulVec_zero, dotProduct_zero, add_zero]
  ring

/-- `l23:def:average` On the infinite horizon, with `Q ≥ 0`, `R > 0`, the average cost of a
nonanticipative input is `J_av = limsup_N (1/N)E[∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t))]`; the
average-cost problem is to minimize it over such inputs.
DECISION: the `avgCost` (`EReal`; stated: its unfolding); the infinite horizon is
`∀ N, IsLinStochSystem N …` and nonanticipative is `∀ N, IsNonanticipativeInput 0 N x₀ w u`; the
problem is a name. -/
theorem avgCost_spec (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) :
    avgCost Q R x u = limsup (fun N : ℕ => (((N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
      (x t ω ⬝ᵥ (Q *ᵥ x t ω) + u t ω ⬝ᵥ (R *ᵥ u t ω))) : EReal)) atTop := by
  rfl

/-- `l23:lem:dualtrace` For Schur `F`, symmetric `W`, `Q̃`, and `Σ`, `P` the (unique) solutions of
`Σ = FΣFᵀ + W` and `P = FᵀPF + Q̃`: `Tr(Q̃Σ) = Tr(WP)`. -/
theorem stein_dual_trace (F : Matrix (Fin n) (Fin n) ℝ) (_hF : IsSchur F)
    (W Qt : Matrix (Fin n) (Fin n) ℝ)
    (_hW : Wᵀ = W) (_hQt : Qtᵀ = Qt) (S P : Matrix (Fin n) (Fin n) ℝ) (_hS : S = F * S * Fᵀ + W)
    (_hP : P = Fᵀ * P * F + Qt) :
    trace (Qt * S) = trace (W * P) := by
  have hQ : Qt = P - Fᵀ * P * F := by rw [_hP]; abel_nf; rw [← _hP]; abel
  have hW : W = S - F * S * Fᵀ := by rw [_hS]; abel_nf; rw [← _hS]; abel
  rw [hQ, hW, Matrix.sub_mul, Matrix.sub_mul, trace_sub, trace_sub]
  have h1 : trace (Fᵀ * P * F * S) = trace (F * S * Fᵀ * P) :=
    calc trace (Fᵀ * P * F * S) = trace (Fᵀ * (P * F * S)) := by simp only [Matrix.mul_assoc]
      _ = trace ((P * F * S) * Fᵀ) := trace_mul_comm _ _
      _ = trace (P * (F * S * Fᵀ)) := by simp only [Matrix.mul_assoc]
      _ = trace ((F * S * Fᵀ) * P) := trace_mul_comm _ _
  rw [trace_mul_comm P S, h1]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:openloop): the state is the noiseless state plus the noise
response, `x(t) = x̄(t) + e(t)`. -/
theorem stochTraj_superpose (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (u : ℕ → Ω → Fin m → ℝ) (t : ℕ) (ω : Ω) :
    stochTraj A B 0 x₀ w u t ω = stochTraj A B 0 x₀ (fun _ _ => 0) u t ω +
      stochTraj A B 0 (fun _ => 0) w (fun _ _ => 0) t ω := by
  induction t with
  | zero => simp [stochTraj]
  | succ t ih =>
    rw [stochTraj_succ A B _ _ _ (Nat.zero_le t), stochTraj_succ A B _ _ _ (Nat.zero_le t),
      stochTraj_succ A B _ _ _ (Nat.zero_le t), ih, mulVec_add, mulVec_zero]
    abel

/-- Helper (no book label, l23:pro:openloop): the noise alone, from `x(0) = 0`, is a linear
stochastic system with `μ₀ = 0`, `Σ₀ = 0`. -/
theorem IsLinStochSystem.zero_start [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ} (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    IsLinStochSystem N W 0 0 (fun _ => 0) w := by
  have hW : iIndepFun (fun k : Fin N => w k) := by
    have h := hsys.2.2.2.2.2.precomp (g := Fin.succ) (Fin.succ_injective N)
    convert h using 1
    funext k; rw [Fin.cons_succ]
  refine ⟨hsys.1, hsys.2.1, hasFiniteSecondMoments_const 0, by funext i; simp [meanVec], ?_,
    iIndepFun_cons _ _ aemeasurable_const (fun k => AEMeasurable.of_eval fun i =>
      ((hsys.2.1 k k.2).1 i).aestronglyMeasurable.aemeasurable) (indepFun_const_left _ _) hW⟩
  ext i j; simp [covMat, meanVec]

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:openloop): `(a + b)ᵀM(a + b) = aᵀMa + 2bᵀMa + bᵀMb`, `M = Mᵀ`. -/
theorem quad_add_sym {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (a b : Fin n → ℝ) :
    (a + b) ⬝ᵥ (M *ᵥ (a + b)) = a ⬝ᵥ (M *ᵥ a) + 2 * (b ⬝ᵥ (M *ᵥ a)) + b ⬝ᵥ (M *ᵥ b) := by
  have hsw : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by rw [lqr_dot_swap, hM]
  rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsw]; ring

/-- Helper (no book label, l23:pro:openloop): the expected LQ cost of a path with states and inputs
of finite second moments is finite. -/
theorem integrable_lqrCost {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {t N : ℕ} {x : ℕ → Ω → Fin n → ℝ} {u : ℕ → Ω → Fin m → ℝ}
    (hx : ∀ j ≤ N, HasFiniteSecondMoments (x j)) (hu : ∀ j < N, HasFiniteSecondMoments (u j)) :
    Integrable fun ω => lqrCost (fun _ => Q) (fun _ => R) Qf t N (fun j => x j ω)
      (fun j => u j ω) := by
  unfold lqrCost
  refine (integrable_finsetSum _ fun j hj => ?_).add
    ((hx N le_rfl).integrable_bilin (hx N le_rfl) _)
  have hj := (Finset.mem_Ico.1 hj).2
  exact ((hx j hj.le).integrable_bilin (hx j hj.le) _).add ((hu j hj).integrable_bilin (hu j hj) _)

/-- Helper (no book label, l23:pro:openloop): the expected cost of an open-loop input is the
expected noiseless cost plus `∑_{t<N} Tr(QE_t) + Tr(Q_fE_N)`. -/
theorem lqs_openloop_decomp [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) {N : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {μ₀ : Fin n → ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} {x₀ : Ω → Fin n → ℝ} {w : ℕ → Ω → Fin n → ℝ}
    (hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) {u : ℕ → Ω → Fin m → ℝ}
    (hu : IsOpenLoopInput N x₀ u) :
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      (∫ ω, lqrCost (fun _ => Q) (fun _ => R) Qf 0 N
        (fun j => stochTraj A B 0 x₀ (fun _ _ => 0) u j ω) (fun j => u j ω)) +
      ((∑ t ∈ Finset.Ico 0 N, trace (Q * ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j)) +
        trace (Qf * ∑ j ∈ Finset.range N, A ^ j * W * Aᵀ ^ j)) := by
  set xb := stochTraj A B 0 x₀ (fun _ _ => 0) u with hxb
  set e := stochTraj A B 0 (fun _ => 0) w (fun _ _ => (0 : Fin m → ℝ)) with he
  set E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
  have hw : ∀ j < N, HasFiniteSecondMoments (w j) := fun j hj => (hsys.2.1 j hj).1
  have huF : ∀ j < N, HasFiniteSecondMoments (u j) := fun j hj => (hu j hj).1
  have hxbF : ∀ t ≤ N, HasFiniteSecondMoments (xb t) :=
    stochTraj_hasFiniteSecondMoments A B hsys.2.2.1
      (fun _ _ => hasFiniteSecondMoments_const 0) fun j _ hj => huF j hj
  have heF : ∀ t ≤ N, HasFiniteSecondMoments (e t) :=
    stochTraj_hasFiniteSecondMoments A B (hasFiniteSecondMoments_const 0) hw
      fun _ _ _ => hasFiniteSecondMoments_const 0
  have hprop := stochSystem_mean_cov_propagation A B N W 0 0 (fun _ => 0) w hsys.zero_start
    (fun _ => 0)
  have hem : ∀ t ≤ N, meanVec (e t) = 0 := fun t ht => by
    rw [((hprop.2.2.2.2) t ht).1]; simp
  have hec : ∀ t ≤ N, covMat (e t) = E t := fun t ht => by
    rw [((hprop.2.2.2.2) t ht).2]; simp [E]
  -- independence of the noiseless state and the noise response
  have hind : ∀ t ≤ N, IndepFun (e t) (xb t) := by
    intro t ht
    obtain ⟨φ, hφ, hxφ⟩ := stochTraj_noiseDet A B x₀ (fun _ _ => 0) u (fun j _ hj => by
      obtain ⟨-, ψ, hψ, hu'⟩ := hu j hj
      exact ⟨fun v => ψ v.1, hψ.comp measurable_fst, hu'⟩) t (Nat.zero_le t) ht
    obtain ⟨φ', hφ', heφ⟩ := stochTraj_noiseDet A B (fun _ => (0 : Fin n → ℝ)) w
      (fun _ _ => (0 : Fin m → ℝ)) (fun j _ _ => ⟨fun _ => 0, measurable_const, fun _ => rfl⟩)
      t (Nat.zero_le t) ht
    have g1 : Measurable fun z : Fin n → ℝ => φ (z, fun _ => 0) :=
      hφ.comp (measurable_id.prodMk measurable_const)
    have g2 : Measurable fun v : Fin (N - 0) → Fin n → ℝ =>
        φ' (0, fun i : Fin (t - 0) => v ⟨i, by omega⟩) :=
      hφ'.comp (measurable_const.prodMk (Measurable.of_eval fun i => measurable_pi_apply _))
    have := (hsys.indepFun_init.comp g1 g2).symm
    convert this using 1
    · funext ω; exact heφ ω
    · funext ω; exact hxφ ω
  -- the pathwise decomposition
  have hQs := lqr_transpose_of_psd hQ
  have hQfs := lqr_transpose_of_psd hQf
  set nt : ℕ → Ω → ℝ := fun t ω => 2 * (e t ω ⬝ᵥ (Q *ᵥ xb t ω)) + e t ω ⬝ᵥ (Q *ᵥ e t ω)
  set nN : Ω → ℝ := fun ω => 2 * (e N ω ⬝ᵥ (Qf *ᵥ xb N ω)) + e N ω ⬝ᵥ (Qf *ᵥ e N ω)
  have hpath : ∀ ω, lqrCost (fun _ => Q) (fun _ => R) Qf 0 N
      (fun j => stochTraj A B 0 x₀ w u j ω) (fun j => u j ω) =
      lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (fun j => xb j ω) (fun j => u j ω) +
        (∑ t ∈ Finset.Ico 0 N, nt t ω + nN ω) := by
    intro ω
    simp only [lqrCost, stochTraj_superpose A B x₀ w u _ ω, quad_add_sym hQs, quad_add_sym hQfs,
      nt, nN, xb, e, Finset.sum_add_distrib]
    ring
  have hnt : ∀ t ≤ N, Integrable (nt t) ∧ ∫ ω, nt t ω = trace (Q * E t) := by
    intro t ht
    have i1 := ((heF t ht).integrable_bilin (hxbF t ht) Q).const_mul 2
    have i2 := (heF t ht).integrable_bilin (heF t ht) Q
    refine ⟨i1.add i2, ?_⟩
    simp only [nt]
    rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul,
      integral_bilin_indep_eq_zero (heF t ht) (hxbF t ht) (hind t ht) (hem t ht),
      integral_quad_noise (heF t ht) (hem t ht) (hec t ht) hQs, trace_mul_comm]
    ring
  have hnN : Integrable nN ∧ ∫ ω, nN ω = trace (Qf * E N) := by
    have i1 := ((heF N le_rfl).integrable_bilin (hxbF N le_rfl) Qf).const_mul 2
    have i2 := (heF N le_rfl).integrable_bilin (heF N le_rfl) Qf
    refine ⟨i1.add i2, ?_⟩
    simp only [nN]
    rw [MeasureTheory.integral_add i1 i2, MeasureTheory.integral_const_mul,
      integral_bilin_indep_eq_zero (heF N le_rfl) (hxbF N le_rfl) (hind N le_rfl)
        (hem N le_rfl),
      integral_quad_noise (heF N le_rfl) (hem N le_rfl) (hec N le_rfl) hQfs, trace_mul_comm]
    ring
  have iL := integrable_lqrCost (Q := Q) (R := R) (Qf := Qf) (t := 0) hxbF huF
  have isum : Integrable fun ω => ∑ t ∈ Finset.Ico 0 N, nt t ω :=
    integrable_finsetSum _ fun t ht => (hnt t (Finset.mem_Ico.1 ht).2.le).1
  have isum2 : Integrable fun ω => ∑ t ∈ Finset.Ico 0 N, nt t ω + nN ω := isum.add hnN.1
  unfold stochCost
  simp_rw [hpath]
  rw [MeasureTheory.integral_add iL isum2, MeasureTheory.integral_add isum hnN.1,
    MeasureTheory.integral_finsetSum _ fun t ht => (hnt t (Finset.mem_Ico.1 ht).2.le).1, hnN.2]
  congr 2
  exact Finset.sum_congr rfl fun t ht => (hnt t (Finset.mem_Ico.1 ht).2.le).2

omit [MeasureSpace Ω] in
/-- Helper (no book label, l23:pro:openloop): along the noiseless path, the deterministic cost is
`x(0)ᵀP₀x(0)` plus the nonnegative completion-of-squares residuals. -/
theorem noiseless_cost_riccati (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hQf : Qf.PosSemidef) (hR : R.PosDef) (N : ℕ) (x₀ : Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (ω : Ω) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let xb := stochTraj A B 0 x₀ (fun _ _ => 0) u
    lqrCost (fun _ => Q) (fun _ => R) Qf 0 N (fun j => xb j ω) (fun j => u j ω) =
      x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) + ∑ j ∈ Finset.Ico 0 N,
        ((u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω))) ∧
      ∀ j < N, 0 ≤ (u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω) ⬝ᵥ
          ((R + Bᵀ * P (j + 1) * B) *ᵥ (u j ω - lqrGain A B R (P (j + 1)) *ᵥ xb j ω)) := by
  intro P xb
  refine ⟨?_, fun j hj => lqr_res_nonneg
    (riccatiSeq_gain_posDef (fun _ => hQ) (fun _ => hR) hQf hj) _⟩
  have h := lqrCost_noisy_riccati A B hQ hQf hR (Nat.zero_le N) (fun j => xb j ω)
    (fun j => u j ω) (fun _ => 0) (fun j hj _ => by
      simp only [xb, stochTraj_succ A B _ _ _ hj ω])
  simp only [zero_dotProduct, mulVec_zero, dotProduct_zero, mul_zero, add_zero] at h
  rw [h]; rfl

/-- `l23:thm:average` Let `(A, B)` be stabilizable, `(A, C)` detectable, `Q = CᵀC`, `P` the
stabilizing DARE solution of l21:thm:stability, `K = -(R + BᵀPB)⁻¹BᵀPA`. (i) Every nonanticipative
input has `J_av ≥ Tr(WP)`; (ii) `u = Kx` has `J_av = Tr(WP)` and its running average converges;
(iii) the optimal average cost is `Tr(WP)`, independent of the distribution of `x(0)`, and the
optimal policy depends on neither `X` nor `W`.
DECISION: "the stabilizing DARE solution" is written out from approved pieces (`Pᵀ = P`,
`R + BᵀPB > 0`, `P = riccatiStep A B Q R P`, `A + B·lqrGain A B R P` Schur), not the Ch. 21
definitions; `K = lqrGain A B R P`; stabilizable / detectable are the approved discrete-time
notions; the system is on the infinite horizon; (iii) is the infimum of `avgCost` over
nonanticipative inputs; "independent of `x(0)`" and "depends on neither `X` nor `W`" are the form
of the statement (the value and `K` do not involve them). -/
theorem lqs_average_cost_optimal [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (_hR : R.PosDef)
    (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B) (_hAC : IsDetectableDT A C)
    (P : Matrix (Fin n) (Fin n) ℝ) (_hPsym : Pᵀ = P) (_hPd : (R + Bᵀ * P * B).PosDef)
    (_hP : P = riccatiStep A B Q R P) (_hPs : IsSchur (A + B * lqrGain A B R P))
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : ∀ N, IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let K := lqrGain A B R P
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u) ∧
    (∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P)))) ∧
    sInf {J | ∃ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      J = avgCost Q R (stochTraj A B 0 x₀ w u) u} = ((trace (W * P) : ℝ) : EReal) := by
  intro K
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa using lqr_psd_conj (PosSemidef.one (n := Fin p) (R := ℝ)) C
  have hW : W.PosSemidef := (_hsys 0).1
  have hx₀ : HasFiniteSecondMoments x₀ := (_hsys 0).2.2.1
  have hw : ∀ N, ∀ j < N, HasFiniteSecondMoments (w j) := fun N j hj => ((_hsys N).2.1 j hj).1
  set Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0 with hPit
  -- the value iteration converges to `P`
  have hlim : Tendsto Pit atTop (𝓝 P) := by
    obtain ⟨P', hP', -⟩ := (riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB).2.2.2.2
    have := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P' hP').2.2.1 P
      ⟨⟨_hPsym, _hPd, _hP⟩, _hPs⟩
    rwa [this]
  have htr : Tendsto (fun k => trace (W * Pit k)) atTop (𝓝 (trace (W * P))) :=
    ((continuous_const.matrix_mul continuous_id).matrix_trace.tendsto P).comp hlim
  -- part 1: lower bound for every nonanticipative input
  have hlow : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ N, IsNonanticipativeInput 0 N x₀ w u) →
      ((trace (W * P) : ℝ) : EReal) ≤ avgCost Q R (stochTraj A B 0 x₀ w u) u := by
    intro u hu
    have hb : ∀ N : ℕ, (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, trace (W * Pit k) ≤
        (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
          (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
            u t ω ⬝ᵥ (R *ᵥ u t ω)) := by
      intro N
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
      have hc := (lqs_noisy_completion_of_squares A B Q 0 R hQ PosSemidef.zero _hR N W μ₀ S₀ x₀
        w (_hsys N)).2.2.2 0 (Nat.zero_le N) x₀ u hx₀ (_hsys N).indepFun_init (hu N)
      dsimp only at hc
      rw [(lqsProblem_spec A B Q 0 R hQ PosSemidef.zero _hR N W μ₀ S₀ x₀ w (_hsys N)).1 u] at hc
      simp only [zero_mulVec, dotProduct_zero, add_zero] at hc
      rw [hc]
      have hPs : ∀ j ≤ N, (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N
          j).PosSemidef := riccatiSeq_posSemidef (fun _ => hQ) (fun _ => _hR) PosSemidef.zero
      have h1 : 0 ≤ ∫ ω, x₀ ω ⬝ᵥ (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
          (fun _ => R) 0 N 0 *ᵥ x₀ ω) :=
        integral_nonneg fun ω => quad_nonneg (hPs 0 (Nat.zero_le N)) _
      have h3 : 0 ≤ ∫ ω, ∑ j ∈ Finset.Ico 0 N,
          (u j ω - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
            (fun _ => R) 0 N (j + 1)) *ᵥ stochTraj A B 0 x₀ w u j ω) ⬝ᵥ
          ((R + Bᵀ * riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N (j + 1) *
            B) *ᵥ (u j ω - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q)
            (fun _ => R) 0 N (j + 1)) *ᵥ stochTraj A B 0 x₀ w u j ω)) :=
        integral_nonneg fun ω => Finset.sum_nonneg fun j hj => lqr_res_nonneg
          (riccatiSeq_gain_posDef (fun _ => hQ) (fun _ => _hR) PosSemidef.zero
            (Finset.mem_Ico.1 hj).2) _
      have h2 : ∑ j ∈ Finset.Ioc 0 N, trace (W * riccatiSeq (fun _ => A) (fun _ => B)
          (fun _ => Q) (fun _ => R) 0 N j) = ∑ k ∈ Finset.range N, trace (W * Pit k) := by
        rw [← sum_Ico_succ_eq_sum_Ioc, ← Finset.range_eq_Ico, ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        rw [riccatiSeq_const_eq_iterate A B Q 0 R N j (N - 1 - j + 1) (by omega)]
      linarith
    have hh := htr.cesaro
    unfold avgCost
    rw [← (EReal.tendsto_coe.2 hh).limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall fun N => EReal.coe_le_coe_iff.2 (hb N))
  -- part 2: the stationary feedback attains it
  have hfb : ∀ u : ℕ → Ω → Fin m → ℝ, (∀ t ω, u t ω = K *ᵥ stochTraj A B 0 x₀ w u t ω) →
      (∀ N, IsNonanticipativeInput 0 N x₀ w u) ∧
      avgCost Q R (stochTraj A B 0 x₀ w u) u = ((trace (W * P) : ℝ) : EReal) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) := by
    intro u hu
    have hna : ∀ N, IsNonanticipativeInput 0 N x₀ w u := fun N =>
      feedback_isNonanticipative A B (N := N) (G := fun _ => K) hx₀ (hw N)
        fun j _ _ ω => hu j ω
    have hxF : ∀ t, HasFiniteSecondMoments (stochTraj A B 0 x₀ w u t) := fun t =>
      stochTraj_hasFiniteSecondMoments A B hx₀ (hw t) (fun j h1 h2 => (hna t j h1 h2).1) t le_rfl
    have huF : ∀ t, HasFiniteSecondMoments (u t) := fun t =>
      (hna (t + 1) t (Nat.zero_le t) (Nat.lt_succ_self t)).1
    obtain ⟨SK, hSK, -, -, hcost⟩ := stochSystem_feedback_steady A B W μ₀ S₀ x₀ w _hsys K _hPs u
      hu Q R hQ _hR
    have hL : trace ((Q + Kᵀ * R * K) * SK) = trace (W * P) := by
      refine stein_dual_trace (A + B * K) _hPs W (Q + Kᵀ * R * K) (lqr_transpose_of_psd hW) ?_
        SK P hSK ?_
      · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
          lqr_transpose_of_psd hQ, lqr_transpose_of_psd _hR.posSemidef, Matrix.mul_assoc]
      · rw [← add_assoc]; exact dare_joseph ⟨_hPsym, _hPd, _hP⟩
    rw [hL] at hcost
    have hsw : ∀ N : ℕ, (∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) = ∑ t ∈ Finset.range N, ∫ ω,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω)) := fun N =>
      MeasureTheory.integral_finsetSum _ fun t _ =>
        ((hxF t).integrable_bilin (hxF t) Q).add ((huF t).integrable_bilin (huF t) R)
    have hT : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Finset.range N,
        (stochTraj A B 0 x₀ w u t ω ⬝ᵥ (Q *ᵥ stochTraj A B 0 x₀ w u t ω) +
          u t ω ⬝ᵥ (R *ᵥ u t ω))) atTop (𝓝 (trace (W * P))) := by
      simp_rw [hsw]; exact hcost.cesaro
    exact ⟨hna, (EReal.tendsto_coe.2 hT).limsup_eq, hT⟩
  obtain ⟨u₀, hu₀⟩ := exists_feedback_input A B 0 x₀ w (fun _ => K)
  obtain ⟨hna₀, havg₀, -⟩ := hfb u₀ hu₀
  exact ⟨hlow, hfb, le_antisymm (sInf_le ⟨u₀, hna₀, havg₀.symm⟩)
    (le_sInf fun _ ⟨u, hu, hJ⟩ => hJ ▸ hlow u hu)⟩

/-- `l23:pro:ordering` For every instance of l23:def:problem, `J_pre ≤ J⋆ ≤ J_ol ≤ J_nc`.
DECISION: `J_pre`, `J⋆`, `J_ol` are the `lqsMinCost` over prescient, nonanticipative and
open-loop inputs (§23.5); `J_nc` is the cost of the zero input. -/
theorem lqs_information_ordering [IsProbabilityMeasure (volume : Measure Ω)]
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    lqsMinCost A B Q R Qf N x₀ w (IsPrescientInput N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsNonanticipativeInput 0 N x₀ w) ≤
      lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ∧
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) ≤
      stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) := by
  have hbdd : ∀ C : (ℕ → Ω → Fin m → ℝ) → Prop,
      BddBelow {J | ∃ u, C u ∧ J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    fun C => ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  have hol0 : IsOpenLoopInput N x₀ (fun _ _ => (0 : Fin m → ℝ)) := fun t _ =>
    ⟨hasFiniteSecondMoments_const 0, fun _ => 0, measurable_const, fun _ => rfl⟩
  have hol : ∀ u : ℕ → Ω → Fin m → ℝ, IsOpenLoopInput N x₀ u → IsNonanticipativeInput 0 N x₀ w u :=
    fun u hu t _ ht => by
      obtain ⟨hF, ψ, hψ, hu⟩ := hu t ht
      exact ⟨hF, fun v : (Fin n → ℝ) × (Fin (t - 0) → Fin n → ℝ) => ψ v.1,
        hψ.comp measurable_fst, hu⟩
  have hna : ∀ u : ℕ → Ω → Fin m → ℝ, IsNonanticipativeInput 0 N x₀ w u →
      IsPrescientInput N x₀ w u :=
    fun u hu t ht => by
      obtain ⟨hF, ψ, hψ, hu⟩ := hu t (Nat.zero_le t) ht
      refine ⟨hF, fun v : (Fin n → ℝ) × (Fin N → Fin n → ℝ) =>
        ψ (v.1, fun i => v.2 ⟨i, by omega⟩), hψ.comp
        (measurable_fst.prodMk (Measurable.of_eval fun i =>
          (measurable_pi_apply _).comp measurable_snd)), fun ω => ?_⟩
      rw [hu ω]; simp only [zero_add]
  refine ⟨csInf_le_csInf (hbdd _) ⟨_, _, hol _ hol0, rfl⟩ ?_,
    csInf_le_csInf (hbdd _) ⟨_, _, hol0, rfl⟩ ?_, csInf_le (hbdd _) ⟨_, hol0, rfl⟩⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hna u hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hol u hu, rfl⟩

/-- `l23:pro:openloop` With `P_t`, `K_t` of l20:thm:riccati and `E_t = ∑_{j<t} AʲW(Aᵀ)ʲ` (the
covariance of the noise part `e(t)`, §23.5):
`J_ol = Tr(XP_0) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)`, attained by the certainty-equivalent
open-loop input `u(t) = K_t x̄(t)` (the deterministic LQR input from `x(0)`, noise set to its
mean); and `J_nc = Tr(XP_0^nc) + ∑_{t=1}^{N-1} Tr(QE_t) + Tr(Q_fE_N)` with `P_N^nc = Q_f`,
`P_t^nc = Q + AᵀP_{t+1}^ncA`.
DECISION: `x̄` is the noiseless trajectory `stochTraj A B 0 x₀ 0 u` (pathwise in `x(0)`); "attained
by" is: every input with `u(t) = K_t x̄(t)` along its own noiseless states is open-loop and has
expected cost `J_ol`; `P^nc` is `riccatiSeq` with `B = 0` (its recursion stated). -/
theorem lqs_openloop_cost [IsProbabilityMeasure (volume : Measure Ω)] (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) (N : ℕ)
    (W : Matrix (Fin n) (Fin n) ℝ) (μ₀ : Fin n → ℝ) (S₀ : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Ω → Fin n → ℝ) (w : ℕ → Ω → Fin n → ℝ) (_hsys : IsLinStochSystem N W μ₀ S₀ x₀ w) :
    let P := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
    let K : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => lqrGain A B R (P (t + 1))
    let E : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => ∑ j ∈ Finset.range t, A ^ j * W * Aᵀ ^ j
    let Pnc := riccatiSeq (fun _ => A) (fun _ => (0 : Matrix (Fin n) (Fin m) ℝ)) (fun _ => Q)
      (fun _ => R) Qf N
    let X := secondMomentMat x₀
    let noise : ℝ := (∑ t ∈ Finset.Ico 1 N, trace (Q * E t)) + trace (Qf * E N)
    lqsMinCost A B Q R Qf N x₀ w (IsOpenLoopInput N x₀) = trace (X * P 0) + noise ∧
    (∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      IsOpenLoopInput N x₀ u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise) ∧
    Pnc N = Qf ∧ (∀ t < N, Pnc t = Q + Aᵀ * Pnc (t + 1) * A) ∧
    stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w (fun _ _ => 0)) (fun _ _ => 0) =
      trace (X * Pnc 0) + noise := by
  intro P K E Pnc X noise
  have hx₀ : HasFiniteSecondMoments x₀ := _hsys.2.2.1
  have hnoise : (∑ t ∈ Finset.Ico 0 N, trace (Q * E t)) + trace (Qf * E N) = noise := by
    simp only [noise]
    congr 1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.sum_eq_sum_Ico_succ_bot hN]; simp [E]
  have key : ∀ u, IsOpenLoopInput N x₀ u → stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u =
      (∫ ω, lqrCost (fun _ => Q) (fun _ => R) Qf 0 N
        (fun j => stochTraj A B 0 x₀ (fun _ _ => 0) u j ω) (fun j => u j ω)) + noise :=
    fun u hu => by rw [lqs_openloop_decomp A B _hQ _hQf _hsys hu, hnoise]
  have hxbF : ∀ u, IsOpenLoopInput N x₀ u →
      ∀ t ≤ N, HasFiniteSecondMoments (stochTraj A B 0 x₀ (fun _ _ => 0) u t) :=
    fun u hu => stochTraj_hasFiniteSecondMoments A B hx₀
      (fun _ _ => hasFiniteSecondMoments_const 0) fun j _ hj => (hu j hj).1
  have hP0s : (P 0)ᵀ = P 0 := lqr_transpose_of_psd
    (riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf 0 (Nat.zero_le N))
  have hX : ∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) = trace (X * P 0) := by
    rw [(expectation_quadratic_trace x₀ hx₀ _ hP0s).1, trace_mul_comm]
  -- lower bound for every open-loop input
  have hlow : ∀ u, IsOpenLoopInput N x₀ u →
      trace (X * P 0) + noise ≤ stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u := by
    intro u hu
    rw [key u hu, ← hX]
    refine add_le_add_left (MeasureTheory.integral_mono (hx₀.integrable_bilin hx₀ _)
      (integrable_lqrCost (hxbF u hu) fun j hj => (hu j hj).1) fun ω => ?_) _
    obtain ⟨h1, h2⟩ := noiseless_cost_riccati A B _hQ _hQf _hR N x₀ u ω
    rw [h1]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => h2 j (Finset.mem_Ico.1 hj).2)
  -- the feedback input attains it
  have hfb : ∀ u : ℕ → Ω → Fin m → ℝ,
      (∀ t ω, u t ω = K t *ᵥ stochTraj A B 0 x₀ (fun _ _ => 0) u t ω) →
      IsOpenLoopInput N x₀ u ∧
        stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u = trace (X * P 0) + noise := by
    intro u hu
    have hna := feedback_isNonanticipative A B (N := N) (w := fun _ _ => 0) (G := K) hx₀
      (fun _ _ => hasFiniteSecondMoments_const 0) fun j _ _ ω => hu j ω
    have hol : IsOpenLoopInput N x₀ u := fun t ht => by
      obtain ⟨hF, ψ, hψ, h⟩ := hna t (Nat.zero_le t) ht
      exact ⟨hF, fun z => ψ (z, fun _ => 0), hψ.comp (measurable_id.prodMk measurable_const),
        fun ω => h ω⟩
    refine ⟨hol, ?_⟩
    rw [key u hol, ← hX]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    obtain ⟨h1, -⟩ := noiseless_cost_riccati A B _hQ _hQf _hR N x₀ u ω
    simp only at h1 ⊢
    rw [h1, Finset.sum_eq_zero fun j _ => by rw [hu j ω]; simp [K, P], add_zero]
  have hbdd : BddBelow
      {J | ∃ u, IsOpenLoopInput N x₀ u ∧ J = stochCost Q R Qf 0 N (stochTraj A B 0 x₀ w u) u} :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact stochCost_nonneg _hQ _hQf _hR _ _ _ _⟩
  obtain ⟨u₀, hu₀⟩ := exists_feedback_input A B 0 x₀ (fun _ _ => 0) K
  obtain ⟨hol₀, hc₀⟩ := hfb u₀ hu₀
  refine ⟨le_antisymm (csInf_le hbdd ⟨u₀, hol₀, hc₀.symm⟩)
    (le_csInf ⟨_, u₀, hol₀, rfl⟩ fun _ ⟨u, hu, hJ⟩ => hJ ▸ hlow u hu), hfb,
    riccatiSeq_self _ _ _ _ _ _, fun t ht => ?_, ?_⟩
  · simp only [Pnc]; rw [riccatiSeq_of_lt _ _ _ _ _ _ ht]; simp [riccatiStep]
  · have hol0 : IsOpenLoopInput N x₀ (fun _ _ => (0 : Fin m → ℝ)) := fun t _ =>
      ⟨hasFiniteSecondMoments_const 0, fun _ => 0, measurable_const, fun _ => rfl⟩
    have hPnc0s : (Pnc 0)ᵀ = Pnc 0 := lqr_transpose_of_psd
      (riccatiSeq_posSemidef (fun _ => _hQ) (fun _ => _hR) _hQf 0 (Nat.zero_le N))
    rw [key _ hol0, ← trace_mul_comm, ← (expectation_quadratic_trace x₀ hx₀ _ hPnc0s).1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h := lqrCost_noisy_riccati A 0 _hQ _hQf _hR (Nat.zero_le N)
      (fun j => stochTraj A B 0 x₀ (fun _ _ => 0) (fun _ _ => (0 : Fin m → ℝ)) j ω)
      (fun _ => (0 : Fin m → ℝ)) (fun _ => 0) (fun j hj _ => by
        simp only [stochTraj_succ A B _ _ _ hj ω, mulVec_zero])
    simp only at h ⊢
    rw [h]
    simp [lqrGain, stochTraj, Pnc]

end LinearSystems

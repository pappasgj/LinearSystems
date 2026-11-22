/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Spectrum
import LinearSystems.OptimalControl.LQRFinite
import LinearSystems.OptimalControl.Riccati
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Stabilizability
import LinearSystems.Stability.Lyapunov
import LinearSystems.Structure.Observability
import LinearSystems.Estimation.Observers
import LinearSystems.Feedback.StateFeedback
import LinearSystems.Stability.LTI

/-!
# LQRInfinite

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 21 statements (`LinearSystemsBook/Ch21.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `ihlqrCost` (book l21:def:ihlqr, l21:def:value;
module `OptimalControl/LQRInfinite`):
the infinite-horizon LQR cost `J(U) = ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` of a state sequence `x`
and an input sequence `u`, in `EReal`, as the supremum of the partial sums `∑_{t<N}`.
DECISION: the partial sums are the approved `lqrCost` with `Q_f = 0` (constant weights); for
`Q ≥ 0`, `R > 0` the terms are nonnegative, so the supremum is the sum of the series when it
converges and `⊤` when it diverges (no junk value of `tsum`). -/
noncomputable def ihlqrCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) : EReal :=
  ⨆ N : ℕ, ((lqrCost (fun _ => Q) (fun _ => R) 0 0 N x u : ℝ) : EReal)

/-- Dictionary entry `ihlqrValue` (book l21:def:value, l21:def:ihlqr; module
`OptimalControl/LQRInfinite`): the value function `V(z)`, the infimum (in `EReal`, so `⊤` when no
input has finite cost) of the infinite-horizon cost over all input sequences, the states obeying
`x(0) = z`, `x(t + 1) = Ax(t) + Bu(t)` for all `t`. `J⋆` from `x₀` is `V(x₀)`. -/
noncomputable def ihlqrValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) : EReal :=
  sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
    (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ c = ihlqrCost Q R x u}

/-- Dictionary entry `IsStabilizingDARESolution` (book l21:def:stabilizing; module
`OptimalControl/LQRInfinite`): `P` is a stabilizing solution of the DARE: it solves the DARE and
its closed-loop matrix `A + BK`, `K = -(R + BᵀPB)⁻¹BᵀPA` (the approved `lqrGain A B R P`), is
Schur. -/
def IsStabilizingDARESolution (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsDARESolution A B Q R P ∧ IsSchur (A + B * lqrGain A B R P)

/-- Dictionary entry `IsRecedingHorizonLaw` (book l21:def:rhc; module
`OptimalControl/LQRInfinite`): the law `u(t) = κ t (x(t))` is the receding-horizon control law with
horizon `N` and terminal weight `Q_f`: at every time `t` and state `z`, an `N`-step plan from
`(t, z)` minimizing `∑_{τ=t}^{t+N-1} (x(τ)ᵀQx(τ) + u(τ)ᵀRu(τ)) + x(t + N)ᵀQ_f x(t + N)` exists,
and every minimizing plan has first input `û(t) = κ t z`.
DECISION: the `N`-step cost and its minimum are the approved `lqrCost` and `lqrValue` on
`[t, t + N]` at constant data; "the plan" (the book presumes a unique minimizer) is read as: one
exists, and every one starts with `κ t z`; the law may depend on `t` (that it does not is
l21:pro:rhc). -/
def IsRecedingHorizonLaw (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) : Prop :=
  ∀ (t : ℕ) (z : Fin n → ℝ),
    (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z) ∧
    ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z →
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z →
      u t = κ t z

/-- Helper (no book label, l21:def:ihlqr): the partial sums of the infinite-horizon cost are the
approved `lqrCost` with `Q_f = 0`. -/
lemma ihlqr_lqrCost_zero (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    lqrCost (fun _ => Q) (fun _ => R) 0 0 N x u =
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
  rw [lqrCost, Finset.range_eq_Ico, zero_mulVec, dotProduct_zero, add_zero]

/-- Helper (no book label, l21:def:ihlqr): the cost as the supremum of its partial sums. -/
lemma ihlqrCost_eq_iSup (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ihlqrCost Q R x u = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
      (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) := by
  simp only [ihlqrCost, ihlqr_lqrCost_zero]

/-- Helper (no book label, l21:def:ihlqr): the stage cost is nonnegative. -/
lemma ihlqr_stage_nonneg {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  add_nonneg (by simpa using hQ.dotProduct_mulVec_nonneg x) (lqr_res_nonneg hR u)

/-- Helper (no book label, l21:def:ihlqr): the partial sums are monotone. -/
lemma ihlqr_partial_mono {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    Monotone (fun N => ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) :=
  monotone_nat_of_le_succ fun N => by
    simp only [Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg hQ hR (x N) (u N)]

/-- Helper (no book label, l21:def:ihlqr): the supremum in `EReal` of a monotone real sequence
with a finite limit is that limit. -/
lemma ereal_iSup_eq_of_tendsto {s : ℕ → ℝ} (hs : Monotone s) {L : ℝ}
    (h : Tendsto s atTop (𝓝 L)) : ⨆ N, (s N : EReal) = L :=
  tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hab => EReal.coe_le_coe_iff.2 (hs hab))
    ((continuous_coe_real_ereal.tendsto L).comp h)

/-- Helper (no book label, l21:def:ihlqr): the supremum of a real sequence tending to `∞` is
`⊤`. -/
lemma ereal_iSup_eq_top {s : ℕ → ℝ} (h : Tendsto s atTop atTop) : ⨆ N, (s N : EReal) = ⊤ := by
  rw [iSup_eq_top]
  intro b hb
  induction b using EReal.rec with
  | bot => exact ⟨0, EReal.bot_lt_coe _⟩
  | coe r =>
    obtain ⟨N, hN⟩ := (h.eventually_gt_atTop r).exists
    exact ⟨N, EReal.coe_lt_coe_iff.2 hN⟩
  | top => exact absurd hb (lt_irrefl _)

/-- Helper (no book label, l21:def:ihlqr): a cost whose partial sums tend to `L` equals `L`. -/
lemma ihlqrCost_eq_of_tendsto {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {L : ℝ}
    (h : Tendsto (fun N => ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)))
      atTop (𝓝 L)) : ihlqrCost Q R x u = L := by
  rw [ihlqrCost_eq_iSup]; exact ereal_iSup_eq_of_tendsto (ihlqr_partial_mono hQ hR x u) h

/-- Helper (no book label, l21:def:ihlqr): each partial sum is below the cost. -/
lemma partial_le_ihlqrCost (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ) :
    (((∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal) ≤
      ihlqrCost Q R x u := by
  rw [ihlqrCost_eq_iSup]
  exact le_iSup (fun N : ℕ => (((∑ t ∈ Finset.range N,
    (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) N

/-- Helper (no book label, l21:def:value): the value is below the cost of every trajectory. -/
lemma ihlqrValue_le_cost (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (x : ℕ → Fin n → ℝ)
    (u : ℕ → Fin m → ℝ) (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    ihlqrValue A B Q R (x 0) ≤ ihlqrCost Q R x u :=
  sInf_le ⟨x, u, rfl, hx, rfl⟩

/-- Helper (no book label, l21:def:value): a lower bound of every trajectory's cost bounds the
value. -/
lemma le_ihlqrValue (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) (c : EReal)
    (h : ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) → c ≤ ihlqrCost Q R x u) :
    c ≤ ihlqrValue A B Q R z := by
  refine le_sInf ?_
  rintro _ ⟨x, u, hx0, hx, rfl⟩
  exact h x u hx0 hx

/-- Helper (no book label): `aₖᵀDbₖ → 0` when `aₖ, bₖ → 0`. -/
lemma tendsto_bilin_zero {α : Type*} {l : Filter α} {a b : α → Fin n → ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (D : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun k => a k ⬝ᵥ (D *ᵥ b k)) l (𝓝 0) := by
  have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) => q.1 ⬝ᵥ (D *ᵥ q.2)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have h := (hc.tendsto (0, 0)).comp (ha.prodMk_nhds hb)
  simp only [Function.comp_def, zero_dotProduct] at h
  exact h

/-- Helper (no book label, l21:pro:feedbackcost): a nilpotent matrix is Schur. -/
lemma isSchur_of_isNilpotent {M : Matrix (Fin n) (Fin n) ℝ} (h : IsNilpotent M) : IsSchur M := by
  rw [← tendsto_of_rec_iff_isSchur]
  intro e he
  obtain ⟨k, hk⟩ := h
  refine tendsto_atTop_of_eventually_const (i₀ := k) fun j hj => ?_
  rw [eq_pow_mulVec_of_rec he j, ← Nat.add_sub_cancel' hj, pow_add, hk, Matrix.zero_mul,
    zero_mulVec]

/-- Helper (no book label, l21:pro:feedbackcost): a stabilizable pair has a Schur closed loop. -/
lemma exists_isSchur_of_isStabilizableDT {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hAB : IsStabilizableDT A B) :
    ∃ K : Matrix (Fin m) (Fin n) ℝ, IsSchur (A + B * K) := by
  by_cases hr : (ctrbMatrix A B).rank = n
  · obtain ⟨K, hK⟩ := (deadbeat A B).2 hr
    exact ⟨K, isSchur_of_isNilpotent hK⟩
  · obtain ⟨P, hP⟩ := exists_isCtrbBasis A B
    exact ((dt_placement A B).2 hr P hP).2.2 (hAB P hP)

/-- Helper (no book label, l21:pro:feedbackcost): for `M` Schur, `D = MᵀDM` forces `D = 0`. -/
lemma eq_zero_of_stein_homog {M D : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchur M)
    (hD : D = Mᵀ * D * M) : D = 0 := by
  have hk : ∀ k : ℕ, D = (Mᵀ) ^ k * D * M ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc D = (Mᵀ) ^ k * D * M ^ k := ih
        _ = (Mᵀ) ^ k * (Mᵀ * D * M) * M ^ k := by rw [← hD]
        _ = (Mᵀ) ^ (k + 1) * D * M ^ (k + 1) := by
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
  have hv := (isSchur_iff_tendsto_pow_mulVec M).1 hM
  ext i j
  have he : ∀ k : ℕ, D i j = (M ^ k *ᵥ Pi.single i 1) ⬝ᵥ (D *ᵥ (M ^ k *ᵥ Pi.single j 1)) := by
    intro k
    rw [lqr_bil, transpose_pow, ← hk k]
    simp [mulVec, dotProduct, Pi.single_apply]
  have hlim := tendsto_bilin_zero (hv (Pi.single i 1)) (hv (Pi.single j 1)) D
  simp only [← he] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Helper (no book label, l21:pro:feedbackcost): for `M` Schur and `W ≥ 0` the Stein equation
`P = MᵀPM + W` has a symmetric solution. -/
lemma exists_stein_solution {M W : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchur M)
    (hW : W.PosSemidef) : ∃ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P ∧ P = Mᵀ * P * M + W := by
  have h34 := (tfae_isAsymptoticallyStableDT_linear M).1.out 3 4
  obtain ⟨P1, ⟨hs1, he1⟩, -⟩ := h34.1 hM (1 + W) (PosDef.one.add_posSemidef hW)
  obtain ⟨P2, ⟨hs2, he2⟩, -⟩ := h34.1 hM 1 PosDef.one
  refine ⟨P1 - P2, by rw [transpose_sub, hs1, hs2], ?_⟩
  have h : Mᵀ * (P1 - P2) * M - (P1 - P2) = -W := by
    have : Mᵀ * (P1 - P2) * M - (P1 - P2) = (Mᵀ * P1 * M - P1) - (Mᵀ * P2 * M - P2) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [this, he1, he2]; abel
  rw [eq_comm, ← sub_eq_zero,
    show Mᵀ * (P1 - P2) * M + W - (P1 - P2) = (Mᵀ * (P1 - P2) * M - (P1 - P2)) + W by abel, h,
    neg_add_cancel]

/-- Helper (no book label, l21:pro:feedbackcost): along `x(t + 1) = Mx(t)`, a solution of
`P = MᵀPM + W` telescopes: `∑_{t<N} x(t)ᵀWx(t) = x(0)ᵀPx(0) - x(N)ᵀPx(N)`. -/
lemma stein_telescope {M P W : Matrix (Fin n) (Fin n) ℝ} (hP : P = Mᵀ * P * M + W)
    (x : ℕ → Fin n → ℝ) (hx : ∀ t, x (t + 1) = M *ᵥ x t) (N : ℕ) :
    ∑ t ∈ Finset.range N, x t ⬝ᵥ (W *ᵥ x t) = x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hx N]
    have h1 : x N ⬝ᵥ (P *ᵥ x N) = (M *ᵥ x N) ⬝ᵥ (P *ᵥ (M *ᵥ x N)) + x N ⬝ᵥ (W *ᵥ x N) := by
      conv_lhs => rw [hP]
      rw [add_mulVec, dotProduct_add, lqr_bil]
    linarith

/-- Helper (no book label, l21:pro:feedbackcost): the closed-loop stage cost is the quadratic form
of `Q + KᵀRK`. -/
lemma feedback_stage (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((Q + Kᵀ * R * K) *ᵥ x) := by
  rw [add_mulVec, dotProduct_add, lqr_bil]

/-- Helper (no book label, l21:pro:feedbackcost): with `A + BK` Schur and `P_K` solving the Stein
equation, the partial costs of `u = Kx` tend to `x(0)ᵀP_K x(0)`. -/
lemma feedback_partial_tendsto {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : IsSchur (A + B * K)) {PK : Matrix (Fin n) (Fin n) ℝ}
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) (x : ℕ → Fin n → ℝ)
    (hx : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t) :
    Tendsto (fun N => ∑ t ∈ Finset.range N,
      (x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t)))) atTop
      (𝓝 (x 0 ⬝ᵥ (PK *ᵥ x 0))) := by
  rw [add_assoc] at hPK
  have hx0 : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hK x hx
  have h := (tendsto_bilin_zero hx0 hx0 PK).const_sub (x 0 ⬝ᵥ (PK *ᵥ x 0))
  rw [sub_zero] at h
  refine h.congr fun N => ?_
  rw [← stein_telescope hPK x hx N]
  exact Finset.sum_congr rfl fun t _ => (feedback_stage Q R K (x t)).symm

/-- Helper (no book label, l21:pro:feedbackcost): the content of l21:pro:feedbackcost, ahead of
l21:pro:controllable, which uses it. -/
lemma feedbackcost_aux (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) ∧
    PK.PosSemidef ∧
    (∀ (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal)) := by
  set M := A + B * K with hM
  have hQs : Qᵀ = Q := lqr_transpose_of_psd _hQ
  have hRs : Rᵀ = R := lqr_transpose_of_psd _hR.posSemidef
  have huniq : ∀ P : Matrix (Fin n) (Fin n) ℝ,
      P = Mᵀ * P * M + Q + Kᵀ * R * K → P = PK := by
    intro P hP
    have hD : P - PK = Mᵀ * (P - PK) * M := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      nth_rewrite 1 [hP]; nth_rewrite 1 [hPK]; abel
    exact sub_eq_zero.mp (eq_zero_of_stein_homog hK hD)
  have hsymm : PKᵀ = PK := by
    refine huniq _ ?_
    conv_lhs => rw [hPK]
    simp only [transpose_add, transpose_mul, transpose_transpose, hQs, hRs, Matrix.mul_assoc]
  refine ⟨⟨PK, hPK, huniq⟩, ?_, fun x₀ x hx0 hx => ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hsymm]) fun z => ?_
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => M *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = M *ᵥ x t := fun t => hx t (Nat.zero_le t)
    have h := feedback_partial_tendsto hK hPK x hx'
    rw [hx0] at h
    simp only [star_trivial]
    exact ge_of_tendsto' h fun N => Finset.sum_nonneg fun t _ =>
      ihlqr_stage_nonneg _hQ _hR _ _
  · rw [← hx0]
    exact ihlqrCost_eq_of_tendsto _hQ _hR x _ (feedback_partial_tendsto hK hPK x hx)

/-- Helper (no book label, l21:lem:square): along any trajectory, a DARE solution telescopes:
`∑_{t<N} (xᵀQx + uᵀRu) = x(0)ᵀPx(0) - x(N)ᵀPx(N) + ∑_{t<N} (u - Kx)ᵀS(u - Kx)`. -/
lemma dare_telescope {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : IsDARESolution A B Q R P) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) (N : ℕ) :
    ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) +
        ∑ t ∈ Finset.range N, (u t - lqrGain A B R P *ᵥ x t) ⬝ᵥ
          ((R + Bᵀ * P * B) *ᵥ (u t - lqrGain A B R P *ᵥ x t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e := lqr_step_identity A B Q R P (lqr_transpose_of_psd hR.posSemidef) hP.1
      (isUnit_iff_ne_zero.mpr hP.2.1.det_pos.ne') (x N) (u N)
    rw [← hP.2.2, ← hx N] at e
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    linarith

/-- Helper (no book label, l21:thm:dare): at constant data the backward Riccati sequence is the
iterated Riccati step, `P_t = riccatiStep^{N-t}(Q_f)`. -/
lemma riccatiSeq_const_eq_iterate (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) :
    ∀ k t, t + k = N →
      riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N t =
        (riccatiStep A B Q R)^[k] Qf := by
  intro k
  induction k with
  | zero => intro t ht; obtain rfl : t = N := by omega
            rw [riccatiSeq_self]; rfl
  | succ k ih =>
    intro t ht
    rw [riccatiSeq_of_lt _ _ _ _ _ _ (by omega : t < N), ih (t + 1) (by omega),
      Function.iterate_succ_apply']

/-- Helper (no book label, l21:thm:dare): the Riccati iterates from `Q_f ≥ 0` are positive
semidefinite. -/
lemma iterate_riccatiStep_posSemidef {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hQf : Qf.PosSemidef) (N : ℕ) :
    ((riccatiStep A B Q R)^[N] Qf).PosSemidef := by
  rw [← riccatiSeq_const_eq_iterate A B Q Qf R N N 0 (by omega)]
  exact riccatiSeq_posSemidef (A := fun _ => A) (B := fun _ => B) (fun _ => hQ) (fun _ => hR) hQf
    0 (Nat.zero_le N)

/-- Helper (no book label, l21:thm:dare): `x(0)ᵀP^{(N)}_{Q_f}x(0) ≤ ∑_{t<N} (xᵀQx + uᵀRu) +
x(N)ᵀQ_f x(N)` along every trajectory (the minimum `N`-step cost), with equality for some
trajectory from every `z`. -/
lemma iterate_quad_le {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hQf : Qf.PosSemidef) (N : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) :
    x 0 ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ x 0) ≤
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
        x N ⬝ᵥ (Qf *ᵥ x N) := by
  have h := lqrCost_eq_riccati (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
    (R := fun _ => R) (fun _ => hQ) (fun _ => hR) hQf (Nat.zero_le N) x u (fun j _ _ => hx j)
  rw [riccatiSeq_const_eq_iterate A B Q Qf R N N 0 (by omega)] at h
  have hs := Finset.sum_nonneg (s := Finset.Ico 0 N) (fun j hj =>
    lqr_res_nonneg (riccatiSeq_gain_posDef (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
      (fun _ => hQ) (fun _ => hR) hQf (Finset.mem_Ico.mp hj).2)
      (u j - lqrGain A B R (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
        (j + 1)) *ᵥ x j))
  have hc : lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x u =
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) + x N ⬝ᵥ (Qf *ᵥ x N) := by
    rw [lqrCost, Finset.range_eq_Ico]
  rw [← hc, h]
  linarith

/-- Helper (no book label, l21:thm:dare): the minimum `N`-step cost is attained. -/
lemma iterate_quad_attained {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q Qf : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hQf : Qf.PosSemidef) (N : ℕ) (z : Fin n → ℝ) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) +
        x N ⬝ᵥ (Qf *ᵥ x N) = z ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ z) := by
  set Ps := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N
  obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj (fun _ => A) (fun _ => B)
    (fun j => lqrGain A B R (Ps (j + 1))) 0 z
  refine ⟨x, fun t => lqrGain A B R (Ps (t + 1)) *ᵥ x t, hx0, fun t => hx t (Nat.zero_le t), ?_⟩
  have h := lqrCost_eq_riccati (A := fun _ => A) (B := fun _ => B) (Q := fun _ => Q)
    (R := fun _ => R) (fun _ => hQ) (fun _ => hR) hQf (Nat.zero_le N) x
    (fun t => lqrGain A B R (Ps (t + 1)) *ᵥ x t) (fun j _ _ => hx j (Nat.zero_le j))
  rw [riccatiSeq_const_eq_iterate A B Q Qf R N N 0 (by omega), hx0] at h
  have hc : lqrCost (fun _ => Q) (fun _ => R) Qf 0 N x
      (fun t => lqrGain A B R (Ps (t + 1)) *ᵥ x t) =
      (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + (lqrGain A B R (Ps (t + 1)) *ᵥ x t) ⬝ᵥ
        (R *ᵥ (lqrGain A B R (Ps (t + 1)) *ᵥ x t)))) + x N ⬝ᵥ (Qf *ᵥ x N) := by
    rw [lqrCost, Finset.range_eq_Ico]
  rw [← hc, h]
  simp [Ps]

/-- Helper (no book label, l21:thm:dare): the standard basis vector `e_i`. -/
lemma single_quad (X : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n) :
    Pi.single a (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single b 1) = X a b := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- Helper (no book label, l21:thm:dare): polarization, the entries of a symmetric matrix from its
quadratic form. -/
lemma polar_entry (X : Matrix (Fin n) (Fin n) ℝ) (hX : Xᵀ = X) (i j : Fin n) :
    X i j = ((Pi.single i 1 + Pi.single j 1) ⬝ᵥ (X *ᵥ (Pi.single i 1 + Pi.single j 1)) -
      Pi.single i 1 ⬝ᵥ (X *ᵥ Pi.single i 1) - Pi.single j 1 ⬝ᵥ (X *ᵥ Pi.single j 1)) / 2 := by
  have hji : X j i = X i j := by simpa using congrFun (congrFun hX i) j
  rw [add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, single_quad, single_quad,
    single_quad, single_quad, hji]
  ring

/-- Helper (no book label, l21:thm:dare): symmetric matrices with the same quadratic form are
equal. -/
lemma eq_of_quad_eq {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X) (hY : Yᵀ = Y)
    (h : ∀ z, z ⬝ᵥ (X *ᵥ z) = z ⬝ᵥ (Y *ᵥ z)) : X = Y := by
  ext i j; rw [polar_entry X hX, polar_entry Y hY, h, h, h]

/-- Helper (no book label, l21:thm:dare): symmetric matrices whose quadratic forms converge
converge. -/
lemma exists_tendsto_of_quad {X : ℕ → Matrix (Fin n) (Fin n) ℝ} (hs : ∀ N, (X N)ᵀ = X N)
    (h : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (X N *ᵥ z)) atTop (𝓝 c)) :
    ∃ P, Tendsto X atTop (𝓝 P) := by
  choose c hc using h
  refine ⟨fun i j => (c (Pi.single i 1 + Pi.single j 1) - c (Pi.single i 1) -
    c (Pi.single j 1)) / 2, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_⟩
  refine (((hc _).sub (hc _)).sub (hc _)).div_const 2 |>.congr fun N => ?_
  exact (polar_entry (X N) (hs N) i j).symm

/-- Helper (no book label, l21:thm:dare): the quadratic form is continuous in the matrix. -/
lemma tendsto_quad {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : Tendsto X atTop (𝓝 P)) (z : Fin n → ℝ) :
    Tendsto (fun N => z ⬝ᵥ (X N *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z))) := by
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => z ⬝ᵥ (M *ᵥ z)) := by fun_prop
  exact (hc.tendsto P).comp h

/-- Helper (no book label, l21:thm:dare): symmetric matrices whose quadratic forms converge to
those of a symmetric `P` converge to `P`. -/
lemma tendsto_of_quad_tendsto {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ N, (X N)ᵀ = X N) (hP : Pᵀ = P)
    (h : ∀ z, Tendsto (fun N => z ⬝ᵥ (X N *ᵥ z)) atTop (𝓝 (z ⬝ᵥ (P *ᵥ z)))) :
    Tendsto X atTop (𝓝 P) := by
  obtain ⟨P', hP'⟩ := exists_tendsto_of_quad hs fun z => ⟨_, h z⟩
  have hsym : P'ᵀ = P' := by
    have h1 : Tendsto (fun N => (X N)ᵀ) atTop (𝓝 P'ᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P').comp hP'
    simp only [hs] at h1
    exact tendsto_nhds_unique h1 hP'
  have : P' = P := eq_of_quad_eq hsym hP fun z => tendsto_nhds_unique (tendsto_quad hP' z) (h z)
  rwa [this] at hP'

/-- Helper (no book label, l21:thm:dare): the Riccati step is continuous where `R + BᵀPB` is
invertible. -/
lemma riccatiStep_continuousAt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hS : (R + Bᵀ * P * B).det ≠ 0) : ContinuousAt (riccatiStep A B Q R) P := by
  have h2 : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => R + Bᵀ * X * B) :=
    continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hinv : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => (R + Bᵀ * X * B)⁻¹) P :=
    (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hS)).comp
      h2.continuousAt
  have hF : Continuous (fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ =>
      Q + Aᵀ * q.1 * A - Aᵀ * q.1 * B * q.2 * Bᵀ * q.1 * A) :=
    (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)).sub ((((((continuous_const.matrix_mul continuous_fst).matrix_mul
        continuous_const).matrix_mul continuous_snd).matrix_mul continuous_const).matrix_mul
          continuous_fst).matrix_mul continuous_const)
  have h := hF.continuousAt.comp (x := P) (continuousAt_id.prodMk hinv)
  exact h

/-- Helper (no book label, l21:thm:dare): a symmetric matrix with nonnegative quadratic form is
positive semidefinite. -/
lemma psd_of_quad {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = X)
    (h : ∀ z, 0 ≤ z ⬝ᵥ (X *ᵥ z)) : X.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hX]) fun z => by simpa using h z

/-- Helper (no book label): `zᵀXz ≥ 0` for `X ≥ 0`. -/
lemma quad_nonneg {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) (z : Fin n → ℝ) :
    0 ≤ z ⬝ᵥ (X *ᵥ z) := by
  simpa using hX.dotProduct_mulVec_nonneg z

/-- Helper (no book label, l21:thm:stability): a matrix with `n` columns and a nonzero kernel
vector has rank `< n`. -/
lemma rank_lt_of_mulVec_eq_zero {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (M : Matrix ι (Fin n) K) {v : Fin n → K} (hv : v ≠ 0) (hMv : M *ᵥ v = 0) : M.rank < n := by
  have := Fintype.ofFinite ι
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hb
    exact hv ((LinearMap.ker_eq_bot'.1 hb) v (by simpa using hMv))
  have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 => hk (Submodule.finrank_eq_zero.1 h0)
  rw [Module.finrank_fin_fun] at h
  rw [Matrix.rank]
  omega

/-- Helper (no book label, l21:thm:stability): `Q + KᵀRK + (A + BK)ᵀP(A + BK) = P` for a DARE
solution `P` (the Joseph form), `K = lqrGain A B R P`. -/
lemma dare_joseph {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsDARESolution A B Q R P) :
    P = (A + B * lqrGain A B R P)ᵀ * P * (A + B * lqrGain A B R P) + Q +
      (lqrGain A B R P)ᵀ * R * lqrGain A B R P := by
  have h := (riccatiStep_eq_gain A B Q R P (isUnit_iff_ne_zero.mpr hP.2.1.det_pos.ne')).2.2
  rw [← hP.2.2] at h
  exact h.trans (by abel)

/-- Helper (no book label, l21:thm:stability): for a DARE solution `P ≥ 0` with `Q = CᵀC` and
`(A, C)` detectable, the closed loop `A + BK` is Schur. -/
lemma isSchur_of_dare_detectable {p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {C : Matrix (Fin p) (Fin n) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (hQC : Q = Cᵀ * C) (hAC : IsDetectableDT A C) (hP : IsDARESolution A B Q R P)
    (hPn : ∀ v, 0 ≤ v ⬝ᵥ (P *ᵥ v)) : IsSchur (A + B * lqrGain A B R P) := by
  intro μ hμ
  by_contra hlt
  push Not at hlt
  set K := lqrGain A B R P with hK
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
  have hJ : P = Fᵀ * P * F + Q + Kᵀ * R * K := dare_joseph hP
  have hq : ∀ v, v ⬝ᵥ (P *ᵥ v) = (F *ᵥ v) ⬝ᵥ (P *ᵥ (F *ᵥ v)) + (C *ᵥ v) ⬝ᵥ (C *ᵥ v) +
      (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) := by
    intro v
    conv_lhs => rw [hJ]
    rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, hQC, obsg_quad_gram, ← lqr_bil,
      ← lqr_bil]
  have hPs : Pᵀ = P := hP.1
  have hsym := obsg_dot_symm P hPs a b
  have hqa := hq a
  have hqb := hq b
  rw [hFa] at hqa
  rw [hFb] at hqb
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hqa hqb
  rw [obsg_dot_symm P hPs b a] at hqa hqb
  have hn : 1 ≤ μ.re * μ.re + μ.im * μ.im := by
    have h1 : 1 ≤ ‖μ‖ ^ 2 := by nlinarith [norm_nonneg μ]
    rwa [Complex.sq_norm, Complex.normSq_apply] at h1
  have hca := dotProduct_self_nonneg' (C *ᵥ a)
  have hcb := dotProduct_self_nonneg' (C *ᵥ b)
  have hka := lqr_res_nonneg hR (K *ᵥ a)
  have hkb := lqr_res_nonneg hR (K *ᵥ b)
  have hpa := hPn a
  have hpb := hPn b
  have hprod : 0 ≤ (μ.re * μ.re + μ.im * μ.im - 1) * (a ⬝ᵥ (P *ᵥ a) + b ⬝ᵥ (P *ᵥ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have hsum : (C *ᵥ a) ⬝ᵥ (C *ᵥ a) + (K *ᵥ a) ⬝ᵥ (R *ᵥ (K *ᵥ a)) +
      ((C *ᵥ b) ⬝ᵥ (C *ᵥ b) + (K *ᵥ b) ⬝ᵥ (R *ᵥ (K *ᵥ b))) ≤ 0 := by nlinarith
  have hCa : C *ᵥ a = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hCb : C *ᵥ b = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hKa : K *ᵥ a = 0 := (lqr_res_eq_zero hR _).1 (by linarith)
  have hKb : K *ᵥ b = 0 := (lqr_res_eq_zero hR _).1 (by linarith)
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
  have hker : (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)) *ᵥ η = 0 := by
    rw [fromRows_mulVec, sub_mulVec, hAη, hCη, smul_mulVec, one_mulVec, sub_self]
    ext i; cases i <;> rfl
  have hrank := (dt_pbh A B C).2.1 hAC μ hlt
  exact absurd hrank (rank_lt_of_mulVec_eq_zero _ hη0 hker).ne

/-- Helper (no book label, l21:thm:stability): a Schur matrix gives an exponentially stable
`x(t + 1) = Mx(t)`. -/
lemma isExponentiallyStableDT_of_isSchur {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSchur M) :
    IsExponentiallyStableDT (fun y => M *ᵥ y) Set.univ := by
  have h23 := (tfae_isAsymptoticallyStableDT_linear M).1.out 2 3
  obtain ⟨K, ρ, hK, hρ0, hρ1, hb⟩ := (tfae_isAsymptoticallyStableDT_linear M).2 (h23.2 hM)
  refine ⟨K, -Real.log ρ, 1, hK, by linarith [Real.log_neg hρ0 hρ1], one_pos, fun x₀ _ t =>
    ⟨Set.mem_univ _, ?_⟩⟩
  rw [iterate_mulVec_eq_pow_mulVec]
  have he : Real.exp (-(-Real.log ρ) * t) = ρ ^ t := by
    rw [neg_neg, mul_comm, ← Real.log_pow, Real.exp_log (pow_pos hρ0 t)]
  rw [he]
  exact (sqrt_mulVec_le_matNorm2 _ _).trans
    (mul_le_mul_of_nonneg_right (hb t) (Real.sqrt_nonneg _))

/-- Helper (no book label, l21:thm:stability): along any trajectory, a DARE solution `P'`
satisfies `x(0)ᵀP'x(0) - x(N)ᵀP'x(N) ≤ ∑_{t<N} (xᵀQx + uᵀRu)`. -/
lemma dare_quad_sub_le {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : IsDARESolution A B Q R P) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) (N : ℕ) :
    x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) ≤
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
  rw [dare_telescope hR hP x u hx N]
  linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.range N) => lqr_res_nonneg hP.2.1
    (u t - lqrGain A B R P *ᵥ x t)]

/-- Helper (no book label, l21:thm:stability): along its own closed loop, a DARE solution
telescopes exactly: `∑_{t<N} (xᵀQx + (Kx)ᵀR(Kx)) = x(0)ᵀPx(0) - x(N)ᵀPx(N)`. -/
lemma dare_loop_partial {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) (hP : IsDARESolution A B Q R P) (x : ℕ → Fin n → ℝ)
    (hx : ∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) (N : ℕ) :
    ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
      (lqrGain A B R P *ᵥ x t) ⬝ᵥ (R *ᵥ (lqrGain A B R P *ᵥ x t))) =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x N ⬝ᵥ (P *ᵥ x N) := by
  rw [dare_telescope hR hP x _ (fun t => by rw [hx, add_mulVec, mulVec_mulVec]) N]
  simp

/-- Helper (no book label, l21:pro:necessary): a matrix with `n` columns of rank `< n` has a
nonzero kernel vector. -/
lemma exists_mulVec_eq_zero_of_rank_lt {K : Type*} [Field K] {ι : Type*} [Finite ι]
    (M : Matrix ι (Fin n) K) (h : M.rank < n) : ∃ v : Fin n → K, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have := Fintype.ofFinite ι
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h2
  rw [Matrix.rank] at h
  have hne : LinearMap.ker M.mulVecLin ≠ ⊥ := fun hb => by
    rw [hb, finrank_bot] at h2; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv0, by simpa using hv⟩

/-- Helper (no book label, l21:pro:necessary): a pair with a Schur closed loop is stabilizable. -/
lemma isStabilizableDT_of_isSchur {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} (hK : IsSchur (A + B * K)) : IsStabilizableDT A B := by
  rw [(dt_pbh A B (0 : Matrix (Fin 1) (Fin n) ℝ)).1]
  intro μ hμ
  by_contra hne
  set M := fromCols (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ B) with hM
  have hlt : Mᵀ.rank < n := by
    rw [rank_transpose]
    exact lt_of_le_of_ne (by simpa using rank_le_card_height M) hne
  obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_of_rank_lt _ hlt
  rw [mulVec_transpose, hM, vecMul_fromCols] at hw
  have h1 : w ᵥ* (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) = 0 := funext fun i => by
    simpa using congrFun hw (Sum.inl i)
  have h2 : w ᵥ* toℂ B = 0 := funext fun i => by simpa using congrFun hw (Sum.inr i)
  have hA : w ᵥ* toℂ A = μ • w := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at h1
    exact h1.symm
  have hcl : toℂ (A + B * K) = toℂ A + toℂ B * toℂ K := by
    rw [← toℂ_mul]; ext i j; simp [toℂ]
  have hev : w ᵥ* toℂ (A + B * K) = μ • w := by
    rw [hcl, vecMul_add, ← vecMul_vecMul, h2, zero_vecMul, add_zero, hA]
  exact absurd (hK μ (mem_spectrum_of_left_eigvec hw0 hev)) (not_lt.2 hμ)

/-- Helper (no book label, l21:thm:dare, l21:pro:necessary): if the quadratic forms of the
Riccati iterates `P^{(N)}` are bounded, the iterates converge to a positive semidefinite solution
of the DARE. -/
lemma riccati_iterates_limit {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosDef) (hb : ∀ z, ∃ c, ∀ N, z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) ≤ c) :
    ∃ P, Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P := by
  set Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0 with hPit
  have hPit_psd : ∀ N, (Pit N).PosSemidef := fun N =>
    iterate_riccatiStep_posSemidef hQ hR PosSemidef.zero N
  have hPit_symm : ∀ N, (Pit N)ᵀ = Pit N := fun N => lqr_transpose_of_psd (hPit_psd N)
  have hmono : ∀ z N, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (Pit (N + 1) *ᵥ z) := by
    intro z N
    obtain ⟨x, u, hx0, hx, he⟩ :=
      iterate_quad_attained (A := A) (B := B) hQ hR PosSemidef.zero (N + 1) z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at he
    have h1 := iterate_quad_le (Qf := 0) hQ hR PosSemidef.zero N x u hx
    simp only [zero_mulVec, dotProduct_zero, add_zero, hx0] at h1
    simp only [hPit]
    rw [← he, Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg hQ hR (x N) (u N)]
  have hconv : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (Pit N *ᵥ z)) atTop (𝓝 c) := fun z => by
    obtain ⟨c, hc⟩ := hb z
    exact ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ (hmono z))
      ⟨c, by rintro _ ⟨N, rfl⟩; exact hc N⟩⟩
  obtain ⟨P, hP⟩ := exists_tendsto_of_quad hPit_symm hconv
  have hPs : Pᵀ = P := by
    have h1 : Tendsto (fun N => (Pit N)ᵀ) atTop (𝓝 Pᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P).comp hP
    simp only [hPit_symm] at h1
    exact tendsto_nhds_unique h1 hP
  have hPpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    ge_of_tendsto' (tendsto_quad hP z) fun N => quad_nonneg (hPit_psd N) z
  have hS : (R + Bᵀ * P * B).PosDef := hR.add_posSemidef (lqr_psd_conj hPpsd B)
  refine ⟨P, hP, hPpsd, hPs, hS, ?_⟩
  have h1 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 (riccatiStep A B Q R P)) :=
    (riccatiStep_continuousAt A B Q R P hS.det_pos.ne').tendsto.comp hP
  have h2 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 P) := by
    refine (hP.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp only [Function.comp_apply, hPit, Function.iterate_succ_apply']
  exact tendsto_nhds_unique h2 h1

/-- Helper (no book label, l21:pro:bellman): adding a real constant is an order automorphism of
`EReal`. -/
lemma exists_ereal_addIso (a : ℝ) : ∃ e : EReal ≃o EReal, ∀ x, e x = (a : EReal) + x := by
  have hl : ∀ (b : ℝ) (x : EReal), ((-b : ℝ) : EReal) + ((b : EReal) + x) = x := fun b x => by
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  let f : EReal ≃ EReal :=
    { toFun := fun x => (a : EReal) + x
      invFun := fun x => ((-a : ℝ) : EReal) + x
      left_inv := fun x => hl a x
      right_inv := fun x => by simpa using hl (-a) x }
  exact ⟨f.toOrderIso (fun x y h =>
    show (a : EReal) + x ≤ (a : EReal) + y from add_le_add (le_refl _) h) (fun x y h =>
    show ((-a : ℝ) : EReal) + x ≤ ((-a : ℝ) : EReal) + y from add_le_add (le_refl _) h),
    fun x => rfl⟩

/-- Helper (no book label, l21:pro:bellman): `a + inf f = inf (a + f)` in `EReal`, `a` real. -/
lemma ereal_coe_add_iInf (a : ℝ) {ι : Sort*} (f : ι → EReal) :
    (a : EReal) + ⨅ i, f i = ⨅ i, ((a : EReal) + f i) := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  simpa [he] using e.map_iInf f

/-- Helper (no book label, l21:pro:bellman): `a + sup f = sup (a + f)` in `EReal`, `a` real. -/
lemma ereal_coe_add_iSup (a : ℝ) {ι : Sort*} (f : ι → EReal) :
    (a : EReal) + ⨆ i, f i = ⨆ i, ((a : EReal) + f i) := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  simpa [he] using e.map_iSup f

/-- Helper (no book label, l21:pro:bellman): `a + inf S = inf (a + S)` in `EReal`, `a` real. -/
lemma ereal_coe_add_sInf (a : ℝ) (S : Set EReal) :
    (a : EReal) + sInf S = sInf ((fun x => (a : EReal) + x) '' S) := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  have := e.map_sInf S
  simp only [he] at this
  rw [this, sInf_image]

/-- Helper (no book label, l21:pro:bellman): adding a real constant is injective on `EReal`. -/
lemma ereal_coe_add_inj (a : ℝ) {x y : EReal} (h : (a : EReal) + x = (a : EReal) + y) : x = y := by
  obtain ⟨e, he⟩ := exists_ereal_addIso a
  exact e.injective (by rw [he, he, h])

/-- Helper (no book label, l21:pro:bellman): the cost splits into the first stage and the cost of
the shifted trajectory. -/
lemma ihlqrCost_succ {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    ihlqrCost Q R x u = (((x 0 ⬝ᵥ (Q *ᵥ x 0) + u 0 ⬝ᵥ (R *ᵥ u 0)) : ℝ) : EReal) +
      ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) := by
  rw [ihlqrCost_eq_iSup, ihlqrCost_eq_iSup, ereal_coe_add_iSup]
  set s : ℕ → ℝ := fun N => ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))
  have hs : ∀ N, s (N + 1) = (x 0 ⬝ᵥ (Q *ᵥ x 0) + u 0 ⬝ᵥ (R *ᵥ u 0)) +
      ∑ t ∈ Finset.range N, (x (t + 1) ⬝ᵥ (Q *ᵥ x (t + 1)) + u (t + 1) ⬝ᵥ (R *ᵥ u (t + 1))) :=
    fun N => by simp only [s, Finset.sum_range_succ']; ring
  simp only [← EReal.coe_add, ← hs]
  refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => le_iSup (fun N => (s N : EReal)) _)
  rcases N with _ | N
  · refine le_trans ?_ (le_iSup _ 0)
    exact EReal.coe_le_coe_iff.2 (ihlqr_partial_mono hQ hR x u (Nat.zero_le 1))
  · exact le_iSup (fun N => (s (N + 1) : EReal)) N

/-- Helper (no book label, l21:pro:bellman): prepending one step `(z, w)` to a trajectory from
`Az + Bw`. -/
lemma traj_cons (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (z : Fin n → ℝ)
    (w : Fin m → ℝ) (y : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) (hy0 : y 0 = A *ᵥ z + B *ᵥ w)
    (hy : ∀ t, y (t + 1) = A *ᵥ y t + B *ᵥ v t) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧ u 0 = w ∧
      (fun t => x (t + 1)) = y ∧ (fun t => u (t + 1)) = v ∧
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t := by
  refine ⟨fun t => Nat.casesOn t z y, fun t => Nat.casesOn t w v, rfl, rfl, rfl, rfl,
    fun t => ?_⟩
  rcases t with _ | t
  · exact hy0
  · exact hy t

/-! ### Helpers for the examples (no book label) -/

/-- Helper (no book label, l21:ex:cart): `(A, C)` is detectable iff `(Aᵀ, Cᵀ)` is stabilizable
(discrete time). -/
lemma isDetectableDT_iff_transpose {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : IsDetectableDT A C ↔ IsStabilizableDT Aᵀ Cᵀ := by
  rw [(dt_pbh A (0 : Matrix (Fin n) (Fin 1) ℝ) C).2,
      (dt_pbh Aᵀ Cᵀ (0 : Matrix (Fin 1) (Fin n) ℝ)).1]
  exact forall_congr' fun s => imp_congr_right fun _ => by rw [rank_fromRows_eq]

/-- `l21:def:ihlqr` The infinite-horizon LQR problem: for `U = (u(0), u(1), …)` with states
`x(0) = x₀, x(1), …`, the cost is `J(U) = ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))`, and
`J⋆ = inf_U J(U)`.
DECISION: `J(U)` is the `ihlqrCost` (an `EReal`); stated as: it is the supremum of the
partial sums, equals the sum of the series when that converges and `⊤` when it diverges;
`J⋆` is the `ihlqrValue … x₀`, the infimum over trajectories from `x₀`. "Find an input
that minimizes" names the problem; existence is l21:thm:dare. -/
theorem ihlqr_problem_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (x₀ : Fin n → ℝ) :
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ihlqrCost Q R x u = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
        (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) →
      ihlqrCost Q R x u = (((∑' t, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)) ∧
    (∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      ¬ Summable (fun t => x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) → ihlqrCost Q R x u = ⊤) ∧
    ihlqrValue A B Q R x₀ =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ c = ihlqrCost Q R x u} := by
  refine ⟨fun x u => ihlqrCost_eq_iSup Q R x u, fun x u hs => ?_, fun x u hs => ?_, rfl⟩
  · exact ihlqrCost_eq_of_tendsto _hQ _hR x u hs.hasSum.tendsto_sum_nat
  · rw [ihlqrCost_eq_iSup]
    exact ereal_iSup_eq_top ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun t => ihlqr_stage_nonneg _hQ _hR _ _)).1 hs)

/-- `l21:pro:controllable` If `(A, B)` is controllable, then for every `x₀` some input has
`J(U) < ∞`; in fact there is a symmetric `P̄ ≥ 0`, independent of `x₀`, with `J⋆ ≤ x₀ᵀP̄x₀`.
DECISION: "controllable" is `rank 𝒞(A, B) = n`; "independent of `x₀`" is the order `∃ P̄, ∀ x₀`. -/
theorem ihlqrValue_lt_top_of_controllable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (hAB : (ctrbMatrix A B).rank = n) :
    (∀ x₀ : Fin n → ℝ, ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = x₀ ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ ihlqrCost Q R x u < ⊤) ∧
    ∃ Pbar : Matrix (Fin n) (Fin n) ℝ, Pbar.PosSemidef ∧
      ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ ≤ ((x₀ ⬝ᵥ (Pbar *ᵥ x₀) : ℝ) : EReal) := by
  obtain ⟨K, hKn⟩ := (deadbeat A B).2 hAB
  have hK := isSchur_of_isNilpotent hKn
  obtain ⟨PK, -, hPK⟩ := exists_stein_solution hK (_hQ.add (lqr_psd_conj _hR.posSemidef K))
  rw [← add_assoc] at hPK
  have hfc := feedbackcost_aux A B Q R _hQ _hR K hK PK hPK
  have htraj : ∀ x₀ : Fin n → ℝ, ∃ x : ℕ → Fin n → ℝ, x 0 = x₀ ∧
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t)) ∧
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal) := by
    intro x₀
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 x₀
    have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    refine ⟨x, hx0, fun t => by rw [hx', add_mulVec, mulVec_mulVec], hfc.2.2 x₀ x hx0 hx'⟩
  refine ⟨fun x₀ => ?_, PK, hfc.2.1, fun x₀ => ?_⟩
  · obtain ⟨x, hx0, hx, hc⟩ := htraj x₀
    exact ⟨x, _, hx0, hx, by rw [hc]; exact EReal.coe_lt_top _⟩
  · obtain ⟨x, hx0, hx, hc⟩ := htraj x₀
    rw [← hc, ← hx0]
    exact ihlqrValue_le_cost A B Q R x _ hx

/-- `l21:pro:feedbackcost` Let `A + BK` be Schur and `P_K` the unique solution of the Stein
equation `P_K = (A + BK)ᵀP_K(A + BK) + Q + KᵀRK`. Then `P_K = P_Kᵀ ≥ 0`, and `u(t) = Kx(t)` has
cost `J = x₀ᵀP_Kx₀` for every `x₀`. Consequently, if `(A, B)` is stabilizable, `J⋆ < ∞` for every
`x₀`.
DECISION: "the unique solution" is stated (a solution exists and is unique), and `P_K` is any
matrix solving the equation; the trajectory of `u = Kx` from `x₀` is `x(t + 1) = (A + BK)x(t)`;
the consequence ("if `(A, B)` is stabilizable") is the separate `feedbackcost_stabilizable`. -/
theorem ihlqrCost_stateFeedback (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (K : Matrix (Fin m) (Fin n) ℝ)
    (hK : IsSchur (A + B * K)) (PK : Matrix (Fin n) (Fin n) ℝ)
    (hPK : PK = (A + B * K)ᵀ * PK * (A + B * K) + Q + Kᵀ * R * K) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ, P = (A + B * K)ᵀ * P * (A + B * K) + Q + Kᵀ * R * K) ∧
    PK.PosSemidef ∧
    (∀ (x₀ : Fin n → ℝ) (x : ℕ → Fin n → ℝ), x 0 = x₀ →
      (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) = ((x₀ ⬝ᵥ (PK *ᵥ x₀) : ℝ) : EReal)) :=
  feedbackcost_aux A B Q R _hQ _hR K hK PK hPK

/-- `l21:pro:feedbackcost` (part: consequence) If `(A, B)` is stabilizable then `J⋆ < ∞` for every
`x₀`. -/
theorem ihlqrValue_lt_top_of_stabilizable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤ := by
  intro x₀
  obtain ⟨K, hK⟩ := exists_isSchur_of_isStabilizableDT _hAB
  obtain ⟨PK, -, hPK⟩ := exists_stein_solution hK (_hQ.add (lqr_psd_conj _hR.posSemidef K))
  rw [← add_assoc] at hPK
  obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 x₀
  have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
  have hc := (feedbackcost_aux A B Q R _hQ _hR K hK PK hPK).2.2 x₀ x hx0 hx'
  have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
    rw [hx', add_mulVec, mulVec_mulVec]
  calc ihlqrValue A B Q R x₀ ≤ ihlqrCost Q R x (fun t => K *ᵥ x t) := by
        rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ hdyn
    _ < ⊤ := by rw [hc]; exact EReal.coe_lt_top _

/-- `l21:pro:necessary` Write `Q = CᵀC` with `(A, C)` detectable. If `J⋆ < ∞` for every `x₀`, then
`(A, B)` is stabilizable.
DECISION: `C : Matrix (Fin p) (Fin n) ℝ` for some `p`; `Q ≥ 0` follows from `Q = CᵀC`, so only
`R > 0` is assumed besides. -/
theorem stabilizable_of_ihlqrValue_lt_top {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hdet : IsDetectableDT A C)
    (hfin : ∀ x₀ : Fin n → ℝ, ihlqrValue A B Q R x₀ < ⊤) :
    IsStabilizableDT A B := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hb : ∀ z, ∃ c, ∀ N, z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) ≤ c := by
    intro z
    obtain ⟨_, ⟨x, u, hx0, hx, rfl⟩, hlt⟩ := sInf_lt_iff.1 (hfin z)
    have hge : ∀ N, (((∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) :
        EReal) ≤ ihlqrCost Q R x u := partial_le_ihlqrCost Q R x u
    have hbot : ihlqrCost Q R x u ≠ ⊥ := fun h => by
      have := hge 0; rw [h] at this; simp at this
    refine ⟨(ihlqrCost Q R x u).toReal, fun N => ?_⟩
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N x u hx
    simp only [zero_mulVec, dotProduct_zero, add_zero, hx0] at h1
    have h2 := hge N
    rw [← EReal.coe_toReal hlt.ne hbot] at h2
    exact h1.trans (EReal.coe_le_coe_iff.1 h2)
  obtain ⟨P, -, hPpsd, hdare⟩ := riccati_iterates_limit hQ _hR hb
  exact isStabilizableDT_of_isSchur
    (isSchur_of_dare_detectable _hR _hQC _hdet hdare (quad_nonneg hPpsd))

/-- `l21:def:value` The value function `V(z) = inf_U ∑_{t=0}^∞ (x(t)ᵀQx(t) + u(t)ᵀRu(t))` subject
to `x(0) = z` and `x(t + 1) = Ax(t) + Bu(t)`, over all input sequences.
DECISION: `V` is the `ihlqrValue`; stated as its unfolding with the cost written out as
the supremum of its partial sums. -/
theorem ihlqrValue_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℝ) :
    ihlqrValue A B Q R z =
      sInf {c | ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z ∧
        (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        c = ⨆ N : ℕ, (((∑ t ∈ Finset.range N,
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) : ℝ) : EReal)} := by
  simp only [ihlqrValue, ihlqrCost_eq_iSup]

/-- `l21:pro:bellman` Stationary Bellman equation: for every `z`,
`V(z) = zᵀQz + inf_w (wᵀRw + V(Az + Bw))`. If `V(z) < ∞`, an input sequence from `z` is optimal
iff `u(0)` attains the infimum and the tail `(u(1), u(2), …)` is optimal from `Az + Bu(0)`.
DECISION: in `EReal`; "optimal" means the cost of the trajectory equals `V(z)`; the tail is the
shifted trajectory `(x(t + 1), u(t + 1))`. -/
theorem ihlqrValue_bellman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) :
    let V := ihlqrValue A B Q R
    (∀ z, V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
    ∀ z, V z < ⊤ → ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      (ihlqrCost Q R x u = V z ↔
        (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0) =
            ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w))) ∧
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) = V (A *ᵥ z + B *ᵥ u 0)) := by
  intro V
  have hstep : ∀ z w, V z ≤ ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) := by
    intro z w
    rw [← add_assoc, ← EReal.coe_add]
    change _ ≤ _ + ihlqrValue A B Q R (A *ᵥ z + B *ᵥ w)
    rw [ihlqrValue, ereal_coe_add_sInf]
    refine le_sInf ?_
    rintro _ ⟨_, ⟨y, v, hy0, hy, rfl⟩, rfl⟩
    obtain ⟨x, u, hx0, hu0, hxs, hus, hx⟩ := traj_cons A B z w y v hy0 hy
    calc V z ≤ ihlqrCost Q R x u := by rw [← hx0]; exact ihlqrValue_le_cost A B Q R x u hx
      _ = _ := by rw [ihlqrCost_succ _hQ _hR x u, hx0, hu0, hxs, hus]
  have hbell : ∀ z, V z = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) := by
    intro z
    refine le_antisymm ?_ ?_
    · rw [ereal_coe_add_iInf]; exact le_iInf fun w => hstep z w
    · refine le_ihlqrValue A B Q R z _ fun x u hx0 hx => ?_
      have hV1 := ihlqrValue_le_cost A B Q R (fun t => x (t + 1)) (fun t => u (t + 1))
        (fun t => hx (t + 1))
      rw [ihlqrCost_succ _hQ _hR x u, hx0, EReal.coe_add, add_assoc]
      refine add_le_add le_rfl (le_trans (iInf_le _ (u 0)) (add_le_add le_rfl ?_))
      simpa only [hx 0, hx0] using hV1
  refine ⟨hbell, fun z _ x u hx0 hx => ?_⟩
  have hdec : ihlqrCost Q R x u = ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
      (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) +
        ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1))) := by
    rw [ihlqrCost_succ _hQ _hR x u, hx0, EReal.coe_add, add_assoc]
  have hVs : V (A *ᵥ z + B *ᵥ u 0) ≤ ihlqrCost Q R (fun t => x (t + 1)) (fun t => u (t + 1)) := by
    have := ihlqrValue_le_cost A B Q R (fun t => x (t + 1)) (fun t => u (t + 1))
      (fun t => hx (t + 1))
    simpa only [hx 0, hx0] using this
  constructor
  · intro hc
    have h1 : ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
        ⨅ w : Fin m → ℝ, (((w ⬝ᵥ (R *ᵥ w) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ w)) ≤
        ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
          (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0)) :=
      add_le_add le_rfl (iInf_le _ (u 0))
    have h2 : ((z ⬝ᵥ (Q *ᵥ z) : ℝ) : EReal) +
        (((u 0 ⬝ᵥ (R *ᵥ u 0) : ℝ) : EReal) + V (A *ᵥ z + B *ᵥ u 0)) ≤ ihlqrCost Q R x u := by
      rw [hdec]; exact add_le_add le_rfl (add_le_add le_rfl hVs)
    rw [hc, hbell z] at h2
    have hgu := ereal_coe_add_inj _ (le_antisymm h2 h1)
    refine ⟨hgu, ?_⟩
    have e2 := hdec
    rw [hc, hbell z, ← hgu] at e2
    exact (ereal_coe_add_inj _ (ereal_coe_add_inj _ e2)).symm
  · rintro ⟨hgu, hcs⟩
    rw [hdec, hcs, hbell z, ← hgu]

/-- `l21:def:dare` The DARE `P = Q + AᵀPA - AᵀPB(R + BᵀPB)⁻¹BᵀPA` in the unknown `P = Pᵀ` with
`R + BᵀPB > 0`; to a solution are associated the gain `K = -(R + BᵀPB)⁻¹BᵀPA` and the closed-loop
matrix `A + BK`.
DECISION: the `IsDARESolution`, stated as its unfolding; the gain is the
`lqrGain A B R P`, stated as its formula; "closed-loop matrix" is a name. -/
theorem isDARESolution_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    (IsDARESolution A B Q R P ↔ Pᵀ = P ∧ (R + Bᵀ * P * B).PosDef ∧
      P = Q + Aᵀ * P * A - Aᵀ * P * B * (R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
    lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) := by
  exact ⟨Iff.rfl, rfl⟩

/-- `l21:lem:square` Let `P = Pᵀ` solve the DARE, `S = R + BᵀPB > 0`, `K = -S⁻¹BᵀPA`. For every
input sequence, every `x(0) = z` and every `N ≥ 1`,
`∑_{t<N} (x(t)ᵀQx(t) + u(t)ᵀRu(t)) = zᵀPz - x(N)ᵀPx(N) + ∑_{t<N} (u(t) - Kx(t))ᵀS(u(t) - Kx(t))`.
DECISION: the standing weights hypotheses are assumed; the states follow the dynamics up to
`N - 1` (all `t`, as the standing convention). -/
theorem dare_completion_of_squares (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsDARESolution A B Q R P) :
    let S := R + Bᵀ * P * B
    let K := lqrGain A B R P
    ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (N : ℕ), 1 ≤ N → x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) =
        z ⬝ᵥ (P *ᵥ z) - x N ⬝ᵥ (P *ᵥ x N) +
          ∑ t ∈ Finset.range N, (u t - K *ᵥ x t) ⬝ᵥ (S *ᵥ (u t - K *ᵥ x t)) := by
  intro S K z x u N _ hx0 hx
  rw [← hx0]
  exact dare_telescope _hR hP x u hx N

/-- `l21:thm:dare` Let `(A, B)` be stabilizable, `P^{(0)} = 0`, `P^{(N+1)}` the Riccati step of
`P^{(N)}`, so that `zᵀP^{(N)}z` is the minimum `N`-step cost from `z` with no terminal cost.
(i) `0 = P^{(0)} ≤ P^{(1)} ≤ ⋯ ≤ P_K̃` for every `K̃` with `A + BK̃` Schur, and `P^{(N)}` converges
to `P = Pᵀ ≥ 0`; (ii) `P` solves the DARE; (iii) `V(z) = zᵀPz` for every `z`; `u(t) = Kx(t)`,
`K = -(R + BᵀPB)⁻¹BᵀPA`, is an optimal input from every initial state, and the unique one.
DECISION: `P^{(N)} = (riccatiStep A B Q R)^[N] 0`; "the minimum `N`-step cost with no terminal
cost" is the approved `lqrValue` with `Q_f = 0` (a stated conjunct); `P_K̃` is any solution of the
Stein equation of l21:pro:feedbackcost; the limit is in the matrix topology; "unique optimal
input" is the standing reading. -/
theorem riccatiSeq_tendsto_dare (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (_hQ : Q.PosSemidef) (_hR : R.PosDef) (_hAB : IsStabilizableDT A B) :
    let Pit : ℕ → Matrix (Fin n) (Fin n) ℝ := fun N => (riccatiStep A B Q R)^[N] 0
    (∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z)) ∧
    Pit 0 = 0 ∧ (∀ N, (Pit (N + 1) - Pit N).PosSemidef) ∧
    (∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ), IsSchur (A + B * Kt) →
      PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N, (PKt - Pit N).PosSemidef) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, Tendsto Pit atTop (𝓝 P) ∧ P.PosSemidef ∧
      IsDARESolution A B Q R P ∧
      (∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal)) ∧
      lqrGain A B R P = -((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A) ∧
      ∀ z : Fin n → ℝ,
        (∀ x : ℕ → Fin n → ℝ, x 0 = z → (∀ t, x (t + 1) = (A + B * lqrGain A B R P) *ᵥ x t) →
          ihlqrCost Q R x (fun t => lqrGain A B R P *ᵥ x t) = ihlqrValue A B Q R z) ∧
        ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
          (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
          ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = lqrGain A B R P *ᵥ x t := by
  intro Pit
  have hPit_psd : ∀ N, (Pit N).PosSemidef := fun N =>
    iterate_riccatiStep_posSemidef _hQ _hR PosSemidef.zero N
  have hPit_symm : ∀ N, (Pit N)ᵀ = Pit N := fun N => lqr_transpose_of_psd (hPit_psd N)
  have hval : ∀ N z, lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) 0 N 0 z =
      z ⬝ᵥ (Pit N *ᵥ z) := by
    intro N z
    rw [lqrValue_eq_riccati (fun _ => _hQ) (fun _ => _hR) PosSemidef.zero (Nat.zero_le N),
      riccatiSeq_const_eq_iterate A B Q 0 R N N 0 (by omega)]
  have hle : ∀ N (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      x 0 ⬝ᵥ (Pit N *ᵥ x 0) ≤ ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t)) := by
    intro N x u hx
    simpa using iterate_quad_le _hQ _hR PosSemidef.zero N x u hx
  have hmono : ∀ z N, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (Pit (N + 1) *ᵥ z) := by
    intro z N
    obtain ⟨x, u, hx0, hx, he⟩ :=
      iterate_quad_attained (A := A) (B := B) _hQ _hR PosSemidef.zero (N + 1) z
    simp only [zero_mulVec, dotProduct_zero, add_zero] at he
    have h1 := hle N x u hx
    rw [hx0] at h1
    change z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ ((riccatiStep A B Q R)^[N + 1] 0 *ᵥ z)
    rw [← he, Finset.sum_range_succ]
    linarith [ihlqr_stage_nonneg _hQ _hR (x N) (u N)]
  have hdiff_psd : ∀ N, (Pit (N + 1) - Pit N).PosSemidef := fun N =>
    psd_of_quad (by rw [transpose_sub, hPit_symm, hPit_symm]) fun z => by
      rw [sub_mulVec, dotProduct_sub]; linarith [hmono z N]
  have hub : ∀ (Kt : Matrix (Fin m) (Fin n) ℝ) (PKt : Matrix (Fin n) (Fin n) ℝ),
      IsSchur (A + B * Kt) → PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt →
      ∀ N z, z ⬝ᵥ (Pit N *ᵥ z) ≤ z ⬝ᵥ (PKt *ᵥ z) := by
    intro Kt PKt hKt hPKt N z
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * Kt) *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (Kt *ᵥ x t) := fun t => by
      rw [hx', add_mulVec, mulVec_mulVec]
    have h1 := hle N x _ hdyn
    have h2 := (ihlqr_partial_mono _hQ _hR x (fun t => Kt *ᵥ x t)).ge_of_tendsto
      (feedback_partial_tendsto hKt hPKt x hx') N
    rw [hx0] at h1 h2
    exact h1.trans h2
  obtain ⟨K0, hK0⟩ := exists_isSchur_of_isStabilizableDT _hAB
  obtain ⟨P0, -, hP0⟩ := exists_stein_solution hK0 (_hQ.add (lqr_psd_conj _hR.posSemidef K0))
  rw [← add_assoc] at hP0
  have hconv : ∀ z, ∃ c, Tendsto (fun N => z ⬝ᵥ (Pit N *ᵥ z)) atTop (𝓝 c) := fun z =>
    ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ (hmono z))
      ⟨z ⬝ᵥ (P0 *ᵥ z), by rintro _ ⟨N, rfl⟩; exact hub K0 P0 hK0 hP0 N z⟩⟩
  obtain ⟨P, hP⟩ := exists_tendsto_of_quad hPit_symm hconv
  have hPs : Pᵀ = P := by
    have h1 : Tendsto (fun N => (Pit N)ᵀ) atTop (𝓝 Pᵀ) :=
      ((continuous_id.matrix_transpose).tendsto P).comp hP
    simp only [hPit_symm] at h1
    exact tendsto_nhds_unique h1 hP
  have hPpsd : P.PosSemidef := psd_of_quad hPs fun z =>
    ge_of_tendsto' (tendsto_quad hP z) fun N => quad_nonneg (hPit_psd N) z
  have hS : (R + Bᵀ * P * B).PosDef := _hR.add_posSemidef (lqr_psd_conj hPpsd B)
  have hdare : IsDARESolution A B Q R P := by
    refine ⟨hPs, hS, ?_⟩
    have h1 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 (riccatiStep A B Q R P)) :=
      (riccatiStep_continuousAt A B Q R P hS.det_pos.ne').tendsto.comp hP
    have h2 : Tendsto (fun N => riccatiStep A B Q R (Pit N)) atTop (𝓝 P) := by
      refine (hP.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
      simp only [Function.comp_apply, Pit, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h2 h1
  set K := lqrGain A B R P with hK
  have hlow : ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal) ≤ ihlqrCost Q R x u := by
    intro x u hx
    have hlim : Tendsto (fun N => ((x 0 ⬝ᵥ (Pit N *ᵥ x 0) : ℝ) : EReal)) atTop
        (𝓝 ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (tendsto_quad hP (x 0))
    exact le_of_tendsto' hlim fun N =>
      (EReal.coe_le_coe_iff.2 (hle N x u hx)).trans (partial_le_ihlqrCost Q R x u N)
  have hopt : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ihlqrCost Q R x (fun t => K *ᵥ x t) ≤ ((x 0 ⬝ᵥ (P *ᵥ x 0) : ℝ) : EReal) := by
    intro x hx
    have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
      rw [hx, add_mulVec, mulVec_mulVec]
    rw [ihlqrCost_eq_iSup]
    refine iSup_le fun N => EReal.coe_le_coe_iff.2 ?_
    rw [dare_telescope _hR hdare x _ hdyn N]
    simp only [← hK, sub_self, zero_dotProduct, Finset.sum_const_zero, add_zero]
    linarith [quad_nonneg hPpsd (x N)]
  have hdyn_of : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) →
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun x hx t => by
    rw [hx, add_mulVec, mulVec_mulVec]
  have hV : ∀ z, ihlqrValue A B Q R z = ((z ⬝ᵥ (P *ᵥ z) : ℝ) : EReal) := by
    intro z
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 z
    have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
    refine le_antisymm ?_ ?_
    · calc ihlqrValue A B Q R z ≤ ihlqrCost Q R x (fun t => K *ᵥ x t) := by
            rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ (hdyn_of x hx')
        _ ≤ _ := by rw [← hx0]; exact hopt x hx'
    · exact le_ihlqrValue A B Q R z _ fun x u hx0 hx => by rw [← hx0]; exact hlow x u hx
  have huniq : ∀ (z : Fin n → ℝ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x 0 = z →
      (∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
      ihlqrCost Q R x u = ihlqrValue A B Q R z → ∀ t, u t = K *ᵥ x t := by
    intro z x u hx0 hx hc t
    rw [hV, ← hx0] at hc
    have hb : ∀ M, (∑ s ∈ Finset.range (t + 1), (x s ⬝ᵥ (Q *ᵥ x s) + u s ⬝ᵥ (R *ᵥ u s))) +
        x (t + 1) ⬝ᵥ (Pit M *ᵥ x (t + 1)) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
      intro M
      have h1 := hle M (fun k => x (t + 1 + k)) (fun k => u (t + 1 + k)) (fun k => by
        show x (t + 1 + (k + 1)) = _
        rw [← add_assoc]; exact hx _)
      have h2 := partial_le_ihlqrCost Q R x u (t + 1 + M)
      rw [hc, Finset.sum_range_add] at h2
      simp only [add_zero] at h1
      have h2' := EReal.coe_le_coe_iff.1 h2
      linarith
    have hb' := le_of_tendsto' ((tendsto_quad hP (x (t + 1))).const_add _) hb
    have htel := dare_telescope _hR hdare x u hx (t + 1)
    have hnn : ∀ s ∈ Finset.range (t + 1), 0 ≤ (u s - K *ᵥ x s) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u s - K *ᵥ x s)) := fun s _ => lqr_res_nonneg hS _
    have hres : ∑ s ∈ Finset.range (t + 1), (u s - K *ᵥ x s) ⬝ᵥ
        ((R + Bᵀ * P * B) *ᵥ (u s - K *ᵥ x s)) ≤ 0 := by linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hres (Finset.sum_nonneg hnn)) t (Finset.mem_range.2 (Nat.lt_succ_self t))
    exact sub_eq_zero.1 ((lqr_res_eq_zero hS _).1 h0)
  refine ⟨hval, rfl, hdiff_psd, fun Kt PKt hKt hPKt N => ?_, P, hP, hPpsd, hdare, hV, rfl,
    fun z => ⟨fun x hx0 hx => ?_, fun x u hx0 hx hc => huniq z x u hx0 hx hc⟩⟩
  · have hPKt := (feedbackcost_aux A B Q R _hQ _hR Kt hKt PKt hPKt).2.1
    refine psd_of_quad (by rw [transpose_sub, lqr_transpose_of_psd hPKt, hPit_symm]) fun z => ?_
    rw [sub_mulVec, dotProduct_sub]
    linarith [hub Kt PKt hKt (by assumption) N z]
  · refine le_antisymm ?_ ?_
    · rw [hV, ← hx0]; exact hopt x hx
    · rw [← hx0]; exact ihlqrValue_le_cost A B Q R x _ (hdyn_of x hx)

/-- `l21:def:stabilizing` A solution `P = Pᵀ` of the DARE is stabilizing if its closed-loop matrix
`A + BK`, `K = -(R + BᵀPB)⁻¹BᵀPA`, is Schur.
DECISION: the `IsStabilizingDARESolution`, stated as its unfolding. -/
theorem isStabilizingDARESolution_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingDARESolution A B Q R P ↔
      IsDARESolution A B Q R P ∧ IsSchur (A + B * (-((R + Bᵀ * P * B)⁻¹ * Bᵀ * P * A))) := by
  exact Iff.rfl

/-- `l21:thm:stability` Let `(A, B)` be stabilizable and `(A, C)` detectable, `Q = CᵀC`, and `P`
the limit of l21:thm:dare. (i) `P` is stabilizing: the closed loop `x(t + 1) = (A + BK)x(t)` is
exponentially stable; (ii) `P` is the only positive semidefinite solution of the DARE, and the only
stabilizing solution; (iii) `P > 0` iff `(A, C)` is observable.
DECISION: "the limit of l21:thm:dare" is the hypothesis `P^{(N)} → P`; "exponentially stable" is
the approved `IsExponentiallyStableDT` of `y ↦ (A + BK)y` on `ℝⁿ`; "observable" is
`rank 𝒪(A, C) = n`. -/
theorem ihlqr_stabilizing_solution {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    (IsStabilizingDARESolution A B Q R P ∧
      IsExponentiallyStableDT (fun y => (A + B * lqrGain A B R P) *ᵥ y) Set.univ) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' → P'.PosSemidef → P' = P) ∧
    (∀ P' : Matrix (Fin n) (Fin n) ℝ, IsStabilizingDARESolution A B Q R P' → P' = P) ∧
    (P.PosDef ↔ (obsMatrix A C).rank = n) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, hV, -,
      hopt⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  set K := lqrGain A B R P with hK
  have hS : IsSchur (A + B * K) :=
    isSchur_of_dare_detectable _hR _hQC _hAC hdare (quad_nonneg hP0psd)
  have hloop : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ), ∃ x : ℕ → Fin n → ℝ,
      x 0 = z ∧ ∀ t, x (t + 1) = (A + B * G) *ᵥ x t := fun G z => by
    obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * G) *ᵥ v) 0 z
    exact ⟨x, hx0, fun t => hx t (Nat.zero_le t)⟩
  have hdyn : ∀ (G : Matrix (Fin m) (Fin n) ℝ) (x : ℕ → Fin n → ℝ),
      (∀ t, x (t + 1) = (A + B * G) *ᵥ x t) → ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (G *ᵥ x t) :=
    fun G x hx t => by rw [hx, add_mulVec, mulVec_mulVec]
  -- every DARE solution is below `P`
  have hle_P : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' →
      ∀ z, z ⬝ᵥ (P' *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) := by
    intro P' hP' z
    obtain ⟨x, hx0, hx⟩ := hloop K z
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hS x hx
    have hlim1 := ((tendsto_bilin_zero hx0' hx0' P').const_sub (x 0 ⬝ᵥ (P' *ᵥ x 0)))
    rw [sub_zero] at hlim1
    have hlim2 := feedback_partial_tendsto hS (dare_joseph hdare) x hx
    rw [← hx0]
    exact le_of_tendsto_of_tendsto' hlim1 hlim2
      (dare_quad_sub_le _hR hP' x _ (hdyn K x hx))
  -- `P` is below every DARE solution with bounded closed-loop partial costs
  have hge_P : ∀ P' : Matrix (Fin n) (Fin n) ℝ, IsDARESolution A B Q R P' →
      (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * lqrGain A B R P') *ᵥ x t) →
        ∀ N, ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
          (lqrGain A B R P' *ᵥ x t) ⬝ᵥ (R *ᵥ (lqrGain A B R P' *ᵥ x t))) ≤
            x 0 ⬝ᵥ (P' *ᵥ x 0)) →
      ∀ z, z ⬝ᵥ (P *ᵥ z) ≤ z ⬝ᵥ (P' *ᵥ z) := by
    intro P' hP' hb z
    obtain ⟨x, hx0, hx⟩ := hloop (lqrGain A B R P') z
    refine le_of_tendsto' (tendsto_quad _hP z) fun N => ?_
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N x _
      (hdyn (lqrGain A B R P') x hx)
    simp only [zero_mulVec, dotProduct_zero, add_zero] at h1
    rw [← hx0]
    exact h1.trans (hb x hx N)
  have hPs : Pᵀ = P := hdare.1
  refine ⟨⟨⟨hdare, hS⟩, isExponentiallyStableDT_of_isSchur hS⟩, fun P' hP' hP'psd => ?_,
    fun P' hP' => ?_, ?_⟩
  · refine eq_of_quad_eq hP'.1 hPs fun z => le_antisymm (hle_P P' hP' z) (hge_P P' hP' ?_ z)
    intro x hx N
    rw [dare_loop_partial _hR hP' x hx N]
    linarith [quad_nonneg hP'psd (x N)]
  · refine eq_of_quad_eq hP'.1.1 hPs fun z => le_antisymm (hle_P P' hP'.1 z)
      (hge_P P' hP'.1 ?_ z)
    intro x hx N
    have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hP'.2 x hx
    have hlim := ((tendsto_bilin_zero hx0' hx0' P').const_sub (x 0 ⬝ᵥ (P' *ᵥ x 0)))
    rw [sub_zero] at hlim
    refine (ihlqr_partial_mono hQ _hR x (fun t => lqrGain A B R P' *ᵥ x t)).ge_of_tendsto
      (hlim.congr fun M => (dare_loop_partial _hR hP'.1 x hx M).symm) N
  · constructor
    · intro hPd
      rw [rank_eq_iff_mulVec]
      intro z hz
      by_contra hz0
      have hCz : ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ z) = 0 := (obsMatrix_mulVec_eq_zero_iff A C z).1 hz
      set x : ℕ → Fin n → ℝ := fun t => A ^ t *ᵥ z with hxdef
      have hx : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (0 : ℕ → Fin m → ℝ) t := fun t => by
        simp only [hxdef, Pi.zero_apply, mulVec_zero, add_zero, mulVec_mulVec, pow_succ']
      have hc : ihlqrCost Q R x 0 = ((0 : ℝ) : EReal) := by
        refine ihlqrCost_eq_of_tendsto hQ _hR x 0 (tendsto_const_nhds.congr fun N => ?_)
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        simp only [Pi.zero_apply, mulVec_zero, dotProduct_zero, add_zero, _hQC]
        rw [obsg_quad_gram, hxdef]
        simp only [hCz t, dotProduct_zero]
      have h1 := ihlqrValue_le_cost A B Q R x 0 hx
      rw [hc, show x 0 = z by simp [hxdef], hV] at h1
      have h2 := hPd.dotProduct_mulVec_pos hz0
      simp only [star_trivial] at h2
      have := EReal.coe_le_coe_iff.1 h1
      linarith
    · intro hobs
      refine PosDef.of_dotProduct_mulVec_pos
        (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPs]) fun z hz0 => ?_
      simp only [star_trivial]
      by_contra hle
      have hz : z ⬝ᵥ (P *ᵥ z) = 0 := le_antisymm (not_lt.1 hle) (quad_nonneg hP0psd z)
      obtain ⟨x, hx0, hx⟩ := hloop K z
      have hpart : ∀ N, ∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) +
          (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) = 0 := fun N => by
        have h1 := dare_loop_partial _hR hdare x hx N
        rw [← hK, hx0, hz] at h1
        have h2 := Finset.sum_nonneg fun t (_ : t ∈ Finset.range N) =>
          ihlqr_stage_nonneg hQ _hR (x t) (K *ᵥ x t)
        linarith [quad_nonneg hP0psd (x N)]
      have hstage : ∀ t, x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t)) = 0 := fun t =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => ihlqr_stage_nonneg hQ _hR (x s) _)).1
          (hpart (t + 1)) t (Finset.mem_range.2 (Nat.lt_succ_self t))
      have hCx : ∀ t, C *ᵥ x t = 0 := fun t => by
        have h := hstage t
        rw [_hQC, obsg_quad_gram] at h
        have h1 := dotProduct_self_nonneg' (C *ᵥ x t)
        have h2 := lqr_res_nonneg _hR (K *ᵥ x t)
        exact dotProduct_self_eq_zero.1 (by linarith)
      have hKx : ∀ t, K *ᵥ x t = 0 := fun t => by
        have h := hstage t
        rw [_hQC, obsg_quad_gram] at h
        have h1 := dotProduct_self_nonneg' (C *ᵥ x t)
        have h2 := lqr_res_nonneg _hR (K *ᵥ x t)
        exact (lqr_res_eq_zero _hR _).1 (by linarith)
      have hxA : ∀ t, x (t + 1) = A *ᵥ x t := fun t => by
        rw [hdyn K x hx t, hKx, mulVec_zero, add_zero]
      have hpow := eq_pow_mulVec_of_rec hxA
      have hz0' : obsMatrix A C *ᵥ z = 0 := (obsMatrix_mulVec_eq_zero_iff A C z).2 fun k => by
        rw [← hx0, ← hpow k]; exact hCx k
      exact hz0 ((rank_eq_iff_mulVec _).1 hobs z hz0')

/-- `l21:cor:anyterminal` Under the hypotheses of l21:thm:stability, let `Q_f = Q_fᵀ ≥ 0` and
`P_{Q_f}^{(N)}` the Riccati iterates started from `Q_f`. Then `P_{Q_f}^{(N)} → P`, the
stabilizing solution.
DECISION: `P_{Q_f}^{(N)} = (riccatiStep A B Q R)^[N] Q_f`; "the stabilizing solution" is stated
as `IsStabilizingDARESolution A B Q R P`. -/
theorem riccatiSeq_tendsto_of_terminal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Qf : Matrix (Fin n) (Fin n) ℝ) (_hQf : Qf.PosSemidef) :
    Tendsto (fun N => (riccatiStep A B Q R)^[N] Qf) atTop (𝓝 P) ∧
      IsStabilizingDARESolution A B Q R P := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hstab := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P _hP).1.1
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, -, -,
      -⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  refine ⟨tendsto_of_quad_tendsto
    (fun N => lqr_transpose_of_psd (iterate_riccatiStep_posSemidef hQ _hR _hQf N)) hdare.1
    fun z => ?_, hstab⟩
  set K := lqrGain A B R P
  obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * K) *ᵥ v) 0 z
  have hx' : ∀ t, x (t + 1) = (A + B * K) *ᵥ x t := fun t => hx t (Nat.zero_le t)
  have hdyn : ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (K *ᵥ x t) := fun t => by
    rw [hx', add_mulVec, mulVec_mulVec]
  have hx0' : Tendsto x atTop (𝓝 0) := (tendsto_of_rec_iff_isSchur _).2 hstab.2 x hx'
  have hup := (tendsto_bilin_zero hx0' hx0' Qf).const_add (z ⬝ᵥ (P *ᵥ z))
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_quad _hP z) hup (fun N => ?_)
    (fun N => ?_)
  · obtain ⟨y, v, hy0, hy, he⟩ :=
      iterate_quad_attained (A := A) (B := B) hQ _hR _hQf N z
    have h1 := iterate_quad_le (Qf := 0) hQ _hR PosSemidef.zero N y v hy
    simp only [zero_mulVec, dotProduct_zero, add_zero, hy0] at h1
    change z ⬝ᵥ ((riccatiStep A B Q R)^[N] 0 *ᵥ z) ≤ z ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ z)
    rw [← he]
    linarith [quad_nonneg _hQf (y N)]
  · have h1 := iterate_quad_le hQ _hR _hQf N x _ hdyn
    have h2 := dare_loop_partial _hR hdare x hx' N
    rw [hx0] at h1 h2
    change z ⬝ᵥ ((riccatiStep A B Q R)^[N] Qf *ᵥ z) ≤ z ⬝ᵥ (P *ᵥ z) + x N ⬝ᵥ (Qf *ᵥ x N)
    linarith [quad_nonneg hP0psd (x N)]

/-- `l21:pro:lyapunov` Under the hypotheses of l21:thm:stability, `V(x) = xᵀPx` satisfies, along
every trajectory of `x(t + 1) = (A + BK)x(t)`, `V(x(t + 1)) - V(x(t)) = -(x(t)ᵀQx(t) +
u(t)ᵀRu(t)) ≤ 0` with `u(t) = Kx(t)`. If in addition `Q > 0`, `V` is a strict quadratic Lyapunov
function for the closed loop, and l10:thm:dtmain(v) gives its stability directly.
DECISION: "strict quadratic Lyapunov function" is `P > 0` and `(A + BK)ᵀP(A + BK) - P < 0`
(approved `conv-negdef`); "gives its stability" is `IsSchur (A + BK)`. -/
theorem dare_lyapunov {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P)) :
    let K := lqrGain A B R P
    (∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * K) *ᵥ x t) → ∀ t,
      x (t + 1) ⬝ᵥ (P *ᵥ x (t + 1)) - x t ⬝ᵥ (P *ᵥ x t) =
        -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ∧
      -(x t ⬝ᵥ (Q *ᵥ x t) + (K *ᵥ x t) ⬝ᵥ (R *ᵥ (K *ᵥ x t))) ≤ 0) ∧
    (Q.PosDef → P.PosDef ∧ (-((A + B * K)ᵀ * P * (A + B * K) - P)).PosDef ∧
      IsSchur (A + B * K)) := by
  intro K
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  have hstab := (ihlqr_stabilizing_solution A B Q R C _hR _hQC _hAB _hAC P _hP).1.1
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, -, -,
      -⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  refine ⟨fun x hx t => ?_, fun hQd => ?_⟩
  · have h1 := dare_loop_partial _hR hdare x hx (t + 1)
    have h2 := dare_loop_partial _hR hdare x hx t
    rw [Finset.sum_range_succ] at h1
    exact ⟨by linarith, by linarith [ihlqr_stage_nonneg hQ _hR (x t) (K *ᵥ x t)]⟩
  · have hJ : P = (A + B * K)ᵀ * P * (A + B * K) + (Q + Kᵀ * R * K) := by
      rw [← add_assoc]; exact dare_joseph hdare
    have hW : (Q + Kᵀ * R * K).PosDef := hQd.add_posSemidef (lqr_psd_conj _hR.posSemidef K)
    have he : -((A + B * K)ᵀ * P * (A + B * K) - P) = Q + Kᵀ * R * K := by
      rw [neg_sub, sub_eq_iff_eq_add']; exact hJ
    refine ⟨?_, he ▸ hW, hstab.2⟩
    have h := hW.add_posSemidef (lqr_psd_conj hP0psd (A + B * K))
    rwa [add_comm, ← hJ] at h

/-- `l21:pro:bestgain` Under the hypotheses of l21:thm:stability, for every `K̃` with `A + BK̃`
Schur, `P ≤ P_K̃`, with equality iff `K̃ = K`.
DECISION: `P_K̃` is any solution of the Stein equation of l21:pro:feedbackcost (unique there). -/
theorem lqrGain_dare_optimal {p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (_hR : R.PosDef) (_hQC : Q = Cᵀ * C) (_hAB : IsStabilizableDT A B)
    (_hAC : IsDetectableDT A C) (P : Matrix (Fin n) (Fin n) ℝ)
    (_hP : Tendsto (fun N => (riccatiStep A B Q R)^[N] 0) atTop (𝓝 P))
    (Kt : Matrix (Fin m) (Fin n) ℝ) (_hKt : IsSchur (A + B * Kt)) (PKt : Matrix (Fin n) (Fin n) ℝ)
    (_hPKt : PKt = (A + B * Kt)ᵀ * PKt * (A + B * Kt) + Q + Ktᵀ * R * Kt) :
    (PKt - P).PosSemidef ∧ (PKt = P ↔ Kt = lqrGain A B R P) := by
  have hQ : Q.PosSemidef := by
    rw [_hQC]; simpa [Matrix.mul_one] using lqr_psd_conj PosSemidef.one C
  obtain ⟨-, -, -, -, P0, hP0, hP0psd, hdare, hV, -,
      hopt⟩ := riccatiSeq_tendsto_dare A B Q R hQ _hR _hAB
  obtain rfl : P = P0 := tendsto_nhds_unique _hP hP0
  obtain ⟨huniqS, hPKt, hcost⟩ := feedbackcost_aux A B Q R hQ _hR Kt _hKt PKt _hPKt
  have hloop : ∀ z, ∃ x : ℕ → Fin n → ℝ, x 0 = z ∧ ∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t :=
    fun z => by
      obtain ⟨x, hx0, hx⟩ := lqr_traj_exists (fun _ v => (A + B * Kt) *ᵥ v) 0 z
      exact ⟨x, hx0, fun t => hx t (Nat.zero_le t)⟩
  have hdyn : ∀ x : ℕ → Fin n → ℝ, (∀ t, x (t + 1) = (A + B * Kt) *ᵥ x t) →
      ∀ t, x (t + 1) = A *ᵥ x t + B *ᵥ (Kt *ᵥ x t) := fun x hx t => by
    rw [hx, add_mulVec, mulVec_mulVec]
  refine ⟨psd_of_quad (by rw [transpose_sub, lqr_transpose_of_psd hPKt, hdare.1]) fun z => ?_,
    ⟨fun he => ?_, fun he => ?_⟩⟩
  · obtain ⟨x, hx0, hx⟩ := hloop z
    have h1 := ihlqrValue_le_cost A B Q R x _ (hdyn x hx)
    rw [hcost z x hx0 hx, hx0, hV] at h1
    rw [sub_mulVec, dotProduct_sub]
    linarith [EReal.coe_le_coe_iff.1 h1]
  · ext i j
    obtain ⟨x, hx0, hx⟩ := hloop (Pi.single j 1)
    have hc := hcost _ x hx0 hx
    rw [he, ← hV] at hc
    have h0 := (hopt (Pi.single j 1)).2 x _ hx0 (hdyn x hx) hc 0
    rw [hx0] at h0
    have := congrFun h0 i
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  · subst he
    rw [huniqS.unique _hPKt (dare_joseph hdare)]

/-- `l21:def:rhc` Receding-horizon control: fix `N ≥ 1` and `Q_f = Q_fᵀ ≥ 0`; at each `t`, from
`x(t)`, let `û(t), …, û(t + N - 1)` minimize the `N`-step cost
`∑_{τ=t}^{t+N-1} (x(τ)ᵀQx(τ) + u(τ)ᵀRu(τ)) + x(t + N)ᵀQ_f x(t + N)`; the RHC law applies
`u(t) = û(t)`, discards the rest of the plan, and repeats at `t + 1` from `x(t + 1)`.
DECISION: the `IsRecedingHorizonLaw`, stated as its unfolding under the definition's
`N ≥ 1`, `Q_f ≥ 0` and the standing weights; the closed loop it
generates is `x(t + 1) = Ax(t) + Bκ_t(x(t))` (the "repeat" step). -/
theorem isRecedingHorizonLaw_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef)
    (κ : ℕ → (Fin n → ℝ) → Fin m → ℝ) :
    IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ (t : ℕ) (z : Fin n → ℝ),
      (∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z) ∧
      ∀ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z →
        (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
        (∑ j ∈ Finset.Ico t (t + N), (x j ⬝ᵥ (Q *ᵥ x j) + u j ⬝ᵥ (R *ᵥ u j))) +
            x (t + N) ⬝ᵥ (Qf *ᵥ x (t + N)) =
          lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z →
        u t = κ t z := by
  exact Iff.rfl

/-- `l21:pro:rhc` With `P_N = Q_f` and `P_{N-1}, …, P_1` the Riccati recursion of
l20:thm:riccati, the RHC law with horizon `N` and terminal weight `Q_f` is the constant linear
state feedback `u(t) = K^{rh}_N x(t)`, `K^{rh}_N = -(R + BᵀP_1B)⁻¹BᵀP_1A`. For `Q_f = Q`,
`K^{rh}_N = K^{(N)}`, the gain of `P^{(N)}`; for `Q_f = 0` it is `K^{(N-1)}`.
DECISION: the hypotheses of the definition (`N ≥ 1`, `Q_f ≥ 0`) and the standing weights are
assumed; "the RHC law is the feedback" is: `κ` is an RHC law iff `κ_t(z) = K^{rh}_N z` for all
`t`, `z` (so it exists, is unique, and is constant); `P_1` is the approved `riccatiSeq` at `t = 1`;
`K^{(N)}` is `lqrGain` of `P^{(N)} = (riccatiStep A B Q R)^[N] 0`. -/
theorem recedingHorizon_lqrGain (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q Qf : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (N : ℕ) (_hN : 1 ≤ N)
    (_hQ : Q.PosSemidef) (_hQf : Qf.PosSemidef) (_hR : R.PosDef) :
    let P1 := riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf N 1
    let Krh := -((R + Bᵀ * P1 * B)⁻¹ * Bᵀ * P1 * A)
    (∀ κ : ℕ → (Fin n → ℝ) → Fin m → ℝ,
      IsRecedingHorizonLaw A B Q Qf R N κ ↔ ∀ t z, κ t z = Krh *ᵥ z) ∧
    (Qf = Q → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N] 0)) ∧
    (Qf = 0 → Krh = lqrGain A B R ((riccatiStep A B Q R)^[N - 1] 0)) := by
  intro P1 Krh
  have hP1 : P1 = (riccatiStep A B Q R)^[N - 1] Qf :=
    riccatiSeq_const_eq_iterate A B Q Qf R N (N - 1) 1 (by omega)
  have hseq : ∀ t, riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N)
      (t + 1) = P1 := fun t => by
    rw [hP1]; exact riccatiSeq_const_eq_iterate A B Q Qf R (t + N) (N - 1) (t + 1) (by omega)
  have hKrh : Krh = lqrGain A B R P1 := rfl
  -- every minimizing plan starts with `Krh z`, and one exists
  have hmin : ∀ (t : ℕ) (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) →
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t (x t) →
      u t = Krh *ᵥ x t := fun t x u hx hc => by
    have h := (lqrCost_eq_value_iff (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ)
      (fun _ => _hR) _hQf (by omega : t ≤ t + N) x u hx).1 hc t le_rfl (by omega)
    rw [h, hseq t, hKrh]
  have hex : ∀ (t : ℕ) (z : Fin n → ℝ), ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ), x t = z ∧
      (∀ j, t ≤ j → j < t + N → x (j + 1) = A *ᵥ x j + B *ᵥ u j) ∧
      lqrCost (fun _ => Q) (fun _ => R) Qf t (t + N) x u =
        lqrValue (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) t z := by
    intro t z
    set G : ℕ → Matrix (Fin m) (Fin n) ℝ := fun j => lqrGain A B R
      (riccatiSeq (fun _ => A) (fun _ => B) (fun _ => Q) (fun _ => R) Qf (t + N) (j + 1))
    obtain ⟨x, hx0, hx⟩ := lqr_feedback_traj (fun _ => A) (fun _ => B) G t z
    refine ⟨x, fun j => G j *ᵥ x j, hx0, fun j h1 _ => hx j h1, ?_⟩
    rw [← hx0]
    exact (lqrCost_eq_value_iff (A := fun _ => A) (B := fun _ => B) (fun _ => _hQ)
      (fun _ => _hR) _hQf (by omega : t ≤ t + N) x _ (fun j h1 _ => hx j h1)).2
      fun j _ _ => rfl
  have hstep0 : riccatiStep A B Q R 0 = Q := by simp [riccatiStep]
  refine ⟨fun κ => ⟨fun h t z => ?_, fun h t z => ⟨hex t z, fun x u hx0 hx hc => ?_⟩⟩,
    fun hQf => ?_, fun hQf => ?_⟩
  · obtain ⟨x, u, hx0, hx, hc⟩ := hex t z
    have h1 := (h t z).2 x u hx0 hx hc
    rw [← hx0] at hc
    have h2 := hmin t x u hx hc
    rw [← h1, h2, hx0]
  · rw [← hx0] at hc
    rw [hmin t x u hx hc, h t, hx0]
  · rw [hKrh, hP1, hQf]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [Function.iterate_succ_apply, hstep0]
    simp
  · rw [hKrh, hP1, hQf]

end LinearSystems

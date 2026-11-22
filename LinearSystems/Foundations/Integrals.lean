/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum

/-!
# Admissible inputs, energy, interval-integral lemmas

Admissible (square-integrable) inputs, their energy, and the interval-integral facts the rest of the
library uses.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`, `Ch14.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.

Inputs and outputs are indexed by any finite types `ι`, `κ` (LIBRARY.md, D3); the book
layer instantiates them at `Fin m`, `Fin p`. States stay indexed by `Fin n`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Admissible inputs on `[0,T]`.

DECISION: the book uses *piecewise continuous* inputs. Mathlib has no
notion of piecewise continuity, so the library uses *square-integrable* inputs,
which is the Hilbert space in which the book's adjoint argument naturally lives
and contains every piecewise continuous input. All theorems of the chapter hold
verbatim for either class (the minimum-energy input is continuous). The
alternative is `ContinuousOn u (Set.Icc 0 T)`. -/
def Admissible (T : ℝ) (u : ℝ → ι → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioc 0 T))

/-- Energy `∫₀ᵀ ‖u(t)‖² dt`, with the *Euclidean* norm written as a dot product.
(Mathlib's default norm on `Fin m → ℝ` is the sup norm, which would silently
change the meaning of "minimum energy".) -/
noncomputable def energy (T : ℝ) (u : ℝ → ι → ℝ) : ℝ :=
  ∫ t in (0)..T, u t ⬝ᵥ u t

/-- Helper: continuous inputs are admissible. -/
lemma admissible_of_continuous {u : ℝ → Fin m → ℝ} (hu : Continuous u) (T : ℝ) :
    Admissible T u := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hu.continuousOn
  have htop : MemLp u ⊤ (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound (hu.aestronglyMeasurable (μ := volume.restrict (Set.Ioc 0 T))) C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hC t (Set.Ioc_subset_Icc_self ht))
  exact htop.mono_exponent le_top

/-- Helper: continuous · integrable is integrable on `(0,T]`. -/
lemma integrableOn_dotProduct {l : ℕ} {T : ℝ} {g v : ℝ → Fin l → ℝ} (hg : Continuous g)
    (hv : IntegrableOn v (Set.Ioc 0 T)) :
    IntegrableOn (fun τ => g τ ⬝ᵥ v τ) (Set.Ioc 0 T) := by
  simp only [dotProduct]
  refine integrable_finsetSum _ fun j _ => ?_
  exact IntegrableOn.continuousOn_mul_of_subset ((continuous_apply j).comp hg).continuousOn
    (hv.eval j) isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self

/-- Helper: continuous matrix times integrable vector is integrable on `(0,T]`. -/
lemma integrableOn_mulVec {k l : ℕ} {T : ℝ} {M : ℝ → Matrix (Fin k) (Fin l) ℝ}
    (hM : Continuous M) {u : ℝ → Fin l → ℝ} (hu : IntegrableOn u (Set.Ioc 0 T)) :
    IntegrableOn (fun τ => M τ *ᵥ u τ) (Set.Ioc 0 T) := by
  refine Integrable.of_eval fun i => ?_
  exact integrableOn_dotProduct (g := fun τ => fun j => M τ i j)
    (continuous_pi fun j => hM.matrix_elem i j) hu

/-- Helper: admissible (`L²`) inputs are integrable on `(0,T]`. -/
lemma admissible_integrableOn {T : ℝ} {u : ℝ → Fin m → ℝ} (hu : Admissible T u) :
    IntegrableOn u (Set.Ioc 0 T) :=
  hu.integrable one_le_two

/-- Helper (tendsto_zero_of_bound). -/
lemma tendsto_zero_of_bound {f : ℝ → ℝ} {K β : ℝ} (hβ : 0 < β)
    (h : ∀ t, 0 ≤ t → |f t| ≤ K * Real.exp (-β * t)) : Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun t => -β * t) Filter.atTop Filter.atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hg : Filter.Tendsto (fun t => K * Real.exp (-β * t)) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul K
  exact squeeze_zero_norm' ((Filter.eventually_ge_atTop 0).mono fun t ht => by
    rw [Real.norm_eq_abs]; exact h t ht) hg

/-- Helper (integrableOn_Ioi_of_bound). -/
lemma integrableOn_Ioi_of_bound {f : ℝ → ℝ} (hf : Continuous f) {K β : ℝ} (hβ : 0 < β)
    (h : ∀ t, 0 ≤ t → |f t| ≤ K * Real.exp (-β * t)) : IntegrableOn f (Set.Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hβ).const_mul K)
    hf.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  rw [Real.norm_eq_abs]
  exact h t (le_of_lt ht)

/-- Helper (integrableOn_conj). -/
lemma integrableOn_conj (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    IntegrableOn (fun t => (expm A t * Y * (expm A t)ᵀ) i j) (Set.Ioi 0) := by
  obtain ⟨K, β, hβ, h⟩ := conj_decay A hA Y
  exact integrableOn_Ioi_of_bound ((continuous_conj A Y).matrix_elem i j) hβ fun t ht => h t ht i j

/-- Helper (tendsto_conj). -/
lemma tendsto_conj (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Filter.Tendsto (fun t => (expm A t * Y * (expm A t)ᵀ) i j) Filter.atTop (nhds 0) := by
  obtain ⟨K, β, hβ, h⟩ := conj_decay A hA Y
  exact tendsto_zero_of_bound hβ fun t ht => h t ht i j

/-- Helper: an entrywise integral of a continuous matrix function, times a vector, is the
integral of the product. -/
lemma matrix_intervalIntegral_mulVec {k l : ℕ} (M : ℝ → Matrix (Fin k) (Fin l) ℝ)
    (hM : Continuous M) (a b : ℝ) (w : Fin l → ℝ) :
    (Matrix.of fun i j => ∫ τ in a..b, M τ i j) *ᵥ w = ∫ τ in a..b, M τ *ᵥ w := by
  have hg : Continuous fun t => M t *ᵥ w := hM.matrix_mulVec continuous_const
  ext i
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).intervalIntegral_comp_comm
    (hg.intervalIntegrable (μ := volume) a b)
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  simp only [mulVec, dotProduct, of_apply]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_mul_const]
  · exact fun j _ => ((hM.matrix_elem i j).intervalIntegrable a b).mul_const _

/-- Helper: entrywise integrals commute with fixed left and right matrix factors. -/
lemma intervalIntegral_conj {k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin n) ℝ)
    (M : ℝ → Matrix (Fin k) (Fin k) ℝ) (hM : Continuous M) (a b : ℝ) :
    (Matrix.of fun i j => ∫ t in a..b, (X * M t * Y) i j) =
      X * (Matrix.of fun i j => ∫ t in a..b, M t i j) * Y := by
  have hMi : ∀ k l, IntervalIntegrable (fun t => M t k l) volume a b :=
    fun k l => (hM.matrix_elem k l).intervalIntegrable a b
  ext i j
  simp only [of_apply, Matrix.mul_apply]
  rw [intervalIntegral.integral_finsetSum fun l _ =>
    (IntervalIntegrable.sum Finset.univ fun c _ => ((hMi c l).const_mul (X i c))).congr
      (fun t _ => by simp [Finset.sum_apply]) |>.mul_const (Y l j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_finsetSum fun c _ =>
    (hMi c l).const_mul (X i c)]
  simp only [intervalIntegral.integral_const_mul]

/-- Helper: an invertible matrix commutes with interval integrals of vector functions. -/
lemma mulVec_intervalIntegral (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (f : ℝ → Fin n → ℝ) (a b : ℝ) :
    M *ᵥ (∫ t in a..b, f t) = ∫ t in a..b, M *ᵥ f t := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap M.mulVecLin
  by_cases hf : IntervalIntegrable f volume a b
  · exact (L.intervalIntegral_comp_comm hf).symm
  · have hMf : ¬ IntervalIntegrable (fun t => M *ᵥ f t) volume a b := by
      intro h
      let L' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap M⁻¹.mulVecLin
      apply hf
      have := (intervalIntegrable_iff.mp h)
      refine intervalIntegrable_iff.mpr ((L'.integrable_comp this).congr ?_)
      refine Filter.Eventually.of_forall fun t => ?_
      simp [L', mulVec_mulVec, Matrix.nonsing_inv_mul _ hM]
    rw [intervalIntegral.integral_undef hf, intervalIntegral.integral_undef hMf, mulVec_zero]

/-- Helper: the dot product of two admissible (`L²`) signals is integrable on `(0, T]`. -/
lemma admissible_dot_integrable {T : ℝ} {u v : ℝ → Fin m → ℝ} (hu : Admissible T u)
    (hv : Admissible T v) : IntegrableOn (fun t => u t ⬝ᵥ v t) (Set.Ioc 0 T) := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun j _ => (hu.eval j).integrable_mul (hv.eval j) (p := 2) (q := 2)

/-- Helper (no book label): `t ↦ y(t) ⬝ w(t)` is continuous on `s` when `y` and `w` are. -/
lemma continuousOn_dotProduct {s : Set ℝ} {y w : ℝ → Fin p → ℝ} (hy : ContinuousOn y s)
    (hw : ContinuousOn w s) : ContinuousOn (fun t => y t ⬝ᵥ w t) s := by
  simp only [dotProduct]
  exact continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hy).mul ((continuous_apply i).comp_continuousOn hw)

/-- Helper (no book label): `t ↦ M(t)v(t)` is continuous on `s` when `M` and `v` are. -/
lemma continuousOn_mulVec {k l : ℕ} {s : Set ℝ} {M : ℝ → Matrix (Fin k) (Fin l) ℝ}
    {v : ℝ → Fin l → ℝ} (hM : ContinuousOn M s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t => M t *ᵥ v t) s :=
  continuousOn_pi.mpr fun i => continuousOn_dotProduct ((continuous_apply i).comp_continuousOn hM)
      hv

/-- Helper (no book label): a signal continuous on `[0, T]` is admissible (`𝒴_T ⊆ 𝒰_T`). -/
lemma admissible_of_continuousOn {T : ℝ} {y : ℝ → Fin p → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 T)) : Admissible T y := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hy
  have htop : MemLp y ⊤ (volume.restrict (Set.Ioc 0 T)) :=
    memLp_top_of_bound ((hy.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      K (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hK t (Set.Ioc_subset_Icc_self ht))
  exact htop.mono_exponent le_top

/-- Dictionary entry `IsPiecewiseContinuous` (book l07 standing assumption (§7.1, before
l07:thm:zi); module `Foundations/Integrals`): `u : [t₀, ∞) → ℝ^ι` is piecewise continuous: in every
bounded interval `[t₀, T]` it is continuous (as a function on `[t₀, ∞)`) except at the points of a
finite set `S`, and at each point of `S` in `[t₀, T]` it has finite one-sided limits (the left limit
only for points `> t₀`). Values of `u` before `t₀` play no role. Such a `u` is bounded and
interval-integrable on every `[t₀, T]`, so the response integrals are genuine. -/
def IsPiecewiseContinuous {ι : Type*} (t₀ : ℝ) (u : ℝ → ι → ℝ) : Prop :=
  ∀ T, ∃ S : Finset ℝ,
    (∀ t ∈ Set.Icc t₀ T, t ∉ S → ContinuousWithinAt u (Set.Ici t₀) t) ∧
    ∀ s ∈ S, s ∈ Set.Icc t₀ T →
      (t₀ < s → ∃ l, Tendsto u (𝓝[<] s) (𝓝 l)) ∧ ∃ r, Tendsto u (𝓝[>] s) (𝓝 r)

/-- Dictionary entry `IsPiecewiseContinuousOn` (book l08 §8.2 opening ("the coefficient matrices
… are assumed piecewise continuous on the interval of interest"), l08:thm:peanobaker,
l08:def:periodic; module `Foundations/Integrals`, next to the approved `IsPiecewiseContinuous`,
which it generalizes from `[t₀, ∞)` and `ℝ^ι`-valued inputs to any set `I` and any topological
codomain, so it covers matrix functions `A(·)`): `f` is piecewise continuous on `I` (an interval in
use): in every bounded window `[a, b]` there is a finite set `S` such that `f` is continuous within
`I` at every point of `I ∩ [a, b]` outside `S`, and at each point of `S` in `I ∩ [a, b]` it has
finite one-sided limits within `I` (vacuous on a side where `I` has no points). Values outside `I`
play no role. On a compact interval this is the usual notion; on a non-compact one it is local (e.g.
`1/t` on `(0, ∞)`). Such an `f` is bounded and interval-integrable on every compact subinterval of
`I`. -/
def IsPiecewiseContinuousOn {E : Type*} [TopologicalSpace E] (I : Set ℝ) (f : ℝ → E) : Prop :=
  ∀ a b : ℝ, ∃ S : Finset ℝ,
    (∀ t ∈ I ∩ Set.Icc a b, t ∉ S → ContinuousWithinAt f I t) ∧
    ∀ s ∈ S, s ∈ I ∩ Set.Icc a b →
      (∃ l, Tendsto f (𝓝[I ∩ Set.Iio s] s) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[I ∩ Set.Ioi s] s) (𝓝 r)

open Set in
/-- Library lemma (used from l08 on): a piecewise continuous function is bounded on
`[a, b] ⊆ I`. -/
theorem IsPiecewiseContinuousOn.exists_bound {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn I f) {a b : ℝ} (hab : Set.Icc a b ⊆ I) :
    ∃ C, ∀ x ∈ Set.Icc a b, |f x| ≤ C := by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine isCompact_Icc.induction_on (p := fun U => ∃ C, ∀ x ∈ U, |f x| ≤ C)
    ⟨0, by simp⟩ (fun U V hUV ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hUV hx)⟩)
    (fun U V ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun x hx => hx.elim
      (fun h => (hC x h).trans (le_max_left _ _)) (fun h => (hD x h).trans (le_max_right _ _))⟩)
    fun x hx => ?_
  have hxI : x ∈ I ∩ Set.Icc a b := ⟨hab hx, hx⟩
  by_cases hxS : x ∈ S
  · obtain ⟨⟨l, hl'⟩, ⟨r, hr'⟩⟩ := hl x hxS hxI
    have h1 : ∀ᶠ y in 𝓝[I ∩ Iio x] x, |f y| < |l| + 1 := by
      filter_upwards [hl'.eventually (Metric.ball_mem_nhds l one_pos)] with y hy
      have := abs_sub_abs_le_abs_sub (f y) l
      rw [Real.dist_eq] at hy; linarith
    have h2 : ∀ᶠ y in 𝓝[I ∩ Ioi x] x, |f y| < |r| + 1 := by
      filter_upwards [hr'.eventually (Metric.ball_mem_nhds r one_pos)] with y hy
      have := abs_sub_abs_le_abs_sub (f y) r
      rw [Real.dist_eq] at hy; linarith
    rw [eventually_nhdsWithin_iff] at h1 h2
    have h := h1.and h2
    set M := max (max (|l| + 1) (|r| + 1)) |f x|
    refine ⟨{y | y ∈ Set.Icc a b ∧ |f y| ≤ M}, ?_, ⟨M, fun y hy => hy.2⟩⟩
    rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [h] with y hy12 hy
    obtain ⟨hy1, hy2⟩ := hy12
    refine ⟨hy, ?_⟩
    rcases lt_trichotomy y x with hyx | rfl | hyx
    · exact (hy1 ⟨hab hy, hyx⟩).le.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact le_max_right _ _
    · exact (hy2 ⟨hab hy, hyx⟩).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hcx : ContinuousWithinAt f (Set.Icc a b) x := (hc x hxI hxS).mono hab
    have h1 : ∀ᶠ y in 𝓝[Set.Icc a b] x, |f y| < |f x| + 1 := by
      filter_upwards [hcx.eventually (Metric.ball_mem_nhds (f x) one_pos)] with y hy
      have := abs_sub_abs_le_abs_sub (f y) (f x)
      rw [Real.dist_eq] at hy; linarith
    exact ⟨{y | |f y| < |f x| + 1}, h1, ⟨|f x| + 1, fun y hy => le_of_lt hy⟩⟩

open Set in
/-- Library lemma (used from l08 on): a piecewise continuous real function is interval integrable
on every `[a, b] ⊆ I`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable {I : Set ℝ} {f : ℝ → ℝ}
    (hf : IsPiecewiseContinuousOn I f) {a b : ℝ} (hab : Set.uIcc a b ⊆ I) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff']
  obtain ⟨C, hC⟩ := hf.exists_bound (a := min a b) (b := max a b) hab
  obtain ⟨S, hc, -⟩ := hf (min a b) (max a b)
  have hS : volume (↑S : Set ℝ) = 0 := S.finite_toSet.measure_zero _
  refine IntegrableOn.congr_set_ae ?_ (sdiff_null_ae_eq_self (s := uIcc a b) hS).symm
  refine ⟨?_, .restrict_of_bounded (C := C) ?_ ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (f := f) (fun x hx => ?_)
      (measurableSet_uIcc.diff S.finite_toSet.measurableSet)
    exact (hc x ⟨hab hx.1, hx.1⟩ hx.2).mono (sdiff_subset.trans hab)
  · exact (measure_mono sdiff_subset).trans_lt measure_Icc_lt_top
  · exact ae_restrict_of_forall_mem (measurableSet_uIcc.diff S.finite_toSet.measurableSet)
      fun x hx => by simpa [Real.norm_eq_abs] using hC x hx.1

/-- Library lemma (used from l08 on): composing with a continuous map preserves piecewise
continuity. -/
theorem IsPiecewiseContinuousOn.comp {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {I : Set ℝ} {f : ℝ → E} (hf : IsPiecewiseContinuousOn I f) {g : E → F} (hg : Continuous g) :
    IsPiecewiseContinuousOn I (g ∘ f) := fun a b => by
  obtain ⟨S, hc, hl⟩ := hf a b
  refine ⟨S, fun t ht hS => hg.continuousAt.comp_continuousWithinAt (hc t ht hS),
    fun s hs hsI => ?_⟩
  obtain ⟨⟨l, hl'⟩, ⟨r, hr'⟩⟩ := hl s hs hsI
  exact ⟨⟨g l, hg.continuousAt.tendsto.comp hl'⟩, ⟨g r, hg.continuousAt.tendsto.comp hr'⟩⟩

/-- Dictionary entry `matIntegral` (book l08:thm:commuting, l08:thm:peanobaker; module
`Foundations/Integrals`, a general integration helper, not LTV-specific): the entrywise oriented
integral `∫_a^b M(s) ds` of a matrix function (as `sampledB`, so no matrix norm is involved). A
junk value unless the entries are interval integrable on `[a, b]`; every use assumes `M` piecewise
continuous on an interval containing `a` and `b`. -/
noncomputable def matIntegral {k l : ℕ} (M : ℝ → Matrix (Fin k) (Fin l) ℝ) (a b : ℝ) :
    Matrix (Fin k) (Fin l) ℝ :=
  Matrix.of fun i j => ∫ s in a..b, M s i j

open Set in
/-- Helper (no book label, l08:pro:commutingcases): if `A(t)` commutes with every `A(s)`, `s`
between `t₀` and `t`, and the entries are interval integrable, then `A(t)` commutes with
`∫_{t₀}^t A`. -/
theorem commute_matIntegral_of_commute {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {t₀ t : ℝ}
    (hint : ∀ i j, IntervalIntegrable (fun s => A s i j) volume t₀ t)
    (hc : ∀ s ∈ uIcc t₀ t, A t * A s = A s * A t) :
    Commute (A t) (matIntegral A t₀ t) := by
  ext i j
  simp only [matIntegral, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun k _ => (hint k j).const_mul _,
    ← intervalIntegral.integral_finsetSum fun k _ => (hint i k).mul_const _]
  refine integral_congr fun s hs => ?_
  have := congrFun (congrFun (hc s hs) i) j
  simpa only [Matrix.mul_apply] using this

/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a dot product with a fixed vector commutes
with interval integration. -/
theorem dotProduct_intervalIntegral {k : ℕ} (v : Fin k → ℝ) {f : ℝ → Fin k → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    v ⬝ᵥ (∫ τ in a..b, f τ) = ∫ τ in a..b, v ⬝ᵥ f τ := by
  have := (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ v)).intervalIntegral_comp_comm hf
  simpa using this.symm

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a continuous real function of a piecewise
continuous function on `[a, b]` is interval integrable on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_comp {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IsPiecewiseContinuousOn (Icc a b) f)
    {g : E → ℝ} (hg : Continuous g) : IntervalIntegrable (fun t => g (f t)) volume a b :=
  (hf.comp hg).intervalIntegrable (by rw [uIcc_of_le hab])

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a continuous `ℝ^k`-valued function of a
piecewise continuous function on `[a, b]` is interval integrable on `[a, b]`. -/
theorem IsPiecewiseContinuousOn.intervalIntegrable_vec {E : Type*} [TopologicalSpace E] {k : ℕ}
    {f : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hf : IsPiecewiseContinuousOn (Icc a b) f)
    {g : E → Fin k → ℝ} (hg : Continuous g) : IntervalIntegrable (fun t => g (f t)) volume a b :=
  have h := fun i => hf.intervalIntegrable_comp hab ((continuous_apply i).comp hg)
  ⟨Integrable.of_eval fun i => (h i).1, Integrable.of_eval fun i => (h i).2⟩

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a function vanishing on `[a, b]` except at
finitely many points has zero integral over `[a, b]`. -/
theorem intervalIntegral_eq_zero_of_eq_zero_off_finset {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (S : Finset ℝ) (hf : ∀ t ∈ Icc a b, t ∉ S → f t = 0) : ∫ t in a..b, f t = 0 := by
  have hS : ∀ᵐ t ∂volume, t ∉ (S : Set ℝ) :=
    (measure_eq_zero_iff_ae_notMem).1 (S.finite_toSet.measure_zero _)
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
  filter_upwards [hS] with t ht htab
  rw [uIoc_of_le hab] at htab
  exact hf t (Ioc_subset_Icc_self htab) ht

open Set in
/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): a nonnegative piecewise continuous function
on `[a, b]`, `a < b`, with zero integral vanishes on `[a, b]` except at finitely many points. -/
theorem IsPiecewiseContinuousOn.eq_zero_of_integral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : IsPiecewiseContinuousOn (Icc a b) g) (h0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hint : ∫ t in a..b, g t = 0) : ∃ S : Finset ℝ, ∀ t ∈ Icc a b, t ∉ S → g t = 0 := by
  obtain ⟨S, hc, -⟩ := hg a b
  refine ⟨S, fun t ht htS => ?_⟩
  have hct : ContinuousWithinAt g (Icc a b) t := hc t ⟨ht, ht⟩ htS
  by_contra hne
  have hpos : 0 < g t := lt_of_le_of_ne (h0 t ht) (Ne.symm hne)
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs =>
      h0 s (Ioc_subset_Icc_self hs)))
    (hg.intervalIntegrable_comp hab.le continuous_id)).1 hint
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
  have hU : {s | g t / 2 < g s} ∈ 𝓝[Icc a b] t :=
    hct (Ioi_mem_nhds (half_lt_self hpos))
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set l := max a (t - ε)
  set r := min b (t + ε)
  have hlr : l < r := by
    simp only [l, r, max_lt_iff, lt_min_iff]
    have := ht.1; have := ht.2
    refine ⟨⟨hab, ?_⟩, ?_, ?_⟩ <;> linarith
  have hJ : ∀ᵐ s ∂volume, s ∉ Ioo l r := by
    filter_upwards [hae] with s hs hsJ
    have hsab : s ∈ Ioc a b := ⟨lt_of_le_of_lt (le_max_left _ _) hsJ.1,
      (hsJ.2.trans_le (min_le_left _ _)).le⟩
    have hball : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [lt_of_le_of_lt (le_max_right a (t - ε)) hsJ.1]
      · linarith [lt_of_lt_of_le hsJ.2 (min_le_right b (t + ε))]
    have := hεU ⟨hball, Ioc_subset_Icc_self hsab⟩
    simp only [mem_ofPred_eq] at this
    have h0' := hs hsab
    simp only [Pi.zero_apply] at h0'
    linarith
  have := (measure_eq_zero_iff_ae_notMem).2 hJ
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith

/-- Helper (no book label, l13:thm:ltv, l14:thm:ltv): `vᵀv ≥ 0`. -/
theorem dotProduct_self_nonneg' {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

open Set in
/-- Helper (no book label, l13:ex:ltvinterval, l14:ex:ltvinterval): a step function
`t ↦ if t < c then P else Q` is piecewise continuous on every set. -/
theorem isPiecewiseContinuousOn_ite_lt {E : Type*} [TopologicalSpace E] (I : Set ℝ) (c : ℝ)
    (P Q : E) : IsPiecewiseContinuousOn I (fun t => if t < c then P else Q) := fun a b => by
  refine ⟨{c}, fun t _ ht => ?_, fun s hs _ => ?_⟩
  · rw [Finset.mem_singleton] at ht
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne ht with h | h
    · refine (continuousAt_const (y := P)).congr ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      exact (ite_eq_left (show s < c from hs)).symm
    · refine (continuousAt_const (y := Q)).congr ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (ite_eq_right (not_lt.2 (show c < s from hs).le)).symm
  · rw [Finset.mem_singleton] at hs
    subst hs
    refine ⟨⟨P, tendsto_const_nhds.congr' ?_⟩, ⟨Q, tendsto_const_nhds.congr' ?_⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_left (show t < s from ht.2)).symm
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_right (not_lt.2 (show s < t from ht.2).le)).symm

end LinearSystems

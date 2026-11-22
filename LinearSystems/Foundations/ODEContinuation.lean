/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Continuation of solutions of autonomous ODEs

For `ẋ = f(x)` with `f` locally Lipschitz on an open set `D` of a finite-dimensional (more
generally, proper) normed space, solutions that are known in advance to stay in a compact set
`K ⊆ D` exist for all forward time.

Mathlib provides local existence (Picard–Lindelöf, `IsPicardLindelof`) and uniqueness
(`ODE_solution_unique_of_mem_Icc_right`). This file adds:

* `exists_forall_mem_exists_solution_Icc`: a local existence time `ε > 0` that is uniform over
  initial points in a compact `K ⊆ D`;
* `eqOn_Icc_of_locallyLipschitzOn`, `eqOn_Ici_of_locallyLipschitzOn`: uniqueness on `[a, b]` and
  `[0, ∞)` for locally Lipschitz `f` and solutions inside `D`;
* `exists_solution_Ici_of_forall_mem_compact` (**continuation**): if every solution from `x₀` on
  every `[0, T]` stays in a compact `K ⊆ D`, then a solution exists on `[0, ∞)`, in `K`;
* `exists_extension_Ici_of_forall_mem_compact`: under the same a-priori bound, any solution on
  `[0, T)` extends, uniquely, to one on `[0, ∞)`;
* `exists_solution_Ici_of_isCompact_sublevel`: if `V` is differentiable on `D` with
  `V'(x) f(x) ≤ 0` and the sublevel set `{x ∈ D | V x ≤ c}` is compact, then from every point of
  it a solution exists on `[0, ∞)` and every solution stays in it.

## Implementation notes

Library theorems (no book label): the ODE theory that the proofs of `l09:thm:stable`,
`l09:thm:as` and `l09:thm:es` need, and that the book assumes.

DECISION: solutions are written out as `∀ t ∈ I, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) I t`,
which is `IsODESolutionOn f D I x` (`Model/Linearization`) unfolded; `Foundations` may not import
`Model` (layering), so the bridges to `IsODESolutionOn` live in `Stability/Lyapunov`.

DECISION: the continuation theorem takes an *a-priori* bound — every solution from `x₀` on every
`[0, T]` stays in `K` — not merely one solution on `[0, T)` that stays in `K`. The weaker
hypothesis does not imply global existence: for `ẋ = 1` on `D = (-1, 1)`, `x(t) = t` stays in
`K = [0, 1/2]` on `[0, 1/2)` but no solution in `D` reaches `t = 1`. The Lyapunov arguments supply
the a-priori bound from `V̇ ≤ 0`.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace LinearSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Local existence -/

/-- Picard–Lindelöf with the solution confined to the ball on which the hypotheses hold: if
`‖f‖ ≤ L` and `f` is `K`-Lipschitz on `closedBall p a`, and `L ε ≤ a`, then `ẋ = f(x)`,
`x(t₀) = p` has a solution on `[t₀, t₀ + ε]` with values in `closedBall p a`. -/
theorem exists_solution_Icc_mem_closedBall [CompleteSpace E] {f : E → E} {p : E}
    {a L K : ℝ≥0} (hb : ∀ x ∈ closedBall p a, ‖f x‖ ≤ L)
    (hl : LipschitzOnWith K f (closedBall p a)) {t₀ ε : ℝ} (hε : 0 ≤ ε)
    (hm : (L : ℝ) * ε ≤ a) :
    ∃ y : ℝ → E, y t₀ = p ∧ ∀ t ∈ Icc t₀ (t₀ + ε),
      y t ∈ closedBall p a ∧ HasDerivWithinAt y (f (y t)) (Icc t₀ (t₀ + ε)) t := by
  set t0 : Icc t₀ (t₀ + ε) := ⟨t₀, left_mem_Icc.2 (by linarith)⟩
  have hpl : IsPicardLindelof (fun _ => f) t0 p a 0 L K :=
    IsPicardLindelof.of_time_independent hb hl (by simpa [t0, max_eq_left hε] using hm)
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, fun t ht => ⟨α.compProj_mem_closedBall hpl.mul_max_le, ?_⟩⟩
  · rw [ODE.FunSpace.compProj_of_mem t0.2]
    exact ODE.FunSpace.apply_of_zero α
  · apply ODE.hasDerivWithinAt_picard_Icc t0.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ => α.compProj_mem_closedBall hpl.mul_max_le) p ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Uniform local existence over a compact set: for `f` locally Lipschitz on the open `D` and
`K ⊆ D` compact, there is `ε > 0` such that from every `p ∈ K`, at every initial time `t₀`,
`ẋ = f(x)` has a solution on `[t₀, t₀ + ε]` inside `D`. -/
theorem exists_forall_mem_exists_solution_Icc [ProperSpace E] {f : E → E} {D K : Set E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ ε > (0 : ℝ), ∀ p ∈ K, ∀ t₀ : ℝ, ∃ y : ℝ → E, y t₀ = p ∧ ∀ t ∈ Icc t₀ (t₀ + ε),
      y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Icc t₀ (t₀ + ε)) t := by
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD hKD
  have hC : IsCompact (cthickening δ K) :=
    isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening
  obtain ⟨Lip, hLip⟩ := (hf.mono hδD).exists_lipschitzOnWith_of_compact hC
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hf.mono hδD).continuousOn
  set L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  set a : ℝ≥0 := ⟨δ, hδ.le⟩
  have hL : (0 : ℝ) ≤ L := L.2
  refine ⟨δ / (L + 1), by positivity, fun p hp t₀ => ?_⟩
  have hball : closedBall p a ⊆ cthickening δ K := closedBall_subset_cthickening hp δ
  obtain ⟨y, hy0, hy⟩ := exists_solution_Icc_mem_closedBall (f := f) (p := p) (a := a) (L := L)
    (fun x hx => (hM x (hball hx)).trans (le_max_left _ _)) (hLip.mono hball) (t₀ := t₀)
    (ε := δ / (L + 1)) (by positivity) (by
      change (L : ℝ) * (δ / (L + 1)) ≤ δ
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith)
  exact ⟨y, hy0, fun t ht => ⟨hδD (hball (hy t ht).1), (hy t ht).2⟩⟩

/-! ### Uniqueness -/

/-- Uniqueness on `[a, b]`: two solutions of `ẋ = f(x)` inside `D` on `[a, b]`, with `f` locally
Lipschitz on `D`, that agree at `a` agree on `[a, b]`. -/
theorem eqOn_Icc_of_locallyLipschitzOn {f : E → E} {D : Set E} (hf : LocallyLipschitzOn D f)
    {a b : ℝ} {x y : ℝ → E}
    (hx : ∀ t ∈ Icc a b, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Icc a b) t)
    (h0 : x a = y a) : EqOn x y (Icc a b) := by
  have hxc : ContinuousOn x (Icc a b) := fun s hs => (hx s hs).2.continuousWithinAt
  have hyc : ContinuousOn y (Icc a b) := fun s hs => (hy s hs).2.continuousWithinAt
  set K := x '' Icc a b ∪ y '' Icc a b
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  have hKD : K ⊆ D := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact (hx s hs).1
    · exact (hy s hs).1
  obtain ⟨C, hC⟩ := (hf.mono hKD).exists_lipschitzOnWith_of_compact hK
  have hnhds : ∀ s ∈ Ico a b, Icc a b ∈ 𝓝[≥] s := fun s hs =>
    mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hs.2, fun u hu => ⟨hs.1.trans hu.2, hu.1.le⟩⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => K)
    (fun _ _ => hC) hxc
    (fun s hs => (hx s (Ico_subset_Icc_self hs)).2.mono_of_mem_nhdsWithin (hnhds s hs))
    (fun s hs => Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩) hyc
    (fun s hs => (hy s (Ico_subset_Icc_self hs)).2.mono_of_mem_nhdsWithin (hnhds s hs))
    (fun s hs => Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) h0

/-- A solution on `[a, b]` restricts to a solution on `[a', b'] ⊆ [a, b]`. -/
theorem solution_Icc_mono {f : E → E} {D : Set E} {a b a' b' : ℝ} {x : ℝ → E}
    (hx : ∀ t ∈ Icc a b, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a b) t)
    (h : Icc a' b' ⊆ Icc a b) :
    ∀ t ∈ Icc a' b', x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a' b') t :=
  fun t ht => ⟨(hx t (h ht)).1, (hx t (h ht)).2.mono h⟩

/-- Uniqueness on `[0, ∞)`: two solutions of `ẋ = f(x)` inside `D` on `[0, ∞)`, with `f` locally
Lipschitz on `D`, that agree at `0` agree on `[0, ∞)`. -/
theorem eqOn_Ici_of_locallyLipschitzOn {f : E → E} {D : Set E} (hf : LocallyLipschitzOn D f)
    {x y : ℝ → E}
    (hx : ∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t)
    (hy : ∀ t ∈ Ici (0 : ℝ), y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Ici 0) t)
    (h0 : x 0 = y 0) : EqOn x y (Ici 0) := fun _ hT =>
  eqOn_Icc_of_locallyLipschitzOn hf
    (fun t ht => ⟨(hx t ht.1).1, (hx t ht.1).2.mono Icc_subset_Ici_self⟩)
    (fun t ht => ⟨(hy t ht.1).1, (hy t ht.1).2.mono Icc_subset_Ici_self⟩) h0
    ⟨hT, le_rfl⟩

/-! ### Continuation -/

/-- Gluing a solution on `[0, T]` with a solution on `[T, T + ε]` that starts where the first one
ends gives a solution on `[0, T + ε]`. -/
theorem solution_Icc_glue {f : E → E} {D : Set E} {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    {x y : ℝ → E}
    (hx : ∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t)
    (hy : ∀ t ∈ Icc T (T + ε), y t ∈ D ∧ HasDerivWithinAt y (f (y t)) (Icc T (T + ε)) t)
    (hxy : y T = x T) :
    ∀ t ∈ Icc 0 (T + ε), (fun s => if s ≤ T then x s else y s) t ∈ D ∧
      HasDerivWithinAt (fun s => if s ≤ T then x s else y s)
        (f ((fun s => if s ≤ T then x s else y s) t)) (Icc 0 (T + ε)) t := by
  set z : ℝ → E := fun s => if s ≤ T then x s else y s
  have hzx : ∀ s ∈ Icc 0 T, z s = x s := fun s hs => by simp [z, hs.2]
  have hzy : ∀ s ∈ Icc T (T + ε), z s = y s := fun s hs => by
    by_cases h : s ≤ T
    · have : s = T := le_antisymm h hs.1
      subst this
      simp [z, hxy]
    · simp [z, h]
  have hunion : Icc 0 (T + ε) = Icc 0 T ∪ Icc T (T + ε) :=
    (Icc_union_Icc_eq_Icc hT (by linarith)).symm
  intro t ht
  rcases lt_trichotomy t T with htT | rfl | htT
  · have ht' : t ∈ Icc 0 T := ⟨ht.1, htT.le⟩
    refine ⟨by rw [hzx t ht']; exact (hx t ht').1, ?_⟩
    rw [hzx t ht']
    refine ((hx t ht').2.congr hzx (hzx t ht')).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, htT, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩
  · have ht' : t ∈ Icc 0 t := ⟨ht.1, le_rfl⟩
    have ht'' : t ∈ Icc t (t + ε) := ⟨le_rfl, by linarith⟩
    refine ⟨by rw [hzx t ht']; exact (hx t ht').1, ?_⟩
    rw [hunion]
    have h1 := (hx t ht').2.congr hzx (hzx t ht')
    have h2 := (hy t ht'').2.congr hzy (hzy t ht'')
    rw [← hzx t ht'] at h1
    rw [← hzy t ht''] at h2
    exact h1.union h2
  · have ht' : t ∈ Icc T (T + ε) := ⟨htT.le, ht.2⟩
    refine ⟨by rw [hzy t ht']; exact (hy t ht').1, ?_⟩
    rw [hzy t ht']
    refine ((hy t ht').2.congr hzy (hzy t ht')).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Ioi T, isOpen_Ioi, htT, fun u hu => ⟨hu.1.le, hu.2.2⟩⟩

/-- **Continuation of solutions confined to a compact set.** Let `f` be locally Lipschitz on the
open `D` and `K ⊆ D` compact, `x₀ ∈ K`, and suppose the a-priori bound: every solution of
`ẋ = f(x)`, `x(0) = x₀` inside `D` on any `[0, T]` stays in `K`. Then a solution exists on
`[0, ∞)`, with values in `K`. (It is unique: `eqOn_Ici_of_locallyLipschitzOn`.) -/
theorem exists_solution_Ici_of_forall_mem_compact [ProperSpace E] {f : E → E} {D K : Set E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hK : IsCompact K) (hKD : K ⊆ D) {x₀ : E}
    (hx₀ : x₀ ∈ K)
    (hconf : ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, x t ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ), x t ∈ K ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t := by
  obtain ⟨ε, hε, hloc⟩ := exists_forall_mem_exists_solution_Icc hD hf hK hKD
  -- solutions on `[0, (k + 1) ε]` for every `k`
  have hstep : ∀ k : ℕ, ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 ((k + 1) * ε),
      x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 ((k + 1) * ε)) t := by
    intro k
    induction k with
    | zero =>
      obtain ⟨y, hy0, hy⟩ := hloc x₀ hx₀ 0
      exact ⟨y, hy0, by simpa using hy⟩
    | succ k ih =>
      obtain ⟨x, hx0, hx⟩ := ih
      have hT : (0 : ℝ) ≤ (k + 1) * ε := by positivity
      have hxK : x ((k + 1) * ε) ∈ K := hconf _ hT x hx0 hx _ ⟨hT, le_rfl⟩
      obtain ⟨y, hy0, hy⟩ := hloc _ hxK ((k + 1) * ε)
      refine ⟨fun s => if s ≤ (k + 1) * ε then x s else y s, by simp [hT, hx0], ?_⟩
      have hk : ((k + 1 : ℕ) + 1 : ℝ) * ε = (k + 1) * ε + ε := by push_cast; ring
      rw [hk]
      exact solution_Icc_glue hT hε.le hx hy hy0
  -- hence on every `[0, T]`
  have hall : ∀ T : ℝ, 0 ≤ T → ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T,
      x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t := by
    intro T hT
    obtain ⟨k, hk⟩ := exists_nat_gt (T / ε)
    obtain ⟨x, hx0, hx⟩ := hstep k
    refine ⟨x, hx0, solution_Icc_mono hx (Icc_subset_Icc le_rfl ?_)⟩
    have := (div_lt_iff₀ hε).1 hk
    nlinarith
  choose! sol hsol0 hsol using hall
  -- any two of them agree where both are defined
  have hagree : ∀ T₁ T₂ : ℝ, 0 ≤ T₁ → 0 ≤ T₂ → ∀ t ∈ Icc 0 (min T₁ T₂), sol T₁ t = sol T₂ t := by
    intro T₁ T₂ h₁ h₂
    exact eqOn_Icc_of_locallyLipschitzOn hf
      (solution_Icc_mono (hsol T₁ h₁) (Icc_subset_Icc le_rfl (min_le_left _ _)))
      (solution_Icc_mono (hsol T₂ h₂) (Icc_subset_Icc le_rfl (min_le_right _ _)))
      ((hsol0 T₁ h₁).trans (hsol0 T₂ h₂).symm)
  set z : ℝ → E := fun t => sol (t + 1) t
  have hz : ∀ T, 0 ≤ T → ∀ s ∈ Icc 0 T, z s = sol T s := fun T hT s hs =>
    hagree (s + 1) T (by linarith [hs.1]) hT s ⟨hs.1, le_min (by linarith) hs.2⟩
  refine ⟨z, ?_, fun t ht => ?_⟩
  · rw [hz 1 zero_le_one 0 ⟨le_rfl, zero_le_one⟩, hsol0 1 zero_le_one]
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith [mem_Ici.1 ht]
  have htm : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
  have hD' := hsol (t + 1) ht1 t htm
  refine ⟨?_, ?_⟩
  · rw [hz (t + 1) ht1 t htm]
    exact hconf (t + 1) ht1 _ (hsol0 _ ht1) (hsol _ ht1) t htm
  · rw [hz (t + 1) ht1 t htm]
    refine (hD'.2.congr (hz (t + 1) ht1) (hz (t + 1) ht1 t htm)).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp,
      fun u hu => ⟨hu.2, hu.1.le⟩⟩

/-- **Extension.** Under the a-priori bound of `exists_solution_Ici_of_forall_mem_compact`, every
solution on `[0, T)` from `x₀` extends to a solution on `[0, ∞)` that stays in `K` (in particular
in `D`); the extension is unique (`eqOn_Ici_of_locallyLipschitzOn`). -/
theorem exists_extension_Ici_of_forall_mem_compact [ProperSpace E] {f : E → E} {D K : Set E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hK : IsCompact K) (hKD : K ⊆ D) {x₀ : E}
    (hx₀ : x₀ ∈ K)
    (hconf : ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, x t ∈ K)
    {T : ℝ} {x : ℝ → E} (hx0 : x 0 = x₀)
    (hx : ∀ t ∈ Ico 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ico 0 T) t) :
    ∃ y : ℝ → E, (∀ t ∈ Ici (0 : ℝ), y t ∈ K ∧ HasDerivWithinAt y (f (y t)) (Ici 0) t) ∧
      EqOn y x (Ico 0 T) := by
  obtain ⟨y, hy0, hy⟩ := exists_solution_Ici_of_forall_mem_compact hD hf hK hKD hx₀ hconf
  refine ⟨y, hy, fun t ht => ?_⟩
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact eqOn_Icc_of_locallyLipschitzOn hf
    (fun s hs => ⟨hKD (hy s hs.1).1, (hy s hs.1).2.mono Icc_subset_Ici_self⟩)
    (fun s hs => ⟨(hx s (hsub hs)).1, (hx s (hsub hs)).2.mono hsub⟩) (hy0.trans hx0.symm)
    ⟨ht.1, le_rfl⟩

/-! ### Sublevel sets of a nonincreasing function -/

/-- Along a solution inside the open `D` on `[a, b]`, a function `V` differentiable on `D` with
`V'(x) f(x) ≤ 0` on `D` is nonincreasing. -/
theorem antitoneOn_comp_solution_Icc {f : E → E} {D : Set E} {V : E → ℝ} (hD : IsOpen D)
    (hV : DifferentiableOn ℝ V D) (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0) {a b : ℝ}
    {x : ℝ → E} (hx : ∀ t ∈ Icc a b, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc a b) t) :
    AntitoneOn (fun t => V (x t)) (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => V (x s))
      (fderiv ℝ V (x t) (f (x t))) (Icc a b) t := fun t ht =>
    ((hV.differentiableAt (hD.mem_nhds (hx t ht).1)).hasFDerivAt).comp_hasDerivWithinAt t
      (hx t ht).2
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => fderiv ℝ V (x t) (f (x t)))
    (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · exact (hd t (interior_subset ht)).mono interior_subset
  · exact hVdot _ (hx t (interior_subset ht)).1

/-- **Existence from a compact sublevel set.** Let `f` be locally Lipschitz on the open `D` and
`V` differentiable on `D` with `V'(x) f(x) ≤ 0` on `D`, and suppose `S = {x ∈ D | V x ≤ c}` is
compact. Then from every `x₀ ∈ S` a solution of `ẋ = f(x)` exists on `[0, ∞)`, and every solution
inside `D` on `[0, ∞)` from `x₀` stays in `S` (so `S` is positively invariant). -/
theorem exists_solution_Ici_of_isCompact_sublevel [ProperSpace E] {f : E → E} {D : Set E}
    {V : E → ℝ} {c : ℝ} (hD : IsOpen D) (hf : LocallyLipschitzOn D f)
    (hV : DifferentiableOn ℝ V D) (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    (hS : IsCompact {x ∈ D | V x ≤ c}) {x₀ : E} (hx₀ : x₀ ∈ D) (hc : V x₀ ≤ c) :
    (∃ x : ℝ → E, x 0 = x₀ ∧
      ∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t) ∧
    ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Ici 0) t) →
      ∀ t ∈ Ici (0 : ℝ), x t ∈ D ∧ V (x t) ≤ c := by
  have hconf : ∀ T, 0 ≤ T → ∀ x : ℝ → E, x 0 = x₀ →
      (∀ t ∈ Icc 0 T, x t ∈ D ∧ HasDerivWithinAt x (f (x t)) (Icc 0 T) t) →
      ∀ t ∈ Icc 0 T, x t ∈ {x ∈ D | V x ≤ c} := by
    intro T hT x hx0 hx t ht
    refine ⟨(hx t ht).1, ?_⟩
    have := antitoneOn_comp_solution_Icc hD hV hVdot hx ⟨le_rfl, hT⟩ ht ht.1
    simp only [hx0] at this
    linarith
  refine ⟨?_, fun x hx0 hx t ht => ?_⟩
  · obtain ⟨x, hx0, hx⟩ := exists_solution_Ici_of_forall_mem_compact hD hf hS
      (fun _ h => h.1) ⟨hx₀, hc⟩ hconf
    exact ⟨x, hx0, fun t ht => ⟨(hx t ht).1.1, (hx t ht).2⟩⟩
  · exact hconf t ht x hx0
      (fun s hs => ⟨(hx s hs.1).1, (hx s hs.1).2.mono Icc_subset_Ici_self⟩) t ⟨ht, le_rfl⟩

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Stability.Lyapunov

/-!
# ω-limit points and LaSalle's invariance principle

For `ẋ = f(x)` with `f` locally Lipschitz on an open `D ⊆ ℝⁿ`, and a solution on `[0, ∞)` that
stays in a compact `Ω ⊆ D`:

* `exists_omegaLimit_point`: the solution has an ω-limit point `p ∈ Ω`: `x(tₖ) → p` along times
  `tₖ → ∞`;
* `tendsto_shift_of_solution` (**the ω-limit set is invariant**): if `x(tₖ) → y(0)` for a solution
  `y` that also stays in `Ω`, then `x(tₖ + s) → y(s)` for every `s ≥ 0` (continuous dependence on
  the initial state, by Grönwall's inequality). So the solution from an ω-limit point stays in the
  ω-limit set;
* `tendsto_zero_of_invariance` (**LaSalle's invariance principle**): if moreover `V` is
  continuously differentiable and positive definite on `D` with `V̇ ≤ 0`, `Ω` is positively
  invariant, and no solution other than `0` keeps `V̇ = 0` for all `t ≥ 0`, the solution
  converges to the origin;
* `lasalle_invariance` (`l09:thm:lasalle`): LaSalle's theorem (asymptotic stability, region of
  attraction, global asymptotic stability);
* `isAsymptoticallyStable_linear_iff_lasalle` (`l10:thm:lasalle`): LaSalle for `ẋ = Ax` with a
  Lyapunov equation `AᵀP + PA = -Q`, `Q ≥ 0`.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). The ω-limit material (formerly
`Stability/OmegaLimit`) and the two LaSalle theorems (formerly in `Stability/Lyapunov`) were
collected here (no statement changes).

The ω-limit theorems are library theorems, no book labels: they prove `l09:thm:lasalle`. The book
states LaSalle's principle without proof. The
ω-limit set is not named as a set: the proof uses one ω-limit point `p`. `V` is constant (equal to
`lim V(x(t))`) along the solution from `p`, so `V̇ = 0` there and `p = 0`.

DECISION: in `tendsto_zero_of_invariance`, positive invariance of `Ω` is spelled out (existence on
`[0, ∞)` from every point of `Ω`, every such solution stays in `Ω`) rather than written as
`IsPosInvariantSet` (`Stability/Lyapunov`): the statement predates this module, whose former home
could not import `Stability/Lyapunov`, and is kept unchanged.
-/

open Set Filter Topology Matrix MeasureTheory intervalIntegral
open scoped Matrix

namespace LinearSystems

variable {n : ℕ}


/-- A solution on `[0, ∞)` that stays in a compact `Ω` has an ω-limit point `p ∈ Ω`:
`x(tₖ) → p` along the times `tₖ = φ(k) → ∞`, `φ` strictly increasing. -/
theorem exists_omegaLimit_point {Ω : Set (Fin n → ℝ)} (hΩ : IsCompact Ω) {x : ℝ → Fin n → ℝ}
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω) :
    ∃ p ∈ Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => x (φ k)) atTop (𝓝 p) :=
  hΩ.tendsto_subseq (x := fun k : ℕ => x k) fun k => hxΩ k (Nat.cast_nonneg k)

/-- **Invariance of ω-limit sets (continuous dependence).** Let `f` be locally Lipschitz on `D`,
`Ω ⊆ D` compact, and `x`, `y` solutions on `[0, ∞)` that stay in `Ω`. If `x(tₖ) → y(0)` with
`tₖ ≥ 0`, then `x(tₖ + s) → y(s)` for every `s ≥ 0`. -/
theorem tendsto_shift_of_solution {f : (Fin n → ℝ) → Fin n → ℝ} {D Ω : Set (Fin n → ℝ)}
    (hf : LocallyLipschitzOn D f) (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D) {x y : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω)
    (hy : IsODESolutionOn f D (Ici 0) y) (hyΩ : ∀ t, 0 ≤ t → y t ∈ Ω) {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hconv : Tendsto (fun k => x (u k)) atTop (𝓝 (y 0))) {s : ℝ}
    (hs : 0 ≤ s) : Tendsto (fun k => x (u k + s)) atTop (𝓝 (y s)) := by
  obtain ⟨K, hK⟩ := (hf.mono hΩD).exists_lipschitzOnWith_of_compact hΩ
  have hbound : ∀ k, dist (x (u k + s)) (y s) ≤ dist (x (u k)) (y 0) * Real.exp (K * s) := by
    intro k
    have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun r => x (u k + r)) (f (x (u k + t))) (Ici 0) t := by
      intro t ht
      have h1 := (hx (u k + t) (mem_Ici.2 (by linarith [hu k]))).2
      have h2 : HasDerivWithinAt (fun r => u k + r) 1 (Ici 0) t :=
        ((hasDerivAt_id t).const_add (u k)).hasDerivWithinAt
      have h3 := h1.scomp t h2 fun r hr => mem_Ici.2 (by linarith [hu k, mem_Ici.1 hr])
      rw [one_smul] at h3
      exact h3
    have hdy : ∀ t, 0 ≤ t → HasDerivWithinAt y (f (y t)) (Ici 0) t :=
      fun t ht => (hy t (mem_Ici.2 ht)).2
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => Ω) (K := K)
      (a := 0) (b := s) (f := fun r => x (u k + r)) (g := y) (δ := dist (x (u k)) (y 0))
      (fun _ _ => hK)
      (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1))
      (fun t ht => hxΩ _ (by linarith [hu k, ht.1]))
      (fun t ht => (hdy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hdy t ht.1).mono (Ici_subset_Ici.2 ht.1))
      (fun t ht => hyΩ t ht.1) (by simp) s ⟨hs, le_rfl⟩
    simpa using this
  have h0 : Tendsto (fun k => dist (x (u k)) (y 0) * Real.exp (K * s)) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 hconv).mul_const (Real.exp (K * s))
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hbound h0)

/-- **LaSalle's invariance principle.** Let `f` be locally Lipschitz on the open `D`, `V`
continuously differentiable on `D` with `V(0) = 0`, `V > 0` on `D \ {0}` and `V̇ ≤ 0` on `D`, and
suppose that the only solution on `[0, ∞)` with `V̇(x(t)) = 0` for all `t ≥ 0` is `x ≡ 0`. Let
`Ω ⊆ D` be compact and positively invariant. Then every solution on `[0, ∞)` starting in `Ω`
converges to the origin. -/
theorem tendsto_zero_of_invariance {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D)
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Ici 0) x →
      (∀ t, 0 ≤ t → fderiv ℝ V (x t) (f (x t)) = 0) → ∀ t, 0 ≤ t → x t = 0)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D)
    (hΩinv : ∀ p ∈ Ω, (∃ y, IsODESolutionOn f D (Ici 0) y ∧ y 0 = p) ∧
      ∀ y, IsODESolutionOn f D (Ici 0) y → y 0 = p → ∀ t, 0 ≤ t → y t ∈ Ω)
    {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn f D (Ici 0) x) (hx0 : x 0 ∈ Ω) :
    Tendsto x atTop (𝓝 0) := by
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hVc : ContinuousOn V D := hV.continuousOn
  have hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω := (hΩinv _ hx0).2 x hx rfl
  have hVnn : ∀ y ∈ D, 0 ≤ V y := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h
    · exact hV0.ge
    · exact (hVpos y hy h).le
  have hanti := antitoneOn_comp_of_isODESolutionOn hD hVd hVdot hx
  -- `V(x(t))` decreases to a limit `c`
  set ψ : ℝ → ℝ := fun t => V (x (max t 0))
  have hψ : Antitone ψ := fun a b hab =>
    hanti (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
  have hbdd : BddBelow (range ψ) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hVnn _ (hΩD (hxΩ _ (le_max_right _ _)))⟩
  set c := ⨅ t, ψ t
  have hc : Tendsto (fun t => V (x t)) atTop (𝓝 c) :=
    (tendsto_atTop_ciInf hψ hbdd).congr' (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp [ψ, max_eq_left ht])
  -- an ω-limit point `p` and the solution `y` from it
  obtain ⟨p, hp, φ, hφ, hlim⟩ := exists_omegaLimit_point hΩ hxΩ
  have hu_top : Tendsto (fun k => (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨⟨y, hy, hy0⟩, hyinv⟩ := hΩinv p hp
  have hyΩ := hyinv y hy hy0
  -- `V` is constant, equal to `c`, along `y`
  have hVy : ∀ s, 0 ≤ s → V (y s) = c := by
    intro s hs
    have h1 := tendsto_shift_of_solution hf hΩ hΩD hx hxΩ hy hyΩ (u := fun k => (φ k : ℝ))
      (fun k => Nat.cast_nonneg _) (by rw [hy0]; exact hlim) hs
    have h2 := ((hVc.continuousAt (hD.mem_nhds (hΩD (hyΩ s hs)))).tendsto).comp h1
    have h3 := hc.comp (tendsto_atTop_add_const_right _ s hu_top)
    exact tendsto_nhds_unique h2 h3
  have hdot : ∀ s, 0 ≤ s → fderiv ℝ V (y s) (f (y s)) = 0 := by
    intro s hs
    have hd := hasDerivWithinAt_comp_of_isODESolutionOn hD hVd hy (mem_Ici.2 hs)
    have hd0 : HasDerivWithinAt (fun r => V (y r)) 0 (Ici 0) s :=
      (hasDerivWithinAt_const s (Ici (0 : ℝ)) c).congr (fun r hr => hVy r hr) (hVy s hs)
    exact (uniqueDiffOn_Ici 0 s (mem_Ici.2 hs)).eq_deriv _ hd hd0
  have hp0 : p = 0 := by rw [← hy0]; exact hZ y hy hdot 0 le_rfl
  have hc0 : c = 0 := by rw [← hVy 0 le_rfl, hy0, hp0, hV0]
  rw [hc0] at hc
  -- `V(x(t)) → 0` forces `x(t) → 0` on the compact `Ω`
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set A := Ω ∩ {y | η ≤ ‖y‖}
  have hA : IsCompact A := hΩ.inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨m, hm, hmA⟩ := exists_pos_le_of_isCompact hA (hVc.mono fun z hz => hΩD hz.1)
    fun z hz => hVpos z (hΩD hz.1) (by
      rintro rfl
      have := hz.2
      simp only [mem_ofPred_eq, norm_zero] at this
      linarith)
  filter_upwards [hc (Iio_mem_nhds hm), eventually_ge_atTop 0] with t ht ht0
  rw [dist_zero_right]
  by_contra hge
  replace hge : η ≤ ‖x t‖ := le_of_not_gt hge
  exact absurd (hmA _ ⟨hxΩ t ht0, hge⟩) (not_le.2 (mem_Iio.1 ht))

/-- `l09:thm:lasalle` Let `D`, `f` be as in `l09:thm:stable` and `V : D → ℝ` continuously
differentiable and positive definite on `D` with `V̇ ≤ 0` on `D`, and suppose no solution other
than `x ≡ 0` remains for all `t ≥ 0` in `{x ∈ D : V̇(x) = 0}`. Then (i) the origin is
asymptotically stable; (ii) every solution starting in a compact positively invariant
`Ω ⊆ D` converges to the origin, so `Ω` lies in the region of attraction; (iii) if `D = ℝⁿ` and
`V` is radially unbounded, the origin is globally asymptotically stable.
DECISION: "remains for all `t ≥ 0` in the set" is a solution on `[0, ∞)` with `V̇(x(t)) = 0` for
all `t ≥ 0`; "other than `x ≡ 0`": it vanishes for all `t ≥ 0`.
The book states this result without proof (it cites LaSalle's invariance principle); proved here
from `tendsto_zero_of_invariance` (above: ω-limit points and their invariance by
continuous dependence). -/
theorem lasalle_invariance (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hV : ContDiffOn ℝ 1 V D) (hVpd : IsPosDefFun D V) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hZ : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x →
      (∀ t, 0 ≤ t → lieDeriv V f (x t) = 0) → ∀ t, 0 ≤ t → x t = 0) :
    IsAsymptoticallyStable f D ∧
    (∀ Ω : Set (Fin n → ℝ), IsCompact Ω → Ω ⊆ D → IsPosInvariantSet f D Ω →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0)) ∧
      Ω ⊆ regionOfAttraction f D) ∧
    (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStable f D) := by
  obtain ⟨-, hV0, hVpos⟩ := hVpd
  have hii : ∀ Ω : Set (Fin n → ℝ), IsCompact Ω → Ω ⊆ D → IsPosInvariantSet f D Ω →
      (∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0)) ∧ Ω ⊆ regionOfAttraction f D := by
    intro Ω hΩ hΩD hinv
    have hconv : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn f D (Set.Ici 0) x → x 0 ∈ Ω →
        Tendsto x atTop (𝓝 0) := fun x hx hx0 =>
      tendsto_zero_of_invariance hD hf hV hV0 hVpos hVdot hZ hΩ hΩD hinv.2 hx hx0
    exact ⟨hconv, fun x₀ hx₀ => ⟨(hinv.2 x₀ hx₀).1, fun x hx hx0 =>
      hconv x hx (by rw [hx0]; exact hx₀)⟩⟩
  have hAS : IsAsymptoticallyStable f D := by
    refine ⟨isLyapunovStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot, ?_⟩
    obtain ⟨r, δ, hδ, -, -, Ω, hΩc, hΩD, -, hball, htrap⟩ :=
      exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot one_pos
    refine ⟨δ, hδ, fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 => ?_⟩⟩
    have := tendsto_zero_of_invariance hD hf hV hV0 hVpos hVdot hZ hΩc hΩD htrap hx
      (by rw [hx0]; exact hball x₀ hx₀)
    simpa [Function.comp_def] using (continuous_sqrt_dotProduct.tendsto (0 : Fin n → ℝ)).comp this
  refine ⟨hAS, hii, ?_⟩
  rintro rfl hRU
  refine ⟨hAS, Set.eq_univ_of_forall fun x₀ => ?_⟩
  have hVd : DifferentiableOn ℝ V Set.univ := hV.differentiableOn one_ne_zero
  have hVc : Continuous V := continuousOn_univ.1 hV.continuousOn
  obtain ⟨R, hR⟩ := hRU (V x₀ + 1)
  set S := {x ∈ (Set.univ : Set (Fin n → ℝ)) | V x ≤ V x₀}
  have hS : IsCompact S := (isCompact_sqrt_dotProduct_le R).of_isClosed_subset
    (isClosed_univ.inter (isClosed_le hVc continuous_const)) fun x hx => by
      by_contra h
      have := hR x (le_of_lt (lt_of_not_ge h))
      linarith [hx.2]
  exact (hii S hS (Set.subset_univ _)
    (isPosInvariantSet_of_isCompact_sublevel isOpen_univ hf hVd hVdot hS)).2
      ⟨Set.mem_univ _, le_rfl⟩

/-- Helper (no book label, l10:thm:lasalle): `xᵀ(AᵀP + PA)x = 2(Ax)ᵀPx` for `P = Pᵀ`. -/
lemma dotProduct_lyap_mulVec (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) = 2 * ((A *ᵥ x) ⬝ᵥ (P *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Aᵀ,
    vecMul_transpose, dotProduct_mulVec x P (A *ᵥ x), ← mulVec_transpose, hP,
    dotProduct_comm (P *ᵥ x)]
  ring

/-- Helper (no book label, l10:thm:lasalle): `t ↦ cos(bt)u - sin(bt)v` solves `ẋ = Ax` when
`Au = -bv` and `Av = bu`. -/
lemma isODESolutionOn_eigen_rotation (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ) (u v : Fin n → ℝ)
    (hu : A *ᵥ u = -(b • v)) (hv : A *ᵥ v = b • u) :
    IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0)
      (fun t => Real.cos (b * t) • u - Real.sin (b * t) • v) := by
  intro t _
  refine ⟨Set.mem_univ _, HasDerivAt.hasDerivWithinAt ?_⟩
  have hb : HasDerivAt (fun s : ℝ => b * s) b t := by
    simpa using (hasDerivAt_id t).const_mul b
  have h := (hb.cos.smul_const u).sub (hb.sin.smul_const v)
  convert h using 1
  change A *ᵥ (Real.cos (b * t) • u - Real.sin (b * t) • v) = _
  rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hv]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- `l10:thm:lasalle` Let `P = Pᵀ > 0` and `Q = Qᵀ ≥ 0` satisfy `AᵀP + PA = -Q`. The origin of
`ẋ = Ax` is asymptotically stable iff the only solution with `Qx(t) = 0` for all `t ≥ 0` is
`x ≡ 0`.
DECISION: solutions on `[0, ∞)`; "`x ≡ 0`" is `x(t) = 0` for all `t ≥ 0`. -/
theorem isAsymptoticallyStable_linear_iff_lasalle (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hQ : Q.PosSemidef)
    (hPQ : Aᵀ * P + P * A = -Q) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ ↔
      ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
        (∀ t, 0 ≤ t → Q *ᵥ x t = 0) → ∀ t, 0 ≤ t → x t = 0 := by
  have hPs := transpose_eq_of_posSemidef hP.posSemidef
  have hPpos : ∀ y : Fin n → ℝ, y ≠ 0 → 0 < y ⬝ᵥ (P *ᵥ y) := fun y hy => by
    simpa using (posDef_iff_dotProduct_mulVec.1 hP).2 hy
  have hPnn : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (P *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hP.posSemidef).2 y
  have hQnn : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ).2 y
  have hQz : ∀ y : Fin n → ℝ, y ⬝ᵥ (Q *ᵥ y) = 0 → Q *ᵥ y = 0 := fun y hy =>
    hQ.dotProduct_mulVec_zero_iff.1 (by simpa using hy)
  constructor
  · rintro ⟨-, δ, hδ, hatt⟩ x hx hQx t ht
    have hd : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) 0 (Set.Ici s) s := by
      intro s hs
      have := hasDerivWithinAt_quadForm_linear A P hPs
        ((hx s hs).2.mono (Set.Ici_subset_Ici.2 hs))
      rwa [hPQ, neg_mulVec, hQx s hs, neg_zero, dotProduct_zero] at this
    have hc : ContinuousOn (fun s => x s ⬝ᵥ (P *ᵥ x s)) (Set.Ici 0) := fun s hs =>
      (hasDerivWithinAt_quadForm_linear A P hPs (hx s hs).2).continuousWithinAt
    have hconst : ∀ s, 0 ≤ s → x s ⬝ᵥ (P *ᵥ x s) = x 0 ⬝ᵥ (P *ᵥ x 0) := fun s hs =>
      constant_of_has_deriv_right_zero (hc.mono Set.Icc_subset_Ici_self)
        (fun r hr => hd r hr.1) s ⟨hs, le_rfl⟩
    -- the scaled solution `c • x` starts in the ball of attraction
    set r := Real.sqrt (x 0 ⬝ᵥ x 0)
    have hr := Real.sqrt_nonneg (x 0 ⬝ᵥ x 0)
    set c := δ / (2 * (r + 1))
    have hc0 : 0 < c := by positivity
    have hy : IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) (fun s => c • x s) :=
      fun s hs => ⟨Set.mem_univ _, by
        have := (hx s hs).2.const_smul c
        change HasDerivWithinAt _ (A *ᵥ (c • x s)) _ _
        rw [mulVec_smul]; exact this⟩
    have hy0 : Real.sqrt ((c • x 0) ⬝ᵥ (c • x 0)) < δ := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc0.le]
      calc c * r < c * (2 * (r + 1)) := mul_lt_mul_of_pos_left (by linarith) hc0
        _ = δ := by
          have : r + 1 ≠ 0 := by positivity
          simp only [c]; field_simp
    have htend := (hatt _ hy0).2 _ hy rfl
    obtain ⟨e, he⟩ := exists_charpoly_eq_prod_of_symm P hPs
    have hb := quadForm_bounds_of_charpoly_eq_prod P hPs e he
    have hlim : Tendsto (fun s => (⨆ i, e i) * Real.sqrt ((c • x s) ⬝ᵥ (c • x s)) ^ 2) atTop
        (𝓝 0) := by simpa using (htend.pow 2).const_mul (⨆ i, e i)
    have hV0 : c * c * (x 0 ⬝ᵥ (P *ᵥ x 0)) ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [Real.sq_sqrt (dotProduct_self_nonneg_real _), ← hconst s hs]
      have := (hb (c • x s)).2
      simpa [mulVec_smul, smul_dotProduct, dotProduct_smul, mul_assoc] using this
    by_contra hxt
    have h1 := hPpos _ hxt
    rw [hconst t ht] at h1
    nlinarith [mul_pos hc0 hc0]
  · intro hzero
    apply isAsymptoticallyStable_linear_of_isHurwitz A
    intro μ hμ
    obtain ⟨w, hw0, hw⟩ :=
      (exists_mulVec_eq_smul_iff_det (toℂ A) μ).2 ((mem_spectrum_iff_det (toℂ A) μ).1 hμ)
    set u : Fin n → ℝ := fun j => (w j).re
    set v : Fin n → ℝ := fun j => (w j).im
    have hAu : A *ᵥ u = μ.re • u - μ.im • v := by
      ext j
      have := congrArg (fun z => (z j).re) hw
      simpa [u, v, toℂ, mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using this
    have hAv : A *ᵥ v = μ.im • u + μ.re • v := by
      ext j
      have := congrArg (fun z => (z j).im) hw
      simp only [toℂ, mulVec, dotProduct, map_apply, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply,
        smul_eq_mul] at this
      simp only [v, u, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
      ring
    have hsym : v ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPs, dotProduct_comm]
    have hku := dotProduct_lyap_mulVec A P hPs u
    have hkv := dotProduct_lyap_mulVec A P hPs v
    rw [hPQ, neg_mulVec, dotProduct_neg, hAu] at hku
    rw [hPQ, neg_mulVec, dotProduct_neg, hAv] at hkv
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at hku hkv
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h
      push Not at h
      apply hw0
      funext j
      exact Complex.ext (congrFun h.1 j) (congrFun h.2 j)
    have hpos : 0 < u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v) := by
      rcases huv with h | h
      · exact add_pos_of_pos_of_nonneg (hPpos u h) (hPnn v)
      · exact add_pos_of_nonneg_of_pos (hPnn u) (hPpos v h)
    have hqu := hQnn u
    have hqv := hQnn v
    have hsum : 2 * (μ.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v))) =
        -(u ⬝ᵥ (Q *ᵥ u) + v ⬝ᵥ (Q *ᵥ v)) := by
      linear_combination -hku - hkv + 2 * μ.im * hsym
    have hre : μ.re ≤ 0 := by
      by_contra h
      nlinarith [mul_pos (not_le.1 h) hpos]
    rcases hre.lt_or_eq with hlt | heq
    · exact hlt
    exfalso
    rw [heq, zero_mul, mul_zero] at hsum
    rw [heq] at hAu hAv
    have hQu : Q *ᵥ u = 0 := hQz u (by linarith)
    have hQv : Q *ᵥ v = 0 := hQz v (by linarith)
    have hAu' : A *ᵥ u = -(μ.im • v) := by rw [hAu, zero_smul, zero_sub]
    have hAv' : A *ᵥ v = μ.im • u := by rw [hAv, zero_smul, add_zero]
    have h1 := hzero _ (isODESolutionOn_eigen_rotation A μ.im u v hAu' hAv')
      (fun t _ => by rw [mulVec_sub, mulVec_smul, mulVec_smul, hQu, hQv]; simp) 0 le_rfl
    have h2 := hzero _ (isODESolutionOn_eigen_rotation A μ.im v (-u) (by rw [hAv']; simp)
      (by rw [mulVec_neg, hAu']; simp))
      (fun t _ => by rw [mulVec_sub, mulVec_smul, mulVec_smul, mulVec_neg, hQu, hQv]; simp)
      0 le_rfl
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at h1 h2
    rcases huv with h | h
    · exact h h1
    · exact h h2

end LinearSystems

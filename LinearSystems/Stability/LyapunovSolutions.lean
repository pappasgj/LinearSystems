/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.Linearization
import LinearSystems.Foundations.ODEContinuation

/-!
# Solutions of `ẋ = f(x)` under a Lyapunov function

The solution-level facts behind Lyapunov's direct method (`Stability/Lyapunov`), for `f` locally
Lipschitz on an open `D ⊆ ℝⁿ` and `V` continuously differentiable on `D` with
`V̇(x) = V'(x) f(x) ≤ 0` (written `fderiv ℝ V x (f x)`, which is `lieDeriv V f x`):

* `antitoneOn_comp_of_isODESolutionOn`: `V` is nonincreasing along every solution;
* `exists_isODESolutionOn_of_isCompact_sublevel`: from a compact sublevel set, solutions exist
  on `[0, ∞)` (continuation, `Foundations/ODEContinuation`);
* `exists_lyapunov_trap`: arbitrarily small compact sets around the origin, containing a ball,
  from which solutions exist on `[0, ∞)` and which every solution stays in;
* `tendsto_zero_of_lyapunov`: if `V̇ < 0` off the origin, a solution confined to a compact subset
  of `D` converges to the origin;
* `sqrt_dotProduct_le_of_lyapunov_decay`: the exponential bound of `l09:thm:es` along every
  solution.

## Implementation notes

Library lemmas, no book labels: they prove `l09:thm:stable`, `l09:thm:as`, `l09:thm:es`.
-/

open Set Metric Filter Topology Matrix

namespace LinearSystems

variable {n : ℕ}

/-! ### The Euclidean norm `√(x ⬝ᵥ x)` -/

/-- Helper (no book label, l09:thm:dt): a coordinate is bounded by the Euclidean norm. -/
lemma abs_apply_le_sqrt_dotProduct (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ Real.sqrt (x ⬝ᵥ x) :=
  Real.abs_le_sqrt (by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i))

/-- Helper (no book label, l09:thm:dt): the sup norm is bounded by the Euclidean norm. -/
lemma norm_le_sqrt_dotProduct (x : Fin n → ℝ) : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_sqrt_dotProduct x i

/-- Helper (no book label, l09:thm:dt): the Euclidean norm is continuous. -/
lemma continuous_sqrt_dotProduct : Continuous fun x : Fin n → ℝ => Real.sqrt (x ⬝ᵥ x) := by
  simp only [dotProduct]
  fun_prop

/-- Helper (no book label, l09:thm:dt): every neighborhood of the origin contains a Euclidean
ball. -/
lemma exists_sqrt_dotProduct_lt_subset {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 (0 : Fin n → ℝ)) :
    ∃ ρ > 0, ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < ρ → x ∈ U := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ρ, hρ, fun x hx => hρU ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_sqrt_dotProduct x).trans_lt hx

/-- Helper (no book label, l09:thm:dt): closed Euclidean balls are compact. -/
lemma isCompact_sqrt_dotProduct_le (r : ℝ) :
    IsCompact {x : Fin n → ℝ | Real.sqrt (x ⬝ᵥ x) ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_sqrt_dotProduct continuous_const) ?_
  rw [isBounded_iff_forall_norm_le]
  exact ⟨r, fun x hx => (norm_le_sqrt_dotProduct x).trans hx⟩

/-- Helper (no book label, l09:thm:dt): a function continuous and positive on a compact set has a
positive lower bound there. -/
lemma exists_pos_le_of_isCompact {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hpos : ∀ x ∈ K, 0 < g x) : ∃ α > 0, ∀ x ∈ K, α ≤ g x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn h hg
    exact ⟨g y, hpos y hy, fun x hx => hmin hx⟩

/-! ### `V` along solutions -/

/-- Along every solution on `[0, ∞)` inside the open `D`, a function `V` differentiable on `D` with
`V'(x) f(x) ≤ 0` on `D` is nonincreasing. -/
theorem antitoneOn_comp_of_isODESolutionOn {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hV : DifferentiableOn ℝ V D)
    (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0) {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) : AntitoneOn (fun t => V (x t)) (Ici 0) :=
  fun _ hs t ht hst =>
    antitoneOn_comp_solution_Icc hD hV hVdot (a := 0) (b := t)
      (fun u hu => ⟨(hx u hu.1).1, (hx u hu.1).2.mono Icc_subset_Ici_self⟩)
      ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst

/-- The derivative of `t ↦ V(x(t))` along a solution is `V'(x(t)) f(x(t))`. -/
theorem hasDerivWithinAt_comp_of_isODESolutionOn {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hV : DifferentiableOn ℝ V D)
    {I : Set ℝ} {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn f D I x) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => V (x s)) (fderiv ℝ V (x t) (f (x t))) I t :=
  ((hV.differentiableAt (hD.mem_nhds (hx t ht).1)).hasFDerivAt).comp_hasDerivWithinAt t
    (hx t ht).2

/-- Existence from a compact sublevel set (`exists_solution_Ici_of_isCompact_sublevel`), stated
for `IsODESolutionOn`. -/
theorem exists_isODESolutionOn_of_isCompact_sublevel {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} {c : ℝ} (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : DifferentiableOn ℝ V D)
    (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0) (hS : IsCompact {x ∈ D | V x ≤ c})
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ D) (hc : V x₀ ≤ c) :
    ∃ x, IsODESolutionOn f D (Ici 0) x ∧ x 0 = x₀ := by
  obtain ⟨x, hx0, hx⟩ := (exists_solution_Ici_of_isCompact_sublevel hD hf hV hVdot hS hx₀ hc).1
  exact ⟨x, hx, hx0⟩

/-- The local trap. Under the hypotheses of Lyapunov's theorem, for every `ε > 0` there are
`0 < δ ≤ r ≤ ε` and a compact `Ω ⊆ D` inside the Euclidean ball of radius `r`, containing the
Euclidean ball of radius `δ`, such that from every point of `Ω` a solution exists on `[0, ∞)` and
every solution from a point of `Ω` stays in `Ω`. (`Ω = {‖x‖₂ ≤ r, V x ≤ β}`, `β` below the minimum
of `V` on the sphere `‖x‖₂ = r`.) -/
theorem exists_lyapunov_trap {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r δ : ℝ, 0 < δ ∧ δ ≤ r ∧ r ≤ ε ∧ ∃ Ω : Set (Fin n → ℝ), IsCompact Ω ∧ Ω ⊆ D ∧
      (∀ x ∈ Ω, Real.sqrt (x ⬝ᵥ x) < r) ∧
      (∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ → x₀ ∈ Ω) ∧
      ∀ x₀ ∈ Ω, (∃ x, IsODESolutionOn f D (Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t → x t ∈ Ω := by
  set e : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
  have he : Continuous e := continuous_sqrt_dotProduct
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hVc : ContinuousOn V D := hV.continuousOn
  obtain ⟨ρ, hρ, hρD⟩ := Metric.isOpen_iff.1 hD 0 h0
  set r := min ε (ρ / 2)
  have hr : 0 < r := lt_min hε (by positivity)
  have hBD : {x | e x ≤ r} ⊆ D := fun x hx => hρD (by
    rw [mem_ball, dist_zero_right]
    exact ((norm_le_sqrt_dotProduct x).trans hx).trans_lt
      ((min_le_right _ _).trans_lt (by linarith)))
  have hB : IsCompact {x | e x ≤ r} := isCompact_sqrt_dotProduct_le r
  -- `V` is bounded below by `2β > 0` on the sphere `e x = r`
  have hS : IsCompact {x | e x = r} :=
    hB.of_isClosed_subset (isClosed_eq he continuous_const) fun x hx => le_of_eq hx
  obtain ⟨m, hm, hmS⟩ := exists_pos_le_of_isCompact hS
    (hVc.mono fun x hx => hBD (le_of_eq hx)) fun x hx => hVpos x (hBD (le_of_eq hx)) (by
      rintro rfl
      simp [e] at hx
      linarith)
  set β := m / 2
  have hβ : 0 < β := by positivity
  have hβS : ∀ x, e x = r → β < V x := fun x hx => by
    have := hmS x hx
    change m / 2 < V x
    linarith
  -- `V < β` near the origin
  obtain ⟨δ', hδ', hδ'V⟩ := Metric.continuousAt_iff.1
    (hVc.continuousAt (hD.mem_nhds h0)) β hβ
  set δ := min δ' r
  set Ω := {x | e x ≤ r} ∩ V ⁻¹' Iic β
  have hΩsub : Ω ⊆ {x | e x < r} := fun x hx =>
    lt_of_le_of_ne hx.1 fun h => absurd (hβS x h) (not_lt.2 hx.2)
  have hΩD : Ω ⊆ D := fun x hx => hBD hx.1
  have hΩc : IsCompact Ω :=
    hB.of_isClosed_subset ((hVc.mono hBD).preimage_isClosed_of_isClosed
      (isClosed_le he continuous_const) isClosed_Iic) inter_subset_left
  -- every solution from `Ω` stays in `Ω`
  have hstay : ∀ x₀ ∈ Ω, ∀ x, IsODESolutionOn f D (Ici 0) x → x 0 = x₀ →
      ∀ t, 0 ≤ t → x t ∈ Ω := by
    intro x₀ hx₀ x hx hx0 t ht
    have hVle : ∀ s, 0 ≤ s → V (x s) ≤ β := fun s hs => by
      have := antitoneOn_comp_of_isODESolutionOn hD hVd hVdot hx (mem_Ici.2 le_rfl)
        (mem_Ici.2 hs) hs
      simp only [hx0] at this
      exact this.trans hx₀.2
    refine ⟨show e (x t) ≤ r from ?_, hVle t ht⟩
    by_contra hlt
    replace hlt : r < e (x t) := lt_of_not_ge hlt
    have hxc : ContinuousOn (fun s => e (x s)) (Icc 0 t) :=
      he.comp_continuousOn fun s hs => ((hx s hs.1).2.continuousWithinAt).mono
        Icc_subset_Ici_self
    have hx0r : e (x 0) ≤ r := by rw [hx0]; exact hx₀.1
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc ht hxc ⟨hx0r, hlt.le⟩
    exact absurd (hβS _ hsr) (not_lt.2 (hVle s hs.1))
  refine ⟨r, δ, lt_min hδ' hr, min_le_right _ _, min_le_left _ _, Ω, hΩc, hΩD,
    fun x hx => hΩsub hx, fun x₀ hx₀ => ?_, fun x₀ hx₀ => ⟨?_, hstay x₀ hx₀⟩⟩
  · -- the Euclidean ball of radius `δ` lies in `Ω`
    have hlt : e x₀ < r := hx₀.trans_le (min_le_right _ _)
    refine ⟨show e x₀ ≤ r from hlt.le, show V x₀ ≤ β from ?_⟩
    have := hδ'V (x := x₀) (by
      rw [dist_zero_right]
      exact (norm_le_sqrt_dotProduct x₀).trans_lt (hx₀.trans_le (min_le_left _ _)))
    rw [hV0, Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  · -- existence: `Ω` is a compact sublevel set of `V` in `D ∩ {e < r}`
    set D' := D ∩ {x | e x < r}
    have hD' : IsOpen D' := hD.inter (isOpen_lt he continuous_const)
    have hΩeq : {x ∈ D' | V x ≤ β} = Ω := by
      ext x
      exact ⟨fun h => ⟨show e x ≤ r from le_of_lt h.1.2, h.2⟩,
        fun h => ⟨⟨hΩD h, hΩsub h⟩, h.2⟩⟩
    obtain ⟨x, hx, hx0⟩ := exists_isODESolutionOn_of_isCompact_sublevel hD'
      (hf.mono inter_subset_left) (hVd.mono inter_subset_left)
      (fun x hx => hVdot x hx.1) (hΩeq ▸ hΩc) (hΩsub hx₀ |> fun h => ⟨hΩD hx₀, h⟩) hx₀.2
    exact ⟨x, fun t ht => ⟨(hx t ht).1.1, (hx t ht).2⟩, hx0⟩

/-- **Convergence.** If `V̇ < 0` on `D \ {0}`, a solution on `[0, ∞)` that stays in a compact
`Ω ⊆ D` converges to the origin. -/
theorem tendsto_zero_of_lyapunov {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D)
    (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVneg : ∀ x ∈ D, x ≠ 0 → fderiv ℝ V x (f x) < 0) {Ω : Set (Fin n → ℝ)}
    (hΩ : IsCompact Ω) (hΩD : Ω ⊆ D) {x : ℝ → Fin n → ℝ} (hx : IsODESolutionOn f D (Ici 0) x)
    (hxΩ : ∀ t, 0 ≤ t → x t ∈ Ω) : Tendsto x atTop (𝓝 0) := by
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hVc : ContinuousOn V D := hV.continuousOn
  have hVnn : ∀ y ∈ D, 0 ≤ V y := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h
    · exact hV0.ge
    · exact (hVpos y hy h).le
  have hVdot : ∀ y ∈ D, fderiv ℝ V y (f y) ≤ 0 := fun y hy => by
    rcases eq_or_ne y 0 with rfl | h
    · -- `0` is a minimum of `V` on the open `D`, so `V'(0) = 0`
      have hmin : IsLocalMin V 0 :=
        Filter.mem_of_superset (hD.mem_nhds hy) fun z hz => by
          simp only [mem_ofPred_eq, hV0]; exact hVnn z hz
      rw [hmin.fderiv_eq_zero]; simp
    · exact (hVneg y hy h).le
  have hanti := antitoneOn_comp_of_isODESolutionOn hD hVd hVdot hx
  have hg : ContinuousOn (fun y => fderiv ℝ V y (f y)) D :=
    (hV.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply hf.continuousOn
  -- step 1: `V(x(t)) → 0`
  have hV_small : ∀ m > (0 : ℝ), ∀ᶠ t in atTop, V (x t) < m := by
    intro m hm
    by_cases hex : ∃ t₁, 0 ≤ t₁ ∧ V (x t₁) < m
    · obtain ⟨t₁, ht₁, hlt⟩ := hex
      exact eventually_atTop.2 ⟨t₁, fun t ht =>
        (hanti (mem_Ici.2 ht₁) (mem_Ici.2 (ht₁.trans ht)) ht).trans_lt hlt⟩
    exfalso
    simp only [not_exists, not_and, not_lt] at hex
    set A := Ω ∩ V ⁻¹' Ici m
    have hA : IsCompact A := hΩ.of_isClosed_subset
      ((hVc.mono hΩD).preimage_isClosed_of_isClosed hΩ.isClosed isClosed_Ici)
      inter_subset_left
    have hAne : A.Nonempty := ⟨x 0, hxΩ 0 le_rfl, hex 0 le_rfl⟩
    obtain ⟨y, hy, hmax⟩ := hA.exists_isMaxOn hAne (hg.mono fun z hz => hΩD hz.1)
    have hy0 : y ≠ 0 := by
      rintro rfl
      have := hy.2
      simp only [mem_preimage, mem_Ici, hV0] at this
      linarith
    set γ := -fderiv ℝ V y (f y)
    have hγ : 0 < γ := neg_pos.2 (hVneg y (hΩD hy.1) hy0)
    -- `V(x(t)) + γ t` is nonincreasing
    have hh : AntitoneOn (fun t => V (x t) + γ * t) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t => fderiv ℝ V (x t) (f (x t)) + γ) (convex_Ici 0) ?_ ?_ ?_
      · exact fun t ht => ((hasDerivWithinAt_comp_of_isODESolutionOn hD hVd hx ht).add
          ((hasDerivAt_id' t).const_mul γ).hasDerivWithinAt).continuousWithinAt
      · intro t ht
        rw [interior_Ici] at ht ⊢
        have := (hasDerivWithinAt_comp_of_isODESolutionOn hD hVd hx (mem_Ici.2 (le_of_lt ht))).add
          ((hasDerivAt_id' t).const_mul γ).hasDerivWithinAt
        exact (this.mono Ioi_subset_Ici_self).congr_deriv (by ring)
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
        have := hmax (show x t ∈ A from ⟨hxΩ t ht0, hex t ht0⟩)
        simp only [mem_ofPred_eq] at this
        simp only [γ] at this ⊢
        linarith
    set T := V (x 0) / γ + 1
    have hT : 0 ≤ T := by
      have := hVnn _ (hΩD (hxΩ 0 le_rfl))
      positivity
    have h1 := hh (mem_Ici.2 le_rfl) (mem_Ici.2 hT) hT
    simp only [mul_zero, add_zero] at h1
    have h2 : γ * T = V (x 0) + γ := by
      simp only [T]; field_simp
    have h3 := hex T hT
    nlinarith
  -- step 2: `x(t) → 0`
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set A := Ω ∩ {y | η ≤ ‖y‖}
  have hA : IsCompact A := hΩ.inter_right (isClosed_le continuous_const continuous_norm)
  obtain ⟨m, hm, hmA⟩ := exists_pos_le_of_isCompact hA (hVc.mono fun z hz => hΩD hz.1)
    fun y hy => hVpos y (hΩD hy.1) (by
      rintro rfl
      have := hy.2
      simp only [mem_ofPred_eq, norm_zero] at this
      linarith)
  filter_upwards [hV_small m hm, eventually_ge_atTop 0] with t ht ht0
  rw [dist_zero_right]
  by_contra hge
  replace hge : η ≤ ‖x t‖ := le_of_not_gt hge
  exact absurd (hmA _ ⟨hxΩ t ht0, hge⟩) (not_le.2 ht)

/-- **Exponential bound.** If `c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and `V̇(x) ≤ -c₃‖x‖₂²` on `D`, every
solution on `[0, ∞)` inside `D` satisfies `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂`. -/
theorem sqrt_dotProduct_le_of_lyapunov_decay {f : (Fin n → ℝ) → Fin n → ℝ}
    {D : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hV : DifferentiableOn ℝ V D)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃)
    (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, fderiv ℝ V x (f x) ≤ -c₃ * (x ⬝ᵥ x)) {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) :
    ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
      Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  intro t ht
  have hw := le_exp_mul_of_deriv_le_neg_mul (fun s => V (x s))
    (fun s => fderiv ℝ V (x s) (f (x s))) (c₃ / c₂)
    (fun s hs => hasDerivWithinAt_comp_of_isODESolutionOn hD hV hx (mem_Ici.2 hs))
    (fun s hs => by
      have h1 := hdecay _ (hx s (mem_Ici.2 hs)).1
      have h2 := (hbounds _ (hx s (mem_Ici.2 hs)).1).2
      have h3 : c₃ / c₂ * V (x s) ≤ c₃ * (x s ⬝ᵥ x s) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc₂]
        nlinarith
      change fderiv ℝ V (x s) (f (x s)) ≤ -(c₃ / c₂) * V (x s)
      linarith) t ht
  have hlo := (hbounds _ (hx t (mem_Ici.2 ht)).1).1
  have hhi := (hbounds _ (hx 0 (mem_Ici.2 le_rfl)).1).2
  set E := Real.exp (-(c₃ / c₂) * t)
  have hE : 0 < E := Real.exp_pos _
  have hq : x t ⬝ᵥ x t ≤ c₂ / c₁ * E * (x 0 ⬝ᵥ x 0) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    nlinarith
  have hsqE : Real.sqrt E = Real.exp (-(c₃ / (2 * c₂)) * t) := by
    rw [Real.sqrt_eq_iff_mul_self_eq hE.le (Real.exp_pos _).le, ← Real.exp_add]
    simp only [E]
    congr 1
    field_simp
    ring
  calc Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt (c₂ / c₁ * E * (x 0 ⬝ᵥ x 0)) := Real.sqrt_le_sqrt hq
    _ = Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsqE]

end LinearSystems

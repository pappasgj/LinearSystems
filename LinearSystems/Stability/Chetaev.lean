/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Stability.Lyapunov

/-!
# Chetaev's instability theorem

For `ẋ = f(x)` on an open `D ⊆ ℝⁿ`: if a continuously differentiable `V` takes positive values
arbitrarily close to the origin, and `V̇ = V'(x) f(x) > 0` wherever `V > 0` in a closed Euclidean
ball `‖x‖₂ ≤ r` inside `D`, then the origin is not stable (`IsLyapunovStable`).

## Implementation notes

Library theorem, no book label: the book states it without proof in `l10:rem:indirectunstable`
(the instability half of Lyapunov's indirect method) and uses it in `l10:ex:pendulum` and
`l10:ex:epidemic`.

The proof needs no existence theory: `IsLyapunovStable` itself provides a solution on `[0, ∞)`
from each small initial state. Along that solution, `V(x(t)) ≥ V(x₀) + (γ/2) t`, where `γ > 0`
bounds `V̇` from below on the compact set `{‖x‖₂ ≤ r, V(x) ≥ V(x₀)}`. This contradicts the bound of
`V` on the closed ball.

DECISION: Chetaev's region `U = {x ∈ B_r : V(x) > 0}` is described by its two properties ("`0` is
in the closure of `U`": `V > 0` at points arbitrarily close to `0`; "`V̇ > 0` on `U`") rather than
as a named set. `V(0) = 0` and `f(0) = 0`, part of the usual statement, are not needed. `f` is only
assumed continuous on `D` and `V` continuously differentiable.
-/

open Set Filter Topology Matrix

namespace LinearSystems

variable {n : ℕ}

/-- **Chetaev's instability theorem.** Let `D ⊆ ℝⁿ` be open, `f` continuous on `D`, and `V`
continuously differentiable on `D`. Suppose the closed Euclidean ball `‖x‖₂ ≤ r` (`r > 0`) lies in
`D`, `V` takes positive values at points arbitrarily close to the origin, and `V̇(x) > 0` at every
`x` in that ball with `V(x) > 0`. Then the origin of `ẋ = f(x)` is not stable. -/
theorem not_isLyapunovStable_of_chetaev {f : (Fin n → ℝ) → Fin n → ℝ} {D : Set (Fin n → ℝ)}
    {V : (Fin n → ℝ) → ℝ} (hD : IsOpen D) (hf : ContinuousOn f D) (hV : ContDiffOn ℝ 1 V D)
    {r : ℝ} (hr : 0 < r) (hrD : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) ≤ r → x ∈ D)
    (hpos : ∀ δ : ℝ, 0 < δ → ∃ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < δ ∧ 0 < V x)
    (hVdot : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) ≤ r → 0 < V x → 0 < lieDeriv V f x) :
    ¬ IsLyapunovStable f D := by
  intro hst
  obtain ⟨δ, hδ, hδst⟩ := hst r hr
  obtain ⟨x₀, hx₀, ha⟩ := hpos δ hδ
  obtain ⟨⟨x, hx, hx0⟩, hall⟩ := hδst x₀ hx₀
  have hin : ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < r := hall x hx hx0
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hVc : ContinuousOn V D := hV.continuousOn
  set B := {y : Fin n → ℝ | Real.sqrt (y ⬝ᵥ y) ≤ r}
  have hB : IsCompact B := isCompact_sqrt_dotProduct_le r
  have hBD : B ⊆ D := fun y hy => hrD y hy
  set a := V x₀
  set K := B ∩ V ⁻¹' Ici a
  have hK : IsCompact K := hB.of_isClosed_subset
    ((hVc.mono hBD).preimage_isClosed_of_isClosed hB.isClosed isClosed_Ici) inter_subset_left
  have hg : ContinuousOn (fun y => fderiv ℝ V y (f y)) D :=
    (hV.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply hf
  obtain ⟨γ, hγ, hγK⟩ := exists_pos_le_of_isCompact hK (hg.mono fun y hy => hBD hy.1)
    fun y hy => hVdot y hy.1 (ha.trans_le hy.2)
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn (hVc.mono hBD)
  -- `V(x(t)) ≥ a + (γ/2) t` on every `[0, T]`
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => V (x s)) (fderiv ℝ V (x t) (f (x t)))
      (Ici 0) t := fun t ht => hasDerivWithinAt_comp_of_isODESolutionOn hD hVd hx (mem_Ici.2 ht)
  have hgrow : ∀ T, 0 ≤ T → a + γ / 2 * T ≤ V (x T) := by
    intro T hT
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => a + γ / 2 * t)
      (f' := fun _ => γ / 2) (B := fun s => V (x s))
      (B' := fun t => fderiv ℝ V (x t) (f (x t))) (by fun_prop) (fun t _ => ?_) (by simp [a, hx0])
      (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht => (hd t ht.1).mono (Ici_subset_Ici.2 ht.1)) (fun t ht heq => ?_) ⟨hT, le_rfl⟩
    · simpa using (((hasDerivAt_id t).const_mul (γ / 2)).const_add a).hasDerivWithinAt
    · have hxK : x t ∈ K := ⟨(hin t ht.1).le, show a ≤ V (x t) by
        rw [← heq]; nlinarith [ht.1]⟩
      have := hγK _ hxK
      linarith
  set T := max 0 ((C - a + 1) * 2 / γ)
  have hT : 0 ≤ T := le_max_left _ _
  have h1 := hgrow T hT
  have h2 : V (x T) ≤ C := (le_abs_self _).trans (hC _ (hin T hT).le)
  have h3 : (C - a + 1) * 2 / γ ≤ T := le_max_right _ _
  have h4 : C - a + 1 ≤ γ / 2 * T := by
    rw [div_le_iff₀ hγ] at h3
    linarith
  linarith

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.Linearization
import LinearSystems.Stability.LyapunovSolutions
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum

/-!
# Lyapunov

Stability, asymptotic and exponential stability of equilibria, and Lyapunov's theorems.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 09 statements (`LinearSystemsBook/Ch09.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `IsLyapunovStable` (book l09:def:stable; module `Stability/Lyapunov`): the
origin of `ẋ = f(x)` on `D` is stable in the sense of Lyapunov: for every `ε > 0` there is `δ > 0`
such that from every `x₀` with `‖x₀‖₂ < δ` a solution exists on `[0, ∞)` (inside `D`) and every such
solution satisfies `‖x(t)‖₂ < ε` for all `t ≥ 0`. "Unstable" is `¬ IsLyapunovStable f D`.
DECISION: the book's "the solution `x(t)`, for all `t ≥ 0`" is read as "a solution exists on
`[0, ∞)`, and every solution on `[0, ∞)` obeys the bound" (under the standing local Lipschitz
assumption solutions are unique, so this is "the" solution). Euclidean norm `√(x ⬝ᵥ x)`
(`conv-norms-Rn`). -/
def IsLyapunovStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ →
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ε

/-- Dictionary entry `IsAsymptoticallyStable` (book l09:def:as; module `Stability/Lyapunov`):
the origin of `ẋ = f(x)` on `D` is asymptotically stable: it is stable and there is `δ₀ > 0` such
that from every `x₀` with `‖x₀‖₂ < δ₀` a solution exists on `[0, ∞)` and every such solution has
`‖x(t)‖₂ → 0` as `t → ∞`. Solutions read as in `IsLyapunovStable`. -/
def IsAsymptoticallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  IsLyapunovStable f D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
      Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0)

/-- Dictionary entry `regionOfAttraction` (book l09:def:roa; module `Stability/Lyapunov`): the
region of attraction of the origin of `ẋ = f(x)` on `D`: the initial states `x₀` from which a
solution exists on `[0, ∞)` and every such solution converges to the origin. DECISION: defined for
every system; the book names it only when the origin is asymptotically stable, the hypothesis of
every statement that uses it. -/
def regionOfAttraction (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {x₀ | (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → Tendsto x atTop (𝓝 0)}

/-- Dictionary entry `IsGloballyAsymptoticallyStable` (book l09:def:roa; module
`Stability/Lyapunov`): the origin is asymptotically stable and its region of attraction is all of
`ℝⁿ` (so `D = ℝⁿ`). -/
def IsGloballyAsymptoticallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  IsAsymptoticallyStable f D ∧ regionOfAttraction f D = Set.univ

/-- Dictionary entry `IsExponentiallyStable` (book l09:def:es; module `Stability/Lyapunov`):
there are `M ≥ 1`, `μ > 0`, `δ₀ > 0` such that from every `x₀` with `‖x₀‖₂ < δ₀` a solution exists
on `[0, ∞)` and every such solution satisfies `‖x(t)‖₂ ≤ M e^{-μt} ‖x₀‖₂` for all `t ≥ 0` (`μ` a
decay rate, `M` an overshoot bound). Solutions read as in `IsLyapunovStable`. -/
def IsExponentiallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ M μ δ₀ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)

/-- Dictionary entry `IsGloballyExponentiallyStable` (book l09:def:es; module
`Stability/Lyapunov`): the bound of `IsExponentiallyStable` holds, with one pair `M ≥ 1`, `μ > 0`,
for every initial state `x₀ ∈ ℝⁿ`. -/
def IsGloballyExponentiallyStable (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ x₀ : Fin n → ℝ,
    (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)

/-- Dictionary entry `IsPosDefFun` (book l09:def:pdf; module `Stability/Lyapunov`): `V` is a
positive definite function on `D`: continuous on `D`, `V(0) = 0` and `V(x) > 0` for every `x ∈ D`,
`x ≠ 0`. Negative definite is `IsPosDefFun D (fun x => -V x)` (`conv-negdef-fun`). DECISION: the
continuity of `V` (a standing hypothesis of the book's definition) is part of the predicate. -/
def IsPosDefFun (D : Set (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < V x

/-- Dictionary entry `IsPosSemidefFun` (book l09:def:pdf; module `Stability/Lyapunov`): `V` is
positive semidefinite on `D`: continuous on `D`, `V(0) = 0` and `V(x) ≥ 0` on `D`. -/
def IsPosSemidefFun (D : Set (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, 0 ≤ V x

/-- Dictionary entry `IsRadiallyUnbounded` (book l09:def:pdf; module `Stability/Lyapunov`):
`V : ℝⁿ → ℝ` is radially unbounded: `V(x) → ∞` as `‖x‖₂ → ∞`, i.e. for every `M` there is `R` with
`V(x) ≥ M` whenever `‖x‖₂ ≥ R`. DECISION: a predicate on `V` alone; the book's "`D = ℝⁿ`" is the
hypothesis `D = Set.univ` of the statements that use it. -/
def IsRadiallyUnbounded (V : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, ∀ x : Fin n → ℝ, R ≤ Real.sqrt (x ⬝ᵥ x) → M ≤ V x

/-- Dictionary entry `lieDeriv` (book l09:def:lie; module `Stability/Lyapunov`): the derivative
of `V` along the trajectories of `ẋ = f(x)`, `V̇(x) = (∂V/∂x)(x) f(x) = ∇V(x) · f(x)`: the Fréchet
derivative of `V` at `x` applied to `f(x)`. A junk value (`0`) where `V` is not differentiable;
every statement assumes `V` continuously differentiable on the open set `D`. -/
noncomputable def lieDeriv (V : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ V x (f x)

/-- Dictionary entry `IsPosInvariantSet` (book l09:def:invariant; module `Stability/Lyapunov`):
`S ⊆ D` is positively invariant for `ẋ = f(x)`: from every `x₀ ∈ S` a solution exists on `[0, ∞)`,
and every solution on `[0, ∞)` starting in `S` remains in `S` for all `t ≥ 0`. DECISION: "remains in
`S` for all `t ≥ 0`" is read as including that the solution is defined for all `t ≥ 0` (as the proof
of l09:thm:stable shows for the sublevel sets). -/
def IsPosInvariantSet (f : (Fin n → ℝ) → Fin n → ℝ) (D S : Set (Fin n → ℝ)) : Prop :=
  S ⊆ D ∧ ∀ x₀ ∈ S, (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t → x t ∈ S

/-- Dictionary entry `IsInvariantSet` (book l09:def:invariant; module `Stability/Lyapunov`): `S`
is invariant: positively invariant and, in addition, from every `x₀ ∈ S` a solution exists on
`(-∞, 0]` and every such solution remains in `S` for all `t ≤ 0`. (Named apart from the approved
linear-algebra `IsInvariant L M` of Ch. 4.) -/
def IsInvariantSet (f : (Fin n → ℝ) → Fin n → ℝ) (D S : Set (Fin n → ℝ)) : Prop :=
  IsPosInvariantSet f D S ∧ ∀ x₀ ∈ S, (∃ x, IsODESolutionOn f D (Set.Iic 0) x ∧ x 0 = x₀) ∧
    ∀ x, IsODESolutionOn f D (Set.Iic 0) x → x 0 = x₀ → ∀ t, t ≤ 0 → x t ∈ S

/-- Dictionary entry `IsLyapunovStableDT` (book §9.7 opening (before l09:thm:dt: "the
definitions … are those of Section 9.2 with `t ∈ {0, 1, 2, …}`"); module `Stability/Lyapunov`): the
origin of `x(t+1) = f(x(t))` on `D` is stable: for every `ε > 0` there is `δ > 0` such that for
`‖x₀‖₂ < δ` the solution `x(t) = f^t(x₀)` is defined for all `t ∈ ℕ` (every iterate stays in `D`,
"it exists … for as long as it stays in `D`") and `‖x(t)‖₂ < ε`. -/
def IsLyapunovStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ →
    ∀ t : ℕ, f^[t] x₀ ∈ D ∧ Real.sqrt (f^[t] x₀ ⬝ᵥ f^[t] x₀) < ε

/-- Dictionary entry `IsAsymptoticallyStableDT` (book §9.7 opening, l09:thm:dt; module
`Stability/Lyapunov`): stable, and there is `δ₀ > 0` such that for `‖x₀‖₂ < δ₀` every iterate
`f^t(x₀)` lies in `D` and `‖f^t(x₀)‖₂ → 0` as `t → ∞`. -/
def IsAsymptoticallyStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  IsLyapunovStableDT f D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    (∀ t : ℕ, f^[t] x₀ ∈ D) ∧
      Tendsto (fun t : ℕ => Real.sqrt (f^[t] x₀ ⬝ᵥ f^[t] x₀)) atTop (𝓝 0)

/-- Dictionary entry `regionOfAttractionDT` (book §9.7 opening, l09:thm:dt; module
`Stability/Lyapunov`): the initial states whose solution `f^t(x₀)` is defined for all `t ∈ ℕ` (stays
in `D`) and converges to the origin. -/
def regionOfAttractionDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {x₀ | (∀ t : ℕ, f^[t] x₀ ∈ D) ∧ Tendsto (fun t : ℕ => f^[t] x₀) atTop (𝓝 0)}

/-- Dictionary entry `IsGloballyAsymptoticallyStableDT` (book §9.7 opening, l09:thm:dt; module
`Stability/Lyapunov`): asymptotically stable with region of attraction all of `ℝⁿ`. -/
def IsGloballyAsymptoticallyStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) :
    Prop :=
  IsAsymptoticallyStableDT f D ∧ regionOfAttractionDT f D = Set.univ

/-- Dictionary entry `IsExponentiallyStableDT` (book §9.7 opening ("`λ^t`-type decay in place of
`e^{-μt}`-type decay (the two are the same thing with `λ = e^{-μ}`)"), l09:ex:dtscalar; module
`Stability/Lyapunov`): there are `M ≥ 1`, `μ > 0`, `δ₀ > 0` such that for `‖x₀‖₂ < δ₀` every
iterate lies in `D` and `‖f^t(x₀)‖₂ ≤ M e^{-μt} ‖x₀‖₂` for all `t ∈ ℕ`. -/
def IsExponentiallyStableDT (f : (Fin n → ℝ) → Fin n → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  ∃ M μ δ₀ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
    ∀ t : ℕ, f^[t] x₀ ∈ D ∧
      Real.sqrt (f^[t] x₀ ⬝ᵥ f^[t] x₀) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)

/-- `l09:def:stable` The origin of `ẋ = f(x)` (`f(0) = 0`, `f` locally Lipschitz on the open
`D ∋ 0`) is stable if for every `ε > 0` there is `δ > 0` with `‖x(0)‖₂ < δ ⇒ ‖x(t)‖₂ < ε` for all
`t ≥ 0`; unstable if it is not stable.
DECISION: "`x(t)` for all `t ≥ 0`" requires a solution on `[0, ∞)` (inside `D`) to exist, and the
bound is claimed for every such solution; "unstable" is `¬ IsLyapunovStable f D`. -/
theorem isLyapunovStable_iff (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    IsLyapunovStable f D ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ →
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
          ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ε := by
  -- The standing hypotheses play no role: the equivalence is definitional.
  have _ := hD; have _ := h0; have _ := hf; have _ := hf0
  exact Iff.rfl

/-- `l09:def:as` The origin is asymptotically stable if it is stable and there is `δ₀ > 0` with
`‖x(0)‖₂ < δ₀ ⇒ lim_{t→∞} ‖x(t)‖₂ = 0`.
DECISION: solutions read as in `l09:def:stable`. -/
theorem isAsymptoticallyStable_iff (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    IsAsymptoticallyStable f D ↔
      IsLyapunovStable f D ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ →
          Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop (𝓝 0) := by
  -- The standing hypotheses play no role: the equivalence is definitional.
  have _ := hD; have _ := h0; have _ := hf; have _ := hf0
  exact Iff.rfl

/-- `l09:def:roa` If the origin is asymptotically stable, its region of attraction is the set of
initial states whose solutions are defined for all `t ≥ 0` and converge to the origin; the
origin is globally asymptotically stable if the region of attraction is `ℝⁿ`.
DECISION: `regionOfAttraction f D` is defined for every system; "defined for all `t ≥ 0`" is the
existence of a solution on `[0, ∞)`, and every such solution converges. -/
theorem mem_regionOfAttraction_iff (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0)
    (hAS : IsAsymptoticallyStable f D) :
    (∀ x₀ : Fin n → ℝ, x₀ ∈ regionOfAttraction f D ↔
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → Tendsto x atTop (𝓝 0)) ∧
    (IsGloballyAsymptoticallyStable f D ↔ regionOfAttraction f D = Set.univ) := by
  -- The standing hypotheses play no role: the equivalences are definitional.
  have _ := hD; have _ := h0; have _ := hf; have _ := hf0
  exact ⟨fun _ => Iff.rfl, ⟨fun h => h.2, fun h => ⟨hAS, h⟩⟩⟩

/-- `l09:def:es` The origin is exponentially stable if there are `M ≥ 1`, `μ > 0`, `δ₀ > 0` with
`‖x(0)‖₂ < δ₀ ⇒ ‖x(t)‖₂ ≤ Me^{-μt}‖x(0)‖₂` for all `t ≥ 0`; globally exponentially stable if the
bound holds for all `x(0) ∈ ℝⁿ`.
DECISION: solutions read as in `l09:def:stable`; "globally": the same `M`, `μ` for every
`x(0)`. -/
theorem isExponentiallyStable_iff (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    (IsExponentiallyStable f D ↔
      ∃ M μ δ₀ : ℝ, 1 ≤ M ∧ 0 < μ ∧ 0 < δ₀ ∧ ∀ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ₀ →
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
    (IsGloballyExponentiallyStable f D ↔
      ∃ M μ : ℝ, 1 ≤ M ∧ 0 < μ ∧ ∀ x₀ : Fin n → ℝ,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) := by
  -- The standing hypotheses play no role: the equivalences are definitional.
  have _ := hD; have _ := h0; have _ := hf; have _ := hf0
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `l09:pro:hierarchy` (part: implications) Exponential stability implies asymptotic stability,
and asymptotic stability implies stability. -/
theorem stability_hierarchy (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) :
    (IsExponentiallyStable f D → IsAsymptoticallyStable f D) ∧
    (IsAsymptoticallyStable f D → IsLyapunovStable f D) := by
  have _ := hD; have _ := h0; have _ := hf; have _ := hf0
  refine ⟨fun ⟨M, μ, δ₀, hM, hμ, hδ₀, h⟩ => ⟨fun ε hε => ?_, δ₀, hδ₀, fun x₀ hx₀ =>
    ⟨(h x₀ hx₀).1, fun x hx hx0 => ?_⟩⟩, fun h => h.1⟩
  · have hM0 : 0 < M := by linarith
    refine ⟨min δ₀ (ε / M), lt_min hδ₀ (div_pos hε hM0), fun x₀ hx₀ => ⟨(h x₀ (hx₀.trans_le
      (min_le_left _ _))).1, fun x hx hx0 t ht => ?_⟩⟩
    have hb := (h x₀ (hx₀.trans_le (min_le_left _ _))).2 x hx hx0 t ht
    have he : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hn := Real.sqrt_nonneg (x₀ ⬝ᵥ x₀)
    have h1 : Real.sqrt (x₀ ⬝ᵥ x₀) < ε / M := hx₀.trans_le (min_le_right _ _)
    calc _ ≤ M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := hb
      _ ≤ M * 1 * Real.sqrt (x₀ ⬝ᵥ x₀) := by gcongr
      _ < M * 1 * (ε / M) := by gcongr
      _ = ε := by field_simp
  · have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h1.const_mul M).mul_const (Real.sqrt (x₀ ⬝ᵥ x₀))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (h x₀ hx₀).2 x hx hx0 t ht

/-- Helper (no book label, l09:ex:scalar): the Euclidean norm of a scalar state. -/
lemma sqrt_dotProduct_fin_one (x : Fin 1 → ℝ) : Real.sqrt (x ⬝ᵥ x) = |x 0| := by
  simp [dotProduct, Real.sqrt_mul_self_eq_abs]

/-- Helper (no book label, l09:ex:scalar): a scalar state solves `ẋ = φ(x)` on `[0, ∞)` iff its
coordinate does. -/
lemma isODESolutionOn_fin_one_iff (φ : ℝ → ℝ) (x : ℝ → Fin 1 → ℝ) :
    IsODESolutionOn (fun y : Fin 1 → ℝ => ![φ (y 0)]) Set.univ (Set.Ici 0) x ↔
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => x s 0) (φ (x t 0)) (Set.Ici 0) t := by
  simp only [IsODESolutionOn, Set.mem_univ, true_and, Set.mem_Ici, hasDerivWithinAt_pi,
    Fin.forall_fin_one]
  rfl

/-- Helper (no book label, l09:ex:scalar): `ẋ = φ(x)` with `φ` continuously differentiable has a
locally Lipschitz right-hand side. -/
lemma locallyLipschitzOn_fin_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    LocallyLipschitzOn Set.univ (fun y : Fin 1 → ℝ => ![φ (y 0)]) := by
  rw [locallyLipschitzOn_univ]
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  rw [contDiff_pi]
  intro i
  fin_cases i
  exact hφ.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))

/-- Helper (no book label, l09:ex:cubic): `x(t) = x₀/√(1 + 2x₀²t)` solves `ẋ = -x³`
for `t ≥ 0`. -/
lemma hasDerivAt_cubic_sol (x₀ t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * s))
      (-(x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)) ^ 3) t := by
  have hw : 0 < 1 + 2 * x₀ ^ 2 * t := by positivity
  have h1 : HasDerivAt (fun s => 1 + 2 * x₀ ^ 2 * s) (2 * x₀ ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * x₀ ^ 2)).const_add 1
  have hs := Real.sqrt_pos.2 hw
  refine ((hasDerivAt_const t x₀).div (h1.sqrt hw.ne') hs.ne').congr_deriv ?_
  have hsq := Real.sq_sqrt hw.le
  field_simp
  ring

/-- Helper (no book label, l09:ex:cubic): `x(t) = x₀/√(1 + 2x₀²t)` is a solution of `ẋ = -x³` on
`[0, ∞)`. -/
lemma isODESolutionOn_cubic (x₀ : ℝ) :
    IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ (Set.Ici 0)
      (fun t => ![x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)]) :=
  (isODESolutionOn_fin_one_iff (fun s => -s ^ 3) _).2 fun t ht =>
    (hasDerivAt_cubic_sol x₀ t ht).hasDerivWithinAt

/-- Helper (no book label, l09:ex:cubic): every solution of `ẋ = -x³` on `[0, ∞)` is
`x(t) = x₀/√(1 + 2x₀²t)`. -/
lemma eq_cubic_of_isODESolutionOn {x : ℝ → Fin 1 → ℝ}
    (hx : IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t 0 = x 0 0 / Real.sqrt (1 + 2 * x 0 0 ^ 2 * t) := by
  intro t ht
  have h := IsODESolutionOn.eq_of_locallyLipschitzOn
    (locallyLipschitzOn_fin_one (φ := fun s => -s ^ 3) (by fun_prop)) hx
    (isODESolutionOn_cubic (x 0 0)) (by ext i; fin_cases i; simp) t ht
  simpa using congrFun h 0

/-- Helper (no book label, l09:ex:cubic): the solution of `ẋ = -x³` does not grow:
`|x(t)| ≤ |x₀|`. -/
lemma abs_cubic_sol_le (x₀ t : ℝ) (ht : 0 ≤ t) :
    |x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)| ≤ |x₀| := by
  have h1 : 1 ≤ Real.sqrt (1 + 2 * x₀ ^ 2 * t) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x₀])
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Real.sqrt (1 + 2 * x₀ ^ 2 * t))]
  exact div_le_self (abs_nonneg _) h1

/-- Helper (no book label, l09:ex:cubic): the solution of `ẋ = -x³` tends to `0`. -/
lemma tendsto_cubic_sol (x₀ : ℝ) :
    Tendsto (fun t => x₀ / Real.sqrt (1 + 2 * x₀ ^ 2 * t)) atTop (𝓝 0) := by
  rcases eq_or_ne x₀ 0 with h | h
  · subst h; simp
  have hc : 0 < 2 * x₀ ^ 2 := by positivity
  have h1 : Tendsto (fun t => 1 + 2 * x₀ ^ 2 * t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hc)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp h1)

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): the origin of `ẋ = -x³` is stable:
`δ = ε`. -/
lemma isLyapunovStable_cubic :
    IsLyapunovStable (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ := by
  intro ε hε
  refine ⟨ε, hε, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_cubic (x₀ 0), ?_⟩, fun x hx h0 t ht => ?_⟩⟩
  · ext i; fin_cases i; simp
  · rw [sqrt_dotProduct_fin_one] at hx₀ ⊢
    rw [eq_cubic_of_isODESolutionOn hx t ht, h0]
    exact (abs_cubic_sol_le _ t ht).trans_lt hx₀

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): every solution of `ẋ = -x³` tends to
the origin. -/
lemma tendsto_zero_cubic {x : ℝ → Fin 1 → ℝ}
    (hx : IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ (Set.Ici 0) x) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  refine (tendsto_cubic_sol (x 0 0)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eq_cubic_of_isODESolutionOn hx t ht).symm

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): the origin of `ẋ = -x³` is globally
asymptotically stable. -/
lemma isGloballyAsymptoticallyStable_cubic :
    IsGloballyAsymptoticallyStable (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ := by
  have hex : ∀ x₀ : Fin 1 → ℝ, ∃ x, IsODESolutionOn (fun y : Fin 1 → ℝ => ![-y 0 ^ 3])
      Set.univ (Set.Ici 0) x ∧ x 0 = x₀ := fun x₀ =>
    ⟨_, isODESolutionOn_cubic (x₀ 0), by ext i; fin_cases i; simp⟩
  refine ⟨⟨isLyapunovStable_cubic, 1, one_pos, fun x₀ _ => ⟨hex x₀, fun x hx _ => ?_⟩⟩, ?_⟩
  · have := (tendsto_zero_cubic hx).norm
    simp only [norm_zero] at this
    refine this.congr fun t => ?_
    rw [sqrt_dotProduct_fin_one, Pi.norm_def]
    simp
  · exact Set.eq_univ_of_forall fun x₀ => ⟨hex x₀, fun x hx _ => tendsto_zero_cubic hx⟩

/-- Helper (no book label, l09:ex:cubic, l09:pro:hierarchy): the origin of `ẋ = -x³` is not
exponentially stable. -/
lemma not_isExponentiallyStable_cubic :
    ¬ IsExponentiallyStable (fun y : Fin 1 → ℝ => ![-y 0 ^ 3]) Set.univ := by
  rintro ⟨M, μ, δ₀, hM, hμ, hδ₀, h⟩
  set a : ℝ := min (δ₀ / 2) (Real.sqrt μ / 2)
  have ha : 0 < a := lt_min (by linarith) (by have := Real.sqrt_pos.2 hμ; linarith)
  have ha2 : a ^ 2 < μ := by
    have h1 : a ≤ Real.sqrt μ / 2 := min_le_right _ _
    have h2 := Real.sq_sqrt hμ.le
    nlinarith [Real.sqrt_nonneg μ]
  have hx₀ : Real.sqrt (![a] ⬝ᵥ ![a]) < δ₀ := by
    rw [sqrt_dotProduct_fin_one]
    simp only [Matrix.cons_val_zero, abs_of_pos ha]
    linarith [min_le_left (δ₀ / 2) (Real.sqrt μ / 2)]
  have hb := (h ![a] hx₀).2 _ (isODESolutionOn_cubic a) (by ext i; fin_cases i; simp)
  -- `e^{-(μ - a²)t} → 0`, so eventually it is below `1/M`.
  have hlim : Tendsto (fun t : ℝ => Real.exp (-(μ - a ^ 2) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hM0 : 0 < M := by linarith
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / M))).and
    (eventually_ge_atTop 0)).exists
  have hbt := hb t ht0
  simp only [sqrt_dotProduct_fin_one, Matrix.cons_val_zero, abs_of_pos ha] at hbt
  rw [abs_div, abs_of_pos ha, abs_of_pos (Real.sqrt_pos.2 (by positivity))] at hbt
  have hw : 0 < 1 + 2 * a ^ 2 * t := by positivity
  have hs := Real.sqrt_pos.2 hw
  -- `√(1 + 2a²t) ≤ e^{a²t}`
  have hsq : Real.sqrt (1 + 2 * a ^ 2 * t) ≤ Real.exp (a ^ 2 * t) := by
    rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (2 * a ^ 2 * t)
    push_cast
    rw [← mul_assoc]; linarith
  have h1 : 1 ≤ M * Real.exp (-μ * t) * Real.sqrt (1 + 2 * a ^ 2 * t) := by
    rw [div_le_iff₀ hs] at hbt
    nlinarith
  have h2 : M * Real.exp (-μ * t) * Real.sqrt (1 + 2 * a ^ 2 * t) ≤
      M * Real.exp (-(μ - a ^ 2) * t) := by
    rw [mul_assoc, show -(μ - a ^ 2) * t = -μ * t + a ^ 2 * t by ring, Real.exp_add]
    gcongr
  have h3 : M * Real.exp (-(μ - a ^ 2) * t) < 1 := by
    calc M * Real.exp (-(μ - a ^ 2) * t) < M * (1 / M) := by gcongr
      _ = 1 := by field_simp
  linarith

/-- Helper (no book label, l09:ex:bistable): the denominator `x₀² + (1 - x₀²)e^{-2t}` of the
solution of `ẋ = x - x³` is positive for `t ≥ 0`. -/
lemma bistable_den_pos (x₀ t : ℝ) (ht : 0 ≤ t) :
    0 < x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t) := by
  have he := Real.exp_pos (-2 * t)
  have he1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [sq_nonneg x₀]

/-- Helper (no book label, l09:ex:bistable): `x(t) = x₀/√(x₀² + (1 - x₀²)e^{-2t})` solves
`ẋ = x - x³` for `t ≥ 0`. -/
lemma hasDerivAt_bistable_sol (x₀ t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s)))
      (x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) -
        (x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t))) ^ 3) t := by
  have hw := bistable_den_pos x₀ t ht
  have he : HasDerivAt (fun s => Real.exp (-2 * s)) (Real.exp (-2 * t) * -2) t := by
    exact (((hasDerivAt_id t).const_mul (-2)).exp).congr_deriv (by rw [mul_one]; rfl)
  have h1 : HasDerivAt (fun s => x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * s))
      ((1 - x₀ ^ 2) * (Real.exp (-2 * t) * -2)) t := (he.const_mul _).const_add _
  have hs := Real.sqrt_pos.2 hw
  refine ((hasDerivAt_const t x₀).div (h1.sqrt hw.ne') hs.ne').congr_deriv ?_
  have hsq := Real.sq_sqrt hw.le
  field_simp
  rw [neg_mul] at hsq
  rw [hsq]
  ring

/-- Helper (no book label, l09:ex:bistable): the explicit solution of `ẋ = x - x³` on
`[0, ∞)`. -/
lemma isODESolutionOn_bistable (x₀ : ℝ) :
    IsODESolutionOn (fun y : Fin 1 → ℝ => ![y 0 - y 0 ^ 3]) Set.univ (Set.Ici 0)
      (fun t => ![x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t))]) :=
  (isODESolutionOn_fin_one_iff (fun s => s - s ^ 3) _).2 fun t ht =>
    (hasDerivAt_bistable_sol x₀ t ht).hasDerivWithinAt

/-- Helper (no book label, l09:ex:bistable): every solution of `ẋ = x - x³` on `[0, ∞)` is
`x(t) = x₀/√(x₀² + (1 - x₀²)e^{-2t})`. -/
lemma eq_bistable_of_isODESolutionOn {x : ℝ → Fin 1 → ℝ}
    (hx : IsODESolutionOn (fun y : Fin 1 → ℝ => ![y 0 - y 0 ^ 3]) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t 0 =
      x 0 0 / Real.sqrt (x 0 0 ^ 2 + (1 - x 0 0 ^ 2) * Real.exp (-2 * t)) := by
  intro t ht
  have h := IsODESolutionOn.eq_of_locallyLipschitzOn
    (locallyLipschitzOn_fin_one (φ := fun s => s - s ^ 3) (by fun_prop)) hx
    (isODESolutionOn_bistable (x 0 0)) (by ext i; fin_cases i; simp) t ht
  simpa using congrFun h 0

/-- Helper (no book label, l09:ex:bistable): the solution of `ẋ = x - x³` from `x₀ ≠ 0` tends to
`x₀/|x₀| = ±1`. -/
lemma tendsto_bistable_sol {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun t => x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t))) atTop
      (𝓝 (x₀ / |x₀|)) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have h1 : Tendsto (fun t => x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) atTop
      (𝓝 (x₀ ^ 2 + (1 - x₀ ^ 2) * 0)) := tendsto_const_nhds.add (he.const_mul _)
  rw [mul_zero, add_zero] at h1
  have h2 := h1.sqrt
  rw [Real.sqrt_sq_eq_abs] at h2
  exact tendsto_const_nhds.div h2 (abs_pos.2 hx₀).ne'

/-- Helper (no book label, l09:ex:bistable): the solution of `ẋ = x - x³` is odd in `x₀`. -/
lemma bistable_sol_neg (x₀ t : ℝ) :
    -x₀ / Real.sqrt ((-x₀) ^ 2 + (1 - (-x₀) ^ 2) * Real.exp (-2 * t)) =
      -(x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t))) := by
  rw [neg_sq, neg_div]

/-- Helper (no book label, l09:ex:bistableclass): for `x₀ ∈ (0, 1]` the solution of `ẋ = x - x³`
is nondecreasing and stays in `[x₀, 1]`; for `x₀ ≥ 1` it is nonincreasing and stays in `[1, x₀]`. -/
lemma bistable_sol_mono {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (x₀ ≤ 1 → MonotoneOn (fun t => x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) *
      Real.exp (-2 * t))) (Set.Ici 0) ∧ ∀ t, 0 ≤ t →
        x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) ≤ 1) ∧
    (1 ≤ x₀ → AntitoneOn (fun t => x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) *
      Real.exp (-2 * t))) (Set.Ici 0) ∧ ∀ t, 0 ≤ t →
        1 ≤ x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t))) := by
  have hmono : ∀ s t : ℝ, s ≤ t → Real.exp (-2 * t) ≤ Real.exp (-2 * s) := fun s t h =>
    Real.exp_le_exp.2 (by linarith)
  have hsqrt : ∀ t, 0 ≤ t → 0 < Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) :=
    fun t ht => Real.sqrt_pos.2 (bistable_den_pos x₀ t ht)
  have hone : ∀ t, 0 ≤ t → (x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) ≤ 1 ↔
      x₀ ^ 2 ≤ x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) := fun t ht => by
    rw [div_le_one (hsqrt t ht), Real.le_sqrt hx₀.le (bistable_den_pos x₀ t ht).le]
  have hone' : ∀ t, 0 ≤ t → (1 ≤ x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) ↔
      x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t) ≤ x₀ ^ 2) := fun t ht => by
    rw [one_le_div (hsqrt t ht), Real.sqrt_le_left hx₀.le]
  refine ⟨fun h1 => ⟨fun s hs t ht hst => ?_, fun t ht => ?_⟩,
    fun h1 => ⟨fun s hs t ht hst => ?_, fun t ht => ?_⟩⟩
  · refine div_le_div_of_nonneg_left hx₀.le (hsqrt t ht) (Real.sqrt_le_sqrt ?_)
    have h2 : 0 ≤ 1 - x₀ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hmono s t hst) h2]
  · rw [hone t ht]
    have h2 : 0 ≤ 1 - x₀ ^ 2 := by nlinarith
    nlinarith [mul_nonneg h2 (Real.exp_pos (-2 * t)).le]
  · refine div_le_div_of_nonneg_left hx₀.le (hsqrt s hs) (Real.sqrt_le_sqrt ?_)
    have h2 : 1 - x₀ ^ 2 ≤ 0 := by nlinarith
    nlinarith [mul_le_mul_of_nonpos_left (hmono s t hst) h2]
  · rw [hone' t ht]
    have h2 : 1 - x₀ ^ 2 ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h2 (Real.exp_pos (-2 * t)).le]

/-- Helper (no book label, l09:ex:bistableclass): near `x₀ = 1` the solution of `ẋ = x - x³`
approaches `1` exponentially: `|x(t) - 1| ≤ 10e^{-2t}|x₀ - 1|` for `|x₀ - 1| < 1/2`. -/
lemma abs_bistable_sol_sub_one_le {x₀ : ℝ} (hx₀ : |x₀ - 1| < 1 / 2) (t : ℝ) (ht : 0 ≤ t) :
    |x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * t)) - 1| ≤
      10 * Real.exp (-2 * t) * |x₀ - 1| := by
  rw [abs_lt] at hx₀
  set e := Real.exp (-2 * t)
  set D := x₀ ^ 2 + (1 - x₀ ^ 2) * e
  have hD := bistable_den_pos x₀ t ht
  have he := Real.exp_pos (-2 * t)
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hD4 : 1 / 4 ≤ D := by
    have h4 : 0 ≤ x₀ ^ 2 - 1 / 4 := by nlinarith
    nlinarith [mul_nonneg h4 (sub_nonneg.2 he1)]
  set s := Real.sqrt D
  have hs : 0 < s := Real.sqrt_pos.2 hD
  have hss : s ^ 2 = D := Real.sq_sqrt hD.le
  set y := x₀ / s
  have hy : 0 < y := div_pos (by linarith) hs
  -- `(1 - y)(1 + y) D = (1 - x₀²) e`
  have hkey : (1 - y) * (1 + y) * D = (1 - x₀) * (1 + x₀) * e := by
    have : y * s = x₀ := div_mul_cancel₀ _ hs.ne'
    have : y ^ 2 * D = x₀ ^ 2 := by rw [← hss, ← this]; ring
    nlinarith
  have h1 : |y - 1| * (1 + y) * D = |x₀ - 1| * (1 + x₀) * e := by
    have := congrArg abs hkey
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hD, abs_of_pos (by linarith : 0 < 1 + y),
      abs_of_pos (by linarith : 0 < 1 + x₀), abs_of_pos he, abs_sub_comm 1 y,
      abs_sub_comm 1 x₀] at this
    exact this
  have hn := abs_nonneg (y - 1)
  have hn' := abs_nonneg (x₀ - 1)
  nlinarith [mul_nonneg hn hy.le, mul_nonneg hn' he.le, mul_nonneg (mul_nonneg hn hy.le) hD.le]

/-- Helper (no book label, l09:pro:shift): `z` solves the shifted equation `ż = f(z + c)` iff
`z + c` solves `ẋ = f(x)` (on `ℝⁿ`). -/
lemma isODESolutionOn_comp_add_iff (F : (Fin n → ℝ) → Fin n → ℝ) (c : Fin n → ℝ) (I : Set ℝ)
    (z : ℝ → Fin n → ℝ) :
    IsODESolutionOn (fun y => F (y + c)) Set.univ I z ↔
      IsODESolutionOn F Set.univ I (fun t => z t + c) := by
  simp only [IsODESolutionOn, Set.mem_univ, true_and, hasDerivWithinAt_add_const_iff]

/-- Helper (no book label, l09:ex:bistableclass): the solutions of `ẋ = x - x³` shifted to the
equilibrium `σ = ±1`: with `S(a, t) = a/√(a² + (1 - a²)e^{-2t})`, the solution of
`ż = f(z + σ)` from `w` is `σ(S(1 + σw, t) - 1)`, and every solution on `[0, ∞)` is this one. -/
lemma bistable_shift_sol {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∀ w : ℝ, ∃ z, IsODESolutionOn (fun y : Fin 1 → ℝ =>
      ![(y + ![σ]) 0 - (y + ![σ]) 0 ^ 3]) Set.univ (Set.Ici 0) z ∧ z 0 = ![w]) ∧
    ∀ z : ℝ → Fin 1 → ℝ, IsODESolutionOn (fun y : Fin 1 → ℝ =>
      ![(y + ![σ]) 0 - (y + ![σ]) 0 ^ 3]) Set.univ (Set.Ici 0) z → ∀ t, 0 ≤ t →
        z t 0 = σ * ((1 + σ * z 0 0) / Real.sqrt ((1 + σ * z 0 0) ^ 2 +
          (1 - (1 + σ * z 0 0) ^ 2) * Real.exp (-2 * t)) - 1) := by
  have hsh := fun z => isODESolutionOn_comp_add_iff (fun y : Fin 1 → ℝ => ![y 0 - y 0 ^ 3])
    ![σ] (Set.Ici 0) z
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  -- `σ S(1 + σw, t) = S(σ + w, t)`
  have hodd : ∀ w t : ℝ, σ * ((1 + σ * w) / Real.sqrt ((1 + σ * w) ^ 2 +
      (1 - (1 + σ * w) ^ 2) * Real.exp (-2 * t))) = (w + σ) / Real.sqrt ((w + σ) ^ 2 +
      (1 - (w + σ) ^ 2) * Real.exp (-2 * t)) := fun w t => by
    rcases hσ with h | h <;> subst h
    · ring_nf
    · rw [show w + -1 = -(1 + -1 * w) by ring, bistable_sol_neg]
      ring
  refine ⟨fun w => ⟨fun t => ![σ * ((1 + σ * w) / Real.sqrt ((1 + σ * w) ^ 2 +
      (1 - (1 + σ * w) ^ 2) * Real.exp (-2 * t)) - 1)], (hsh _).2 ?_, ?_⟩,
    fun z hz t ht => ?_⟩
  · have h := isODESolutionOn_bistable (w + σ)
    convert h using 2 with t
    ext i; fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, cons_val_zero]
    rw [← hodd]; ring
  · ext i; fin_cases i
    simp [hσσ, ← mul_assoc]
  · have h := eq_bistable_of_isODESolutionOn ((hsh z).1 hz) t ht
    simp only [Pi.add_apply, cons_val_zero] at h
    have h2 := hodd (z 0 0) t
    rw [mul_sub, h2, ← h, mul_one]
    ring

/-- Helper (no book label, l09:ex:bistableclass): the equilibrium `σ = ±1` of `ẋ = x - x³` (the
origin of `ż = f(z + σ)`) is exponentially and asymptotically stable, with region of attraction
`{z | σz + 1 > 0}`, and not globally asymptotically stable. -/
lemma bistable_shift_stability {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun y => ![(y + ![σ]) 0 - (y + ![σ]) 0 ^ 3]
    IsExponentiallyStable g Set.univ ∧ IsAsymptoticallyStable g Set.univ ∧
      regionOfAttraction g Set.univ = {z | 0 < σ * z 0 + 1} ∧
      ¬ IsGloballyAsymptoticallyStable g Set.univ := by
  intro g
  obtain ⟨hex, hsol⟩ := bistable_shift_sol hσ
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have habs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hex' : ∀ z₀ : Fin 1 → ℝ, ∃ z, IsODESolutionOn g Set.univ (Set.Ici 0) z ∧ z 0 = z₀ :=
    fun z₀ => by
      obtain ⟨z, hz, hz0⟩ := hex (z₀ 0)
      exact ⟨z, hz, by rw [hz0]; ext i; fin_cases i; rfl⟩
  have hes : IsExponentiallyStable g Set.univ := by
    refine ⟨10, 2, 1 / 2, by norm_num, by norm_num, by norm_num, fun z₀ hz₀ =>
      ⟨hex' z₀, fun z hz hz0 t ht => ?_⟩⟩
    rw [sqrt_dotProduct_fin_one] at hz₀ ⊢
    rw [sqrt_dotProduct_fin_one, hsol z hz t ht, hz0, abs_mul, habs, one_mul]
    have h1 : |1 + σ * z₀ 0 - 1| < 1 / 2 := by
      rw [add_sub_cancel_left, abs_mul, habs, one_mul]; exact hz₀
    have h2 := abs_bistable_sol_sub_one_le h1 t ht
    rwa [add_sub_cancel_left, abs_mul, habs, one_mul] at h2
  have hg : g = fun y : Fin 1 → ℝ => ![(fun s => (s + σ) - (s + σ) ^ 3) (y 0)] := by
    funext y; simp only [g, Pi.add_apply, cons_val_zero]
  have hlip : LocallyLipschitzOn Set.univ g := by
    rw [hg]; exact locallyLipschitzOn_fin_one (φ := fun s => (s + σ) - (s + σ) ^ 3) (by fun_prop)
  have hg0 : g 0 = 0 := by
    rw [hg]; ext i; fin_cases i
    simp only [Pi.zero_apply, zero_add, cons_val_zero, Fin.zero_eta, Fin.isValue]
    linear_combination (-σ) * hσσ
  have has := (stability_hierarchy Set.univ g isOpen_univ trivial hlip hg0).1 hes
  have hroa : regionOfAttraction g Set.univ = {z | 0 < σ * z 0 + 1} := by
    ext z₀
    simp only [regionOfAttraction, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨-, h⟩
      by_contra hneg
      obtain ⟨z, hz, hz0⟩ := hex' z₀
      have hlim := (continuous_apply 0).continuousAt.tendsto.comp (h z hz hz0)
      simp only [Pi.zero_apply] at hlim
      obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (Metric.ball_mem_nhds 0 one_pos)).and
        (eventually_ge_atTop 0)).exists
      simp only [Function.comp_apply, Real.dist_eq, sub_zero] at ht
      rw [hsol z hz t ht0, hz0, abs_mul, habs, one_mul] at ht
      have hD := Real.sqrt_pos.2 (bistable_den_pos (1 + σ * z₀ 0) t ht0)
      have hS : (1 + σ * z₀ 0) / Real.sqrt ((1 + σ * z₀ 0) ^ 2 +
          (1 - (1 + σ * z₀ 0) ^ 2) * Real.exp (-2 * t)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hD.le
      rw [abs_lt] at ht
      linarith
    · intro hpos
      refine ⟨hex' z₀, fun z hz hz0 => ?_⟩
      rw [tendsto_pi_nhds, Fin.forall_fin_one, Pi.zero_apply]
      have hpos' : 0 < 1 + σ * z₀ 0 := by linarith
      have h := tendsto_bistable_sol hpos'.ne'
      rw [abs_of_pos hpos', div_self hpos'.ne'] at h
      have h2 := (h.sub_const 1).const_mul σ
      rw [sub_self, mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hsol z hz t ht, hz0]
  refine ⟨hes, has, hroa, fun hgas => ?_⟩
  have h := hgas.2 ▸ Set.mem_univ (![-2 * σ] : Fin 1 → ℝ)
  rw [hroa] at h
  simp only [Set.mem_ofPred_eq, cons_val_zero] at h
  nlinarith [hσσ]

/-- Helper (no book label, l09:ex:pendulumlyap): asymptotic stability on a smaller domain
`D' ⊆ D` gives asymptotic stability on `D` when `f` is locally Lipschitz on `D` (solutions in `D`
are unique, so each coincides with the solution in `D'`). -/
lemma isAsymptoticallyStable_of_subset {f : (Fin n → ℝ) → Fin n → ℝ} {D D' : Set (Fin n → ℝ)}
    (h : IsAsymptoticallyStable f D') (hDD : D' ⊆ D) (hf : LocallyLipschitzOn D f) :
    IsAsymptoticallyStable f D := by
  have hmono : ∀ {x}, IsODESolutionOn f D' (Set.Ici 0) x → IsODESolutionOn f D (Set.Ici 0) x :=
    fun hx t ht => ⟨hDD (hx t ht).1, (hx t ht).2⟩
  obtain ⟨hst, δ₀, hδ₀, has⟩ := h
  refine ⟨fun ε hε => ?_, δ₀, hδ₀, fun x₀ hx₀ => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hst ε hε
    refine ⟨δ, hδ, fun x₀ hx₀ => ?_⟩
    obtain ⟨⟨y, hy, hy0⟩, hb⟩ := h x₀ hx₀
    refine ⟨⟨y, hmono hy, hy0⟩, fun x hx hx0 t ht => ?_⟩
    rw [IsODESolutionOn.eq_of_locallyLipschitzOn hf hx (hmono hy) (hx0.trans hy0.symm) t ht]
    exact hb y hy hy0 t ht
  · obtain ⟨⟨y, hy, hy0⟩, hb⟩ := has x₀ hx₀
    refine ⟨⟨y, hmono hy, hy0⟩, fun x hx hx0 => (hb y hy hy0).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [IsODESolutionOn.eq_of_locallyLipschitzOn hf hx (hmono hy) (hx0.trans hy0.symm) t ht]

/-- Helper (no book label, l09:ex:oscstable): a linear vector field is locally Lipschitz. -/
lemma locallyLipschitzOn_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (D : Set (Fin n → ℝ)) :
    LocallyLipschitzOn D (fun y => A *ᵥ y) :=
  (Matrix.mulVecLin A).toContinuousLinearMap.lipschitzWith.locallyLipschitz.locallyLipschitzOn

/-- Helper (no book label, l09:ex:oscstable): the rotation `x(t) = [cos t  sin t; -sin t  cos t]x₀`
solves `ẋ = [0 1; -1 0]x`. -/
lemma isODESolutionOn_rotation (x₀ : Fin 2 → ℝ) :
    IsODESolutionOn (fun y => !![0, 1; -1, 0] *ᵥ y) Set.univ (Set.Ici 0)
      (fun t => !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ x₀) := by
  intro t _
  refine ⟨trivial, HasDerivAt.hasDerivWithinAt ?_⟩
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta]
    convert ((Real.hasDerivAt_cos t).mul_const (x₀ 0)).add
      ((Real.hasDerivAt_sin t).mul_const (x₀ 1)) using 1
    simp
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, Fin.mk_one]
    convert ((Real.hasDerivAt_sin t).neg.mul_const (x₀ 0)).add
      ((Real.hasDerivAt_cos t).mul_const (x₀ 1)) using 1
    simp
    ring

/-- Helper (no book label, l09:ex:oscstable): every solution of `ẋ = [0 1; -1 0]x` on `[0, ∞)` is
the rotation of its initial state. -/
lemma eq_rotation_of_isODESolutionOn {x : ℝ → Fin 2 → ℝ}
    (hx : IsODESolutionOn (fun y => !![0, 1; -1, 0] *ᵥ y) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ x 0 :=
  IsODESolutionOn.eq_of_locallyLipschitzOn (locallyLipschitzOn_mulVec _ _) hx
    (isODESolutionOn_rotation (x 0)) (by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two])

/-- Helper (no book label, l09:ex:oscstable): rotations preserve the Euclidean norm. -/
lemma rotation_dotProduct (t : ℝ) (v : Fin 2 → ℝ) :
    (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ v) ⬝ᵥ
      (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ v) = v ⬝ᵥ v := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq t

/-- Helper (no book label, l09:ex:oscstable, l09:pro:hierarchy): the origin of the harmonic
oscillator is stable (`δ = ε`). -/
lemma isLyapunovStable_rotation :
    IsLyapunovStable (fun y => !![(0 : ℝ), 1; -1, 0] *ᵥ y) Set.univ := by
  intro ε hε
  refine ⟨ε, hε, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_rotation x₀, ?_⟩, fun x hx h0 t ht => ?_⟩⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [eq_rotation_of_isODESolutionOn hx t ht, rotation_dotProduct, h0]
    exact hx₀

/-- Helper (no book label, l09:ex:oscstable, l09:pro:hierarchy): the origin of the harmonic
oscillator is not asymptotically stable. -/
lemma not_isAsymptoticallyStable_rotation :
    ¬ IsAsymptoticallyStable (fun y => !![(0 : ℝ), 1; -1, 0] *ᵥ y) Set.univ := by
  rintro ⟨_, δ, hδ, h⟩
  have hv : Real.sqrt (![δ / 2, 0] ⬝ᵥ ![δ / 2, 0]) = δ / 2 := by
    simp [dotProduct, Fin.sum_univ_two, Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ δ / 2)]
  have hx0 : (fun t => !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ ![δ / 2, 0]) 0 =
      ![δ / 2, 0] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hb := (h ![δ / 2, 0] (by rw [hv]; linarith)).2 _ (isODESolutionOn_rotation _) hx0
  have hc : Tendsto (fun t => Real.sqrt
      ((!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ ![δ / 2, 0]) ⬝ᵥ
        (!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] *ᵥ ![δ / 2, 0]))) atTop
      (𝓝 (δ / 2)) := by
    simp only [rotation_dotProduct, hv, tendsto_const_nhds]
  have := tendsto_nhds_unique hb hc
  linarith

/-- `l09:pro:hierarchy` (part: strictness) Neither implication can be reversed: some system
(satisfying the standing assumption) is stable but not asymptotically stable, and some is
asymptotically but not exponentially stable.
DECISION: "cannot be reversed" is the existence of such systems, in some dimension, on `D = ℝⁿ` (the
book's witnesses: the harmonic oscillator and `ẋ = -x³`). -/
theorem stability_hierarchy_strict :
    (∃ (k : ℕ) (f : (Fin k → ℝ) → Fin k → ℝ), LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
      IsLyapunovStable f Set.univ ∧ ¬ IsAsymptoticallyStable f Set.univ) ∧
    (∃ (k : ℕ) (f : (Fin k → ℝ) → Fin k → ℝ), LocallyLipschitzOn Set.univ f ∧ f 0 = 0 ∧
      IsAsymptoticallyStable f Set.univ ∧ ¬ IsExponentiallyStable f Set.univ) := by
  exact ⟨⟨2, _, locallyLipschitzOn_mulVec _ _, by simp, isLyapunovStable_rotation,
      not_isAsymptoticallyStable_rotation⟩,
    ⟨1, _, locallyLipschitzOn_fin_one (φ := fun s => -s ^ 3) (by fun_prop),
      by ext i; fin_cases i; simp, isGloballyAsymptoticallyStable_cubic.1,
      not_isExponentiallyStable_cubic⟩⟩

/-- `l09:def:pdf` For `D ⊆ ℝⁿ` open with `0 ∈ D`, a continuous `V : D → ℝ` is positive definite
on `D` if `V(0) = 0` and `V(x) > 0` on `D \ {0}`; positive semidefinite if `V(0) = 0` and
`V ≥ 0` on `D`; negative (semi)definite if `-V` is positive (semi)definite; radially unbounded
if `D = ℝⁿ` and `V(x) → ∞` as `‖x‖₂ → ∞`.
DECISION: continuity is part of `IsPosDefFun` / `IsPosSemidefFun`; negative (semi)definite is
written `IsPosDefFun D (fun x => -V x)` (no separate name); `IsRadiallyUnbounded V` is about `V`
on `ℝⁿ`. -/
theorem isPosDefFun_iff (D : Set (Fin n → ℝ)) (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) :
    (IsPosDefFun D V ↔ ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → 0 < V x) ∧
    (IsPosSemidefFun D V ↔ ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, 0 ≤ V x) ∧
    (IsPosDefFun D (fun x => -V x) ↔
      ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, x ≠ 0 → V x < 0) ∧
    (IsPosSemidefFun D (fun x => -V x) ↔ ContinuousOn V D ∧ V 0 = 0 ∧ ∀ x ∈ D, V x ≤ 0) ∧
    (IsRadiallyUnbounded V ↔
      ∀ M : ℝ, ∃ R : ℝ, ∀ x : Fin n → ℝ, R ≤ Real.sqrt (x ⬝ᵥ x) → M ≤ V x) := by
  have _ := hD
  have _ := h0
  have hc : ContinuousOn (fun x => -V x) D ↔ ContinuousOn V D :=
    ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
  refine ⟨Iff.rfl, Iff.rfl, ?_, ?_, Iff.rfl⟩
  · simp only [IsPosDefFun, neg_eq_zero, Left.neg_pos_iff]
    exact and_congr_left' hc
  · simp only [IsPosSemidefFun, neg_eq_zero, Left.nonneg_neg_iff]
    exact and_congr_left' hc

/-- `l09:pro:quadratic` For `P = Pᵀ` with eigenvalues `λ_min(P) ≤ ⋯ ≤ λ_max(P)` and
`V(x) = xᵀPx`: `V` is positive definite on `ℝⁿ` iff `P > 0`, and then
`λ_min(P)‖x‖₂² ≤ V(x) ≤ λ_max(P)‖x‖₂²` for all `x`, so `V` is radially unbounded.
DECISION: eigenvalues with repetition through `χ_P = ∏ᵢ (X - λᵢ)` (approved
`conv-eigenvalue-lists`); `λ_min`, `λ_max` are `⨅ᵢ λᵢ`, `⨆ᵢ λᵢ`. The matrix bounds are
`quadForm_bounds_of_charpoly_eq_prod` (`Foundations/Spectrum`); this wrapper is about positive
definite functions. -/
theorem isPosDefFun_quadForm_iff (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) (lam : Fin n → ℝ)
    (hlam : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    (IsPosDefFun Set.univ (fun x => x ⬝ᵥ (P *ᵥ x)) ↔ P.PosDef) ∧
    (P.PosDef →
      (∀ x : Fin n → ℝ, (⨅ i, lam i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧
        x ⬝ᵥ (P *ᵥ x) ≤ (⨆ i, lam i) * (x ⬝ᵥ x)) ∧
      IsRadiallyUnbounded (fun x => x ⬝ᵥ (P *ᵥ x))) := by
  have hH : P.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hP]
  have hbounds := quadForm_bounds_of_charpoly_eq_prod P hP lam hlam
  refine ⟨⟨fun h => ?_, fun h => ⟨?_, by simp, fun x _ hx => ?_⟩⟩, fun h => ⟨hbounds, ?_⟩⟩
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x hx => ?_⟩
    simpa using h.2.2 x trivial hx
  · exact (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn
  · simpa using (posDef_iff_dotProduct_mulVec.1 h).2 hx
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      intro M
      refine ⟨1, fun x hx => ?_⟩
      have : x ⬝ᵥ x = 0 := by simp [dotProduct]
      rw [this, Real.sqrt_zero] at hx
      norm_num at hx
    · have hlpos : ∀ i, 0 < lam i := fun i => by
        have h0 : P.charpoly.eval (lam i) = 0 := by
          rw [hlam, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        obtain ⟨v, hv, hPv⟩ := (exists_mulVec_eq_smul_iff_det P (lam i)).2
          ((mem_spectrum_iff_det P (lam i)).1 ((mem_spectrum_iff_charpoly_eval P (lam i)).2 h0))
        have hpos : 0 < v ⬝ᵥ (P *ᵥ v) := by simpa using (posDef_iff_dotProduct_mulVec.1 h).2 hv
        rw [hPv, dotProduct_smul, smul_eq_mul] at hpos
        have hvv : 0 < v ⬝ᵥ v := by
          have := (posDef_iff_dotProduct_mulVec.1 (PosDef.one (n := Fin n) (R := ℝ))).2 hv
          simpa using this
        exact pos_of_mul_pos_left hpos hvv.le
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := lam)
      have hm : 0 < ⨅ i, lam i := hi₀ ▸ hlpos i₀
      -- radially unbounded from the lower bound `λ_min ‖x‖₂²`
      intro M
      refine ⟨Real.sqrt (|M| / ⨅ i, lam i), fun x hx => ?_⟩
      have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      have h1 : |M| / (⨅ i, lam i) ≤ x ⬝ᵥ x := (Real.sqrt_le_sqrt_iff h0).1 hx
      rw [div_le_iff₀ hm] at h1
      linarith [(hbounds x).1, le_abs_self M, mul_comm (⨅ i, lam i) (x ⬝ᵥ x)]

/-- `l09:def:lie` For `V : D → ℝ` continuously differentiable and `f : D → ℝⁿ`, the derivative of
`V` along the trajectories of `ẋ = f(x)` is `V̇(x) = (∂V/∂x)(x) f(x) = ∑ᵢ (∂V/∂xᵢ)(x) fᵢ(x) =
∇V(x) · f(x)`; along any solution, `d/dt V(x(t)) = V̇(x(t))`.
DECISION: `V̇` is `lieDeriv V f` (`fderiv ℝ V x (f x)`); `∂V/∂xᵢ` is the derivative in the
direction of the `i`-th unit vector; `D` open (so derivatives are two-sided in space); the chain
rule is stated for every solution on any set of times `I`, with the derivative within `I`. -/
theorem lieDeriv_eq (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (V : (Fin n → ℝ) → ℝ)
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (hV : ContDiffOn ℝ 1 V D) :
    (∀ x ∈ D, lieDeriv V f x = fderiv ℝ V x (f x) ∧
      lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i ∧
      lieDeriv V f x = (fun i => fderiv ℝ V x (Pi.single i 1)) ⬝ᵥ f x) ∧
    ∀ (I : Set ℝ) (x : ℝ → Fin n → ℝ), IsODESolutionOn f D I x → ∀ t ∈ I,
      HasDerivWithinAt (fun s => V (x s)) (lieDeriv V f (x t)) I t := by
  have _ := hf
  have hsum : ∀ x, lieDeriv V f x = ∑ i, fderiv ℝ V x (Pi.single i 1) * f x i := by
    intro x
    unfold lieDeriv
    conv_lhs => rw [← Finset.univ_sum_single (f x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (f x i) : Fin n → ℝ) = f x i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun x _ => ⟨rfl, hsum x, (hsum x).trans rfl⟩, fun I x hx t ht => ?_⟩
  have hd : DifferentiableAt ℝ V (x t) :=
    (hV.differentiableOn one_ne_zero).differentiableAt (hD.mem_nhds (hx t ht).1)
  exact hd.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2

/-- `l09:def:invariant` For `ẋ = f(x)`, `f` locally Lipschitz on the open `D`, a set `S ⊆ D` is
positively invariant if every solution starting in `S` remains in `S` for all `t ≥ 0`, and
invariant if in addition every solution starting in `S` is defined and remains in `S` for all
`t ≤ 0`.
DECISION: "remains in `S` for all `t ≥ 0`" includes that the solution is defined for all
`t ≥ 0`; solutions "for `t ≤ 0`" are solutions on `(-∞, 0]` with `x(0) ∈ S`. -/
theorem isInvariantSet_iff (D S : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) :
    (IsPosInvariantSet f D S ↔ S ⊆ D ∧ ∀ x₀ ∈ S,
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t → x t ∈ S) ∧
    (IsInvariantSet f D S ↔ IsPosInvariantSet f D S ∧ ∀ x₀ ∈ S,
      (∃ x, IsODESolutionOn f D (Set.Iic 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Iic 0) x → x 0 = x₀ → ∀ t, t ≤ 0 → x t ∈ S) := by
  -- The standing hypotheses play no role: the equivalences are definitional.
  have _ := hD; have _ := hf
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `l09:thm:stable` Let `D ⊆ ℝⁿ` be open with `0 ∈ D`, `f : D → ℝⁿ` locally Lipschitz with
`f(0) = 0`, and `V : D → ℝ` continuously differentiable with `V(0) = 0`, `V(x) > 0` on `D \ {0}`
and `V̇(x) ≤ 0` on `D`. Then the origin is stable.
Proof: the trap `exists_lyapunov_trap` (`Stability/LyapunovSolutions`), whose existence part is the
continuation theorem of `Foundations/ODEContinuation` (formerly deferred on foundations). -/
theorem isLyapunovStable_of_lyapunov (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) :
    IsLyapunovStable f D := by
  have _ := hf0
  intro ε hε
  obtain ⟨r, δ, hδ, -, hrε, Ω, -, -, hΩr, hball, htrap⟩ :=
    exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot hε
  exact ⟨δ, hδ, fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 t ht =>
    (hΩr _ ((htrap x₀ (hball x₀ hx₀)).2 x hx hx0 t ht)).trans_le hrε⟩⟩

/-- `l09:thm:as` Under the hypotheses of `l09:thm:stable`, if moreover `V̇(x) < 0` on `D \ {0}`,
the origin is asymptotically stable; if moreover `D = ℝⁿ` and `V` is radially unbounded, it is
globally asymptotically stable.
Proof: solutions from the trap of `l09:thm:stable` (globally: from the compact sublevel sets of the
radially unbounded `V`) exist on `[0, ∞)` and converge (`tendsto_zero_of_lyapunov`). -/
theorem isAsymptoticallyStable_of_lyapunov (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (hVneg : ∀ x ∈ D, x ≠ 0 → lieDeriv V f x < 0) :
    IsAsymptoticallyStable f D ∧
    (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStable f D) := by
  have hstab := isLyapunovStable_of_lyapunov D f V hD h0 hf hf0 hV hV0 hVpos hVdot
  have hAS : IsAsymptoticallyStable f D := by
    refine ⟨hstab, ?_⟩
    obtain ⟨r, δ, hδ, -, -, Ω, hΩc, hΩD, -, hball, htrap⟩ :=
      exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot one_pos
    refine ⟨δ, hδ, fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 => ?_⟩⟩
    have := tendsto_zero_of_lyapunov hD hf hV hV0 hVpos hVneg hΩc hΩD hx
      fun t ht => (htrap x₀ (hball x₀ hx₀)).2 x hx hx0 t ht
    simpa [Function.comp_def] using (continuous_sqrt_dotProduct.tendsto (0 : Fin n → ℝ)).comp this
  refine ⟨hAS, ?_⟩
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
  refine ⟨exists_isODESolutionOn_of_isCompact_sublevel isOpen_univ hf hVd hVdot hS
    (Set.mem_univ _) le_rfl, fun x hx hx0 => ?_⟩
  refine tendsto_zero_of_lyapunov isOpen_univ hf hV hV0 hVpos hVneg hS (Set.subset_univ _) hx
    fun t ht => ⟨Set.mem_univ _, ?_⟩
  have := antitoneOn_comp_of_isODESolutionOn isOpen_univ hVd hVdot hx
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simpa [hx0] using this

/-- `l09:thm:es` Let `D`, `f`, `V` be as in `l09:thm:stable`, with `c₁, c₂, c₃ > 0` such that
`c₁‖x‖₂² ≤ V(x) ≤ c₂‖x‖₂²` and `V̇(x) ≤ -c₃‖x‖₂²` on `D`. Then the origin is exponentially
stable, with `‖x(t)‖₂ ≤ √(c₂/c₁) e^{-(c₃/(2c₂))t} ‖x(0)‖₂` for every `x(0)` in a neighborhood of
the origin. If `D = ℝⁿ` the bound holds for every `x(0)` and the origin is globally exponentially
stable.
DECISION: "a neighborhood of the origin" is a set `U ∈ 𝓝 0`, on which every initial state has a
solution on `[0, ∞)`, and every such solution obeys the bound.
Proof: existence from the trap of `l09:thm:stable` (globally: from the compact sublevel sets
`{V ≤ V(x₀)}`), the bound along every solution from `sqrt_dotProduct_le_of_lyapunov_decay`. -/
theorem isExponentiallyStable_of_lyapunov (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : LocallyLipschitzOn D f) (hf0 : f 0 = 0) (hV : ContDiffOn ℝ 1 V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0)
    (c₁ c₂ c₃ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hbounds : ∀ x ∈ D, c₁ * (x ⬝ᵥ x) ≤ V x ∧ V x ≤ c₂ * (x ⬝ᵥ x))
    (hdecay : ∀ x ∈ D, lieDeriv V f x ≤ -c₃ * (x ⬝ᵥ x)) :
    IsExponentiallyStable f D ∧
    (∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
      (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
        Real.sqrt (x t ⬝ᵥ x t) ≤
          Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
    (D = Set.univ →
      (∀ x₀ : Fin n → ℝ, (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤
            Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
      IsGloballyExponentiallyStable f D) := by
  have _ := hf0
  have hVd : DifferentiableOn ℝ V D := hV.differentiableOn one_ne_zero
  have hbound : ∀ x, IsODESolutionOn f D (Set.Ici 0) x → ∀ x₀, x 0 = x₀ → ∀ t, 0 ≤ t →
      Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
    rintro x hx _ rfl t ht
    exact sqrt_dotProduct_le_of_lyapunov_decay hD hVd hc₁ hc₂ hc₃.le hbounds hdecay hx t ht
  set M := max 1 (Real.sqrt (c₂ / c₁))
  have hM : ∀ t : ℝ, ∀ x₀ : Fin n → ℝ,
      Real.sqrt (c₂ / c₁) * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) ≤
        M * Real.exp (-(c₃ / (2 * c₂)) * t) * Real.sqrt (x₀ ⬝ᵥ x₀) := fun t x₀ => by
    gcongr
    exact le_max_right _ _
  have hμ : 0 < c₃ / (2 * c₂) := by positivity
  obtain ⟨r, δ, hδ, -, -, Ω, -, -, -, hball, htrap⟩ :=
    exists_lyapunov_trap hD h0 hf hV hV0 hVpos hVdot one_pos
  refine ⟨⟨M, c₃ / (2 * c₂), δ, le_max_left _ _, hμ, hδ, fun x₀ hx₀ =>
      ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 t ht =>
        (hbound x hx x₀ hx0 t ht).trans (hM t x₀)⟩⟩,
    ⟨{x | Real.sqrt (x ⬝ᵥ x) < δ},
      (isOpen_lt continuous_sqrt_dotProduct continuous_const).mem_nhds (by simpa using hδ),
      fun x₀ hx₀ => ⟨(htrap x₀ (hball x₀ hx₀)).1, fun x hx hx0 => hbound x hx x₀ hx0⟩⟩, ?_⟩
  rintro rfl
  have hVc : Continuous V := continuousOn_univ.1 hV.continuousOn
  have hglob : ∀ x₀ : Fin n → ℝ, ∃ x, IsODESolutionOn f Set.univ (Set.Ici 0) x ∧ x 0 = x₀ := by
    intro x₀
    have hS : IsCompact {x ∈ (Set.univ : Set (Fin n → ℝ)) | V x ≤ V x₀} :=
      (isCompact_sqrt_dotProduct_le (Real.sqrt (V x₀ / c₁))).of_isClosed_subset
        (isClosed_univ.inter (isClosed_le hVc continuous_const)) fun x hx =>
          Real.sqrt_le_sqrt ((le_div_iff₀ hc₁).2
            (by linarith [(hbounds x (Set.mem_univ _)).1, hx.2]))
    exact exists_isODESolutionOn_of_isCompact_sublevel isOpen_univ hf hVd hVdot hS
      (Set.mem_univ _) le_rfl
  exact ⟨fun x₀ => ⟨hglob x₀, fun x hx hx0 => hbound x hx x₀ hx0⟩,
    ⟨M, c₃ / (2 * c₂), le_max_left _ _, hμ, fun x₀ => ⟨hglob x₀, fun x hx hx0 t ht =>
      (hbound x hx x₀ hx0 t ht).trans (hM t x₀)⟩⟩⟩

/-- Helper (no book label): a compact sublevel set `{x ∈ D | V x ≤ c}` of a function with
`V̇ ≤ 0` on `D` is positively invariant (existence on `[0, ∞)` from the continuation theorem,
`Foundations/ODEContinuation`). -/
theorem isPosInvariantSet_of_isCompact_sublevel {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} {V : (Fin n → ℝ) → ℝ} {c : ℝ} (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) (hV : DifferentiableOn ℝ V D)
    (hVdot : ∀ x ∈ D, lieDeriv V f x ≤ 0) (hS : IsCompact {x ∈ D | V x ≤ c}) :
    IsPosInvariantSet f D {x ∈ D | V x ≤ c} := by
  refine ⟨fun x hx => hx.1, fun x₀ hx₀ =>
    ⟨exists_isODESolutionOn_of_isCompact_sublevel hD hf hV hVdot hS hx₀.1 hx₀.2,
      fun x hx hx0 t ht => ⟨(hx t (Set.mem_Ici.2 ht)).1, ?_⟩⟩⟩
  have := antitoneOn_comp_of_isODESolutionOn hD hV hVdot hx
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hx0] at this
  exact this.trans hx₀.2

/-- Helper (no book label, l09:thm:dt): if `V` strictly decreases along `x(t+1) = f(x(t))` off the
origin and the trajectory stays in a compact `S ⊆ D` that `f` maps into `D`, the trajectory
converges to the origin. -/
lemma tendsto_iterate_of_lyapunov_dt {D S : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin n → ℝ}
    {V : (Fin n → ℝ) → ℝ} (hS : IsCompact S) (hSD : S ⊆ D) (hfS : ∀ x ∈ S, f x ∈ D)
    (hf : ContinuousOn f D) (hV : ContinuousOn V D) (hV0 : V 0 = 0)
    (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x) (hVdec : ∀ x ∈ D, f x ∈ D → V (f x) ≤ V x)
    (hVlt : ∀ x ∈ D, x ≠ 0 → f x ∈ D → V (f x) < V x) {x₀ : Fin n → ℝ}
    (hx : ∀ t : ℕ, f^[t] x₀ ∈ S) : Tendsto (fun t : ℕ => f^[t] x₀) atTop (𝓝 0) := by
  have hVnn : ∀ x ∈ D, 0 ≤ V x := fun x hx => by
    by_cases h : x = 0
    · rw [h, hV0]
    · exact (hVpos x hx h).le
  set v : ℕ → ℝ := fun t => V (f^[t] x₀)
  have hstep : ∀ t, v (t + 1) ≤ v t := fun t => by
    simp only [v, Function.iterate_succ_apply']
    exact hVdec _ (hSD (hx t)) (hfS _ (hx t))
  have hanti : Antitone v := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (Set.range v) := ⟨0, by
    rintro _ ⟨t, rfl⟩; exact hVnn _ (hSD (hx t))⟩
  have hlim : Tendsto v atTop (𝓝 (⨅ t, v t)) := tendsto_atTop_ciInf hanti hbdd
  have hc0 : 0 ≤ ⨅ t, v t := le_ciInf fun t => hVnn _ (hSD (hx t))
  -- the limit of `V(x(t))` is `0`
  have hc : ⨅ t, v t = 0 := by
    by_contra hne
    set c := ⨅ t, v t
    have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
    set K := S ∩ V ⁻¹' Set.Ici c
    have hKc : IsCompact K := hS.of_isClosed_subset
      ((hV.mono hSD).preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici)
      Set.inter_subset_left
    have hg : ContinuousOn (fun x => V x - V (f x)) K :=
      ((hV.mono hSD).mono Set.inter_subset_left).sub
        (hV.comp ((hf.mono hSD).mono Set.inter_subset_left) fun x hx => hfS x hx.1)
    obtain ⟨γ, hγ, hγK⟩ := exists_pos_le_of_isCompact hKc hg fun x hx => by
      have hx0 : x ≠ 0 := by
        rintro rfl
        have : c ≤ V 0 := hx.2
        rw [hV0] at this; linarith
      exact sub_pos.2 (hVlt x (hSD hx.1) hx0 (hfS x hx.1))
    have hdec : ∀ t, v (t + 1) ≤ v t - γ := fun t => by
      have h := hγK (f^[t] x₀) ⟨hx t, show c ≤ v t from ciInf_le hbdd t⟩
      simp only [v, Function.iterate_succ_apply']
      linarith
    have hlin : ∀ t : ℕ, v t ≤ v 0 - t * γ := fun t => by
      induction t with
      | zero => simp
      | succ t ih => have := hdec t; push_cast; linarith
    obtain ⟨t, ht⟩ := exists_nat_gt (v 0 / γ)
    have h1 := hlin t
    have h2 : c ≤ v t := ciInf_le hbdd t
    rw [div_lt_iff₀ hγ] at ht
    linarith
  rw [hc] at hlim
  rw [tendsto_nhds]
  intro U hU h0U
  have hK3 : IsCompact (S ∩ Uᶜ) := hS.inter_right hU.isClosed_compl
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_of_isCompact hK3 ((hV.mono hSD).mono Set.inter_subset_left)
    fun x hx => hVpos x (hSD hx.1) (fun h => hx.2 (h ▸ h0U))
  filter_upwards [hlim.eventually (gt_mem_nhds hm)] with t ht
  by_contra hU'
  have := hmK _ ⟨hx t, hU'⟩
  exact absurd ht (not_lt.2 this)

/-- `l09:thm:dt` Let `D ⊆ ℝⁿ` be open with `0 ∈ D`, `f : D → ℝⁿ` continuous with `f(0) = 0`, and
`V : D → ℝ` continuous with `V(0) = 0`, `V > 0` on `D \ {0}` and `V(f(x)) ≤ V(x)` for `x ∈ D` with
`f(x) ∈ D`. Then the origin of `x(t+1) = f(x(t))` is stable. If moreover `V(f(x)) < V(x)` for
`x ∈ D \ {0}` with `f(x) ∈ D`, it is asymptotically stable; and if moreover `D = ℝⁿ` and `V` is
radially unbounded, globally asymptotically stable.
DECISION: the discrete-time notions are those of §9.2 with `t ∈ ℕ` and the solution
`x(t) = f^t(x(0))`, defined while it stays in `D` (`IsLyapunovStableDT` etc.); the standing
Lipschitz assumption is replaced, as the book says, by continuity of `f`. -/
theorem isLyapunovStableDT_of_lyapunov (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (V : (Fin n → ℝ) → ℝ)
    (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContinuousOn f D) (hf0 : f 0 = 0)
    (hV : ContinuousOn V D) (hV0 : V 0 = 0) (hVpos : ∀ x ∈ D, x ≠ 0 → 0 < V x)
    (hVdec : ∀ x ∈ D, f x ∈ D → V (f x) ≤ V x) :
    IsLyapunovStableDT f D ∧
    ((∀ x ∈ D, x ≠ 0 → f x ∈ D → V (f x) < V x) →
      IsAsymptoticallyStableDT f D ∧
      (D = Set.univ → IsRadiallyUnbounded V → IsGloballyAsymptoticallyStableDT f D)) := by
  set e : (Fin n → ℝ) → ℝ := fun x => Real.sqrt (x ⬝ᵥ x)
  have he0 : e 0 = 0 := by simp [e]
  have hfc : ContinuousAt f 0 := hf.continuousAt (hD.mem_nhds h0)
  have hVc : ContinuousAt V 0 := hV.continuousAt (hD.mem_nhds h0)
  -- sublevel-set argument: trajectories starting close stay in a small ball inside `D`
  have key : ∀ ε > 0, ∃ r' > 0, r' ≤ ε ∧ (∀ x, e x ≤ r' → x ∈ D ∧ f x ∈ D) ∧
      ∃ δ > 0, ∀ x₀, e x₀ < δ → ∀ t : ℕ, e (f^[t] x₀) < r' := by
    intro ε hε
    obtain ⟨ρ, hρ, hρD⟩ := exists_sqrt_dotProduct_lt_subset (hD.mem_nhds h0)
    set r := min ε (ρ / 2) with hr_def
    have hr : 0 < r := lt_min hε (by linarith)
    have hrD : ∀ x, e x ≤ r → x ∈ D := fun x hx =>
      hρD x (hx.trans_lt ((min_le_right _ _).trans_lt (by linarith)))
    have hU : f ⁻¹' {y | e y < r} ∈ 𝓝 0 := hfc.preimage_mem_nhds (by
      rw [hf0]
      exact (continuous_sqrt_dotProduct.isOpen_preimage _ isOpen_Iio).mem_nhds
        (show e 0 < r by rw [he0]; exact hr))
    obtain ⟨ρ', hρ', hρ'U⟩ := exists_sqrt_dotProduct_lt_subset hU
    set r' := min (ρ' / 2) r with hr'_def
    have hr' : 0 < r' := lt_min (by linarith) hr
    have hr'r : r' ≤ r := min_le_right _ _
    have hfr : ∀ x, e x ≤ r' → e (f x) < r := fun x hx =>
      hρ'U x (hx.trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    set K := {x : Fin n → ℝ | r' ≤ e x ∧ e x ≤ r}
    have hKc : IsCompact K := (isCompact_sqrt_dotProduct_le r).of_isClosed_subset
      ((isClosed_le continuous_const continuous_sqrt_dotProduct).inter
        (isClosed_le continuous_sqrt_dotProduct continuous_const)) fun x hx => hx.2
    obtain ⟨α, hα, hαK⟩ := exists_pos_le_of_isCompact hKc (hV.mono fun x hx => hrD x hx.2)
      fun x hx => hVpos x (hrD x hx.2) (by
        rintro rfl
        have := hx.1; rw [he0] at this; linarith)
    have hW : V ⁻¹' Set.Iio α ∈ 𝓝 0 := hVc.preimage_mem_nhds (by rw [hV0]; exact Iio_mem_nhds hα)
    obtain ⟨δ', hδ', hδ'W⟩ := exists_sqrt_dotProduct_lt_subset hW
    refine ⟨r', hr', hr'r.trans (min_le_left _ _), fun x hx => ⟨hrD x (hx.trans hr'r),
      hrD _ (hfr x hx).le⟩, min δ' r', lt_min hδ' hr', fun x₀ hx₀ => ?_⟩
    have hinv : ∀ t : ℕ, e (f^[t] x₀) < r' ∧ V (f^[t] x₀) < α := by
      intro t
      induction t with
      | zero => exact ⟨hx₀.trans_le (min_le_right _ _), hδ'W x₀ (hx₀.trans_le (min_le_left _ _))⟩
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        have hyD : f^[t] x₀ ∈ D := hrD _ (ih.1.le.trans hr'r)
        have hfy : e (f (f^[t] x₀)) < r := hfr _ ih.1.le
        have hVfy : V (f (f^[t] x₀)) < α := (hVdec _ hyD (hrD _ hfy.le)).trans_lt ih.2
        refine ⟨?_, hVfy⟩
        by_contra hc
        have := hαK _ ⟨not_lt.1 hc, hfy.le⟩
        linarith
    exact fun t => (hinv t).1
  have hstable : IsLyapunovStableDT f D := by
    intro ε hε
    obtain ⟨r', hr', hr'ε, hrD, δ, hδ, h⟩ := key ε hε
    exact ⟨δ, hδ, fun x₀ hx₀ t => ⟨(hrD _ (h x₀ hx₀ t).le).1, (h x₀ hx₀ t).trans_le hr'ε⟩⟩
  refine ⟨hstable, fun hVlt => ?_⟩
  have hAS : IsAsymptoticallyStableDT f D := by
    obtain ⟨r', hr', -, hrD, δ, hδ, h⟩ := key 1 one_pos
    refine ⟨hstable, δ, hδ, fun x₀ hx₀ => ⟨fun t => (hrD _ (h x₀ hx₀ t).le).1, ?_⟩⟩
    have ht := tendsto_iterate_of_lyapunov_dt (S := {x | e x ≤ r'})
      (isCompact_sqrt_dotProduct_le r') (fun x hx => (hrD x hx).1) (fun x hx => (hrD x hx).2)
      hf hV hV0 hVpos hVdec hVlt (fun t => (h x₀ hx₀ t).le)
    have h2 := (continuous_sqrt_dotProduct.tendsto (0 : Fin n → ℝ)).comp ht
    rw [show Real.sqrt ((0 : Fin n → ℝ) ⬝ᵥ 0) = 0 by simp] at h2
    exact h2
  refine ⟨hAS, fun hDu hRU => ⟨hAS, ?_⟩⟩
  subst hDu
  refine Set.eq_univ_of_forall fun x₀ => ⟨fun _ => trivial, ?_⟩
  have hVcont : Continuous V := continuousOn_univ.1 hV
  obtain ⟨R, hR⟩ := hRU (V x₀ + 1)
  have hSc : IsCompact {x | V x ≤ V x₀} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hVcont continuous_const) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨R, fun x hx => (norm_le_sqrt_dotProduct x).trans ?_⟩
    by_contra h
    have := hR x (not_le.1 h).le
    have hx' : V x ≤ V x₀ := hx
    linarith
  have hit : ∀ t : ℕ, f^[t] x₀ ∈ {x | V x ≤ V x₀} := by
    intro t
    induction t with
    | zero => exact le_refl (V x₀)
    | succ t ih =>
      change V (f^[t + 1] x₀) ≤ V x₀
      rw [Function.iterate_succ_apply']
      exact (hVdec _ trivial trivial).trans ih
  exact tendsto_iterate_of_lyapunov_dt hSc (Set.subset_univ _) (fun _ _ => trivial) hf hV hV0
    hVpos hVdec hVlt hit

/-- Helper: the quadratic form `y ↦ yᵀPy` is differentiable. -/
lemma differentiable_quadForm (P : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) := by
  simp only [dotProduct, mulVec]
  fun_prop

/-- Helper: the derivative of `yᵀPy` at `x` in the direction `v` is `vᵀPx + xᵀPv`. -/
lemma fderiv_quadForm_apply (P : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) x v = v ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ v) := by
  set c := v ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ v)
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 := ((differentiable_quadForm P) (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hline
  simp only [zero_smul, add_zero] at h1
  have heq : ((fun y : Fin n → ℝ => y ⬝ᵥ (P *ᵥ y)) ∘ fun s : ℝ => x + s • v) =
      fun s => x ⬝ᵥ (P *ᵥ x) + s * c + s ^ 2 * (v ⬝ᵥ (P *ᵥ v)) := by
    ext s
    simp only [Function.comp_apply, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    ring
  rw [heq] at h1
  have h2 : HasDerivAt (fun s : ℝ => x ⬝ᵥ (P *ᵥ x) + s * c + s ^ 2 * (v ⬝ᵥ (P *ᵥ v))) c 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (x ⬝ᵥ (P *ᵥ x))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ⬝ᵥ (P *ᵥ v)))
    convert this using 1
    · funext s; simp
    · simp
  exact h1.unique h2

/-- Helper: the derivative of `V(x) = xᵀPx` along `ẋ = f(x)` is `f(x)ᵀPx + xᵀPf(x)`. -/
lemma lieDeriv_quadForm (P : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x = f x ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ f x) :=
  fderiv_quadForm_apply P x (f x)

/-- `l10:pro:qderivative` For `P = Pᵀ` and `V(x) = xᵀPx`, the derivative of `V` along the
trajectories of `ẋ = Ax` is `V̇(x) = xᵀ(AᵀP + PA)x`, and `AᵀP + PA` is symmetric. -/
theorem lieDeriv_quadForm_linear (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) :
    (∀ x : Fin n → ℝ, lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) (fun y => A *ᵥ y) x =
      x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x)) ∧
    (Aᵀ * P + P * A)ᵀ = Aᵀ * P + P * A := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [lieDeriv_quadForm, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec x Aᵀ, vecMul_transpose]
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP, add_comm]

/-- Helper (no book label, l10:thm:quadratic): `t ↦ e^{At}x₀` solves `ẋ = Ax` on `[0, ∞)`. -/
lemma isODESolutionOn_linear_expm (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) (fun t => expm A t *ᵥ x₀) :=
  fun t _ => ⟨Set.mem_univ _, (((expm_deriv A).2.2.2.2 x₀).1 t).hasDerivWithinAt⟩

/-- Helper (no book label, l10:thm:quadratic): along a solution of `ẋ = Ax`,
`d/dt x(t)ᵀPx(t) = x(t)ᵀ(AᵀP + PA)x(t)` for `P = Pᵀ`. -/
lemma hasDerivWithinAt_quadForm_linear (A P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    {x : ℝ → Fin n → ℝ} {I : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (A *ᵥ x t) I t) :
    HasDerivWithinAt (fun s => x s ⬝ᵥ (P *ᵥ x s)) (x t ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x t)) I t := by
  have h := ((differentiable_quadForm P) (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
  rw [← (lieDeriv_quadForm_linear A P hP).1 (x t)]
  exact h

/-- Helper (no book label, l10:thm:quadratic): a bound `‖x(t)‖₂ ≤ K‖x(0)‖₂` on all
solutions of `ẋ = Ax` gives stability. -/
lemma isLyapunovStable_linear_of_sol_bound (A : Matrix (Fin n) (Fin n) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤ K * Real.sqrt (x 0 ⬝ᵥ x 0)) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ := by
  intro ε hε
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨ε / (K + 1), div_pos hε hK1, fun x₀ hx₀ => ⟨⟨_, isODESolutionOn_linear_expm A x₀,
    by simp [expm_zero]⟩, fun x hx h0 t ht => ?_⟩⟩
  rw [← h0] at hx₀
  calc Real.sqrt (x t ⬝ᵥ x t) ≤ K * Real.sqrt (x 0 ⬝ᵥ x 0) := h x hx t ht
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hx₀.le hK
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hK1)
    _ = ε := by field_simp

/-- Helper (no book label, l10:thm:quadratic): a real positive semidefinite matrix is symmetric. -/
lemma transpose_eq_of_posSemidef {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    Pᵀ = P := by
  have := hP.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- Helper (no book label, l10:thm:quadratic): the least entry of a positive list is positive. -/
lemma ciInf_pos_of_forall_pos (hn : 0 < n) (lam : Fin n → ℝ) (h : ∀ i, 0 < lam i) :
    0 < ⨅ i, lam i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := lam)
  rw [← hi]; exact h i

/-- Helper (no book label, l10:thm:quadratic): `minᵢ λᵢ ≤ maxᵢ λᵢ` for a nonempty list. -/
lemma ciInf_le_ciSup_fin (hn : 0 < n) (lam : Fin n → ℝ) : (⨅ i, lam i) ≤ ⨆ i, lam i :=
  (ciInf_le (Set.finite_range lam).bddBelow ⟨0, hn⟩).trans
    (le_ciSup (Set.finite_range lam).bddAbove ⟨0, hn⟩)

/-- Helper (no book label, l10:thm:quadratic): every vector of `ℝ⁰` has norm `0`. -/
lemma sqrt_dotProduct_fin_zero (x : Fin 0 → ℝ) : Real.sqrt (x ⬝ᵥ x) = 0 := by
  simp [dotProduct]

open Polynomial (X C) in
/-- `l10:thm:quadratic` (part: (i)) Let `P = Pᵀ > 0` and `Q = -(AᵀP + PA)`. If `Q ≥ 0` the
origin of `ẋ = Ax` is stable, and `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) ‖x₀‖₂` for all `t ≥ 0` and all
`x₀`.
DECISION: `Q` is a variable with `AᵀP + PA = -Q`; `λ_min(P)`, `λ_max(P)` through an eigenvalue list
of `P` with repetition. -/
theorem isLyapunovStable_linear_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n) ℝ) (hP : P.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q) (lamP : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i))) (hQ : Q.PosSemidef) :
    IsLyapunovStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hlpos := (definite_eigenvalue_test P hPs lamP hlamP).1.1 hP
  have hQx : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ).2 y
  have hbound : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
    intro x hx t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
    have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
    have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    have hV : x t ⬝ᵥ (P *ᵥ x t) ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
      have := le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
        (fun s => x s ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x s)) 0
        (fun s hs => hasDerivWithinAt_quadForm_linear A P hPs (hx s hs).2)
        (fun s _ => by
          simp only [hPQ, neg_mulVec, dotProduct_neg, neg_zero, zero_mul, neg_nonpos]
          exact hQx _) t ht
      simpa using this
    have h1 := (hb (x t)).1
    have h2 := (hb (x 0)).2
    have key : x t ⬝ᵥ x t ≤ (⨆ i, lamP i) / (⨅ i, lamP i) * (x 0 ⬝ᵥ x 0) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmin]; nlinarith
    rw [← Real.sqrt_mul (div_pos hmax hmin).le]
    exact Real.sqrt_le_sqrt key
  refine ⟨isLyapunovStable_linear_of_sol_bound A _ (Real.sqrt_nonneg _) hbound, hbound⟩

open Polynomial (X C) in
/-- `l10:thm:quadratic` (part: (ii)) If moreover `Q > 0` the origin is globally exponentially
stable, with `‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-μt} ‖x₀‖₂`, `μ = λ_min(Q)/(2λ_max(P))`, for all
`t ≥ 0` and all `x₀`.
DECISION: as part (i); `λ_min(Q)` through an eigenvalue list of `Q`. -/
theorem isGloballyExponentiallyStable_linear_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q) (lamP lamQ : Fin n → ℝ)
    (hlamP : P.charpoly = ∏ i, (X - C (lamP i)))
    (hlamQ : Q.charpoly = ∏ i, (X - C (lamQ i))) (hQ : Q.PosDef) :
    IsGloballyExponentiallyStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
  have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlamP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs lamQ hlamQ
  have hlpos := (definite_eigenvalue_test P hPs lamP hlamP).1.1 hP
  have hlqpos := (definite_eigenvalue_test Q hQs lamQ hlamQ).1.1 hQ
  have hbound : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
          Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := by
    intro x hx t ht
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
    have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
    have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    have hqmin := ciInf_pos_of_forall_pos hn lamQ hlqpos
    set k := (⨅ i, lamQ i) / (⨆ i, lamP i)
    have hV : x t ⬝ᵥ (P *ᵥ x t) ≤ Real.exp (-k * t) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
      refine le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
        (fun s => x s ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x s)) k
        (fun s hs => hasDerivWithinAt_quadForm_linear A P hPs (hx s hs).2)
        (fun s _ => ?_) t ht
      simp only [hPQ, neg_mulVec, dotProduct_neg]
      have hq := (hbQ (x s)).1
      have hp := (hb (x s)).2
      have : k * (x s ⬝ᵥ (P *ᵥ x s)) ≤ (⨅ i, lamQ i) * (x s ⬝ᵥ x s) := by
        simp only [k]
        rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
        nlinarith
      nlinarith
    have h1 := (hb (x t)).1
    have h2 := (hb (x 0)).2
    have hE := Real.exp_pos (-k * t)
    set E := Real.exp (-((⨅ i, lamQ i) / (2 * ⨆ i, lamP i)) * t)
    have hE2 : E ^ 2 = Real.exp (-k * t) := by
      simp only [E, k, ← Real.exp_nat_mul]; congr 1; field_simp; ring
    have key : x t ⬝ᵥ x t ≤ (⨆ i, lamP i) / (⨅ i, lamP i) * E ^ 2 * (x 0 ⬝ᵥ x 0) := by
      rw [hE2, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmin]
      have := mul_le_mul_of_nonneg_left h2 hE.le
      nlinarith
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    rw [← Real.sqrt_sq hE0, ← Real.sqrt_mul (div_pos hmax hmin).le,
      ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt key
  refine ⟨?_, hbound⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, 1, le_rfl, one_pos, fun x₀ => ⟨⟨_, isODESolutionOn_linear_expm A x₀,
      by simp [expm_zero]⟩, fun x _ _ t _ => ?_⟩⟩
    rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
  have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
  have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
  have hqmin := ciInf_pos_of_forall_pos hn lamQ hlqpos
  refine ⟨Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)), (⨅ i, lamQ i) / (2 * ⨆ i, lamP i), ?_,
    by positivity, fun x₀ => ⟨⟨_, isODESolutionOn_linear_expm A x₀, by simp [expm_zero]⟩,
    fun x hx h0 t ht => ?_⟩⟩
  · rw [Real.one_le_sqrt, one_le_div hmin]
    exact ciInf_le_ciSup_fin hn lamP
  · rw [← h0]; exact hbound x hx t ht

/-- Helper (no book label, l10:thm:lyapunov): for an asymptotically stable `ẋ = Ax`, every entry
of `e^{At}` tends to `0`. -/
lemma tendsto_expm_apply_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) (i j : Fin n) :
    Tendsto (fun t => expm A t i j) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, h⟩ := h
  set c := δ / 2
  have hc : 0 < c := by positivity
  set x₀ : Fin n → ℝ := c • Pi.single j 1
  have hx₀ : Real.sqrt (x₀ ⬝ᵥ x₀) < δ := by
    have : x₀ ⬝ᵥ x₀ = c * c := by simp [x₀]
    rw [this, Real.sqrt_mul_self hc.le]; simp only [c]; linarith
  have hb := (h x₀ hx₀).2 _ (isODESolutionOn_linear_expm A x₀) (by simp [expm_zero])
  refine squeeze_zero_norm' ?_ (by simpa using hb.div_const c)
  refine Eventually.of_forall fun t => ?_
  have he : (expm A t *ᵥ x₀) i = c * expm A t i j := by simp [x₀, mulVec_smul]
  rw [Real.norm_eq_abs, le_div_iff₀ hc, mul_comm, ← abs_of_pos hc, ← abs_mul, ← he,
    ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq, dotProduct]
  exact Finset.single_le_sum (f := fun k => (expm A t *ᵥ x₀) k * (expm A t *ᵥ x₀) k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Helper (no book label, l10:thm:lyapunov): if the origin of `ẋ = Ax` is asymptotically stable,
`A` is Hurwitz. -/
lemma isHurwitz_of_isAsymptoticallyStable (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) : IsHurwitz A := by
  intro μ hμ
  by_contra hre
  replace hre := not_lt.1 hre
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ A) μ).2 ((mem_spectrum_iff_det (toℂ A) μ).1 hμ)
  have hexp : ∀ t : ℝ, toℂ (expm A t) *ᵥ w = Complex.exp (t * μ) • w := by
    intro t
    rw [toℂ_expm, exp_smul_mulVec_of_pow_mulVec_eq_zero (toℂ A) μ 1 w
      (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
    simp
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have htend : Tendsto (fun t => (toℂ (expm A t) *ᵥ w) i) atTop (𝓝 0) := by
    have : Tendsto (fun t => ∑ j, ((expm A t i j : ℝ) : ℂ) * w j) atTop
        (𝓝 (∑ j : Fin n, ((0 : ℝ) : ℂ) * w j)) :=
      tendsto_finsetSum _ fun j _ => ((Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_expm_apply_of_isAsymptoticallyStable A h i j)).mul_const _
    simpa [mulVec, dotProduct, toℂ] using this
  have hpos : 0 < ‖w i‖ := norm_pos_iff.2 hi
  have hn : Tendsto (fun t => ‖(toℂ (expm A t) *ᵥ w) i‖) atTop (𝓝 0) := by
    simpa using htend.norm
  obtain ⟨t, ht⟩ := ((hn.eventually (gt_mem_nhds hpos)).and
    (eventually_ge_atTop 0)).exists
  rw [hexp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_exp] at ht
  have : 1 ≤ Real.exp ((t * μ).re) := Real.one_le_exp (by simp; nlinarith [ht.2])
  nlinarith [ht.1]

/-- Helper (no book label, l10:thm:lyapunov): `d/dt e^{Aᵀt}Ye^{At} = e^{Aᵀt}(AᵀY + YA)e^{At}`. -/
lemma hasDerivAt_expm_transpose_conj (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun s => expm Aᵀ s * Y * expm A s)
      (expm Aᵀ t * (Aᵀ * Y + Y * A) * expm A t) t := by
  have h := hasDerivAt_conj Aᵀ Y t
  simp only [expm_transpose, transpose_transpose] at h
  exact h

/-- Helper (no book label, l10:thm:lyapunov): `Aᵀ(e^{Aᵀt}Ye^{At}) + (e^{Aᵀt}Ye^{At})A =
e^{Aᵀt}(AᵀY + YA)e^{At}`. -/
lemma expm_transpose_conj_lyap (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Aᵀ * (expm Aᵀ t * Y * expm A t) + expm Aᵀ t * Y * expm A t * A =
      expm Aᵀ t * (Aᵀ * Y + Y * A) * expm A t := by
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    expm_commute Aᵀ t, Matrix.mul_assoc (expm Aᵀ t * Y) (expm A t) A, ← expm_commute A t]
  simp only [Matrix.mul_assoc]

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A`, the entries of `e^{Aᵀt}Ye^{At}`
decay exponentially. -/
lemma expm_transpose_conj_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) : ∃ K β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j,
      |(expm Aᵀ t * Y * expm A t) i j| ≤ K * Real.exp (-β * t) := by
  obtain ⟨K, β, hβ, h⟩ := conj_decay Aᵀ (isHurwitz_transpose A hA) Y
  refine ⟨K, β, hβ, fun t ht i j => ?_⟩
  have := h t ht i j
  rwa [expm_transpose, transpose_transpose] at this

/-- Helper (no book label, l10:thm:lyapunov): a continuous function bounded by `Ke^{-βt}`
(`β > 0`) on `[0, ∞)` is integrable on `(0, ∞)` and tends to `0`. -/
lemma integrableOn_tendsto_of_decay {f : ℝ → ℝ} (hf : Continuous f) (K β : ℝ) (hβ : 0 < β)
    (h : ∀ t, 0 ≤ t → |f t| ≤ K * Real.exp (-β * t)) :
    IntegrableOn f (Set.Ioi 0) ∧ Tendsto f atTop (𝓝 0) := by
  refine ⟨Integrable.mono' ((integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).const_mul K)
    hf.aestronglyMeasurable ?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]; exact h t (le_of_lt ht)
  · have h1 : Tendsto (fun t : ℝ => K * Real.exp (-β * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -β < 0))).const_mul K
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [Real.norm_eq_abs]; exact h t ht

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A`, every entry of
`e^{Aᵀt}(AᵀY + YA)e^{At}` is integrable on `(0, ∞)` with integral `-yᵢⱼ`. -/
lemma integral_expm_transpose_conj_lyap (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    IntegrableOn (fun t => (expm Aᵀ t * (Aᵀ * Y + Y * A) * expm A t) i j) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, (expm Aᵀ t * (Aᵀ * Y + Y * A) * expm A t) i j = -Y i j := by
  have hc : ∀ Z : Matrix (Fin n) (Fin n) ℝ, Continuous fun t => (expm Aᵀ t * Z * expm A t) i j :=
    fun Z => (continuous_apply_apply i j).comp
      (((continuous_expm Aᵀ).matrix_mul continuous_const).matrix_mul (continuous_expm A))
  obtain ⟨K, β, hβ, hK⟩ := expm_transpose_conj_decay A hA (Aᵀ * Y + Y * A)
  obtain ⟨K', β', hβ', hK'⟩ := expm_transpose_conj_decay A hA Y
  have hint := (integrableOn_tendsto_of_decay (hc _) K β hβ fun t ht => hK t ht i j).1
  have hlim := (integrableOn_tendsto_of_decay (hc Y) K' β' hβ' fun t ht => hK' t ht i j).2
  refine ⟨hint, ?_⟩
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s => (expm Aᵀ s * Y * expm A s) i j)
      ((expm Aᵀ t * (Aᵀ * Y + Y * A) * expm A t) i j) t := fun t _ =>
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm_transpose_conj A Y t)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hc Y).continuousWithinAt hd hint hlim]
  simp [expm_zero]

/-- Helper (no book label, l10:thm:lyapunov): `(e^{At}x)ᵀY(e^{At}x) = xᵀ(e^{Aᵀt}Ye^{At})x`. -/
lemma quadForm_expm_mulVec (A Y : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (expm A t *ᵥ x) ⬝ᵥ (Y *ᵥ (expm A t *ᵥ x)) = x ⬝ᵥ ((expm Aᵀ t * Y * expm A t) *ᵥ x) := by
  conv_rhs => rw [← expm_transpose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]


/-- Helper (no book label, l10:thm:lyapunov): for `M(t)` with entries integrable on `(0, ∞)`,
`∫ xᵀM(t)x dt = xᵀ(∫ M)x`, with integrability. -/
lemma integral_dotProduct_mulVec (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) (Set.Ioi 0)) (x : Fin n → ℝ) :
    IntegrableOn (fun t => x ⬝ᵥ (M t *ᵥ x)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, x ⬝ᵥ (M t *ᵥ x) =
      x ⬝ᵥ ((Matrix.of fun i j => ∫ t in Set.Ioi 0, M t i j) *ᵥ x) := by
  have he : (fun t => x ⬝ᵥ (M t *ᵥ x)) = fun t => ∑ i, ∑ j, x i * x j * M t i j := by
    funext t
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ i j, IntegrableOn (fun t => x i * x j * M t i j) (Set.Ioi 0) := fun i j =>
    (hM i j).const_mul _
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_const_mul]; ring

/-- Helper (no book label, l10:thm:lyapunov): constant factors pass through an entrywise
integral, `B(∫M)C = ∫ BM(t)C`. -/
lemma mul_of_integral_mul (B C : Matrix (Fin n) (Fin n) ℝ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, IntegrableOn (fun t => M t i j) (Set.Ioi 0)) :
    B * (Matrix.of fun i j => ∫ t in Set.Ioi 0, M t i j) =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (B * M t) i j) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, M t i j) * C =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (M t * C) i j) := by
  constructor <;> ext i j <;> simp only [Matrix.mul_apply, Matrix.of_apply]
  · rw [integral_finsetSum _ fun k _ => (hM k j).const_mul _]
    exact Finset.sum_congr rfl fun k _ => (MeasureTheory.integral_const_mul _ _).symm
  · rw [integral_finsetSum _ fun k _ => (hM i k).mul_const _]
    exact Finset.sum_congr rfl fun k _ => (MeasureTheory.integral_mul_const _ _).symm

/-- Helper (no book label, l10:thm:lyapunov): two symmetric matrices with the same quadratic
form are equal. -/
lemma eq_of_quadForm_eq {P R : Matrix (Fin n) (Fin n) ℝ} (hP : Pᵀ = P) (hR : Rᵀ = R)
    (h : ∀ x, x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (R *ᵥ x)) : P = R := by
  have hq : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n),
      (Pi.single a 1 : Fin n → ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := fun M a b => by simp
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have h2 := h (Pi.single i 1)
  have h3 := h (Pi.single j 1)
  have hPs : P j i = P i j := by rw [← Matrix.transpose_apply P i j, hP]
  have hRs : R j i = R i j := by rw [← Matrix.transpose_apply R i j, hR]
  rw [mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, add_dotProduct, add_dotProduct,
    add_dotProduct, add_dotProduct, hq, hq, hq, hq, hq, hq, hq, hq] at h1
  rw [hq, hq] at h2 h3
  linarith

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A` and `Q = Qᵀ`,
`P = ∫_0^∞ e^{Aᵀt}Qe^{At} dt` (entrywise) exists and is a symmetric solution of
`AᵀP + PA = -Q`. -/
lemma lyapunov_integral_aux (A Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (hQ : Qᵀ = Q) :
    (∀ i j, IntegrableOn (fun t => (expm Aᵀ t * Q * expm A t) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j)ᵀ =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) ∧
    Aᵀ * (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) +
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) * A = -Q := by
  have hint : ∀ i j, IntegrableOn (fun t => (expm Aᵀ t * Q * expm A t) i j) (Set.Ioi 0) := by
    intro i j
    obtain ⟨K, β, hβ, hK⟩ := expm_transpose_conj_decay A hA Q
    exact (integrableOn_tendsto_of_decay ((continuous_apply_apply i j).comp
      (((continuous_expm Aᵀ).matrix_mul continuous_const).matrix_mul (continuous_expm A)))
      K β hβ fun t ht => hK t ht i j).1
  refine ⟨hint, ?_, ?_⟩
  · ext i j
    have hs : ∀ t, (expm Aᵀ t * Q * expm A t) j i = (expm Aᵀ t * Q * expm A t) i j := by
      intro t
      rw [← Matrix.transpose_apply (expm Aᵀ t * Q * expm A t) i j, transpose_mul, transpose_mul, hQ,
        expm_transpose, expm_transpose, transpose_transpose, Matrix.mul_assoc]
    simp only [Matrix.transpose_apply, Matrix.of_apply, hs]
  · obtain ⟨h1, -⟩ := mul_of_integral_mul Aᵀ A _ hint
    obtain ⟨-, h2⟩ := mul_of_integral_mul Aᵀ A _ hint
    rw [h1, h2]
    ext i j
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.neg_apply]
    have hl : ∀ k l, IntegrableOn (fun t => (Aᵀ * (expm Aᵀ t * Q * expm A t)) k l) (Set.Ioi 0) :=
      fun k l => by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun m _ => (hint m l).const_mul _
    have hr : ∀ k l, IntegrableOn (fun t => (expm Aᵀ t * Q * expm A t * A) k l) (Set.Ioi 0) :=
      fun k l => by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun m _ => (hint k m).mul_const _
    rw [← MeasureTheory.integral_add (hl i j) (hr i j)]
    rw [← (integral_expm_transpose_conj_lyap A hA Q i j).2]
    congr 1; funext t
    rw [← expm_transpose_conj_lyap A Q t, Matrix.add_apply]

/-- Helper (no book label, l10:pro:cost): for Hurwitz `A`, `Q = Qᵀ` and any `P` with
`AᵀP + PA = -Q`, `∫_0^∞ x(t)ᵀQx(t) dt = x₀ᵀPx₀` along `x(t) = e^{At}x₀`. -/
lemma quadForm_integral_aux (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Qᵀ = Q) (hPQ : Aᵀ * P + P * A = -Q) (x₀ : Fin n → ℝ) :
    IntegrableOn (fun t => (expm A t *ᵥ x₀) ⬝ᵥ (Q *ᵥ (expm A t *ᵥ x₀))) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, (expm A t *ᵥ x₀) ⬝ᵥ (Q *ᵥ (expm A t *ᵥ x₀))) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
  set S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (P + Pᵀ) with hS
  have hT : Aᵀ * Pᵀ + Pᵀ * A = -Q := by
    have := congrArg Matrix.transpose hPQ
    rwa [transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_neg, hQ,
      add_comm] at this
  have hSQ : Aᵀ * S + S * A = -Q := by
    calc Aᵀ * S + S * A = (1 / 2 : ℝ) • ((Aᵀ * P + P * A) + (Aᵀ * Pᵀ + Pᵀ * A)) := by
          simp only [hS, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            smul_add]
          abel
      _ = -Q := by
          rw [hPQ, hT]; ext i j; simp; ring
  have hent : ∀ t, expm Aᵀ t * Q * expm A t = -(expm Aᵀ t * (Aᵀ * S + S * A) * expm A t) := by
    intro t; rw [hSQ, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hentij : ∀ i j t, (expm Aᵀ t * Q * expm A t) i j =
      -(expm Aᵀ t * (Aᵀ * S + S * A) * expm A t) i j := fun i j t => by rw [hent, Matrix.neg_apply]
  have hint : ∀ i j, IntegrableOn (fun t => (expm Aᵀ t * Q * expm A t) i j) (Set.Ioi 0) := by
    intro i j
    simp only [hentij]
    exact (integral_expm_transpose_conj_lyap A hA S i j).1.neg
  have hP : (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) = S := by
    ext i j
    simp only [Matrix.of_apply, hentij]
    rw [MeasureTheory.integral_neg, (integral_expm_transpose_conj_lyap A hA S i j).2, neg_neg]
  have hSP : x₀ ⬝ᵥ (S *ᵥ x₀) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
    have h1 : x₀ ⬝ᵥ (Pᵀ *ᵥ x₀) = x₀ ⬝ᵥ (P *ᵥ x₀) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [hS, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, h1, smul_eq_mul]; ring
  obtain ⟨h1, h2⟩ := integral_dotProduct_mulVec (fun t => expm Aᵀ t * Q * expm A t) hint x₀
  simp only [quadForm_expm_mulVec]
  exact ⟨h1, by rw [h2, hP, hSP]⟩


/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A` and `Q = Qᵀ`, the equation
`AᵀP + PA = -Q` has at most one symmetric solution. -/
lemma lyapunov_unique_aux (A Q P P' : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Qᵀ = Q) (hP : Pᵀ = P) (hP' : P'ᵀ = P') (h : Aᵀ * P + P * A = -Q)
    (h' : Aᵀ * P' + P' * A = -Q) : P' = P :=
  eq_of_quadForm_eq hP' hP fun x => by
    rw [← (quadForm_integral_aux A P' Q hA hQ h' x).2, (quadForm_integral_aux A P Q hA hQ h x).2]

/-- Helper (no book label, l10:thm:lyapunov): for Hurwitz `A` and `Q > 0`, a symmetric solution
of `AᵀP + PA = -Q` is positive definite. -/
lemma posDef_of_lyapunov_aux (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hP : Pᵀ = P) (hQ : Q.PosDef) (h : Aᵀ * P + P * A = -Q) : P.PosDef := by
  have hQs := transpose_eq_of_posSemidef hQ.posSemidef
  have hQx : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y => by
    simpa using (posSemidef_iff_dotProduct_mulVec.1 hQ.posSemidef).2 y
  have hnn : ∀ x, 0 ≤ x ⬝ᵥ (P *ᵥ x) := fun x => by
    rw [← (quadForm_integral_aux A P Q hA hQs h x).2]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ => hQx _
  have hherm : P.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hP]
  have hpsd : P.PosSemidef :=
    posSemidef_iff_dotProduct_mulVec.2 ⟨hherm, fun x => by simpa using hnn x⟩
  refine posDef_iff_dotProduct_mulVec.2 ⟨hherm, fun x hx => ?_⟩
  rw [star_trivial]
  refine lt_of_le_of_ne (hnn x) fun h0 => ?_
  have hPx : P *ᵥ x = 0 := hpsd.dotProduct_mulVec_zero_iff.1 (by rw [star_trivial, ← h0])
  have hq := (posDef_iff_dotProduct_mulVec.1 hQ).2 hx
  rw [star_trivial] at hq
  have h1 : x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) = 0 := by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hPx, mulVec_zero,
      dotProduct_zero, zero_add, dotProduct_mulVec, ← mulVec_transpose, hP, hPx,
      zero_dotProduct]
  rw [h, neg_mulVec, dotProduct_neg] at h1
  linarith

/-- Helper (no book label, l10:thm:lyapunov): if `AᵀP + PA = -I` with `P > 0`, the origin of
`ẋ = Ax` is asymptotically stable. -/
lemma isAsymptoticallyStable_linear_of_lyapunov_aux (A P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) (hPQ : Aᵀ * P + P * A = -1) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  have hPs := transpose_eq_of_posSemidef hP.posSemidef
  have hex : ∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R →
      ∃ e : Fin n → ℝ, R.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    intro R hR
    obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm R hR
    set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r
    have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
    have hRM : R = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose R q e hqo heig
    refine ⟨e, ?_⟩
    rw [hRM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  obtain ⟨eP, heP⟩ := hex P hPs
  obtain ⟨e1, he1⟩ := hex 1 transpose_one
  obtain ⟨⟨M, μ, hM, hμ, hb⟩, -⟩ :=
    isGloballyExponentiallyStable_linear_of_lyapunov_eq A P 1 hP hPQ eP e1 heP he1 Matrix.PosDef.one
  have hb' : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) ≤
        M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := fun x hx t ht =>
    (hb (x 0)).2 x hx rfl t ht
  refine ⟨isLyapunovStable_linear_of_sol_bound A M (by linarith) fun x hx t ht => ?_, 1, one_pos,
    fun x₀ _ => ⟨(hb x₀).1, fun x hx h0 => ?_⟩⟩
  · have he : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hn := Real.sqrt_nonneg (x 0 ⬝ᵥ x 0)
    calc _ ≤ M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0) := hb' x hx t ht
      _ ≤ M * 1 * Real.sqrt (x 0 ⬝ᵥ x 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by linarith)) hn
      _ = M * Real.sqrt (x 0 ⬝ᵥ x 0) := by ring
  · have hlim : Tendsto (fun t => M * Real.exp (-μ * t) * Real.sqrt (x 0 ⬝ᵥ x 0)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-μ * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      simpa using (h1.const_mul M).mul_const (Real.sqrt (x 0 ⬝ᵥ x 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => Real.sqrt_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hb' x hx t ht

/-- Helper (no book label, l10:thm:eigen): if `A` is Hurwitz, the origin of `ẋ = Ax` is
asymptotically stable. -/
lemma isAsymptoticallyStable_linear_of_isHurwitz (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ := by
  obtain ⟨-, hsym, heq⟩ := lyapunov_integral_aux A 1 hA transpose_one
  exact isAsymptoticallyStable_linear_of_lyapunov_aux A _
    (posDef_of_lyapunov_aux A _ 1 hA hsym Matrix.PosDef.one heq) heq

/-- `l10:thm:lyapunov` (part: equivalence) The origin of `ẋ = Ax` is asymptotically stable iff
for every `Q = Qᵀ > 0` there is a unique `P = Pᵀ` with `AᵀP + PA = -Q`, and this `P` is positive
definite.
DECISION: `Q.PosDef` includes symmetry; uniqueness among symmetric solutions. -/
theorem isAsymptoticallyStable_linear_iff_lyapunov_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ ↔
      ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef →
        ∃ P : Matrix (Fin n) (Fin n) ℝ, (Pᵀ = P ∧ Aᵀ * P + P * A = -Q) ∧ P.PosDef ∧
          ∀ P' : Matrix (Fin n) (Fin n) ℝ, P'ᵀ = P' → Aᵀ * P' + P' * A = -Q → P' = P := by
  constructor
  · intro h Q hQ
    have hA := isHurwitz_of_isAsymptoticallyStable A h
    have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
    obtain ⟨-, hsym, heq⟩ := lyapunov_integral_aux A Q hA hQs
    exact ⟨_, ⟨hsym, heq⟩, posDef_of_lyapunov_aux A _ Q hA hsym hQ heq,
      fun P' hP' hP'eq => lyapunov_unique_aux A Q _ P' hA hQs hsym hP' heq hP'eq⟩
  · intro h
    obtain ⟨P, ⟨-, hPQ⟩, hP, -⟩ := h 1 Matrix.PosDef.one
    exact isAsymptoticallyStable_linear_of_lyapunov_aux A P hP hPQ

/-- `l10:thm:lyapunov` (part: integral formula) When the origin is asymptotically stable, the
solution is `P = ∫_0^∞ e^{Aᵀt} Q e^{At} dt`.
DECISION: the integral is entrywise over `(0, ∞)`, with the integrability of every entry stated;
"the solution is given by" is: the integral is a symmetric solution and every symmetric solution
equals it. -/
theorem lyapunov_eq_solution_integral (A Q : Matrix (Fin n) (Fin n) ℝ)
    (h : IsAsymptoticallyStable (fun y => A *ᵥ y) Set.univ) (hQ : Q.PosDef) :
    (∀ i j, IntegrableOn (fun t => (expm Aᵀ t * Q * expm A t) i j) (Set.Ioi 0)) ∧
    (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j)ᵀ =
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) ∧
    Aᵀ * (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) +
      (Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j) * A = -Q ∧
    ∀ P : Matrix (Fin n) (Fin n) ℝ, Pᵀ = P → Aᵀ * P + P * A = -Q →
      P = Matrix.of fun i j => ∫ t in Set.Ioi 0, (expm Aᵀ t * Q * expm A t) i j := by
  have hA := isHurwitz_of_isAsymptoticallyStable A h
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨hint, hsym, heq⟩ := lyapunov_integral_aux A Q hA hQs
  exact ⟨hint, hsym, heq, fun P hP hPeq => lyapunov_unique_aux A Q _ P hA hQs hsym hP heq hPeq⟩

/-- Helper (no book label, l10:pro:instability): a real eigenvalue of `toℂ P` has a
real eigenvector. -/
lemma exists_eigvec_of_ofReal_mem_spectrum (P : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (h : (μ : ℂ) ∈ spectrum ℂ (toℂ P)) : ∃ v : Fin n → ℝ, v ≠ 0 ∧ P *ᵥ v = μ • v := by
  rw [mem_spectrum_iff_charpoly_eval, (charpoly_spec (toℂ P)).2.2.2.2 P rfl,
    show (μ : ℂ) = algebraMap ℝ ℂ μ from rfl, Polynomial.eval_map,
    Polynomial.eval₂_at_apply] at h
  have h0 : P.charpoly.eval μ = 0 := by simpa using h
  exact (exists_mulVec_eq_smul_iff_det P μ).2
    ((mem_spectrum_iff_det P μ).1 ((mem_spectrum_iff_charpoly_eval P μ).2 h0))

/-- Helper (no book label, l10:pro:instability): a symmetric real matrix has an eigenvalue
list `χ_P = ∏ᵢ (X - eᵢ)`. -/
lemma exists_charpoly_eq_prod_of_symm (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P) :
    ∃ e : Fin n → ℝ, P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm P hP
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hPM : P = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose P q e hqo heig
  refine ⟨e, ?_⟩
  rw [hPM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]

/-- `l10:pro:instability` Suppose `P = Pᵀ` satisfies `AᵀP + PA = -Q` with `Q > 0`, and `P` has a
negative eigenvalue. Then the origin of `ẋ = Ax` is unstable; in fact there are initial states
arbitrarily close to the origin whose trajectories satisfy `‖x(t)‖₂ → ∞`.
DECISION: "a negative eigenvalue" is a real `μ < 0` in `spectrum ℂ (toℂ P)`; "arbitrarily close":
in every ball `‖x₀‖₂ < δ`, with a solution from `x₀` and every solution from it unbounded. -/
theorem not_isLyapunovStable_linear_of_lyapunov_eq (A P Q : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hQ : Q.PosDef)
    (hPQ : Aᵀ * P + P * A = -Q)
    (hneg : ∃ μ : ℝ, μ < 0 ∧ (μ : ℂ) ∈ spectrum ℂ (toℂ P)) :
    ¬ IsLyapunovStable (fun y => A *ᵥ y) Set.univ ∧
    ∀ δ : ℝ, 0 < δ → ∃ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ ∧
      (∃ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x → x 0 = x₀ →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
  obtain ⟨μ, hμ, hspec⟩ := hneg
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_ofReal_mem_spectrum P μ hspec
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim v 0) hv0
    · exact h
  have hQs : Qᵀ = Q := transpose_eq_of_posSemidef hQ.posSemidef
  obtain ⟨eP, heP⟩ := exists_charpoly_eq_prod_of_symm P hP
  obtain ⟨eQ, heQ⟩ := exists_charpoly_eq_prod_of_symm Q hQs
  have hbP := quadForm_bounds_of_charpoly_eq_prod P hP eP heP
  have hbQ := quadForm_bounds_of_charpoly_eq_prod Q hQs eQ heQ
  have hqmin := ciInf_pos_of_forall_pos hn eQ ((definite_eigenvalue_test Q hQs eQ heQ).1.1 hQ)
  set K := |⨅ i, eP i| + 1
  have hK : 0 < K := by positivity
  have hVK : ∀ y : Fin n → ℝ, -(y ⬝ᵥ (P *ᵥ y)) ≤ K * (y ⬝ᵥ y) := fun y => by
    have h1 := (hbP y).1
    have h2 := dotProduct_self_nonneg_real y
    have h3 := neg_abs_le (⨅ i, eP i)
    nlinarith
  set c := (⨅ i, eQ i) / K
  have hc : 0 < c := div_pos hqmin hK
  -- every solution from a state with `V < 0` grows without bound
  have hgrow : ∀ x : ℝ → Fin n → ℝ, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x →
      x 0 ⬝ᵥ (P *ᵥ x 0) < 0 → Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
    intro x hx hV0
    have hV : ∀ t, 0 ≤ t → x t ⬝ᵥ (P *ᵥ x t) ≤ Real.exp (-(-c) * t) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
      refine le_exp_mul_of_deriv_le_neg_mul (fun s => x s ⬝ᵥ (P *ᵥ x s))
        (fun s => x s ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x s)) (-c)
        (fun s hs => hasDerivWithinAt_quadForm_linear A P hP (hx s hs).2) (fun s _ => ?_)
      simp only [hPQ, neg_mulVec, dotProduct_neg, neg_neg]
      have hq := (hbQ (x s)).1
      have hk := hVK (x s)
      have : c * (K * (x s ⬝ᵥ x s)) = (⨅ i, eQ i) * (x s ⬝ᵥ x s) := by
        simp only [c]; field_simp
      nlinarith
    have hlow : Tendsto (fun t => Real.exp (c * t) * (-(x 0 ⬝ᵥ (P *ᵥ x 0))) / K) atTop atTop :=
      ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const
        (by linarith)).atTop_div_const hK
    refine Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono' _ ?_ hlow)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h1 := hV t ht
    have h2 := hVK (x t)
    rw [neg_neg] at h1
    rw [div_le_iff₀ hK]
    nlinarith
  have hvv : 0 < v ⬝ᵥ v := by
    rcases (dotProduct_self_nonneg_real v).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.1 h.symm) hv0
  have hsmall : ∀ δ : ℝ, 0 < δ → ∃ x₀ : Fin n → ℝ, Real.sqrt (x₀ ⬝ᵥ x₀) < δ ∧
      (∃ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x ∧ x 0 = x₀) ∧
      ∀ x, IsODESolutionOn (fun y => A *ᵥ y) Set.univ (Set.Ici 0) x → x 0 = x₀ →
        Tendsto (fun t => Real.sqrt (x t ⬝ᵥ x t)) atTop atTop := by
    intro δ hδ
    have hr := Real.sqrt_pos.2 hvv
    set s := δ / (2 * Real.sqrt (v ⬝ᵥ v))
    have hs : 0 < s := by positivity
    refine ⟨s • v, ?_, ⟨_, isODESolutionOn_linear_expm A (s • v), by simp [expm_zero]⟩,
      fun x hx h0 => hgrow x hx ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg s), Real.sqrt_mul_self hs.le]
      have : s * Real.sqrt (v ⬝ᵥ v) = δ / 2 := by simp only [s]; field_simp
      linarith
    · have : s * (s * (μ * (v ⬝ᵥ v))) < 0 :=
        mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg hs (mul_neg_of_neg_of_pos hμ hvv))
      rw [h0, mulVec_smul, hv]
      convert this using 1
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  refine ⟨fun hst => ?_, hsmall⟩
  obtain ⟨δ, hδ, hb⟩ := hst 1 one_pos
  obtain ⟨x₀, hx₀, ⟨x, hx, h0⟩, htend⟩ := hsmall δ hδ
  obtain ⟨t, ht⟩ := ((htend x hx h0).eventually (eventually_gt_atTop 1)).and
    (eventually_ge_atTop 0) |>.exists
  have := (hb x₀ hx₀).2 x hx h0 t ht.2
  linarith [ht.1]

/-- `l10:pro:cost` Let `A` be Hurwitz, `Q = Qᵀ` any symmetric matrix and `P` the unique solution of
`AᵀP + PA = -Q`. Then for every `x₀`, `x(t) = e^{At}x₀` satisfies
`∫_0^∞ x(t)ᵀQx(t) dt = x₀ᵀPx₀`; in particular, with `Q = I`, `∫_0^∞ ‖x(t)‖₂² dt = x₀ᵀPx₀`.
DECISION: "the unique solution" is the hypothesis that `P` solves the equation (uniqueness for a
Hurwitz `A` is part of `l10:thm:lyapunov`); the integral over `(0, ∞)`, integrability stated. -/
theorem integral_quadForm_expm_eq (A P Q : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A)
    (hQ : Qᵀ = Q)
    (hPQ : Aᵀ * P + P * A = -Q) :
    (∀ x₀ : Fin n → ℝ,
      IntegrableOn (fun t => (expm A t *ᵥ x₀) ⬝ᵥ (Q *ᵥ (expm A t *ᵥ x₀))) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, (expm A t *ᵥ x₀) ⬝ᵥ (Q *ᵥ (expm A t *ᵥ x₀))) = x₀ ⬝ᵥ (P *ᵥ x₀)) ∧
    (Q = 1 → ∀ x₀ : Fin n → ℝ,
      IntegrableOn (fun t => (expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi 0, (expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀)) = x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  refine ⟨fun x₀ => quadForm_integral_aux A P Q hA hQ hPQ x₀, fun h1 x₀ => ?_⟩
  subst h1
  simpa only [one_mulVec] using quadForm_integral_aux A P 1 hA hQ hPQ x₀

/-- Helper (no book label, l10:thm:indirect): a `C¹` vector field on an open set is locally
Lipschitz there. -/
lemma locallyLipschitzOn_of_contDiffOn {D : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D) : LocallyLipschitzOn D f := by
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := ((hf x hx).contDiffAt (hD.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

/-- Helper (no book label, l10:thm:indirect): `|aᵀPb| ≤ (∑ᵢⱼ |Pᵢⱼ|) α β` when every `|aᵢ| ≤ α` and
every `|bⱼ| ≤ β`. -/
lemma abs_dotProduct_mulVec_le (P : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (α β : ℝ)
    (ha : ∀ i, |a i| ≤ α) (hb : ∀ j, |b j| ≤ β) :
    |a ⬝ᵥ (P *ᵥ b)| ≤ (∑ i, ∑ j, |P i j|) * α * β := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul]
  have h1 : |a i| * |b j| ≤ α * β :=
    mul_le_mul (ha i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  nlinarith [abs_nonneg (P i j), abs_nonneg (a i), abs_nonneg (b j)]

open Set in
/-- Helper (no book label, l10:thm:indirect): a local trap. If `V̇ ≤ 0` on an open `B` containing
the closed Euclidean ball of radius `ρ`, `V ≥ m` on the sphere of radius `ρ`, and a solution in `D`
starts inside the ball with `V < m`, it stays inside the open ball of radius `ρ` for all `t ≥ 0`. -/
lemma sqrt_dotProduct_lt_of_lyapunov_local {f : (Fin n → ℝ) → Fin n → ℝ}
    {D B : Set (Fin n → ℝ)} {V : (Fin n → ℝ) → ℝ} (hB : IsOpen B)
    (hV : DifferentiableOn ℝ V B) (hVdot : ∀ x ∈ B, fderiv ℝ V x (f x) ≤ 0) {ρ m : ℝ}
    (hρB : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) ≤ ρ → x ∈ B)
    (hm : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) = ρ → m ≤ V x) {x : ℝ → Fin n → ℝ}
    (hx : IsODESolutionOn f D (Ici 0) x) (hx0 : V (x 0) < m)
    (hx0' : Real.sqrt (x 0 ⬝ᵥ x 0) < ρ) :
    ∀ t, 0 ≤ t → Real.sqrt (x t ⬝ᵥ x t) < ρ := by
  set e : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (y ⬝ᵥ y)
  intro t ht
  by_contra hlt
  replace hlt : ρ ≤ e (x t) := le_of_not_gt hlt
  have hxc : ContinuousOn (fun s => e (x s)) (Icc 0 t) :=
    continuous_sqrt_dotProduct.comp_continuousOn fun s hs =>
      ((hx s hs.1).2.continuousWithinAt).mono Icc_subset_Ici_self
  set S := {s ∈ Icc 0 t | ρ ≤ e (x s)}
  have hSc : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hxc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      fun s hs => hs.1
  have hSne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hlt⟩
  obtain ⟨τ, hτS, hτmin⟩ := hSc.exists_isLeast hSne
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hτt : τ ≤ t := hτS.1.2
  obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc hτ0 (hxc.mono (Icc_subset_Icc le_rfl hτt))
    ⟨hx0'.le, hτS.2⟩
  have hsτ : s = τ := le_antisymm hs.2 (hτmin ⟨⟨hs.1, hs.2.trans hτt⟩, hsρ.ge⟩)
  subst hsτ
  have hle : ∀ u ∈ Icc 0 s, e (x u) ≤ ρ := fun u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · by_contra h'
      exact absurd (hτmin ⟨⟨hu.1, hu.2.trans hτt⟩, (lt_of_not_ge h').le⟩) (not_le.2 h)
    · exact hsρ.le
  have hanti := antitoneOn_comp_solution_Icc hB hV hVdot (a := 0) (b := s) (x := x)
    (fun u hu => ⟨hρB _ (hle u hu), (hx u hu.1).2.mono Icc_subset_Ici_self⟩)
    ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
  exact absurd (hm _ hsρ) (not_le.2 (lt_of_le_of_lt hanti hx0))

/-- Helper (no book label, l10:thm:indirect): if `AᵀP + PA = -I` for the Jacobian `A` of a `C¹`
vector field `f` with `f(0) = 0`, then near the origin `V(x) = xᵀPx` satisfies
`V̇(x) ≤ -½‖x‖₂²`. -/
lemma exists_lieDeriv_quadForm_le_of_linearization {D : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ} {A P : Matrix (Fin n) (Fin n) ℝ} (hD : IsOpen D)
    (h0 : (0 : Fin n → ℝ) ∈ D) (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0) (hP : Pᵀ = P)
    (hPA : Aᵀ * P + P * A = -1) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
      x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x) := by
  have hdiff : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (((hf 0 h0).contDiffAt (hD.mem_nhds h0)).differentiableAt one_ne_zero).hasFDerivAt
  have hAv : ∀ v, A *ᵥ v = fderiv ℝ f 0 v := fun v => by
    rw [hA, jacX_mulVec_eq_fderiv]
  set C := ∑ i, ∑ j, |P i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set ε := 1 / (4 * (C + 1))
  have hε : 0 < ε := by positivity
  have hev := (hdiff.isLittleO.def hε).and (hD.mem_nhds h0)
  obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun x hx => ?_⟩
  have hxr : dist x 0 < r := by
    rw [dist_zero_right]; exact (norm_le_sqrt_dotProduct x).trans_lt hx
  obtain ⟨hgx, hxD⟩ := hrP hxr
  refine ⟨hxD, ?_⟩
  set g := f x - A *ᵥ x
  have hg : ‖g‖ ≤ ε * Real.sqrt (x ⬝ᵥ x) := by
    have : g = f x - f 0 - fderiv ℝ f 0 (x - 0) := by
      simp only [g, hf0, sub_zero, hAv]
    rw [this]
    refine hgx.trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (norm_le_sqrt_dotProduct x) hε.le
  have hfx : f x = A *ᵥ x + g := by simp [g]
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  set e := Real.sqrt (x ⬝ᵥ x)
  have he2 : e * e = x ⬝ᵥ x := Real.mul_self_sqrt hxx
  have hge : ∀ i, |g i| ≤ ε * e := fun i => (norm_le_pi_norm g i).trans hg
  have hxe : ∀ i, |x i| ≤ e := abs_apply_le_sqrt_dotProduct x
  have h1 := abs_dotProduct_mulVec_le P g x (ε * e) e hge hxe
  have h2 := abs_dotProduct_mulVec_le P x g e (ε * e) hxe hge
  have hlin : (A *ᵥ x) ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = -(x ⬝ᵥ x) := by
    have := (lieDeriv_quadForm_linear A P hP).1 x
    rw [lieDeriv_quadForm, hPA] at this
    rw [this, neg_mulVec, one_mulVec, dotProduct_neg]
  rw [lieDeriv_quadForm, hfx, add_dotProduct, mulVec_add, dotProduct_add]
  have hCε : C * ε ≤ 1 / 4 := by
    simp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsum : g ⬝ᵥ (P *ᵥ x) + x ⬝ᵥ (P *ᵥ g) ≤ 1 / 2 * (x ⬝ᵥ x) := by
    have e1 := (le_abs_self _).trans h1
    have e2 := (le_abs_self _).trans h2
    have : C * (ε * e) * e + C * e * (ε * e) = 2 * (C * ε) * (e * e) := by ring
    have hee : 0 ≤ e * e := mul_self_nonneg e
    nlinarith
  linarith

open Set in
open Polynomial (X C) in
/-- `l10:thm:indirect` Let `f : D → ℝⁿ` be continuously differentiable on an open `D ∋ 0` with
`f(0) = 0`, and `A = ∂f/∂x(0)`. If every eigenvalue of `A` has negative real part, the origin of
`ẋ = f(x)` is exponentially stable. More precisely, if `P > 0` solves `AᵀP + PA = -I`, there is
`η > 0` such that `V(x) = xᵀPx` satisfies `V̇(x) ≤ -½‖x‖₂²` on the ball `B_η`, and
`‖x(t)‖₂ ≤ √(λ_max(P)/λ_min(P)) e^{-t/(4λ_max(P))} ‖x(0)‖₂` for every trajectory that starts
sufficiently close to the origin.
DECISION: approved `conv-nonlinear-autonomous` with `ContDiffOn ℝ 1 f D` (the theorem's
hypothesis) in place of local Lipschitz continuity; `A` the approved `jacX` with no input; the
ball `B_η` lies in `D` (the proof chooses it so); "sufficiently close" is a neighborhood `U ∈ 𝓝 0`
on which solutions exist and every solution obeys the bound (as Ch. 9 `lyapunov_exponential`).
Proof: `l09:thm:es` (`isExponentiallyStable_of_lyapunov`) on a small ball where
`V̇(x) ≤ -½‖x‖₂²`; solutions in `D` from a small sublevel set stay in that ball. -/
theorem lyapunov_indirect_method (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hD : IsOpen D) (h0 : (0 : Fin n → ℝ) ∈ D)
    (hf : ContDiffOn ℝ 1 f D) (hf0 : f 0 = 0)
    (hA : A = jacX (fun x (_ : Fin 0 → ℝ) => f x) 0 0)
    (hHur : ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) :
    IsExponentiallyStable f D ∧
    ∀ (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), P.PosDef → Aᵀ * P + P * A = -1 →
      P.charpoly = ∏ i, (X - C (lamP i)) →
      (∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
        x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x)) ∧
      ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(t / (4 * ⨆ i, lamP i))) * Real.sqrt (x₀ ⬝ᵥ x₀) := by
  have hfL : LocallyLipschitzOn D f := locallyLipschitzOn_of_contDiffOn hD hf
  have key : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (lamP : Fin n → ℝ), P.PosDef →
      Aᵀ * P + P * A = -1 → P.charpoly = ∏ i, (X - C (lamP i)) →
      ((∃ η : ℝ, 0 < η ∧ ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) < η →
        x ∈ D ∧ lieDeriv (fun y => y ⬝ᵥ (P *ᵥ y)) f x ≤ -(1 / 2) * (x ⬝ᵥ x)) ∧
      ∃ U ∈ 𝓝 (0 : Fin n → ℝ), ∀ x₀ ∈ U,
        (∃ x, IsODESolutionOn f D (Set.Ici 0) x ∧ x 0 = x₀) ∧
        ∀ x, IsODESolutionOn f D (Set.Ici 0) x → x 0 = x₀ → ∀ t, 0 ≤ t →
          Real.sqrt (x t ⬝ᵥ x t) ≤ Real.sqrt ((⨆ i, lamP i) / (⨅ i, lamP i)) *
            Real.exp (-(t / (4 * ⨆ i, lamP i))) * Real.sqrt (x₀ ⬝ᵥ x₀)) ∧
      IsExponentiallyStable f D := by
    intro P lamP hP hPA hlam
    have hPs : Pᵀ = P := transpose_eq_of_posSemidef hP.posSemidef
    have hηex := exists_lieDeriv_quadForm_le_of_linearization hD h0 hf hf0 hA hPs hPA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hconst : ∀ x₀ : Fin 0 → ℝ, IsODESolutionOn f D (Ici 0) (fun _ => x₀) := fun x₀ t _ =>
        ⟨Subsingleton.elim (0 : Fin 0 → ℝ) x₀ ▸ h0, by
          rw [Subsingleton.elim (f x₀) 0]; exact hasDerivWithinAt_const _ _ _⟩
      refine ⟨⟨hηex, univ, univ_mem, fun x₀ _ => ⟨⟨_, hconst x₀, rfl⟩, fun x _ _ t _ => ?_⟩⟩,
        1, 1, 1, le_rfl, one_pos, one_pos, fun x₀ _ => ⟨⟨_, hconst x₀, rfl⟩, fun x _ _ t _ => ?_⟩⟩
      · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
      · rw [sqrt_dotProduct_fin_zero, sqrt_dotProduct_fin_zero, mul_zero]
    obtain ⟨η, hη, hηP⟩ := hηex
    have hb := quadForm_bounds_of_charpoly_eq_prod P hPs lamP hlam
    have hlpos := (definite_eigenvalue_test P hPs lamP hlam).1.1 hP
    have hmin := ciInf_pos_of_forall_pos hn lamP hlpos
    have hmax : 0 < ⨆ i, lamP i := hmin.trans_le (ciInf_le_ciSup_fin hn lamP)
    set V : (Fin n → ℝ) → ℝ := fun y => y ⬝ᵥ (P *ᵥ y) with hVdef
    set e : (Fin n → ℝ) → ℝ := fun y => Real.sqrt (y ⬝ᵥ y) with hedef
    set D' := {x : Fin n → ℝ | e x < η}
    have hD' : IsOpen D' := isOpen_lt continuous_sqrt_dotProduct continuous_const
    have hD'D : D' ⊆ D := fun x hx => (hηP x hx).1
    have h0' : (0 : Fin n → ℝ) ∈ D' := by simp [D', e, hη]
    have hVc : ContDiff ℝ 1 V := by simp only [V, dotProduct, mulVec]; fun_prop
    have hxx : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ x := fun x hx =>
      lt_of_le_of_ne (hxx x) fun h => hx (dotProduct_self_eq_zero.1 h.symm)
    have hVdotD' : ∀ x ∈ D', lieDeriv V f x ≤ -(1 / 2) * (x ⬝ᵥ x) := fun x hx => (hηP x hx).2
    have hVdot0 : ∀ x ∈ D', lieDeriv V f x ≤ 0 := fun x hx =>
      (hVdotD' x hx).trans (by nlinarith [hxx x])
    obtain ⟨hES', ⟨U', hU', hU'sol⟩, -⟩ := isExponentiallyStable_of_lyapunov D' f V hD' h0'
      (hfL.mono hD'D) hf0 hVc.contDiffOn (by simp [V])
      (fun x _ hx => lt_of_lt_of_le (mul_pos hmin (hpos x hx)) (hb x).1) hVdot0
      (⨅ i, lamP i) (⨆ i, lamP i) (1 / 2) hmin hmax (by norm_num) (fun x _ => hb x) hVdotD'
    set ρ := η / 2
    set m := (⨅ i, lamP i) * ρ ^ 2
    have hρB : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) ≤ ρ → x ∈ D' := fun x hx =>
      show e x < η by
        have : ρ < η := by simp only [ρ]; linarith
        simp only [e]; linarith
    have hm : ∀ x : Fin n → ℝ, Real.sqrt (x ⬝ᵥ x) = ρ → m ≤ V x := fun x hx => by
      have : x ⬝ᵥ x = ρ ^ 2 := by rw [← hx, Real.sq_sqrt (hxx x)]
      have := (hb x).1
      simp only [m, V]
      nlinarith
    have hstay : ∀ x, IsODESolutionOn f D (Ici 0) x → V (x 0) < m → e (x 0) < ρ →
        IsODESolutionOn f D' (Ici 0) x := fun x hx hV0 he0 t ht =>
      ⟨hρB _ (sqrt_dotProduct_lt_of_lyapunov_local hD'
        (hVc.differentiable one_ne_zero).differentiableOn hVdot0 hρB hm hx hV0 he0 t ht).le,
        (hx t ht).2⟩
    have hW : {x | V x < m} ∩ {x | e x < ρ} ∈ 𝓝 (0 : Fin n → ℝ) :=
      ((isOpen_lt hVc.continuous continuous_const).inter
        (isOpen_lt continuous_sqrt_dotProduct continuous_const)).mem_nhds
          ⟨by simp only [mem_ofPred_eq, V, m, mulVec_zero, dotProduct_zero]; positivity,
            by simp only [mem_ofPred_eq, dotProduct_zero, Real.sqrt_zero, ρ]; positivity⟩
    have hsol : ∀ x₀ ∈ {x | V x < m} ∩ {x | e x < ρ}, ∀ x, IsODESolutionOn f D (Ici 0) x →
        x 0 = x₀ → IsODESolutionOn f D' (Ici 0) x := fun x₀ hx₀ x hx hx0 =>
      hstay x hx (by rw [hx0]; exact hx₀.1) (by rw [hx0]; exact hx₀.2)
    have hmonoD : ∀ x, IsODESolutionOn f D' (Ici 0) x → IsODESolutionOn f D (Ici 0) x :=
      fun x hx t ht => ⟨hD'D (hx t ht).1, (hx t ht).2⟩
    have hexp : ∀ t : ℝ, -(1 / 2 / (2 * ⨆ i, lamP i)) * t = -(t / (4 * ⨆ i, lamP i)) :=
      fun t => by field_simp; ring
    refine ⟨⟨⟨η, hη, hηP⟩, U' ∩ ({x | V x < m} ∩ {x | e x < ρ}), inter_mem hU' hW,
      fun x₀ hx₀ => ⟨?_, fun x hx hx0 t ht => ?_⟩⟩, ?_⟩
    · obtain ⟨x, hx, hx0⟩ := (hU'sol x₀ hx₀.1).1
      exact ⟨x, hmonoD x hx, hx0⟩
    · have := (hU'sol x₀ hx₀.1).2 x (hsol x₀ hx₀.2 x hx hx0) hx0 t ht
      rwa [hexp] at this
    · obtain ⟨M, μ, δ₀, hM, hμ, hδ₀, hES⟩ := hES'
      obtain ⟨ρ', hρ', hρ'W⟩ := exists_sqrt_dotProduct_lt_subset hW
      refine ⟨M, μ, min δ₀ ρ', hM, hμ, lt_min hδ₀ hρ', fun x₀ hx₀ => ?_⟩
      have h1 := hES x₀ (hx₀.trans_le (min_le_left _ _))
      have hW0 := hρ'W x₀ (hx₀.trans_le (min_le_right _ _))
      refine ⟨?_, fun x hx hx0 t ht => h1.2 x (hsol x₀ hW0 x hx hx0) hx0 t ht⟩
      obtain ⟨x, hx, hx0⟩ := h1.1
      exact ⟨x, hmonoD x hx, hx0⟩
  obtain ⟨P, ⟨hPs, hPA⟩, hP, -⟩ := (isAsymptoticallyStable_linear_iff_lyapunov_eq A).1
    (isAsymptoticallyStable_linear_of_isHurwitz A hHur) 1 Matrix.PosDef.one
  obtain ⟨lamP, hlam⟩ := exists_charpoly_eq_prod_of_symm P hPs
  exact ⟨(key P lamP hP hPA hlam).2, fun P lamP hP hPA hlam => (key P lamP hP hPA hlam).1⟩

/-- Helper (no book label, l09:def:lie): the coordinate function `y ↦ yᵢ` has derivative the
`i`-th projection. -/
lemma hasFDerivAt_coord (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ => y i) (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) x :=
  hasFDerivAt_apply i x

/-- Helper (no book label, l09:def:lie): `V̇(x) = V'(f(x))` when `V` has derivative `V'` at `x`. -/
lemma lieDeriv_of_hasFDerivAt {V : (Fin n → ℝ) → ℝ} {f : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} {V' : (Fin n → ℝ) →L[ℝ] ℝ} (h : HasFDerivAt V V' x) :
    lieDeriv V f x = V' (f x) := by
  rw [lieDeriv, h.fderiv]

open Asymptotics in
/-- Helper (no book label, l09:ex:cubic): a function whose square is between `c₁/s` and `c₂/s`
(`c₁, c₂ > 0`, `s > 0`) is of order `s^{-1/2}`. -/
lemma isTheta_rpow_neg_half_of_sq_bounds {α : Type*} {l : Filter α} {u s : α → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ᶠ a in l, 0 < s a ∧ c₁ / s a ≤ u a ^ 2 ∧ u a ^ 2 ≤ c₂ / s a) :
    u =Θ[l] fun a => s a ^ (-(1 / 2 : ℝ)) := by
  have hg : ∀ a, 0 < s a → (s a ^ (-(1 / 2 : ℝ))) ^ 2 = (s a)⁻¹ := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    exact Real.rpow_neg_one (s a)
  refine ⟨IsBigO.of_bound (Real.sqrt c₂) ?_, IsBigO.of_bound (Real.sqrt c₁)⁻¹ ?_⟩
  · filter_upwards [h] with a ha
    obtain ⟨hs, -, h2⟩ := ha
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_of_nonneg (Real.sqrt_nonneg c₂), ← abs_mul,
      ← sq_le_sq, mul_pow, hg a hs, Real.sq_sqrt hc₂.le]
    simpa [div_eq_mul_inv] using h2
  · filter_upwards [h] with a ha
    obtain ⟨hs, h1, -⟩ := ha
    have hq := Real.sqrt_pos.2 hc₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_of_nonneg (inv_nonneg.2 hq.le), ← abs_mul,
      ← sq_le_sq, mul_pow, hg a hs, inv_pow, Real.sq_sqrt hc₁.le]
    rw [inv_mul_eq_div, le_div_iff₀ hc₁, inv_mul_eq_div]
    exact h1

/-- Helper (no book label, l09:ex:scalar): `x(t) = e^{λt}x₀` solves `ẋ = λx`. -/
lemma isODESolutionOn_scalar_linear (lam c : ℝ) :
    IsODESolutionOn (fun y : Fin 1 → ℝ => ![lam * y 0]) Set.univ (Set.Ici 0)
      (fun t => ![Real.exp (lam * t) * c]) :=
  (isODESolutionOn_fin_one_iff (fun s => lam * s) _).2 fun t _ => by
    have h := ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul lam)).mul_const c
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h using 1
    · simp
    · simp; ring

/-- Helper (no book label, l09:ex:scalar): every solution of `ẋ = λx` is `x(t) = e^{λt}x₀`. -/
lemma eq_scalar_linear_of_isODESolutionOn {lam : ℝ} {x : ℝ → Fin 1 → ℝ}
    (hx : IsODESolutionOn (fun y : Fin 1 → ℝ => ![lam * y 0]) Set.univ (Set.Ici 0) x) :
    ∀ t, 0 ≤ t → x t 0 = Real.exp (lam * t) * x 0 0 := by
  intro t ht
  have h := IsODESolutionOn.eq_of_locallyLipschitzOn
    (locallyLipschitzOn_fin_one (φ := fun s => lam * s) (by fun_prop)) hx
    (isODESolutionOn_scalar_linear lam (x 0 0)) (by ext i; fin_cases i; simp) t ht
  simpa using congrFun h 0

/-- Helper (no book label, l09:ex:scalarlyap): a function bounded below by `m‖x‖₂²` (`m > 0`) is
radially unbounded. -/
lemma isRadiallyUnbounded_of_le {V : (Fin n → ℝ) → ℝ} {m : ℝ} (hm : 0 < m)
    (h : ∀ x, m * (x ⬝ᵥ x) ≤ V x) : IsRadiallyUnbounded V := by
  intro M
  refine ⟨Real.sqrt (|M| / m), fun x hx => ?_⟩
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h1 : |M| / m ≤ x ⬝ᵥ x := (Real.sqrt_le_sqrt_iff h0).1 hx
  rw [div_le_iff₀ hm] at h1
  linarith [h x, le_abs_self M, mul_comm m (x ⬝ᵥ x)]

/-- Helper (no book label, l09:ex:planar): a nonzero planar state has a nonzero coordinate. -/
lemma ne_zero_fin_two {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h
  rw [not_or, not_not, not_not] at h
  exact hx (by ext i; fin_cases i <;> simp [h.1, h.2])

/-- Helper (no book label, l09:ex:dtscalar): along `x(t+1) = x(t)/(1 + x(t)²)` from `a ≠ 0`,
`1/x(t)²` grows by `2 + x(t)²` per step, `x(t) ≠ 0` and `x(t)² ≤ a²`. -/
lemma dt_rational_iterate (a : ℝ) (ha : a ≠ 0) (t : ℕ) :
    let g : (Fin 1 → ℝ) → Fin 1 → ℝ := fun x => ![x 0 / (1 + x 0 ^ 2)]
    (g^[t] ![a]) 0 ≠ 0 ∧ (g^[t] ![a]) 0 ^ 2 ≤ a ^ 2 ∧
      1 / a ^ 2 + 2 * t ≤ 1 / (g^[t] ![a]) 0 ^ 2 ∧
      1 / (g^[t] ![a]) 0 ^ 2 ≤ 1 / a ^ 2 + (2 + a ^ 2) * t := by
  intro g
  induction t with
  | zero => simp [ha]
  | succ t ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    set y := (g^[t] ![a]) 0
    have hy : 0 < y ^ 2 := by positivity
    have hw : 0 < 1 + y ^ 2 := by positivity
    have hg : (g (g^[t] ![a])) 0 = y / (1 + y ^ 2) := by simp [g, y]
    rw [hg]
    have hrec : 1 / (y / (1 + y ^ 2)) ^ 2 = 1 / y ^ 2 + 2 + y ^ 2 := by
      field_simp; ring
    refine ⟨div_ne_zero h0 hw.ne', ?_, ?_, ?_⟩
    · rw [div_pow]
      calc y ^ 2 / (1 + y ^ 2) ^ 2 ≤ y ^ 2 := div_le_self hy.le (by nlinarith)
        _ ≤ a ^ 2 := h1
    · rw [hrec]; push_cast; nlinarith
    · rw [hrec]; push_cast; nlinarith

end LinearSystems

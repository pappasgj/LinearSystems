/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.DT

/-!
# System

Systems as input–output maps: linearity, time invariance, memorylessness and delays.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 06 statements (`LinearSystemsBook/Ch06.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `delay` (book l06:def:delay; module `Model/System`): the delay operator
`(𝒟_T u)(t) = u(t - T)`, on signals over any time set `𝕋` with subtraction (`ℤ` in discrete
time, `ℝ` in continuous time). -/
def delay {𝕋 X : Type*} [Sub 𝕋] (T : 𝕋) (u : 𝕋 → X) : 𝕋 → X :=
  fun t => u (t - T)

/-- Dictionary entry `IsStateResponse` (book l06:def:response; module `Model/System`): `S` is a
system response map from time `t₀` with state space `ℝⁿ` and input class `U`,
`y(t) = 𝒮(x(t₀), u)(t)` for `t ≥ t₀`: it takes the pair (initial state, input signal on
`[t₀, ∞)`), so the output on `[t₀, ∞)` depends on the input only through its values on `[t₀, ∞)`.
DECISION: signals are functions on all of `𝕋`; only their values at `t ≥ t₀` matter. The book's
"minimal information" is not encoded (an informal remark). -/
def IsStateResponse {𝕋 : Type*} [LE 𝕋] (U : Set (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) : Prop :=
  ∀ x₀, ∀ u ∈ U, ∀ u' ∈ U, (∀ t, t₀ ≤ t → u t = u' t) → ∀ t, t₀ ≤ t → S x₀ u t = S x₀ u' t

/-- Dictionary entry `IsMemoryless` (book l06:def:response; module `Model/System`): the system
with response map `S` (from `t₀`, inputs in `U`) is memoryless: `y(t) = g(t, u(t))` for `t ≥ t₀` and
every input `u ∈ U`, for some `g`, whatever the initial state. -/
def IsMemoryless {𝕋 : Type*} [LE 𝕋] (U : Set (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) : Prop :=
  ∃ g : 𝕋 → (Fin m → ℝ) → Fin p → ℝ, ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = g t (u t)

/-- Dictionary entry `IsLinearResponse` (book l06:def:linear; module `Model/System`): the
response map `S` (from `t₀`, inputs in the vector space `U`) satisfies the superposition principle
`𝒮(α₁x₁ + α₂x₂, α₁u₁ + α₂u₂) = α₁𝒮(x₁, u₁) + α₂𝒮(x₂, u₂)` as output signals on `[t₀, ∞)`. -/
def IsLinearResponse {𝕋 : Type*} [LE 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) : Prop :=
  ∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ), ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ t, t₀ ≤ t →
    S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t

/-- Dictionary entry `IsTimeInvariant` (book l06:def:ti; module `Model/System`): the response
map `S t₀ x₀ u` (initial time `t₀`) is time-invariant for initial states in `X₀` and inputs in `U`:
`𝒮(t₀ + T, x₀, 𝒟_T u)(t + T) = 𝒮(t₀, x₀, u)(t)` for every `t₀`, every shift `T` and every `t ≥ t₀`.
Time-invariant is `X₀ = U = univ`; the zero-state response is time-invariant for `X₀ = {0}`, the
zero-input response for `U = {0}`. -/
def IsTimeInvariant {𝕋 : Type*} [AddGroup 𝕋] [LE 𝕋] (X₀ : Set (Fin n → ℝ))
    (U : Set (𝕋 → Fin m → ℝ)) (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    Prop :=
  ∀ t₀ T : 𝕋, ∀ x₀ ∈ X₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S (t₀ + T) x₀ (delay T u) (t + T) = S t₀ x₀ u t

/-- `l06:def:response` `x(t₀)` is the state of the system with response map `𝒮` if the output on
`[t₀, ∞)` is `𝒮(x(t₀), u)`, depending on the input only through `u` on `[t₀, ∞)`; the system is
memoryless if `y(t) = g(t, u(t))` for its inputs `u ∈ 𝒰`.
DECISION: the response map is a function on all signals over a time set `𝕋` (`ℤ` or `ℝ`), the
input class is a set `U`. "Minimal information" and "if the output depends on the input alone,
the system has no state" are informal. -/
theorem response_spec {𝕋 : Type*} [LE 𝕋] (U : Set (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsStateResponse U t₀ S ↔
      ∀ x₀, ∀ u ∈ U, ∀ u' ∈ U, (∀ t, t₀ ≤ t → u t = u' t) →
        ∀ t, t₀ ≤ t → S x₀ u t = S x₀ u' t) ∧
    (IsMemoryless U t₀ S ↔
      ∃ g : 𝕋 → (Fin m → ℝ) → Fin p → ℝ, ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = g t (u t)) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Helper (no book label, l06:pro:dtresponse): a solution of `x(t+1) = Ax(t) + Bu(t)` is
`dtState A B (x 0) u`. -/
theorem isDTSolution_eq_dtState (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ)
    (hx : IsDTSolution (fun _ => A) (fun _ => B) u x) (t : ℕ) : x t = dtState A B (x 0) u t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hx t, ih, dtState]

/-- Helper (no book label, l06:pro:dtresponse): the closed form of `dtState` as a sum over
`Finset.range`. -/
theorem dtState_eq_sum_range (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    dtState A B x₀ u t =
      A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B) *ᵥ u k := by
  rw [dtState_eq, Fin.sum_univ_eq_sum_range (fun k => (A ^ (t - 1 - k) * B) *ᵥ u k)]

/-- `l06:pro:dtresponse` For `x(t+1) = Ax(t) + Bu(t)`, `y = Cx`, `x(0) = x₀`: for every `t ≥ 0`,
`x(t) = Aᵗx₀ + ∑_{k<t} A^{t-1-k}Bu(k)` and `y(t) = 𝒮(x₀, u)(t) = CAᵗx₀ + ∑_{k<t} CA^{t-1-k}Bu(k)`
(empty sum zero); `x₀` and `u(0), …, u(t-1)` determine `y(t)`.
DECISION: `x` is any solution (`IsDTSolution`) with `x 0 = x₀`; it equals the approved
`dtState`. -/
theorem dt_response (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ)
    (hx : IsDTSolution (fun _ => A) (fun _ => B) u x) (h0 : x 0 = x₀) :
    (∀ t, x t = A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B) *ᵥ u k) ∧
    (∀ t, C *ᵥ x t =
      (C * A ^ t) *ᵥ x₀ + ∑ k ∈ Finset.range t, (C * A ^ (t - 1 - k) * B) *ᵥ u k) ∧
    (∀ t, x t = dtState A B x₀ u t) ∧
    ∀ (t : ℕ) (u' : ℕ → Fin m → ℝ) (x' : ℕ → Fin n → ℝ),
      IsDTSolution (fun _ => A) (fun _ => B) u' x' → x' 0 = x₀ → (∀ k < t, u' k = u k) →
        C *ᵥ x' t = C *ᵥ x t := by
  have hS : ∀ t, x t = dtState A B x₀ u t := fun t =>
    h0 ▸ isDTSolution_eq_dtState A B u x hx t
  have hF : ∀ t, x t = A ^ t *ᵥ x₀ + ∑ k ∈ Finset.range t, (A ^ (t - 1 - k) * B) *ᵥ u k :=
    fun t => (hS t).trans (dtState_eq_sum_range A B x₀ u t)
  refine ⟨hF, fun t => ?_, hS, fun t u' x' hx' h0' hu => ?_⟩
  · rw [hF t, mulVec_add, mulVec_mulVec, mulVec_sum]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  · have hx't := isDTSolution_eq_dtState A B u' x' hx' t
    rw [h0'] at hx't
    rw [hF t, hx't, dtState_eq_sum_range]
    congr 2
    exact Finset.sum_congr rfl fun k hk => by rw [hu k (Finset.mem_range.mp hk)]

/-- `l06:def:linear` The system is linear if the superposition principle holds for all scalars,
initial states and inputs in `𝒰`, as an identity between output signals on `[t₀, ∞)`. -/
theorem linear_spec {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    IsLinearResponse U t₀ S ↔
      ∀ (α₁ α₂ : ℝ) (x₁ x₂ : Fin n → ℝ), ∀ u₁ ∈ U, ∀ u₂ ∈ U,
        (fun t : Set.Ici t₀ => S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t) =
          fun t : Set.Ici t₀ => α₁ • S x₁ u₁ t + α₂ • S x₂ u₂ t := by
  constructor
  · intro h α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂
    funext t
    exact h α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t t.2
  · intro h α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t ht
    exact congrFun (h α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂) ⟨t, ht⟩

/-- `l06:pro:linearity` Linear iff additive and homogeneous (all states, inputs, scalars); then
`𝒮(0, 0) = 0`. -/
theorem linearity {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsLinearResponse U t₀ S ↔
      (∀ x₁ x₂, ∀ u₁ ∈ U, ∀ u₂ ∈ U, ∀ t, t₀ ≤ t →
        S (x₁ + x₂) (u₁ + u₂) t = S x₁ u₁ t + S x₂ u₂ t) ∧
      ∀ (α : ℝ) x, ∀ u ∈ U, ∀ t, t₀ ≤ t → S (α • x) (α • u) t = α • S x u t) ∧
    (IsLinearResponse U t₀ S → ∀ t, t₀ ≤ t → S 0 0 t = 0) := by
  refine ⟨⟨fun h => ⟨fun x₁ x₂ u₁ hu₁ u₂ hu₂ t ht => ?_, fun α x u hu t ht => ?_⟩,
    fun ⟨ha, hh⟩ α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t ht => ?_⟩, fun h t ht => ?_⟩
  · simpa using h 1 1 x₁ x₂ u₁ hu₁ u₂ hu₂ t ht
  · simpa using h α 0 x 0 u hu 0 U.zero_mem t ht
  · rw [ha _ _ _ (U.smul_mem α₁ hu₁) _ (U.smul_mem α₂ hu₂) t ht, hh α₁ x₁ u₁ hu₁ t ht,
      hh α₂ x₂ u₂ hu₂ t ht]
  · simpa using h 0 0 0 0 0 U.zero_mem 0 U.zero_mem t ht

/-- `l06:thm:decomposition` If the system is linear, `𝒮_zi(x₀) = 𝒮(x₀, 0)` and `𝒮_zs(u) = 𝒮(0, u)`
are linear maps `ℝⁿ → 𝒴`, `𝒰 → 𝒴` and `𝒮(x₀, u) = 𝒮_zi(x₀) + 𝒮_zs(u)`; conversely a response
`L₁x₀ + L₂u` with `L₁`, `L₂` linear is linear.
DECISION: `𝒴` is the space of signals on `[t₀, ∞)`, `Set.Ici t₀ → Fin p → ℝ`. -/
theorem decomposition {𝕋 : Type*} [Preorder 𝕋] (U : Submodule ℝ (𝕋 → Fin m → ℝ)) (t₀ : 𝕋)
    (S : (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsLinearResponse U t₀ S →
      (∃ L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
        ∀ x₀ (t : Set.Ici t₀), L₁ x₀ t = S x₀ 0 t) ∧
      (∃ L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ),
        ∀ (u : U) (t : Set.Ici t₀), L₂ u t = S 0 (u : 𝕋 → Fin m → ℝ) t) ∧
      ∀ x₀, ∀ u ∈ U, ∀ t, t₀ ≤ t → S x₀ u t = S x₀ 0 t + S 0 u t) ∧
    ∀ (L₁ : (Fin n → ℝ) →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)) (L₂ : U →ₗ[ℝ] (Set.Ici t₀ → Fin p → ℝ)),
      (∀ x₀ (u : U) (t : Set.Ici t₀), S x₀ (u : 𝕋 → Fin m → ℝ) t = L₁ x₀ t + L₂ u t) →
        IsLinearResponse U t₀ S := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun L₁ L₂ hS => ?_⟩
  · refine ⟨{ toFun := fun x₀ t => S x₀ 0 t, map_add' := ?_, map_smul' := ?_ }, fun _ _ => rfl⟩
    · intro x y
      funext t
      simpa using h 1 1 x y 0 U.zero_mem 0 U.zero_mem t t.2
    · intro c x
      funext t
      simpa using h c 0 x 0 0 U.zero_mem 0 U.zero_mem t t.2
  · refine ⟨{ toFun := fun u t => S 0 u.1 t, map_add' := ?_, map_smul' := ?_ },
      fun _ _ => rfl⟩
    · intro u v
      funext t
      simpa using h 1 1 0 0 u u.2 v v.2 t t.2
    · intro c u
      funext t
      simpa using h c 0 0 0 u u.2 0 U.zero_mem t t.2
  · intro x₀ u hu t ht
    simpa using h 1 1 x₀ 0 0 U.zero_mem u hu t ht
  · intro α₁ α₂ x₁ x₂ u₁ hu₁ u₂ hu₂ t ht
    have h1 : S (α₁ • x₁ + α₂ • x₂) (α₁ • u₁ + α₂ • u₂) t = L₁ (α₁ • x₁ + α₂ • x₂) ⟨t, ht⟩ +
        L₂ (α₁ • (⟨u₁, hu₁⟩ : U) + α₂ • (⟨u₂, hu₂⟩ : U)) ⟨t, ht⟩ :=
      hS (α₁ • x₁ + α₂ • x₂) (α₁ • ⟨u₁, hu₁⟩ + α₂ • ⟨u₂, hu₂⟩) ⟨t, ht⟩
    rw [h1, hS x₁ ⟨u₁, hu₁⟩ ⟨t, ht⟩, hS x₂ ⟨u₂, hu₂⟩ ⟨t, ht⟩, map_add, map_smul, map_add,
      map_smul, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    abel

/-- `l06:def:delay` The delayed signal `(𝒟_T u)(t) = u(t - T)`; `𝒟_T` is the delay operator.
DECISION: any time set with subtraction (`ℤ` or `ℝ`). -/
theorem delay_spec {𝕋 X : Type*} [Sub 𝕋] (T : 𝕋) (u : 𝕋 → X) (t : 𝕋) :
    delay T u t = u (t - T) :=
  rfl

/-- `l06:def:ti` Time-invariant: `𝒮(t₀ + T, x₀, 𝒟_T u) = 𝒟_T 𝒮(t₀, x₀, u)` (on `[t₀ + T, ∞)`),
i.e. `𝒮(t₀ + T, x₀, 𝒟_T u)(t + T) = 𝒮(t₀, x₀, u)(t)` for `t ≥ t₀`, for every `t₀`, `T`, `x₀`,
`u`; otherwise time-varying; the zero-state response is time-invariant if this holds for
`x₀ = 0`, the zero-input response if it holds for `u ≡ 0`.
DECISION: time set an ordered additive group (`ℤ` or `ℝ`). -/
theorem ti_spec {𝕋 : Type*} [AddCommGroup 𝕋] [PartialOrder 𝕋] [IsOrderedAddMonoid 𝕋]
    (S : 𝕋 → (Fin n → ℝ) → (𝕋 → Fin m → ℝ) → 𝕋 → Fin p → ℝ) :
    (IsTimeInvariant Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u t, t₀ ≤ t → S (t₀ + T) x₀ (delay T u) (t + T) = S t₀ x₀ u t) ∧
    (IsTimeInvariant Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u s, t₀ + T ≤ s → S (t₀ + T) x₀ (delay T u) s = delay T (S t₀ x₀ u) s) ∧
    (IsTimeInvariant {0} Set.univ S ↔
      ∀ t₀ T u t, t₀ ≤ t → S (t₀ + T) 0 (delay T u) (t + T) = S t₀ 0 u t) ∧
    (IsTimeInvariant Set.univ {0} S ↔
      ∀ t₀ T x₀ t, t₀ ≤ t → S (t₀ + T) x₀ 0 (t + T) = S t₀ x₀ 0 t) := by
  have h1 : IsTimeInvariant Set.univ Set.univ S ↔
      ∀ t₀ T x₀ u t, t₀ ≤ t → S (t₀ + T) x₀ (delay T u) (t + T) = S t₀ x₀ u t := by
    simp [IsTimeInvariant]
  refine ⟨h1, h1.trans ⟨fun h t₀ T x₀ u s hs => ?_, fun h t₀ T x₀ u t ht => ?_⟩, ?_, ?_⟩
  · have := h t₀ T x₀ u (s - T) (le_sub_iff_add_le.mpr hs)
    rwa [sub_add_cancel] at this
  · have := h t₀ T x₀ u (t + T) (add_le_add ht le_rfl)
    rw [this, delay, add_sub_cancel_right]
  · simp [IsTimeInvariant]
  · constructor
    · intro h t₀ T x₀ t ht
      have := h t₀ T x₀ trivial 0 rfl t ht
      rwa [show delay T (0 : 𝕋 → Fin m → ℝ) = 0 from rfl] at this
    · intro h t₀ T x₀ _ u hu t ht
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact h t₀ T x₀ t ht

end LinearSystems

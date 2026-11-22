/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Integrals
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability

/-!
# Duality between observability and controllability

Observability of (A, C) is controllability of (Aᵀ, Cᵀ).

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch14.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `l14:thm:duality` (i) `𝒪(A, C)ᵀ = 𝒞(Aᵀ, Cᵀ)`; (ii) `W_o(0, T)` of `(A, C)` is the
controllability Gramian `W_c(0, T)` of `(Aᵀ, Cᵀ)`; (iii) `𝓝(𝒪(A, C)) = 𝓡(𝒞(Aᵀ, Cᵀ))^⊥`;
(iv) `(A, C)` is observable iff `(Aᵀ, Cᵀ)` is controllable.
DECISION: (ii) for every real `T`; (iv) horizon by horizon for every `T > 0` (it implies the
horizonless reading); `⊥` is with respect to the dot product. -/
theorem duality (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (obsMatrix A C)ᵀ = ctrbMatrix Aᵀ Cᵀ ∧
    (∀ T : ℝ, obsGramian A C T = gramian Aᵀ Cᵀ T) ∧
    (LinearMap.ker (obsMatrix A C).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ z ∈ LinearMap.range (ctrbMatrix Aᵀ Cᵀ).mulVecLin, z ⬝ᵥ x = 0} ∧
    ∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ ControllableOn Aᵀ Cᵀ T) := by
  have h1 : (obsMatrix A C)ᵀ = ctrbMatrix Aᵀ Cᵀ := by
    ext i q
    simp only [transpose_apply, obsMatrix, ctrbMatrix, of_apply, ← transpose_pow,
      ← transpose_mul]
  refine ⟨h1, obsGramian_eq_gramian A C, ?_, fun T hT => observableOn_iff_controllableOn A C hT⟩
  have key : ∀ w x, (obsMatrix A C)ᵀ *ᵥ w ⬝ᵥ x = w ⬝ᵥ obsMatrix A C *ᵥ x := fun w x => by
    rw [mulVec_transpose, dotProduct_mulVec]
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq,
    LinearMap.mem_range, forall_exists_index, ← h1]
  constructor
  · rintro hx _ w rfl
    rw [key, hx, dotProduct_zero]
  · intro h
    have := h _ (obsMatrix A C *ᵥ x) rfl
    rw [key] at this
    exact dotProduct_self_eq_zero.1 this

/-- `l14:pro:adjointdual` With `L̃_r` the reachability operator of `(Aᵀ, Cᵀ)` (approved
`reachOp Aᵀ Cᵀ T`) and `𝒥` the time reversal `(𝒥v)(t) = v(T - t)`: `𝒥` is an isometry of
`𝒰_T` with `𝒥^* = 𝒥⁻¹ = 𝒥`, `𝒴_T ⊆ 𝒰_T`, and `𝒥` maps `𝒴_T` onto itself; `L̃_r^* = 𝒥𝓛_o`, i.e.
`(L̃_r^* z)(t) = Ce^{A(T-t)}z` is the adjoint of `L̃_r` (`⟨L̃_r v, z⟩ = ∫₀ᵀ vᵀ L̃_r^* z`);
consequently `𝓝(𝓛_o) = 𝓝(L̃_r^*) = 𝓡(L̃_r)^⊥`, and `𝓛_o` is
injective iff `L̃_r` is surjective.
DECISION: `𝒰_T` is `Admissible T` (approved); `𝒴_T` is `ContinuousOn · (Set.Icc 0 T)`;
`L̃_r^*` is the approved `reachAdj Aᵀ Cᵀ T`, and `L̃_r^* = 𝒥𝓛_o` is stated pointwise; `𝓝(L̃_r^*)`
is up to a.e. equality on `(0, T]` (approved convention); `𝓡(L̃_r)` is the image of `𝒰_T`.
DECISION: "isometry" is preservation of `∫₀ᵀ vᵀw`; "`𝒥^* = 𝒥`" is `⟨𝒥v, w⟩ = ⟨v, 𝒥w⟩`. -/
theorem adjoint_duality (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    let Jr : (ℝ → Fin p → ℝ) → ℝ → Fin p → ℝ := fun v t => v (T - t)
    (∀ v : ℝ → Fin p → ℝ, Admissible T v → Admissible T (Jr v)) ∧
    (∀ v w : ℝ → Fin p → ℝ, Admissible T v → Admissible T w →
      ∫ t in (0)..T, Jr v t ⬝ᵥ Jr w t = ∫ t in (0)..T, v t ⬝ᵥ w t) ∧
    (∀ v : ℝ → Fin p → ℝ, Jr (Jr v) = v) ∧
    (∀ v w : ℝ → Fin p → ℝ, Admissible T v → Admissible T w →
      ∫ t in (0)..T, Jr v t ⬝ᵥ w t = ∫ t in (0)..T, v t ⬝ᵥ Jr w t) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → Admissible T y) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn (Jr y) (Set.Icc 0 T)) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ∃ w : ℝ → Fin p → ℝ, ContinuousOn w (Set.Icc 0 T) ∧ Jr w = y) ∧
    (∀ v : ℝ → Fin p → ℝ, Admissible T v → ∀ z : Fin n → ℝ,
      reachOp Aᵀ Cᵀ T v ⬝ᵥ z = ∫ t in (0)..T, v t ⬝ᵥ reachAdj Aᵀ Cᵀ T z t) ∧
    (∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = Jr (obsOp A C z) t) ∧
    (∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = C *ᵥ (expm A (T - t) *ᵥ z)) ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {z | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} ∧
    {z : Fin n → ℝ | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} =
      {z | ∀ x ∈ {x : Fin n → ℝ | ∃ v, Admissible T v ∧ reachOp Aᵀ Cᵀ T v = x}, x ⬝ᵥ z = 0} ∧
    ((∀ x : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0) → x = 0) ↔
      {x : Fin n → ℝ | ∃ v, Admissible T v ∧ reachOp Aᵀ Cᵀ T v = x} = Set.univ) := by
  intro Jr
  have hJJ : ∀ v : ℝ → Fin p → ℝ, Jr (Jr v) = v := fun v => by
    funext t
    simp only [Jr, sub_sub_cancel]
  have hJc : ∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn (Jr y) (Set.Icc 0 T) := fun y hy =>
    hy.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  have hRA : ∀ (z : Fin n → ℝ) (t : ℝ), reachAdj Aᵀ Cᵀ T z t = C *ᵥ (expm A (T - t) *ᵥ z) :=
    fun z t => by simp only [reachAdj, transpose_transpose, expm_transpose]
  have hN : {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {z | reachAdj Aᵀ Cᵀ T z =ᵐ[volume.restrict (Set.Ioc 0 T)] 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      rw [hRA]
      exact h (T - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    · intro h s hs
      have hc : Continuous (reachAdj Aᵀ Cᵀ T z) := continuous_reachAdj _ _ T z
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
      have := Measure.eqOn_Icc_of_ae_eq volume hT.ne h hc.continuousOn continuousOn_const
        (show T - s ∈ Set.Icc 0 T from ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩)
      rw [hRA, sub_sub_cancel] at this
      exact this
  refine ⟨fun v hv => ?_, fun v w _ _ => ?_, hJJ, fun v w _ _ => ?_,
    fun y hy => admissible_of_continuousOn hy, hJc,
    fun y hy => ⟨Jr y, hJc y hy, hJJ y⟩, fun v hv z => reachOp_dot Aᵀ Cᵀ hT.le hv z,
    fun z t => by rw [hRA]; rfl, hRA, hN, ?_, ?_⟩
  · have hmp : MeasurePreserving (fun t : ℝ => T - t) (volume.restrict (Set.Ico 0 T))
        (volume.restrict (Set.Ioc 0 T)) := by
      have := ((volume : Measure ℝ).measurePreserving_sub_left T).restrict_preimage
        (measurableSet_Ioc (a := 0) (b := T))
      have hpre : (fun t : ℝ => T - t) ⁻¹' Set.Ioc 0 T = Set.Ico 0 T := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      rwa [hpre] at this
    have := hv.comp_measurePreserving hmp
    unfold Admissible
    rwa [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
  · have := intervalIntegral.integral_comp_sub_left (fun s => v s ⬝ᵥ w s) (a := 0) (b := T) T
    simpa only [sub_self, sub_zero] using this
  · have := intervalIntegral.integral_comp_sub_left (fun s => v s ⬝ᵥ w (T - s)) (a := 0)
      (b := T) T
    simp only [sub_self, sub_zero, sub_sub_cancel] at this
    exact this
  · rw [← hN, obsNull_eq_ker A C hT, obsGramian_eq_gramian]
    exact (gramian_test_parts Aᵀ Cᵀ T hT).2.2.1.symm
  · rw [((controllableOn_iff_reachOp_surjective Aᵀ Cᵀ T hT).1).symm,
      ← observableOn_iff_controllableOn A C hT, (observableOn_iff_injective A C T hT).2.2.1]
    constructor
    · intro h
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨h x, by rintro rfl t _; simp [obsOp]⟩
    · intro h x hx
      have : x ∈ ({0} : Set (Fin n → ℝ)) := h ▸ hx
      exact this

end LinearSystems

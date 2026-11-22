/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Model.LTV
import LinearSystems.Model.PhasePortrait

/-!
# Helpers for the Ch. 8 examples that also use the Ch. 7 phase-portrait library

Worked time-varying examples from Chapter 8.

## Implementation notes

The switched periodic system of `l08:ex:switched` (the switched coefficient, its state-transition
matrix on each half period, closed forms of the two foci, numerical bounds) and the Vinograd system
of `l08:ex:vinograd` (frozen-time decay, the two solutions, `Φ(t, 0) = X(t)`).
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section SwitchedHelpers

open scoped Real

/-- Helper (no book label, l08:ex:switched): a function constant on every `[kh, (k+1)h)` is
piecewise continuous on `ℝ`. -/
theorem switched_pwc_of_const_Ico {E : Type*} [TopologicalSpace E] {f : ℝ → E} {h : ℝ} (hh : 0 < h)
    (hf : ∀ k : ℤ, ∀ t ∈ Set.Ico (k * h) ((k + 1) * h), f t = f (k * h)) :
    IsPiecewiseContinuousOn Set.univ f := by
  intro a b
  refine ⟨(Finset.Icc ⌊a / h⌋ ⌈b / h⌉).image (fun k : ℤ => (k : ℝ) * h), ?_, ?_⟩
  · rintro t ⟨-, hta, htb⟩ htS
    set k := ⌊t / h⌋ with hk
    have hk1 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).1 (Int.floor_le _)
    have hk2 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
    have hne : (k : ℝ) * h ≠ t := by
      intro he
      apply htS
      refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, he⟩
      · exact Int.floor_mono (div_le_div_of_nonneg_right hta hh.le)
      · exact (Int.floor_le_ceil _).trans (Int.ceil_mono (div_le_div_of_nonneg_right htb hh.le))
    have hlt : (k : ℝ) * h < t := lt_of_le_of_ne hk1 hne
    refine ((continuousAt_const (y := f (k * h))).congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds hlt hk2] with s hs
    exact (hf k s ⟨hs.1.le, hs.2⟩).symm
  · intro s _ _
    rw [Set.univ_inter, Set.univ_inter]
    constructor
    · set k : ℤ := ⌈s / h⌉ - 1 with hk
      have hk1 : (k : ℝ) * h < s := by
        rw [← lt_div_iff₀ hh, hk]; push_cast; linarith [Int.ceil_lt_add_one (s / h)]
      have hk2 : s ≤ ((k : ℝ) + 1) * h := by
        rw [← div_le_iff₀ hh, hk]; push_cast; linarith [Int.le_ceil (s / h)]
      refine ⟨f (k * h), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hk1] with x hx
      exact (hf k x ⟨hx.1.le, hx.2.trans_le hk2⟩).symm
    · set k := ⌊s / h⌋ with hk
      have hk1 : (k : ℝ) * h ≤ s := (le_div_iff₀ hh).1 (Int.floor_le _)
      have hk2 : s < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one _)
      refine ⟨f (k * h), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hk2] with x hx
      exact (hf k x ⟨hk1.trans hx.1.le, hx.2⟩).symm

/-- Helper (no book label, l08:ex:switched): the switched coefficient `B₁` on the first half of each
period `π/2`, `B₂` on the second. -/
noncomputable def switchedCoeff (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun t => if Int.fract (t / (π / 2)) < 1 / 2 then B₁ else B₂

/-- Helper (no book label, l08:ex:switched): the value of `Int.fract (t / (π/2))` on period `m`. -/
theorem switched_fract_eq {m : ℤ} {t : ℝ} (h1 : m * (π / 2) ≤ t) (h2 : t < (m + 1) * (π / 2)) :
    Int.fract (t / (π / 2)) = t / (π / 2) - m := by
  have hp : 0 < π / 2 := by positivity
  have : ⌊t / (π / 2)⌋ = m := by
    rw [Int.floor_eq_iff]
    exact ⟨(le_div_iff₀ hp).2 h1, (div_lt_iff₀ hp).2 h2⟩
  rw [← this, Int.self_sub_floor]

/-- Helper (no book label, l08:ex:switched): `A(t) = B₁` on the first half of period `m`. -/
theorem switchedCoeff_first (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) {m : ℤ} {t : ℝ}
    (h1 : m * (π / 2) ≤ t)
    (h2 : t < m * (π / 2) + π / 4) : switchedCoeff B₁ B₂ t = B₁ := by
  have hp : 0 < π / 2 := by positivity
  have e := switched_fract_eq h1 (by linarith [Real.pi_pos])
  have : t / (π / 2) < m + 1 / 2 := by
    rw [div_lt_iff₀ hp]; linarith
  have h3 : t / (π / 2) - m < 1 / 2 := by linarith
  simp only [switchedCoeff, e, h3, ↓reduceIte]

/-- Helper (no book label, l08:ex:switched): `A(t) = B₂` on the second half of period `m`. -/
theorem switchedCoeff_second (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) {m : ℤ} {t : ℝ}
    (h1 : m * (π / 2) + π / 4 ≤ t) (h2 : t < (m + 1) * (π / 2)) : switchedCoeff B₁ B₂ t = B₂ := by
  have hp : 0 < π / 2 := by positivity
  have e := switched_fract_eq (by linarith [Real.pi_pos]) h2
  have : m + 1 / 2 ≤ t / (π / 2) := by
    rw [le_div_iff₀ hp]; linarith
  have h3 : ¬ t / (π / 2) - m < 1 / 2 := by linarith
  simp only [switchedCoeff, e, h3, ↓reduceIte]

/-- Helper (no book label, l08:ex:switched): `A(t + π/2) = A(t)`. -/
theorem switchedCoeff_periodic (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    switchedCoeff B₁ B₂ (t + π / 2) = switchedCoeff B₁ B₂ t := by
  have hp : π / 2 ≠ 0 := by positivity
  have e : (t + π / 2) / (π / 2) = t / (π / 2) + 1 := by field_simp
  simp only [switchedCoeff, e, Int.fract_add_one]

/-- Helper (no book label, l08:ex:switched): `A` is constant on every quarter-period interval
`[kπ/4, (k+1)π/4)`. -/
theorem switchedCoeff_const_Ico (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℤ) :
    ∀ t ∈ Set.Ico (k * (π / 4)) ((k + 1) * (π / 4)),
      switchedCoeff B₁ B₂ t = switchedCoeff B₁ B₂ (k * (π / 4)) := by
  rintro t ⟨h1, h2⟩
  have hpi := Real.pi_pos
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · push_cast at h1 h2 ⊢
    rw [switchedCoeff_first B₁ B₂ (m := m) (by linarith) (by linarith),
      switchedCoeff_first B₁ B₂ (m := m) (by linarith) (by linarith)]
  · push_cast at h1 h2 ⊢
    rw [switchedCoeff_second B₁ B₂ (m := m) (by linarith) (by linarith),
      switchedCoeff_second B₁ B₂ (m := m) (by linarith) (by linarith)]

/-- Helper (no book label, l08:ex:switched): `A` is piecewise continuous on `ℝ`. -/
theorem switchedCoeff_pwc (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPiecewiseContinuousOn Set.univ (switchedCoeff B₁ B₂) :=
  switched_pwc_of_const_Ico (by positivity) (switchedCoeff_const_Ico B₁ B₂)

/-- Helper (no book label, l08:ex:switched): `ẋ = A(t)x` is periodic with period `π/2`. -/
theorem switchedCoeff_periodicLTV (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPeriodicLTV (switchedCoeff B₁ B₂) (π / 2) :=
  ⟨by positivity, switchedCoeff_pwc B₁ B₂, switchedCoeff_periodic B₁ B₂⟩

/-- Helper (no book label, l08:ex:switched): on a window where `A` is the constant `C` (except at
the right end), `Φ(t, a) = e^{C(t - a)}`. -/
theorem switched_stm_eq_expm {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsPiecewiseContinuousOn Set.univ A) {C : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (hab : a ≤ b) (hC : ∀ s ∈ Set.Ico a b, A s = C) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    stm A t a = expm C (t - a) := by
  have hI : (Set.Icc a b).OrdConnected := Set.ordConnected_Icc
  have hY : IsLTVMatSolutionOn (Set.Icc a b) A (fun s => expm C (s - a)) := by
    refine isLTVMatSolutionOn_of_hasDerivWithinAt (S := {b}) ?_ ?_ ?_
    · exact ((expm_deriv C).1.continuous.comp (continuous_sub_right a)).continuousOn
    · exact fun _ _ => (Set.finite_singleton b).inter_of_left _
    · intro s hs hsb
      have hAs : A s = C := hC s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
      rw [hAs]
      exact ((expm_deriv C).2.1 (s - a)).comp_sub_const s a |>.hasDerivWithinAt
  have key := ltvMatSolution_eq_stm_mul hI (hA.mono (Set.subset_univ _))
    (Set.left_mem_Icc.2 hab) hY ht
  rw [key]
  simp [expm_zero]

/-- Helper (no book label, l08:ex:switched): `e^{[a p; q a]t} = e^{at}[cos βt, (p/β) sin βt; (q/β)
sin βt, cos βt]` when `pq = -β²`. -/
theorem switched_expm_focus (a p q β t : ℝ) (hβ : β ≠ 0) (hpq : p * q = -β ^ 2) :
    expm !![a, p; q, a] t = Real.exp (a * t) • !![Real.cos (β * t), p / β * Real.sin (β * t);
      q / β * Real.sin (β * t), Real.cos (β * t)] := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![a, p; q, a]
  refine ext_of_mulVec_single fun j => ?_
  set w : Fin 2 → ℝ := Pi.single j 1
  set f : ℝ → Fin 2 → ℝ := fun s =>
    ![Real.exp (a * s) * (Real.cos (β * s) * w 0 + p / β * Real.sin (β * s) * w 1),
      Real.exp (a * s) * (q / β * Real.sin (β * s) * w 0 + Real.cos (β * s) * w 1)] with hf
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * s) * a) s :=
    fun s => by simpa using ((hasDerivAt_id s).const_mul a).exp
  have hC : ∀ s, HasDerivAt (fun s => Real.cos (β * s)) (-Real.sin (β * s) * β) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul β).cos
  have hS : ∀ s, HasDerivAt (fun s => Real.sin (β * s)) (Real.cos (β * s) * β) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul β).sin
  have hder : ∀ s, HasDerivAt f (J *ᵥ f s) s := fun s => by
    have h := hasDerivAt_vecCons_fin_two
      ((hE s).mul (((hC s).mul_const (w 0)).add (((hS s).const_mul (p / β)).mul_const (w 1))))
      ((hE s).mul ((((hS s).const_mul (q / β)).mul_const (w 0)).add ((hC s).mul_const (w 1))))
    refine h.congr_deriv ?_
    ext i
    fin_cases i
    · simp [J, f, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      linear_combination
        (-(w 0) * Real.sin (s * β)) * hpq
    · simp [J, f, mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      linear_combination
        (-(w 1) * Real.sin (s * β)) * hpq
  have h0 : f 0 = w := by
    ext i
    fin_cases i <;> simp [f]
  have hsol := (zero_input J w).2.2 f hder h0 t
  rw [← hsol]
  ext i
  fin_cases i <;> simp [f, mulVec, dotProduct, Fin.sum_univ_two] <;> ring


/-- Helper (no book label, l08:ex:switched): closed form of `e^{[a 4; -1 a]t}`. -/
theorem switched_expm1 (a t : ℝ) : expm !![a, 4; -1, a] t = Real.exp (a * t) •
    !![Real.cos (2 * t), 2 * Real.sin (2 * t); -(1 / 2 * Real.sin (2 * t)), Real.cos (2 * t)] := by
  refine (switched_expm_focus a 4 (-1) 2 t two_ne_zero (by norm_num)).trans ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Helper (no book label, l08:ex:switched): closed form of `e^{[a 1; -4 a]t}`. -/
theorem switched_expm2 (a t : ℝ) : expm !![a, 1; -4, a] t = Real.exp (a * t) •
    !![Real.cos (2 * t), 1 / 2 * Real.sin (2 * t); -(2 * Real.sin (2 * t)), Real.cos (2 * t)] := by
  refine (switched_expm_focus a 1 (-4) 2 t two_ne_zero (by norm_num)).trans ?_
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Helper (no book label, l08:ex:switched): `e^{[a 4; -1 a]π/4}`. -/
theorem switched_expm1_quarter (a : ℝ) :
    expm !![a, 4; -1, a] (π / 4) = Real.exp (a * (π / 4)) • !![0, 2; -1 / 2, 0] := by
  rw [switched_expm1]
  have e : 2 * (π / 4) = π / 2 := by ring
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e]

/-- Helper (no book label, l08:ex:switched): `e^{[a 1; -4 a]π/4}`. -/
theorem switched_expm2_quarter (a : ℝ) :
    expm !![a, 1; -4, a] (π / 4) = Real.exp (a * (π / 4)) • !![0, 1 / 2; -2, 0] := by
  rw [switched_expm2]
  have e : 2 * (π / 4) = π / 2 := by ring
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e]

/-- Helper (no book label, l08:ex:switched): `e^{[a 4; -1 a]π/2} = -e^{aπ/2}I`. -/
theorem switched_expm1_half (a : ℝ) :
    expm !![a, 4; -1, a] (π / 2) = (-Real.exp (a * (π / 2))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [switched_expm1]
  have e : 2 * (π / 2) = π := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e]

/-- Helper (no book label, l08:ex:switched): `e^{[a 1; -4 a]π/2} = -e^{aπ/2}I`. -/
theorem switched_expm2_half (a : ℝ) :
    expm !![a, 1; -4, a] (π / 2) = (-Real.exp (a * (π / 2))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [switched_expm2]
  have e : 2 * (π / 2) = π := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e]

/-- Helper (no book label, l08:ex:switched): the monodromy matrix is `e^{B₂π/4}e^{B₁π/4}`. -/
theorem switched_monodromy (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    monodromy (switchedCoeff B₁ B₂) (π / 2) = expm B₂ (π / 4) * expm B₁ (π / 4) := by
  have hpi := Real.pi_pos
  have hA := switchedCoeff_pwc B₁ B₂
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have h1 : stm (switchedCoeff B₁ B₂) (π / 4) 0 = expm B₁ (π / 4 - 0) :=
    switched_stm_eq_expm hA (b := π / 4) (by positivity)
      (fun s hs => switchedCoeff_first B₁ B₂ (m := 0) (by simpa using hs.1) (by simpa using hs.2))
      ⟨by positivity, le_rfl⟩
  have h2 : stm (switchedCoeff B₁ B₂) (π / 2) (π / 4) = expm B₂ (π / 2 - π / 4) :=
    switched_stm_eq_expm hA (b := π / 2) (by linarith)
      (fun s hs => switchedCoeff_second B₁ B₂ (m := 0) (by simpa using hs.1) (by simpa using hs.2))
      ⟨by linarith, le_rfl⟩
  have e : π / 2 - π / 4 = π / 4 := by ring
  rw [monodromy, ← stm_mul_stm hI hA (Set.mem_univ _) (Set.mem_univ (π / 4)) (Set.mem_univ _),
    h1, h2, e, sub_zero]

/-- Helper (no book label, l08:ex:switched): `Φ(π/4 + π/2, π/4) = e^{B₁π/4}e^{B₂π/4}`. -/
theorem switched_stm_shift (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    stm (switchedCoeff B₁ B₂) (π / 4 + π / 2) (π / 4) = expm B₁ (π / 4) * expm B₂ (π / 4) := by
  have hpi := Real.pi_pos
  have hA := switchedCoeff_pwc B₁ B₂
  have hI : (Set.univ : Set ℝ).OrdConnected := Set.ordConnected_univ
  have h1 : stm (switchedCoeff B₁ B₂) (π / 4 + π / 2) (π / 2) = expm B₁ (π / 4 + π / 2 - π / 2) :=
    switched_stm_eq_expm hA (b := π / 4 + π / 2) (by linarith)
      (fun s hs => switchedCoeff_first B₁ B₂ (m := 1) (by push_cast; linarith [hs.1])
        (by push_cast; linarith [hs.2]))
      ⟨by linarith, le_rfl⟩
  have h2 : stm (switchedCoeff B₁ B₂) (π / 2) (π / 4) = expm B₂ (π / 2 - π / 4) :=
    switched_stm_eq_expm hA (b := π / 2) (by linarith)
      (fun s hs => switchedCoeff_second B₁ B₂ (m := 0) (by simpa using hs.1) (by simpa using hs.2))
      ⟨by linarith, le_rfl⟩
  have e : π / 2 - π / 4 = π / 4 := by ring
  have e' : π / 4 + π / 2 - π / 2 = π / 4 := by ring
  rw [← stm_mul_stm hI hA (Set.mem_univ _) (Set.mem_univ (π / 2)) (Set.mem_univ _),
    h1, h2, e, e']

/-- Helper (no book label, l08:ex:switched): `e^{[a 1; -4 a]π/4}e^{[a 4; -1 a]π/4} = e^{aπ/2}
diag(-1/4, -4)`. -/
theorem switched_prod21 (a : ℝ) :
    expm !![a, 1; -4, a] (π / 4) * expm !![a, 4; -1, a] (π / 4) =
      Real.exp (a * (π / 2)) • !![-1 / 4, 0; 0, -4] := by
  rw [switched_expm1_quarter, switched_expm2_quarter]
  have e : Real.exp (a * (π / 2)) = Real.exp (a * (π / 4)) * Real.exp (a * (π / 4)) := by
    rw [← Real.exp_add]; ring_nf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e] <;> ring

/-- Helper (no book label, l08:ex:switched): `e^{[a 4; -1 a]π/4}e^{[a 1; -4 a]π/4} = e^{aπ/2}
diag(-4, -1/4)`. -/
theorem switched_prod12 (a : ℝ) :
    expm !![a, 4; -1, a] (π / 4) * expm !![a, 1; -4, a] (π / 4) =
      Real.exp (a * (π / 2)) • !![-4, 0; 0, -1 / 4] := by
  rw [switched_expm1_quarter, switched_expm2_quarter]
  have e : Real.exp (a * (π / 2)) = Real.exp (a * (π / 4)) * Real.exp (a * (π / 4)) := by
    rw [← Real.exp_add]; ring_nf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e] <;> ring

/-- Helper (no book label, l08:ex:switched): the spectrum from a factored `2 × 2` characteristic
polynomial. -/
theorem switched_spectrum_of_charpoly {B : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (h : B.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    spectrum ℂ B = {a, b} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h]
  simp [sub_eq_zero]

/-- Helper (no book label, l08:ex:switched): the spectrum of a real diagonal `2 × 2` matrix. -/
theorem switched_spectrum_diag (a b : ℝ) :
    spectrum ℂ (toℂ !![a, 0; 0, b]) = {(a : ℂ), (b : ℂ)} := by
  apply switched_spectrum_of_charpoly
  have hmap : (toℂ !![a, 0; 0, b]).charpoly = (!![a, 0; 0, b]).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map _ Complex.ofRealHom
  rw [hmap, charpoly_fin_two_eq_X_sub_C_mul_of_trace_det _ a b (by simp [Matrix.trace_fin_two])
    (by simp [Matrix.det_fin_two])]
  simp

/-- Helper (no book label, l08:ex:switched): trace `-1` and determinant `17/4` give `λ² + λ + 17/4`.
-/
theorem switched_focus_charpoly (B : Matrix (Fin 2) (Fin 2) ℝ) (htr : B.trace = -1)
    (hdet : B.det = 17 / 4) :
    (toℂ B).charpoly = (Polynomial.X - Polynomial.C (-1 / 2 + 2 * Complex.I)) *
      (Polynomial.X - Polynomial.C (-1 / 2 - 2 * Complex.I)) := by
  have h := toℂ_charpoly_fin_two_eq_of_trace_det B (-1 / 2) 2 (by rw [htr]; norm_num)
    (by rw [hdet]; norm_num)
  push_cast at h
  exact h

/-- Helper (no book label, l08:ex:switched): trace `-1`, determinant `17/4`: spectrum `-1/2 ± 2i`
and a stable focus. -/
theorem switched_focus_facts (B : Matrix (Fin 2) (Fin 2) ℝ) (htr : B.trace = -1)
    (hdet : B.det = 17 / 4) :
    B.charpoly = Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (17 / 4) ∧
    spectrum ℂ (toℂ B) = {-1 / 2 + 2 * Complex.I, -1 / 2 - 2 * Complex.I} ∧
    IsStableFocus B := by
  refine ⟨?_, switched_spectrum_of_charpoly (switched_focus_charpoly B htr hdet), ?_⟩
  · rw [Matrix.charpoly_fin_two, htr, hdet, Polynomial.C_neg, Polynomial.C_1]
    ring
  · refine ⟨-1 / 2, 2, two_ne_zero, ?_, by norm_num⟩
    have h := switched_focus_charpoly B htr hdet
    push_cast
    exact h

/-- Helper (no book label, l08:ex:switched): `0.45590 < e^{-π/4} < 0.45597`. -/
theorem switched_exp_quarter_bounds :
    0.45590 < Real.exp (-π / 4) ∧ Real.exp (-π / 4) < 0.45597 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  constructor
  · have hb := Real.exp_bound (x := -0.78539825) (by norm_num [abs_of_neg]) (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at hb
    have : Real.exp (-0.78539825) < Real.exp (-π / 4) := Real.exp_lt_exp.2 (by linarith)
    rw [abs_le] at hb
    linarith [hb.1]
  · have hb := Real.exp_bound (x := -0.785398) (by norm_num [abs_of_neg]) (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at hb
    have : Real.exp (-π / 4) < Real.exp (-0.785398) := Real.exp_lt_exp.2 (by linarith)
    rw [abs_le] at hb
    linarith [hb.2]

/-- Helper (no book label, l08:ex:switched): `|4 log 2/π - 0.883| < 0.0005`. -/
theorem switched_log_bound : |4 * Real.log 2 / π - 0.883| < 0.0005 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hpi := Real.pi_pos
  rw [abs_lt]
  constructor
  · have : 0.8825 < 4 * Real.log 2 / π := by rw [lt_div_iff₀ hpi]; nlinarith
    linarith
  · have : 4 * Real.log 2 / π < 0.8835 := by rw [div_lt_iff₀ hpi]; nlinarith
    linarith

/-- Helper (no book label, l08:ex:switched): `4e^{-επ/2} = 1 ↔ ε = 4 log 2/π`. -/
theorem switched_eps_iff (ε : ℝ) : 4 * Real.exp (-ε * π / 2) = 1 ↔ ε = 4 * Real.log 2 / π := by
  have hpi := Real.pi_pos
  have h4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
  constructor
  · intro h
    have h' : Real.exp (-ε * π / 2) = Real.exp (-(2 * Real.log 2)) := by rw [h4]; linarith
    have := Real.exp_injective h'
    field_simp
    linarith
  · intro h
    have e : -ε * π / 2 = -(2 * Real.log 2) := by rw [h]; field_simp; ring
    rw [e, h4]; norm_num

-- the unused binder `s` is in the approved statement

end SwitchedHelpers

section VinogradHelpers

open scoped Real

/-- Helper (no book label, l08:ex:vinograd): if `tr M = -1/2` and `det M = 1/2`, every entry of
`e^{Ms}x₀` is `O(e^{-s/4})` for `s ≥ 0` (`e^{Ms} = e^{-s/4}(cos ωs I + (sin ωs/ω)(M + I/4))`,
`ω = √7/4`). -/
theorem expm_mulVec_decay_of_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : M.trace = -1 / 2) (hdet : M.det = 1 / 2) (x₀ : Fin 2 → ℝ) (i : Fin 2) :
    ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s → |(expm M s *ᵥ x₀) i| ≤ c * Real.exp (-s / 4) := by
  set ω : ℝ := Real.sqrt 7 / 4 with hωdef
  have hω : 0 < ω := by positivity
  have hω2 : ω ^ 2 = 7 / 16 := by
    rw [hωdef, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two] at hdet
  set B : Matrix (Fin 2) (Fin 2) ℝ := M + (1 / 4 : ℝ) • 1 with hB
  set w : Fin 2 → ℝ := B *ᵥ x₀ with hw
  set f : ℝ → Fin 2 → ℝ := fun s =>
    Real.exp (-s / 4) • (Real.cos (ω * s) • x₀ + (Real.sin (ω * s) / ω) • w) with hf
  have hw0 : w 0 = (M 0 0 + 1 / 4) * x₀ 0 + M 0 1 * x₀ 1 := by
    simp [w, B]
  have hw1 : w 1 = M 1 0 * x₀ 0 + (M 1 1 + 1 / 4) * x₀ 1 := by
    simp [w, B]
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (-s / 4)) (Real.exp (-s / 4) * (-1 / 4)) s :=
    fun s => by simpa using ((hasDerivAt_id s).neg.div_const 4).exp
  have hC : ∀ s, HasDerivAt (fun s => Real.cos (ω * s))
      (-(7 / 16) * (Real.sin (ω * s) / ω)) s := fun s => by
    have h := ((hasDerivAt_id s).const_mul ω).cos
    simp only [id, mul_one] at h
    refine h.congr_deriv ?_
    rw [← hω2]
    field_simp
  have hS : ∀ s, HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (ω * s)) s := fun s => by
    have h := (((hasDerivAt_id s).const_mul ω).sin).div_const ω
    simp only [id, mul_one] at h
    refine h.congr_deriv ?_
    field_simp
  have hder : ∀ s, HasDerivAt f (M *ᵥ f s) s := by
    intro s
    refine hasDerivAt_pi.2 fun k => ?_
    have h := (hE s).mul (((hC s).mul_const (x₀ k)).add ((hS s).mul_const (w k)))
    refine h.congr_deriv ?_
    simp only [f, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hw0, hw1]
      linear_combination Real.exp (-s / 4) * (Real.sin (ω * s) / ω) *
        ((-x₀ 0 * M 0 0 - M 0 1 * x₀ 1) * htr + x₀ 0 * hdet)
    · simp only [Fin.mk_one, Fin.isValue]
      rw [hw0, hw1]
      linear_combination Real.exp (-s / 4) * (Real.sin (ω * s) / ω) *
        ((-M 1 0 * x₀ 0 - M 1 1 * x₀ 1) * htr + x₀ 1 * hdet)
  have h0 : f 0 = x₀ := by simp [f]
  have hsol := (LinearSystems.zero_input M x₀).2.2 f hder h0
  refine ⟨|x₀ i| + |w i| / ω, fun s _ => ?_⟩
  rw [← hsol s]
  have hG : |Real.sin (ω * s) / ω| ≤ 1 / ω := by
    rw [abs_div, abs_of_pos hω]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hω.le
  have hC1 := Real.abs_cos_le_one (ω * s)
  have hb : |Real.cos (ω * s) * x₀ i + Real.sin (ω * s) / ω * w i| ≤ |x₀ i| + |w i| / ω := by
    calc _ ≤ |Real.cos (ω * s)| * |x₀ i| + |Real.sin (ω * s) / ω| * |w i| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * |x₀ i| + 1 / ω * |w i| := by gcongr
      _ = |x₀ i| + |w i| / ω := by ring
  simp only [f, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

/-- Helper (no book label, l08:ex:vinograd): a solution with a derivative at every time solves on
`ℝ`. -/
theorem isLTVSolutionOn_univ_of_hasDerivAt {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} (h : ∀ t, HasDerivAt x (A t *ᵥ x t) t) :
    IsLTVSolutionOn Set.univ A x :=
  ⟨(continuous_iff_continuousAt.2 fun t => (h t).continuousAt).continuousOn, ∅,
    fun _ _ => by simp, fun t _ _ => (h t).hasDerivWithinAt⟩

/-- Helper (no book label, l08:ex:vinograd): the spectrum of a complex matrix with
`χ = (X - a)(X - b)` is `{a, b}`. -/
theorem spectrum_eq_pair_of_charpoly {M : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (h : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    spectrum ℂ M = {a, b} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h]
  simp [sub_eq_zero]

/-- Helper (no book label, l08:ex:vinograd): trace and determinant of the Vinograd matrix. -/
theorem vinograd_trace_det (t : ℝ) :
    (!![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2] :
        Matrix (Fin 2) (Fin 2) ℝ).trace = -1 / 2 ∧
    (!![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 1 / 2 := by
  rw [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  constructor
  · linear_combination (3 / 2 : ℝ) * Real.sin_sq_add_cos_sq t
  · linear_combination (-3 / 2 : ℝ) * Real.sin_sq_add_cos_sq t

set_option linter.flexible false in
/-- Helper (no book label, l08:ex:vinograd): the Vinograd matrix is continuous in `t`. -/
theorem vinograd_continuous :
    Continuous (fun t : ℝ => (!![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2] :
        Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- Helper (no book label, l08:ex:vinograd): the growing Vinograd solution
`e^{t/2}(cos t, -sin t)`. -/
theorem vinograd_hasDerivAt_xg (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t / 2) • ![Real.cos t, -Real.sin t])
      ((!![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2] :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Real.exp (t / 2) • ![Real.cos t, -Real.sin t])) t := by
  have hE : HasDerivAt (fun t => Real.exp (t / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
    simpa using ((hasDerivAt_id t).div_const 2).exp
  have h := hE.smul (hasDerivAt_vecCons_fin_two (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg)
  refine h.congr_deriv ?_
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-3 / 2 : ℝ) * Real.exp (t / 2) * Real.cos t * Real.sin_sq_add_cos_sq t
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (3 / 2 : ℝ) * Real.exp (t / 2) * Real.sin t * Real.sin_sq_add_cos_sq t

/-- Helper (no book label, l08:ex:vinograd): the decaying Vinograd solution
`e^{-t}(sin t, cos t)`. -/
theorem vinograd_hasDerivAt_xd (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t) • ![Real.sin t, Real.cos t])
      ((!![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2] :
        Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (Real.exp (-t) • ![Real.sin t, Real.cos t])) t := by
  have hE : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * (-1)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  have h := hE.smul (hasDerivAt_vecCons_fin_two (Real.hasDerivAt_sin t) (Real.hasDerivAt_cos t))
  refine h.congr_deriv ?_
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Helper (no book label, l08:ex:vinograd): `Φ(t, 0) = X(t)` for the Vinograd system. -/
theorem stm_vinograd (t : ℝ) :
    stm (fun t => !![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2]) t 0 =
      !![Real.exp (t / 2) * Real.cos t, Real.exp (-t) * Real.sin t;
        -(Real.exp (t / 2) * Real.sin t), Real.exp (-t) * Real.cos t] := by
  have hY : IsLTVMatSolutionOn Set.univ
      (fun t => !![-1 + 3 / 2 * Real.cos t ^ 2, 1 - 3 / 2 * Real.sin t * Real.cos t;
        -1 - 3 / 2 * Real.sin t * Real.cos t, -1 + 3 / 2 * Real.sin t ^ 2])
      (fun t => !![Real.exp (t / 2) * Real.cos t, Real.exp (-t) * Real.sin t;
        -(Real.exp (t / 2) * Real.sin t), Real.exp (-t) * Real.cos t]) := by
    intro j
    fin_cases j
    · have e : (fun t i => (!![Real.exp (t / 2) * Real.cos t, Real.exp (-t) * Real.sin t;
          -(Real.exp (t / 2) * Real.sin t), Real.exp (-t) * Real.cos t] :
          Matrix (Fin 2) (Fin 2) ℝ) i 0) =
          fun t : ℝ => Real.exp (t / 2) • ![Real.cos t, -Real.sin t] := by
        funext t i; fin_cases i <;> simp
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact isLTVSolutionOn_univ_of_hasDerivAt vinograd_hasDerivAt_xg
    · have e : (fun t i => (!![Real.exp (t / 2) * Real.cos t, Real.exp (-t) * Real.sin t;
          -(Real.exp (t / 2) * Real.sin t), Real.exp (-t) * Real.cos t] :
          Matrix (Fin 2) (Fin 2) ℝ) i 1) =
          fun t : ℝ => Real.exp (-t) • ![Real.sin t, Real.cos t] := by
        funext t i; fin_cases i <;> simp
      simp only [Fin.mk_one, Fin.isValue]
      rw [e]
      exact isLTVSolutionOn_univ_of_hasDerivAt vinograd_hasDerivAt_xd
  have h := ltvMatSolution_eq_stm_mul Set.ordConnected_univ
    (isPiecewiseContinuousOn_of_continuousOn vinograd_continuous.continuousOn)
    (Set.mem_univ 0) hY (Set.mem_univ t)
  have h0 : (!![Real.exp (0 / 2) * Real.cos 0, Real.exp (-0) * Real.sin 0;
      -(Real.exp (0 / 2) * Real.sin 0), Real.exp (-0) * Real.cos 0] :
      Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h0, Matrix.mul_one] at h
  exact h.symm

/-- Helper (no book label, l08:ex:vinogradmonodromy): `4.81 < e^{π/2} < 4.811`. -/
theorem exp_pi_div_two_bounds : 4.81 < Real.exp (π / 2) ∧ Real.exp (π / 2) < 4.811 := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have aux : ∀ c : ℝ, |c| ≤ 1 →
      |Real.exp c - ∑ m ∈ Finset.range 10, c ^ m / m.factorial| ≤
        |c| ^ 10 * (11 / (3628800 * 10)) := by
    intro c hc
    have := Real.exp_bound hc (n := 10) (by norm_num)
    norm_num [Nat.factorial] at this ⊢
    exact this
  have lo : Real.exp ((3.141592 : ℝ) / 2 - 1) < Real.exp (π / 2 - 1) :=
    Real.exp_lt_exp.2 (by linarith)
  have hi : Real.exp (π / 2 - 1) < Real.exp ((3.141593 : ℝ) / 2 - 1) :=
    Real.exp_lt_exp.2 (by linarith)
  have b1 := aux ((3.141592 : ℝ) / 2 - 1) (by rw [abs_le]; constructor <;> norm_num)
  have b2 := aux ((3.141593 : ℝ) / 2 - 1) (by rw [abs_le]; constructor <;> norm_num)
  norm_num [Finset.sum_range_succ, abs_le] at b1 b2
  have e : Real.exp (π / 2) = Real.exp 1 * Real.exp (π / 2 - 1) := by
    rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos (π / 2 - 1)
  rw [e]
  constructor <;> nlinarith [b1.1, b1.2, b2.1, b2.2]

end VinogradHelpers

end LinearSystems

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp

/-!
# Complexification, spectrum, Hurwitz matrices, exponential decay

Eigenvalues of real matrices taken over ℂ, Hurwitz and Schur matrices, and exponential decay of
e^{At}.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch13.lean`, `Ch14.lean`, `Ch15.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Complexification of a real matrix. -/
def toℂ {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) : Matrix (Fin k) (Fin l) ℂ :=
  M.map fun x => (x : ℂ)

/-- `A` is Hurwitz: every eigenvalue has negative real part. -/
def IsHurwitz (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (toℂ A), μ.re < 0

/-- Helper: `f` decays exponentially on `[0, ∞)`. -/
def ExpDecay (f : ℝ → ℝ) : Prop :=
  ∃ C β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → f t ≤ C * Real.exp (-β * t)

/-- Helper. -/
lemma toℂ_mul {k l p : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (N : Matrix (Fin l) (Fin p) ℝ) :
    toℂ (M * N) = toℂ M * toℂ N :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- Helper. -/
lemma toℂ_pow (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : toℂ (A ^ k) = toℂ A ^ k := by
  induction k with
  | zero => ext i j; simp [toℂ, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, toℂ_mul, ih, pow_succ]

/-- Helper. -/
lemma ofReal_vecMul_toℂ {k l : ℕ} (x : Fin k → ℝ) (M : Matrix (Fin k) (Fin l) ℝ) :
    (fun i => (x i : ℂ)) ᵥ* toℂ M = fun j => ((x ᵥ* M) j : ℂ) := by
  ext j; simp [vecMul, dotProduct, toℂ]

/-- Helper. -/
lemma re_vecMul_toℂ {k l : ℕ} (η : Fin k → ℂ) (M : Matrix (Fin k) (Fin l) ℝ) :
    (fun j => ((η ᵥ* toℂ M) j).re) = (fun i => (η i).re) ᵥ* M := by
  ext j; simp [vecMul, dotProduct, toℂ, Complex.re_sum]

/-- Helper. -/
lemma im_vecMul_toℂ {k l : ℕ} (η : Fin k → ℂ) (M : Matrix (Fin k) (Fin l) ℝ) :
    (fun j => ((η ᵥ* toℂ M) j).im) = (fun i => (η i).im) ᵥ* M := by
  ext j; simp [vecMul, dotProduct, toℂ, Complex.im_sum]

/-- Helper: `ηᵀM = μηᵀ` implies `ηᵀM^k = μ^kηᵀ`. -/
lemma vecMul_pow_of_eigen {M : Matrix (Fin n) (Fin n) ℂ} {η : Fin n → ℂ} {μ : ℂ}
    (h : η ᵥ* M = μ • η) (k : ℕ) : η ᵥ* M ^ k = μ ^ k • η := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, h, smul_smul, pow_succ]

/-- Helper: a left eigenvalue is in the spectrum. -/
lemma mem_spectrum_of_left_eigvec {M : Matrix (Fin n) (Fin n) ℂ} {η : Fin n → ℂ} {μ : ℂ}
    (hη : η ≠ 0) (h : η ᵥ* M = μ • η) : μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hη
  have h0 : η ᵥ* (u : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    rw [hu, Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, h, sub_self]
  calc η = η ᵥ* ((u : Matrix (Fin n) (Fin n) ℂ) * ↑u⁻¹) := by rw [Units.mul_inv, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, h0, zero_vecMul]

/-- Helper (expDecay_mono). -/
lemma expDecay_mono {f g : ℝ → ℝ} (hf : ExpDecay f) (h : ∀ t, 0 ≤ t → g t ≤ f t) :
    ExpDecay g := by
  obtain ⟨C, β, hβ, hf⟩ := hf
  exact ⟨C, β, hβ, fun t ht => (h t ht).trans (hf t ht)⟩

/-- Helper (expDecay_zero). -/
lemma expDecay_zero : ExpDecay (fun _ => 0) := ⟨0, 1, one_pos, fun t _ => by simp⟩

/-- Helper (expDecay_add). -/
lemma expDecay_add {f g : ℝ → ℝ} (hf : ExpDecay f) (hg : ExpDecay g) :
    ExpDecay (fun t => f t + g t) := by
  obtain ⟨C₁, β₁, h₁, hf⟩ := hf
  obtain ⟨C₂, β₂, h₂, hg⟩ := hg
  refine ⟨max C₁ 0 + max C₂ 0, min β₁ β₂, lt_min h₁ h₂, fun t ht => ?_⟩
  have e1 : Real.exp (-β₁ * t) ≤ Real.exp (-min β₁ β₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left β₁ β₂])
  have e2 : Real.exp (-β₂ * t) ≤ Real.exp (-min β₁ β₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right β₁ β₂])
  have p1 : C₁ * Real.exp (-β₁ * t) ≤ max C₁ 0 * Real.exp (-min β₁ β₂ * t) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left e1 (le_max_right _ _))
  have p2 : C₂ * Real.exp (-β₂ * t) ≤ max C₂ 0 * Real.exp (-min β₁ β₂ * t) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left e2 (le_max_right _ _))
  linarith [hf t ht, hg t ht]

/-- Helper (expDecay_sum). -/
lemma expDecay_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, ExpDecay (f i)) :
    ExpDecay (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expDecay_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact expDecay_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Helper (toℂ_expm). -/
lemma toℂ_expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    toℂ (expm A t) = NormedSpace.exp ((t : ℂ) • toℂ A) := by
  have hf : Continuous (Complex.ofRealHom.mapMatrix :
      Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) :=
    continuous_id.matrix_map Complex.continuous_ofReal
  have := NormedSpace.map_exp (Complex.ofRealHom.mapMatrix :
      Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ) hf (t • A)
  have h2 : (Complex.ofRealHom.mapMatrix : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ)
      (t • A) = (t : ℂ) • toℂ A := by
    ext i j; simp [toℂ]
  rw [h2] at this
  exact this

/-- Helper: Decay along a generalized eigenvector with eigenvalue in the open left half plane. -/
lemma expDecay_genEigen (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (hμ : μ.re < 0) (k : ℕ)
    (v : Fin n → ℂ) (hv : (M - μ • 1) ^ k *ᵥ v = 0) :
    ExpDecay (fun t => ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖) := by
  set N := M - μ • (1 : Matrix (Fin n) (Fin n) ℂ) with hN
  set β := -μ.re / 2 with hβ
  have hβpos : 0 < β := by rw [hβ]; linarith
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ v
      map_add' := fun X Y => add_mulVec X Y v
      map_smul' := fun c X => smul_mulVec c X v }
  -- the exponential series of `tN` applied to `v` is a finite sum
  have hfin : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • N) *ᵥ v =
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v) := by
    intro t
    have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N))
    have hz : ∀ i ∉ Finset.range k,
        L (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) = 0 := by
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      change (((k + j).factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ (k + j)) *ᵥ v = 0
      rw [smul_pow, smul_smul, smul_mulVec, pow_add, add_comm k j, pow_add, ← mulVec_mulVec, hv,
        mulVec_zero, smul_zero]
    have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
    change L _ = _
    erw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) *ᵥ v = _
    rw [smul_pow, smul_smul, smul_mulVec]
  have hsplit : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • M) =
      Complex.exp ((t : ℂ) * μ) • NormedSpace.exp ((t : ℂ) • N) := by
    intro t
    have h1 : (t : ℂ) • M = ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N := by
      rw [hN, smul_sub, mul_smul]; abel
    have hc : Commute (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ((t : ℂ) • N) :=
      ((Commute.one_left N).smul_left _).smul_right _
    have he : NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        Complex.exp ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
        Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.algebraMap_exp_comm _).symm
    calc NormedSpace.exp ((t : ℂ) • M)
        = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N) := by
          rw [h1]
      _ = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            NormedSpace.exp ((t : ℂ) • N) := NormedSpace.exp_add_of_commute hc
      _ = _ := by erw [he]; rw [smul_mul_assoc, one_mul]
  refine ⟨∑ i ∈ Finset.range k, ‖N ^ i *ᵥ v‖ / β ^ i, β, hβpos, fun t ht => ?_⟩
  dsimp only
  rw [hsplit, smul_mulVec, hfin, norm_smul, Complex.norm_exp]
  have hre : ((t : ℂ) * μ).re = t * μ.re := by simp
  rw [hre]
  have hterm : ∀ i ∈ Finset.range k,
      ‖((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v)‖ ≤
        Real.exp (β * t) * (‖N ^ i *ᵥ v‖ / β ^ i) := by
    intro i _
    rw [norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ht]
    have hfac := Real.pow_div_factorial_le_exp _ (mul_nonneg hβpos.le ht) i
    have hpos : 0 < β ^ i := pow_pos hβpos i
    have : (i.factorial : ℝ)⁻¹ * t ^ i = (β * t) ^ i / i.factorial / β ^ i := by
      rw [mul_pow]; field_simp
    rw [this]
    calc (β * t) ^ i / i.factorial / β ^ i * ‖N ^ i *ᵥ v‖
        ≤ Real.exp (β * t) / β ^ i * ‖N ^ i *ᵥ v‖ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac hpos.le) (norm_nonneg _)
      _ = _ := by ring
  calc Real.exp (t * μ.re) * ‖∑ i ∈ Finset.range k,
        ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v)‖
      ≤ Real.exp (t * μ.re) * ∑ i ∈ Finset.range k, Real.exp (β * t) * (‖N ^ i *ᵥ v‖ / β ^ i) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
          (Real.exp_pos _).le
    _ = (∑ i ∈ Finset.range k, ‖N ^ i *ᵥ v‖ / β ^ i) * Real.exp (-β * t) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← Real.exp_add, mul_comm]
        congr 2
        rw [hβ]; ring

/-- Helper (pow_sub_smul_apply). -/
lemma pow_sub_smul_apply (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ) (w : Fin n → ℂ) :
    ((M.mulVecLin - μ • (1 : Module.End ℂ (Fin n → ℂ))) ^ k) w = (M - μ • 1) ^ k *ᵥ w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, ← mulVec_mulVec]
    simp [sub_mulVec, smul_mulVec]

/-- Helper (no book label, l10:lem:growth): along a generalized eigenvector,
`(M - μI)^k v = 0`, the exponential is a finite sum,
`e^{tM}v = e^{tμ} ∑_{i<k} tⁱ/i! (M - μI)ⁱ v`. -/
lemma exp_smul_mulVec_of_pow_mulVec_eq_zero (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (k : ℕ)
    (v : Fin n → ℂ) (hv : (M - μ • 1) ^ k *ᵥ v = 0) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • M) *ᵥ v = Complex.exp ((t : ℂ) * μ) •
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • ((M - μ • 1) ^ i *ᵥ v) := by
  set N := M - μ • (1 : Matrix (Fin n) (Fin n) ℂ) with hN
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ v
      map_add' := fun X Y => add_mulVec X Y v
      map_smul' := fun c X => smul_mulVec c X v }
  have hfin : NormedSpace.exp ((t : ℂ) • N) *ᵥ v =
      ∑ i ∈ Finset.range k, ((i.factorial : ℂ)⁻¹ * (t : ℂ) ^ i) • (N ^ i *ᵥ v) := by
    have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N))
    have hz : ∀ i ∉ Finset.range k,
        L (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) = 0 := by
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
      change (((k + j).factorial : ℂ)⁻¹ • ((t : ℂ) • N) ^ (k + j)) *ᵥ v = 0
      rw [smul_pow, smul_smul, smul_mulVec, pow_add, add_comm k j, pow_add, ← mulVec_mulVec, hv,
        mulVec_zero, smul_zero]
    have := hs.unique (hasSum_sum_of_ne_finset_zero hz)
    change L _ = _
    erw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (((i.factorial : ℂ)⁻¹) • ((t : ℂ) • N) ^ i) *ᵥ v = _
    rw [smul_pow, smul_smul, smul_mulVec]
  have h1 : (t : ℂ) • M = ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N := by
    rw [hN, smul_sub, mul_smul]; abel
  have hc : Commute (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ((t : ℂ) • N) :=
    ((Commute.one_left N).smul_left _).smul_right _
  have he : NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      Complex.exp ((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one,
      Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.algebraMap_exp_comm _).symm
  have hsplit : NormedSpace.exp ((t : ℂ) • M) =
      Complex.exp ((t : ℂ) * μ) • NormedSpace.exp ((t : ℂ) • N) :=
    calc NormedSpace.exp ((t : ℂ) • M)
        = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • N) := by
          rw [h1]
      _ = NormedSpace.exp (((t : ℂ) * μ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            NormedSpace.exp ((t : ℂ) • N) := NormedSpace.exp_add_of_commute hc
      _ = _ := by erw [he]; rw [smul_mul_assoc, one_mul]
  rw [hsplit, smul_mulVec, hfin]

/-- Helper: For Hurwitz `A`, `‖e^{At} v‖` decays exponentially for every complex vector `v`. -/
lemma expDecay_complex (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (v : Fin n → ℂ) :
    ExpDecay (fun t => ‖NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ v‖) := by
  set M := toℂ A
  have htop := Module.End.iSup_maxGenEigenspace_eq_top M.mulVecLin
  have hv : v ∈ ⨆ μ, Module.End.maxGenEigenspace M.mulVecLin μ := by rw [htop]; trivial
  refine Submodule.iSup_induction _
    (motive := fun v => ExpDecay (fun t => ‖NormedSpace.exp ((t : ℂ) • M) *ᵥ v‖)) hv ?_ ?_ ?_
  · intro μ w hw
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ μ w).mp hw
    rw [pow_sub_smul_apply] at hk
    by_cases hw0 : w = 0
    · simpa [hw0] using expDecay_zero
    have hspec : μ ∈ spectrum ℂ M := by
      by_contra hμ
      rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
      have hu : IsUnit ((M - μ • 1) ^ k) := by
        have : M - μ • 1 = -(μ • 1 - M) := by abel
        rw [this]; exact hμ.neg.pow k
      obtain ⟨u, hu⟩ := hu
      apply hw0
      calc w = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) ℂ) *ᵥ w := by rw [Units.inv_mul, one_mulVec]
        _ = 0 := by rw [← mulVec_mulVec, hu, hk, mulVec_zero]
    exact expDecay_genEigen M μ (hA μ hspec) k w hk
  · simpa using expDecay_zero
  · intro x y hx hy
    refine expDecay_mono (expDecay_add hx hy) fun t _ => ?_
    rw [mulVec_add]
    exact norm_add_le _ _

/-- Helper (expm_entry_decay). -/
lemma expm_entry_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (i j : Fin n) :
    ExpDecay (fun t => |expm A t i j|) := by
  refine expDecay_mono (expDecay_complex A hA (Pi.single j 1)) fun t _ => ?_
  have : |expm A t i j| = ‖(NormedSpace.exp ((t : ℂ) • toℂ A) *ᵥ Pi.single j 1) i‖ := by
    rw [← toℂ_expm]
    simp [toℂ, mulVec, dotProduct, Pi.single_apply]
  rw [this]
  exact norm_le_pi_norm _ i

/-- Helper: For Hurwitz `A`, the entries of `e^{At}` decay exponentially, uniformly. -/
lemma expm_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃ C β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j, |expm A t i j| ≤ C * Real.exp (-β * t) := by
  obtain ⟨C, β, hβ, h⟩ := expDecay_sum (Finset.univ ×ˢ Finset.univ)
    (f := fun p t => |expm A t p.1 p.2|) fun p _ => expm_entry_decay A hA p.1 p.2
  refine ⟨C, β, hβ, fun t ht i j => le_trans ?_ (h t ht)⟩
  exact Finset.single_le_sum (f := fun p : Fin n × Fin n => |expm A t p.1 p.2|)
    (fun p _ => abs_nonneg _)
    (by simp : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)))

/-- Helper: Entries of `e^{At} Y e^{Aᵀt}` decay exponentially when `A` is Hurwitz. -/
lemma conj_decay (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K β : ℝ, 0 < β ∧ ∀ t, 0 ≤ t → ∀ i j,
      |(expm A t * Y * (expm A t)ᵀ) i j| ≤ K * Real.exp (-β * t) := by
  obtain ⟨C, β, hβ, hE⟩ := expm_decay A hA
  set cY := ∑ p : Fin n × Fin n, |Y p.1 p.2|
  have hY : ∀ i j, |Y i j| ≤ cY := fun i j =>
    Finset.single_le_sum (f := fun p : Fin n × Fin n => |Y p.1 p.2|) (fun p _ => abs_nonneg _)
      (Finset.mem_univ (i, j))
  refine ⟨n * (n * (C * cY) * C), 2 * β, by linarith, fun t ht i j => ?_⟩
  have h1 := abs_mul_apply_le (expm A t) Y (hE t ht) hY
  have h2 := abs_mul_apply_le (expm A t * Y) (expm A t)ᵀ h1 (fun i j => hE t ht j i) i j
  calc _ ≤ _ := h2
    _ = n * (n * (C * cY) * C) * (Real.exp (-β * t) * Real.exp (-β * t)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- Helper (no book label): `toℂ (Mᵀ) = (toℂ M)ᵀ`. -/
lemma toℂ_transpose {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) : toℂ Mᵀ = (toℂ M)ᵀ := by
  ext i j
  rfl

/-- Helper (no book label): `σ(Aᵀ) = σ(A)` (over `ℂ`). -/
lemma spectrum_toℂ_transpose (A : Matrix (Fin n) (Fin n) ℝ) :
    spectrum ℂ (toℂ Aᵀ) = spectrum ℂ (toℂ A) := by
  ext μ
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, toℂ_transpose]
  rw [show algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - (toℂ A)ᵀ =
      (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - toℂ A)ᵀ by
    rw [transpose_sub, algebraMap_eq_diagonal, diagonal_transpose], det_transpose]

/-- Helper (no book label, l14:thm:pbhrank): `rank [sI - A; C] = rank [sI - Aᵀ, Cᵀ]`. -/
lemma rank_fromRows_eq (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (s : ℂ) :
    (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank =
      (fromCols (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ Aᵀ) (toℂ Cᵀ)).rank := by
  rw [← rank_transpose, transpose_fromRows', transpose_sub, transpose_smul, transpose_one,
    toℂ_transpose, toℂ_transpose]

/-- Helper (no book label): `A` is Hurwitz iff `Aᵀ` is. -/
lemma isHurwitz_transpose (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsHurwitz A) : IsHurwitz Aᵀ := by
  unfold IsHurwitz
  rw [spectrum_toℂ_transpose]
  exact hA

/-- Helper (no book label, l15:cor:ctrbmodes): `s ∈ σ(M)` iff `rank (sI - M) < r`. -/
lemma mem_spectrum_iff_rank_lt {K : Type*} [Field K] {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (s : K) : s ∈ spectrum K M ↔ (s • (1 : Matrix (Fin r) (Fin r) K) - M).rank < r := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← rank_eq_card_iff_isUnit]
  have := (s • (1 : Matrix (Fin r) (Fin r) K) - M).rank_le_card_width
  rw [Fintype.card_fin] at this
  omega

/-- Helper (no book label, l15:cor:ctrbmodes): `toℂ 1 = 1`. -/
lemma toℂ_one : toℂ (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  simp [toℂ, Matrix.one_apply]
  split_ifs <;> simp

/-- Helper (no book label, l15:def:stabilizable): `toℂ 1 = 1`. -/
lemma toℂ_one' : toℂ (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [toℂ, Matrix.one_apply, h]

/-- Helper (no book label, l15:def:stabilizable): conjugation by an invertible real matrix keeps
the complex spectrum. -/
lemma spectrum_toℂ_conj (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    spectrum ℂ (toℂ (P⁻¹ * A * P)) = spectrum ℂ (toℂ A) := by
  have h1 : toℂ P⁻¹ * toℂ P = 1 := by
    rw [← toℂ_mul, Matrix.nonsing_inv_mul _ hP, toℂ_one']
  have h2 : toℂ P * toℂ P⁻¹ = 1 := by
    rw [← toℂ_mul, Matrix.mul_nonsing_inv _ hP, toℂ_one']
  let u : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨toℂ P, toℂ P⁻¹, h2, h1⟩
  have hu : toℂ (P⁻¹ * A * P) = 
      (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) * toℂ A * (↑u : Matrix (Fin n) (Fin n) ℂ) := by
    rw [toℂ_mul, toℂ_mul]
    rfl
  rw [hu, spectrum.units_conjugate']

/-- Dictionary entry `IsInvariant` (book l04:def:invariant; module `Foundations/Spectrum`): the
subspace `M` is `L`-invariant, `x ∈ M → L x ∈ M`. For a matrix, `IsInvariant A.mulVecLin M`. -/
def IsInvariant {K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X] (L : X →ₗ[K] X)
    (M : Submodule K X) : Prop :=
  ∀ x ∈ M, L x ∈ M

/-- Dictionary entry `algMult` (book l04:def:mult; module `Foundations/Spectrum`): the algebraic
multiplicity of `μ`, its multiplicity as a root of the characteristic polynomial `χ_A`. -/
noncomputable def algMult {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) : ℕ :=
  A.charpoly.rootMultiplicity μ

/-- Dictionary entry `geoMult` (book l04:def:mult; module `Foundations/Spectrum`): the geometric
multiplicity of `μ`, `dim 𝒩(A - μI)`. -/
noncomputable def geoMult {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) : ℕ :=
  Module.finrank K (LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin)

/-- Dictionary entry `IsDiagonalizable` (book §4.2 prose after l04:thm:diag; module
`Foundations/Spectrum`): `A = MΛM⁻¹` for some invertible `M` and diagonal `Λ`. -/
def IsDiagonalizable {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ (M : Matrix (Fin n) (Fin n) K) (d : Fin n → K), IsUnit M.det ∧ A = M * diagonal d * M⁻¹

/-- `l04:def:invariant` A subspace `M` is `𝒜`-invariant if `x ∈ M ⇒ 𝒜(x) ∈ M`; Mathlib's form
is `M ≤ M.comap 𝒜`.
DECISION: scalars in any semiring `K` (the chapter uses `ℝ` and `ℂ`); for a matrix `A`,
"`A`-invariant" is `IsInvariant A.mulVecLin M`. -/
theorem isInvariant_iff {K X : Type*} [Semiring K] [AddCommMonoid X] [Module K X]
    (L : X →ₗ[K] X) (M : Submodule K X) :
    (IsInvariant L M ↔ ∀ x, x ∈ M → L x ∈ M) ∧ (IsInvariant L M ↔ M ≤ M.comap L) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Helper (no book label, l04:thm:blocktri): if linearly independent `bᵢ` (`i` with `P i`) lie in
`W` and their number is `dim W`, they span `W`. -/
theorem span_image_eq_of_finrank_eq {K X ι : Type*} [Field K] [AddCommGroup X] [Module K X] [Fintype
    ι]
    (b : ι → X) (hb : LinearIndependent K b) (P : ι → Prop) [DecidablePred P]
    (W : Submodule K X) [FiniteDimensional K W] (hS : ∀ i, P i → b i ∈ W)
    (hW : Module.finrank K W = (Finset.univ.filter P).card) :
    Submodule.span K (b '' {i | P i}) = W := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact hS i hi
  · rw [hW, Set.image_eq_range]
    exact (finrank_span_eq_card (hb.comp (Subtype.val : {i | P i} → ι)
      Subtype.val_injective)).trans (by simp [Fintype.card_subtype])

/-- Helper (no book label, l04:thm:blocktri): for linearly independent `bᵢ`, if `∑ cᵢ bᵢ` lies in
the span of the `bᵢ` with `i ∈ S`, then `cᵢ = 0` for `i ∉ S`. -/
theorem coeff_eq_zero_of_sum_mem_span_image {K X ι : Type*} [Field K] [AddCommGroup X] [Module K X]
    [Fintype ι] (b : ι → X) (hb : LinearIndependent K b) (S : Set ι) (c : ι → K)
    (hc : ∑ i, c i • b i ∈ Submodule.span K (b '' S)) (i : ι) (hi : i ∉ S) : c i = 0 := by
  obtain ⟨l, hl, hlv⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i => zero_smul K (b i))]
    at hlv
  have h0 : ∑ j, (c j - l j) • b j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hlv, sub_self]
  have := Fintype.linearIndependent_iff.mp hb (fun j => c j - l j) h0 i
  rw [(Finsupp.mem_supported' K l).mp hl i hi, sub_zero] at this
  exact this

/-- Helper (no book label, l04:thm:blocktri): column `j` of `TB` is `∑ᵢ Bᵢⱼ tᵢ`, `tᵢ` the columns
of `T`. -/
theorem mul_col_eq_sum_smul_col {K : Type*} [Field K] (T B : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    (fun r => (T * B) r j) = ∑ i, B i j • fun r => T r i := by
  ext r
  simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]

/-- Helper (no book label, l04:thm:blocktri): `A tⱼ` is column `j` of `AT`. -/
theorem mulVec_col_eq_mul_col {K : Type*} [Field K] (A T : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    A *ᵥ (fun r => T r j) = fun r => (A * T) r j := by
  ext r
  simp [mulVec, dotProduct, Matrix.mul_apply]

/-- `l04:thm:blocktri` If `M` is `A`-invariant of dimension `k` and `x₁, …, xₙ` is a basis whose
first `k` vectors lie in `M` (so they are a basis of `M`), then `T = [x₁ ⋯ xₙ]` is invertible and
`T⁻¹AT` is block upper triangular (its lower-left `(n-k) × k` block is `0`). Conversely, if
`T⁻¹AT` has this form for an invertible `T`, the span of the first `k` columns of `T` is
`A`-invariant.
DECISION: `ℝⁿ` "or `ℂⁿ`" is any field `K`; the blocks are stated by index ranges
(`k ≤ i`, `j < k`), not as `Fin k ⊕ Fin (n-k)` matrices. -/
theorem block_triangular {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) :
    (∀ (k : ℕ) (M : Submodule K (Fin n → K)), IsInvariant A.mulVecLin M →
      Module.finrank K M = k →
      ∀ x : Fin n → Fin n → K, LinearIndependent K x → Submodule.span K (Set.range x) = ⊤ →
        (∀ i : Fin n, (i : ℕ) < k → x i ∈ M) →
        IsUnit (Matrix.of fun r j => x j r).det ∧
        ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k →
          ((Matrix.of fun r j => x j r)⁻¹ * A * Matrix.of fun r j => x j r) i j = 0) ∧
    ∀ (k : ℕ) (T : Matrix (Fin n) (Fin n) K), IsUnit T.det →
      (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → (T⁻¹ * A * T) i j = 0) →
      IsInvariant A.mulVecLin
        (Submodule.span K ((fun j r => T r j) '' {j : Fin n | (j : ℕ) < k})) := by
  refine ⟨fun k M hM hk x hli _ hxM => ?_, fun k T hT hB => ?_⟩
  · set T : Matrix (Fin n) (Fin n) K := Matrix.of fun r j => x j r with hTdef
    have hdet : IsUnit T.det :=
      (isUnit_iff_isUnit_det T).mp (linearIndependent_col_iff_isUnit.mp hli)
    refine ⟨hdet, fun i j hi hj => ?_⟩
    have hkn : k ≤ n := by
      rw [← hk]
      simpa using Submodule.finrank_le M
    have hspan : Submodule.span K (x '' {i | (i : ℕ) < k}) = M :=
      span_image_eq_of_finrank_eq x hli _ M hxM (by rw [hk, Fin.card_filter_val_lt]; omega)
    have hTB : T * (T⁻¹ * A * T) = A * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hcol := mul_col_eq_sum_smul_col T (T⁻¹ * A * T) j
    rw [hTB, ← mulVec_col_eq_mul_col] at hcol
    have hxj : A *ᵥ x j ∈ M := hM (x j) (hxM j hj)
    change A *ᵥ (fun r => T r j) = ∑ i, (T⁻¹ * A * T) i j • x i at hcol
    have hmem : ∑ i, (T⁻¹ * A * T) i j • x i ∈ Submodule.span K (x '' {i | (i : ℕ) < k}) := by
      rw [← hcol, hspan]
      exact hxj
    exact coeff_eq_zero_of_sum_mem_span_image x hli _ _ hmem i (by simpa using hi)
  · set W := Submodule.span K ((fun j r => T r j) '' {j : Fin n | (j : ℕ) < k})
    have hTB : T * (T⁻¹ * A * T) = A * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hT, Matrix.one_mul]
    have hle : W ≤ W.comap A.mulVecLin := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change A *ᵥ (fun r => T r j) ∈ W
      rw [mulVec_col_eq_mul_col, ← hTB, mul_col_eq_sum_smul_col]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : (i : ℕ) < k
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [hB i j (not_lt.mp hi) hj, zero_smul]
        exact W.zero_mem
    exact fun v hv => hle hv

/-- Helper (no book label, l04:thm:blocktri): `#{i : Fin n | k ≤ i} = n - k`. -/
theorem card_filter_le_val_fin (k : ℕ) :
    (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)).card = n - k := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin n => (i : ℕ) < k)
  simp only [not_lt] at this
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Helper (no book label, l04:thm:blockdiag): `L xⱼ = ∑ᵢ Ãᵢⱼ xᵢ` with `Ãᵢⱼ = 0` off `P` is the
sum over `P`. -/
theorem sum_smul_eq_sum_filter_of_eq_zero {K X : Type*} [Field K] [AddCommGroup X] [Module K X] (x :
    Fin n → X)
    (c : Fin n → K) (P : Fin n → Prop) [DecidablePred P] (hc : ∀ i, ¬ P i → c i = 0) :
    ∑ i, c i • x i = ∑ i ∈ Finset.univ.filter P, c i • x i := by
  refine (Finset.sum_filter_of_ne fun i _ h => ?_).symm
  by_contra hP
  exact h (by rw [hc i hP, zero_smul])

/-- `l04:thm:blockdiag` Let `X = M₁ ⊕ M₂`, `dim X = n`, `dim M₁ = k`, and let `x₁, …, xₙ` be a basis
of `X` whose first `k` vectors lie in `M₁` and the rest in `M₂`; `Ã` represents `𝒜` in it.
(i) If `M₁` is invariant, `Ã` is block upper triangular. (ii) If `M₁` and `M₂` are invariant, `Ã`
is block diagonal, and its diagonal blocks represent the restrictions `𝒜|_{M₁}`, `𝒜|_{M₂}` in
the bases `x₁, …, x_k` and `x_{k+1}, …, xₙ`.
DECISION: any field `K`; "`Ã` represents `𝒜`" is the approved Ch. 2 `conv-matrix-rep`
(`𝒜 xⱼ = ∑ᵢ Ãᵢⱼ xᵢ`); "`A₁₁` is the matrix of `𝒜|_{M₁}`" is `𝒜 xⱼ = ∑_{i<k} Ãᵢⱼ xᵢ` for
`j < k`. -/
theorem block_diagonal {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (hn : Module.finrank K X = n) (L : X →ₗ[K] X)
    (M₁ M₂ : Submodule K X) (hc : IsCompl M₁ M₂) (k : ℕ) (hk : Module.finrank K M₁ = k)
    (x : Fin n → X) (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (hx₁ : ∀ i : Fin n, (i : ℕ) < k → x i ∈ M₁) (hx₂ : ∀ i : Fin n, k ≤ (i : ℕ) → x i ∈ M₂)
    (Ã : Matrix (Fin n) (Fin n) K) (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i) :
    (IsInvariant L M₁ → ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0) ∧
    (IsInvariant L M₁ → IsInvariant L M₂ →
      (∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0) ∧
      (∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) ∧
      (∀ j : Fin n, (j : ℕ) < k →
        L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), Ã i j • x i) ∧
      ∀ j : Fin n, k ≤ (j : ℕ) →
        L (x j) = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)), Ã i j • x i) := by
  have hkn : k ≤ n := by
    rw [← hk, ← hn]
    exact Submodule.finrank_le M₁
  have h₁ : Submodule.span K (x '' {i | (i : ℕ) < k}) = M₁ :=
    span_image_eq_of_finrank_eq x hx.1 _ M₁ hx₁ (by rw [hk, Fin.card_filter_val_lt]; omega)
  have h₂ : Submodule.span K (x '' {i | k ≤ (i : ℕ)}) = M₂ := by
    refine span_image_eq_of_finrank_eq x hx.1 _ M₂ hx₂ ?_
    have := Submodule.finrank_add_eq_of_isCompl hc
    rw [card_filter_le_val_fin]
    omega
  have hlow : IsInvariant L M₁ → ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0 := by
    intro hM i j hi hj
    have hmem := hM (x j) (hx₁ j hj)
    rw [hÃ j, ← h₁] at hmem
    exact coeff_eq_zero_of_sum_mem_span_image (fun i => x i) hx.1 _ (fun i => Ã i j) hmem i
      (by simpa using hi)
  have hup : IsInvariant L M₂ → ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0 := by
    intro hM i j hi hj
    have hmem := hM (x j) (hx₂ j hj)
    rw [hÃ j, ← h₂] at hmem
    exact coeff_eq_zero_of_sum_mem_span_image (fun i => x i) hx.1 _ (fun i => Ã i j) hmem i
      (by simpa using hi)
  refine ⟨hlow, fun hM₁ hM₂ => ⟨hlow hM₁, hup hM₂, fun j hj => ?_, fun j hj => ?_⟩⟩
  · rw [hÃ j]
    exact sum_smul_eq_sum_filter_of_eq_zero x _ _ fun i hi => hlow hM₁ i j (not_lt.mp hi) hj
  · rw [hÃ j]
    exact sum_smul_eq_sum_filter_of_eq_zero x _ _ fun i hi => hup hM₂ i j (not_le.mp hi) hj

/-- `l04:thm:blockdiag` (part: converse) If `𝒜` has a block diagonal representation `Ã` in a
basis `x₁, …, xₙ`, then the spans of `x₁, …, x_k` and of `x_{k+1}, …, xₙ` are complementary
`𝒜`-invariant subspaces.
DECISION: as in `block_diagonal`. -/
theorem block_diagonal_converse {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (L : X →ₗ[K] X) (k : ℕ) (x : Fin n → X)
    (hx : LinearIndependent K x ∧ Submodule.span K (Set.range x) = ⊤)
    (Ã : Matrix (Fin n) (Fin n) K) (hÃ : ∀ j, L (x j) = ∑ i, Ã i j • x i)
    (h₂₁ : ∀ i j : Fin n, k ≤ (i : ℕ) → (j : ℕ) < k → Ã i j = 0)
    (h₁₂ : ∀ i j : Fin n, (i : ℕ) < k → k ≤ (j : ℕ) → Ã i j = 0) :
    IsCompl (Submodule.span K (x '' {i | (i : ℕ) < k}))
      (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) ∧
    IsInvariant L (Submodule.span K (x '' {i | (i : ℕ) < k})) ∧
    IsInvariant L (Submodule.span K (x '' {i | k ≤ (i : ℕ)})) := by
  have hinv : ∀ P : Fin n → Prop, (∀ i j, ¬ P i → P j → Ã i j = 0) →
      IsInvariant L (Submodule.span K (x '' {i | P i})) := by
    intro P hP
    have hle : Submodule.span K (x '' {i | P i}) ≤
        (Submodule.span K (x '' {i | P i})).comap L := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      change L (x j) ∈ Submodule.span K (x '' {i | P i})
      rw [hÃ j]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : P i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [hP i j hi hj, zero_smul]
        exact Submodule.zero_mem _
    exact fun v hv => hle hv
  refine ⟨hx.1.isCompl_span_image hx.2 ?_, hinv _ fun i j hi hj => h₂₁ i j (not_lt.mp hi) hj,
    hinv _ fun i j hi hj => h₁₂ i j (not_le.mp hi) hj⟩
  have : {i : Fin n | k ≤ (i : ℕ)} = {i : Fin n | (i : ℕ) < k}ᶜ := by
    ext i
    simp
  rw [this]
  exact isCompl_compl

/-- Helper (no book label, l04:pro:charpoly): `Ax = μx` for some `x ≠ 0` iff
`det(μI - A) = 0`, over any field. -/
theorem exists_mulVec_eq_smul_iff_det {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    (∃ x : Fin n → K, x ≠ 0 ∧ A *ᵥ x = μ • x) ↔
      (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-- Helper (no book label, l04:def:eig): `μ ∈ σ(A)` iff `det(μI - A) = 0`, over any field. -/
theorem mem_spectrum_iff_det {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) :
    μ ∈ spectrum K A ↔ (μ • (1 : Matrix (Fin n) (Fin n) K) - A).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]

/-- `l04:def:eig` `λ ∈ σ(A)` iff `Ax = λx` for some `x ≠ 0`, and the eigenspace
`E_λ = 𝒩(A - λI)` is `{x | Ax = λx}`.
DECISION: `A ∈ ℂ^{n×n}` (a real `A` enters as `toℂ A`, approved `conv-eigenvalues`); `σ(A)` is
Mathlib's `spectrum ℂ A`, so the first claim is the bridge to the book's definition. -/
theorem eigenvalue_spec (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    (μ ∈ spectrum ℂ A ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ A *ᵥ x = μ • x) ∧
    ((LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin : Set (Fin n → ℂ)) =
      {x | A *ᵥ x = μ • x}) := by
  refine ⟨by rw [mem_spectrum_iff_det, exists_mulVec_eq_smul_iff_det], ?_⟩
  ext x
  simp [sub_eq_zero]

/-- `l04:pro:charpoly` `λ` is an eigenvalue iff `χ_A(λ) = det(λI - A) = 0`; `χ_A` is a monic
polynomial of degree `n` (Mathlib `charpoly`, evaluating to `det(λI - A)`), with real
coefficients when `A` is real.
DECISION: "real coefficients" is `χ_{toℂ A'} = χ_{A'}` mapped from `ℝ[X]` to `ℂ[X]`. -/
theorem charpoly_spec (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ μ : ℂ, (∃ x : Fin n → ℂ, x ≠ 0 ∧ A *ᵥ x = μ • x) ↔
      (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0) ∧
    (∀ μ : ℂ, A.charpoly.eval μ = (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det) ∧
    A.charpoly.Monic ∧ A.charpoly.natDegree = n ∧
    ∀ A' : Matrix (Fin n) (Fin n) ℝ, A = toℂ A' →
      A.charpoly = A'.charpoly.map (algebraMap ℝ ℂ) := by
  refine ⟨fun μ => exists_mulVec_eq_smul_iff_det A μ, fun μ => ?_, A.charpoly_monic, ?_,
    fun A' hA => ?_⟩
  · rw [eval_charpoly, smul_one_eq_diagonal, scalar_apply]
  · simp
  · subst hA
    exact charpoly_map A' (algebraMap ℝ ℂ)

/-- Helper (no book label, l04:lem:triangular): over a field, `μ ∈ σ(A)` iff `χ_A(μ) = 0`. -/
theorem mem_spectrum_iff_charpoly_eval {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ :
    K) :
    μ ∈ spectrum K A ↔ A.charpoly.eval μ = 0 :=
  Matrix.mem_spectrum_iff_isRoot_charpoly

/-- `l04:lem:triangular` If `T` is upper or lower triangular, `χ_T = ∏ᵢ (λ - tᵢᵢ)`, so the
eigenvalues are the diagonal entries, with repetition (`λ` has algebraic multiplicity
`#{i | tᵢᵢ = λ}`), and `T` is invertible iff every `tᵢᵢ ≠ 0`. -/
theorem triangular_eigenvalues (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : (∀ i j, j < i → T i j = 0) ∨ (∀ i j, i < j → T i j = 0)) :
    T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (T i i)) ∧
      spectrum ℂ T = Set.range (fun i => T i i) ∧
    (∀ μ : ℂ, algMult T μ = (Finset.univ.filter fun i => T i i = μ).card) ∧
    (IsUnit T.det ↔ ∀ i, T i i ≠ 0) := by
  have hχ : T.charpoly = ∏ i, (Polynomial.X - Polynomial.C (T i i)) := by
    rcases hT with h | h
    · exact charpoly_of_isUpperTriangular T fun i j hij => h i j hij
    · rw [← charpoly_transpose]
      exact charpoly_of_isUpperTriangular Tᵀ fun i j hij => h j i hij
  have hdet : T.det = ∏ i, T i i := by
    rcases hT with h | h
    · exact det_of_isUpperTriangular fun i j hij => h i j hij
    · exact det_of_isLowerTriangular T fun i j hij => h i j hij
  refine ⟨hχ, ?_, fun μ => ?_, ?_⟩
  · ext μ
    rw [mem_spectrum_iff_charpoly_eval, hχ, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  · classical
    have hp : ∏ i, (Polynomial.X - Polynomial.C (T i i)) =
        ((Finset.univ.val.map fun i => T i i).map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [algMult, ← Polynomial.count_roots, hχ, hp, Polynomial.roots_multiset_prod_X_sub_C,
      Multiset.count_map, Finset.card, Finset.filter_val]
    simp_rw [eq_comm]
  · rw [hdet, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    simp

/-- `l04:lem:triangular` (part: block triangular) For `[A₁₁ A₁₂; 0 A₂₂]` with square diagonal
blocks, `χ = χ_{A₁₁} χ_{A₂₂}`, and its eigenvalues are those of `A₁₁` and `A₂₂`. -/
theorem block_triangular_charpoly {k l : ℕ} (A₁₁ : Matrix (Fin k) (Fin k) ℂ)
    (A₁₂ : Matrix (Fin k) (Fin l) ℂ) (A₂₂ : Matrix (Fin l) (Fin l) ℂ) :
    (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂).charpoly = A₁₁.charpoly * A₂₂.charpoly ∧
    spectrum ℂ (Matrix.fromBlocks A₁₁ A₁₂ 0 A₂₂) = spectrum ℂ A₁₁ ∪ spectrum ℂ A₂₂ := by
  refine ⟨charpoly_fromBlocks_zero₂₁ A₁₁ A₁₂ A₂₂, ?_⟩
  ext μ
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₂₁,
    Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, Set.mem_union]

/-- `l04:thm:distinct` For distinct eigenvalues `λ₁, …, λ_k` and `xᵢ ∈ E_{λᵢ}`,
`x₁ + ⋯ + x_k = 0` forces every `xᵢ = 0`; eigenvectors for distinct eigenvalues are linearly
independent. -/
theorem distinct_eigenvalues (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (lam : Fin k → ℂ)
    (hlam : Function.Injective lam) (hσ : ∀ i, lam i ∈ spectrum ℂ A) :
    (∀ x : Fin k → Fin n → ℂ,
      (∀ i, x i ∈ LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) →
      ∑ i, x i = 0 → ∀ i, x i = 0) ∧
    ∀ x : Fin k → Fin n → ℂ, (∀ i, x i ≠ 0 ∧ A *ᵥ x i = lam i • x i) →
      LinearIndependent ℂ x := by
  -- `hσ` is implied by `hx` in the second part and unused in the first
  have _ := hσ
  refine ⟨fun x hx hsum i => ?_, fun x hx => ?_⟩
  · have h := (Module.End.eigenspaces_iSupIndep A.mulVecLin).comp hlam
    refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp h Finset.univ x
      (fun j _ => ?_) hsum i (Finset.mem_univ i)
    have := hx j
    simp only [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
      sub_eq_zero] at this
    simpa [Module.End.mem_eigenspace_iff] using this
  · exact Module.End.eigenvectors_linearIndependent' A.mulVecLin lam hlam x
      fun i => ⟨by simpa [Module.End.mem_eigenspace_iff] using (hx i).2, (hx i).1⟩

/-- `l04:cor:eigbasis` If `A` has `n` distinct eigenvalues, any choice of one eigenvector per
eigenvalue is a basis of `ℂⁿ`. -/
theorem eigenbasis_of_distinct (A : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (hσ : ∀ i, lam i ∈ spectrum ℂ A) (x : Fin n → Fin n → ℂ)
    (hx : ∀ i, x i ≠ 0 ∧ A *ᵥ x i = lam i • x i) :
    LinearIndependent ℂ x ∧ Submodule.span ℂ (Set.range x) = ⊤ := by
  -- `hσ` is implied by `hx`
  have _ := hσ
  have hli : LinearIndependent ℂ x :=
    Module.End.eigenvectors_linearIndependent' A.mulVecLin lam hlam x
      fun i => ⟨by simpa [Module.End.mem_eigenspace_iff] using (hx i).2, (hx i).1⟩
  exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp)⟩

/-- Helper (no book label, l04:thm:diag): `A [x₁ ⋯ xₙ] = [x₁ ⋯ xₙ] diag(λ)` when
`A xⱼ = λⱼ xⱼ`. -/
theorem mul_cols_eq_cols_mul_diagonal {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (x : Fin n → Fin n → K) (lam : Fin n → K) (hx : ∀ i, A *ᵥ x i = lam i • x i) :
    A * (Matrix.of fun r j => x j r) = (Matrix.of fun r j => x j r) * diagonal lam := by
  ext r j
  rw [mul_diagonal, Matrix.mul_apply]
  have := congrFun (hx j) r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [of_apply, this, mul_comm]

/-- `l04:thm:diag` If `x₁, …, xₙ` are linearly independent eigenvectors with eigenvalues
`λ₁, …, λₙ` and `M = [x₁ ⋯ xₙ]`, then `M` is invertible, `A = MΛM⁻¹` and `M⁻¹AM = Λ =
diag(λ₁, …, λₙ)`. Conversely, if `A = MΛM⁻¹` with `M` invertible and `Λ` diagonal, the columns of
`M` are `n` linearly independent eigenvectors with the diagonal entries of `Λ` as eigenvalues. -/
theorem diagonalization (A : Matrix (Fin n) (Fin n) ℂ) :
    (∀ (x : Fin n → Fin n → ℂ) (lam : Fin n → ℂ), LinearIndependent ℂ x →
      (∀ i, A *ᵥ x i = lam i • x i) →
      IsUnit (Matrix.of fun r j => x j r).det ∧
      A = (Matrix.of fun r j => x j r) * diagonal lam * (Matrix.of fun r j => x j r)⁻¹ ∧
      (Matrix.of fun r j => x j r)⁻¹ * A * (Matrix.of fun r j => x j r) = diagonal lam) ∧
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), IsUnit M.det →
      A = M * diagonal d * M⁻¹ →
      LinearIndependent ℂ (fun j r => M r j) ∧
      ∀ j, (fun r => M r j) ≠ 0 ∧ A *ᵥ (fun r => M r j) = d j • (fun r => M r j) := by
  refine ⟨fun x lam hli hx => ?_, fun M d hM hA => ?_⟩
  · set M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r j => x j r with hMdef
    have hU : IsUnit M := linearIndependent_col_iff_isUnit.mp hli
    have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hU
    have hAM := mul_cols_eq_cols_mul_diagonal A x lam hx
    rw [← hMdef] at hAM
    refine ⟨hdet, ?_, ?_⟩
    · rw [← hAM, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    · rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  · have hU : IsUnit M := (isUnit_iff_isUnit_det M).mpr hM
    have hli : LinearIndependent ℂ (fun j r => M r j) := linearIndependent_col_iff_isUnit.mpr hU
    have hAM : A * M = M * diagonal d := by
      rw [hA, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
    refine ⟨hli, fun j => ⟨hli.ne_zero j, ?_⟩⟩
    ext r
    have := congrFun (congrFun hAM r) j
    rw [mul_diagonal, Matrix.mul_apply] at this
    simpa [mulVec, dotProduct, mul_comm] using this

/-- `l04:def:mult` The algebraic multiplicity `mᵢ` is the multiplicity of `λᵢ` as a root of
`χ_A`; the geometric multiplicity is `rᵢ = dim E_{λᵢ} = dim 𝒩(A - λᵢI)`.
DECISION: definitions `algMult`, `geoMult` (any field; used on complex matrices). -/
theorem mult_spec (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    algMult A μ = A.charpoly.rootMultiplicity μ ∧
    geoMult A μ =
      Module.finrank ℂ (LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) :=
  ⟨rfl, rfl⟩

/-- Helper (no book label, l04:thm:multbound): the eigenspace `𝒩(A - μI)` is Mathlib's eigenspace
of `x ↦ Ax`. -/
theorem ker_sub_smul_one_eq_eigenspace {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ :
    K) :
    LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVecLin =
      Module.End.eigenspace A.mulVecLin μ := by
  rw [Module.End.eigenspace_def]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp

/-- `l04:thm:multbound` For every eigenvalue, `1 ≤ rᵢ ≤ mᵢ`. -/
theorem mult_bound (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ μ ∈ spectrum ℂ A, 1 ≤ geoMult A μ ∧ geoMult A μ ≤ algMult A μ := by
  intro μ hμ
  refine ⟨?_, ?_⟩
  · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    have hmem : v ∈ LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      rw [Algebra.algebraMap_eq_smul_one, sub_mulVec] at hv
      rw [sub_mulVec, ← neg_sub, hv, neg_zero]
    unfold geoMult
    rw [Nat.one_le_iff_ne_zero]
    intro h
    rw [Submodule.finrank_eq_zero] at h
    rw [h] at hmem
    exact hv0 ((Submodule.mem_bot ℂ).mp hmem)
  · unfold geoMult algMult
    rw [ker_sub_smul_one_eq_eigenspace, ← Matrix.charpoly_mulVecLin]
    exact LinearMap.finrank_eigenspace_le _ μ

/-- Helper (no book label, l04:thm:spectral): an eigenvalue with a nonzero eigenvector lies in the
spectrum. -/
theorem mem_spectrum_of_mulVec_eq_smul {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    {x : Fin n → K} {μ : K} (hx : x ≠ 0) (h : A *ᵥ x = μ • x) : μ ∈ spectrum K A := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hx
  have h0 : (algebraMap K (Matrix (Fin n) (Fin n) K) μ - A) *ᵥ x = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]
  calc x = (↑u⁻¹ * ↑u : Matrix (Fin n) (Fin n) K) *ᵥ x := by rw [Units.inv_mul, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hu, h0, mulVec_zero]

/-- Helper (no book label, l04:thm:diagcrit): the algebraic multiplicities of the distinct
eigenvalues add up to `n`. -/
theorem sum_algMult_eq (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    ∑ i, algMult A (lam i) = n := by
  classical
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hroots : A.charpoly.roots.toFinset = Finset.univ.image lam := by
    ext μ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← hσ, Finset.mem_image]
    simp
  have hcard : A.charpoly.roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  calc ∑ i, algMult A (lam i) = A.charpoly.roots.card := by
        rw [← Multiset.toFinset_sum_count_eq, hroots, Finset.sum_image hlam.injOn]
        simp [algMult, Polynomial.count_roots]
    _ = n := hcard

/-- `l04:thm:diagcrit` `A` is diagonalizable iff `rᵢ = mᵢ` for every eigenvalue, iff the
geometric multiplicities add up to `n`.
DECISION: diagonalizable = `IsDiagonalizable` (`A = MΛM⁻¹`, book prose after
`l04:thm:diag`); the distinct eigenvalues are an injective `lam : Fin s → ℂ` with range
`σ(A)`. -/
theorem diagonalizable_iff (A : Matrix (Fin n) (Fin n) ℂ) {s : ℕ} (lam : Fin s → ℂ)
    (hlam : Function.Injective lam) (hσ : Set.range lam = spectrum ℂ A) :
    (IsDiagonalizable A ↔ ∀ i, geoMult A (lam i) = algMult A (lam i)) ∧
    (IsDiagonalizable A ↔ ∑ i, geoMult A (lam i) = n) := by
  classical
  have halg := sum_algMult_eq A lam hlam hσ
  have hmem : ∀ i, lam i ∈ spectrum ℂ A := fun i => hσ ▸ ⟨i, rfl⟩
  have hle : ∀ i, geoMult A (lam i) ≤ algMult A (lam i) := fun i =>
    (mult_bound A (lam i) (hmem i)).2
  have hsumle : ∑ i, geoMult A (lam i) ≤ n := (Finset.sum_le_sum fun i _ => hle i).trans halg.le
  have h12 : (∀ i, geoMult A (lam i) = algMult A (lam i)) ↔ ∑ i, geoMult A (lam i) = n := by
    constructor
    · intro h
      rw [Finset.sum_congr rfl fun i _ => h i]
      exact halg
    · intro h i
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).mp (h.trans halg.symm) i
        (Finset.mem_univ i)
  have key : IsDiagonalizable A ↔ ∑ i, geoMult A (lam i) = n := by
    constructor
    · rintro ⟨M, d, hM, hAeq⟩
      obtain ⟨hli, heig⟩ := (diagonalization A).2 M d hM hAeq
      have hd : ∀ j, ∃ i, lam i = d j := fun j => by
        have := mem_spectrum_of_mulVec_eq_smul A (heig j).1 (heig j).2
        rw [← hσ] at this
        exact this
      choose σ hσj using hd
      have hfib : ∀ i, (Finset.univ.filter fun j => σ j = i).card ≤ geoMult A (lam i) := by
        intro i
        set E := LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
        let f : {j // σ j = i} → E := fun j => ⟨fun r => M r j, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
            (heig j).2, ← hσj j, j.2, sub_self]⟩
        have hf : LinearIndependent ℂ f := by
          apply LinearIndependent.of_comp E.subtype
          exact hli.comp _ Subtype.val_injective
        have := hf.fintype_card_le_finrank
        rw [Fintype.card_subtype] at this
        exact this
      refine le_antisymm hsumle ?_
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ = ∑ i, (Finset.univ.filter fun j => σ j = i).card :=
          Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
        _ ≤ _ := Finset.sum_le_sum fun i _ => hfib i
    · intro h
      let E : Fin s → Submodule ℂ (Fin n → ℂ) := fun i =>
        LinearMap.ker (A - lam i • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
      let g : Fin s → ℕ := fun i => geoMult A (lam i)
      let bas : ∀ i, Module.Basis (Fin (g i)) ℂ (E i) := fun i =>
        Module.finBasisOfFinrankEq ℂ (E i) rfl
      let v : (Σ i, Fin (g i)) → Fin n → ℂ := fun p => (bas p.1 p.2 : Fin n → ℂ)
      have hvE : ∀ p, v p ∈ E p.1 := fun p => (bas p.1 p.2).2
      have hveig : ∀ p, A *ᵥ v p = lam p.1 • v p := fun p => by
        have := hvE p
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
          sub_eq_zero] at this
        exact this
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro c hc p
        rw [Fintype.sum_sigma] at hc
        have hx := (distinct_eigenvalues A lam hlam hmem).1
          (fun i => ∑ k, c ⟨i, k⟩ • v ⟨i, k⟩)
          (fun i => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hvE ⟨i, k⟩)) hc
        have hb := (bas p.1).linearIndependent
        rw [Fintype.linearIndependent_iff] at hb
        refine hb (fun k => c ⟨p.1, k⟩) ?_ p.2
        apply Subtype.ext
        simpa [Submodule.coe_sum, v] using hx p.1
      have hcard : Fintype.card (Σ i, Fin (g i)) = n := by
        rw [Fintype.card_sigma]
        simpa using h
      let e : Fin n ≃ Σ i, Fin (g i) := (Fintype.equivFinOfCardEq hcard).symm
      obtain ⟨hdet, hA, -⟩ := (diagonalization A).1 (v ∘ e)
        (fun j => lam (e j).1) (hli.comp e e.injective) (fun j => hveig (e j))
      exact ⟨_, _, hdet, hA⟩
  exact ⟨key.trans h12.symm, key⟩

/-- Helper (no book label, l04:thm:schur): a unitary matrix whose first column is a given
eigenvector direction of `A` for `μ`. -/
theorem exists_unitary_first_col_eigenvector {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (μ : 𝕜) (hμ : A.charpoly.IsRoot μ) :
    ∃ W : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜, Wᴴ * W = 1 ∧ ∀ r, (A * W) r 0 = μ * W r 0 := by
  have hspec : μ ∈ spectrum 𝕜 A := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hspec
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hspec
  have hAv : A *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace 𝕜 (Fin (n + 1)), WithLp.ofLp x = v :=
    ⟨WithLp.toLp 2 v, rfl⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [WithLp.ofLp_zero] at hx
    exact hv0 hx.symm
  have hw1 : ‖((‖x‖ : 𝕜))⁻¹ • x‖ = 1 := norm_smul_inv_norm hx0
  have hon : Orthonormal 𝕜 (({0} : Set (Fin (n + 1))).domRestrict
      fun _ => ((‖x‖ : 𝕜))⁻¹ • x) :=
    ⟨fun _ => hw1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = ((‖x‖ : 𝕜))⁻¹ • x := hb 0 rfl
  have hWu := (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toMatrix_orthonormalBasis_mem_unitary b
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hWu
  refine ⟨_, hWu, fun r => ?_⟩
  have hWr : ∀ r, (EuclideanSpace.basisFun (Fin (n + 1)) 𝕜).toBasis.toMatrix (⇑b) r 0 =
      ((‖x‖ : 𝕜))⁻¹ * v r := fun r => by
    change WithLp.ofLp (b 0) r = _
    rw [hb0, WithLp.ofLp_smul, hx]
    rfl
  have := congrFun hAv r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply, hWr]
  simp only [hWr]
  calc ∑ k, A r k * (((‖x‖ : 𝕜))⁻¹ * v k) = ((‖x‖ : 𝕜))⁻¹ * ∑ k, A r k * v k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by rw [this]; ring

/-- Helper (no book label, l04:thm:schur): a matrix whose first column is `(c, 0, …, 0)` has
`χ = (X - c) χ'`, `χ'` the characteristic polynomial of the lower-right block. -/
theorem charpoly_eq_mul_of_first_col_zero {K : Type*} [CommRing K]
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hB : ∀ i, B (Fin.succ i) 0 = 0) :
    B.charpoly = (Polynomial.X - Polynomial.C (B 0 0)) *
      (B.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, det_succ_column_zero, Fin.sum_univ_succ]
  have hs : (charmatrix B).submatrix (Fin.succAbove 0) Fin.succ =
      charmatrix (B.submatrix Fin.succ Fin.succ) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hz : ∀ i : Fin n, (charmatrix B) i.succ 0 = 0 := fun i => by
    simp [hB, (Fin.succ_ne_zero i)]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hs, Fin.val_zero,
    pow_zero, one_mul, Matrix.charpoly]
  simp

/-- Helper (no book label, l04:thm:schur): Schur triangularization over `ℝ` or `ℂ`, with the
diagonal in a prescribed order. -/
theorem schur_triangularization_rclike {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) (lam : Fin n → 𝕜),
      A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i)) →
      ∃ U : Matrix (Fin n) (Fin n) 𝕜, Uᴴ * U = 1 ∧
        (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i := by
  intro n
  induction n with
  | zero =>
    intro A lam _
    exact ⟨1, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro A lam hA
    have hroot : A.charpoly.IsRoot (lam 0) := by
      rw [hA, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp)
    obtain ⟨W, hW, hAW⟩ := exists_unitary_first_col_eigenvector A (lam 0) hroot
    have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
    set B := Wᴴ * A * W with hBdef
    have hB0 : ∀ i, B i 0 = lam 0 * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i 0 := by
      intro i
      rw [hBdef, Matrix.mul_assoc, Matrix.mul_apply, ← hW, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [hAW]; ring
    have hBs : ∀ i : Fin n, B i.succ 0 = 0 := fun i => by
      rw [hB0, one_apply_ne (Fin.succ_ne_zero i), mul_zero]
    have hB00 : B 0 0 = lam 0 := by rw [hB0, one_apply_eq, mul_one]
    have hcB : B.charpoly = A.charpoly := by
      rw [hBdef, charpoly_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
    set A' := B.submatrix Fin.succ Fin.succ with hA'
    have hcA' : A'.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i.succ)) := by
      have h1 := charpoly_eq_mul_of_first_col_zero B hBs
      rw [hcB, hA, Fin.prod_univ_succ, hB00] at h1
      exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) h1).symm
    obtain ⟨U', hU', htri, hdiag⟩ := ih A' (fun i => lam i.succ) hcA'
    set V : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
      Matrix.of (vecCons (vecCons 1 0) fun i => vecCons 0 (U' i)) with hV
    have hV00 : V 0 0 = 1 := rfl
    have hV0s : ∀ j : Fin n, V 0 j.succ = 0 := fun _ => rfl
    have hVs0 : ∀ i : Fin n, V i.succ 0 = 0 := fun _ => rfl
    have hVss : ∀ i j : Fin n, V i.succ j.succ = U' i j := fun _ _ => rfl
    have hz : ∀ j : Fin n, ¬ (0 : Fin (n + 1)) = j.succ := fun j h => Fin.succ_ne_zero j h.symm
    have hVV : Vᴴ * V = 1 := by
      ext i j
      have hU'ij : ∀ i j, ∑ k, (starRingEnd 𝕜) (U' k i) * U' k j = if i = j then 1 else 0 :=
        fun i j => by
          have := congrFun (congrFun hU' i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hU'ij,
          Matrix.one_apply, Fin.succ_ne_zero, hz]
    have hC : Wᴴ * W * V = V := by rw [hW, Matrix.one_mul]
    refine ⟨W * V, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hC, hVV]
    have hUAU : (W * V)ᴴ * A * (W * V) = Vᴴ * B * V := by
      rw [hBdef, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hUAU]
    have hCs0 : ∀ i : Fin n, (Vᴴ * B * V) i.succ 0 = 0 := fun i => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hV0s, hVs0, hVss, hBs]
    have hCss : ∀ i j : Fin n, (Vᴴ * B * V) i.succ j.succ = (U'ᴴ * A' * U') i j := fun i j => by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV0s, hVss, hA']
    have hC00 : (Vᴴ * B * V) 0 0 = lam 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_succ, hV00, hVs0, hB00]
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact hCs0 i
        | succ j => rw [hCss]; exact htri i j (Fin.succ_lt_succ_iff.mp hij)
    · induction i using Fin.cases with
      | zero => exact hC00
      | succ i => rw [hCss]; exact hdiag i

/-- `l04:thm:schur` If `λ₁, …, λₙ` are the eigenvalues of `A`, with repetition, in any order,
there is a unitary `U` (`UᴴU = I`) with `UᴴAU` upper triangular with diagonal `λ₁, …, λₙ` in that
order.
DECISION: "the eigenvalues listed with repetition" is `χ_A = ∏ᵢ (X - λᵢ)`. -/
theorem schur (A : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧
      (∀ i j, j < i → (Uᴴ * A * U) i j = 0) ∧ ∀ i, (Uᴴ * A * U) i i = lam i :=
  schur_triangularization_rclike n A lam hlam

/-- `l04:thm:schur` (part: real) If `A` is real with all eigenvalues real, `U` can be chosen real
orthogonal (`UᵀU = I`).
DECISION: "all eigenvalues real, listed with repetition" is `χ_A = ∏ᵢ (X - λᵢ)` in `ℝ[X]`. -/
theorem schur_real (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hlam : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧
      (∀ i j, j < i → (Uᵀ * A * U) i j = 0) ∧ ∀ i, (Uᵀ * A * U) i i = lam i := by
  obtain ⟨U, h1, h2, h3⟩ := schur_triangularization_rclike n A lam hlam
  rw [conjTranspose_eq_transpose_of_trivial] at h1 h2 h3
  exact ⟨U, h1, h2, h3⟩

/-- Helper (no book label, l04:thm:spectral): the Gram matrix of the columns `q j` of
`M = [q₁ ⋯ qₙ]` is `MᵀM`, so `MᵀM = I` iff the `q j` are orthonormal. -/
theorem cols_transpose_mul_self_eq_one_iff {K : Type*} [CommRing K] (q : Fin n → Fin n → K) :
    (Matrix.of fun r j => q j r)ᵀ * (Matrix.of fun r j => q j r) = 1 ↔
      ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0 := by
  rw [← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp [Matrix.mul_apply, dotProduct, Matrix.one_apply]

/-- Helper (no book label, l04:thm:spectral): `Q qᵢ = λᵢ qᵢ` for all `i` iff `QM = MΛ`. -/
theorem mulVec_eigen_iff_mul_cols_eq {K : Type*} [CommRing K] (Q : Matrix (Fin n) (Fin n) K)
    (q : Fin n → Fin n → K) (lam : Fin n → K) :
    (∀ i, Q *ᵥ q i = lam i • q i) ↔
      Q * (Matrix.of fun r j => q j r) = (Matrix.of fun r j => q j r) * diagonal lam := by
  constructor
  · intro h
    ext r i
    have := congrFun (h i) r
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal]
    simp [Matrix.mul_apply, this, mul_comm]
  · intro h i
    ext r
    have := congrFun (congrFun h r) i
    rw [Matrix.mul_diagonal] at this
    simp only [Matrix.mul_apply, of_apply] at this
    simp [mulVec, dotProduct, this, mul_comm]

/-- Helper (no book label, l04:thm:spectral): orthonormal vectors `q₁, …, qₙ` of `ℝⁿ` span
`ℝⁿ`. -/
theorem span_eq_top_of_orthonormal_dot {K : Type*} [Field K] (q : Fin n → Fin n → K)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) :
    Submodule.span K (Set.range q) = ⊤ := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun r j => q j r
  have h1 : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hq
  have h2 : M * Mᵀ = 1 := mul_eq_one_comm.mp h1
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = ∑ j, (Mᵀ *ᵥ x) j • q j := by
    have : x = M *ᵥ (Mᵀ *ᵥ x) := by rw [mulVec_mulVec, h2, one_mulVec]
    conv_lhs => rw [this]
    ext r
    simp [M, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hx]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Helper (no book label, l04:thm:spectral): for orthonormal eigenvectors `qᵢ` of `Q`,
`Q = MΛMᵀ` with `M = [q₁ ⋯ qₙ]`. -/
theorem eq_cols_mul_diagonal_mul_transpose {K : Type*} [Field K]
    (Q : Matrix (Fin n) (Fin n) K) (q : Fin n → Fin n → K) (lam : Fin n → K)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (heig : ∀ i, Q *ᵥ q i = lam i • q i) :
    Q = (Matrix.of fun r j => q j r) * diagonal lam * (Matrix.of fun r j => q j r)ᵀ := by
  have h1 := (cols_transpose_mul_self_eq_one_iff q).mpr hq
  have h2 := mul_eq_one_comm.mp h1
  rw [← (mulVec_eigen_iff_mul_cols_eq Q q lam).mp heig, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- Helper (no book label, l04:thm:spectral): `toℂ (diag d) = diag d`. -/
theorem toℂ_diagonal (d : Fin n → ℝ) :
    toℂ (diagonal d) = diagonal fun i => (d i : ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [toℂ, h]

/-- Helper (no book label, l04:thm:spectral): Mathlib's orthonormal eigenvector basis of a real
symmetric matrix, as columns `q j` with eigenvalues `e j`. -/
theorem exists_orthonormal_eigenvectors_of_symm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    ∃ (q : Fin n → Fin n → ℝ) (e : Fin n → ℝ),
      (∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) ∧ ∀ i, Q *ᵥ q i = e i • q i := by
  have hH : Q.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hQ]
  refine ⟨fun j => ⇑(hH.eigenvectorBasis j), hH.eigenvalues, ?_, hH.mulVec_eigenvectorBasis⟩
  rw [← cols_transpose_mul_self_eq_one_iff]
  have h1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
  have hU : (Matrix.of fun r j => (fun j => ⇑(hH.eigenvectorBasis j)) j r) =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rfl
  rw [hU]
  exact h1

/-- `l04:thm:spectral` Let `Q` be real symmetric. (i) Every eigenvalue is real and has a real
eigenvector. (ii) Eigenvectors for distinct eigenvalues are orthogonal. (iii) There is an
orthonormal basis `q₁, …, qₙ` of `ℝⁿ` of eigenvectors; equivalently `Q = MΛMᵀ`, `MᵀM = I`,
`Λ = diag(λ₁, …, λₙ)`, `M = [q₁ ⋯ qₙ]`. In particular `Q` is diagonalizable with `M⁻¹ = Mᵀ`.
DECISION: (ii) is stated for real eigenvectors (`xᵀy = 0`) and for complex ones (`x̄ᵀy = 0`);
"equivalently" is an iff for given `q`, `λ`. -/
theorem spectral (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (∀ μ ∈ spectrum ℂ (toℂ Q), μ.im = 0 ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ Q *ᵥ x = μ.re • x) ∧
    (∀ (x y : Fin n → ℝ) (a b : ℝ), Q *ᵥ x = a • x → Q *ᵥ y = b • y → a ≠ b → x ⬝ᵥ y = 0) ∧
    (∀ (x y : Fin n → ℂ) (a b : ℂ), toℂ Q *ᵥ x = a • x → toℂ Q *ᵥ y = b • y → a ≠ b →
      star x ⬝ᵥ y = 0) ∧
    (∃ (q : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) ∧ Submodule.span ℝ (Set.range q) = ⊤ ∧
      ∀ i, Q *ᵥ q i = lam i • q i) ∧
    (∀ (q : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      ((∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) ∧ Submodule.span ℝ (Set.range q) = ⊤ ∧
        ∀ i, Q *ᵥ q i = lam i • q i) ↔
      ((Matrix.of fun r j => q j r)ᵀ * (Matrix.of fun r j => q j r) = 1 ∧
        Q = (Matrix.of fun r j => q j r) * diagonal lam * (Matrix.of fun r j => q j r)ᵀ)) ∧
    IsDiagonalizable (toℂ Q) ∧
    ∃ (M : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), Mᵀ * M = 1 ∧ M⁻¹ = Mᵀ ∧
      Q = M * diagonal lam * M⁻¹ := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm Q hQ
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hQM : Q = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose Q q e hqo heig
  have hinv : M⁻¹ = Mᵀ := inv_eq_left_inv hMM
  -- (i)
  have hi : ∀ μ ∈ spectrum ℂ (toℂ Q), μ.im = 0 ∧ ∃ x : Fin n → ℝ, x ≠ 0 ∧ Q *ᵥ x = μ.re • x := by
    intro μ hμ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
    have hc : (toℂ Q).charpoly = Q.charpoly.map Complex.ofRealHom := by
      have : toℂ Q = Q.map Complex.ofRealHom := by
        ext i j
        simp [toℂ]
      rw [this, Matrix.charpoly_map]
    have hQc : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
      rw [hQM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
    rw [hc, hQc, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_finsetProd] at hμ
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hμ
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
      Complex.ofRealHom_eq_coe, sub_eq_zero] at hi
    subst hi
    refine ⟨Complex.ofReal_im _, q i, fun h0 => ?_, by rw [Complex.ofReal_re]; exact heig i⟩
    have := hqo i i
    rw [h0, zero_dotProduct, ite_eq_left rfl] at this
    exact zero_ne_one this
  refine ⟨hi, ?_, ?_, ⟨q, e, hqo, span_eq_top_of_orthonormal_dot q hqo, heig⟩, ?_, ?_, ⟨M, e, hMM,
      hinv, ?_⟩⟩
  · -- (ii), real eigenvectors
    intro x y a b hx hy hab
    have h1 : x ⬝ᵥ (Q *ᵥ y) = (Q *ᵥ x) ⬝ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ]
    rw [hy, hx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    by_contra hne
    exact hab (mul_right_cancel₀ hne h1.symm)
  · -- (ii), complex eigenvectors
    intro x y a b hx hy hab
    by_cases hx0 : x = 0
    · rw [hx0, star_zero, zero_dotProduct]
    have ha : star a = a := by
      have := (hi a (mem_spectrum_of_mulVec_eq_smul _ hx0 hx)).1
      exact Complex.conj_eq_iff_im.mpr this
    have hH : (toℂ Q)ᴴ = toℂ Q := by
      ext i j
      have := congrFun (congrFun hQ i) j
      simp only [transpose_apply] at this
      simp [toℂ, conjTranspose_apply, this]
    have h1 : star x ⬝ᵥ (toℂ Q *ᵥ y) = star (toℂ Q *ᵥ x) ⬝ᵥ y := by
      rw [dotProduct_mulVec, star_mulVec, hH]
    rw [hy, hx, dotProduct_smul, star_smul, smul_dotProduct, ha, smul_eq_mul, smul_eq_mul] at h1
    by_contra hne
    exact hab (mul_right_cancel₀ hne h1.symm)
  · -- (iii) ⟺ matrix form
    intro q lam
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨(cols_transpose_mul_self_eq_one_iff q).mpr h1,
        eq_cols_mul_diagonal_mul_transpose Q q lam h1 h3⟩
    · rintro ⟨h1, h2⟩
      have ho := (cols_transpose_mul_self_eq_one_iff q).mp h1
      refine ⟨ho, span_eq_top_of_orthonormal_dot q ho, (mulVec_eigen_iff_mul_cols_eq Q q lam).mpr
          ?_⟩
      rw [h2, Matrix.mul_assoc _ _ (Matrix.of fun r j => q j r), h1, Matrix.mul_one]
  · -- diagonalizable over `ℂ`
    have hl : toℂ Mᵀ * toℂ M = 1 := by rw [← toℂ_mul, hMM, toℂ_one]
    refine ⟨toℂ M, fun i => (e i : ℂ), isUnit_det_of_left_inverse hl, ?_⟩
    rw [inv_eq_left_inv hl, ← toℂ_diagonal, ← toℂ_mul, ← toℂ_mul, ← hQM]
  · rw [hinv]
    exact hQM

/-- `l04:ex:sym2` (part: spectral decomposition) For symmetric `Q` with orthonormal eigenvectors
`q₁, …, qₙ` and eigenvalues `λᵢ`, `Q = ∑ᵢ λᵢ qᵢqᵢᵀ`, and each `qᵢqᵢᵀ` is an orthogonal projection
(`P² = P = Pᵀ`). -/
theorem spectral_decomposition (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q)
    (q : Fin n → Fin n → ℝ) (lam : Fin n → ℝ)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) (heig : ∀ i, Q *ᵥ q i = lam i • q i) :
    Q = ∑ i, lam i • vecMulVec (q i) (q i) ∧
    ∀ i, vecMulVec (q i) (q i) * vecMulVec (q i) (q i) = vecMulVec (q i) (q i) ∧
      (vecMulVec (q i) (q i))ᵀ = vecMulVec (q i) (q i) := by
  -- symmetry is not needed once orthonormal eigenvectors are given
  have _ := hQ
  refine ⟨?_, fun i => ⟨?_, transpose_vecMulVec _ _⟩⟩
  · conv_lhs => rw [eq_cols_mul_diagonal_mul_transpose Q q lam hq heig]
    ext r c
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      transpose_apply, of_apply, smul_eq_mul, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have hi := hq i i
    simp only [ite_true] at hi
    ext r c
    simp only [Matrix.mul_apply, vecMulVec_apply]
    calc ∑ k, q i r * q i k * (q i k * q i c) = q i r * q i c * (q i ⬝ᵥ q i) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hi, mul_one]

/-- `l04:def:qform` The quadratic form of `Q` is `x ↦ xᵀQx = ∑ᵢ ∑ⱼ qᵢⱼ ξᵢ ξⱼ`.
DECISION: `xᵀQx` is `x ⬝ᵥ (Q *ᵥ x)` (no new definition). -/
theorem qform_spec (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) = ∑ i, ∑ j, Q i j * x i * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Helper (no book label, l04:pro:sympart): `xᵀQᵀx = xᵀQx`. -/
theorem dotProduct_transpose_mulVec_eq {K : Type*} [CommRing K] (Q : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) : x ⬝ᵥ (Qᵀ *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

/-- `l04:pro:sympart` `Q = Q_S + Q_A` uniquely with `Q_S` symmetric and `Q_A` antisymmetric, namely
`Q_S = ½(Q + Qᵀ)`, `Q_A = ½(Q - Qᵀ)`, and `xᵀQx = xᵀQ_Sx`. -/
theorem symmetric_part (Q : Matrix (Fin n) (Fin n) ℝ) :
    (∃! P : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      P.1ᵀ = P.1 ∧ P.2ᵀ = -P.2 ∧ Q = P.1 + P.2) ∧
    ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) ∧
    ((1 / 2 : ℝ) • (Q - Qᵀ))ᵀ = -((1 / 2 : ℝ) • (Q - Qᵀ)) ∧
    Q = (1 / 2 : ℝ) • (Q + Qᵀ) + (1 / 2 : ℝ) • (Q - Qᵀ) ∧
    ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (((1 / 2 : ℝ) • (Q + Qᵀ)) *ᵥ x) := by
  have hS : ((1 / 2 : ℝ) • (Q + Qᵀ))ᵀ = (1 / 2 : ℝ) • (Q + Qᵀ) := by
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hA : ((1 / 2 : ℝ) • (Q - Qᵀ))ᵀ = -((1 / 2 : ℝ) • (Q - Qᵀ)) := by
    rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]
  have hsum : Q = (1 / 2 : ℝ) • (Q + Qᵀ) + (1 / 2 : ℝ) • (Q - Qᵀ) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  refine ⟨⟨((1 / 2 : ℝ) • (Q + Qᵀ), (1 / 2 : ℝ) • (Q - Qᵀ)), ⟨hS, hA, hsum⟩, ?_⟩, hS, hA, hsum,
    fun x => ?_⟩
  · rintro ⟨S, N⟩ ⟨h1, h2, h3⟩
    have hT : Qᵀ = S - N := by
      rw [h3, transpose_add]
      simp only at h1 h2
      rw [h1, h2, sub_eq_add_neg]
    simp only at h3
    rw [hT, h3]
    ext i j
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring
  · rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, dotProduct_transpose_mulVec_eq,
      smul_eq_mul]
    ring

/-- `l04:def:pd` For symmetric `Q`: `Q > 0` iff `xᵀQx > 0` for `x ≠ 0`; `Q ≥ 0` iff `xᵀQx ≥ 0`;
`Q < 0` iff `xᵀQx < 0` for `x ≠ 0`; `Q ≤ 0` iff `xᵀQx ≤ 0`; indefinite iff `xᵀQx` takes both
strictly positive and strictly negative values.
DECISION: `Q > 0`, `Q ≥ 0` are Mathlib `PosDef`, `PosSemidef` (approved, include symmetry);
`Q < 0`, `Q ≤ 0` are `(-Q).PosDef`, `(-Q).PosSemidef`; indefinite is `IsIndefinite`. -/
theorem definite_spec (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q) :
    (Q.PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x)) ∧
    (Q.PosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (Q *ᵥ x)) ∧
    ((-Q).PosDef ↔ ∀ x : Fin n → ℝ, x ≠ 0 → x ⬝ᵥ (Q *ᵥ x) < 0) ∧
    ((-Q).PosSemidef ↔ ∀ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) ≤ 0) ∧
    (IsIndefinite Q ↔ (∃ x : Fin n → ℝ, 0 < x ⬝ᵥ (Q *ᵥ x)) ∧
      ∃ x : Fin n → ℝ, x ⬝ᵥ (Q *ᵥ x) < 0) := by
  have hS : Q.IsSymm := hQ
  refine ⟨?_, ?_, ?_, ?_, Iff.rfl⟩
  · rw [posDef_iff_dotProduct_mulVec]
    simp [hS]
  · rw [posSemidef_iff_dotProduct_mulVec]
    simp [hS]
  · rw [posDef_iff_dotProduct_mulVec]
    simp [hS, neg_mulVec]
  · rw [posSemidef_iff_dotProduct_mulVec]
    simp [hS, neg_mulVec]

/-- Helper (no book label, l04:thm:pdtest): if `∏ᵢ (X - aᵢ) = ∏ⱼ (X - bⱼ)`, the two lists take
the same values. -/
theorem exists_eq_iff_of_prod_X_sub_C_eq {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (a : ι → K) (b : κ → K)
    (h : ∏ i, (Polynomial.X - Polynomial.C (a i)) = ∏ j, (Polynomial.X - Polynomial.C (b j)))
    (c : K) : (∃ i, a i = c) ↔ ∃ j, b j = c := by
  have := congrArg (Polynomial.eval c) h
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at this
  constructor
  · rintro ⟨i, rfl⟩
    have h0 : ∏ j, (a i - b j) = 0 := by
      rw [← this]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  · rintro ⟨j, rfl⟩
    have h0 : ∏ i, (b j - a i) = 0 := by
      rw [this]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩

/-- Helper (no book label, l04:thm:pdtest): with orthonormal eigenvectors,
`xᵀQx = ∑ᵢ λᵢ (qᵢᵀx)²`. -/
theorem dotProduct_mulVec_eq_sum_eigen (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → Fin n → ℝ)
    (lam : Fin n → ℝ) (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0)
    (heig : ∀ i, Q *ᵥ q i = lam i • q i) (x : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) = ∑ i, lam i * (q i ⬝ᵥ x) ^ 2 := by
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hQ' : Q = M * diagonal lam * Mᵀ := eq_cols_mul_diagonal_mul_transpose Q q lam hq heig
  have hz : ∀ i, (Mᵀ *ᵥ x) i = q i ⬝ᵥ x := fun i => by simp [hM, mulVec, dotProduct]
  calc x ⬝ᵥ (Q *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (diagonal lam *ᵥ (Mᵀ *ᵥ x)) := by
        rw [hQ', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    _ = ∑ i, lam i * (q i ⬝ᵥ x) ^ 2 := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mulVec_diagonal, hz]
        ring

/-- Helper (no book label, l04:thm:pdtest): a nonzero vector has a nonzero coordinate along some
vector of an orthonormal basis. -/
theorem exists_dotProduct_ne_zero_of_orthonormal {K : Type*} [Field K] (q : Fin n → Fin n → K)
    (hq : ∀ i j, q i ⬝ᵥ q j = if i = j then 1 else 0) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ i, q i ⬝ᵥ x ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun r j => q j r with hM
  have h2 : M * Mᵀ = 1 := mul_eq_one_comm.mp ((cols_transpose_mul_self_eq_one_iff q).mpr hq)
  have hz : Mᵀ *ᵥ x = 0 := by
    ext i
    rw [Pi.zero_apply, ← h i]
    simp [hM, mulVec, dotProduct]
  rw [← one_mulVec x, ← h2, ← mulVec_mulVec, hz, mulVec_zero]

/-- `l04:thm:pdtest` For symmetric `Q` with eigenvalues `λ₁, …, λₙ`: `Q > 0` iff all `λᵢ > 0`;
`Q ≥ 0` iff all `λᵢ ≥ 0`; `Q < 0` iff all `λᵢ < 0`; `Q ≤ 0` iff all `λᵢ ≤ 0`; `Q` is indefinite
iff it has a positive and a negative eigenvalue.
DECISION: "eigenvalues `λ₁, …, λₙ`" (with repetition) is `χ_Q = ∏ᵢ (X - λᵢ)` in `ℝ[X]`, which
`l04:thm:spectral` (i) makes available. -/
theorem definite_eigenvalue_test (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ = Q)
    (lam : Fin n → ℝ) (hlam : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    (Q.PosDef ↔ ∀ i, 0 < lam i) ∧ (Q.PosSemidef ↔ ∀ i, 0 ≤ lam i) ∧
    ((-Q).PosDef ↔ ∀ i, lam i < 0) ∧ ((-Q).PosSemidef ↔ ∀ i, lam i ≤ 0) ∧
    (IsIndefinite Q ↔ (∃ i, 0 < lam i) ∧ ∃ i, lam i < 0) := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm Q hQ
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hQM : Q = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose Q q e hqo heig
  have hQc : Q.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    rw [hQM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  have hr := exists_eq_iff_of_prod_X_sub_C_eq lam e (hlam.symm.trans hQc)
  have hfa : ∀ P : ℝ → Prop, (∀ i, P (lam i)) ↔ ∀ j, P (e j) := fun P =>
    ⟨fun h j => by obtain ⟨i, hi⟩ := (hr (e j)).mpr ⟨j, rfl⟩; rw [← hi]; exact h i,
      fun h i => by obtain ⟨j, hj⟩ := (hr (lam i)).mp ⟨i, rfl⟩; rw [← hj]; exact h j⟩
  have hex : ∀ P : ℝ → Prop, (∃ i, P (lam i)) ↔ ∃ j, P (e j) := fun P =>
    ⟨fun ⟨i, h⟩ => by obtain ⟨j, hj⟩ := (hr (lam i)).mp ⟨i, rfl⟩; exact ⟨j, hj ▸ h⟩,
      fun ⟨j, h⟩ => by obtain ⟨i, hi⟩ := (hr (e j)).mpr ⟨j, rfl⟩; exact ⟨i, hi ▸ h⟩⟩
  have hform := dotProduct_mulVec_eq_sum_eigen Q q e hqo heig
  have hqq : ∀ j, q j ⬝ᵥ (Q *ᵥ q j) = e j := fun j => by
    rw [heig, dotProduct_smul, hqo, ite_eq_left rfl, smul_eq_mul, mul_one]
  have hq0 : ∀ j, q j ≠ 0 := fun j h0 => by
    have := hqo j j
    rw [h0, zero_dotProduct, ite_eq_left rfl] at this
    exact zero_ne_one this
  obtain ⟨h1, h2, h3, h4, h5⟩ := definite_spec Q hQ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hfa (fun c => 0 < c)]
    refine ⟨fun h j => hqq j ▸ h _ (hq0 j), fun h x hx => ?_⟩
    obtain ⟨i, hi⟩ := exists_dotProduct_ne_zero_of_orthonormal q hqo hx
    rw [hform]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (h i) (sq_pos_iff.mpr hi)⟩
  · rw [h2, hfa (fun c => 0 ≤ c)]
    refine ⟨fun h j => hqq j ▸ h _, fun h x => ?_⟩
    rw [hform]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h j) (sq_nonneg _)
  · rw [h3, hfa (fun c => c < 0)]
    refine ⟨fun h j => hqq j ▸ h _ (hq0 j), fun h x hx => ?_⟩
    obtain ⟨i, hi⟩ := exists_dotProduct_ne_zero_of_orthonormal q hqo hx
    rw [hform]
    have : 0 < ∑ j, -e j * (q j ⬝ᵥ x) ^ 2 :=
      Finset.sum_pos' (fun j _ => mul_nonneg (neg_nonneg.mpr (h j).le) (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (neg_pos.mpr (h i)) (sq_pos_iff.mpr hi)⟩
    simp only [neg_mul, Finset.sum_neg_distrib] at this
    linarith
  · rw [h4, hfa (fun c => c ≤ 0)]
    refine ⟨fun h j => hqq j ▸ h _, fun h x => ?_⟩
    rw [hform]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (sq_nonneg _)
  · rw [h5, hex (fun c => 0 < c), hex (fun c => c < 0)]
    refine and_congr ⟨fun ⟨x, hx⟩ => ?_, fun ⟨j, hj⟩ => ⟨q j, (hqq j).symm ▸ hj⟩⟩
      ⟨fun ⟨x, hx⟩ => ?_, fun ⟨j, hj⟩ => ⟨q j, (hqq j).symm ▸ hj⟩⟩
    · by_contra hc
      push Not at hc
      rw [hform] at hx
      exact absurd hx (not_lt.mpr
        (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hc j) (sq_nonneg _)))
    · by_contra hc
      push Not at hc
      rw [hform] at hx
      exact absurd hx (not_lt.mpr
        (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (sq_nonneg _)))

/-- `l09:pro:quadratic` (part: matrix core) Rayleigh–Ritz bounds: for a symmetric `P` with
eigenvalues `λ₁, …, λₙ` listed with repetition (`χ_P = ∏ᵢ (X - λᵢ)`),
`λ_min ‖x‖₂² ≤ xᵀPx ≤ λ_max ‖x‖₂²` for every `x`, with `λ_min = ⨅ᵢ λᵢ`, `λ_max = ⨆ᵢ λᵢ`.
The book states the bounds when `P > 0` (`Stability/Lyapunov`, `isPosDefFun_quadForm_iff`);
they hold for every symmetric `P`. -/
theorem quadForm_bounds_of_charpoly_eq_prod (P : Matrix (Fin n) (Fin n) ℝ) (hP : Pᵀ = P)
    (lam : Fin n → ℝ) (hlam : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (lam i))) :
    ∀ x : Fin n → ℝ, (⨅ i, lam i) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (P *ᵥ x) ∧
      x ⬝ᵥ (P *ᵥ x) ≤ (⨆ i, lam i) * (x ⬝ᵥ x) := by
  obtain ⟨q, e, hqo, heig⟩ := exists_orthonormal_eigenvectors_of_symm P hP
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r j => q j r with hM
  have hMM : Mᵀ * M = 1 := (cols_transpose_mul_self_eq_one_iff q).mpr hqo
  have hPM : P = M * diagonal e * Mᵀ := eq_cols_mul_diagonal_mul_transpose P q e hqo heig
  have hPc : P.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    rw [hPM, charpoly_mul_comm, ← Matrix.mul_assoc, hMM, Matrix.one_mul, charpoly_diagonal]
  have hr := exists_eq_iff_of_prod_X_sub_C_eq lam e (hlam.symm.trans hPc)
  have he : ∀ j, (⨅ i, lam i) ≤ e j ∧ e j ≤ ⨆ i, lam i := fun j => by
    obtain ⟨i, hi⟩ := (hr (e j)).mpr ⟨j, rfl⟩
    rw [← hi]
    exact ⟨ciInf_le (Set.finite_range lam).bddBelow i,
      le_ciSup (Set.finite_range lam).bddAbove i⟩
  have hform := dotProduct_mulVec_eq_sum_eigen P q e hqo heig
  have hnorm := dotProduct_mulVec_eq_sum_eigen 1 q (fun _ => 1) hqo (fun i => by simp)
  intro x
  have hn : x ⬝ᵥ x = ∑ i, (q i ⬝ᵥ x) ^ 2 := by simpa using hnorm x
  rw [hform, hn, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j).1 (sq_nonneg _),
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j).2 (sq_nonneg _)⟩

/-- Dictionary entry `IsSchur` (book l10:def:hurwitzschur; module `Foundations/Spectrum`):
`A` is Schur (Schur stable): every eigenvalue `λ` of `A` satisfies `|λ| < 1`, eigenvalues over `ℂ`
(`spectrum ℂ (toℂ A)`, approved `conv-eigenvalues`). The discrete-time counterpart of the approved
`IsHurwitz`, next to it in `Foundations/Spectrum` (LIBRARY.md lists it there; it did not exist). -/
def IsSchur (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (toℂ A), ‖μ‖ < 1

/-- Dictionary entry `IsSemisimpleEigenvalue` (book l10:def:semisimple; module
`Foundations/Spectrum`): the eigenvalue `μ` of `A` is semisimple: its geometric multiplicity
equals its algebraic multiplicity
(approved `geoMult`, `algMult`, l04:def:mult); "defective" is `¬ IsSemisimpleEigenvalue A μ`.
DECISION: a predicate on every `μ` (true, as `0 = 0`, when `μ` is not an eigenvalue); every
statement that uses it quantifies over `μ ∈ spectrum`. A real `A` enters as `toℂ A`. -/
def IsSemisimpleEigenvalue {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (μ : K) : Prop :=
  geoMult A μ = algMult A μ

/-- Helper (no book label, l10:pro:operator): every complex square matrix is triangularizable,
`MS = ST` with `S` invertible and `T` upper triangular. -/
lemma exists_upperTri_conj_lyapOp (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ S T : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ T.IsUpperTriangular ∧ M * S = S * T := by
  induction n with
  | zero => exact ⟨1, M, by simp, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hMv : M *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv.2
    let S₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c =>
      Fin.cases (v r) (fun i => if r = j.succAbove i then 1 else 0) c
    have hS₀v : S₀ *ᵥ Pi.single 0 1 = v := by
      ext r; simp [S₀, mulVec, dotProduct, Fin.sum_univ_succ]
    have hS₀ : IsUnit S₀.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
      intro y z hyz
      rw [← sub_eq_zero]
      set x := y - z
      have hx : S₀ *ᵥ x = 0 := by simp only [x, mulVec_sub, hyz, sub_self]
      clear_value x
      have happ : ∀ r, (S₀ *ᵥ x) r = v r * x 0 +
          ∑ i : Fin n, (if r = j.succAbove i then 1 else 0) * x i.succ := by
        intro r; simp [S₀, mulVec, dotProduct, Fin.sum_univ_succ]
      have h0 : x 0 = 0 := by
        have := congrFun hx j
        rw [happ] at this
        have hne : ∀ i, (j = j.succAbove i) = False := fun i => eq_false (Fin.succAbove_ne j i).symm
        simp only [hne, ite_false, zero_mul, Finset.sum_const_zero, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_left hj
      ext r
      refine Fin.cases h0 (fun k => ?_) r
      have := congrFun hx (j.succAbove k)
      rw [happ, h0, mul_zero, zero_add] at this
      simpa [Fin.succAbove_right_inj] using this
    set B := S₀⁻¹ * M * S₀ with hB
    have hBcol : ∀ i : Fin n, B i.succ 0 = 0 := by
      intro i
      have hBe : B *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
        rw [hB, ← mulVec_mulVec, hS₀v, ← mulVec_mulVec, hMv, mulVec_smul, ← hS₀v, mulVec_mulVec,
          nonsing_inv_mul _ hS₀, one_mulVec]
      have := congrFun hBe i.succ
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    obtain ⟨S₁, T₁, hS₁, hT₁, hBS₁⟩ := ih (B.submatrix Fin.succ Fin.succ)
    let S₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c =>
      Fin.cases (Fin.cases 1 (fun _ => 0) c) (fun r' => Fin.cases 0 (fun c' => S₁ r' c') c) r
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun r c =>
      Fin.cases (Fin.cases (B 0 0) (fun c' => ∑ k, B 0 k.succ * S₁ k c') c)
        (fun r' => Fin.cases 0 (fun c' => T₁ r' c') c) r
    have hS₂ : IsUnit S₂.det := by
      have hsub : S₂.submatrix Fin.succ Fin.succ = S₁ := by ext i k; simp [S₂]
      rw [det_succ_column_zero, Fin.sum_univ_succ]
      simpa [S₂, hsub] using hS₁
    refine ⟨S₀ * S₂, T, by rw [det_mul]; exact hS₀.mul hS₂, ?_, ?_⟩
    · intro r c hrc
      induction r using Fin.cases with
      | zero => exact absurd hrc (Fin.not_lt_zero _)
      | succ r' =>
        induction c using Fin.cases with
        | zero => simp [T]
        | succ c' => simpa [T] using hT₁ (Fin.succ_lt_succ_iff.1 hrc)
    · have hBS₂ : B * S₂ = S₂ * T := by
        ext r c
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        induction r using Fin.cases with
        | zero =>
          induction c using Fin.cases with
          | zero => simp [S₂, T]
          | succ c' => simp [S₂, T]
        | succ r' =>
          induction c using Fin.cases with
          | zero => simp [S₂, T, hBcol]
          | succ c' =>
            have := congrFun (congrFun hBS₁ r') c'
            simp only [Matrix.mul_apply, submatrix_apply] at this
            simpa [S₂, T, hBcol] using this
      calc M * (S₀ * S₂) = S₀ * (B * S₂) := by
            rw [hB]; simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hS₀, Matrix.one_mul]
        _ = S₀ * S₂ * T := by rw [hBS₂, Matrix.mul_assoc]


/-- Helper (no book label, l10:pro:operator): the matrix of `P ↦ TᵀP + PT` in the standard basis
of matrix units. -/
lemma toMatrix_lyapOp_apply (T : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    LinearMap.toMatrix (stdBasis ℂ (Fin n) (Fin n)) (stdBasis ℂ (Fin n) (Fin n))
      (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T) (c, d) (a, b) =
      (if b = d then T a c else 0) + (if a = c then T b d else 0) := by
  rw [LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis, Matrix.mul_apply, Matrix.single_apply]
  by_cases h1 : b = d <;> by_cases h2 : a = c <;> simp [h1, h2]

open Polynomial (X C) in
/-- Helper (no book label, l10:pro:operator): for upper triangular `T`, the characteristic
polynomial of `P ↦ TᵀP + PT` is `∏_{(a,b)} (X - (T_aa + T_bb))`. -/
lemma charpoly_lyapOp_of_upperTri (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.IsUpperTriangular) :
    (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T).charpoly =
      ∏ p : Fin n × Fin n, (X - C (T p.1 p.1 + T p.2 p.2)) := by
  rw [← LinearMap.charpoly_toMatrix _ (stdBasis ℂ (Fin n) (Fin n))]
  set K := LinearMap.toMatrix (stdBasis ℂ (Fin n) (Fin n)) (stdBasis ℂ (Fin n) (Fin n))
    (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T) with hK
  let e : Fin n × Fin n ≃ (Lex (Fin n × Fin n))ᵒᵈ := toLex.trans OrderDual.toDual
  rw [← Matrix.charpoly_reindex e, charpoly_of_isUpperTriangular]
  · rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun p _ => ?_
    obtain ⟨a, b⟩ := p
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hK,
      toMatrix_lyapOp_apply]
    simp
  · intro i j hij
    obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective j
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hK,
      toMatrix_lyapOp_apply]
    have h : toLex (c, d) < toLex (a, b) := hij
    rcases (Prod.Lex.toLex_lt_toLex).1 h with h1 | ⟨rfl, h2⟩
    · simp only at h1
      simp [hT h1, ne_of_gt h1]
    · simp only at h2
      simp [hT h2, ne_of_gt h2]


open Polynomial (X C) in
/-- Helper (no book label, l10:pro:operator): if `χ_M = ∏ (X - λᵢ)`, the characteristic
polynomial of `P ↦ MᵀP + PM` is `∏_{(i,j)} (X - (λᵢ + λⱼ))`. -/
lemma charpoly_lyapOp_eq_prod (M : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hlam : M.charpoly = ∏ i, (X - C (lam i))) :
    (LinearMap.mulLeft ℂ Mᵀ + LinearMap.mulRight ℂ M).charpoly =
      ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) := by
  obtain ⟨S, T, hS, hT, hMS⟩ := exists_upperTri_conj_lyapOp M
  have hTeq : T = S⁻¹ * M * S := by
    rw [Matrix.mul_assoc, hMS, ← Matrix.mul_assoc, nonsing_inv_mul _ hS, Matrix.one_mul]
  have hcT : T.charpoly = M.charpoly := by
    rw [hTeq, charpoly_mul_comm, ← Matrix.mul_assoc, mul_nonsing_inv _ hS, Matrix.one_mul]
  have hprod : ∀ d : Fin n → ℂ, ∏ i, (X - C (d i)) =
      ((Finset.univ.val.map d).map fun a => X - C a).prod := by
    intro d; rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hdiag : Finset.univ.val.map (fun i => T i i) = Finset.univ.val.map lam := by
    have h1 := charpoly_of_isUpperTriangular T hT
    rw [hcT, hlam, hprod, hprod] at h1
    have h2 := congrArg Polynomial.roots h1
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C,
      eq_comm] at h2
  have key : ∀ d : Fin n → ℂ, ∏ p : Fin n × Fin n, (X - C (d p.1 + d p.2)) =
      ((Finset.univ.val.map d).map fun x =>
        ((Finset.univ.val.map d).map fun y => X - C (x + y)).prod).prod := by
    intro d
    rw [Fintype.prod_prod_type, Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp, Finset.prod_eq_multiset_prod, Multiset.map_map]
  -- the congruence `Ψ(X) = SᵀXS`
  have hSt : IsUnit Sᵀ.det := by rwa [det_transpose]
  let Ψ : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearEquiv.ofLinearMap (LinearMap.mulLeft ℂ Sᵀ ∘ₗ LinearMap.mulRight ℂ S)
      (LinearMap.mulLeft ℂ S⁻¹ᵀ ∘ₗ LinearMap.mulRight ℂ S⁻¹)
      (LinearMap.ext fun X => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          LinearMap.id_apply, transpose_nonsing_inv, Matrix.mul_assoc,
          nonsing_inv_mul _ hS, Matrix.mul_one]
        rw [← Matrix.mul_assoc, mul_nonsing_inv _ hSt, Matrix.one_mul])
      (LinearMap.ext fun X => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          LinearMap.id_apply, transpose_nonsing_inv, Matrix.mul_assoc,
          mul_nonsing_inv _ hS, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hSt, Matrix.one_mul])
  have hΨ : ∀ Y, Ψ ((LinearMap.mulLeft ℂ Mᵀ + LinearMap.mulRight ℂ M) Y) =
      (LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T) (Ψ Y) := by
    intro Y
    simp only [Ψ, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have hMSt : Sᵀ * Mᵀ = Tᵀ * Sᵀ := by rw [← transpose_mul, hMS, transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, hMSt]
    rw [Matrix.mul_assoc (Sᵀ * Y) M S, hMS, ← Matrix.mul_assoc]
  have hconj : Ψ.conj (LinearMap.mulLeft ℂ Mᵀ + LinearMap.mulRight ℂ M) =
      LinearMap.mulLeft ℂ Tᵀ + LinearMap.mulRight ℂ T := by
    refine LinearMap.ext fun X => ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, hΨ, LinearEquiv.apply_symm_apply]
  have hkT := key (fun i => T i i)
  rw [← LinearEquiv.charpoly_conj Ψ, hconj, charpoly_lyapOp_of_upperTri T hT, hkT, key, hdiag]

open Polynomial (X C) in
/-- `l10:pro:operator` Let `A ∈ ℝⁿˣⁿ` have eigenvalues `λ₁, …, λₙ` (with repetition) and
`ℒ(P) = AᵀP + PA` on `ℂⁿˣⁿ`. The eigenvalues of `ℒ`, with repetition, are the `n²` numbers
`λᵢ + λⱼ`. Consequently `ℒ` is invertible, so that `AᵀP + PA = -Q` has exactly one solution for
every `Q ∈ ℂⁿˣⁿ`, iff `λᵢ + λⱼ ≠ 0` for all `i, j`.
DECISION: `ℒ` is the `ℂ`-linear map `P ↦ (toℂ A)ᵀP + P(toℂ A)` (`LinearMap.mulLeft` +
`LinearMap.mulRight`); its eigenvalues with repetition are the roots of `LinearMap.charpoly ℒ`
(approved `conv-eigenvalue-lists`), indexed by `(i, j) ∈ Fin n × Fin n`; "invertible" is
`IsUnit ℒ`. -/
theorem charpoly_lyapunovOperator (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (hlam : (toℂ A).charpoly = ∏ i, (X - C (lam i))) :
    let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.mulLeft ℂ (toℂ A)ᵀ + LinearMap.mulRight ℂ (toℂ A)
    (∀ P, L P = (toℂ A)ᵀ * P + P * toℂ A) ∧
    L.charpoly = ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) ∧
    (IsUnit L ↔ ∀ i j, lam i + lam j ≠ 0) ∧
    ((∀ Q : Matrix (Fin n) (Fin n) ℂ, ∃! P : Matrix (Fin n) (Fin n) ℂ,
      (toℂ A)ᵀ * P + P * toℂ A = -Q) ↔ ∀ i j, lam i + lam j ≠ 0) := by
  intro L
  have hL : ∀ P, L P = (toℂ A)ᵀ * P + P * toℂ A := fun P => rfl
  have hchar : L.charpoly = ∏ p : Fin n × Fin n, (X - C (lam p.1 + lam p.2)) :=
    charpoly_lyapOp_eq_prod (toℂ A) lam hlam
  have hunit : IsUnit L ↔ ∀ i j, lam i + lam j ≠ 0 := by
    rw [← not_iff_not, ← spectrum.zero_mem_iff ℂ, Module.End.mem_spectrum_iff_isRoot_charpoly,
      hchar, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub, neg_eq_zero, Prod.exists, not_forall, not_not]
  refine ⟨hL, hchar, hunit, ?_⟩
  rw [← hunit, Module.End.isUnit_iff, Function.bijective_iff_existsUnique]
  constructor
  · intro h Q
    have := h (-Q)
    rw [neg_neg] at this
    exact this
  · intro h Q
    exact h (-Q)

/-- `l10:def:semisimple` An eigenvalue of `A ∈ ℂⁿˣⁿ` is semisimple if its geometric multiplicity
equals its algebraic multiplicity, and defective otherwise.
DECISION: `IsSemisimpleEigenvalue`; "defective" is its negation. -/
theorem isSemisimpleEigenvalue_iff (A : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (h : lam ∈ spectrum ℂ A) :
    (IsSemisimpleEigenvalue A lam ↔ geoMult A lam = algMult A lam) ∧
    (¬ IsSemisimpleEigenvalue A lam ↔ geoMult A lam ≠ algMult A lam) := by
  have _ := h
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `l10:def:hurwitzschur` A square matrix `A` is Hurwitz if every eigenvalue has `Re λ < 0`, and
Schur (Schur stable) if every eigenvalue has `|λ| < 1`.
DECISION: the `IsHurwitz` and the `IsSchur`, for real `A`. -/
theorem isHurwitz_isSchur_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    (IsHurwitz A ↔ ∀ lam ∈ spectrum ℂ (toℂ A), lam.re < 0) ∧
    (IsSchur A ↔ ∀ lam ∈ spectrum ℂ (toℂ A), ‖lam‖ < 1) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Helper: `μ ∈ σ(M)` for a `2 × 2` matrix iff `det(μI - M) = 0`, written out. -/
theorem mem_spectrum_fin_two_iff {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    μ ∈ spectrum K M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_two]
  simp

/-- Helper: the complex spectrum of a real `2 × 2` matrix whose characteristic polynomial factors
as `(s - a)(s - b)` over `ℂ`. -/
theorem spectrum_toℂ_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℂ)
    (h : ∀ μ : ℂ, (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - a) * (μ - b)) :
    spectrum ℂ (toℂ M) = {a, b} := by
  ext μ
  rw [mem_spectrum_fin_two_iff]
  simp only [toℂ, map_apply, h, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Helper (no book label, l21:ex:cart, Ch. 25): a real `2 × 2` matrix with trace `2α/β` and
determinant `(α² + γ)/β²`, `γ ≥ 0`, has the eigenvalues `(α ± i√γ)/β`. -/
lemma spectrum_conj_pair (M : Matrix (Fin 2) (Fin 2) ℝ) (α γ β : ℝ) (hβ : β ≠ 0) (hγ : 0 ≤ γ)
    (htr : M 0 0 + M 1 1 = 2 * α / β)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (α ^ 2 + γ) / β ^ 2) :
    spectrum ℂ (toℂ M) = {(α + Complex.I * Real.sqrt γ) / β,
        (α - Complex.I * Real.sqrt γ) / β} := by
  refine spectrum_toℂ_fin_two M _ _ fun μ => ?_
  have htr' : ((M 0 0 : ℝ) : ℂ) + (M 1 1 : ℂ) = 2 * α / β := by exact_mod_cast htr
  have hdet' : ((M 0 0 : ℝ) : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) = (α ^ 2 +
      γ) / β ^ 2 := by
    exact_mod_cast hdet
  have hs : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = γ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  calc (μ - (M 0 0 : ℂ)) * (μ - (M 1 1 : ℂ)) - (M 0 1 : ℂ) * (M 1 0 : ℂ) =
      μ ^ 2 - ((M 0 0 : ℂ) + (M 1 1 : ℂ)) * μ +
        ((M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ)) := by ring
    _ = μ ^ 2 - (2 * α / β) * μ + (α ^ 2 + γ) / β ^ 2 := by rw [htr', hdet']
    _ = _ := by
      field_simp
      linear_combination Complex.I * Complex.I * hs + (γ : ℂ) * Complex.I_mul_I

/-- Helper (no book label, l21:ex:cart, Ch. 25): `|(α ± i√γ)/β| = √(α² + γ)/|β|`. -/
lemma norm_conj_pair (α γ β : ℝ) (hγ : 0 ≤ γ) :
    ‖((α : ℂ) + Complex.I * Real.sqrt γ) / β‖ = Real.sqrt (α ^ 2 + γ) / |β| ∧
      ‖((α : ℂ) - Complex.I * Real.sqrt γ) / β‖ = Real.sqrt (α ^ 2 + γ) / |β| := by
  have h1 : ((α : ℂ) + Complex.I * Real.sqrt γ) = (α : ℂ) + (Real.sqrt γ : ℝ) * Complex.I := by
    ring
  have h2 : ((α : ℂ) - Complex.I * Real.sqrt γ) = (α : ℂ) + ((-Real.sqrt γ : ℝ)) * Complex.I := by
    push_cast; ring
  rw [norm_div, norm_div, h1, h2, Complex.norm_add_mul_I, Complex.norm_add_mul_I, neg_sq,
    Real.sq_sqrt hγ, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨rfl, rfl⟩

/-- Dictionary entry `IsConjClosed` (book l17:thm:placement, defined in the prose before it;
module `Foundations/Spectrum`): the list `μ₁, …, μ_k` of complex numbers, read as a multiset, is
conjugate-closed: it contains `μ̄` with the same multiplicity whenever it contains `μ`, i.e. the
multiset `{μ̄₁, …, μ̄_k}` equals `{μ₁, …, μ_k}`.
DECISION: a multiset is given as a list `Fin k → ℂ` (approved `conv-eigenvalue-lists`, "with
repetition"); the order of the list plays no role. -/
def IsConjClosed {k : ℕ} (μ : Fin k → ℂ) : Prop :=
  Multiset.map (starRingEnd ℂ) (Finset.univ.val.map μ) = Finset.univ.val.map μ

/-- Helper (no book label, l10:thm:marginal): `μ` is semisimple iff its generalized eigenspace
is its eigenspace. -/
lemma isSemisimpleEigenvalue_iff_maxGenEigenspace (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    IsSemisimpleEigenvalue M μ ↔
      Module.End.maxGenEigenspace M.mulVecLin μ = Module.End.eigenspace M.mulVecLin μ := by
  have h1 : algMult M μ = Module.finrank ℂ (Module.End.maxGenEigenspace M.mulVecLin μ) := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]; rfl
  have h2 : geoMult M μ = Module.finrank ℂ (Module.End.eigenspace M.mulVecLin μ) := by
    rw [geoMult, ker_sub_smul_one_eq_eigenspace]
  have hle : Module.End.eigenspace M.mulVecLin μ ≤ Module.End.maxGenEigenspace M.mulVecLin μ :=
    Module.End.eigenspace_le_maxGenEigenspace
  rw [IsSemisimpleEigenvalue, h1, h2]
  exact ⟨fun h => (Submodule.eq_of_le_of_finrank_eq hle h).symm, fun h => by rw [h]⟩

/-- Helper (no book label, l10:thm:marginal): a defective eigenvalue `μ` has a vector `w` with
`(M - μI)²w = 0` and `(M - μI)w ≠ 0`. -/
lemma exists_defective_vec (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ)
    (h : ¬ IsSemisimpleEigenvalue M μ) :
    ∃ w : Fin n → ℂ, (M - μ • 1) ^ 2 *ᵥ w = 0 ∧ (M - μ • 1) *ᵥ w ≠ 0 := by
  classical
  rw [isSemisimpleEigenvalue_iff_maxGenEigenspace] at h
  have hlt : Module.End.eigenspace M.mulVecLin μ < Module.End.maxGenEigenspace M.mulVecLin μ :=
    lt_of_le_of_ne Module.End.eigenspace_le_maxGenEigenspace (Ne.symm h)
  obtain ⟨v, hv, hve⟩ := IsConcreteLE.exists_of_lt hlt
  rw [Module.End.mem_maxGenEigenspace] at hv
  have hex : ∃ k, (M - μ • 1) ^ k *ᵥ v = 0 := by
    obtain ⟨k, hk⟩ := hv; exact ⟨k, by rwa [pow_sub_smul_apply] at hk⟩
  set m := Nat.find hex
  have hm : (M - μ • 1) ^ m *ᵥ v = 0 := Nat.find_spec hex
  have hmin : ∀ j < m, (M - μ • 1) ^ j *ᵥ v ≠ 0 := fun j hj => Nat.find_min hex hj
  have hv1 : (M - μ • 1) ^ 1 *ᵥ v ≠ 0 := by
    rw [pow_one]; intro h0; apply hve
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    rwa [sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec] at h0
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    apply hv1
    rw [show 1 = (1 - m) + m by omega, pow_add, ← mulVec_mulVec, hm, mulVec_zero]
  refine ⟨(M - μ • 1) ^ (m - 2) *ᵥ v, ?_, ?_⟩
  · rw [mulVec_mulVec, ← pow_add, show 2 + (m - 2) = m by omega, hm]
  · rw [mulVec_mulVec, ← pow_succ', show m - 2 + 1 = m - 1 by omega]
    exact hmin _ (by omega)

/-- Helper (no book label, l10:thm:marginal): along an eigenvector, `e^{tM}w = e^{tμ}w`. -/
lemma exp_smul_mulVec_of_eigen (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : M *ᵥ w = μ • w) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • M) *ᵥ w = Complex.exp (t * μ) • w := by
  rw [exp_smul_mulVec_of_pow_mulVec_eq_zero M μ 1 w
    (by rw [pow_one, sub_mulVec, hw, smul_mulVec, one_mulVec, sub_self]) t]
  simp

/-- Helper (no book label, l10:ex:dt): along an eigenvector, `p(M)w = p(μ)w`. -/
lemma aeval_mulVec_of_mulVec_eq_smul (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) (w : Fin n → ℂ)
    (hw : M *ᵥ w = μ • w) (p : Polynomial ℂ) :
    Polynomial.aeval M p *ᵥ w = p.eval μ • w := by
  have hpow : ∀ k : ℕ, M ^ k *ᵥ w = μ ^ k • w := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hw, smul_smul, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, hpow, Polynomial.eval_monomial, smul_smul]

/-- Helper (no book label, l10:ex:dt): `e^{tM}` is a polynomial in `M`. -/
lemma exists_aeval_eq_exp_smul (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    ∃ p : Polynomial ℂ, Polynomial.aeval M p = NormedSpace.exp (t • M) := by
  set S := Algebra.adjoin ℂ ({M} : Set (Matrix (Fin n) (Fin n) ℂ))
  have hc : IsClosed (S.toSubmodule : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    S.toSubmodule.isClosed_of_finiteDimensional
  have hx : t • M ∈ S := Subalgebra.smul_mem _ (Algebra.subset_adjoin rfl) _
  have hmem : NormedSpace.exp (t • M) ∈ S := by
    refine hc.mem_of_tendsto (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • M)).tendsto_sum_nat
      (Eventually.of_forall fun N => ?_)
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx i) _
  rw [show S = _ from Algebra.adjoin_singleton_eq_range_aeval ℂ M] at hmem
  obtain ⟨p, hp⟩ := hmem
  exact ⟨p, hp⟩

/-- Helper (no book label, l10:ex:dt): the spectral mapping theorem for `e^{AT}`:
`σ(e^{AT}) = {e^{λT} : λ ∈ σ(A)}`. -/
lemma spectrum_toℂ_expm (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    spectrum ℂ (toℂ (expm A T)) =
      (fun lam : ℂ => Complex.exp (lam * T)) '' spectrum ℂ (toℂ A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [spectrum.of_subsingleton, spectrum.of_subsingleton, Set.image_empty]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, hp⟩ := exists_aeval_eq_exp_smul (toℂ A) (T : ℂ)
  rw [toℂ_expm, ← hp, spectrum.map_polynomial_aeval_of_nonempty _ _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  refine Set.image_congr fun lam hlam => ?_
  obtain ⟨w, hw0, hw⟩ :=
    (exists_mulVec_eq_smul_iff_det (toℂ A) lam).2 ((mem_spectrum_iff_det (toℂ A) lam).1 hlam)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  have h1 := aeval_mulVec_of_mulVec_eq_smul _ lam w hw p
  rw [hp, exp_smul_mulVec_of_eigen _ lam w hw T] at h1
  have h2 := congrFun h1 i
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [mul_comm lam]
  exact (mul_right_cancel₀ hi h2).symm

end LinearSystems

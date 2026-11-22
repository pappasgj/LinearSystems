/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib

/-!
# Probability

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 23 statements (`LinearSystemsBook/Ch23.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

open ProbabilityTheory

variable {n m p : ℕ} {Ω : Type*} [MeasureSpace Ω]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `HasFiniteSecondMoments` (book l23:def:randomvector; module
`Foundations/Probability`): every component of the random vector `x` is square integrable,
`E[x_i²] < ∞` (equivalently `E‖x‖₂² < ∞`). `MemLp` includes (a.e.) measurability. -/
def HasFiniteSecondMoments (x : Ω → Fin n → ℝ) : Prop :=
  ∀ i, MemLp (fun ω => x ω i) 2

/-- Dictionary entry `meanVec` (book l23:def:randomvector;
module `Foundations/Probability`): the mean
`μ = E[x]`, entry by entry. -/
noncomputable def meanVec (x : Ω → Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∫ ω, x ω i

/-- Dictionary entry `covMat` (book l23:def:randomvector;
module `Foundations/Probability`): the covariance
`Σ = E[(x - μ)(x - μ)ᵀ]`, entry by entry. -/
noncomputable def covMat (x : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)

/-- Dictionary entry `secondMomentMat` (book l23:def:randomvector;
module `Foundations/Probability`): the
second-moment matrix `M = E[xxᵀ]`, entry by entry. -/
noncomputable def secondMomentMat (x : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, x ω i * x ω j

/-- Dictionary entry `crossCovMat` (book l23:def:independent;
module `Foundations/Probability`): the
cross-covariance `E[(x - μ_x)(y - μ_y)ᵀ]`; `x`, `y` are uncorrelated when it is `0`. -/
noncomputable def crossCovMat {p : ℕ} (x : Ω → Fin n → ℝ) (y : Ω → Fin p → ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j => ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j)

theorem HasFiniteSecondMoments.integrable [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (i : Fin n) :
    Integrable (fun ω => x ω i) := (hx i).integrable one_le_two

theorem HasFiniteSecondMoments.centered [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (i : Fin n) (c : ℝ) :
    MemLp (fun ω => x ω i - c) 2 := (hx i).sub (memLp_const c)

/-- `E[(f - a)(g - b)]` for square-integrable `f, g`. -/
theorem integral_centered_mul [IsProbabilityMeasure (volume : Measure Ω)] {f g : Ω → ℝ}
    (hf : MemLp f 2) (hg : MemLp g 2) (a b : ℝ) :
    ∫ ω, (f ω - a) * (g ω - b) = (∫ ω, f ω * g ω) - a * (∫ ω, g ω) - b * (∫ ω, f ω) + a * b := by
  have h1 := hf.integrable one_le_two
  have h2 := hg.integrable one_le_two
  have h12 : Integrable (fun ω => f ω * g ω) := hf.integrable_mul hg
  have : (fun ω => (f ω - a) * (g ω - b)) =
      fun ω => f ω * g ω - a * g ω - b * f ω + a * b := by funext ω; ring
  have i1 : Integrable (fun ω => f ω * g ω - a * g ω) := h12.sub (h2.const_mul a)
  have i2 : Integrable (fun ω => f ω * g ω - a * g ω - b * f ω) := i1.sub (h1.const_mul b)
  rw [this, MeasureTheory.integral_add i2 (integrable_const _),
    MeasureTheory.integral_sub i1 (h1.const_mul b), MeasureTheory.integral_sub h12 (h2.const_mul a),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const]
  simp

/-- `vᵀΣv = E[(vᵀ(x - μ))²]`. -/
theorem dot_covMat_mulVec [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    v ⬝ᵥ (covMat x *ᵥ v) = ∫ ω, (∑ i, v i * (x ω i - meanVec x i)) ^ 2 := by
  have hI : ∀ i j, Integrable fun ω =>
      v i * ((x ω i - meanVec x i) * (x ω j - meanVec x j)) * v j := fun i j =>
    (((hx.centered i _).integrable_mul (hx.centered j _)).const_mul (v i)).mul_const (v j)
  have : (fun ω => (∑ i, v i * (x ω i - meanVec x i)) ^ 2) = fun ω =>
      ∑ i, ∑ j, v i * ((x ω i - meanVec x i) * (x ω j - meanVec x j)) * v j := by
    funext ω; rw [sq, Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [this, MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp only [dotProduct, mulVec, covMat, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring

theorem meanVec_dot [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    ∫ ω, v ⬝ᵥ x ω = v ⬝ᵥ meanVec x := by
  simp only [dotProduct]
  rw [MeasureTheory.integral_finsetSum _ fun i _ => (hx.integrable i).const_mul (v i)]
  simp [meanVec, MeasureTheory.integral_const_mul]

theorem HasFiniteSecondMoments.dot [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (a : Fin n → ℝ) :
    MemLp (fun ω => ∑ i, a i * x ω i) 2 := by
  exact memLp_finsetSum Finset.univ fun i _ => (hx i).const_mul (a i)

/-- `E[(aᵀ(x - μ_x))(bᵀ(y - μ_y))] = aᵀ Σ_xy b`. -/
theorem integral_dot_centered_mul [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin p → ℝ}
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) (a : Fin n → ℝ)
    (b : Fin p → ℝ) :
    ∫ ω, (∑ i, a i * (x ω i - meanVec x i)) * (∑ j, b j * (y ω j - meanVec y j)) =
      a ⬝ᵥ (crossCovMat x y *ᵥ b) := by
  have hI : ∀ i j, Integrable fun ω =>
      a i * ((x ω i - meanVec x i) * (y ω j - meanVec y j)) * b j := fun i j =>
    (((hx.centered i _).integrable_mul (hy.centered j _)).const_mul (a i)).mul_const (b j)
  have : (fun ω => (∑ i, a i * (x ω i - meanVec x i)) * (∑ j, b j * (y ω j - meanVec y j))) =
      fun ω => ∑ i, ∑ j, a i * ((x ω i - meanVec x i) * (y ω j - meanVec y j)) * b j := by
    funext ω; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [this, MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  simp only [dotProduct, mulVec, crossCovMat, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]; ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
each component of a vector with finite second moments is integrable. -/
lemma HasFiniteSecondMoments.integrable_apply [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (i : Fin n) :
    Integrable (fun ω => x ω i) := (hx i).integrable one_le_two

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Fx + c` has finite second moments when `x` does. -/
lemma HasFiniteSecondMoments.affine [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) : HasFiniteSecondMoments (fun ω => F *ᵥ x ω + c) := by
  intro i
  simp only [Pi.add_apply, mulVec, dotProduct]
  have h1 : MemLp (fun ω => ∑ k, F i k * x ω k) 2 :=
    memLp_finsetSum _ fun k _ => (hx k).const_mul (F i k)
  exact h1.add (memLp_const (c i))

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`E[Fx + c] = FE[x] + c`. -/
lemma meanVec_affine [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ)
    (c : Fin p → ℝ) : meanVec (fun ω => F *ᵥ x ω + c) = F *ᵥ meanVec x + c := by
  funext i
  simp only [meanVec, Pi.add_apply, mulVec, dotProduct]
  rw [integral_add (integrable_finsetSum _ fun k _ => (hx.integrable_apply k).const_mul _)
    (integrable_const _), integral_finsetSum _ fun k _ => (hx.integrable_apply k).const_mul _]
  simp [MeasureTheory.integral_const_mul]

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Cov(Fx + c, Gy + d) = F Cov(x, y) Gᵀ`. -/
lemma crossCovMat_affine [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ)
    (G : Matrix (Fin q) (Fin m) ℝ) (d : Fin q → ℝ) :
    crossCovMat (fun ω => F *ᵥ x ω + c) (fun ω => G *ᵥ y ω + d) =
      F * crossCovMat x y * Gᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [crossCovMat, meanVec_affine hx, meanVec_affine hy, of_apply, transpose_apply]
  have e : ∀ ω, ((F *ᵥ x ω + c) i - (F *ᵥ meanVec x + c) i) *
      ((G *ᵥ y ω + d) j - (G *ᵥ meanVec y + d) j) =
      ∑ k, ∑ l, F i k * G j l * ((x ω k - meanVec x k) * (y ω l - meanVec y l)) := by
    intro ω
    simp only [Pi.add_apply, add_sub_add_right_eq_sub, mulVec, dotProduct,
      ← Finset.sum_sub_distrib,
      ← mul_sub, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  have hint : ∀ k l, Integrable (fun ω => (x ω k - meanVec x k) * (y ω l - meanVec y l)) :=
    fun k l => ((hx k).sub (memLp_const _)).integrable_mul ((hy l).sub (memLp_const _))
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hint _ l).const_mul _, MeasureTheory.integral_const_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
the cross-covariance is additive in its first argument. -/
lemma crossCovMat_add_left [IsProbabilityMeasure (volume : Measure Ω)]
    {x x' : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hx' : HasFiniteSecondMoments x') (hy : HasFiniteSecondMoments y) :
    crossCovMat (x + x') y = crossCovMat x y + crossCovMat x' y := by
  have hm : meanVec (x + x') = meanVec x + meanVec x' := by
    funext i; simp only [meanVec, Pi.add_apply]
    exact integral_add (hx.integrable_apply i) (hx'.integrable_apply i)
  ext i j
  rw [Matrix.add_apply]
  simp only [crossCovMat, hm, of_apply, Pi.add_apply]
  have hint : ∀ (z : Ω → Fin n → ℝ), HasFiniteSecondMoments z →
      Integrable (fun ω => (z ω i - meanVec z i) * (y ω j - meanVec y j)) :=
    fun z hz => ((hz i).sub (memLp_const _)).integrable_mul ((hy j).sub (memLp_const _))
  rw [← integral_add (hint x hx) (hint x' hx')]
  congr 1; funext ω; ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Cov(y, x) = Cov(x, y)ᵀ`. -/
lemma crossCovMat_comm (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) :
    crossCovMat y x = (crossCovMat x y)ᵀ := by
  ext i j; simp only [crossCovMat, of_apply, transpose_apply]; congr 1; funext ω; ring

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
`Σ_x = Cov(x, x)`. -/
lemma covMat_eq_crossCovMat (x : Ω → Fin n → ℝ) : covMat x = crossCovMat x x := rfl

/-- Helper (no book label, l23:pro:affine, l23:pro:sum, Ch. 24):
independent vectors with finite second moments are uncorrelated. -/
lemma crossCovMat_eq_zero_of_indepFun [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hind : IndepFun x y) : crossCovMat x y = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  simp only [crossCovMat, of_apply]
  have hij : IndepFun (fun ω => x ω i - meanVec x i) (fun ω => y ω j - meanVec y j) :=
    hind.comp (φ := fun v : Fin n → ℝ => v i - meanVec x i)
      (ψ := fun v : Fin m → ℝ => v j - meanVec y j)
      (by fun_prop) (by fun_prop)
  rw [hij.integral_fun_mul_eq_mul_integral ((hx i).sub (memLp_const _)).aestronglyMeasurable
    ((hy j).sub (memLp_const _)).aestronglyMeasurable]
  rw [integral_sub (hx.integrable_apply i) (integrable_const _)]
  simp [meanVec]

/-- Helper (no book label, Ch. 24 moment algebra):
`x + y` has finite second moments when `x`, `y` do. -/
lemma HasFiniteSecondMoments.add' {x y : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) : HasFiniteSecondMoments (fun ω => x ω + y ω) :=
  fun i => (hx i).add (hy i)

/-- Helper (no book label, Ch. 24 moment algebra):
`E[x + y] = E[x] + E[y]`. -/
lemma meanVec_add' [IsProbabilityMeasure (volume : Measure Ω)] {x y : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    meanVec (fun ω => x ω + y ω) = meanVec x + meanVec y := by
  funext i; simp only [meanVec, Pi.add_apply]
  exact integral_add (hx.integrable_apply i) (hy.integrable_apply i)

/-- Helper (no book label, Ch. 24 moment algebra):
`Cov(Fx + c, y) = F Cov(x, y)`. -/
lemma crossCovMat_affine_left [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    crossCovMat (fun ω => F *ᵥ x ω + c) y = F * crossCovMat x y := by
  have := crossCovMat_affine hx hy F c (1 : Matrix (Fin m) (Fin m) ℝ) 0
  simp only [one_mulVec, add_zero, transpose_one, Matrix.mul_one] at this
  exact this

/-- Helper (no book label, Ch. 24 moment algebra):
`Cov(x, Gy + d) = Cov(x, y) Gᵀ`. -/
lemma crossCovMat_affine_right [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (G : Matrix (Fin q) (Fin m) ℝ) (d : Fin q → ℝ) :
    crossCovMat x (fun ω => G *ᵥ y ω + d) = crossCovMat x y * Gᵀ := by
  have := crossCovMat_affine hx hy (1 : Matrix (Fin n) (Fin n) ℝ) 0 G d
  simp only [one_mulVec, add_zero, Matrix.one_mul] at this
  exact this

/-- Helper (no book label, Ch. 24 moment algebra):
additivity of the cross-covariance in its first argument (pointwise sum). -/
lemma crossCovMat_add_left' [IsProbabilityMeasure (volume : Measure Ω)]
    {x x' : Ω → Fin n → ℝ} {y : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hx' : HasFiniteSecondMoments x') (hy : HasFiniteSecondMoments y) :
    crossCovMat (fun ω => x ω + x' ω) y = crossCovMat x y + crossCovMat x' y :=
  crossCovMat_add_left hx hx' hy

/-- Helper (no book label, Ch. 24 moment algebra):
additivity of the cross-covariance in its second argument. -/
lemma crossCovMat_add_right' [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y y' : Ω → Fin m → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (hy' : HasFiniteSecondMoments y') :
    crossCovMat x (fun ω => y ω + y' ω) = crossCovMat x y + crossCovMat x y' := by
  rw [crossCovMat_comm, crossCovMat_add_left' hy hy' hx, transpose_add, ← crossCovMat_comm,
    ← crossCovMat_comm]

/-- Helper (no book label, Ch. 24 moment algebra):
`Σ_{x+y} = Σ_x + Cov(x, y) + Cov(y, x) + Σ_y`. -/
lemma covMat_add' [IsProbabilityMeasure (volume : Measure Ω)] {x y : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) (hy : HasFiniteSecondMoments y) :
    covMat (fun ω => x ω + y ω) = covMat x + crossCovMat x y + crossCovMat y x + covMat y := by
  rw [covMat_eq_crossCovMat, crossCovMat_add_left' hx hy (hx.add' hy),
    crossCovMat_add_right' hx hx hy, crossCovMat_add_right' hy hx hy]
  simp only [covMat_eq_crossCovMat]; abel

/-- Helper (no book label, Ch. 24 moment algebra):
`Σ_xᵀ = Σ_x`. -/
lemma covMat_transpose (x : Ω → Fin n → ℝ) : (covMat x)ᵀ = covMat x :=
  (crossCovMat_comm x x).symm

/-- Helper (no book label, Ch. 24 moment algebra):
a covariance matrix is positive semidefinite. -/
lemma covMat_posSemidef [IsProbabilityMeasure (volume : Measure Ω)] {x : Ω → Fin n → ℝ}
    (hx : HasFiniteSecondMoments x) : (covMat x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using covMat_transpose x
  · simp only [star_trivial]
    have h := crossCovMat_affine hx hx (Matrix.of fun (_ : Fin 1) j => v j) 0
      (Matrix.of fun (_ : Fin 1) j => v j) 0
    have h00 := congrFun (congrFun h 0) 0
    have hl : (Matrix.of fun (_ : Fin 1) j => v j) * crossCovMat x x *
        (Matrix.of fun (_ : Fin 1) j => v j)ᵀ = Matrix.of fun _ _ => v ⬝ᵥ (covMat x *ᵥ v) := by
      ext a b
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      simp only [of_apply, transpose_apply, dotProduct, mulVec, covMat_eq_crossCovMat,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hl] at h00
    simp only [of_apply] at h00
    rw [← h00]
    simp only [crossCovMat, of_apply]
    exact integral_nonneg fun ω => mul_self_nonneg _

/-- Helper (no book label, Ch. 23 moment results):
`Cov(x, y)ᵢⱼ = E[xᵢyⱼ] - μ_{x,i}μ_{y,j}`. -/
lemma crossCovMat_apply_eq_sub [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} {y : Ω → Fin p → ℝ} (hx : HasFiniteSecondMoments x)
    (hy : HasFiniteSecondMoments y) (i : Fin n) (j : Fin p) :
    crossCovMat x y i j = (∫ ω, x ω i * y ω j) - meanVec x i * meanVec y j :=
  covariance_eq_sub (hx i) (hy j)

/-- Helper (no book label, Ch. 23 moment results):
`E[xxᵀ] = Σ_x + μμᵀ`. -/
lemma secondMomentMat_eq_covMat_add [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) :
    secondMomentMat x = covMat x + vecMulVec (meanVec x) (meanVec x) := by
  ext i j
  rw [Matrix.add_apply, covMat_eq_crossCovMat, crossCovMat_apply_eq_sub hx hx]
  simp [secondMomentMat, vecMulVec_apply]

/-- Helper (no book label, Ch. 23 moment results):
`vᵀΣ_xv = E[(vᵀx - E[vᵀx])²]`. -/
lemma dotProduct_covMat_mulVec [IsProbabilityMeasure (volume : Measure Ω)]
    {x : Ω → Fin n → ℝ} (hx : HasFiniteSecondMoments x) (v : Fin n → ℝ) :
    v ⬝ᵥ (covMat x *ᵥ v) = ∫ ω, (v ⬝ᵥ x ω - ∫ ω', v ⬝ᵥ x ω') ^ 2 := by
  have h := crossCovMat_affine hx hx (Matrix.of fun (_ : Fin 1) j => v j) 0
    (Matrix.of fun (_ : Fin 1) j => v j) 0
  have h00 := congrFun (congrFun h 0) 0
  have hl : (Matrix.of fun (_ : Fin 1) j => v j) * crossCovMat x x *
      (Matrix.of fun (_ : Fin 1) j => v j)ᵀ = Matrix.of fun _ _ => v ⬝ᵥ (covMat x *ᵥ v) := by
    ext a b
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    simp only [of_apply, transpose_apply, dotProduct, mulVec, covMat_eq_crossCovMat,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hl] at h00
  simp only [of_apply] at h00
  rw [← h00]
  simp only [crossCovMat, of_apply, pow_two, meanVec, add_zero]
  rfl

/-- `l23:def:randomvector` A random vector in `ℝⁿ` has finite second moments if
`E[‖x‖₂²] = ∑ᵢ E[xᵢ²] < ∞`; then its mean, covariance and second-moment matrix are
`μ = E[x]`, `Σ = E[(x - μ)(x - μ)ᵀ]`, `M = E[xxᵀ]`, entry by entry.
DECISION: a random vector is a measurable `x : Ω → ℝⁿ`; "finite second moments" is the
`HasFiniteSecondMoments` (each component in `L²`), stated equivalent to integrability of `‖x‖₂²`
with `E‖x‖₂² = ∑ᵢ E[xᵢ²]`; `μ`, `Σ`, `M` are the `meanVec`, `covMat`, `secondMomentMat`,
stated as their entrywise unfoldings. -/
theorem hasFiniteSecondMoments_spec [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : Measurable x) :
    (HasFiniteSecondMoments x ↔ Integrable (fun ω => x ω ⬝ᵥ x ω)) ∧
    (HasFiniteSecondMoments x → ∫ ω, x ω ⬝ᵥ x ω = ∑ i, ∫ ω, x ω i ^ 2) ∧
    (∀ i, meanVec x i = ∫ ω, x ω i) ∧
    (∀ i j, covMat x i j = ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) ∧
    (∀ i j, secondMomentMat x i j = ∫ ω, x ω i * x ω j) := by
  have hdot : ∀ ω, x ω ⬝ᵥ x ω = ∑ i, x ω i ^ 2 := fun ω => by
    simp [dotProduct, sq]
  have hmi : ∀ i, Measurable fun ω => x ω i := fun i => (measurable_pi_apply i).comp _hx
  refine ⟨⟨fun h => ?_, fun h i => ?_⟩, fun h => ?_, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩
  · simp_rw [hdot]
    exact integrable_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq
      (hmi i).aestronglyMeasurable).1 (h i)
  · rw [memLp_two_iff_integrable_sq (hmi i).aestronglyMeasurable]
    refine h.mono' ((hmi i).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdot]
    exact Finset.single_le_sum (f := fun j => x ω j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  · simp_rw [hdot]
    exact MeasureTheory.integral_finsetSum _ fun i _ => (memLp_two_iff_integrable_sq
      (hmi i).aestronglyMeasurable).1 (h i)

/-- `l23:pro:covariance` For a random vector with finite second moments, mean `μ`, covariance `Σ`
and second-moment matrix `M`: (i) `M = Σ + μμᵀ`, so `M = Σ` when `μ = 0`; (ii) `Σ`, `M` are
symmetric and positive semidefinite, and `vᵀΣv = var(vᵀx)` for every `v`; (iii) `Σ = 0` iff
`x = μ` with probability one. -/
theorem covMat_eq_secondMoment_sub [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) :
    let μ := meanVec x
    let S := covMat x
    let M := secondMomentMat x
    M = S + vecMulVec μ μ ∧ (μ = 0 → M = S) ∧
    Sᵀ = S ∧ Mᵀ = M ∧ S.PosSemidef ∧ M.PosSemidef ∧
    (∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume) ∧
    (S = 0 ↔ ∀ᵐ ω, x ω = μ) := by
  intro μ S M
  have hMS : M = S + vecMulVec μ μ := by
    ext i j
    change ∫ ω, x ω i * x ω j = (∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) +
      meanVec x i * meanVec x j
    rw [integral_centered_mul (_hx i) (_hx j)]
    simp only [meanVec]; ring
  have hSt : Sᵀ = S := by
    ext i j; simp only [S, covMat, transpose_apply, of_apply]; simp_rw [mul_comm]
  have hSpsd : S.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [IsHermitian] using hSt) fun v => ?_
    simp only [star_trivial]
    rw [dot_covMat_mulVec _hx]; exact MeasureTheory.integral_nonneg fun ω => sq_nonneg _
  have hvar : ∀ v : Fin n → ℝ, v ⬝ᵥ (S *ᵥ v) = variance (fun ω => v ⬝ᵥ x ω) volume := by
    intro v
    have hmeas : AEMeasurable (fun ω => v ⬝ᵥ x ω) := by
      simp only [dotProduct]
      exact Finset.aemeasurable_fun_sum _ fun i _ =>
        ((_hx i).aestronglyMeasurable.aemeasurable.const_mul (v i))
    rw [variance_eq_integral hmeas, meanVec_dot _hx, dot_covMat_mulVec _hx]
    congr 1; funext ω
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  refine ⟨hMS, fun h => by rw [hMS, h]; simp, hSt, ?_, hSpsd, ?_, hvar, ?_⟩
  · rw [hMS, transpose_add, hSt]; congr 1; ext i j; simp [vecMulVec_apply, mul_comm]
  · rw [hMS]; exact hSpsd.add (by simpa using posSemidef_vecMulVec_self_star μ)
  · constructor
    · intro h0
      have hi : ∀ i, ∀ᵐ ω, x ω i = μ i := by
        intro i
        have hz : ∫ ω, (x ω i - μ i) ^ 2 = 0 := by
          have := congrFun (congrFun h0 i) i
          simpa [S, covMat, sq] using this
        have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (x ω i - μ i))
          ((memLp_two_iff_integrable_sq (_hx.centered i _).aestronglyMeasurable).1
            (_hx.centered i _))).1 hz
        filter_upwards [this] with ω hω
        simpa [sub_eq_zero] using hω
      filter_upwards [ae_all_iff.2 hi] with ω hω
      funext i; exact hω i
    · intro h
      ext i j
      change ∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j) = 0
      rw [integral_eq_zero_of_ae]
      filter_upwards [h] with ω hω
      simp [hω, μ]

/-- `l23:pro:affine` If `x` has finite second moments, mean `μ` and covariance `Σ`, and
`y = Fx + c` with deterministic `F ∈ ℝ^{p×n}`, `c ∈ ℝᵖ`, then `y` has finite second moments, mean
`Fμ + c` and covariance `FΣFᵀ`. -/
theorem meanVec_covMat_affine [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (F : Matrix (Fin p) (Fin n) ℝ) (c : Fin p → ℝ) :
    let y : Ω → Fin p → ℝ := fun ω => F *ᵥ x ω + c
    HasFiniteSecondMoments y ∧ meanVec y = F *ᵥ meanVec x + c ∧
      covMat y = F * covMat x * Fᵀ := by
  intro y
  have hyi : ∀ ω i, y ω i = (∑ k, F i k * x ω k) + c i := fun ω i => by
    simp [y, mulVec, dotProduct]
  have hy : HasFiniteSecondMoments y := fun i => by
    simp_rw [hyi]; exact (_hx.dot (F i)).add (memLp_const _)
  have hmean : meanVec y = F *ᵥ meanVec x + c := by
    funext i
    simp only [meanVec, hyi]
    rw [MeasureTheory.integral_add ((_hx.dot (F i)).integrable one_le_two) (integrable_const _),
      MeasureTheory.integral_finsetSum _ fun k _ => (_hx.integrable k).const_mul _]
    simp [mulVec, dotProduct, MeasureTheory.integral_const_mul, meanVec]
  refine ⟨hy, hmean, ?_⟩
  ext i j
  have hc : ∀ ω i, y ω i - meanVec y i = ∑ k, F i k * (x ω k - meanVec x k) := fun ω i => by
    rw [hyi, hmean]; simp [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  change ∫ ω, (y ω i - meanVec y i) * (y ω j - meanVec y j) = _
  simp_rw [hc]
  rw [integral_dot_centered_mul _hx _hx]
  simp only [dotProduct, mulVec, crossCovMat, of_apply, mul_comm, Finset.mul_sum, covMat,
    Matrix.mul_apply, transpose_apply, mul_left_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  congr 3; funext ω; ring

/-- `l23:pro:trace` For `x` with finite second moments, mean `μ`, covariance `Σ`, second-moment
matrix `M`, and `P = Pᵀ`: `E[xᵀPx] = Tr(PM) = Tr(PΣ) + μᵀPμ`; in particular `E[xᵀPx] = Tr(PΣ)` when
`μ = 0`. -/
theorem expectation_quadratic_trace [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (P : Matrix (Fin n) (Fin n) ℝ) (_hP : Pᵀ = P) :
    ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) ∧
    trace (P * secondMomentMat x) = trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) ∧
    (meanVec x = 0 → ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * covMat x)) := by
  have hI : ∀ i j, Integrable fun ω => x ω i * (P i j * x ω j) := fun i j =>
    by simpa [mul_left_comm] using ((_hx i).integrable_mul (_hx j)).const_mul (P i j)
  have h1 : ∫ ω, x ω ⬝ᵥ (P *ᵥ x ω) = trace (P * secondMomentMat x) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
    simp only [trace, diag, Matrix.mul_apply, secondMomentMat, of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => hI i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext ω; ring
  have h2 : trace (P * secondMomentMat x) =
      trace (P * covMat x) + meanVec x ⬝ᵥ (P *ᵥ meanVec x) := by
    rw [(covMat_eq_secondMoment_sub x _hx).1, Matrix.mul_add, trace_add]
    congr 1
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun _hP j) i
    simp only [transpose_apply] at this
    rw [← this]; ring
  exact ⟨h1, h2, fun h => by rw [h1, h2, h]; simp⟩

/-- `l23:def:independent` Random vectors `x ∈ ℝⁿ`, `y ∈ ℝᵖ` are independent if
`Pr(x ∈ S, y ∈ T) = Pr(x ∈ S)Pr(y ∈ T)` for all Borel `S`, `T`; a family `x⁽¹⁾, x⁽²⁾, …` is
independent if every finite subfamily satisfies the product rule. `x`, `y` are uncorrelated if the
cross-covariance `E[(x - μ_x)(y - μ_y)ᵀ]` vanishes, i.e. `E[xyᵀ] = μ_xμ_yᵀ`.
DECISION: independence is Mathlib's `IndepFun` / `iIndepFun` (stated equivalent to the product
rules, for measurable vectors); the cross-covariance is the `crossCovMat`; the equivalence
with `E[xyᵀ] = μ_xμ_yᵀ` is stated for finite second moments. -/
theorem independent_spec [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ) (y : Ω → Fin p → ℝ) (_hx : Measurable x) (_hy : Measurable y) :
    (IndepFun x y ↔ ∀ S T, MeasurableSet S → MeasurableSet T →
      volume (x ⁻¹' S ∩ y ⁻¹' T) = volume (x ⁻¹' S) * volume (y ⁻¹' T)) ∧
    (∀ f : ℕ → Ω → Fin n → ℝ, (∀ k, Measurable (f k)) →
      (iIndepFun f ↔ ∀ (s : Finset ℕ) (S : ℕ → Set (Fin n → ℝ)), (∀ k, MeasurableSet (S k)) →
        volume (⋂ k ∈ s, f k ⁻¹' S k) = ∏ k ∈ s, volume (f k ⁻¹' S k))) ∧
    (∀ i j, crossCovMat x y i j = ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j)) ∧
    (HasFiniteSecondMoments x → HasFiniteSecondMoments y →
      (crossCovMat x y = 0 ↔
        Matrix.of (fun i j => ∫ ω, x ω i * y ω j) = vecMulVec (meanVec x) (meanVec y))) := by
  refine ⟨indepFun_iff_measure_inter_preimage_eq_mul, fun f _ => ?_, fun _ _ => rfl,
    fun hx hy => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    refine ⟨fun h s S hS => h s fun k _ => hS k, fun h s S hS => ?_⟩
    classical
    have := h s (fun k => if k ∈ s then S k else Set.univ) fun k => by
      by_cases hk : k ∈ s <;> simp [hk, hS k]
    calc volume (⋂ k ∈ s, f k ⁻¹' S k)
        = volume (⋂ k ∈ s, f k ⁻¹' (if k ∈ s then S k else Set.univ)) := by
          congr 1; refine Set.iInter_congr fun k => Set.iInter_congr fun hk => ?_; simp [hk]
      _ = _ := this
      _ = _ := Finset.prod_congr rfl fun k hk => by simp [hk]
  · have hc : ∀ i j, crossCovMat x y i j =
        (∫ ω, x ω i * y ω j) - meanVec x i * meanVec y j := fun i j => by
      change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = _
      rw [integral_centered_mul (hx i) (hy j)]; simp only [meanVec]; ring
    constructor
    · intro h; ext i j
      have := hc i j; rw [h] at this
      change (0 : ℝ) = _ at this
      change (∫ ω, x ω i * y ω j) = meanVec x i * meanVec y j; linarith
    · intro h; ext i j
      have := congrFun (congrFun h i) j
      change (∫ ω, x ω i * y ω j) = meanVec x i * meanVec y j at this
      change crossCovMat x y i j = 0
      rw [hc, this]; simp

/-- `l23:pro:sum` If `x, y ∈ ℝⁿ` (finite second moments) are uncorrelated, `x + y` has mean
`μ_x + μ_y` and covariance `Σ_x + Σ_y`; in particular when `x`, `y` are independent. -/
theorem covMat_add_of_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)] (x y : Ω → Fin n → ℝ)
    (_hx : HasFiniteSecondMoments x) (_hy : HasFiniteSecondMoments y) :
    (crossCovMat x y = 0 →
      meanVec (x + y) = meanVec x + meanVec y ∧ covMat (x + y) = covMat x + covMat y) ∧
    (IndepFun x y → crossCovMat x y = 0) := by
  have hmean : meanVec (x + y) = meanVec x + meanVec y := by
    funext i
    simp only [meanVec, Pi.add_apply]
    exact MeasureTheory.integral_add (_hx.integrable i) (_hy.integrable i)
  refine ⟨fun h0 => ⟨hmean, ?_⟩, fun hind => ?_⟩
  · ext i j
    have h1 := congrFun (congrFun h0 i) j
    have h2 := congrFun (congrFun h0 j) i
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = 0 at h1
    change ∫ ω, (x ω j - meanVec x j) * (y ω i - meanVec y i) = 0 at h2
    change ∫ ω, ((x + y) ω i - meanVec (x + y) i) * ((x + y) ω j - meanVec (x + y) j) =
      (∫ ω, (x ω i - meanVec x i) * (x ω j - meanVec x j)) +
        ∫ ω, (y ω i - meanVec y i) * (y ω j - meanVec y j)
    rw [hmean]
    have e : (fun ω => ((x + y) ω i - (meanVec x + meanVec y) i) *
        ((x + y) ω j - (meanVec x + meanVec y) j)) = fun ω =>
        ((x ω i - meanVec x i) * (x ω j - meanVec x j) +
          (y ω i - meanVec y i) * (y ω j - meanVec y j)) +
        ((x ω i - meanVec x i) * (y ω j - meanVec y j) +
          (x ω j - meanVec x j) * (y ω i - meanVec y i)) := by
      funext ω; simp only [Pi.add_apply]; ring
    have ixx : Integrable fun ω => (x ω i - meanVec x i) * (x ω j - meanVec x j) :=
      (_hx.centered i _).integrable_mul (_hx.centered j _)
    have iyy : Integrable fun ω => (y ω i - meanVec y i) * (y ω j - meanVec y j) :=
      (_hy.centered i _).integrable_mul (_hy.centered j _)
    have ixy : Integrable fun ω => (x ω i - meanVec x i) * (y ω j - meanVec y j) :=
      (_hx.centered i _).integrable_mul (_hy.centered j _)
    have iyx : Integrable fun ω => (x ω j - meanVec x j) * (y ω i - meanVec y i) :=
      (_hx.centered j _).integrable_mul (_hy.centered i _)
    rw [e, MeasureTheory.integral_add (f := fun ω => (x ω i - meanVec x i) * (x ω j - meanVec x j) +
        (y ω i - meanVec y i) * (y ω j - meanVec y j))
      (g := fun ω => (x ω i - meanVec x i) * (y ω j - meanVec y j) +
        (x ω j - meanVec x j) * (y ω i - meanVec y i)) (ixx.add iyy) (ixy.add iyx),
      MeasureTheory.integral_add ixx iyy,
      MeasureTheory.integral_add ixy iyx]
    rw [h1, h2]; ring
  · ext i j
    change ∫ ω, (x ω i - meanVec x i) * (y ω j - meanVec y j) = 0
    have hij : IndepFun (fun ω => x ω i - meanVec x i) (fun ω => y ω j - meanVec y j) :=
      hind.comp ((measurable_pi_apply i).sub_const _) ((measurable_pi_apply j).sub_const _)
    have := hij.integral_mul_eq_mul_integral (_hx.centered i _).aestronglyMeasurable
      (_hy.centered j _).aestronglyMeasurable
    simp only [Pi.mul_apply] at this
    rw [this, MeasureTheory.integral_sub (_hx.integrable i) (integrable_const _)]
    simp [meanVec]

/-- `l23:pro:substitution` Let `x ∈ ℝⁿ`, `w ∈ ℝᵖ` be independent and `g : ℝⁿ × ℝᵖ → ℝ` with
`E|g(x, w)| < ∞`, and `h(z) = E[g(z, w)]`. Then `E[g(x, w)] = E[h(x)]`.
DECISION: `x`, `w` measurable (random vectors) and `g` Borel measurable, so that `g(x, w)` is a
random variable; `E|g(x, w)| < ∞` is integrability. -/
theorem expectation_substitution_indep [IsProbabilityMeasure (volume : Measure Ω)] {p : ℕ}
    (x : Ω → Fin n → ℝ)
    (w : Ω → Fin p → ℝ) (_hx : Measurable x) (_hw : Measurable w) (_hind : IndepFun x w)
    (g : (Fin n → ℝ) × (Fin p → ℝ) → ℝ) (_hg : Measurable g)
    (_hint : Integrable (fun ω => g (x ω, w ω))) :
    let h : (Fin n → ℝ) → ℝ := fun z => ∫ ω, g (z, w ω)
    ∫ ω, g (x ω, w ω) = ∫ ω, h (x ω) := by
  intro h
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map _hx.aemeasurable _hw.aemeasurable).1 _hind
  have hxw : Measurable fun ω => (x ω, w ω) := _hx.prodMk _hw
  have hgi : Integrable g ((Measure.map x volume).prod (Measure.map w volume)) := by
    rw [← hlaw]; exact (integrable_map_measure _hg.aestronglyMeasurable hxw.aemeasurable).2 _hint
  have hh : ∀ z, h z = ∫ v, g (z, v) ∂(Measure.map w volume) := fun z =>
    (integral_map (f := fun v => g (z, v)) _hw.aemeasurable
      (_hg.comp measurable_prodMk_left).aestronglyMeasurable).symm
  have hhi : Integrable h (Measure.map x volume) := by
    have := hgi.integral_prod_left
    simp_rw [← hh] at this; exact this
  calc ∫ ω, g (x ω, w ω) = ∫ q, g q ∂(Measure.map (fun ω => (x ω, w ω)) volume) := by
        rw [integral_map hxw.aemeasurable _hg.aestronglyMeasurable]
    _ = ∫ z, ∫ v, g (z, v) ∂(Measure.map w volume) ∂(Measure.map x volume) := by
        rw [hlaw, integral_prod _ hgi]
    _ = ∫ z, h z ∂(Measure.map x volume) := by simp_rw [hh]
    _ = ∫ ω, h (x ω) := integral_map _hx.aemeasurable hhi.aestronglyMeasurable

/-- Dictionary entry `gaussianPdf` (book l24:def:gaussian; module `Foundations/Probability`):
the density
`(2π)^{-n/2} (det Σ)^{-1/2} exp(-½ (v - μ)ᵀ Σ⁻¹ (v - μ))` of `𝒩(μ, Σ)` on `ι → ℝ`, `n = |ι|`. -/
noncomputable def gaussianPdf {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ))))

/-- Dictionary entry `gaussianMeasure` (book l24:def:gaussian;
module `Foundations/Probability`): the law `𝒩(μ, Σ)`, Lebesgue measure on `ι → ℝ` with density
`gaussianPdf μ Σ`. -/
noncomputable def gaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  volume.withDensity fun v => ENNReal.ofReal (gaussianPdf μ S v)

/-- Dictionary entry `IsGaussianVec` (book l24:def:gaussian; module `Foundations/Probability`):
`x ~ 𝒩(μ, Σ)`: `Σ = Σᵀ > 0`, `x` is measurable, and its law is `gaussianMeasure μ Σ`. -/
def IsGaussianVec {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Ω → ι → ℝ) (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Prop :=
  Sᵀ = S ∧ S.PosDef ∧ Measurable x ∧ volume.map x = gaussianMeasure μ S

/-- Dictionary entry `gaussianMeasurePSD` (book: the remark after l24:thm:affine; module
`Foundations/Probability`): the law of `𝒩(μ, Σ)` for `Σ ≥ 0`, possibly degenerate (no density when
`Σ` is singular): Mathlib's `multivariateGaussian` (the image of the standard Gaussian under
`v ↦ μ + Σ^{1/2} v`), moved from `EuclideanSpace ℝ ι` to `ι → ℝ`. Meaningful for `Σ ≥ 0` (it is
the point mass at `μ` otherwise; every use assumes `Σ ≥ 0`). -/
noncomputable def gaussianMeasurePSD {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 μ) S).map WithLp.ofLp

/-- Dictionary entry `IsGaussianVecPSD` (book: the remark after l24:thm:affine; module
`Foundations/Probability`): `x ~ 𝒩(μ, Σ)` in the extended sense for `Σ ≥ 0`, possibly
degenerate: `Σ = Σᵀ ≥ 0` and `x = μ + Gw` for some `G ∈ ℝ^{|ι|×k}` with `GGᵀ = Σ` and some
standard `w ~ 𝒩(0, I_k)` on the same probability space.
DECISION: the book's remark extends `𝒩(μ, Σ)` to `Σ ≥ 0`; Ch. 25–26 use this sense. `x = μ + Gw`
holds for every outcome `ω`; `k` is arbitrary. -/
def IsGaussianVecPSD {ι : Type*} [Fintype ι] [DecidableEq ι] (x : Ω → ι → ℝ) (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Prop :=
  Sᵀ = S ∧ S.PosSemidef ∧ ∃ (k : ℕ) (G : Matrix ι (Fin k) ℝ) (w : Ω → Fin k → ℝ),
    G * Gᵀ = S ∧ IsGaussianVec w 0 1 ∧ ∀ ω, x ω = μ + G *ᵥ w ω

/-- `l24:def:gaussian` For `μ ∈ ℝⁿ` and `Σ = Σᵀ > 0`, `x ~ 𝒩(μ, Σ)` if it has the density
`p_x(v) = (2π)^{-n/2}(det Σ)^{-1/2} exp(-½(v - μ)ᵀΣ⁻¹(v - μ))`; `w ~ 𝒩(0, I)` is standard.
DECISION: the `IsGaussianVec x μ Σ` (`x` measurable with law `gaussianMeasure μ Σ`, Lebesgue
measure with density `gaussianPdf μ Σ`), stated as its unfolding; standard is
`IsGaussianVec w 0 1`. -/
theorem isGaussianVec_spec (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVec x μ S ↔ Sᵀ = S ∧ S.PosDef ∧ Measurable x ∧
      volume.map x = volume.withDensity fun v => ENNReal.ofReal (gaussianPdf μ S v)) ∧
    ∀ v, gaussianPdf μ S v = (2 * Real.pi) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * ((v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)))) := by
  refine ⟨Iff.rfl, fun v => ?_⟩
  simp only [gaussianPdf, Fintype.card_fin]

set_option backward.isDefEq.respectTransparency false in
/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
Fubini–Tonelli for a product of functions of separate coordinates. -/
lemma lintegral_fin_nat_prod_eq_prod {n : ℕ} {μ : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → ℝ, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n n_ih =>
      calc
        _ = ∫⁻ x : ℝ × (Fin n → ℝ), f 0 x.1 * ∏ i : Fin n, f (Fin.succ i) (x.2 i)
            ∂((μ 0).prod (Measure.pi (fun i ↦ μ i.succ))) := by
          rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
            (MeasurableEquiv.measurableEmbedding _)]
          simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
            Fin.zero_succAbove, cast_eq, Fin.cons_zero]
        _ = (∫⁻ x, f 0 x ∂μ 0) * ∏ i : Fin n, ∫⁻ x, f (Fin.succ i) x ∂(μ i.succ) := by
          rw [← n_ih (fun i => f i.succ) (fun i => hf _),
            ← lintegral_prod_mul (hf 0).aemeasurable (Finset.measurable_prod _ fun i _ =>
              (hf i.succ).comp (measurable_pi_apply i)).aemeasurable]
        _ = ∏ i, ∫⁻ x, f i x ∂(μ i) := by rw [Fin.prod_univ_succ]

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
a product of measures with densities has the product density. -/
lemma pi_withDensity_eq {n : ℕ} (f : Fin n → ℝ → ENNReal) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (volume.withDensity (f i))] :
    Measure.pi (fun i => volume.withDensity (f i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i, f i (x i)) := by
  refine (Measure.pi_eq fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  rw [lintegral_fin_nat_prod_eq_prod f hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the standard Gaussian density is a product of standard normal densities. -/
lemma gaussianPdf_zero_one (n : ℕ) (v : Fin n → ℝ) :
    gaussianPdf (0 : Fin n → ℝ) 1 v = ∏ i, gaussianPDFReal 0 1 (v i) := by
  simp only [gaussianPdf, det_one, Real.one_rpow, mul_one, inv_one, one_mulVec, sub_zero,
    gaussianPDFReal, NNReal.coe_one, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Real.exp_sum]
  congr 1
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  · congr 1
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
`𝒩(0, I)` is the product of `n` standard normal laws. -/
lemma gaussianMeasure_zero_one (n : ℕ) :
    gaussianMeasure (0 : Fin n → ℝ) 1 = Measure.pi (fun _ => gaussianReal 0 1) := by
  have hg : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by
    rw [← hg]; infer_instance
  simp_rw [hg]
  rw [pi_withDensity_eq (fun _ => gaussianPDF 0 1) (fun _ => measurable_gaussianPDF 0 1),
    gaussianMeasure]
  congr 1
  funext v
  rw [gaussianPdf_zero_one, ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _]
  rfl

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the density of `𝒩(μ, GGᵀ)` in terms of the standard density. -/
lemma gaussianPdf_affine {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (μ v : Fin n → ℝ) :
    gaussianPdf μ (G * Gᵀ) v = |(G.det)⁻¹| * gaussianPdf 0 1 (G⁻¹ *ᵥ (v - μ)) := by
  have hd : G.det ≠ 0 := hG.ne_zero
  have hdet : (G * Gᵀ).det ^ (-(1 : ℝ) / 2) = |(G.det)⁻¹| := by
    rw [det_mul, det_transpose, ← sq, ← sq_abs, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), abs_inv]
    norm_num
    exact Real.rpow_neg_one _
  have hq : (v - μ) ⬝ᵥ ((G * Gᵀ)⁻¹ *ᵥ (v - μ)) =
      (G⁻¹ *ᵥ (v - μ)) ⬝ᵥ (G⁻¹ *ᵥ (v - μ)) := by
    rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  simp only [gaussianPdf, det_one, Real.one_rpow, mul_one, inv_one, one_mulVec, sub_zero, hdet,
    hq]
  ring

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the Gaussian density is measurable. -/
lemma measurable_ofReal_gaussianPdf {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) :
    Measurable fun u : ι → ℝ => ENNReal.ofReal (gaussianPdf μ S u) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  have h1 : Continuous fun u : ι → ℝ => S⁻¹ *ᵥ (u - μ) :=
    (Matrix.toLin' S⁻¹).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have h2 : Continuous fun u : ι → ℝ => (u - μ) ⬝ᵥ (S⁻¹ *ᵥ (u - μ)) :=
    (continuous_id.sub continuous_const).dotProduct h1
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h2))

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
Lebesgue measure under `w ↦ Gw + μ` (`G` invertible). -/
lemma map_affine_volume {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (μ : Fin n → ℝ) :
    (volume : Measure (Fin n → ℝ)).map (fun w => G *ᵥ w + μ) =
      ENNReal.ofReal |(G.det)⁻¹| • volume := by
  have hd : LinearMap.det (Matrix.toLin' G) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hG.ne_zero
  have hL := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin n → ℝ)))
    (f := Matrix.toLin' G) hd
  rw [LinearMap.det_toLin'] at hL
  have hLm : Measurable (Matrix.toLin' G) :=
    (Matrix.toLin' G).continuous_of_finiteDimensional.measurable
  have : (fun w => G *ᵥ w + μ) = (· + μ) ∘ (Matrix.toLin' G) := by
    funext w; simp
  rw [this, ← Measure.map_map (measurable_add_const μ) hLm, hL, Measure.map_smul,
    map_add_right_eq_self]
  exact (measurable_add_const μ).aemeasurable

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
the image of `𝒩(0, I)` under `w ↦ Gw + μ` is `𝒩(μ, GGᵀ)`. -/
lemma map_affine_gaussianMeasure_zero_one {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (hG : IsUnit G.det) (μ : Fin n → ℝ) :
    (gaussianMeasure (0 : Fin n → ℝ) 1).map (fun w => G *ᵥ w + μ) = gaussianMeasure μ (G * Gᵀ) := by
  have hem : Measurable fun w : Fin n → ℝ => G *ᵥ w + μ :=
    ((Matrix.toLin' G).continuous_of_finiteDimensional.add continuous_const).measurable
  have heinvm : Measurable fun v : Fin n → ℝ => G⁻¹ *ᵥ (v - μ) :=
    ((Matrix.toLin' G⁻¹).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).measurable
  have hinv : ∀ w, G⁻¹ *ᵥ ((G *ᵥ w + μ) - μ) = w := fun w => by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
  have hp0m := measurable_ofReal_gaussianPdf (0 : Fin n → ℝ) 1
  have hm2 : Measurable fun v => ENNReal.ofReal (gaussianPdf 0 1 (G⁻¹ *ᵥ (v - μ))) :=
    hp0m.comp heinvm
  ext s hs
  rw [Measure.map_apply hem hs, gaussianMeasure, gaussianMeasure, withDensity_apply _ hs,
    withDensity_apply _ (hem hs)]
  symm
  calc ∫⁻ v in s, ENNReal.ofReal (gaussianPdf μ (G * Gᵀ) v)
      = ∫⁻ v in s, ENNReal.ofReal (gaussianPdf 0 1 (G⁻¹ *ᵥ (v - μ)))
          ∂(ENNReal.ofReal |(G.det)⁻¹| • volume) := by
        rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          ← lintegral_const_mul _ hm2]
        refine lintegral_congr fun v => ?_
        rw [gaussianPdf_affine G hG, ENNReal.ofReal_mul (abs_nonneg _)]
    _ = ∫⁻ w in (fun w => G *ᵥ w + μ) ⁻¹' s, ENNReal.ofReal (gaussianPdf 0 1 w) := by
        rw [← map_affine_volume G hG μ, setLIntegral_map hs hm2 hem]
        simp only [hinv]

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
`GGᵀ > 0` for invertible `G`. -/
lemma posDef_mul_transpose_of_isUnit {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) :
    (G * Gᵀ).PosDef := by
  have h := PosDef.mul_conjTranspose_self G
    (vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det G).mpr hG))
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- Helper (no book label, l24:lem:standard, l24:pro:moments):
`x ~ 𝒩(μ, GGᵀ)` iff `G⁻¹(x - μ)` is standard. -/
lemma isGaussianVec_affine_iff {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : IsUnit G.det)
    (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ) (hx : Measurable x) :
    IsGaussianVec x μ (G * Gᵀ) ↔ IsGaussianVec (fun ω => G⁻¹ *ᵥ (x ω - μ)) 0 1 := by
  have hem : Measurable fun w : Fin n → ℝ => G *ᵥ w + μ :=
    ((Matrix.toLin' G).continuous_of_finiteDimensional.add continuous_const).measurable
  have heinvm : Measurable fun v : Fin n → ℝ => G⁻¹ *ᵥ (v - μ) :=
    ((Matrix.toLin' G⁻¹).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).measurable
  have hwm : Measurable fun ω => G⁻¹ *ᵥ (x ω - μ) := heinvm.comp hx
  have hxw : x = (fun w => G *ᵥ w + μ) ∘ fun ω => G⁻¹ *ᵥ (x ω - μ) := by
    funext ω; simp [mulVec_mulVec, mul_nonsing_inv _ hG]
  have hwx : (fun v : Fin n → ℝ => G⁻¹ *ᵥ (v - μ)) ∘ (fun w => G *ᵥ w + μ) = id := by
    funext w; simp [mulVec_mulVec, nonsing_inv_mul _ hG]
  simp only [IsGaussianVec, transpose_mul, transpose_transpose, transpose_one, true_and,
    posDef_mul_transpose_of_isUnit hG, PosDef.one, hx, hwm]
  rw [← map_affine_gaussianMeasure_zero_one G hG μ]
  constructor
  · intro h
    rw [show (fun ω => G⁻¹ *ᵥ (x ω - μ)) = (fun v => G⁻¹ *ᵥ (v - μ)) ∘ x from rfl,
      ← Measure.map_map heinvm hx, h, Measure.map_map heinvm hem, hwx, Measure.map_id]
  · intro h
    rw [hxw, ← Measure.map_map hem hwm, h]

open scoped MatrixOrder in
/-- Helper (no book label, l24:pro:moments):
a symmetric invertible square root `R` with `RRᵀ = Σ` (`R = Σ^{1/2}`). -/
lemma exists_sqrt_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ = R ∧ IsUnit R.det ∧ R * Rᵀ = S := by
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS0
  have hRt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    have := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨CFC.sqrt S, hRt, ?_, by rw [hRt, hRR]⟩
  have hd : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by rw [← det_mul, hRR]
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, zero_mul] at hd
  exact hS.det_pos.ne' hd.symm

/-- `l24:lem:standard` (i) `w ~ 𝒩(0, Iₙ)` iff its components are independent `𝒩(0, 1)`; (ii) for
invertible `G` and `μ`, `x ~ 𝒩(μ, GGᵀ)` iff `w = G⁻¹(x - μ) ~ 𝒩(0, I)`; in particular
`x ~ 𝒩(μ, Σ)` iff `Σ^{-1/2}(x - μ)` is standard.
DECISION: `w`, `x` measurable; `𝒩(0, 1)` is Mathlib's `gaussianReal 0 1`; `Σ^{-1/2}` is `R⁻¹` for
the symmetric positive definite square root `R` of `Σ` (`R * R = Σ`), quantified over such `R`. -/
theorem isGaussianVec_standard [IsProbabilityMeasure (volume : Measure Ω)] :
    (∀ w : Ω → Fin n → ℝ, Measurable w →
      (IsGaussianVec w 0 1 ↔ iIndepFun (fun i ω => w ω i) ∧
        ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1)) ∧
    (∀ (G : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), IsUnit G.det →
      Measurable x →
      (IsGaussianVec x μ (G * Gᵀ) ↔ IsGaussianVec (fun ω => G⁻¹ *ᵥ (x ω - μ)) 0 1)) ∧
    ∀ (S R : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) (x : Ω → Fin n → ℝ), Rᵀ = R → R.PosDef →
      R * R = S → Measurable x →
      (IsGaussianVec x μ S ↔ IsGaussianVec (fun ω => R⁻¹ *ᵥ (x ω - μ)) 0 1) := by
  refine ⟨fun w hw => ?_, fun G μ x hG hx => isGaussianVec_affine_iff G hG μ x hx,
    fun S R μ x hRt hR hRS hx => ?_⟩
  · have hwi : ∀ i, Measurable fun ω => w ω i := fun i => (measurable_pi_apply i).comp hw
    have hev : ∀ i, (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (Function.eval i) =
        gaussianReal 0 1 := by
      intro i; rw [Measure.pi_map_eval]; simp
    simp only [IsGaussianVec, transpose_one, PosDef.one, hw, true_and, gaussianMeasure_zero_one]
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hwi i).aemeasurable]
    have hmw : ∀ i, volume.map (fun ω => w ω i) = (volume.map w).map (Function.eval i) := by
      intro i; rw [Measure.map_map (measurable_pi_apply i) hw]; rfl
    constructor
    · intro h
      have hm : ∀ i, volume.map (fun ω => w ω i) = gaussianReal 0 1 := fun i => by
        rw [hmw, h, hev]
      refine ⟨?_, hm⟩
      simp only [hm]; exact h
    · rintro ⟨h, hm⟩
      simp only [hm] at h; exact h
  · have hu : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
    have : S = R * Rᵀ := by rw [hRt, hRS]
    rw [this]; exact isGaussianVec_affine_iff R hu μ x hx

/-- `l24:pro:moments` If `x ~ 𝒩(μ, Σ)` then `x` has finite second moments, mean `μ` and
covariance `Σ`. -/
theorem isGaussianVec_moments [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) :
    HasFiniteSecondMoments x ∧ meanVec x = μ ∧ covMat x = S := by
  have hS := _hx.2.1
  have hxm := _hx.2.2.1
  obtain ⟨R, hRt, hu, hRS⟩ := exists_sqrt_of_posDef hS
  set w : Ω → Fin n → ℝ := fun ω => R⁻¹ *ᵥ (x ω - μ) with hw
  have hstd : IsGaussianVec w 0 1 := by
    have := (isGaussianVec_affine_iff R hu μ x hxm).mp (by rw [hRS]; exact _hx)
    exact this
  have hwm : Measurable w := hstd.2.2.1
  obtain ⟨hind, hlaw⟩ := (isGaussianVec_standard.1 w hwm).mp hstd
  have hwi : ∀ i, Measurable fun ω => w ω i := fun i => (measurable_pi_apply i).comp hwm
  have hw2 : HasFiniteSecondMoments w := fun i => by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hlaw i] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hwi i).aemeasurable).mp h
  have hmw : meanVec w = 0 := by
    funext i
    simp only [meanVec, Pi.zero_apply]
    have := integral_map (hwi i).aemeasurable (aestronglyMeasurable_id (μ := volume.map _))
    rw [hlaw i] at this
    simp only [id] at this
    rw [integral_id_gaussianReal] at this
    exact this.symm
  have hcw : covMat w = 1 := by
    ext i j
    rw [covMat_eq_crossCovMat]
    change covariance (fun ω => w ω i) (fun ω => w ω j) volume = _
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (hwi i).aemeasurable, one_apply_eq]
      have := variance_map (X := id) (μ := volume) aemeasurable_id (hwi i).aemeasurable
      rw [hlaw i, variance_id_gaussianReal] at this
      exact_mod_cast this.symm
    · rw [one_apply_ne hij]
      exact (hind.indepFun hij).covariance_eq_zero (hw2 i) (hw2 j)
  have hxw : x = fun ω => R *ᵥ w ω + μ := by
    funext ω; simp [w, mulVec_mulVec, mul_nonsing_inv _ hu]
  rw [hxw]
  refine ⟨hw2.affine R μ, by rw [meanVec_affine hw2, hmw, mulVec_zero, zero_add], ?_⟩
  rw [covMat_eq_crossCovMat, crossCovMat_affine hw2 hw2, ← covMat_eq_crossCovMat, hcw,
    Matrix.mul_one, hRS]

/-- Helper (no book label, l24:pro:ellipsoid): `n` orthonormal vectors `uᵢ ∈ ℝⁿ` are the
columns of an orthogonal `Q` (`QᵀQ = QQᵀ = I`), and `∑ λᵢuᵢuᵢᵀ = Q diag(λ) Qᵀ`. -/
lemma orthonormal_matrix_spectral (u : Fin n → Fin n → ℝ)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (lam : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) :
    let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j
    Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ S = Q * diagonal lam * Qᵀ := by
  intro Q
  have h1 : Qᵀ * Q = 1 := by
    ext i j
    rw [show (Qᵀ * Q) i j = u i ⬝ᵥ u j from rfl, hu]; rfl
  refine ⟨h1, mul_eq_one_comm.mp h1, ?_⟩
  rw [hS]; ext a b
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Q, mul_diagonal, vecMulVec]
  ring

/-- `l24:pro:ellipsoid` For `x ~ 𝒩(μ, Σ)` with spectral decomposition `Σ = ∑ λᵢuᵢuᵢᵀ` (orthonormal
`uᵢ`, `λᵢ > 0`) and `E_α = {v : (v - μ)ᵀΣ⁻¹(v - μ) ≤ α}`: (i) `E_α` is the ellipsoid with center
`μ` and semi-axes `√(αλᵢ)` along `uᵢ`; for a unit `c`, `cᵀx` has variance `cᵀΣc`, smallest
(`= λ_min`) along its eigenvector and largest (`= λ_max`) along its eigenvector;
(ii) `Pr(x ∈ E_α) = Pr(‖w‖₂² ≤ α)` for a standard `w`, the chi-square distribution function with
`n` degrees of freedom at `α`, independent of `μ` and `Σ`.
DECISION: `α > 0`; "the ellipsoid with center `μ` and semi-axes `√(αλᵢ)` along `uᵢ`" is
`{μ + ∑ sᵢuᵢ : ∑ (sᵢ/√(αλᵢ))² ≤ 1}`; `λ_min`/`λ_max` are any `λᵢ` below/above all others, attained
at `uᵢ`; `Pr(‖w‖₂² ≤ α)` is the `𝒩(0, I)` measure of `{v : vᵀv ≤ α}`, the chi-square distribution
function by definition (no chi-square object), and the same for every standard `w` on `Ω`. -/
theorem gaussian_confidence_ellipsoid [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hx : IsGaussianVec x μ S) (lam : Fin n → ℝ)
    (u : Fin n → Fin n → ℝ) (_hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (_hS : S = ∑ i, lam i • vecMulVec (u i) (u i)) (_hlam : ∀ i, 0 < lam i) (α : ℝ)
    (_hα : 0 < α) :
    let E : Set (Fin n → ℝ) := {v | (v - μ) ⬝ᵥ (S⁻¹ *ᵥ (v - μ)) ≤ α}
    -- (i)
    E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} ∧
    (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c)) ∧
    (∀ i, (∀ j, lam i ≤ lam j) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → lam i ≤ c ⬝ᵥ (S *ᵥ c)) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    (∀ i, (∀ j, lam j ≤ lam i) →
      (∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 → c ⬝ᵥ (S *ᵥ c) ≤ lam i) ∧ u i ⬝ᵥ (S *ᵥ u i) = lam i) ∧
    -- (ii)
    volume (x ⁻¹' E) = gaussianMeasure (0 : Fin n → ℝ) 1 {v | v ⬝ᵥ v ≤ α} ∧
    ∀ w : Ω → Fin n → ℝ, IsGaussianVec w 0 1 → volume (x ⁻¹' E) = volume {ω | w ω ⬝ᵥ w ω ≤ α} := by
  intro E
  obtain ⟨hQQ, hQQ', hSQ⟩ := orthonormal_matrix_spectral u _hu lam S _hS
  set Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j with hQ
  have hSinv : S⁻¹ = Q * diagonal lam⁻¹ * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSQ, show Q * diagonal lam * Qᵀ * (Q * diagonal lam⁻¹ * Qᵀ) =
      Q * (diagonal lam * (Qᵀ * Q) * diagonal lam⁻¹) * Qᵀ by simp only [Matrix.mul_assoc],
      hQQ, Matrix.mul_one, diagonal_mul_diagonal,
      show (fun i => lam i * lam⁻¹ i) = fun _ => (1 : ℝ) from
        funext fun i => by simp [(_hlam i).ne'],
      diagonal_one, Matrix.mul_one, hQQ']
  -- dot products through Q
  have hdotQ : ∀ s t : Fin n → ℝ, (Q *ᵥ s) ⬝ᵥ (Q *ᵥ t) = s ⬝ᵥ t := by
    intro s t
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQQ, one_mulVec]
  have hQQt : ∀ v, Q *ᵥ (Qᵀ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hQQ', one_mulVec]
  have hQs : ∀ s, Qᵀ *ᵥ (Q *ᵥ s) = s := fun s => by rw [mulVec_mulVec, hQQ, one_mulVec]
  have hquadInv : ∀ s, (Q *ᵥ s) ⬝ᵥ (S⁻¹ *ᵥ (Q *ᵥ s)) = ∑ i, s i ^ 2 / lam i := by
    intro s
    rw [hSinv, ← mulVec_mulVec, ← mulVec_mulVec, hQs, hdotQ]
    simp only [dotProduct, mulVec_diagonal, Pi.inv_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have hquad : ∀ t, (Q *ᵥ t) ⬝ᵥ (S *ᵥ (Q *ᵥ t)) = ∑ i, lam i * t i ^ 2 := by
    intro t
    rw [hSQ, ← mulVec_mulVec, ← mulVec_mulVec, hQs, hdotQ]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : ∀ s : Fin n → ℝ, ∑ i, s i • u i = Q *ᵥ s := by
    intro s; funext j
    simp [Q, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hscale : ∀ s : Fin n → ℝ,
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 = (∑ i, s i ^ 2 / lam i) / α := by
    intro s
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (mul_pos _hα (_hlam i)).le]
    field_simp
  have hEq : E = {v | ∃ s : Fin n → ℝ, v = μ + ∑ i, s i • u i ∧
      ∑ i, (s i / Real.sqrt (α * lam i)) ^ 2 ≤ 1} := by
    ext v
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · intro hv
      refine ⟨Qᵀ *ᵥ (v - μ), by rw [hsum, hQQt]; abel, ?_⟩
      rw [hscale, div_le_one _hα, ← hquadInv, hQQt]
      exact hv
    · rintro ⟨s, rfl, hs⟩
      rw [hscale, div_le_one _hα] at hs
      rw [hsum, add_sub_cancel_left, hquadInv]
      exact hs
  obtain ⟨hfm, -, hcov⟩ := isGaussianVec_moments x μ S _hx
  have hxm := _hx.2.2.1
  have hvar : ∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 →
      variance (fun ω => c ⬝ᵥ x ω) volume = c ⬝ᵥ (S *ᵥ c) := by
    intro c _
    rw [variance_eq_integral (X := fun ω => c ⬝ᵥ x ω)
      (((continuous_const.dotProduct continuous_id).measurable).comp hxm).aemeasurable,
      ← hcov, dotProduct_covMat_mulVec hfm]
  have hray : ∀ c : Fin n → ℝ, c ⬝ᵥ c = 1 →
      c ⬝ᵥ (S *ᵥ c) = ∑ j, lam j * (Qᵀ *ᵥ c) j ^ 2 ∧ ∑ j, (Qᵀ *ᵥ c) j ^ 2 = 1 := by
    intro c hc
    constructor
    · rw [← hquad, hQQt]
    · rw [← hc]
      conv_rhs => rw [← hQQt c]
      rw [hdotQ]; simp only [dotProduct, sq]
  have hui : ∀ i, u i ⬝ᵥ (S *ᵥ u i) = lam i := by
    intro i
    have : u i = Q *ᵥ Pi.single i 1 := by
      rw [← hsum]; simp [Pi.single_apply]
    rw [this, hquad]
    simp [Pi.single_apply]
  -- (ii)
  obtain ⟨R, -, hRu, hRR⟩ := exists_sqrt_of_posDef _hx.2.1
  set w' : Ω → Fin n → ℝ := fun ω => R⁻¹ *ᵥ (x ω - μ) with hw'
  have hw : IsGaussianVec w' 0 1 :=
    (isGaussianVec_affine_iff R hRu μ x hxm).mp (by rw [hRR]; exact _hx)
  have hkey : ∀ ω, (x ω - μ) ⬝ᵥ (S⁻¹ *ᵥ (x ω - μ)) = w' ω ⬝ᵥ w' ω := by
    intro ω
    have hx' : x ω - μ = R *ᵥ w' ω := by
      rw [hw', mulVec_mulVec, mul_nonsing_inv _ hRu, one_mulVec]
    have hRt : IsUnit Rᵀ.det := by rwa [det_transpose]
    have h1 : (Rᵀ⁻¹ * R⁻¹) *ᵥ (R *ᵥ w' ω) = Rᵀ⁻¹ *ᵥ w' ω := by
      rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hRu, Matrix.mul_one]
    rw [hx', ← hRR, Matrix.mul_inv_rev, h1, dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, mul_nonsing_inv _ hRt, one_mulVec, dotProduct_comm]
  set B : Set (Fin n → ℝ) := {v | v ⬝ᵥ v ≤ α}
  have hB : MeasurableSet B :=
    measurableSet_le (continuous_id.dotProduct continuous_id).measurable measurable_const
  have hstd : ∀ w : Ω → Fin n → ℝ, IsGaussianVec w 0 1 →
      volume {ω | w ω ⬝ᵥ w ω ≤ α} = gaussianMeasure (0 : Fin n → ℝ) 1 B := by
    intro w hw
    rw [← hw.2.2.2, Measure.map_apply hw.2.2.1 hB]; rfl
  have hpre : x ⁻¹' E = {ω | w' ω ⬝ᵥ w' ω ≤ α} := by
    ext ω; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, hkey]
  refine ⟨hEq, hvar, fun i hi => ⟨fun c hc => ?_, hui i⟩, fun i hi => ⟨fun c hc => ?_, hui i⟩,
    by rw [hpre, hstd w' hw], fun w hw2 => by rw [hpre, hstd w' hw, hstd w hw2]⟩
  · obtain ⟨h1, h2⟩ := hray c hc
    rw [h1]
    calc lam i = ∑ j, lam i * (Qᵀ *ᵥ c) j ^ 2 := by rw [← Finset.mul_sum, h2, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
  · obtain ⟨h1, h2⟩ := hray c hc
    rw [h1]
    calc ∑ j, lam j * (Qᵀ *ᵥ c) j ^ 2 ≤ ∑ j, lam i * (Qᵀ *ᵥ c) j ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
      _ = lam i := by rw [← Finset.mul_sum, h2, mul_one]

open scoped MatrixOrder in
/-- Helper (no book label, remark after l24:thm:affine): for `Σ > 0` the extended law
`gaussianMeasurePSD μ Σ` (Mathlib's `multivariateGaussian`) is the density law
`gaussianMeasure μ Σ`. -/
lemma gaussianMeasurePSD_eq_gaussianMeasure {n : ℕ} (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    gaussianMeasurePSD μ S = gaussianMeasure μ S := by
  have hS0 : 0 ≤ S := hS.posSemidef.nonneg
  set R := CFC.sqrt S with hRdef
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS0
  have hRt : Rᵀ = R := by
    have := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hu : IsUnit R.det := by
    have hd : R.det * R.det = S.det := by rw [← det_mul, hRR]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at hd
    exact hS.det_pos.ne' hd.symm
  have hG : gaussianMeasure μ S = gaussianMeasure μ (R * Rᵀ) := by rw [hRt, hRR]
  rw [hG, ← map_affine_gaussianMeasure_zero_one R hu μ, gaussianMeasure_zero_one,
    gaussianMeasurePSD, multivariateGaussian, ← map_pi_eq_stdGaussian]
  rw [Measure.map_map, Measure.map_map]
  · congr 1
    funext w
    simp [toEuclideanCLM_toLp, hRdef, add_comm]
  · exact (WithLp.measurable_ofLp _ _).comp (measurable_const.add
      (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable)
  · exact WithLp.measurable_toLp _ _
  · exact WithLp.measurable_ofLp _ _
  · exact measurable_const.add (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable

/-- Helper (no book label, remark after l24:thm:affine): the image of the standard Gaussian on
`ℝᵏ` under `v ↦ μ + Gv` (any `G ∈ ℝ^{n×k}`) is Mathlib's `multivariateGaussian μ (GGᵀ)`. -/
lemma map_affine_multivariateGaussian_zero_one {n k : ℕ} (G : Matrix (Fin n) (Fin k) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)).map
      (fun v => μ + LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) v) =
      multivariateGaussian μ (G * Gᵀ) := by
  set L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin G) with hL
  have hPSD : (G * Gᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose G
  rw [multivariateGaussian_zero_one, show (fun v => μ + L v) = (fun x => μ + x) ∘ L from rfl,
    ← Measure.map_map (measurable_const_add μ) L.continuous.measurable]
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    simp only [id_eq]
    rw [integral_map (measurable_const_add μ).aemeasurable (by fun_prop)]
    rw [integral_add (f := fun _ => μ) (g := fun x => x) (integrable_const _)
      IsGaussian.integrable_id, MeasureTheory.integral_const]
    have := L.integral_id_map (μ := stdGaussian (EuclideanSpace ℝ (Fin k))) IsGaussian.integrable_id
    rw [this, integral_id_stdGaussian]
    simp
  · ext u v
    rw [covarianceBilin_map_const_add, covarianceBilin_map IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian, covarianceBilin_multivariateGaussian hPSD, innerSL_apply_apply]
    rw [hL, ← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.coe_toContinuousLinearMap', EuclideanSpace.inner_eq_star_dotProduct]
    simp only [conjTranspose_eq_transpose_of_trivial, ofLp_toLpLin, toLin'_apply, star_trivial]
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm]

/-- `l24:def:gaussian` (part: degenerate law, the remark after `l24:thm:affine`) The convention is
well posed: if `x = μ + Gw` with `GGᵀ = Σ ≥ 0` and `w` standard, the
law of `x` is `𝒩(μ, Σ)` (`gaussianMeasurePSD μ Σ`), whatever `G`; for `Σ > 0` this law is the one
of Definition `l24:def:gaussian` (density `p_x`).
DECISION: the possibly degenerate law is Mathlib's `multivariateGaussian` (`gaussianMeasurePSD`);
"depends on `G` only through `Σ`" is stated as: the law is `gaussianMeasurePSD μ Σ` for every
admissible `G`, `w`. -/
theorem isGaussianVecPSD_law [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (IsGaussianVecPSD x μ S → Measurable x ∧ volume.map x = gaussianMeasurePSD μ S) ∧
    (S.PosDef → gaussianMeasurePSD μ S = gaussianMeasure μ S) := by
  refine ⟨?_, gaussianMeasurePSD_eq_gaussianMeasure μ S⟩
  rintro ⟨-, -, k, G, w, hGG, hw, hx⟩
  have hxe : x = fun ω => μ + G *ᵥ w ω := funext hx
  have hlin : Measurable fun v : Fin k → ℝ => μ + G *ᵥ v :=
    measurable_const.add (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin G)).measurable
  have hwm := hw.2.2.1
  refine ⟨hxe ▸ hlin.comp hwm, ?_⟩
  rw [hxe, show (fun ω => μ + G *ᵥ w ω) = (fun v => μ + G *ᵥ v) ∘ w from rfl,
    ← Measure.map_map hlin hwm, hw.2.2.2,
    ← gaussianMeasurePSD_eq_gaussianMeasure 0 1 PosDef.one, gaussianMeasurePSD, gaussianMeasurePSD,
    ← hGG, ← map_affine_multivariateGaussian_zero_one,
    Measure.map_map hlin (WithLp.measurable_ofLp _ _),
    Measure.map_map (WithLp.measurable_ofLp _ _) (by fun_prop)]
  congr 1

/-- `l24:def:gaussian` (part: degenerate extension, the remark after `l24:thm:affine`) For
`Σ = Σᵀ > 0` the extended convention agrees with the definition:
`x = μ + Gw` for some `G` with `GGᵀ = Σ` and some standard `w` iff `x ~ 𝒩(μ, Σ)`.
DECISION: the book's remark extends `𝒩(μ, Σ)` to `Σ ≥ 0` (`IsGaussianVecPSD`); Ch. 25–26 use this
sense. This lemma states that the two senses agree when `Σ > 0` (with `w` on the same probability
space as `x`). -/
theorem isGaussianVecPSD_iff_isGaussianVec [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (μ : Fin n → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (_hS : S.PosDef) (_hSt : Sᵀ = S) :
    IsGaussianVecPSD x μ S ↔ IsGaussianVec x μ S := by
  constructor
  · intro h
    obtain ⟨hm, hmap⟩ := (isGaussianVecPSD_law x μ S).1 h
    exact ⟨_hSt, _hS, hm, by rw [hmap, gaussianMeasurePSD_eq_gaussianMeasure μ S _hS]⟩
  · intro h
    obtain ⟨R, -, hu, hRS⟩ := exists_sqrt_of_posDef _hS
    refine ⟨_hSt, _hS.posSemidef, n, R, fun ω => R⁻¹ *ᵥ (x ω - μ), hRS,
      (isGaussianVec_affine_iff R hu μ x h.2.2.1).mp (hRS ▸ h), fun ω => ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, add_sub_cancel]

/-- Helper (no book label, l24:pro:uncorr): `𝒩(μ, Σ)` under a relabeling `e : ι ≃ κ` of the
coordinates is `𝒩(μ ∘ e⁻¹, Σ` reindexed`)`. -/
lemma map_piCongrLeft_gaussianMeasure {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ)
    (μ : ι → ℝ) (S : Matrix ι ι ℝ) :
    (gaussianMeasure μ S).map (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) =
      gaussianMeasure (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e μ) (S.reindex e e) := by
  set E := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e
  have hE : ∀ v : ι → ℝ, E v = fun k => v (e.symm k) := by
    intro v; funext k
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hpdf : ∀ v, gaussianPdf (E μ) (S.reindex e e) (E v) = gaussianPdf μ S v := by
    intro v
    simp only [gaussianPdf, hE, Fintype.card_congr e, det_reindex_self, inv_reindex]
    congr 3
    simp only [dotProduct, mulVec, reindex_apply, submatrix_apply, Pi.sub_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun k => by
      congr 1
      exact Fintype.sum_equiv e.symm _ _ (fun j => rfl))
  ext s hs
  rw [Measure.map_apply E.measurable hs, gaussianMeasure, gaussianMeasure,
    withDensity_apply _ (E.measurable hs), withDensity_apply _ hs,
    ← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).setLIntegral_comp_preimage hs]
  · exact setLIntegral_congr_fun (E.measurable hs) fun v _ => by rw [← hpdf v]
  · exact measurable_ofReal_gaussianPdf _ _

/-- Helper (no book label, l24:ex:condplane): relabeling the coordinates of `x ~ 𝒩(μ, Σ)` by
`e : ι ≃ κ` gives `𝒩(μ ∘ e⁻¹, Σ` reindexed`)`. -/
lemma IsGaussianVec.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {x : Ω → ι → ℝ} {μ : ι → ℝ} {S : Matrix ι ι ℝ} (hx : IsGaussianVec x μ S) (e : ι ≃ κ) :
    IsGaussianVec (fun ω k => x ω (e.symm k)) (fun k => μ (e.symm k)) (S.reindex e e) := by
  obtain ⟨hSt, hS, hxm, hlaw⟩ := hx
  set E := MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) e
  have hE : ∀ (v : ι → ℝ), E v = fun k => v (e.symm k) := by
    intro v; funext k
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  refine ⟨by rw [transpose_reindex, hSt], hS.submatrix e.symm.injective, ?_, ?_⟩
  · have : (fun ω k => x ω (e.symm k)) = E ∘ x := by funext ω; rw [Function.comp_apply, hE]
    rw [this]; exact E.measurable.comp hxm
  · have : (fun ω k => x ω (e.symm k)) = E ∘ x := by funext ω; rw [Function.comp_apply, hE]
    rw [this, ← Measure.map_map E.measurable hxm, hlaw, map_piCongrLeft_gaussianMeasure, hE]

open scoped MatrixOrder in
/-- Helper (no book label, l24:pro:uncorr): for `Σ > 0`, `gaussianMeasure μ Σ` is Gaussian in
Mathlib's sense (`IsGaussian`), for any finite index type. -/
lemma isGaussian_gaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    IsGaussian (gaussianMeasure μ S) := by
  set e := Fintype.equivFin ι
  set E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) e
  have h1 : gaussianMeasure μ S = (gaussianMeasure (E μ) (S.reindex e e)).map E.symm := by
    rw [← map_piCongrLeft_gaussianMeasure, MeasurableEquiv.map_symm_map]
  have hS' : (S.reindex e e).PosDef := hS.submatrix e.symm.injective
  rw [h1, ← gaussianMeasurePSD_eq_gaussianMeasure _ _ hS', gaussianMeasurePSD,
    Measure.map_map E.symm.measurable (WithLp.measurable_ofLp _ _)]
  let L : EuclideanSpace ℝ (Fin (Fintype.card ι)) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.funLeft ℝ ℝ e) ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin (Fintype.card ι) → ℝ)).toLinearMap)
  have hL : (E.symm ∘ WithLp.ofLp) = ⇑L := by
    funext v i
    simp [L, E, MeasurableEquiv.piCongrLeft, LinearMap.funLeft]
  rw [hL]
  infer_instance

/-- `l24:pro:uncorr` If `(x, y)` is jointly Gaussian with positive definite joint covariance and
`x`, `y` are uncorrelated (`Σ_xy = 0`), they are independent.
DECISION: jointly Gaussian is `IsGaussianVec` of `Sum.elim (x ω) (y ω)` (which includes the
positive definite covariance). -/
theorem indepFun_of_gaussian_uncorrelated [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μ : Fin n ⊕ Fin m → ℝ) (S : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) μ S) (_hc : crossCovMat x y = 0) :
    IndepFun x y := by
  obtain ⟨-, hS, hzm, hlaw⟩ := _hxy
  have : IsGaussian (volume.map fun ω => Sum.elim (x ω) (y ω)) :=
    hlaw ▸ isGaussian_gaussianMeasure μ S hS
  have hz : HasGaussianLaw (fun ω => Sum.elim (x ω) (y ω)) volume :=
    IsGaussian.hasGaussianLaw hzm.aemeasurable
  let P : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)).prod
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j))
  have hpair : HasGaussianLaw (fun ω => (fun i => x ω i, fun j => y ω j)) volume :=
    hz.map_fun P
  exact hpair.indepFun_of_covariance_eval (X := fun i ω => x ω i) (Y := fun j ω => y ω j)
    fun i j => congrFun (congrFun _hc i) j

/-- `l24:lem:conddens` If `y ∈ ℝᵐ`, `ẽ ∈ ℝⁿ` are independent with densities `p_y`, `p_ẽ`, `g` is
measurable and `x = g(y) + ẽ`, then the conditional density of `x` given `y = η` is
`p_{x|y}(v | η) = p_ẽ(v - g(η))`.
DECISION: `y`, `ẽ` measurable; a density is a measurable `p ≥ 0` with law `= volume.withDensity p`;
the conditional density is the density of the regular conditional distribution
`condDistrib x y volume η`, for almost every `η` (law of `y`). -/
theorem condDistrib_add_indep_density [IsProbabilityMeasure (volume : Measure Ω)]
    (y : Ω → Fin m → ℝ)
    (e : Ω → Fin n → ℝ) (_hy : Measurable y) (_he : Measurable e) (_hind : IndepFun y e)
    (py : (Fin m → ℝ) → ℝ) (pe : (Fin n → ℝ) → ℝ) (_hpy : Measurable py) (_hpe : Measurable pe)
    (_hpy0 : ∀ v, 0 ≤ py v) (_hpe0 : ∀ v, 0 ≤ pe v)
    (_hlawy : volume.map y = volume.withDensity fun v => ENNReal.ofReal (py v))
    (_hlawe : volume.map e = volume.withDensity fun v => ENNReal.ofReal (pe v))
    (g : (Fin m → ℝ) → Fin n → ℝ) (_hg : Measurable g) :
    let x : Ω → Fin n → ℝ := fun ω => g (y ω) + e ω
    ∀ᵐ η ∂(volume.map y),
      condDistrib x y volume η = volume.withDensity fun v => ENNReal.ofReal (pe (v - g η)) := by
  intro x
  set νe : Measure (Fin n → ℝ) := volume.map e with hνe
  let κ : ProbabilityTheory.Kernel (Fin m → ℝ) (Fin n → ℝ) :=
    Kernel.map (Kernel.deterministic g _hg ×ₖ Kernel.const _ νe) (fun p => p.1 + p.2)
  have hκ : ∀ η, κ η = νe.map (fun u => g η + u) := by
    intro η
    rw [Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
    rfl
  have : IsProbabilityMeasure νe :=
    (Measure.isProbabilityMeasure_map_iff _he.aemeasurable).mpr inferInstance
  have hxm : Measurable x := (_hg.comp _hy).add _he
  have hjoint : volume.map (fun ω => (y ω, x ω)) = volume.map y ⊗ₘ κ := by
    have hh : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) => (p.1, g p.1 + p.2) :=
      measurable_fst.prodMk ((_hg.comp measurable_fst).add measurable_snd)
    have e1 : (fun ω => (y ω, x ω)) =
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) => (p.1, g p.1 + p.2)) ∘ fun ω => (y ω, e ω) := rfl
    rw [e1, ← Measure.map_map hh (_hy.prodMk _he),
      (indepFun_iff_map_prod_eq_prod_map_map _hy.aemeasurable _he.aemeasurable).mp _hind]
    ext s hs
    rw [Measure.map_apply hh hs, Measure.prod_apply (hh hs), Measure.compProd_apply hs]
    refine lintegral_congr fun η => ?_
    rw [hκ, Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
    rfl
  have hcd :=
    condDistrib_ae_eq_of_measure_eq_compProd _hy.aemeasurable hxm.aemeasurable hjoint
  filter_upwards [hcd] with η hη
  rw [hη, hκ, _hlawe]
  ext t ht
  rw [Measure.map_apply (measurable_const_add _) ht,
    withDensity_apply _ ((measurable_const_add _) ht), withDensity_apply _ ht]
  have hmp := measurePreserving_add_left (volume : Measure (Fin n → ℝ)) (g η)
  rw [← hmp.setLIntegral_comp_preimage ht]
  · simp
  · exact ENNReal.measurable_ofReal.comp (_hpe.comp (measurable_id.sub_const _))

/-- Helper (no book label, l24:thm:condgauss): the block moments of a jointly Gaussian `(x, y)`:
`E x = μx`, `E y = μy`, `Σ_x`, `Σ_y`, `Σ_xy` are the blocks of the joint covariance. -/
lemma isGaussianVec_sum_moments [IsProbabilityMeasure (volume : Measure Ω)]
    (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ)
    (Sx : Matrix (Fin n) (Fin n) ℝ) (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Syx : Matrix (Fin m) (Fin n) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (h : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Syx Sy)) :
    HasFiniteSecondMoments x ∧ HasFiniteSecondMoments y ∧ meanVec x = μx ∧ meanVec y = μy ∧
      covMat x = Sx ∧ covMat y = Sy ∧ crossCovMat x y = Sxy := by
  obtain ⟨hSt, hS, hzm, hlaw⟩ := h
  set e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  set E := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + m) => ℝ) e
  have hE : ∀ (v : Fin n ⊕ Fin m → ℝ) k, E v k = v (e.symm k) := by
    intro v k
    simp [E, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  set z' : Ω → Fin (n + m) → ℝ := fun ω => E (Sum.elim (x ω) (y ω)) with hz'
  have hG : IsGaussianVec z' (E (Sum.elim μx μy)) ((fromBlocks Sx Sxy Syx Sy).reindex e e) := by
    refine ⟨by rw [transpose_reindex, hSt], hS.submatrix e.symm.injective,
      E.measurable.comp hzm, ?_⟩
    rw [hz', show (fun ω => E (Sum.elim (x ω) (y ω))) =
        E ∘ fun ω => Sum.elim (x ω) (y ω) from rfl,
      ← Measure.map_map E.measurable hzm, hlaw, map_piCongrLeft_gaussianMeasure]
  obtain ⟨hfm, hmean, hcov⟩ := isGaussianVec_moments z' _ _ hG
  have hx' : ∀ ω i, x ω i = z' ω (e (Sum.inl i)) := by intro ω i; simp [z', hE]
  have hy' : ∀ ω j, y ω j = z' ω (e (Sum.inr j)) := by intro ω j; simp [z', hE]
  have hmx : ∀ i, meanVec x i = meanVec z' (e (Sum.inl i)) := by
    intro i; simp only [meanVec, hx']
  have hmy : ∀ j, meanVec y j = meanVec z' (e (Sum.inr j)) := by
    intro j; simp only [meanVec, hy']
  refine ⟨fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx'] using hfm (e (Sum.inl i))
  · simpa only [hy'] using hfm (e (Sum.inr j))
  · funext i; rw [hmx, hmean, hE]; simp
  · funext j; rw [hmy, hmean, hE]; simp
  · ext i j
    have := congrFun (congrFun hcov (e (Sum.inl i))) (e (Sum.inl j))
    simp only [covMat, of_apply, hmx, hx'] at this ⊢
    rw [this]; simp
  · ext i j
    have := congrFun (congrFun hcov (e (Sum.inr i))) (e (Sum.inr j))
    simp only [covMat, of_apply, hmy, hy'] at this ⊢
    rw [this]; simp
  · ext i j
    have := congrFun (congrFun hcov (e (Sum.inl i))) (e (Sum.inr j))
    simp only [covMat, crossCovMat, of_apply, hmx, hmy, hx', hy'] at this ⊢
    rw [this]; simp

open scoped RealInnerProductSpace in
/-- Helper (no book label, l24:thm:condgauss): a vector with a Gaussian law (Mathlib's
`HasGaussianLaw`), mean `μ` and covariance `Σ > 0` has law `𝒩(μ, Σ)`. -/
lemma map_eq_gaussianMeasure_of_hasGaussianLaw [IsProbabilityMeasure (volume : Measure Ω)]
    {v : Ω → Fin n → ℝ}
    (hv : HasGaussianLaw v volume) (hm : Measurable v) (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hmean : meanVec v = μ)
    (hcov : covMat v = S) :
    volume.map v = gaussianMeasure μ S := by
  have hfm : HasFiniteSecondMoments v := fun i =>
    (hv.map_fun (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).memLp_two
  let T : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 (v ω)
  have hTm : Measurable T := (WithLp.measurable_toLp _ _).comp hm
  have hT : HasGaussianLaw T volume :=
    hv.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  have hlawT : volume.map T = multivariateGaussian (WithLp.toLp 2 μ) S := by
    apply Measure.ext_of_charFun
    funext t
    rw [hT.charFun_map_eq, charFun_multivariateGaussian hS.posSemidef]
    have hin : (fun ω => ⟪t, T ω⟫) = fun ω => ∑ i, t i * v ω i := by
      funext ω; simp [T, PiLp.inner_apply, mul_comm]
    have hmeanT : (∫ ω, ⟪t, T ω⟫) = ⟪t, WithLp.toLp 2 μ⟫ := by
      rw [hin, integral_finsetSum _ fun i _ => ((hfm.integrable i).const_mul (t i))]
      simp only [MeasureTheory.integral_const_mul, PiLp.inner_apply, ← hmean, meanVec]
      simp [mul_comm]
    have hvarT : Var[fun ω => ⟪t, T ω⟫; volume] = t ⬝ᵥ S *ᵥ t := by
      rw [variance_eq_integral (by fun_prop), ← hcov, dotProduct_covMat_mulVec hfm]
      have hin' : ∀ ω, ⟪t, T ω⟫ = ∑ i, t i * v ω i := congrFun hin
      simp only [hin', dotProduct]
    rw [hmeanT, hvarT]
  rw [← gaussianMeasurePSD_eq_gaussianMeasure μ S hS, gaussianMeasurePSD, ← hlawT,
    Measure.map_map (WithLp.measurable_ofLp _ _) hTm]
  rfl

/-- Helper (no book label, l24:thm:condgauss): for `[Σx Σxy; Σxyᵀ Σy] > 0`: `Σy > 0` and the
Schur complement `Σx - Σxy Σy⁻¹ Σxyᵀ` is symmetric positive definite. -/
lemma fromBlocks_schur_posDef {n m : ℕ} (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ)
    (Sy : Matrix (Fin m) (Fin m) ℝ) (hS : (fromBlocks Sx Sxy Sxyᵀ Sy).PosDef) :
    Sy.PosDef ∧ (Sx - Sxy * Sy⁻¹ * Sxyᵀ)ᵀ = Sx - Sxy * Sy⁻¹ * Sxyᵀ ∧
      (Sx - Sxy * Sy⁻¹ * Sxyᵀ).PosDef := by
  have hSy : Sy.PosDef := by
    have h := hS.submatrix (e := Sum.inr) Sum.inr_injective
    have he : (fromBlocks Sx Sxy Sxyᵀ Sy).submatrix Sum.inr Sum.inr = Sy := by
      ext i j; simp
    rwa [he] at h
  have hsym := hS.1
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose,
    transpose_transpose, fromBlocks_inj] at hsym
  have hSxt : Sxᵀ = Sx := hsym.1
  have hSyt : Syᵀ = Sy := hsym.2.2.2
  have : Invertible Sy := hSy.isUnit.invertible
  have hpsd := (PosDef.fromBlocks₂₂ Sx Sxy hSy).mp (by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.posSemidef)
  simp only [conjTranspose_eq_transpose_of_trivial] at hpsd
  refine ⟨hSy, ?_, hpsd.posDef_iff_isUnit.mpr ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
      hSyt, hSxt, Matrix.mul_assoc]
  · rw [isUnit_iff_isUnit_det]
    have hd := det_fromBlocks₂₂ Sx Sxy Sxyᵀ Sy
    rw [invOf_eq_nonsing_inv] at hd
    have h0 : (fromBlocks Sx Sxy Sxyᵀ Sy).det ≠ 0 := hS.det_pos.ne'
    rw [hd] at h0
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h0)

/-- Helper (no book label, l24:thm:condgauss): the Gaussian density is measurable. -/
lemma measurable_gaussianPdf {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) : Measurable (gaussianPdf μ S) := by
  refine Continuous.measurable ?_
  have h1 : Continuous fun u : ι → ℝ => S⁻¹ *ᵥ (u - μ) :=
    (Matrix.toLin' S⁻¹).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have h2 : Continuous fun u : ι → ℝ => (u - μ) ⬝ᵥ (S⁻¹ *ᵥ (u - μ)) :=
    (continuous_id.sub continuous_const).dotProduct h1
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul h2))

/-- Helper (no book label, l24:thm:condgauss): the Gaussian density is nonnegative. -/
lemma gaussianPdf_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) (v : ι → ℝ) : 0 ≤ gaussianPdf μ S v := by
  unfold gaussianPdf
  have := hS.det_pos
  positivity

/-- Helper (no book label, l24:thm:affine): a matrix with full column rank is injective. -/
lemma mulVec_injective_of_rank_eq_width {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (h : A.rank = p) :
    Function.Injective A.mulVec := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [← Matrix.rank, h, Module.finrank_fin_fun] at hrn
  have hk : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 0 := by omega
  have := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk)
  exact this

/-- `l24:thm:affine` If `x ~ 𝒩(μ, Σ)` in `ℝⁿ`, `F ∈ ℝ^{p×n}` has full row rank `p` and `b ∈ ℝᵖ`,
then `Fx + b ~ 𝒩(Fμ + b, FΣFᵀ)`. -/
theorem isGaussianVec_affine {p : ℕ} (x : Ω → Fin n → ℝ) (μ : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ)
    (_hx : IsGaussianVec x μ S) (F : Matrix (Fin p) (Fin n) ℝ) (_hF : F.rank = p)
    (b : Fin p → ℝ) :
    IsGaussianVec (fun ω => F *ᵥ x ω + b) (F *ᵥ μ + b) (F * S * Fᵀ) := by
  obtain ⟨hSt, hS, hxm, hlaw⟩ := _hx
  have : IsGaussian (volume.map x) := hlaw ▸ isGaussian_gaussianMeasure μ S hS
  have : IsProbabilityMeasure (volume : Measure Ω) :=
    (Measure.isProbabilityMeasure_map_iff hxm.aemeasurable).mp inferInstance
  obtain ⟨hfm, hmean, hcov⟩ := isGaussianVec_moments x μ S ⟨hSt, hS, hxm, hlaw⟩
  have hFt : Function.Injective Fᵀ.mulVec :=
    mulVec_injective_of_rank_eq_width Fᵀ (by rw [rank_transpose, _hF])
  have hPD : (F * S * Fᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same hFt
  let L : (Fin n → ℝ) →L[ℝ] (Fin p → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin F)
  have hLm : Measurable fun ω => F *ᵥ x ω := L.continuous.measurable.comp hxm
  have hym : Measurable fun ω => F *ᵥ x ω + b := hLm.add_const b
  have hGx : HasGaussianLaw x volume := IsGaussian.hasGaussianLaw hxm.aemeasurable
  have : IsGaussian (volume.map fun ω => F *ᵥ x ω) := (hGx.map_fun L).isGaussian_map
  have hGy : HasGaussianLaw (fun ω => F *ᵥ x ω + b) volume := by
    have : IsGaussian (volume.map fun ω => F *ᵥ x ω + b) := by
      rw [show (fun ω => F *ᵥ x ω + b) = (fun v => v + b) ∘ fun ω => F *ᵥ x ω from rfl,
        ← Measure.map_map (measurable_add_const _) hLm]
      infer_instance
    exact IsGaussian.hasGaussianLaw hym.aemeasurable
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, hSt, Matrix.mul_assoc], hPD,
    hym, map_eq_gaussianMeasure_of_hasGaussianLaw hGy hym _ _ hPD ?_ ?_⟩
  · rw [meanVec_affine hfm, hmean]
  · rw [covMat_eq_crossCovMat, crossCovMat_affine hfm hfm, ← covMat_eq_crossCovMat, hcov]

/-- Helper (no book label, l24:thm:condgauss, l24:cor:gaussmmse): Gaussian conditioning with the
facts about the error `x - x̂`, `x̂ = μx + Σxy Σy⁻¹ (y - μy)`: it is independent of `y`, `𝒩(0, Λ)`,
with mean `0` and covariance `Λ`. -/
lemma gaussian_conditioning_aux [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    let xh : Ω → Fin n → ℝ := fun ω => μx + (Sxy * Sy⁻¹) *ᵥ (y ω - μy)
    Λᵀ = Λ ∧ Λ.PosDef ∧ Measurable x ∧ Measurable y ∧ HasFiniteSecondMoments x ∧
      HasFiniteSecondMoments (fun ω => x ω - xh ω) ∧ IndepFun (fun ω => x ω - xh ω) y ∧
      volume.map (fun ω => x ω - xh ω) = gaussianMeasure 0 Λ ∧
      meanVec (fun ω => x ω - xh ω) = 0 ∧ covMat (fun ω => x ω - xh ω) = Λ ∧
      ∀ᵐ η ∂(volume.map y),
        condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ := by
  intro Λ xh
  obtain ⟨hfx, hfy, hmx, hmy, hcx, hcy, hcxy⟩ :=
    isGaussianVec_sum_moments x y μx μy Sx Sxy Sxyᵀ Sy _hxy
  obtain ⟨-, hS, hzm, hlaw⟩ := _hxy
  obtain ⟨hSy, hΛt, hΛ⟩ := fromBlocks_schur_posDef Sx Sxy Sy hS
  have hSyt : Syᵀ = Sy := by
    have := hSy.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hu : IsUnit Sy.det := isUnit_iff_ne_zero.mpr hSy.det_pos.ne'
  have : IsGaussian (volume.map fun ω => Sum.elim (x ω) (y ω)) :=
    hlaw ▸ isGaussian_gaussianMeasure _ _ hS
  have hz : HasGaussianLaw (fun ω => Sum.elim (x ω) (y ω)) volume :=
    IsGaussian.hasGaussianLaw hzm.aemeasurable
  set K := Sxy * Sy⁻¹ with hK
  set c : Fin n → ℝ := μx - K *ᵥ μy with hc
  let P1 : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Sum.inl i)
  let P2 : (Fin n ⊕ Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Sum.inr j)
  have hxm : Measurable x := P1.continuous.measurable.comp hzm
  have hym : Measurable y := P2.continuous.measurable.comp hzm
  let Kc : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (-K))
  set e₀ : Ω → Fin n → ℝ := fun ω => x ω + (-K) *ᵥ y ω with he₀
  set e : Ω → Fin n → ℝ := fun ω => e₀ ω + -c with he
  have hpair : HasGaussianLaw (fun ω => (e₀ ω, y ω)) volume :=
    hz.map_fun ((P1 + Kc ∘L P2).prod P2)
  have hfKy : HasFiniteSecondMoments fun ω => (-K) *ᵥ y ω := by
    simpa using hfy.affine (-K) 0
  have hfe₀ : HasFiniteSecondMoments e₀ := hfx.add' hfKy
  have hKy : (fun ω => (-K) *ᵥ y ω) = fun ω => (-K) *ᵥ y ω + 0 := by simp
  have hcross : crossCovMat e₀ y = 0 := by
    rw [he₀, crossCovMat_add_left' hfx hfKy hfy,
      show (fun ω => (-K) *ᵥ y ω) = fun ω => (-K) *ᵥ y ω + 0 by simp,
      crossCovMat_affine_left hfy hfy, ← covMat_eq_crossCovMat, hcy, hcxy, hK, Matrix.neg_mul,
      Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one, add_neg_cancel]
  have hind₀ : IndepFun e₀ y :=
    hpair.indepFun_of_covariance_eval (X := fun i ω => e₀ ω i) (Y := fun j ω => y ω j)
      fun i j => congrFun (congrFun hcross i) j
  have he₀m : Measurable e₀ := hxm.add
    ((Matrix.mulVecLin (-K)).continuous_of_finiteDimensional.measurable.comp hym)
  have hem : Measurable e := he₀m.add_const _
  have hind : IndepFun y e := (hind₀.comp (measurable_add_const (-c)) measurable_id).symm
  -- law of e
  have : IsGaussian (volume.map e₀) := hpair.fst.isGaussian_map
  have hGe : HasGaussianLaw e volume := by
    have : IsGaussian (volume.map e) := by
      rw [show e = (fun v => v + -c) ∘ e₀ from rfl,
        ← Measure.map_map (measurable_add_const _) he₀m]
      infer_instance
    exact IsGaussian.hasGaussianLaw hem.aemeasurable
  have hfe : HasFiniteSecondMoments e := by
    simpa [he] using hfe₀.affine 1 (-c)
  have hmeane : meanVec e = 0 := by
    rw [he, meanVec_add' (y := fun _ => -c) hfe₀ (fun _ => memLp_const _), he₀,
      meanVec_add' hfx hfKy, hKy, meanVec_affine hfy, hmx, hmy, hc]
    funext i; simp [meanVec, neg_mulVec]; ring
  have hcove : covMat e = Λ := by
    have h1 : covMat e = covMat e₀ := by
      have := crossCovMat_affine hfe₀ hfe₀ 1 (-c) 1 (-c)
      simp only [one_mulVec, Matrix.one_mul, transpose_one, Matrix.mul_one] at this
      rw [covMat_eq_crossCovMat, covMat_eq_crossCovMat, ← this]
    have hKt : Kᵀ = Sy⁻¹ * Sxyᵀ := by
      rw [hK, transpose_mul, transpose_nonsing_inv, hSyt]
    rw [h1, he₀, covMat_add' hfx hfKy, hKy, crossCovMat_affine_right hfx hfy,
      crossCovMat_affine_left hfy hfx, covMat_eq_crossCovMat (fun ω => (-K) *ᵥ y ω + 0),
      crossCovMat_affine hfy hfy, crossCovMat_comm x y, ← covMat_eq_crossCovMat y, hcx, hcxy, hcy,
      transpose_neg, hKt]
    simp only [Λ, hK, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sy⁻¹ Sy, nonsing_inv_mul _ hu, Matrix.one_mul]
    abel
  have hlawe : volume.map e = gaussianMeasure 0 Λ :=
    map_eq_gaussianMeasure_of_hasGaussianLaw hGe hem 0 Λ hΛ hmeane hcove
  have hlawy : volume.map y = gaussianMeasure μy Sy :=
    map_eq_gaussianMeasure_of_hasGaussianLaw (hz.map_fun P2) hym μy Sy hSy hmy hcy
  set g : (Fin m → ℝ) → Fin n → ℝ := fun η => μx + K *ᵥ (η - μy) with hg
  have hgm : Measurable g := measurable_const.add
    ((Matrix.mulVecLin K).continuous_of_finiteDimensional.measurable.comp
      (measurable_id.sub_const _))
  have hxe : x = fun ω => g (y ω) + e ω := by
    funext ω
    simp only [hg, he, he₀, hc, mulVec_sub, neg_mulVec]
    abel
  have hcd := condDistrib_add_indep_density y e hym hem hind (gaussianPdf μy Sy) (gaussianPdf 0 Λ)
    (measurable_gaussianPdf _ _) (measurable_gaussianPdf _ _) (gaussianPdf_nonneg _ _ hSy)
    (gaussianPdf_nonneg _ _ hΛ) hlawy hlawe g hgm
  have hexh : e = fun ω => x ω - xh ω := by
    funext ω
    simp only [he, he₀, hc, xh, hK, mulVec_sub, neg_mulVec]
    abel
  rw [← hexh]
  refine ⟨hΛt, hΛ, hxm, hym, hfx, hfe, hind.symm, hlawe, hmeane, hcove, ?_⟩
  filter_upwards [hcd] with η hη
  rw [hxe]
  refine hη.trans ?_
  simp only [gaussianMeasure, gaussianPdf, sub_zero, hg]

/-- `l24:thm:conditioning` If `(x, y)` is jointly Gaussian with mean `(μ_x, μ_y)` and positive
definite covariance `[Σ_x, Σ_xy; Σ_yx, Σ_y]`, then given `y = η`, `x` is Gaussian,
`x | (y = η) ~ 𝒩(μ_x + Σ_xyΣ_y⁻¹(η - μ_y), Σ_x - Σ_xyΣ_y⁻¹Σ_yx)`.
DECISION: jointly Gaussian as in `uncorr`, covariance `fromBlocks Σ_x Σ_xy Σ_xyᵀ Σ_y`; the
conditional distribution is `condDistrib x y volume η` for almost every `η` (law of `y`);
"is Gaussian" includes `Λ = Λᵀ > 0`. -/
theorem gaussian_conditioning [IsProbabilityMeasure (volume : Measure Ω)] (x : Ω → Fin n → ℝ)
    (y : Ω → Fin m → ℝ) (μx : Fin n → ℝ) (μy : Fin m → ℝ) (Sx : Matrix (Fin n) (Fin n) ℝ)
    (Sxy : Matrix (Fin n) (Fin m) ℝ) (Sy : Matrix (Fin m) (Fin m) ℝ)
    (_hxy : IsGaussianVec (fun ω => Sum.elim (x ω) (y ω)) (Sum.elim μx μy)
      (fromBlocks Sx Sxy Sxyᵀ Sy)) :
    let Λ := Sx - Sxy * Sy⁻¹ * Sxyᵀ
    Λᵀ = Λ ∧ Λ.PosDef ∧
      ∀ᵐ η ∂(volume.map y),
        condDistrib x y volume η = gaussianMeasure (μx + (Sxy * Sy⁻¹) *ᵥ (η - μy)) Λ := by
  intro Λ
  obtain ⟨h1, h2, -, -, -, -, -, -, -, -, h3⟩ :=
    gaussian_conditioning_aux x y μx μy Sx Sxy Sy _hxy
  exact ⟨h1, h2, h3⟩

/-- Helper (no book label, l24:ex:nonlinear): a variable with mass `1/3` at each of `-1, 0, 1`
takes only those values almost surely. -/
lemma ae_mem_three [IsProbabilityMeasure (volume : Measure Ω)] {y : Ω → ℝ} (hy : Measurable y)
    (h1 : volume (y ⁻¹' {-1}) = 1 / 3) (h2 : volume (y ⁻¹' {0}) = 1 / 3)
    (h3 : volume (y ⁻¹' {1}) = 1 / 3) : ∀ᵐ ω, y ω = -1 ∨ y ω = 0 ∨ y ω = 1 := by
  have hs : MeasurableSet (y ⁻¹' {-1, 0, 1}) := hy (by measurability)
  have hU : y ⁻¹' {-1, 0, 1} = y ⁻¹' {-1} ∪ (y ⁻¹' {0} ∪ y ⁻¹' {1}) := by
    ext ω; simp
  have hm : volume (y ⁻¹' {-1, 0, 1}) = 1 := by
    rw [hU, measure_union, measure_union, h1, h2, h3]
    · rw [ENNReal.div_add_div_same, ENNReal.div_add_div_same]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    · exact Set.disjoint_left.mpr fun ω h h' => by simp_all
    · exact hy (measurableSet_singleton _)
    · exact Set.disjoint_left.mpr fun ω h h' => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at h h'
        rcases h' with h' | h' <;> linarith
    · exact (hy (measurableSet_singleton _)).union (hy (measurableSet_singleton _))
  have := (prob_compl_eq_zero_iff hs).mpr hm
  rw [ae_iff]
  convert this using 2
  ext ω; simp

/-- Helper (no book label, l24:ex:nonlinear): `E[g(y)] = (g(-1) + g(0) + g(1))/3` for such `y`. -/
lemma integral_comp_three [IsProbabilityMeasure (volume : Measure Ω)] {y : Ω → ℝ}
    (hy : Measurable y)
    (h1 : volume (y ⁻¹' {-1}) = 1 / 3) (h2 : volume (y ⁻¹' {0}) = 1 / 3)
    (h3 : volume (y ⁻¹' {1}) = 1 / 3) (g : ℝ → ℝ) :
    ∫ ω, g (y ω) = (g (-1) + g 0 + g 1) / 3 := by
  have hae := ae_mem_three hy h1 h2 h3
  have hm : ∀ v : ℝ, MeasurableSet (y ⁻¹' {v}) := fun v => hy (measurableSet_singleton v)
  have hpt : (fun ω => g (y ω)) =ᵐ[volume] fun ω =>
      (y ⁻¹' {-1}).indicator (fun _ => g (-1)) ω +
        ((y ⁻¹' {0}).indicator (fun _ => g 0) ω + (y ⁻¹' {1}).indicator (fun _ => g 1) ω) := by
    filter_upwards [hae] with ω hω
    rcases hω with h | h | h <;> norm_num [Set.indicator, h]
  have hr : ∀ v : ℝ, volume (y ⁻¹' {v}) = 1 / 3 → volume.real (y ⁻¹' {v}) = 1 / 3 := by
    intro v hv; rw [measureReal_def, hv]; simp
  have hi : ∀ v c : ℝ, Integrable (fun ω => (y ⁻¹' {v}).indicator (fun _ => c) ω) :=
    fun v c => (integrable_const c).indicator (hm v)
  have hi2 : Integrable (fun ω => (y ⁻¹' {0}).indicator (fun _ => g 0) ω +
      (y ⁻¹' {1}).indicator (fun _ => g 1) ω) := (hi 0 (g 0)).add (hi 1 (g 1))
  rw [integral_congr_ae hpt, integral_add (hi _ _) hi2, integral_add (hi _ _) (hi _ _),
    integral_indicator_const _ (hm _), integral_indicator_const _ (hm _),
    integral_indicator_const _ (hm _), hr _ h1, hr _ h2, hr _ h3]
  simp only [smul_eq_mul]; ring

/-! ## Numeric bounds on the standard normal distribution (`l24:ex:condplane`)

The alternating Taylor bounds of `e^{-y}` (`y ≥ 0`), integrated termwise, bracket
`∫_{-c}^{c} e^{-x²/2} dx` between consecutive partial sums; with `3.1415 < π < 3.1416` this gives
`Pr(|N(0,1)| ≤ 1.645) ∈ (0.8995, 0.9005)`. -/

section NormalCDF

open Finset Real

/-- Helper (no book label, l24:ex:condplane): the Taylor polynomial `∑_{k<n} (-y)^k / k!` of
`e^{-y}`. -/
noncomputable def expNegTaylor (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range n, (-y) ^ k / (k.factorial : ℝ)

/-- Helper (no book label, l24:ex:condplane): `d/dy T_{n+1}(y) = -T_n(y)`. -/
theorem hasDerivAt_expNegTaylor_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (expNegTaylor (n + 1)) (-expNegTaylor n y) y := by
  induction n with
  | zero =>
    have h : expNegTaylor 1 = fun _ => 1 := by funext z; simp [expNegTaylor]
    rw [h, show -expNegTaylor 0 y = 0 by simp [expNegTaylor]]
    exact hasDerivAt_const y (1 : ℝ)
  | succ n ih =>
    have hT : expNegTaylor (n + 1 + 1) =
        fun z => expNegTaylor (n + 1) z + (-z) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext z; simp only [expNegTaylor]; rw [sum_range_succ]
    have hm : HasDerivAt (fun z : ℝ => (-z) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (-((-y) ^ n / (n.factorial : ℝ))) y := by
      have h1 := ((hasDerivAt_neg y).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
      convert h1 using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [hT]
    convert ih.add hm using 1
    simp only [expNegTaylor, sum_range_succ]
    ring

/-- Helper (no book label, l24:ex:condplane): the alternating Taylor bounds of `e^{-y}`,
`y ≥ 0`: `(-1)ⁿ (e^{-y} - ∑_{k<n} (-y)^k / k!) ≥ 0`. -/
theorem expNegTaylor_alternating (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (-1) ^ n * (Real.exp (-y) - expNegTaylor n y) := by
  induction n generalizing y with
  | zero => simp [expNegTaylor, (Real.exp_pos _).le]
  | succ n ih =>
    set g : ℝ → ℝ := fun z => (-1) ^ (n + 1) * (Real.exp (-z) - expNegTaylor (n + 1) z)
    have hg : ∀ z, HasDerivAt g ((-1) ^ n * (Real.exp (-z) - expNegTaylor n z)) z := fun z => by
      have h := (((Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).sub
        (hasDerivAt_expNegTaylor_succ n z)).const_mul ((-1 : ℝ) ^ (n + 1))
      exact h.congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun z _ => (hg z).continuousAt.continuousWithinAt)
        (fun z _ => (hg z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [(hg z).deriv]
      rw [interior_Ici] at hz
      exact ih (le_of_lt hz)
    have h0 : g 0 = 0 := by
      simp only [g, neg_zero, Real.exp_zero]
      rw [show expNegTaylor (n + 1) 0 = 1 by
        simp only [expNegTaylor, neg_zero]
        rw [sum_range_succ']
        simp]
      ring
    have := hmono Set.self_mem_Ici (Set.mem_Ici.2 hy) hy
    rwa [h0] at this

/-- Helper (no book label, l24:ex:condplane): `∫_{-c}^{c} T_n(x²/2) dx`, termwise. -/
noncomputable def gaussTaylorInt (n : ℕ) (c : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 / 2 : ℝ) ^ k / (k.factorial : ℝ) * (2 * c ^ (2 * k + 1) / (2 * k + 1))

/-- Helper (no book label, l24:ex:condplane): `∫_{-c}^{c} T_n(x²/2) dx = gaussTaylorInt n c`. -/
theorem integral_expNegTaylor_sq (n : ℕ) (c : ℝ) :
    ∫ x in -c..c, expNegTaylor n (x ^ 2 / 2) = gaussTaylorInt n c := by
  simp only [expNegTaylor, gaussTaylorInt]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    apply Continuous.intervalIntegrable; fun_prop]
  refine sum_congr rfl fun k _ => ?_
  have h : (fun x : ℝ => (-(x ^ 2 / 2)) ^ k / (k.factorial : ℝ)) =
      fun x => (-1 / 2 : ℝ) ^ k / (k.factorial : ℝ) * x ^ (2 * k) := by
    funext x; rw [pow_mul]; ring
  rw [h, intervalIntegral.integral_const_mul, integral_pow, Odd.neg_pow ⟨k, by ring⟩]
  congr 1
  push_cast
  ring

/-- Helper (no book label, l24:ex:condplane): `∫_{-c}^{c} e^{-x²/2} dx` lies between consecutive
partial sums: `(-1)ⁿ (∫_{-c}^{c} e^{-x²/2} dx - gaussTaylorInt n c) ≥ 0` for `c ≥ 0`. -/
theorem gaussTaylorInt_alternating (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (-1) ^ n * ((∫ x in -c..c, Real.exp (-(x ^ 2 / 2))) - gaussTaylorInt n c) := by
  rw [← integral_expNegTaylor_sq, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; simp only [expNegTaylor]; fun_prop),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_nonneg (by linarith) fun x _ =>
    expNegTaylor_alternating n (by positivity)

/-- Helper (no book label, l24:ex:condplane): the mass of `𝒩(μ, 1)` on `[μ - c, μ + c]` is
`(2π)^{-1/2} ∫_{-c}^{c} e^{-x²/2} dx`. -/
theorem gaussianReal_Icc_eq (μ c : ℝ) (hc : 0 ≤ c) :
    (gaussianReal μ 1 (Set.Icc (μ - c) (μ + c))).toReal =
      (Real.sqrt (2 * π))⁻¹ * ∫ x in -c..c, Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have h := intervalIntegral.integral_comp_sub_right
    (fun x => (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))) (a := μ - c) (b := μ + c) μ
  simp only [sub_sub_cancel_left, add_sub_cancel_left] at h
  have hf : (fun x => gaussianPDFReal μ 1 x) =
      fun x => (Real.sqrt (2 * π))⁻¹ * Real.exp (-((x - μ) ^ 2 / 2)) := by
    funext x; simp only [gaussianPDFReal, NNReal.coe_one, mul_one]; ring_nf
  rw [hf, h, intervalIntegral.integral_const_mul, ENNReal.toReal_ofReal]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith)
    fun x _ => (Real.exp_pos _).le)

/-- Helper (no book label, l24:ex:condplane): `Pr(|N(0,1)| ≤ 1.645) ≈ 0.90`, to within
`0.005`, for `𝒩(μ, 1)` on `[μ - 1.645, μ + 1.645]`. -/
theorem gaussianReal_Icc_1645 (μ : ℝ) :
    |(gaussianReal μ 1 (Set.Icc (μ - 1.645) (μ + 1.645))).toReal - 0.90| < 0.005 := by
  rw [gaussianReal_Icc_eq μ 1.645 (by norm_num)]
  have hL := gaussTaylorInt_alternating 8 (c := 1.645) (by norm_num)
  have hU := gaussTaylorInt_alternating 9 (c := 1.645) (by norm_num)
  set I := ∫ x in -1.645..1.645, Real.exp (-(x ^ 2 / 2))
  have hG8 : (2.2559 : ℝ) < gaussTaylorInt 8 1.645 := by
    simp only [gaussTaylorInt, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  have hG9 : gaussTaylorInt 9 1.645 < (2.2561 : ℝ) := by
    simp only [gaussTaylorInt, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  have hIL : 2.2559 < I := by norm_num at hL; linarith
  have hIU : I < 2.2561 := by norm_num at hU; linarith
  have hs1 : (2.5065 : ℝ) < Real.sqrt (2 * π) :=
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith [Real.pi_gt_d4])
  have hs2 : Real.sqrt (2 * π) < 2.5067 :=
    (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [Real.pi_lt_d4])
  have hs0 : 0 < Real.sqrt (2 * π) := by linarith
  rw [← div_eq_inv_mul, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs0]; nlinarith
  · rw [sub_lt_comm, lt_div_iff₀ hs0]; nlinarith

end NormalCDF

end LinearSystems

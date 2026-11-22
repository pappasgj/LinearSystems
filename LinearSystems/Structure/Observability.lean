/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.Matrix
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.Integrals
import LinearSystems.Model.LTV
import LinearSystems.Structure.Controllability

/-!
# Observability (continuous and discrete time)

When the output determines the initial state: the observability Gramian and the rank test.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch14.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.

Inputs and outputs are indexed by any finite types `ι`, `κ` (LIBRARY.md, D3); the book
layer instantiates them at `Fin m`, `Fin p`. States stay indexed by `Fin n`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology ProbabilityTheory
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `forcedOutput` (book l14:pro:knowninput, via l07:thm:forced): the output
`y(t) = C x(t) + D u(t)` of `ẋ = Ax + Bu`, `y = Cx + Du` from `x(0) = x₀`, with `x(t)` given by
the variation-of-constants formula `finalState A B t x₀ u = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ)dτ`.
DECISION: defined by the formula (as `finalState` in Ch. 13), not as an ODE solution. -/
noncomputable def forcedOutput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (D : Matrix κ ι ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → ι → ℝ) (t : ℝ) : κ → ℝ :=
  C *ᵥ finalState A B t x₀ u + D *ᵥ u t

/-- Dictionary entry `observableOn` (book l14:def:observable): `ẋ = Ax`, `y = Cx` is observable
on
`[0, T]`: two initial states with the same output `Ce^{At}x` on `[0, T]` are equal.
DECISION: defined for every real `T`; the book's `T > 0` is a hypothesis of each theorem
(as for `ControllableOn`). -/
def ObservableOn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (T : ℝ) : Prop :=
  ∀ x x' : Fin n → ℝ,
    (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) → x = x'

/-- Dictionary entry `obsOp` (book l14:def:operator): the observability operator
`(𝓛_o x)(t) = Ce^{At}x`.
DECISION: the signal is defined for every real `t`; only `t ∈ [0, T]` matters (`𝒴_T` is
the set of signals continuous on `[0, T]`, compared on `[0, T]`). -/
noncomputable def obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ → κ → ℝ :=
  fun t => C *ᵥ (expm A t *ᵥ x)

/-- Dictionary entry `obsAdj` (book l14:pro:adjoint): `𝓛_o^* y = ∫₀ᵀ e^{Aᵀt}Cᵀ y(t) dt`.
DECISION: a function on all signals; its value on a non-integrable signal is the junk
value of the interval integral (pair it with `ContinuousOn y (Set.Icc 0 T)`). -/
noncomputable def obsAdj (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (T : ℝ) (y : ℝ → κ → ℝ) : Fin n → ℝ :=
  ∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)

/-- Dictionary entry `obsGramian` (book l14:def:gramian): `W_o(0, T) = ∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt`,
entrywise (the first form of the definition). -/
noncomputable def obsGramian (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ)
    (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in (0)..T, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j

/-- Dictionary entry `obsGramianInf` (book l14:thm:infinite): `W_{o,∞} = ∫₀^∞ e^{Aᵀt}CᵀCe^{At}
dt`,
entrywise (a Bochner integral over `(0, ∞)`; junk `0` where not integrable). -/
noncomputable def obsGramianInf (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in Set.Ioi 0, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j

/-- Dictionary entry `obsMatrix` (book l14:def:obsmatrix): `𝒪(A, C) = [C; CA; …; CA^{n-1}]`,
rows
indexed by `(k, i)` = row `i` of `CA^k`. -/
def obsMatrix (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) :
    Matrix (Fin n × κ) (Fin n) ℝ :=
  Matrix.of fun q j => (C * A ^ (q.1 : ℕ)) q.2 j

/-- Dictionary entry `obsMatrixN` (book l14:thm:dt): the `N`-step observability matrix
`𝒪_N = [C; CA; …; CA^{N-1}]`, rows indexed by `(k, i)`. -/
def obsMatrixN (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (N : ℕ) :
    Matrix (Fin N × κ) (Fin n) ℝ :=
  Matrix.of fun q j => (C * A ^ (q.1 : ℕ)) q.2 j

/-- Dictionary entry `observableIn` (book l14:def:dt): `x(t+1) = Ax(t)`, `y(t) = Cx(t)` is
observable in `N` steps: `x(0)` is determined by `y(0), …, y(N-1)`, where `y(t) = CAᵗx(0)`. -/
def ObservableIn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (N : ℕ) : Prop :=
  ∀ x x' : Fin n → ℝ, (∀ t < N, C *ᵥ (A ^ t *ᵥ x) = C *ᵥ (A ^ t *ᵥ x')) → x = x'

/-- Dictionary entry `reconstructibleIn` (book l14:def:dt): reconstructible in `N` steps: `x(N)
= Aᴺx(0)`
is determined by `y(0), …, y(N-1)`. -/
def ReconstructibleIn (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (N : ℕ) :
    Prop :=
  ∀ x x' : Fin n → ℝ, (∀ t < N, C *ᵥ (A ^ t *ᵥ x) = C *ᵥ (A ^ t *ᵥ x')) →
    A ^ N *ᵥ x = A ^ N *ᵥ x'

/-- Helper (no book label, l14:thm:duality (ii)): `W_o(A, C) = W_c(Aᵀ, Cᵀ)`. -/
lemma obsGramian_eq_gramian (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) : obsGramian A C T = gramian Aᵀ Cᵀ T := by
  ext i j
  simp only [obsGramian, gramian, of_apply, expm_transpose, transpose_transpose]

/-- Helper (no book label, l14:thm:duality (iv)): `(A, C)` is observable on `[0, T]` iff
`(Aᵀ, Cᵀ)` is controllable on `[0, T]`. -/
lemma observableOn_iff_controllableOn (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔ ControllableOn Aᵀ Cᵀ T := by
  obtain ⟨h1, -, -, h4⟩ := gramian_test_parts Aᵀ Cᵀ T hT
  rw [h1, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have key : ∀ z, gramian Aᵀ Cᵀ T *ᵥ z = 0 ↔ ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ z) = 0 := by
    intro z
    have := congrArg (z ∈ ·) h4
    simpa [vecMul_expm_transpose] using this
  constructor
  · intro h x y hxy
    have h0 := (key (x - y)).1 (by rw [mulVec_sub, hxy, sub_self])
    exact h x y fun t ht => by
      have := h0 t ht
      rwa [mulVec_sub, mulVec_sub, sub_eq_zero] at this
  · intro h x y hxy
    apply h
    rw [← sub_eq_zero, ← mulVec_sub]
    exact (key _).2 fun t ht => by rw [mulVec_sub, mulVec_sub, hxy t ht, sub_self]

/-- Helper (no book label): the output `t ↦ Ce^{At}x` is continuous. -/
lemma continuous_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (x : Fin n → ℝ) : Continuous (obsOp A C x) :=
  continuous_const.matrix_mulVec ((continuous_expm A).matrix_mulVec continuous_const)

/-- Helper (no book label, l14:pro:adjoint): `⟨𝓛_o x, y⟩ = x ⬝ 𝓛_o^* y` for `y ∈ 𝒴_T`. -/
lemma obsOp_dot (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 ≤ T) (x : Fin n → ℝ) {y : ℝ → Fin p → ℝ} (hy : ContinuousOn y (Set.Icc 0 T)) :
    ∫ t in (0)..T, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsAdj A C T y := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v => x ⬝ᵥ v
      map_add' := dotProduct_add x
      map_smul' := fun c v => dotProduct_smul c x v }
  have hg : ContinuousOn (fun t => (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)) (Set.Icc 0 T) :=
    continuousOn_mulVec (continuous_expm A).matrix_transpose.continuousOn
      (continuousOn_mulVec continuousOn_const hy)
  rw [obsAdj, ← show (∫ t in (0)..T, x ⬝ᵥ ((expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t))) =
      x ⬝ᵥ ∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t) from
    L.intervalIntegral_comp_comm (hg.intervalIntegrable_of_Icc hT)]
  congr 1; ext t
  simp only [obsOp]
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]

/-- Helper (no book label, l14:pro:adjoint): `𝓛_o^*𝓛_o x = W_o(0, T)x`. -/
lemma obsAdj_obsOp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ)
    (x : Fin n → ℝ) : obsAdj A C T (obsOp A C x) = obsGramian A C T *ᵥ x := by
  rw [obsGramian, matrix_intervalIntegral_mulVec]
  · simp only [obsAdj, obsOp, mulVec_mulVec, Matrix.mul_assoc]
  · exact (((continuous_expm A).matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul (continuous_expm A)

/-- Helper (no book label): `W_o(0, T)` is symmetric. -/
lemma obsGramian_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) : (obsGramian A C T)ᵀ = obsGramian A C T := by
  rw [obsGramian_eq_gramian, gramian_transpose]

/-- Helper (no book label, l14:thm:gramian): `W_o(0, T)x = 0` iff `Ce^{At}x = 0` on
`[0, T]`. -/
lemma obsGramian_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) (x : Fin n → ℝ) :
    obsGramian A C T *ᵥ x = 0 ↔ ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0 := by
  have := congrArg (x ∈ ·) (gramian_test_parts Aᵀ Cᵀ T hT).2.2.2
  simpa [obsGramian_eq_gramian, vecMul_expm_transpose] using this

/-- Helper (no book label, l14:thm:gramian): `𝓝(𝓛_o) = 𝓝(W_o(0, T))`. -/
lemma obsNull_eq_ker (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply,
    obsGramian_mulVec_eq_zero_iff A C hT, obsOp]

/-- Helper (no book label, l14:thm:gramian): `𝓡(W_o(0, T)) = 𝓝(W_o(0, T))^⊥`. -/
lemma obsGramian_range_eq_orth (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) :
    (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {z | ∀ x ∈ (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)),
        x ⬝ᵥ z = 0} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩ x hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply] at hx
    rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, obsGramian_transpose, hx,
      zero_dotProduct]
  · intro h
    refine mem_range_of_orth_ker _ z fun w hw => ?_
    rw [obsGramian_transpose] at hw
    rw [dotProduct_comm]
    exact h w (by simpa using hw)

/-- Helper (no book label, l14:thm:gramian): `𝓡(𝓛_o^*) = 𝓡(W_o(0, T))`. -/
lemma obsAdj_image_eq (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 < T) :
    {v : Fin n → ℝ | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} =
      (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [obsGramian_range_eq_orth]
    intro x hx
    rw [← obsNull_eq_ker A C hT] at hx
    simp only [Set.mem_ofPred_eq] at hx
    rw [← obsOp_dot A C hT.le x hy,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le hT.le] at ht
    simp [hx t ht]
  · rintro ⟨z, rfl⟩
    exact ⟨obsOp A C z, (continuous_obsOp A C z).continuousOn, obsAdj_obsOp A C T z⟩

/-- Helper (no book label, l14:thm:gramian): observable on `[0, T]` iff `W_o(0, T)` is
invertible. -/
lemma observableOn_iff_isUnit_obsGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔ IsUnit (obsGramian A C T).det := by
  rw [observableOn_iff_controllableOn A C hT, (gramian_test_parts Aᵀ Cᵀ T hT).1,
    obsGramian_eq_gramian]

/-- Helper (no book label, l14:thm:duality (i)): `𝒪(A, C)ᵀ = 𝒞(Aᵀ, Cᵀ)`. -/
lemma obsMatrix_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (obsMatrix A C)ᵀ = ctrbMatrix Aᵀ Cᵀ := by
  ext i q
  simp only [transpose_apply, obsMatrix, ctrbMatrix, of_apply, ← transpose_pow, ← transpose_mul]

/-- Helper (no book label, l14:thm:kalman): for `T > 0`, observable on `[0, T]` iff
`rank 𝒪(A, C) = n`. -/
lemma observableOn_iff_rank (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) : ObservableOn A C T ↔ (obsMatrix A C).rank = n := by
  rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_rank_ctrb _ _ hT,
    ← obsMatrix_transpose, rank_transpose]

/-- Helper (no book label): `xᵀ(Aᵀ)ᵏCᵀ` is `CAᵏx` read as a row vector. -/
lemma vecMul_pow_transpose (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (k : ℕ) (x : Fin n → ℝ) : x ᵥ* (Aᵀ ^ k * Cᵀ) = C *ᵥ (A ^ k *ᵥ x) := by
  rw [← transpose_pow, ← transpose_mul, vecMul_transpose, mulVec_mulVec]

/-- Helper (no book label, l14:thm:kalman): `𝒪x = 0` iff `CAᵏx = 0` for every `k`. -/
lemma obsMatrix_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrix A C *ᵥ x = 0 ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := by
  rw [← vecMul_transpose, obsMatrix_transpose, vecMul_ctrbMatrix_eq_zero_iff]
  simp only [vecMul_pow_transpose]

/-- Helper (no book label, l14:thm:kalman): for `T > 0`, `Ce^{At}x = 0` on `[0, T]` iff
`CAᵏx = 0` for every `k`. -/
lemma obs_expm_iff_pow (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) {T : ℝ}
    (hT : 0 < T) (x : Fin n → ℝ) :
    (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0) ↔ ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := by
  simp only [← vecMul_expm_transpose, ← vecMul_pow_transpose]
  exact ⟨vecMul_pow_eq_zero _ _ x hT, fun h t _ => vecMul_expm_eq_zero _ _ x h t⟩

/-- Helper (no book label, l14:thm:infinite): `W_{o,∞}(A, C) = W_{c,∞}(Aᵀ, Cᵀ)`. -/
lemma obsGramianInf_eq_gramianInf (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : obsGramianInf A C = gramianInf Aᵀ Cᵀ := by
  ext i j
  simp only [obsGramianInf, gramianInf, of_apply, expm_transpose, transpose_transpose]

/-- Helper (no book label): the free discrete-time response is `x(t) = Aᵗx(0)`. -/
lemma dtState_free (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (t : ℕ) :
    dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t = A ^ t *ᵥ x := by
  induction t with
  | zero => simp [dtState]
  | succ t ih => rw [dtState, ih, zero_mulVec, add_zero, mulVec_mulVec, ← pow_succ']

/-- Helper (no book label, l14:thm:dt): row `(k, i)` of `𝒪_N x` is `(CAᵏx)ᵢ`. -/
lemma obsMatrixN_mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (x : Fin n → ℝ) (k : Fin N) (i : Fin p) :
    (obsMatrixN A C N *ᵥ x) (k, i) = (C *ᵥ (A ^ (k : ℕ) *ᵥ x)) i := by
  rw [mulVec_mulVec]
  rfl

/-- Helper (no book label, l14:thm:dt): `𝒪_N x = 0` iff `CAᵏx = 0` for `k < N`. -/
lemma obsMatrixN_mulVec_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) (x : Fin n → ℝ) :
    obsMatrixN A C N *ᵥ x = 0 ↔ ∀ k < N, C *ᵥ (A ^ k *ᵥ x) = 0 := by
  constructor
  · intro h k hk
    ext i
    have := congrFun h (⟨k, hk⟩, i)
    rwa [obsMatrixN_mulVec_apply] at this
  · intro h
    ext ⟨k, i⟩
    rw [obsMatrixN_mulVec_apply, h k k.isLt]
    rfl

/-- Helper (no book label, l14:thm:dt): observable in `N` steps iff `𝓝(𝒪_N) = 0`. -/
lemma observableIn_iff_ker (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) : ObservableIn A C N ↔ ∀ x, obsMatrixN A C N *ᵥ x = 0 → x = 0 := by
  simp only [obsMatrixN_mulVec_eq_zero_iff]
  constructor
  · intro h x hx
    exact h x 0 fun t ht => by rw [hx t ht]; simp
  · intro h x x' hx
    rw [← sub_eq_zero]
    exact h _ fun t ht => by rw [mulVec_sub, mulVec_sub, hx t ht, sub_self]

/-- `l14:pro:knowninput` With a recorded input `u` on `[0, T]`, the signal
`ŷ(t) = y(t) - ∫₀ᵗ Ce^{A(t-τ)}Bu(τ) dτ - Du(t)` is the zero-input response `Ce^{At}x(0)`;
consequently `x(0)` is determined by `(u, y)` on `[0, T]` iff it is determined by the
zero-input response of `ẋ = Ax`, `y = Cx`.
DECISION: the output `y` is `forcedOutput` (variation of constants). DECISION: "`ŷ`
is computable from the record without knowledge of `x(0)`" is the displayed formula, which uses
only `u` and `y`. DECISION: "`x(0)` can be determined" is injectivity of `x(0) ↦` record on
`[0, T]`; for the zero-input response this is `ObservableOn`. The recorded input is
`Admissible T u` (approved input class). -/
theorem knownInput (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℝ) (hT : 0 < T)
    (u : ℝ → Fin m → ℝ) (hu : Admissible T u) :
    (∀ x₀ : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t - (∫ τ in (0)..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)))
        - D *ᵥ u t = C *ᵥ (expm A t *ᵥ x₀)) ∧
    ((∀ x₀ x₀' : Fin n → ℝ,
        (∀ t ∈ Set.Icc 0 T, forcedOutput A B C D x₀ u t = forcedOutput A B C D x₀' u t) →
          x₀ = x₀') ↔ ObservableOn A C T) := by
  have _ := hT -- `0 < T` is not needed
  have key : ∀ x₀ : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t - (∫ τ in (0)..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)))
        - D *ᵥ u t = C *ᵥ (expm A t *ᵥ x₀) := by
    intro x₀ t ht
    have hut : Admissible t u :=
      hu.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl)
    have hint : IntervalIntegrable (fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ)) volume 0 t := by
      simpa only [mulVec_mulVec] using reachOp_integrable A B ht.1 hut
    have hcomm : (∫ τ in (0)..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ))) =
        C *ᵥ ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ u τ) :=
      (LinearMap.toContinuousLinearMap C.mulVecLin).intervalIntegral_comp_comm hint
    rw [hcomm, forcedOutput, finalState, mulVec_add]
    abel
  refine ⟨key, ?_⟩
  have hfo : ∀ x₀ x₀' : Fin n → ℝ, ∀ t ∈ Set.Icc 0 T,
      forcedOutput A B C D x₀ u t = forcedOutput A B C D x₀' u t ↔
        C *ᵥ (expm A t *ᵥ x₀) = C *ᵥ (expm A t *ᵥ x₀') := by
    intro x₀ x₀' t ht
    rw [← key x₀ t ht, ← key x₀' t ht, sub_left_inj, sub_left_inj]
  exact ⟨fun h x x' hx => h x x' fun t ht => (hfo x x' t ht).2 (hx t ht),
    fun h x x' hx => h x x' fun t ht => (hfo x x' t ht).1 (hx t ht)⟩

/-- `l14:def:observable` Observability on `[0, T]`, unfolded: two initial states that produce
the same output `Ce^{At}x(0)` on `[0, T]` are equal.
DECISION: `ObservableOn` is defined for every real `T`; the book's `T > 0` is the
hypothesis `hT`. -/
theorem observableOn_iff_formula (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ x x' : Fin n → ℝ,
        (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) → x = x' := by
  have _ := hT -- `0 < T` is not needed
  exact Iff.rfl

/-- `l14:def:operator` (part: the assertions inside the definition) The observability operator
`(𝓛_o x)(t) = Ce^{At}x` (`obsOp`): its formula; `𝒴_T`, the continuous signals on
`[0, T]`, is a vector space on which `⟨y, w⟩ = ∫₀ᵀ y(t)ᵀw(t) dt` is defined and is an inner
product (symmetric, linear in the first argument, `⟨y, y⟩ ≥ 0`, `⟨y, y⟩ = 0` only for
`y = 0` on `[0, T]`); `𝓛_o` maps `ℝⁿ` into `𝒴_T` and is linear.
DECISION: signals are functions `ℝ → Fin p → ℝ`; `𝒴_T` is the set of those continuous on
`[0, T]` (`ContinuousOn y (Set.Icc 0 T)`), two signals being equal in `𝒴_T` when they agree on
`[0, T]`.
Binder scope: the linearity clause parenthesizes the first integral, `a * (∫ …) + b * ∫ …`; without
the parentheses Lean read the second integral
inside the first, which made the clause false. -/
theorem obsOp_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ (x : Fin n → ℝ) (t : ℝ), obsOp A C x t = C *ᵥ (expm A t *ᵥ x)) ∧
    ContinuousOn (0 : ℝ → Fin p → ℝ) (Set.Icc 0 T) ∧
    (∀ (y w : ℝ → Fin p → ℝ) (a b : ℝ), ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → ContinuousOn (a • y + b • w) (Set.Icc 0 T)) ∧
    (∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
      IntervalIntegrable (fun t => y t ⬝ᵥ w t) volume 0 T) ∧
    (∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) → ContinuousOn w (Set.Icc 0 T) →
      ∫ t in (0)..T, y t ⬝ᵥ w t = ∫ t in (0)..T, w t ⬝ᵥ y t) ∧
    (∀ (y w v : ℝ → Fin p → ℝ) (a b : ℝ), ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → ContinuousOn v (Set.Icc 0 T) →
      ∫ t in (0)..T, (a • y t + b • w t) ⬝ᵥ v t =
        a * (∫ t in (0)..T, y t ⬝ᵥ v t) + b * ∫ t in (0)..T, w t ⬝ᵥ v t) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      0 ≤ ∫ t in (0)..T, y t ⬝ᵥ y t ∧
      (∫ t in (0)..T, y t ⬝ᵥ y t = 0 ↔ ∀ t ∈ Set.Icc 0 T, y t = 0)) ∧
    (∀ x : Fin n → ℝ, ContinuousOn (obsOp A C x) (Set.Icc 0 T)) ∧
    (∀ (x x' : Fin n → ℝ) (a b : ℝ),
      obsOp A C (a • x + b • x') = a • obsOp A C x + b • obsOp A C x') := by
  have hII : ∀ y w : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) →
      ContinuousOn w (Set.Icc 0 T) → IntervalIntegrable (fun t => y t ⬝ᵥ w t) volume 0 T :=
    fun y w hy hw => (continuousOn_dotProduct hy hw).intervalIntegrable_of_Icc hT.le
  refine ⟨fun x t => rfl, continuousOn_const,
    fun y w a b hy hw => (hy.const_smul a).add (hw.const_smul b), hII,
    fun y w _ _ => by simp_rw [dotProduct_comm], fun y w v a b hy hw hv => ?_,
    fun y hy => ⟨intervalIntegral.integral_nonneg hT.le fun t _ =>
      Fintype.sum_nonneg fun j => mul_self_nonneg _, ?_⟩,
    fun x => (continuous_obsOp A C x).continuousOn, fun x x' a b => ?_⟩
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [intervalIntegral.integral_add ((hII y v hy hv).const_mul a)
      ((hII w v hw hv).const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  · constructor
    · intro h0
      rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (f := fun t => y t ⬝ᵥ y t)
        hT.le (Filter.Eventually.of_forall fun t => by
          exact Fintype.sum_nonneg fun j => mul_self_nonneg _) (hII y y hy hy),
        Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
      have := Measure.eqOn_Icc_of_ae_eq volume hT.ne h0 (continuousOn_dotProduct hy hy)
        continuousOn_const
      intro t ht
      exact dotProduct_self_eq_zero.mp (this ht)
    · intro h
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
      intro t ht
      rw [Set.uIcc_of_le hT.le] at ht
      simp [h t ht]
  · ext t : 1
    simp only [obsOp, Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul]

/-- `l14:thm:injective` Observable on `[0, T]` iff `𝓛_o` is injective, i.e.
`𝓝(𝓛_o) = {x : Ce^{At}x = 0 for all t ∈ [0, T]} = {0}`; in general `𝓝(𝓛_o)` is the set of
initial states with zero output on `[0, T]`, and two initial states produce the same output iff
their difference lies in `𝓝(𝓛_o)`.
DECISION: `𝓝(𝓛_o)` is `{x | 𝓛_o x = 0 on [0, T]}` (equality in `𝒴_T`). -/
theorem observableOn_iff_injective (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0} ∧
    (ObservableOn A C T ↔ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} = {0}) ∧
    ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) ↔
      x - x' ∈ {z : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C z t = 0} := by
  have _ := hT -- `0 < T` is not needed
  have hsub : ∀ x x' t, obsOp A C (x - x') t = obsOp A C x t - obsOp A C x' t :=
    fun x x' t => by simp only [obsOp, mulVec_sub]
  have h4 : ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) ↔
      x - x' ∈ {z : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C z t = 0} := fun x x' => by
    simp only [Set.mem_ofPred_eq, hsub, sub_eq_zero]
  have h1 : ObservableOn A C T ↔ ∀ x x' : Fin n → ℝ,
      (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x' := Iff.rfl
  refine ⟨h1, rfl, ?_, h4⟩
  rw [h1]
  constructor
  · intro h
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact h x 0 fun t ht => by rw [hx t ht]; simp [obsOp]
    · rintro rfl t _
      simp [obsOp]
  · intro h x x' hxx
    have : x - x' ∈ ({0} : Set (Fin n → ℝ)) := h ▸ (h4 x x').1 hxx
    exact sub_eq_zero.1 this

/-- `l14:pro:adjoint` The adjoint of `𝓛_o` is `𝓛_o^* y = ∫₀ᵀ e^{Aᵀt}Cᵀy(t) dt`
(`obsAdj`): `⟨𝓛_o x, y⟩_{𝒴_T} = x ⬝ 𝓛_o^* y` for every `x` and every `y ∈ 𝒴_T`; consequently
`𝓛_o^*𝓛_o` is multiplication by the matrix `∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt`.
DECISION: "is the adjoint" is stated as the defining identity of the adjoint. -/
theorem obsAdj_adjoint (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (∀ y : ℝ → Fin p → ℝ, obsAdj A C T y = ∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)) ∧
    (∀ (x : Fin n → ℝ) (y : ℝ → Fin p → ℝ), ContinuousOn y (Set.Icc 0 T) →
      ∫ t in (0)..T, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsAdj A C T y) ∧
    ∀ x : Fin n → ℝ, obsAdj A C T (obsOp A C x) =
      (Matrix.of fun i j => ∫ t in (0)..T, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j) *ᵥ x := by
  refine ⟨fun y => rfl, fun x y hy => obsOp_dot A C hT.le x hy, fun x => ?_⟩
  rw [obsAdj_obsOp]
  rfl

/-- `l14:pro:nullspace` `𝓝(𝓛_o) = 𝓝(𝓛_o^*𝓛_o)` and `𝓡(𝓛_o^*) = 𝓝(𝓛_o)^⊥`; in particular
`𝓛_o` is injective iff the `n × n` matrix `𝓛_o^*𝓛_o` is invertible.
DECISION: `𝓡(𝓛_o^*)` is the image of `𝒴_T` (signals continuous on `[0, T]`); `⊥` is with
respect to the dot product; invertibility of `𝓛_o^*𝓛_o` is bijectivity of
`x ↦ 𝓛_o^*(𝓛_o x)` (as in Ch. 13's `range_reachOp`). -/
theorem obs_nullspace (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      {x | obsAdj A C T (obsOp A C x) = 0} ∧
    {v : Fin n → ℝ | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} =
      {v | ∀ x ∈ {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0}, x ⬝ᵥ v = 0} ∧
    ((∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, obsOp A C x t = obsOp A C x' t) → x = x') ↔
      Function.Bijective (fun x => obsAdj A C T (obsOp A C x))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [obsNull_eq_ker A C hT]
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq,
      obsAdj_obsOp]
  · rw [obsAdj_image_eq A C hT, obsGramian_range_eq_orth, obsNull_eq_ker A C hT]
  · change ObservableOn A C T ↔ _
    rw [observableOn_iff_isUnit_obsGramian A C hT, ← Matrix.isUnit_iff_isUnit_det]
    simp only [obsAdj_obsOp]
    exact ⟨fun h => ⟨Matrix.mulVec_injective_iff_isUnit.2 h,
      Matrix.mulVec_surjective_iff_isUnit.2 h⟩, fun h => Matrix.mulVec_injective_iff_isUnit.1 h.1⟩

/-- `l14:def:gramian` (part: the two forms) `W_o(0, T) = ∫₀ᵀ e^{Aᵀt}CᵀCe^{At} dt =
∫₀ᵀ e^{Aᵀ(T-τ)}CᵀCe^{A(T-τ)} dτ` (`obsGramian` is the first form).
DECISION: for every real `T` (the substitution holds for every `T`); entrywise. -/
theorem obsGramian_eq_shifted (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) :
    obsGramian A C T =
      Matrix.of fun i j => ∫ τ in (0)..T, ((expm A (T - τ))ᵀ * Cᵀ * C * expm A (T - τ)) i j := by
  ext i j
  have := intervalIntegral.integral_comp_sub_left
    (fun s => ((expm A s)ᵀ * Cᵀ * C * expm A s) i j) (a := 0) (b := T) T
  simp only [sub_self, sub_zero] at this
  simp only [obsGramian, of_apply, this]

/-- `l14:thm:gramian` Observable on `[0, T]` iff `W_o(0, T)` is invertible, equivalently
`W_o(0, T) > 0`; the unobservable subspace `𝓝(𝓛_o) = 𝓝(W_o(0, T)) = {x : Ce^{At}x = 0 on
[0, T]}`, and its orthogonal complement is `𝓡(W_o(0, T)) = 𝓡(𝓛_o^*)`.
DECISION: invertible = `IsUnit det`; `> 0` = `PosDef`; `𝓡(𝓛_o^*)` is the image of `𝒴_T`;
`⊥` is with respect to the dot product. -/
theorem observableOn_iff_obsGramian (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔ IsUnit (obsGramian A C T).det) ∧
    (ObservableOn A C T ↔ (obsGramian A C T).PosDef) ∧
    {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, obsOp A C x t = 0} =
      (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {x | ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0} ∧
    {z : Fin n → ℝ | ∀ x ∈ (LinearMap.ker (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)),
      x ⬝ᵥ z = 0} = (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) ∧
    (LinearMap.range (obsGramian A C T).mulVecLin : Set (Fin n → ℝ)) =
      {v | ∃ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Icc 0 T) ∧ obsAdj A C T y = v} := by
  refine ⟨observableOn_iff_isUnit_obsGramian A C hT, ?_, obsNull_eq_ker A C hT, ?_,
    (obsGramian_range_eq_orth A C T).symm, (obsAdj_image_eq A C hT).symm⟩
  · rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_gramian_posDef _ _ hT,
      obsGramian_eq_gramian]
  · ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, Set.mem_ofPred_eq,
      obsGramian_mulVec_eq_zero_iff A C hT]

/-- `l14:pro:gramianode` As a function of the length `T`, `d/dT W_o(0, T) = AᵀW_o(0, T) +
W_o(0, T)A + CᵀC`, and `W_o(0, 0) = 0`.
DECISION: entrywise `HasDerivAt` (no matrix norm). DECISION: for every real `T` (as Ch. 13's
`gramian_hasDerivAt`; the identity holds for every `T`). -/
theorem obsGramian_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, ∀ i j : Fin n,
      HasDerivAt (fun S => obsGramian A C S i j)
        ((Aᵀ * obsGramian A C T + obsGramian A C T * A + Cᵀ * C) i j) T) ∧
    obsGramian A C 0 = 0 := by
  obtain ⟨h1, h2⟩ := gramian_hasDerivAt Aᵀ Cᵀ
  simp only [transpose_transpose] at h1
  refine ⟨fun T i j => ?_, by rw [obsGramian_eq_gramian, h2]⟩
  simp only [obsGramian_eq_gramian]
  exact h1 T i j

/-- `l14:thm:reconstruct` If observable on `[0, T]` and `y ∈ 𝒴_T` is any record, then
`x̂(0) = W_o(0, T)⁻¹𝓛_o^*y = [∫₀ᵀ e^{Aᵀt}CᵀCe^{At}dt]⁻¹ ∫₀ᵀ e^{Aᵀt}Cᵀy(t)dt` is the unique
minimizer over `x ∈ ℝⁿ` of `‖y - 𝓛_o x‖²_{𝒴_T} = ∫₀ᵀ ‖y(t) - Ce^{At}x‖₂² dt`; if `y` was produced
by the system from `x(0)` (on `[0, T]`), then `x̂(0) = x(0)`.
DECISION: `‖·‖₂²` is a dot product; "unique minimizer" is: `J(x̂) ≤ J(x)` for every `x`, and
`J(x) = J(x̂)` only for `x = x̂`. -/
theorem lsq_reconstruct (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) (y : ℝ → Fin p → ℝ)
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    let J : (Fin n → ℝ) → ℝ := fun x =>
      ∫ t in (0)..T, (y t - C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (y t - C *ᵥ (expm A t *ᵥ x))
    let xh := (obsGramian A C T)⁻¹ *ᵥ obsAdj A C T y
    xh = (Matrix.of fun i j => ∫ t in (0)..T, ((expm A t)ᵀ * Cᵀ * C * expm A t) i j)⁻¹ *ᵥ
      ∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t) ∧
    (∀ x : Fin n → ℝ, J x = ∫ t in (0)..T, (y t - obsOp A C x t) ⬝ᵥ (y t - obsOp A C x t)) ∧
    (∀ x : Fin n → ℝ, J xh ≤ J x) ∧
    (∀ x : Fin n → ℝ, J x = J xh → x = xh) ∧
    ∀ x₀ : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, y t = C *ᵥ (expm A t *ᵥ x₀)) → xh = x₀ := by
  intro J xh
  have hpd := ((observableOn_iff_obsGramian A C T hT).2.1).1 ho
  have hWu : IsUnit (obsGramian A C T).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hWxh : obsGramian A C T *ᵥ xh = obsAdj A C T y := by
    simp only [xh, mulVec_mulVec, mul_nonsing_inv _ hWu, one_mulVec]
  have hI : ∀ {f g : ℝ → Fin p → ℝ}, ContinuousOn f (Set.Icc 0 T) →
      ContinuousOn g (Set.Icc 0 T) → IntervalIntegrable (fun t => f t ⬝ᵥ g t) volume 0 T :=
    fun hf hg => (continuousOn_dotProduct hf hg).intervalIntegrable_of_Icc hT.le
  have hr : ContinuousOn (fun t => y t - obsOp A C xh t) (Set.Icc 0 T) :=
    hy.sub (continuous_obsOp A C xh).continuousOn
  have hadj : obsAdj A C T (fun t => y t - obsOp A C xh t) = 0 := by
    have h1 : ContinuousOn (fun t => (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)) (Set.Icc 0 T) :=
      continuousOn_mulVec (continuous_expm A).matrix_transpose.continuousOn
        (continuousOn_mulVec continuousOn_const hy)
    have h2 : Continuous fun t => (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ obsOp A C xh t) :=
      (continuous_expm A).matrix_transpose.matrix_mulVec
        (continuous_const.matrix_mulVec (continuous_obsOp A C xh))
    have e1 : (∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ y t)) = obsAdj A C T y := rfl
    have e2 : (∫ t in (0)..T, (expm A t)ᵀ *ᵥ (Cᵀ *ᵥ obsOp A C xh t)) =
      obsAdj A C T (obsOp A C xh) := rfl
    simp only [obsAdj, mulVec_sub]
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable_of_Icc hT.le)
      (h2.intervalIntegrable 0 T), e1, e2, obsAdj_obsOp, hWxh, sub_self]
  have hJ : ∀ x, J x = J xh + (x - xh) ⬝ᵥ (obsGramian A C T *ᵥ (x - xh)) := by
    intro x
    have hd := (continuous_obsOp A C (x - xh)).continuousOn (s := Set.Icc 0 T)
    have hpt : ∀ t, (y t - C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (y t - C *ᵥ (expm A t *ᵥ x)) =
        (y t - obsOp A C xh t) ⬝ᵥ (y t - obsOp A C xh t) -
          2 * (obsOp A C (x - xh) t ⬝ᵥ (y t - obsOp A C xh t)) +
          obsOp A C (x - xh) t ⬝ᵥ obsOp A C (x - xh) t := by
      intro t
      have : y t - C *ᵥ (expm A t *ᵥ x) = (y t - obsOp A C xh t) - obsOp A C (x - xh) t := by
        simp only [obsOp, mulVec_sub]
        abel
      rw [this, sub_dotProduct_sub_self]
    have hJx : J x = ∫ t in (0)..T, ((y t - obsOp A C xh t) ⬝ᵥ (y t - obsOp A C xh t) -
          2 * (obsOp A C (x - xh) t ⬝ᵥ (y t - obsOp A C xh t)) +
          obsOp A C (x - xh) t ⬝ᵥ obsOp A C (x - xh) t) := by
      simp only [J, hpt]
    rw [hJx, intervalIntegral.integral_add ((hI hr hr).sub ((hI hd hr).const_mul 2)) (hI hd hd),
      intervalIntegral.integral_sub (hI hr hr) ((hI hd hr).const_mul 2),
      intervalIntegral.integral_const_mul, obsOp_dot A C hT.le _ hr, hadj,
      obsOp_dot A C hT.le _ hd, obsAdj_obsOp, dotProduct_zero, mul_zero, sub_zero]
    rfl
  have hpos : ∀ d : Fin n → ℝ, d ≠ 0 → 0 < d ⬝ᵥ (obsGramian A C T *ᵥ d) := fun d hd => by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hd
  refine ⟨rfl, fun x => rfl, fun x => ?_, fun x hx => ?_, fun x₀ hx₀ => ?_⟩
  · rw [hJ x, le_add_iff_nonneg_right]
    by_cases hd : x - xh = 0
    · rw [hd, mulVec_zero, dotProduct_zero]
    · exact (hpos _ hd).le
  · by_contra hne
    have := hpos (x - xh) (sub_ne_zero.2 hne)
    rw [hJ x] at hx
    linarith
  · have hy' : obsAdj A C T y = obsGramian A C T *ᵥ x₀ := by
      rw [← obsAdj_obsOp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      simp only [hx₀ t ht, obsOp]
    simp only [xh, hy', mulVec_mulVec, nonsing_inv_mul _ hWu, one_mulVec]

/-- `l14:pro:notions` On `[0, T]` the following are equivalent: (i) observability (`x(0)` is
determined by `y` on `[0, T]`); (ii) reconstructibility (`x(T)` is determined by `y`); (iii)
`x(t₁)` is determined by `y`, for a fixed `t₁ ∈ [0, T]`.
DECISION: "at any fixed `t₁`" is: for each `t₁ ∈ [0, T]` the three are equivalent (this
implies the reading "for every `t₁`"). DECISION: "`x(s)` is determined by `y`" is: two initial
states with the same output on `[0, T]` have the same `e^{As}x(0)`. -/
theorem observability_notions_tfae (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) (t₁ : ℝ) (ht₁ : t₁ ∈ Set.Icc 0 T) :
    List.TFAE [ObservableOn A C T,
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) →
        expm A T *ᵥ x = expm A T *ᵥ x',
      ∀ x x' : Fin n → ℝ, (∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = C *ᵥ (expm A t *ᵥ x')) →
        expm A t₁ *ᵥ x = expm A t₁ *ᵥ x'] := by
  have _ := hT -- `0 < T` is not needed
  have _ := ht₁ -- `t₁ ∈ [0, T]` is not needed
  tfae_have 1 → 2 := fun h x x' hx => by rw [h x x' hx]
  tfae_have 2 → 1 := fun h x x' hx => expm_mulVec_injective A T (h x x' hx)
  tfae_have 1 → 3 := fun h x x' hx => by rw [h x x' hx]
  tfae_have 3 → 1 := fun h x x' hx => expm_mulVec_injective A t₁ (h x x' hx)
  tfae_finish

/-- `l14:pro:energy` The zero-input response from `x(0)` has energy
`∫₀ᵀ ‖y(t)‖₂² dt = x(0)ᵀW_o(0, T)x(0)`.
DECISION: `‖y(t)‖₂²` is `y(t) ⬝ y(t)`. -/
theorem outputEnergy (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (x : Fin n → ℝ) :
    ∫ t in (0)..T, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) =
      x ⬝ᵥ (obsGramian A C T *ᵥ x) := by
  have _ := hT -- `0 < T` is not needed
  rw [obsGramian_eq_gramian, gramian_quad]
  simp only [vecMul_expm_transpose]

/-- `l14:pro:ellipsoid` If observable on `[0, T]`, the set `𝒬_T` of initial states whose output
on `[0, T]` has energy at most one is `{x : xᵀW_o(0, T)x ≤ 1} = {W_o(0, T)^{-1/2}v : ‖v‖₂ ≤ 1}`;
its principal semi-axes have the directions `vᵢ` and lengths `1/√λᵢ` of the eigenpairs of
`W_o(0, T)` (an orthonormal eigenbasis exists).
DECISION: `W^{-1/2}` is any positive semidefinite `S` with `S * S = W⁻¹` (one exists; it is
unique). DECISION: "semi-axis of length `1/√λ` in direction `v`" is: for a unit eigenvector `v`
with eigenvalue `λ`, `λ > 0` and `s • v ∈ 𝒬_T ↔ |s| ≤ 1/√λ`. `‖v‖₂ ≤ 1` is `v ⬝ v ≤ 1`. -/
theorem quiet_ellipsoid (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) (ho : ObservableOn A C T) :
    {x : Fin n → ℝ | ∫ t in (0)..T, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) ≤ 1} =
      {x | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef ∧ S * S = (obsGramian A C T)⁻¹) ∧
    (∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosSemidef → S * S = (obsGramian A C T)⁻¹ →
      {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} =
        {x | ∃ v : Fin n → ℝ, v ⬝ᵥ v ≤ 1 ∧ x = S *ᵥ v}) ∧
    (∃ (v : Fin n → Fin n → ℝ) (lam : Fin n → ℝ),
      (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧
      ∀ i, obsGramian A C T *ᵥ v i = lam i • v i) ∧
    ∀ (lam : ℝ) (v : Fin n → ℝ), v ⬝ᵥ v = 1 → obsGramian A C T *ᵥ v = lam • v →
      0 < lam ∧ ∀ s : ℝ,
        (s • v ∈ {x : Fin n → ℝ | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} ↔ |s| ≤ 1 / Real.sqrt lam) := by
  have hpd := ((observableOn_iff_obsGramian A C T hT).2.1).1 ho
  have hWu : IsUnit (obsGramian A C T).det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hE : {x : Fin n → ℝ |
      ∫ t in (0)..T, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) ≤ 1} =
      {x | x ⬝ᵥ (obsGramian A C T *ᵥ x) ≤ 1} := by
    ext x
    simp only [Set.mem_ofPred_eq, outputEnergy A C T hT x]
  refine ⟨hE, exists_psd_sqrt hpd.inv.posSemidef, fun S hS hSS => ?_, ?_,
    fun lam v hv hev => ?_⟩
  · have hSt : Sᵀ = S := by
      have := hS.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hSu : IsUnit S.det := by
      have := isUnit_nonsing_inv_det _ hWu
      rw [← hSS, det_mul] at this
      exact isUnit_of_mul_isUnit_left this
    have hWS : obsGramian A C T = (S * S)⁻¹ := by rw [hSS, nonsing_inv_nonsing_inv _ hWu]
    ext x
    constructor
    · intro hx
      have hx' : x = S *ᵥ (S⁻¹ *ᵥ x) := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hSu, one_mulVec]
      refine ⟨S⁻¹ *ᵥ x, ?_, hx'⟩
      rw [← dotProduct_sq_inv_mulVec hSt hSu, ← hx', ← hWS]
      exact hx
    · rintro ⟨v, hv, rfl⟩
      rw [Set.mem_ofPred_eq, hWS, dotProduct_sq_inv_mulVec hSt hSu]
      exact hv
  · refine ⟨fun i => ⇑(hpd.1.eigenvectorBasis i), hpd.1.eigenvalues, fun i j => ?_,
      fun i => hpd.1.mulVec_eigenvectorBasis i⟩
    have := orthonormal_iff_ite.mp hpd.1.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    exact this
  · have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hlam : 0 < lam := by
      have := hpd.dotProduct_mulVec_pos hv0
      rwa [hev, star_trivial, dotProduct_smul, hv, smul_eq_mul, mul_one] at this
    refine ⟨hlam, fun s => ?_⟩
    have hq : (s • v) ⬝ᵥ (obsGramian A C T *ᵥ (s • v)) = (|s| * Real.sqrt lam) ^ 2 := by
      rw [mulVec_smul, hev, smul_smul, smul_dotProduct, dotProduct_smul, hv, mul_pow, sq_abs,
        Real.sq_sqrt hlam.le, smul_eq_mul, smul_eq_mul]
      ring
    rw [Set.mem_ofPred_eq, hq, le_div_iff₀ (Real.sqrt_pos.2 hlam),
      pow_le_one_iff_of_nonneg (mul_nonneg (abs_nonneg s) (Real.sqrt_nonneg lam)) two_ne_zero]

/-- `l14:thm:infinite` If `A` is Hurwitz: the integrals defining `W_{o,∞} = ∫₀^∞ e^{Aᵀt}CᵀCe^{At}dt`
(`obsGramianInf`) converge, `W_{o,∞} = lim_{T→∞} W_o(0, T)`, it is symmetric positive
semidefinite and the unique solution of `AᵀW + WA = -CᵀC`; `W_o(0, T) ≤ W_{o,∞}` for every `T`;
the total output energy from `x(0)` is `∫₀^∞ ‖y(t)‖₂² dt = x(0)ᵀW_{o,∞}x(0)`; and `W_{o,∞} > 0`
iff `W_o(0, T) > 0` for some, equivalently every, `T > 0`.
DECISION: the limit is entrywise (matrix topology); `≤` is the Loewner order; `PosSemidef`
includes symmetry. DECISION: the Loewner bound for every real `T` (as Ch. 13's
`gramian_le_gramianInf`). -/
theorem obsGramianInf_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hA : IsHurwitz A) :
    (∀ i j, IntegrableOn (fun t => ((expm A t)ᵀ * Cᵀ * C * expm A t) i j) (Set.Ioi 0)) ∧
    Tendsto (fun T => obsGramian A C T) atTop (𝓝 (obsGramianInf A C)) ∧
    (obsGramianInf A C).PosSemidef ∧
    Aᵀ * obsGramianInf A C + obsGramianInf A C * A = -(Cᵀ * C) ∧
    (∀ W : Matrix (Fin n) (Fin n) ℝ, Aᵀ * W + W * A = -(Cᵀ * C) → W = obsGramianInf A C) ∧
    (∀ T : ℝ, (obsGramianInf A C - obsGramian A C T).PosSemidef) ∧
    (∀ x : Fin n → ℝ,
      IntegrableOn (fun t => (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x))) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, (C *ᵥ (expm A t *ᵥ x)) ⬝ᵥ (C *ᵥ (expm A t *ᵥ x)) =
        x ⬝ᵥ (obsGramianInf A C *ᵥ x)) ∧
    ((obsGramianInf A C).PosDef ↔ ∃ T, 0 < T ∧ (obsGramian A C T).PosDef) ∧
    ((obsGramianInf A C).PosDef ↔ ∀ T, 0 < T → (obsGramian A C T).PosDef) := by
  have hH := isHurwitz_transpose A hA
  have hspec := gramianInf_spec Aᵀ Cᵀ hH
  rw [obsGramianInf_eq_gramianInf]
  refine ⟨fun i j => ?_, ?_, gramianInf_posSemidef _ _ hH, ?_, fun W hW => ?_, fun T => ?_,
    fun x => ?_, ?_, ?_⟩
  · simpa only [expm_transpose, transpose_transpose] using hspec.1 i j
  · simp only [obsGramian_eq_gramian]
    exact gramian_tendsto_gramianInf _ _ hH
  · simpa only [transpose_transpose] using lyap_gramianInf Aᵀ Cᵀ hH
  · exact gramianInf_unique _ _ hH W (by simpa only [transpose_transpose] using hW)
  · rw [obsGramian_eq_gramian]
    exact gramian_le_gramianInf _ _ hH T
  · obtain ⟨h1, h2⟩ := gramianInf_quad Aᵀ Cᵀ hH x
    simp only [vecMul_expm_transpose] at h1 h2
    exact ⟨h1, h2.symm⟩
  · simp only [obsGramian_eq_gramian]
    exact (gramianInf_posDef_iff_gramian _ _ hH).1
  · simp only [obsGramian_eq_gramian]
    exact (gramianInf_posDef_iff_gramian _ _ hH).2

/-- `l14:def:obsmatrix` The observability matrix `𝒪(A, C) = [C; CA; …; CA^{n-1}] ∈ ℝ^{pn×n}`
(`obsMatrix`), unfolded: the row `(k, i)` is row `i` of `CA^k`, `k = 0, …, n-1`.
DECISION: rows indexed by `Fin n × Fin p` (block `k`, row `i`), the transpose layout of
`ctrbMatrix`. -/
theorem obsMatrix_spec (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∀ (k : Fin n) (i : Fin p) (j : Fin n), obsMatrix A C (k, i) j = (C * A ^ (k : ℕ)) i j := by
  exact fun k i j => rfl

/-- `l14:thm:kalman` Observable on `[0, T]`, for some and hence for every `T > 0`, iff
`rank 𝒪(A, C) = n`.
DECISION: stated at each `T > 0`, and for "some" and "every" `T > 0` separately. -/
theorem kalman_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, 0 < T → (ObservableOn A C T ↔ (obsMatrix A C).rank = n)) ∧
    ((∃ T : ℝ, 0 < T ∧ ObservableOn A C T) ↔ (obsMatrix A C).rank = n) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔ (obsMatrix A C).rank = n) := by
  refine ⟨fun T hT => observableOn_iff_rank A C hT,
    ⟨fun ⟨T, hT, h⟩ => (observableOn_iff_rank A C hT).1 h,
      fun h => ⟨1, one_pos, (observableOn_iff_rank A C one_pos).2 h⟩⟩,
    ⟨fun h => (observableOn_iff_rank A C one_pos).1 (h 1 one_pos),
      fun h T hT => (observableOn_iff_rank A C hT).2 h⟩⟩

/-- `l14:cor:unobservable` For every `T > 0`, `𝓝(W_o(0, T)) = 𝓝(𝒪)` and
`𝓡(W_o(0, T)) = 𝓡(𝒪ᵀ)`; the unobservable subspace on any positive interval is `𝓝(𝒪)`;
`n - rank 𝒪 = dim 𝓝(𝒪)`; `𝓝(𝒪)` is `A`-invariant.
"the number of independent directions the sensors cannot see" is excluded (remark). -/
theorem unobservable_subspace (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ T : ℝ, 0 < T →
      LinearMap.ker (obsGramian A C T).mulVecLin = LinearMap.ker (obsMatrix A C).mulVecLin ∧
      LinearMap.range (obsGramian A C T).mulVecLin =
        LinearMap.range (obsMatrix A C)ᵀ.mulVecLin ∧
      {x : Fin n → ℝ | ∀ t ∈ Set.Icc 0 T, C *ᵥ (expm A t *ᵥ x) = 0} =
        (LinearMap.ker (obsMatrix A C).mulVecLin : Set (Fin n → ℝ))) ∧
    n - (obsMatrix A C).rank = Module.finrank ℝ (LinearMap.ker (obsMatrix A C).mulVecLin) ∧
    ∀ x ∈ LinearMap.ker (obsMatrix A C).mulVecLin,
      A *ᵥ x ∈ LinearMap.ker (obsMatrix A C).mulVecLin := by
  refine ⟨fun T hT => ⟨?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsGramian_mulVec_eq_zero_iff A C hT,
      obsMatrix_mulVec_eq_zero_iff, obs_expm_iff_pow A C hT]
  · rw [obsGramian_eq_gramian, range_gramian_eq_range_ctrb _ _ hT, obsMatrix_transpose]
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply,
      obsMatrix_mulVec_eq_zero_iff, obs_expm_iff_pow A C hT]
  · have := LinearMap.finrank_range_add_finrank_ker (obsMatrix A C).mulVecLin
    rw [Module.finrank_fin_fun] at this
    rw [Matrix.rank]
    omega
  · simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrix_mulVec_eq_zero_iff] at hx ⊢
    intro k
    rw [show A ^ k *ᵥ (A *ᵥ x) = A ^ (k + 1) *ᵥ x by rw [mulVec_mulVec, ← pow_succ]]
    exact hx (k + 1)

/-- `l14:pro:invariance` With `P` invertible, `x = Pz`, `Â = P⁻¹AP`, `Ĉ = CP`:
`𝒪(Â, Ĉ) = 𝒪(A, C)P`, `Ŵ_o(0, T) = PᵀW_o(0, T)P`, so `(Â, Ĉ)` is observable iff `(A, C)` is,
and `𝓝(Ô) = P⁻¹𝓝(𝒪)`.
DECISION (as Ch. 13's `gramian_similarity` and `controllable_similarity_iff`): the Gramian identity
and the equivalence are stated for every real `T`, the
equivalence horizon by horizon. `P⁻¹𝓝(𝒪)` is the image of `𝓝(𝒪)` under `x ↦ P⁻¹x`. -/
theorem obs_invariance (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    obsMatrix (P⁻¹ * A * P) (C * P) = obsMatrix A C * P ∧
    (∀ T : ℝ, obsGramian (P⁻¹ * A * P) (C * P) T = Pᵀ * obsGramian A C T * P) ∧
    (∀ T : ℝ, ObservableOn (P⁻¹ * A * P) (C * P) T ↔ ObservableOn A C T) ∧
    LinearMap.ker (obsMatrix (P⁻¹ * A * P) (C * P)).mulVecLin =
      (LinearMap.ker (obsMatrix A C).mulVecLin).map P⁻¹.mulVecLin := by
  have hpow : ∀ k : ℕ, (P⁻¹ * A * P) ^ k = P⁻¹ * A ^ k * P := by
    intro k
    induction k with
    | zero => simp [nonsing_inv_mul _ hP]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP]
  have hO : obsMatrix (P⁻¹ * A * P) (C * P) = obsMatrix A C * P := by
    ext ⟨k, i⟩ j
    have : C * P * (P⁻¹ * A * P) ^ (k : ℕ) = C * A ^ (k : ℕ) * P := by
      rw [hpow]
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP]
    rw [Matrix.mul_apply]
    simp only [obsMatrix, of_apply]
    rw [this, Matrix.mul_apply]
  have hQ : IsUnit ((P⁻¹)ᵀ).det := by rw [det_transpose]; exact isUnit_nonsing_inv_det P hP
  have hQi : ((P⁻¹)ᵀ)⁻¹ = Pᵀ := by rw [transpose_nonsing_inv,
    nonsing_inv_nonsing_inv _ (by rwa [det_transpose])]
  have hAt : (P⁻¹ * A * P)ᵀ = ((P⁻¹)ᵀ)⁻¹ * Aᵀ * (P⁻¹)ᵀ := by
    rw [hQi, transpose_mul, transpose_mul, Matrix.mul_assoc]
  have hCt : (C * P)ᵀ = ((P⁻¹)ᵀ)⁻¹ * Cᵀ := by rw [hQi, transpose_mul]
  refine ⟨hO, fun T => ?_, fun T => ?_, ?_⟩
  · rw [obsGramian_eq_gramian, obsGramian_eq_gramian, hAt, hCt, gramian_similarity _ _ _ hQ, hQi,
      transpose_transpose]
  · have hy : ∀ (t : ℝ) (x : Fin n → ℝ), (C * P) *ᵥ (expm (P⁻¹ * A * P) t *ᵥ x) =
        C *ᵥ (expm A t *ᵥ (P *ᵥ x)) := by
      intro t x
      rw [expm_similarity A P hP]
      simp only [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP]
    simp only [ObservableOn, hy]
    constructor
    · intro h x x' hx
      have h1 := h (P⁻¹ *ᵥ x) (P⁻¹ *ᵥ x') (by
        simpa only [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec] using hx)
      have h2 := congrArg (P *ᵥ ·) h1
      simpa only [mulVec_mulVec, mul_nonsing_inv _ hP, one_mulVec] using h2
    · intro h x x' hx
      have h2 := congrArg (P⁻¹ *ᵥ ·) (h _ _ hx)
      simpa only [mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec] using h2
  · rw [hO]
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hx
      exact ⟨P *ᵥ x, by rwa [mulVec_mulVec], by
        rw [mulVec_mulVec, nonsing_inv_mul _ hP, one_mulVec]⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one, hy]

/-- `l14:thm:pbheig` Not observable iff some `λ ∈ ℂ` and nonzero `η ∈ ℂⁿ` have `Aη = λη` and
`Cη = 0`.
DECISION: "observable" on a fixed `[0, T]`, `T > 0`, as in the approved Ch. 13 PBH statements
(`not_controllableOn_iff_exists_left_eigvec`). -/
theorem pbh_eigenvector_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    ¬ ObservableOn A C T ↔
      ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ toℂ A *ᵥ η = μ • η ∧ toℂ C *ᵥ η = 0 := by
  rw [observableOn_iff_controllableOn A C hT, not_controllableOn_iff_exists_left_eigvec _ _ hT]
  simp only [toℂ_transpose, vecMul_transpose]
  constructor
  · rintro ⟨η, μ, h1, h2, h3⟩
    exact ⟨μ, η, h1, h2, h3⟩
  · rintro ⟨μ, η, h1, h2, h3⟩
    exact ⟨η, μ, h1, h2, h3⟩

/-- `l14:thm:pbhrank` Observable iff `rank [sI - A; C] = n` for every `s ∈ ℂ`; it suffices to
check the eigenvalues `s ∈ σ(A)`.
DECISION: on a fixed `[0, T]`, `T > 0` (as the approved `controllableOn_iff_pbh_rank`);
`[sI - A; C]` is `fromRows`. -/
theorem pbh_rank_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    (ObservableOn A C T ↔
      ∀ s : ℂ, (fromRows (s • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) ∧
    (ObservableOn A C T ↔ ∀ μ ∈ spectrum ℂ (toℂ A),
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n) := by
  rw [observableOn_iff_controllableOn A C hT]
  simp only [rank_fromRows_eq]
  refine ⟨pbh_rank_all _ _ T hT, ?_⟩
  rw [controllableOn_iff_pbh_rank _ _ hT, spectrum_toℂ_transpose]

/-- `l14:thm:main` (part: (i)–(v) and the Hurwitz clause) For any `T > 0` the following are
equivalent: (i) observable on `[0, T]`; (ii) `W_o(0, T)` invertible; (iii)
`rank [Cᵀ, AᵀCᵀ, …, (Aᵀ)^{n-1}Cᵀ] = n`, i.e. `rank 𝒪(A, C) = n`; (iv) no eigenvector `η` of `A`
has `Cη = 0`; (v) `rank [λI - A; C] = n` for every `λ ∈ σ(A)`. When `A` is Hurwitz each is also
equivalent to positive definiteness of the solution of `AᵀW + WA = -CᵀC`. Condition (vi) is
`observability_tfae_jordan`.
DECISION: (iii) appears in both of its forms (`𝒞(Aᵀ, Cᵀ)` and `𝒪(A, C)`) in the list.
DECISION: the Hurwitz clause is stated for every solution `W` (it is unique). DECISION: split
as Ch. 13's `controllability_tfae` / `controllability_tfae_jordan`, so (i)–(v) do not wait for
(vi). -/
theorem observability_tfae (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (T : ℝ) (hT : 0 < T) :
    List.TFAE [ObservableOn A C T,
      IsUnit (obsGramian A C T).det,
      (ctrbMatrix Aᵀ Cᵀ).rank = n,
      (obsMatrix A C).rank = n,
      ¬ ∃ (μ : ℂ) (η : Fin n → ℂ), η ≠ 0 ∧ toℂ A *ᵥ η = μ • η ∧ toℂ C *ᵥ η = 0,
      ∀ μ ∈ spectrum ℂ (toℂ A),
        (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n] ∧
    (IsHurwitz A → ∀ W : Matrix (Fin n) (Fin n) ℝ, Aᵀ * W + W * A = -(Cᵀ * C) →
      (ObservableOn A C T ↔ W.PosDef)) := by
  refine ⟨?_, fun hH W hW => ?_⟩
  · tfae_have 1 ↔ 2 := observableOn_iff_isUnit_obsGramian A C hT
    tfae_have 1 ↔ 3 := by
      rw [observableOn_iff_controllableOn A C hT, controllableOn_iff_rank_ctrb _ _ hT]
    tfae_have 1 ↔ 4 := observableOn_iff_rank A C hT
    tfae_have 1 ↔ 5 := by rw [← pbh_eigenvector_obs A C T hT, not_not]
    tfae_have 1 ↔ 6 := (pbh_rank_obs A C T hT).2
    tfae_finish
  · have hH' : IsHurwitz Aᵀ := by
      unfold IsHurwitz
      rw [spectrum_toℂ_transpose]
      exact hH
    rw [observableOn_iff_controllableOn A C hT]
    exact (controllability_tfae Aᵀ Cᵀ T hT).2 hH' W (by simpa only [transpose_transpose] using hW)

/-- `l14:def:dt` Observable and reconstructible in `N` steps (`ObservableIn`,
`ReconstructibleIn`), unfolded through the `dtState` with zero input:
`x(0)` (resp. `x(N)`) is determined by `y(0), …, y(N-1)`, `y(t) = Cx(t)`.
DECISION: `x(t+1) = Ax(t)` is `dtState A 0 x₀ 0` (any input count `m`; here `m = 1`). -/
theorem dt_obs_defs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    (ObservableIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) → x = x') ∧
    (ReconstructibleIn A C N ↔ ∀ x x' : Fin n → ℝ,
      (∀ t < N, C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) t =
        C *ᵥ dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) t) →
      dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x (fun _ => 0) N =
        dtState A (0 : Matrix (Fin n) (Fin 1) ℝ) x' (fun _ => 0) N) := by
  simp only [dtState_free]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- `l14:thm:dt` (part: rank test, monotonicity, `n` steps) Observable in `N` steps iff
`rank 𝒪_N = n`; `𝓝(𝒪_N)` is nonincreasing in `N` and constant for `N ≥ n`; so observable in some
number of steps iff `rank 𝒪(A, C) = rank 𝒪_n = n`, and then `n` steps suffice.
DECISION: "observable in some number of steps iff `rank 𝒪(A, C) = rank 𝒪_n = n`" is stated as
`(∃ N, ObservableIn A C N) ↔ rank 𝒪 = n` together with `rank 𝒪 = rank 𝒪_n`. -/
theorem dt_observable_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ N : ℕ, ObservableIn A C N ↔ (obsMatrixN A C N).rank = n) ∧
    (∀ N N' : ℕ, N ≤ N' →
      LinearMap.ker (obsMatrixN A C N').mulVecLin ≤ LinearMap.ker (obsMatrixN A C N).mulVecLin) ∧
    (∀ N : ℕ, n ≤ N →
      LinearMap.ker (obsMatrixN A C N).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin) ∧
    ((∃ N, ObservableIn A C N) ↔ (obsMatrix A C).rank = n) ∧
    (obsMatrix A C).rank = (obsMatrixN A C n).rank ∧
    ((obsMatrix A C).rank = n → ObservableIn A C n) := by
  have hrank : ∀ N, ObservableIn A C N ↔ (obsMatrixN A C N).rank = n := fun N => by
    rw [observableIn_iff_ker, rank_eq_iff_mulVec]
  have hmono : ∀ N N' : ℕ, N ≤ N' →
      LinearMap.ker (obsMatrixN A C N').mulVecLin ≤ LinearMap.ker (obsMatrixN A C N).mulVecLin := by
    intro N N' hN x hx
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff] at hx ⊢
    exact fun k hk => hx k (lt_of_lt_of_le hk hN)
  have hall : ∀ x, obsMatrixN A C n *ᵥ x = 0 → ∀ k : ℕ, C *ᵥ (A ^ k *ᵥ x) = 0 := by
    intro x hx k
    rw [obsMatrixN_mulVec_eq_zero_iff] at hx
    rw [← vecMul_pow_transpose]
    exact vecMul_pow_of_lt _ _ x (fun k hk => by rw [vecMul_pow_transpose]; exact hx k hk) k
  have hconst : ∀ N : ℕ, n ≤ N →
      LinearMap.ker (obsMatrixN A C N).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin := by
    intro N hN
    refine le_antisymm (hmono n N hN) fun x hx => ?_
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [obsMatrixN_mulVec_eq_zero_iff]
    exact fun k _ => hall x hx k
  have hO : obsMatrix A C = obsMatrixN A C n := rfl
  refine ⟨hrank, hmono, hconst, ⟨fun ⟨N, hN⟩ => ?_, fun h => ⟨n, (hrank n).2 (hO ▸ h)⟩⟩, rfl,
    fun h => (hrank n).2 (hO ▸ h)⟩
  rw [hO, ← hrank, observableIn_iff_ker]
  intro x hx
  rw [observableIn_iff_ker] at hN
  refine hN x ?_
  rw [obsMatrixN_mulVec_eq_zero_iff]
  exact fun k _ => hall x hx k

/-- `l14:thm:dt` (part: fewer than `n` steps) "Observability in fewer than `n` steps is possible
only if `p > 1`." -/
theorem dt_observable_lt_imp (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) (hN : N < n) (h : ObservableIn A C N) :
    1 < p := by
  by_contra hp
  push Not at hp
  have hr := (rank_eq_iff_mulVec _).2 ((observableIn_iff_ker A C N).1 h)
  have hle := rank_le_card_height (obsMatrixN A C N)
  rw [hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
  nlinarith

/-- `l14:thm:dt` (part: reconstructibility) Reconstructible in `N` steps iff
`𝓝(𝒪_N) ⊆ 𝓝(Aᴺ)`. -/
theorem dt_reconstructible_iff (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (N : ℕ) :
    ReconstructibleIn A C N ↔
      LinearMap.ker (obsMatrixN A C N).mulVecLin ≤ LinearMap.ker (A ^ N).mulVecLin := by
  constructor
  · intro h x hx
    simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff] at hx ⊢
    have := h x 0 fun t ht => by rw [hx t ht]; simp
    simpa using this
  · intro h x x' hx
    have hd : x - x' ∈ LinearMap.ker (obsMatrixN A C N).mulVecLin := by
      simp only [LinearMap.mem_ker, mulVecLin_apply, obsMatrixN_mulVec_eq_zero_iff]
      exact fun t ht => by rw [mulVec_sub, mulVec_sub, hx t ht, sub_self]
    have := h hd
    simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero] at this
    exact this

/-- Helper (no book label, l14:thm:modal): for `J` in Jordan form, `(μI - J)v = 0` iff `v`
vanishes off the first columns of the Jordan blocks for `μ`. -/
lemma smul_one_sub_mulVec_eq_zero_iff_of_isJordanForm {J : Matrix (Fin n) (Fin n) ℂ} (hJ :
    IsJordanForm J)
    (μ : ℂ) (v : Fin n → ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) *ᵥ v = 0 ↔
      ∀ j ∉ jordanFirstCols J μ, v j = 0 := by
  have hN : ∀ i j : Fin n, (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) i j =
      (if i = j then μ else 0) - J i j := fun i j => by
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  have memF : ∀ j, j ∈ jordanFirstCols J μ ↔
      J j j = μ ∧ ∀ i : Fin n, (j : ℕ) = (i : ℕ) + 1 → J i j = 0 := fun j => by
    simp [jordanFirstCols]
  constructor
  · intro h
    have hrow : ∀ i, ∑ k, ((if i = k then μ else 0) - J i k) * v k = 0 := fun i => by
      have := congrFun h i
      simpa [mulVec, dotProduct, hN] using this
    suffices H : ∀ d : ℕ, ∀ j : Fin n, n - (j : ℕ) = d → j ∉ jordanFirstCols J μ → v j = 0 from
      fun j hj => H _ j rfl hj
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro j hjd hj
    rw [memF] at hj
    by_cases hjj : J j j = μ
    · push Not at hj
      obtain ⟨i, hi, hJij⟩ := hj hjj
      have h1 : J i j = 1 ∧ J i i = J j j := (hJ.2 i j hi).resolve_left hJij
      have hij : i ≠ j := fun e => by subst e; omega
      have hc := hrow i
      rw [Finset.sum_eq_single j] at hc
      · simpa [hij, h1.1] using hc
      · intro k _ hkj
        by_cases hki : k = i
        · subst hki; simp [h1.2, hjj]
        · have h2 : (k : ℕ) ≠ i := fun e => hki (Fin.ext e)
          have h3 : (k : ℕ) ≠ i + 1 := fun e => hkj (Fin.ext (by omega))
          simp [Ne.symm hki, hJ.1 i k h2 h3]
      · simp
    · have hc := hrow j
      rw [Finset.sum_eq_single j] at hc
      · simp only [ite_true] at hc
        rcases mul_eq_zero.1 hc with h | h
        · exact absurd (sub_eq_zero.1 h).symm hjj
        · exact h
      · intro k _ hkj
        have hne : (k : ℕ) ≠ j := fun e => hkj (Fin.ext e)
        by_cases hk1 : (k : ℕ) = j + 1
        · rcases hJ.2 j k hk1 with h0 | ⟨_, hkk⟩
          · simp [Ne.symm hkj, h0]
          · have hkF : k ∉ jordanFirstCols J μ := by
              rw [memF]; rintro ⟨hk, -⟩; exact hjj (by rw [hkk]; exact hk)
            have := k.isLt
            rw [ih (n - k) (by omega) k rfl hkF, mul_zero]
        · simp [Ne.symm hkj, hJ.1 j k hne hk1]
      · simp
  · intro h
    ext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ jordanFirstCols J μ
    · rw [memF] at hj
      rw [hN]
      by_cases hij : i = j
      · subst hij; simp [hj.1]
      · by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · simp [hij, hj.2 i hj1]
        · have hne : (j : ℕ) ≠ i := fun e => hij (Fin.ext e.symm)
          simp [hij, hJ.1 i j hne hj1]
    · rw [h j hj, mul_zero]

/-- Helper (no book label, l14:thm:modal): for `J` in Jordan form,
`rank (μI - J) + |first columns for μ| = n`. -/
lemma rank_smul_one_sub_add_card_jordanFirstCols {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm
    J)
    (μ : ℂ) :
    (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J).rank + (jordanFirstCols J μ).card = n := by
  have := rank_add_card_eq_of_vecMul_eq_zero_iff (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J)ᵀ
    (0 : Matrix (Fin n) (Fin 0) ℂ) (jordanFirstCols J μ) fun η => by
      rw [vecMul_transpose, smul_one_sub_mulVec_eq_zero_iff_of_isJordanForm hJ, vecMul_zero]
      simp
  rw [rank_transpose] at this
  rw [this]
  simp

/-- Helper (no book label, l14:thm:modal): for `J = M⁻¹AM` in Jordan form, the number of
Jordan blocks for `μ` (counted by first columns) is `dim 𝒩(μI - A)`. -/
lemma card_jordanFirstCols_eq_finrank_ker (A M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (jordanFirstCols (M⁻¹ * A * M) μ).card =
      Module.finrank ℂ (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVecLin) := by
  have h1 := rank_smul_one_sub_add_card_jordanFirstCols hJ μ
  have h2 := rank_add_finrank_ker_mulVecLin (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A)
  rw [rank_smul_one_sub_conj A M hM μ] at h1
  omega

/-- Helper (no book label, l14:thm:modal): for `J` in Jordan form,
`rank [μI - J; Y] + |F| = n + rank Y_F`, `F` the first columns of the blocks for `μ`. -/
lemma rank_fromRows_add_card_jordanFirstCols {J : Matrix (Fin n) (Fin n) ℂ} (hJ : IsJordanForm J)
    (μ : ℂ)
    (Y : Matrix (Fin p) (Fin n) ℂ) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J) Y).rank + (jordanFirstCols J μ).card =
      n + (Y.submatrix id (fun j : jordanFirstCols J μ => (j : Fin n))).rank := by
  have := rank_add_card_eq_of_vecMul_eq_zero_iff (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - J)
      Y)ᵀ Yᵀ
    (jordanFirstCols J μ) fun η => by
      rw [vecMul_transpose, vecMul_transpose, fromRows_mulVec,
        ← smul_one_sub_mulVec_eq_zero_iff_of_isJordanForm hJ]
      constructor
      · intro h
        exact ⟨funext fun j => congrFun h (Sum.inl j), funext fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨h1, h2⟩
        funext j
        rcases j with j | j
        · exact congrFun h1 j
        · exact congrFun h2 j
  rwa [rank_transpose, ← transpose_submatrix, rank_transpose] at this

/-- Helper (no book label, l14:thm:modal): similarity does not change `rank [μI - A; C]`
(with `C ↦ CM`). -/
lemma rank_fromRows_smul_one_sub_conj (A M : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) (hM : IsUnit M.det) (μ : ℂ) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (C * M)).rank =
      (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) C).rank := by
  have e : fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * A * M) (C * M) =
      fromBlocks M⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℂ) *
        fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) C * M := by
    rw [fromBlocks_mul_fromRows, fromRows_mul, ← conj_smul_one_sub A M hM μ]
    simp [Matrix.mul_assoc]
  have hdet : IsUnit (fromBlocks M⁻¹ 0 0 (1 : Matrix (Fin p) (Fin p) ℂ)).det := by
    rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact isUnit_nonsing_inv_det M hM
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ hM, rank_mul_eq_right_of_isUnit_det _ _ hdet]

/-- Helper (no book label, l14:thm:modal): for a Jordan form `J = M⁻¹AM`, `Ĉ = CM`:
`rank [μI - A; C] = n` iff the columns of `Ĉ` at the first columns of the blocks for `μ` are
linearly independent. -/
lemma rank_fromRows_eq_iff_linearIndependent_jordanFirstCols (A M : Matrix (Fin n) (Fin n) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * A * M)) (μ : ℂ) :
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A) C).rank = n ↔
      LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * A * M) μ => (C * M)ᵀ (j : Fin n)) := by
  have h := rank_fromRows_add_card_jordanFirstCols hJ μ (C * M)
  have hle := rank_le_card_height
    ((C * M)ᵀ.submatrix (fun j : jordanFirstCols (M⁻¹ * A * M) μ => (j : Fin n)) id)
  rw [Fintype.card_coe, ← transpose_submatrix, rank_transpose] at hle
  rw [rank_fromRows_smul_one_sub_conj A M C hM μ] at h
  rw [linearIndependent_rows_iff_rank_submatrix, ← transpose_submatrix, rank_transpose]
  omega

/-- Helper (no book label, l14:thm:modal): for a Jordan form `J = M⁻¹AM` and `T > 0`,
observable on `[0, T]` iff for every eigenvalue the columns of `CM` at the first columns of its
Jordan blocks are linearly independent. -/
lemma observableOn_iff_linearIndependent_jordanFirstCols (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det)
    (hJ : IsJordanForm (M⁻¹ * toℂ A * M)) {T : ℝ} (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ ν ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) ν => (toℂ C * M)ᵀ (j : Fin n)) := by
  rw [(pbh_rank_obs A C T hT).2]
  exact forall₂_congr fun ν _ => rank_fromRows_eq_iff_linearIndependent_jordanFirstCols (toℂ A) M
      (toℂ C) hM hJ ν

/-- `l14:thm:modal` Let `J = M⁻¹AM` be a Jordan form of `A` (over `ℂ`), `Ĉ = CM`, `λ` an
eigenvalue of `A` of geometric multiplicity `g`, and `Ĉ_λ` the columns of `Ĉ` at the first
columns of the Jordan blocks of `J` for `λ`. Then `J` has exactly `g` blocks for `λ`,
`rank [λI - J; Ĉ] = (n - g) + rank Ĉ_λ`, the mode `λ` is observable iff the columns of `Ĉ_λ`
are linearly independent, and the system is observable iff this holds for every `λ ∈ σ(A)`.
DECISION: Jordan form = `IsJordanForm`; first columns = `jordanFirstCols`;
`g = dim 𝓝(λI - A)` over `ℂ`; "the mode `λ` is observable" is `rank [λI - A; C] = n`;
"observable" is `∀ T > 0, ObservableOn` (approved convention, dual). A column `j` of `Ĉ` is
`Ĉᵀ j`.
Uses `l04:thm:jordan` (Jordan canonical form, proved): the block count is its part (i), and the
rank count rests on the block structure (as Ch. 13's `modal_test`). -/
theorem modal_test_obs (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M.det) (hJ : IsJordanForm (M⁻¹ * toℂ A * M))
    (μ : ℂ) (hμ : μ ∈ spectrum ℂ (toℂ A)) :
    (jordanFirstCols (M⁻¹ * toℂ A * M) μ).card =
      Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A).mulVecLin) ∧
    (fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - M⁻¹ * toℂ A * M) (toℂ C * M)).rank =
      (n - Module.finrank ℂ
        (LinearMap.ker (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A).mulVecLin)) +
      ((toℂ C * M).submatrix id
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (j : Fin n))).rank ∧
    ((fromRows (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - toℂ A) (toℂ C)).rank = n ↔
      LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (toℂ C * M)ᵀ (j : Fin n))) ∧
    ((∀ T : ℝ, 0 < T → ObservableOn A C T) ↔
      ∀ ν ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
        (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) ν => (toℂ C * M)ᵀ (j : Fin n))) := by
  -- the counts hold for every `μ`; membership in the spectrum is not needed
  have _ := hμ
  have hcard := card_jordanFirstCols_eq_finrank_ker (toℂ A) M hM hJ μ
  refine ⟨hcard, ?_, rank_fromRows_eq_iff_linearIndependent_jordanFirstCols (toℂ A) M (toℂ C) hM hJ
      μ, ?_⟩
  · have h := rank_fromRows_add_card_jordanFirstCols hJ μ (toℂ C * M)
    have hle := rank_le_card_height
      ((toℂ C * M)ᵀ.submatrix (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (j : Fin n)) id)
    rw [Fintype.card_coe, ← transpose_submatrix, rank_transpose] at hle
    have hF := Finset.card_le_univ (jordanFirstCols (M⁻¹ * toℂ A * M) μ)
    rw [Fintype.card_fin] at hF
    rw [← hcard]
    omega
  · constructor
    · intro H
      exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ one_pos).1 (H 1 one_pos)
    · intro H T hT
      exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ hT).2 H

/-- `l14:thm:main` (part: (vi)) For any `T > 0`: observable on `[0, T]` iff (vi) for every
`λ ∈ σ(A)` the columns of `Ĉ = CM` at the first columns of the Jordan blocks for `λ` in a Jordan
form `J = M⁻¹AM` are linearly independent.
DECISION: (vi) is quantified over every Jordan form `M⁻¹AM` (as Ch. 13's
`controllability_tfae_jordan`).
Uses `l04:thm:jordan` (Jordan canonical form, proved): (vi) ⇒ (i) needs the existence of a
Jordan form. -/
theorem observability_tfae_jordan (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (T : ℝ) (hT : 0 < T) :
    ObservableOn A C T ↔
      ∀ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det → IsJordanForm (M⁻¹ * toℂ A * M) →
        ∀ μ ∈ spectrum ℂ (toℂ A), LinearIndependent ℂ
          (fun j : jordanFirstCols (M⁻¹ * toℂ A * M) μ => (toℂ C * M)ᵀ (j : Fin n)) := by
  constructor
  · intro ho M hM hJ
    exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ hT).1 ho
  · intro H
    obtain ⟨M, hM, hJ⟩ := exists_isJordanForm_conj (toℂ A)
    exact (observableOn_iff_linearIndependent_jordanFirstCols A C M hM hJ hT).2 (H M hM hJ)

/-! ### Time-varying systems (l14) -/

/-- Dictionary entry `LTVObservableOn` (book l14:def:ltv;
module `Structure/Observability`): `ẋ = A(t)x`, `y = C(t)x` is observable on `[t₀, t₁]`: two initial
states whose outputs `C(t)Φ(t, t₀)x(t₀)` agree on `[t₀, t₁]`, except at finitely many instants, are
equal.
DECISION: outputs that differ only at finitely many instants are identified (the book, after
l14:def:ltv: "we identify outputs that differ only at isolated instants"); comparing them at every
instant would make the switched sensor of l14:ex:ltvinterval observable on `[0, 1]`, since `y(1) =
x₂`. The piecewise continuity of `A` and `C` is a hypothesis of each theorem. -/
def LTVObservableOn (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    (t₀ t₁ : ℝ) : Prop :=
  ∀ x x' : Fin n → ℝ,
    (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
      C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) → x = x'

/-- Dictionary entry `ltvObsGramian` (book l14:thm:ltv; module
`Structure/Observability`): the observability Gramian `W_o(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t,
t₀)ᵀC(t)ᵀC(t)Φ(t, t₀) dt`, entrywise. -/
noncomputable def ltvObsGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (t₀ t₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in t₀..t₁, ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j

open Set in
/-- Helper (no book label, l14:thm:ltv): `t ↦ (Φ(t, t₀), C(t))` is piecewise continuous on
`[t₀, t₁]`. -/
theorem ltvObs_pwc_pair (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C) :
    IsPiecewiseContinuousOn (Icc t₀ t₁) (fun t => (stm A t t₀, C t)) :=
  (isPiecewiseContinuousOn_of_continuousOn
    (stm_continuousOn_fst ordConnected_Icc hA ⟨le_rfl, ht⟩)).prodMk hC

open Set in
/-- Helper (no book label, l14:thm:ltv): `wᵀ𝓛_o^*y = ∫ (𝓛_o w)(t)ᵀy(t) dt`, with
`𝓛_o^*y = ∫ Φ(t, t₀)ᵀC(t)ᵀy(t) dt` and `(𝓛_o w)(t) = C(t)Φ(t, t₀)w`. -/
theorem ltvObs_dotProduct_integral (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    {y : ℝ → Fin p → ℝ} (hy : IsPiecewiseContinuousOn (Icc t₀ t₁) y) (w : Fin n → ℝ) :
    w ⬝ᵥ (∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)) =
      ∫ t in t₀..t₁, (C t *ᵥ (stm A t t₀ *ᵥ w)) ⬝ᵥ y t := by
  have hp := (ltvObs_pwc_pair A C ht hA hC).prodMk hy
  rw [dotProduct_intervalIntegral w (hp.intervalIntegrable_vec ht
    (g := fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ) × (Fin p → ℝ) =>
      q.1.1ᵀ *ᵥ (q.1.2ᵀ *ᵥ q.2)) (by fun_prop))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [dotProduct_stm_mulVec, transpose_transpose]

open Set in
/-- Helper (no book label, l14:thm:ltv): `W_o(t₀, t₁)x = ∫ Φ(t, t₀)ᵀC(t)ᵀC(t)Φ(t, t₀)x dt`
(`𝓛_o^*𝓛_o = W_o`). -/
theorem ltvObsGramian_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    (x : Fin n → ℝ) :
    ltvObsGramian A C t₀ t₁ *ᵥ x =
      ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x))) := by
  have hp := ltvObs_pwc_pair A C ht hA hC
  ext i
  have hM : ∀ j, IntervalIntegrable
      (fun t => ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j) volume t₀ t₁ := fun j =>
    hp.intervalIntegrable_comp ht
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
        (q.1ᵀ * q.2ᵀ * q.2 * q.1) i j) (by fun_prop)
  calc (ltvObsGramian A C t₀ t₁ *ᵥ x) i
      = ∑ j, (∫ t in t₀..t₁, ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j) * x j := rfl
    _ = ∫ t in t₀..t₁, ∑ j, ((stm A t t₀)ᵀ * (C t)ᵀ * C t * stm A t t₀) i j * x j := by
      rw [intervalIntegral.integral_finsetSum fun j _ => (hM j).mul_const (x j)]
      simp only [intervalIntegral.integral_mul_const]
    _ = _ := by
      rw [intervalIntegral_eval (fun i => hp.intervalIntegrable_comp ht
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
          (q.1ᵀ *ᵥ (q.2ᵀ *ᵥ (q.2 *ᵥ (q.1 *ᵥ x)))) i) (by fun_prop))]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [mulVec_mulVec, Matrix.mul_assoc]
      rfl

open Set in
/-- Helper (no book label, l14:thm:ltv): `wᵀW_o(t₀, t₁)x = ∫ (C(t)Φ(t, t₀)w)ᵀC(t)Φ(t, t₀)x dt`. -/
theorem dotProduct_ltvObsGramian_mulVec (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    (w x : Fin n → ℝ) :
    w ⬝ᵥ (ltvObsGramian A C t₀ t₁ *ᵥ x) =
      ∫ t in t₀..t₁, (C t *ᵥ (stm A t t₀ *ᵥ w)) ⬝ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x)) := by
  rw [ltvObsGramian_mulVec A C ht hA hC x]
  exact ltvObs_dotProduct_integral A C ht hA hC ((ltvObs_pwc_pair A C ht hA hC).comp
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ => q.2 *ᵥ (q.1 *ᵥ x))
    (by fun_prop)) w

open Set in
/-- Helper (no book label, l14:thm:ltv): if `C(t)Φ(t, t₀)x = 0` on `[t₀, t₁]` except at finitely
many points then `W_o(t₀, t₁)x = 0`, and if `xᵀW_o(t₀, t₁)x = 0` then `C(t)Φ(t, t₀)x = 0` on
`[t₀, t₁]` except at finitely many points. -/
theorem ltvObsGramian_mulVec_eq_zero_iff (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Icc t₀ t₁) A) (hC : IsPiecewiseContinuousOn (Icc t₀ t₁) C)
    (x : Fin n → ℝ) :
    (x ⬝ᵥ (ltvObsGramian A C t₀ t₁ *ᵥ x) = 0 →
      ∃ S : Finset ℝ, ∀ t ∈ Icc t₀ t₁, t ∉ S → C t *ᵥ (stm A t t₀ *ᵥ x) = 0) ∧
    ((∃ S : Finset ℝ, ∀ t ∈ Icc t₀ t₁, t ∉ S → C t *ᵥ (stm A t t₀ *ᵥ x) = 0) →
      ltvObsGramian A C t₀ t₁ *ᵥ x = 0) := by
  constructor
  · intro h
    rw [dotProduct_ltvObsGramian_mulVec A C ht.le hA hC] at h
    obtain ⟨S, hS⟩ := ((ltvObs_pwc_pair A C ht.le hA hC).comp
      (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
        (q.2 *ᵥ (q.1 *ᵥ x)) ⬝ᵥ (q.2 *ᵥ (q.1 *ᵥ x))) (by fun_prop)).eq_zero_of_integral_eq_zero
      ht (fun t _ => dotProduct_self_nonneg' _) h
    exact ⟨S, fun t htI htS => dotProduct_self_eq_zero.1 (hS t htI htS)⟩
  · rintro ⟨S, hS⟩
    set v := ltvObsGramian A C t₀ t₁ *ᵥ x
    have h : v ⬝ᵥ v = 0 := by
      conv_lhs => arg 2; rw [show v = ltvObsGramian A C t₀ t₁ *ᵥ x from rfl]
      rw [dotProduct_ltvObsGramian_mulVec A C ht.le hA hC]
      refine intervalIntegral_eq_zero_of_eq_zero_off_finset ht.le S fun t htI htS => ?_
      rw [hS t htI htS, dotProduct_zero]
    exact dotProduct_self_eq_zero.1 h

/-- `l14:def:ltv` Observability on `[t₀, t₁]` of `ẋ = A(t)x`, `y = C(t)x`, unfolded: `x(t₀)` is
uniquely determined by the output `y(t) = C(t)Φ(t, t₀)x(t₀)`, `t₀ ≤ t ≤ t₁`: two initial states
whose outputs agree there, except at finitely many instants, are equal.
DECISION: the definition is `LTVObservableOn`; outputs differing at finitely many
instants are identified (the book's convention after l14:def:ltv); the piecewise continuity of
`A(·)`, `C(·)` is a hypothesis of the theorems that use it. -/
theorem ltvObservableOn_iff_formula (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (t₀ t₁ : ℝ) :
    LTVObservableOn A C t₀ t₁ ↔
      ∀ x x' : Fin n → ℝ,
        (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
          C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) → x = x' := by
  exact Iff.rfl

/-- `l14:thm:ltv` (part: Gramian test) `ẋ = A(t)x`, `y = C(t)x` is observable on `[t₀, t₁]` iff
`W_o(t₀, t₁) = ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀC(t)Φ(t, t₀) dt` is invertible.
DECISION: `A(·)`, `C(·)` piecewise continuous on `[t₀, t₁]` (l14:def:ltv), `t₀ < t₁`;
invertible = `IsUnit det`. -/
theorem ltvObservableOn_iff_ltvObsGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) :
    LTVObservableOn A C t₀ t₁ ↔ IsUnit (ltvObsGramian A C t₀ t₁).det := by
  constructor
  · intro ho
    by_contra hW
    have hdet : (ltvObsGramian A C t₀ t₁).det = 0 := by
      rwa [isUnit_iff_ne_zero, not_not] at hW
    obtain ⟨v, hv, hWv⟩ := exists_mulVec_eq_zero_iff.2 hdet
    obtain ⟨S, hS⟩ := (ltvObsGramian_mulVec_eq_zero_iff A C ht hA hC v).1
      (by rw [hWv, dotProduct_zero])
    exact hv (ho v 0 ⟨S, fun t htI htS => by rw [hS t htI htS, mulVec_zero, mulVec_zero]⟩)
  · rintro hW x x' ⟨S, hS⟩
    have h0 := (ltvObsGramian_mulVec_eq_zero_iff A C ht hA hC (x - x')).2
      ⟨S, fun t htI htS => by rw [mulVec_sub, mulVec_sub, hS t htI htS, sub_self]⟩
    have : x - x' = 0 := by
      rw [← one_mulVec (x - x'), ← nonsing_inv_mul _ hW, ← mulVec_mulVec, h0, mulVec_zero]
    exact sub_eq_zero.1 this

/-- `l14:thm:ltv` (part: reconstruction) If the system is observable on `[t₀, t₁]`, then
`x̂ = W_o(t₀, t₁)⁻¹ ∫_{t₀}^{t₁} Φ(t, t₀)ᵀC(t)ᵀy(t) dt` recovers `x(t₀)` from the output
`y(t) = C(t)Φ(t, t₀)x(t₀)`, and for any record `y` (not necessarily produced by the system) it is
the least-squares reconstruction: the unique minimizer over `x` of
`∫_{t₀}^{t₁} ‖y(t) - C(t)Φ(t, t₀)x‖₂² dt`.
DECISION: records are piecewise continuous on `[t₀, t₁]` (as the outputs are); `‖·‖₂²` is a dot
product; "unique minimizer" as in `lsq_reconstruct` (l14:thm:reconstruct): `J(x̂) ≤ J(x)` for every
`x`, and `J(x) = J(x̂)` only for `x = x̂`. -/
theorem ltv_reconstruct (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (C : ℝ → Matrix (Fin p) (Fin n) ℝ)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) (ho : LTVObservableOn A C t₀ t₁) :
    let xh : (ℝ → Fin p → ℝ) → Fin n → ℝ := fun y =>
      (ltvObsGramian A C t₀ t₁)⁻¹ *ᵥ ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)
    (∀ x₀ : Fin n → ℝ, xh (fun t => C t *ᵥ (stm A t t₀ *ᵥ x₀)) = x₀) ∧
    ∀ y : ℝ → Fin p → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁) y →
      let J : (Fin n → ℝ) → ℝ := fun x =>
        ∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))
      (∀ x : Fin n → ℝ, J (xh y) ≤ J x) ∧ ∀ x : Fin n → ℝ, J x = J (xh y) → x = xh y := by
  intro xh
  have hW := (ltvObservableOn_iff_ltvObsGramian A C ht hA hC).1 ho
  set W := ltvObsGramian A C t₀ t₁ with hWdef
  have hp := ltvObs_pwc_pair A C ht.le hA hC
  have hG : ∀ x : Fin n → ℝ, IsPiecewiseContinuousOn (Set.Icc t₀ t₁)
      (fun t => C t *ᵥ (stm A t t₀ *ᵥ x)) := fun x => hp.comp
    (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ => q.2 *ᵥ (q.1 *ᵥ x))
    (by fun_prop)
  refine ⟨fun x₀ => ?_, fun y hy => ?_⟩
  · change W⁻¹ *ᵥ (∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ (C t *ᵥ (stm A t t₀ *ᵥ x₀)))) = x₀
    rw [← ltvObsGramian_mulVec A C ht.le hA hC, mulVec_mulVec, nonsing_inv_mul _ hW, one_mulVec]
  intro J
  set r := ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t) with hr
  have hxh : xh y = W⁻¹ *ᵥ r := rfl
  set a : ℝ → Fin p → ℝ := fun t => y t - C t *ᵥ (stm A t t₀ *ᵥ xh y) with ha
  have hpa : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) a := (hy.prodMk (hG (xh y))).comp
    (g := fun q : (Fin p → ℝ) × (Fin p → ℝ) => q.1 - q.2) (by fun_prop)
  -- the residual is orthogonal to every output: `𝓛_o^* a = 0`
  have hra : ∫ t in t₀..t₁, (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ a t) = 0 := by
    have i1 : IntervalIntegrable (fun t => (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ y t)) volume t₀ t₁ :=
      (hp.prodMk hy).intervalIntegrable_vec ht.le
        (g := fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ) × (Fin p → ℝ) =>
          q.1.1ᵀ *ᵥ (q.1.2ᵀ *ᵥ q.2)) (by fun_prop)
    have i2 : IntervalIntegrable (fun t => (stm A t t₀)ᵀ *ᵥ ((C t)ᵀ *ᵥ
        (C t *ᵥ (stm A t t₀ *ᵥ xh y)))) volume t₀ t₁ :=
      hp.intervalIntegrable_vec ht.le
        (g := fun q : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin p) (Fin n) ℝ =>
          q.1ᵀ *ᵥ (q.2ᵀ *ᵥ (q.2 *ᵥ (q.1 *ᵥ xh y)))) (by fun_prop)
    simp only [ha, mulVec_sub]
    rw [intervalIntegral.integral_sub i1 i2, ← ltvObsGramian_mulVec A C ht.le hA hC, hxh,
      mulVec_mulVec, mul_nonsing_inv _ hW, one_mulVec, sub_self]
  -- `J(x) = J(x̂) + ∫ ‖C(t)Φ(t, t₀)(x - x̂)‖²`
  have hJ : ∀ x, J x = J (xh y) + ∫ t in t₀..t₁,
      (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) ⬝ᵥ (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) := by
    intro x
    have e : ∀ t, y t - C t *ᵥ (stm A t t₀ *ᵥ x) = a t - C t *ᵥ (stm A t t₀ *ᵥ (x - xh y)) := by
      intro t; simp only [ha, mulVec_sub]; abel
    have hcross : ∫ t in t₀..t₁, (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) ⬝ᵥ a t = 0 := by
      rw [← ltvObs_dotProduct_integral A C ht.le hA hC hpa, hra, dotProduct_zero]
    change (∫ t in t₀..t₁, (y t - C t *ᵥ (stm A t t₀ *ᵥ x)) ⬝ᵥ (y t - C t *ᵥ (stm A t t₀ *ᵥ x))) =
      (∫ t in t₀..t₁, a t ⬝ᵥ a t) + _
    simp only [e]
    rw [intervalIntegral_dotProduct_sub_self ht.le hpa (hG _), hcross]
    ring
  have hnn : ∀ x, 0 ≤ ∫ t in t₀..t₁,
      (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) ⬝ᵥ (C t *ᵥ (stm A t t₀ *ᵥ (x - xh y))) := fun x =>
    intervalIntegral.integral_nonneg ht.le fun t _ => dotProduct_self_nonneg' _
  refine ⟨fun x => by rw [hJ x]; linarith [hnn x], fun x hx => ?_⟩
  rw [hJ x, add_eq_left] at hx
  rw [← dotProduct_ltvObsGramian_mulVec A C ht.le hA hC] at hx
  obtain ⟨S, hS⟩ := (ltvObsGramian_mulVec_eq_zero_iff A C ht hA hC _).1 hx
  exact ho x (xh y) ⟨S, fun t htI htS => by
    have := hS t htI htS
    rwa [mulVec_sub, mulVec_sub, sub_eq_zero] at this⟩

/-- `l14:thm:ltv` (part: state at other times) For a solution of `ẋ = A(t)x` on `[t₀, t₁]`, the
state at any `t₁' ∈ [t₀, t₁]` is `Φ(t₁', t₀)x(t₀)`.
DECISION: `A(·)` piecewise continuous on `[t₀, t₁]`, `t₀ < t₁`; solution in the sense of
`IsLTVSolutionOn` (Ch. 8). -/
theorem ltv_state_eq_stm (A : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A) (x : ℝ → Fin n → ℝ)
    (hx : IsLTVSolutionOn (Set.Icc t₀ t₁) A x) :
    ∀ t₁' ∈ Set.Icc t₀ t₁, x t₁' = stm A t₁' t₀ *ᵥ x t₀ := by
  exact fun t₁' h => ltvSolution_eq_stm_mulVec Set.ordConnected_Icc hA ⟨le_rfl, ht.le⟩ hx h

/-- `l14:thm:ltv` (part: reconstructibility) Observability on `[t₀, t₁]` is equivalent to
reconstructibility of `x(t₁)`: the output on `[t₀, t₁]` determines `x(t₁) = Φ(t₁, t₀)x(t₀)`.
DECISION: reconstructibility of `x(t₁)` is stated like `LTVObservableOn` with the final state
`Φ(t₁, t₀)x(t₀)` in place of `x(t₀)` (outputs identified up to finitely many instants). -/
theorem ltvObservableOn_iff_reconstructible (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hA : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) A)
    (hC : IsPiecewiseContinuousOn (Set.Icc t₀ t₁) C) :
    LTVObservableOn A C t₀ t₁ ↔
      ∀ x x' : Fin n → ℝ,
        (∃ S : Finset ℝ, ∀ t ∈ Set.Icc t₀ t₁, t ∉ S →
          C t *ᵥ (stm A t t₀ *ᵥ x) = C t *ᵥ (stm A t t₀ *ᵥ x')) →
        stm A t₁ t₀ *ᵥ x = stm A t₁ t₀ *ᵥ x' := by
  have _ := hC
  have h01 : stm A t₀ t₁ * stm A t₁ t₀ = 1 := by
    rw [stm_mul_stm Set.ordConnected_Icc hA ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ⟨le_rfl, ht.le⟩,
      stm_self]
  constructor
  · intro ho x x' h
    rw [ho x x' h]
  · intro h x x' hxx
    have := congrArg (fun v => stm A t₀ t₁ *ᵥ v) (h x x' hxx)
    simpa only [mulVec_mulVec, h01, one_mulVec] using this

/-- Dictionary entry `obsSlidingGramian` (book l18:thm:ltv, defined in its statement; module
`Structure/Observability`): the observability Gramian of the window `[t - T, t]` transported to the
present instant, `W̄_o(t) = ∫_{t-T}^t Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, entrywise (as the approved
`ltvObsGramian`), with `Φ` the approved `stm`. The dual of the approved `slidingGramian` (Ch. 17),
whose window `[t, t + T]` looks forward. -/
noncomputable def obsSlidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (T t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in (t - T)..t, ((stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t) i j

/-- Dictionary entry `weightedObsSlidingGramian` (book l18:cor:rate, defined in its statement;
module `Structure/Observability`): the weighted window Gramian
`W̄_{o,γ}(t) = ∫_{t-T}^t e^{2γ(τ - t)}Φ(τ, t)ᵀC(τ)ᵀC(τ)Φ(τ, t) dτ`, entrywise. -/
noncomputable def weightedObsSlidingGramian (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (T γ t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ τ in (t - T)..t,
    Real.exp (2 * γ * (τ - t)) * ((stm A τ t)ᵀ * (C τ)ᵀ * C τ * stm A τ t) i j

end LinearSystems

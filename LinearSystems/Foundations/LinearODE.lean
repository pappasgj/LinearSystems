/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Foundations.Spectrum
import LinearSystems.Foundations.JordanForm
import LinearSystems.Foundations.MatrixFunction

/-!
# LinearODE

Solutions of linear differential equations with constant coefficients and their state-transition
matrix.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Definitions approved with the book's
Ch. 07 statements (`LinearSystemsBook/Ch07.lean`).
Docstrings keep the book labels and the book's DECISIONs.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `stmLTI` (book l07:def:stm; module `Foundations/LinearODE`): the state
transition matrix of `ẋ = Ax`, `Φ(t, t₀) = e^{A(t-t₀)}`, for constant `A`. (The time-varying
`Φ(t, τ)` of Ch. 8 is `stm` in `Model/LTV`; this is its LTI special case.) -/
noncomputable def stmLTI (A : Matrix (Fin n) (Fin n) ℝ) (t t₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  expm A (t - t₀)

/-- Helper (no book label, l07:thm:zi): two solutions on `ℝ` of `ẋ = Lx` (`L` a continuous linear
map) that agree at one time agree everywhere. -/
theorem eq_of_hasDerivAt_clm_of_eq_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E
    →L[ℝ] E)
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (L (f t)) t) (hg : ∀ t, HasDerivAt g (L (g t)) t)
    (t₀ : ℝ) (h : f t₀ = g t₀) : f = g :=
  ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (K := ‖L‖₊)
    (fun _ => L.lipschitzWith.lipschitzOnWith) (fun t => ⟨hf t, trivial⟩)
    (fun t => ⟨hg t, trivial⟩) h

/-- `l07:thm:zi` For `A ∈ ℝ^{n×n}` and `x₀ ∈ ℝⁿ`, the initial value problem `ẋ = Ax`,
`x(0) = x₀` has exactly one differentiable solution `x : ℝ → ℝⁿ`, namely `x(t) = e^{At}x₀`.
DECISION: "differentiable solution `x : ℝ → ℝⁿ`" is `∀ t, HasDerivAt x (A *ᵥ x t) t` (two-sided,
every real `t`); stated as: exactly one solution exists, `e^{At}x₀` is a solution, and every
solution equals it on all of `ℝ`. -/
theorem zero_input (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    (∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x 0 = x₀) ∧
    ((∀ t, HasDerivAt (fun s => expm A s *ᵥ x₀) (A *ᵥ (expm A t *ᵥ x₀)) t) ∧
      expm A 0 *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = x₀ →
      ∀ t, x t = expm A t *ᵥ x₀ := by
  have hE := (expm_deriv A).2.2.2.2 x₀
  have huniq : ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = x₀ →
      ∀ t, x t = expm A t *ᵥ x₀ := fun x hx h0 t =>
    congrFun (eq_of_hasDerivAt_clm_of_eq_at (Matrix.mulVecLin A).toContinuousLinearMap hx hE.1 0
      (by rw [h0, hE.2])) t
  exact ⟨⟨fun s => expm A s *ᵥ x₀, hE, fun y hy => funext (huniq y hy.1 hy.2)⟩, hE, huniq⟩

/-- `l07:thm:zit0` For every `t₀ ∈ ℝ` and `x₀ ∈ ℝⁿ`, `ẋ = Ax`, `x(t₀) = x₀` has the unique
solution `x(t) = e^{A(t-t₀)}x₀`, `t ∈ ℝ`.
DECISION: solutions as in `l07:thm:zi` (differentiable on all of `ℝ`). -/
theorem zero_input_t0 (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    (∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x t₀ = x₀) ∧
    ((∀ t, HasDerivAt (fun s => expm A (s - t₀) *ᵥ x₀) (A *ᵥ (expm A (t - t₀) *ᵥ x₀)) t) ∧
      expm A (t₀ - t₀) *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x t₀ = x₀ →
      ∀ t, x t = expm A (t - t₀) *ᵥ x₀ := by
  have hE := (expm_deriv A).2.2.2.2 x₀
  have hE' : (∀ t, HasDerivAt (fun s => expm A (s - t₀) *ᵥ x₀)
      (A *ᵥ (expm A (t - t₀) *ᵥ x₀)) t) ∧ expm A (t₀ - t₀) *ᵥ x₀ = x₀ :=
    ⟨fun t => (hE.1 (t - t₀)).comp_sub_const t t₀, by rw [sub_self, hE.2]⟩
  have huniq : ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x t₀ = x₀ →
      ∀ t, x t = expm A (t - t₀) *ᵥ x₀ := fun x hx h0 t =>
    congrFun (eq_of_hasDerivAt_clm_of_eq_at (Matrix.mulVecLin A).toContinuousLinearMap hx hE'.1 t₀
      (by rw [h0, hE'.2])) t
  exact ⟨⟨fun s => expm A (s - t₀) *ᵥ x₀, hE', fun y hy => funext (huniq y hy.1 hy.2)⟩, hE',
    huniq⟩

/-- `l07:def:stm` The state transition matrix of `ẋ = Ax` is `Φ(t, t₀) = e^{A(t-t₀)}`,
`t, t₀ ∈ ℝ`, so that the solution from `x(t₀)` is `x(t) = Φ(t, t₀)x(t₀)`. -/
theorem stm_spec (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t t₀ : ℝ, stmLTI A t t₀ = expm A (t - t₀)) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      ∀ t t₀ : ℝ, x t = stmLTI A t t₀ *ᵥ x t₀ :=
  ⟨fun _ _ => rfl, fun x hx t t₀ =>
    (zero_input_t0 A t₀ (x t₀)).2.2 x hx rfl t⟩

/-- Helper (no book label, l07:pro:stm): every complex square matrix has its eigenvalues listed
with repetition, `χ_B = ∏ (X - μᵢ)`. -/
theorem exists_charpoly_eq_prod_X_sub_C (B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ mu : Fin n → ℂ, B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) := by
  have hcard : B.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hl : B.charpoly.roots.toList.length = n := by rw [Multiset.length_toList, hcard]
  have hprod : (B.charpoly.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod =
      B.charpoly := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq B.charpoly_monic
      (by rw [hcard, charpoly_natDegree_eq_dim, Fintype.card_fin])
  refine ⟨fun i => B.charpoly.roots.toList.get (Fin.cast hl.symm i), ?_⟩
  refine hprod.symm.trans ?_
  rw [← Fin.prod_univ_fun_getElem]
  exact Fintype.prod_equiv (finCongr hl) _ _ fun _ => rfl

/-- Helper (no book label, l07:pro:stm): `det e^{At} = e^{t tr A}`. -/
theorem det_expm (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (expm A t).det = Real.exp (t * A.trace) := by
  apply Complex.ofReal_injective
  obtain ⟨mu, hmu⟩ := exists_charpoly_eq_prod_X_sub_C ((t : ℂ) • toℂ A)
  have h1 : ((expm A t).det : ℂ) = (toℂ (expm A t)).det :=
    Complex.ofRealHom.map_det (expm A t)
  have h2 : (toℂ A).trace = (A.trace : ℂ) := by
    simp [toℂ, Matrix.trace]
  rw [h1, toℂ_expm, (spectral_mapping_cor _ mu hmu).2.2.2.2.2.1, trace_smul, h2,
    Complex.ofReal_exp, smul_eq_mul, Complex.ofReal_mul]

/-- `l07:pro:stm` For all `t, s, r ∈ ℝ`: (i) `Φ(t, t) = I`; (ii) `Φ(t, s)Φ(s, r) = Φ(t, r)`;
(iii) `Φ(t, s)` is invertible with `Φ(t, s)⁻¹ = Φ(s, t)`; (iv) `∂Φ(t, s)/∂t = AΦ(t, s)` and
`∂Φ(t, s)/∂s = -Φ(t, s)A`; (v) `det Φ(t, s) = e^{(t-s) tr A}`.
DECISION: derivatives of matrix-valued functions in the (entrywise-equivalent) `linftyOp` norm,
as `expm_deriv` (Ch. 6). -/
theorem stm_props (A : Matrix (Fin n) (Fin n) ℝ) (t s r : ℝ) :
    stmLTI A t t = 1 ∧ stmLTI A t s * stmLTI A s r = stmLTI A t r ∧
    IsUnit (stmLTI A t s).det ∧ (stmLTI A t s)⁻¹ = stmLTI A s t ∧
    HasDerivAt (fun t' => stmLTI A t' s) (A * stmLTI A t s) t ∧
    HasDerivAt (fun s' => stmLTI A t s') (-(stmLTI A t s * A)) s ∧
    (stmLTI A t s).det = Real.exp ((t - s) * A.trace) := by
  have hmul : ∀ a b c : ℝ, stmLTI A a b * stmLTI A b c = stmLTI A a c := fun a b c => by
    unfold stmLTI
    rw [← expm_add]
    congr 1
    ring
  have hid : ∀ a : ℝ, stmLTI A a a = 1 := fun a => by
    unfold stmLTI
    rw [sub_self, expm_zero]
  have hinv : stmLTI A t s * stmLTI A s t = 1 := by rw [hmul, hid]
  refine ⟨hid t, hmul t s r, isUnit_det_of_right_inverse hinv, inv_eq_right_inv hinv, ?_, ?_,
    det_expm A (t - s)⟩
  · change HasDerivAt (fun t' => expm A (t' - s)) (A * expm A (t - s)) t
    rw [expm_commute]
    exact (hasDerivAt_expm A (t - s)).comp_sub_const t s
  · change HasDerivAt (fun s' => expm A (t - s')) (-(expm A (t - s) * A)) s
    have h := (hasDerivAt_expm A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine h.congr_deriv ?_
    simp

/-- Helper (no book label, l07:pro:modes): uniqueness for the complexified equation
`ż = (toℂ A) z`. -/
theorem eq_of_hasDerivAt_toℂ_mulVec_of_eq_at (A : Matrix (Fin n) (Fin n) ℝ) {z w : ℝ → Fin n → ℂ}
    (hz : ∀ t, HasDerivAt z (toℂ A *ᵥ z t) t) (hw : ∀ t, HasDerivAt w (toℂ A *ᵥ w t) t)
    (t₀ : ℝ) (h : z t₀ = w t₀) : z = w :=
  eq_of_hasDerivAt_clm_of_eq_at (((toℂ A).mulVecLin).restrictScalars ℝ).toContinuousLinearMap hz hw
      t₀ h

/-- Helper (no book label, l07:pro:modes): for an eigenpair `(λ, v)` of `toℂ A`,
`t ↦ c e^{λt} v` solves `ż = (toℂ A) z`. -/
theorem hasDerivAt_mul_cexp_smul_of_toℂ_mulVec_eq_smul (A : Matrix (Fin n) (Fin n) ℝ) (lam c : ℂ)
    (v : Fin n → ℂ)
    (hv : toℂ A *ᵥ v = lam • v) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (c * Complex.exp (lam * s)) • v)
      (toℂ A *ᵥ ((c * Complex.exp (lam * t)) • v)) t := by
  have h := ((((hasDerivAt_id t).ofReal_comp.const_mul lam).cexp).const_mul c).smul_const v
  refine h.congr_deriv ?_
  rw [mulVec_smul, hv, smul_smul]
  simp only [id, Complex.ofReal_one]
  ring_nf

/-- `l07:pro:modes` (part: (i)) If `Ax₀ = λx₀` then the solution from `x₀` is `e^{λt}x₀`.
DECISION: two readings, both stated: `λ`, `x₀` real and `x` a real solution; `λ`, `x₀` complex
and `z` a solution of the complexified equation `ż = (toℂ A) z`. -/
theorem modes_eigenvector (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (lam : ℝ) (x : ℝ → Fin n → ℝ), (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      A *ᵥ x 0 = lam • x 0 → ∀ t, x t = Real.exp (lam * t) • x 0) ∧
    ∀ (lam : ℂ) (z : ℝ → Fin n → ℂ), (∀ t, HasDerivAt z (toℂ A *ᵥ z t) t) →
      toℂ A *ᵥ z 0 = lam • z 0 → ∀ t : ℝ, z t = Complex.exp (lam * t) • z 0 := by
  refine ⟨fun lam x hx hv t => ?_, fun lam z hz hv t => ?_⟩
  · have hy : ∀ t, HasDerivAt (fun s => Real.exp (lam * s) • x 0)
        (A *ᵥ (Real.exp (lam * t) • x 0)) t := fun t => by
      refine (((hasDerivAt_id t).const_mul lam).exp.smul_const (x 0)).congr_deriv ?_
      rw [mulVec_smul, hv, smul_smul]
      simp only [id]
      ring_nf
    exact congrFun (eq_of_hasDerivAt_clm_of_eq_at (Matrix.mulVecLin A).toContinuousLinearMap hx hy 0
      (by simp)) t
  · have hy : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 * Complex.exp (lam * s)) • z 0)
        (toℂ A *ᵥ ((1 * Complex.exp (lam * t)) • z 0)) t :=
            hasDerivAt_mul_cexp_smul_of_toℂ_mulVec_eq_smul A lam 1 (z 0) hv
    have := congrFun (eq_of_hasDerivAt_toℂ_mulVec_of_eq_at A hz hy 0 (by simp)) t
    simpa using this

/-- Helper (no book label, l07:pro:modes): a real solution of `ẋ = Ax`, viewed as complex, solves
`ż = (toℂ A) z`. -/
theorem hasDerivAt_ofReal_toℂ_mulVec (A : Matrix (Fin n) (Fin n) ℝ) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (t : ℝ) :
    HasDerivAt (fun s j => (x s j : ℂ)) (toℂ A *ᵥ fun j => (x t j : ℂ)) t := by
  refine hasDerivAt_pi.2 fun j => ?_
  refine (hasDerivAt_pi.1 (hx t) j).ofReal_comp.congr_deriv ?_
  simp [toℂ, mulVec, dotProduct]

/-- `l07:pro:modes` (part: (ii)) If `A` is diagonalizable with eigenpairs `(λᵢ, vᵢ)` and
`x₀ = ∑ βᵢvᵢ`, then `x(t) = ∑ βᵢe^{λᵢt}vᵢ`.
DECISION: "diagonalizable with eigenpairs `(λᵢ, vᵢ)`" is: `n` linearly independent (complex)
eigenvectors `vᵢ` of `toℂ A`; the real solution `x` and `x₀` are compared after the coercion
`ℝ → ℂ` (real eigenpairs are the special case). -/
theorem modes_diagonalizable (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) (hv : ∀ i, toℂ A *ᵥ v i = lam i • v i)
    (hli : LinearIndependent ℂ v) (β : Fin n → ℂ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (h0 : (fun j => (x 0 j : ℂ)) = ∑ i, β i • v i) :
    ∀ t : ℝ, (fun j => (x t j : ℂ)) = ∑ i, (β i * Complex.exp (lam i * t)) • v i := by
  -- linear independence is not needed for the formula (it only makes the `βᵢ` unique)
  have _ := hli
  intro t
  have hw : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ∑ i, (β i * Complex.exp (lam i * s)) • v i)
      (toℂ A *ᵥ ∑ i, (β i * Complex.exp (lam i * t)) • v i) t := fun t => by
    rw [mulVec_sum]
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_mul_cexp_smul_of_toℂ_mulVec_eq_smul A (lam i) (β
        i) (v i) (hv i) t
  exact congrFun (eq_of_hasDerivAt_toℂ_mulVec_of_eq_at A (hasDerivAt_ofReal_toℂ_mulVec A hx) hw 0
      (by simp [h0])) t

/-- Helper (no book label, l07:pro:modes): the matrix exponential commutes with reindexing. -/
theorem exp_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (X : Matrix ι ι ℂ) :
    NormedSpace.exp (reindex e e X) = reindex e e (NormedSpace.exp X) :=
  (NormedSpace.map_exp (reindexAlgEquiv ℂ ℂ e) (continuous_id.matrix_reindex e e) X).symm

/-- Helper (no book label, l07:pro:modes): every entry of `t ↦ e^{Bt}` (complex `B`, eigenvalues
`μᵢ` listed with repetition) lies in the span of the functions `tʲe^{μᵢt}`, `j < n`. -/
theorem exp_smul_apply_mem_span_pow_mul_cexp (B : Matrix (Fin n) (Fin n) ℂ) (mu : Fin n → ℂ)
    (hmu : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (k l : Fin n) :
    (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • B)) k l) ∈ Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n => fun t : ℝ => (t : ℂ) ^ (p.2 : ℕ) *
        Complex.exp (mu p.1 * t)) := by
  classical
  set V := Submodule.span ℂ (Set.range fun p : Fin n × Fin n => fun t : ℝ =>
    (t : ℂ) ^ (p.2 : ℕ) * Complex.exp (mu p.1 * t))
  obtain ⟨s, lam, hinj, hrange⟩ := exists_injective_range_eq_spectrum B
  obtain ⟨q, ev, kk, h, M, -, -, hM, -, -, hA, -⟩ := jordan_form B lam hinj hrange
  set σ := finSigmaFinEquiv.trans (finCongr h)
  set μ : Fin q → ℂ := fun b => lam (ev b)
  set J := jordanMatrix μ kk h
  have hblock : ∀ (b : Fin q) (i j : Fin (kk b)),
      (fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j) ∈ V := by
    intro b i j
    obtain ⟨i0, hi0⟩ := (mem_spectrum_iff_of_charpoly_eq_prod B mu hmu (μ b)).mp
      (hrange ▸ Set.mem_range_self (ev b))
    have hkn : kk b ≤ n := h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)
    have hEJ : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j =
        Complex.exp ((t : ℂ) * μ b) *
          if i ≤ j then (t : ℂ) ^ ((j : ℕ) - i) / (((j : ℕ) - i).factorial : ℂ) else 0 := by
      intro t
      refine (congrFun₂ (exp_jordanBlock (kk b) (μ b) t) i j).trans ?_
      rw [Complex.exp_eq_exp_ℂ]
      rfl
    by_cases hij : i ≤ j
    · have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j) =
          ((((j : ℕ) - i).factorial : ℂ)⁻¹) • fun t : ℝ =>
            (t : ℂ) ^ (((⟨(j : ℕ) - i, by omega⟩ : Fin n) : ℕ)) * Complex.exp (mu i0 * t) := by
        funext t
        rw [hEJ t, ite_eq_left hij]
        simp only [Pi.smul_apply, smul_eq_mul, hi0]
        ring_nf
      rw [e]
      exact V.smul_mem _ (Submodule.subset_span ⟨(i0, ⟨(j : ℕ) - i, by omega⟩), rfl⟩)
    · have e : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j) = 0 := by
        funext t
        rw [hEJ t, ite_eq_right hij, mul_zero]
        rfl
      rw [e]
      exact V.zero_mem
  have hJ : ∀ u w : Fin n, (fun t : ℝ => NormedSpace.exp ((t : ℂ) • J) u w) ∈ V := by
    intro u w
    have he : ∀ t : ℝ, (t : ℂ) • J =
        reindex σ σ (blockDiagonal' fun b => (t : ℂ) • jordanBlock (kk b) (μ b)) := by
      intro t
      rw [show (fun b => (t : ℂ) • jordanBlock (kk b) (μ b)) =
        (t : ℂ) • fun b => jordanBlock (kk b) (μ b) from rfl, blockDiagonal'_smul]
      rfl
    have hE : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • J) = reindex σ σ
        (blockDiagonal' fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b))) := by
      intro t
      rw [he, exp_reindex, Matrix.exp_blockDiagonal']
      congr 2
      funext b
      exact NormedSpace.map_exp (Pi.evalRingHom _ b) (continuous_apply b) _
    have hf : (fun t : ℝ => NormedSpace.exp ((t : ℂ) • J) u w) = fun t : ℝ =>
        blockDiagonal' (fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)))
          (σ.symm u) (σ.symm w) := funext fun t => by rw [hE t]; rfl
    rw [hf]
    obtain ⟨⟨b, i⟩, hu⟩ : ∃ x, σ.symm u = x := ⟨_, rfl⟩
    obtain ⟨⟨b', j⟩, hw⟩ : ∃ x, σ.symm w = x := ⟨_, rfl⟩
    rw [hu, hw]
    by_cases hb : b = b'
    · subst hb
      have e : (fun t : ℝ => blockDiagonal'
          (fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b))) ⟨b, i⟩ ⟨b, j⟩) =
          fun t : ℝ => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b)) i j :=
        funext fun t => blockDiagonal'_apply_eq _ _ _ _
      rw [e]
      exact hblock b i j
    · have e : (fun t : ℝ => blockDiagonal'
          (fun b => NormedSpace.exp ((t : ℂ) • jordanBlock (kk b) (μ b))) ⟨b, i⟩ ⟨b', j⟩) = 0 :=
        funext fun t => blockDiagonal'_apply_ne _ _ _ hb
      rw [e]
      exact V.zero_mem
  have hconj : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • B) =
      M * NormedSpace.exp ((t : ℂ) • J) * M⁻¹ := by
    intro t
    rw [hA, show (t : ℂ) • (M * J * M⁻¹) = M * ((t : ℂ) • J) * M⁻¹ by
      simp,
      Matrix.exp_conj M _ ((Matrix.isUnit_iff_isUnit_det M).mpr hM)]
  have e : (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • B)) k l) =
      ∑ w, ∑ u, (M k u * M⁻¹ w l) • fun t : ℝ => NormedSpace.exp ((t : ℂ) • J) u w := by
    funext t
    rw [hconj t]
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [e]
  exact Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun u _ => V.smul_mem _ (hJ u w)

/-- `l07:pro:modes` (part: (iii)) Every entry of `x(t)` is a finite linear combination of the
functions `tʲe^{λᵢt}`, `λᵢ` an eigenvalue of `A`, `0 ≤ j < n`; for a non-real `λₖ = αₖ + iβₖ`
the functions `tʲe^{αₖt}cos βₖt` and `tʲe^{αₖt}sin βₖt` appear instead.
DECISION: eigenvalues listed with repetition, `χ_{toℂ A} = ∏ (X - μᵢ)`; the first claim is a
complex combination, the second a real combination of `tʲe^{(Re μᵢ)t}cos((Im μᵢ)t)` and
`tʲe^{(Re μᵢ)t}sin((Im μᵢ)t)` (for real `μᵢ` these are `tʲe^{μᵢt}` and `0`). -/
theorem modes_general (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)))
    (x : ℝ → Fin n → ℝ) (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (k : Fin n) :
    (∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ,
      (x t k : ℂ) = ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
    ∃ a b : Fin n → Fin n → ℝ, ∀ t : ℝ,
      x t k = ∑ i, ∑ j : Fin n, t ^ (j : ℕ) * Real.exp ((mu i).re * t) *
        (a i j * Real.cos ((mu i).im * t) + b i j * Real.sin ((mu i).im * t)) := by
  have hsol := (zero_input A (x 0)).2.2 x hx rfl
  have hmem : (fun t : ℝ => (x t k : ℂ)) ∈ Submodule.span ℂ
      (Set.range fun p : Fin n × Fin n => fun t : ℝ => (t : ℂ) ^ (p.2 : ℕ) *
        Complex.exp (mu p.1 * t)) := by
    have e : (fun t : ℝ => (x t k : ℂ)) =
        ∑ l, (x 0 l : ℂ) • fun t : ℝ => (NormedSpace.exp ((t : ℂ) • toℂ A)) k l := by
      funext t
      rw [hsol t, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ← toℂ_expm]
      simp [toℂ, mulVec, dotProduct, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (exp_smul_apply_mem_span_pow_mul_cexp _ mu hmu k l)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hc1 : ∀ t : ℝ, (x t k : ℂ) =
      ∑ i, ∑ j : Fin n, c (i, j) * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t) := by
    intro t
    rw [← congrFun hc t, Finset.sum_apply, Fintype.sum_prod_type]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨⟨fun i j => c (i, j), hc1⟩, fun i j => (c (i, j)).re, fun i j => -(c (i, j)).im,
    fun t => ?_⟩
  have h := congrArg Complex.re (hc1 t)
  rw [Complex.ofReal_re] at h
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_re,
    Complex.exp_im, Complex.mul_im]
  ring_nf

/-- Helper (no book label, l07:lem:realjordan): derivative of a planar curve `s ↦ (a s, b s)`. -/
theorem hasDerivAt_vecCons_fin_two {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s => ![a s, b s]) ![a', b'] t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · simpa using ha
  · simpa using hb

/-- Helper (no book label, l07:lem:realjordan): `e^{J_r t}` for `J_r = [α -β; β α]`. -/
theorem expm_rotation (α β t : ℝ) :
    expm !![α, -β; β, α] t = Real.exp (α * t) • !![Real.cos (β * t), -Real.sin (β * t);
      Real.sin (β * t), Real.cos (β * t)] := by
  set Jr : Matrix (Fin 2) (Fin 2) ℝ := !![α, -β; β, α]
  refine ext_of_mulVec_single fun j => ?_
  set w : Fin 2 → ℝ := Pi.single j 1
  set f : ℝ → Fin 2 → ℝ := fun s =>
    ![Real.exp (α * s) * (Real.cos (β * s) * w 0 - Real.sin (β * s) * w 1),
      Real.exp (α * s) * (Real.sin (β * s) * w 0 + Real.cos (β * s) * w 1)] with hf
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (α * s)) (Real.exp (α * s) * α) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul α).exp
  have hC : ∀ s, HasDerivAt (fun s => Real.cos (β * s)) (-Real.sin (β * s) * β) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul β).cos
  have hS : ∀ s, HasDerivAt (fun s => Real.sin (β * s)) (Real.cos (β * s) * β) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul β).sin
  have hder : ∀ s, HasDerivAt f (Jr *ᵥ f s) s := fun s => by
    have h := hasDerivAt_vecCons_fin_two
      ((hE s).mul (((hC s).mul_const (w 0)).sub ((hS s).mul_const (w 1))))
      ((hE s).mul (((hS s).mul_const (w 0)).add ((hC s).mul_const (w 1))))
    refine h.congr_deriv ?_
    ext i
    fin_cases i <;> simp [Jr, f, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h0 : f 0 = w := by
    ext i
    fin_cases i <;> simp [f]
  have hsol := (zero_input Jr w).2.2 f hder h0 t
  rw [← hsol]
  ext i
  fin_cases i <;> simp [f, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `l07:lem:realjordan` Let `A ∈ ℝ^{2×2}` have the eigenvalue `λ = α + iβ`, `β ≠ 0`, with
eigenvector `v = v_r + iv_i` (`v_r, v_i ∈ ℝ²`). Then `M = [v_i v_r]` is invertible,
`M⁻¹AM = J_r = [α -β; β α]` and `e^{J_r t} = e^{αt}[cos βt -sin βt; sin βt cos βt]`.
DECISION: an eigenvector is nonzero; `M` has columns `v_i`, `v_r`. -/
theorem real_jordan (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0) (vr vi : Fin 2 → ℝ)
    (hv0 : (fun j => ((vr j : ℂ) + vi j * Complex.I)) ≠ 0)
    (hv : toℂ A *ᵥ (fun j => ((vr j : ℂ) + vi j * Complex.I)) =
      ((α : ℂ) + β * Complex.I) • fun j => ((vr j : ℂ) + vi j * Complex.I)) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![vi 0, vr 0; vi 1, vr 1]
    let Jr : Matrix (Fin 2) (Fin 2) ℝ := !![α, -β; β, α]
    IsUnit M.det ∧ M⁻¹ * A * M = Jr ∧
    ∀ t : ℝ, expm Jr t = Real.exp (α * t) • !![Real.cos (β * t), -Real.sin (β * t);
      Real.sin (β * t), Real.cos (β * t)] := by
  intro M Jr
  have hre : ∀ j, A j 0 * vr 0 + A j 1 * vr 1 = α * vr j - β * vi j := fun j => by
    have e := congrArg Complex.re (congrFun hv j)
    simpa [toℂ, mulVec, dotProduct, Fin.sum_univ_two] using e
  have him : ∀ j, A j 0 * vi 0 + A j 1 * vi 1 = β * vr j + α * vi j := fun j => by
    have e := congrArg Complex.im (congrFun hv j)
    simp [toℂ, mulVec, dotProduct, Fin.sum_univ_two] at e
    linarith
  have hS : 0 < vr 0 ^ 2 + vr 1 ^ 2 + vi 0 ^ 2 + vi 1 ^ 2 := by
    by_contra hneg
    have h0 : vr 0 = 0 ∧ vr 1 = 0 ∧ vi 0 = 0 ∧ vi 1 = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (vr 0), sq_nonneg (vr 1),
        sq_nonneg (vi 0), sq_nonneg (vi 1)]
    apply hv0
    funext j
    fin_cases j <;> simp [h0]
  have hkey : β * (vr 0 ^ 2 + vr 1 ^ 2 + vi 0 ^ 2 + vi 1 ^ 2) =
      (A 0 1 - A 1 0) * (vr 0 * vi 1 - vr 1 * vi 0) := by
    linear_combination (-vr 0) * him 0 - vr 1 * him 1 + vi 0 * hre 0 + vi 1 * hre 1
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]
    intro h0
    have : β * (vr 0 ^ 2 + vr 1 ^ 2 + vi 0 ^ 2 + vi 1 ^ 2) = 0 := by
      rw [hkey]
      linear_combination (-(A 0 1 - A 1 0)) * h0
    rcases mul_eq_zero.mp this with h | h
    · exact hβ h
    · exact hS.ne' h
  have hAM : A * M = M * Jr := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Jr, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hre 0, hre 1, him 0, him 1]
  refine ⟨hdet, ?_, expm_rotation α β⟩
  rw [Matrix.mul_assoc, hAM, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- `l09:lem:gronwall` If `w : [0, ∞) → ℝ` is differentiable with `ẇ(t) ≤ -kw(t)` for all `t ≥ 0`
(`k ∈ ℝ`), then `w(t) ≤ e^{-kt}w(0)` for all `t ≥ 0`.
DECISION: "differentiable on `[0, ∞)`" is a derivative `w'(t)` within `[0, ∞)` at every `t ≥ 0`
(one-sided at `0`). -/
theorem le_exp_mul_of_deriv_le_neg_mul (w w' : ℝ → ℝ) (k : ℝ)
    (hw : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Set.Ici 0) t)
    (hk : ∀ t, 0 ≤ t → w' t ≤ -k * w t) :
    ∀ t, 0 ≤ t → w t ≤ Real.exp (-k * t) * w 0 := by
  intro t ht
  set g : ℝ → ℝ := fun s => w s * Real.exp (k * s)
  have hg : ∀ s, 0 ≤ s → HasDerivWithinAt g (w' s * Real.exp (k * s) +
      w s * (Real.exp (k * s) * k)) (Set.Ici 0) s := fun s hs =>
    (hw s hs).mul ((Real.hasDerivAt_exp (k * s)).comp s
      ((hasDerivAt_id s).const_mul k) |>.hasDerivWithinAt |>.congr_deriv (by simp))
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => w' s * Real.exp (k * s) +
      w s * (Real.exp (k * s) * k)) (convex_Ici 0)
      (fun s hs => (hg s hs).continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs ⊢
      exact (hg s (le_of_lt hs)).mono Set.Ioi_subset_Ici_self
    · rw [interior_Ici] at hs
      have := hk s hs.le
      have he := Real.exp_pos (k * s)
      nlinarith
  have h := hanti (Set.self_mem_Ici) ht ht
  simp only [g, mul_zero, Real.exp_zero, mul_one] at h
  have he := Real.exp_pos (k * t)
  rw [show Real.exp (-k * t) = (Real.exp (k * t))⁻¹ by rw [← Real.exp_neg]; ring_nf]
  rw [inv_mul_eq_div, le_div_iff₀ he]
  exact h

/-- Helper: if `F(0) = I` and every entry of `F` satisfies `Ḟᵢⱼ = (AF)ᵢⱼ`, then `F(t) = e^{At}`. -/
theorem expm_eq_of_hasDerivAt_entries (A : Matrix (Fin n) (Fin n) ℝ)
    (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (hF0 : F 0 = 1)
    (hF : ∀ i j t, HasDerivAt (fun s => F s i j) ((A * F t) i j) t) (t : ℝ) :
    expm A t = F t := by
  refine ext_of_mulVec_single fun j => ?_
  have hcol : ∀ s, F s *ᵥ Pi.single j 1 = fun i => F s i j := fun s => by
    ext i; simp [mulVec_single]
  have hder : ∀ s, HasDerivAt (fun s => F s *ᵥ Pi.single j 1)
      (A *ᵥ (F s *ᵥ Pi.single j 1)) s := fun s => by
    simp only [hcol]
    refine hasDerivAt_pi.2 fun i => ?_
    have h := hF i j s
    convert h using 1
    rw [← hcol, mulVec_mulVec]; simp [mulVec_single]
  exact ((zero_input A _).2.2 _ hder (by rw [hF0, one_mulVec]) t).symm

end LinearSystems

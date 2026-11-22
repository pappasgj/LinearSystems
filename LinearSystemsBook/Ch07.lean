/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystems

/-!
# Chapter 7 (The Response of Continuous-Time Linear Systems)

Every non-exercise item of the chapter as a Lean statement; every result is proved. Each
docstring starts with the book label.

Standing assumption (§7.1): "Throughout, `u : [t₀, ∞) → ℝᵐ` is piecewise continuous:
continuous except at finitely many points in every bounded interval, at each of which it has
one-sided limits." It is `IsPiecewiseContinuous t₀ u`, a hypothesis of every
statement in which an input appears (except the examples, whose inputs are explicit).

Conventions (DICTIONARY.md):
- signals are functions on all of `ℝ`; an input `u : ℝ → Fin m → ℝ` matters only on `[t₀, ∞)`;
- "`x` solves `ẋ = Ax + Bu` on `[t₀, ∞)`" (piecewise-continuous `u`) is
  `IsCTSolutionOn A B t₀ u x`: `x` continuous on `[t₀, ∞)`, with derivative `Ax + Bu` (one-sided
  at `t₀`) at every `t ≥ t₀` where `u` is continuous; uniqueness is equality on `[t₀, ∞)`;
- "a differentiable solution `x : ℝ → ℝⁿ` of `ẋ = Ax`" is `∀ t, HasDerivAt x (A *ᵥ x t) t`
  (two-sided, every real `t`), as in `IsCTSolution` (Ch. 5); real eigen-data use real
  solutions, complex eigen-data the complex equation `ż = (toℂ A) z` or `toℂ (expm A t)`;
- the state formula from `t₀ = 0` is the approved `finalState A B t x₀ u`, the output from
  `x(0) = x₀` the approved `forcedOutput A B C D x₀ u t`; from a general `t₀` the formulas are
  written out (`∫ τ in t₀..t, …`, parenthesized);
- `Φ(t, t₀)` is `stmLTI A t t₀`; zero-order hold is `IsZOH T u`; `B_d` is
  `sampledB A B T`, `A_d = expm A T`, `C_d = C`, `D_d = D`; samples are `fun k : ℕ => x (k * T)`
  and the sampled system is the approved `IsDTSolution` with constant matrices;
- node / saddle / focus / center are `IsStableNode`, `IsUnstableNode`, `IsSaddle`,
  `IsStableFocus`, `IsUnstableFocus`, `IsCenter`; the prose terms star node (`A = λI`) and
  degenerate node (not diagonalizable) are written out where used (l07:pro:tracedet);
- eigenvalues are `spectrum ℂ (toℂ A)`; lists with repetition `χ = ∏ (X - μᵢ)`
  (`conv-eigenvalue-lists`); Euclidean lengths are dot products; "`≈ v`" printed to `d` digits is
  `|· - v| <` half a unit in the last printed digit; "tends to" is `Tendsto … atTop`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch07

open LinearSystems

variable {n m p : ℕ}

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### 7.2 The zero-input response -/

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
      ∀ t, x t = expm A t *ᵥ x₀ :=
  LinearSystems.zero_input A x₀

/-- Helper (no book label, l07:ex:zi2): product rule for `M(s) *ᵥ x(s)`. -/
lemma ch07d_hasDerivAt_mulVec {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ} (hM : HasDerivAt M M' t)
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => M s *ᵥ x s) (M' *ᵥ x t + M t *ᵥ x') t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Pi.add_apply, mulVec, dotProduct]
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (fun s => M s i j) (M' i j) t :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hM
  exact h1.mul (hasDerivAt_pi.1 hx j)

/-- Helper (no book label, l07:ex:zi2): every solution of `ẋ = Ax` on `ℝ` is `e^{A(t-t₀)}x(t₀)`. -/
lemma ch07d_unique (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (t t₀ : ℝ) : x t = expm A (t - t₀) *ᵥ x t₀ := by
  have hE : ∀ s, HasDerivAt (fun s => expm A (-s)) (-(expm A (-s) * A)) s := by
    intro s
    have h2 : HasDerivAt (fun s => expm A (-s)) ((-1 : ℝ) • (expm A (-s) * A)) s :=
      (hasDerivAt_expm A (-s)).scomp s (hasDerivAt_neg s)
    rwa [neg_one_smul] at h2
  have hg : ∀ s, HasDerivAt (fun s => expm A (-s) *ᵥ x s) 0 s := by
    intro s
    have := ch07d_hasDerivAt_mulVec (hE s) (hx s)
    convert this using 1
    rw [Matrix.neg_mulVec, ← mulVec_mulVec]
    abel
  have hc := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t t₀
  calc x t = expm A t *ᵥ (expm A (-t) *ᵥ x t) := by
        rw [mulVec_mulVec, expm_mul_expm_neg, one_mulVec]
    _ = expm A t *ᵥ (expm A (-t₀) *ᵥ x t₀) := by rw [hc]
    _ = _ := by rw [mulVec_mulVec, ← expm_add, sub_eq_add_neg]

/-- Helper (no book label, l07:ex:zi2): every solution of `ẋ = Ax` is `e^{At}x(0)`. -/
lemma ch07d_unique0 (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (t : ℝ) : x t = expm A t *ᵥ x 0 := by
  simpa using ch07d_unique A x hx t 0

/-- Helper (no book label, l07:ex:zi2): derivative of a planar curve, entrywise. -/
lemma ch07d_vec2 {f g : ℝ → ℝ} {a b t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => ![f s, g s]) ![a, b] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Helper (no book label, l07:ex:zi2): `e^{At}` of a `2 × 2` matrix from the matrix ODE. -/
lemma ch07d_expm2 (A : Matrix (Fin 2) (Fin 2) ℝ) (a b c d : ℝ → ℝ)
    (ha : ∀ t, HasDerivAt a (A 0 0 * a t + A 0 1 * c t) t)
    (hc : ∀ t, HasDerivAt c (A 1 0 * a t + A 1 1 * c t) t)
    (hb : ∀ t, HasDerivAt b (A 0 0 * b t + A 0 1 * d t) t)
    (hd : ∀ t, HasDerivAt d (A 1 0 * b t + A 1 1 * d t) t)
    (ha0 : a 0 = 1) (hb0 : b 0 = 0) (hc0 : c 0 = 0) (hd0 : d 0 = 1) (t : ℝ) :
    expm A t = !![a t, b t; c t, d t] := by
  have k0 := ch07d_unique0 A (fun s => ![a s, c s]) (fun t => by
    convert ch07d_vec2 (ha t) (hc t) using 1
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]) t
  have k1 := ch07d_unique0 A (fun s => ![b s, d s]) (fun t => by
    convert ch07d_vec2 (hb t) (hd t) using 1
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]) t
  simp only [ha0, hb0, hc0, hd0] at k0 k1
  have e00 := congrFun k0 0
  have e10 := congrFun k0 1
  have e01 := congrFun k1 0
  have e11 := congrFun k1 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at e00 e10 e01 e11
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e10, e01, e11]

/-- Helper (no book label, l07:ex:zi2): `d/dt e^{kt} = ke^{kt}`. -/
lemma ch07d_hasDerivAt_exp (k t : ℝ) :
    HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * t)) t := by
  have := ((hasDerivAt_id' t).const_mul k).exp
  rw [mul_one, mul_comm] at this
  exact this

/-- Helper (no book label, l07:ex:zi2): `e^{At}` for `A = [-3 1; 0 -2]`. -/
lemma ch07d_expm_zi2 (t : ℝ) :
    expm !![-3, 1; 0, -2] t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
      0, Real.exp (-2 * t)] := by
  refine ch07d_expm2 _ (fun s => Real.exp (-3 * s)) (fun s => Real.exp (-2 * s) - Real.exp (-3 * s))
    (fun _ => 0) (fun s => Real.exp (-2 * s)) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    (fun t => ?_) ?_ ?_ ?_ ?_ t
  · exact (ch07d_hasDerivAt_exp (-3) t).congr_deriv (by simp)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  · exact ((ch07d_hasDerivAt_exp (-2) t).sub (ch07d_hasDerivAt_exp (-3) t)).congr_deriv
      (by simp; ring)
  · exact (ch07d_hasDerivAt_exp (-2) t).congr_deriv (by simp)
  all_goals simp

/-- `l07:ex:zi2` `A = [-3 1; 0 -2]`: `e^{At} = [e^{-3t} e^{-2t}-e^{-3t}; 0 e^{-2t}]`; from
`x₀ = (1, 1)` the unique solution is `e^{At}x₀ = (e^{-3t} + e^{-2t} - e^{-3t}, e^{-2t})
= e^{-2t}(1, 1)`; `ẋ = -2e^{-2t}(1, 1)` and `Ax = e^{-2t}(-3 + 1, -2) = -2e^{-2t}(1, 1)`;
`(1, 1)` is an eigenvector for `-2` and the trajectory stays on its line; from `(1, 0)`, an
eigenvector for `-3`, the solution is `e^{-3t}(1, 0)`; from `α(1, 0) + β(1, 1)` it is
`αe^{-3t}(1, 0) + βe^{-2t}(1, 1)`.
DECISION: "the unique solution" is stated for every differentiable solution on `ℝ`. -/
theorem zi2_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    (∀ t : ℝ, expm A t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
      0, Real.exp (-2 * t)]) ∧
    (∀ t : ℝ, expm A t *ᵥ ![1, 1] =
        ![Real.exp (-3 * t) + Real.exp (-2 * t) - Real.exp (-3 * t), Real.exp (-2 * t)] ∧
      ![Real.exp (-3 * t) + Real.exp (-2 * t) - Real.exp (-3 * t), Real.exp (-2 * t)] =
        Real.exp (-2 * t) • ![1, 1]) ∧
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = ![1, 1] →
      ∀ t, x t = Real.exp (-2 * t) • ![1, 1] ∧ x t ∈ Submodule.span ℝ {![1, 1]}) ∧
    (∀ t : ℝ, HasDerivAt (fun s => Real.exp (-2 * s) • (![1, 1] : Fin 2 → ℝ))
        ((-2 * Real.exp (-2 * t)) • ![1, 1]) t ∧
      A *ᵥ (Real.exp (-2 * t) • ![1, 1]) = Real.exp (-2 * t) • ![-3 + 1, -2] ∧
      Real.exp (-2 * t) • (![-3 + 1, -2] : Fin 2 → ℝ) = (-2 * Real.exp (-2 * t)) • ![1, 1]) ∧
    A *ᵥ ![1, 1] = (-2 : ℝ) • ![1, 1] ∧ A *ᵥ ![1, 0] = (-3 : ℝ) • ![1, 0] ∧
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = ![1, 0] →
      ∀ t, x t = Real.exp (-3 * t) • ![1, 0]) ∧
    ∀ (α β : ℝ) (x : ℝ → Fin 2 → ℝ), (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      x 0 = α • ![1, 0] + β • ![1, 1] →
      ∀ t, x t = (α * Real.exp (-3 * t)) • ![1, 0] + (β * Real.exp (-2 * t)) • ![1, 1] := by
  intro A
  have hE : ∀ t, expm A t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
      0, Real.exp (-2 * t)] := ch07d_expm_zi2
  have hv : ∀ t, expm A t *ᵥ ![1, 1] = Real.exp (-2 * t) • ![1, 1] := by
    intro t
    rw [hE]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hE, fun t => ⟨?_, ?_⟩, fun x hx h0 t => ?_, fun t => ⟨?_, ?_, ?_⟩, ?_, ?_,
    fun x hx h0 t => ?_, fun α β x hx h0 t => ?_⟩
  · rw [hE]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp
  · rw [ch07d_unique0 A x hx t, h0, hv]
    exact ⟨rfl, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩
  · exact (ch07d_hasDerivAt_exp (-2) t).smul_const _
  · ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp <;> ring
  · ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ch07d_unique0 A x hx t, h0, hE]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [ch07d_unique0 A x hx t, h0, hE]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- `l07:pro:modes` (part: (i)) If `Ax₀ = λx₀` then the solution from `x₀` is `e^{λt}x₀`.
DECISION: two readings, both stated: `λ`, `x₀` real and `x` a real solution; `λ`, `x₀` complex
and `z` a solution of the complexified equation `ż = (toℂ A) z`. -/
theorem modes_eigenvector (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (lam : ℝ) (x : ℝ → Fin n → ℝ), (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      A *ᵥ x 0 = lam • x 0 → ∀ t, x t = Real.exp (lam * t) • x 0) ∧
    ∀ (lam : ℂ) (z : ℝ → Fin n → ℂ), (∀ t, HasDerivAt z (toℂ A *ᵥ z t) t) →
      toℂ A *ᵥ z 0 = lam • z 0 → ∀ t : ℝ, z t = Complex.exp (lam * t) • z 0 :=
  LinearSystems.modes_eigenvector A

/-- `l07:pro:modes` (part: (ii)) If `A` is diagonalizable with eigenpairs `(λᵢ, vᵢ)` and
`x₀ = ∑ βᵢvᵢ`, then `x(t) = ∑ βᵢe^{λᵢt}vᵢ`.
DECISION: "diagonalizable with eigenpairs `(λᵢ, vᵢ)`" is: `n` linearly independent (complex)
eigenvectors `vᵢ` of `toℂ A`; the real solution `x` and `x₀` are compared after the coercion
`ℝ → ℂ` (real eigenpairs are the special case). -/
theorem modes_diagonalizable (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) (hv : ∀ i, toℂ A *ᵥ v i = lam i • v i)
    (hli : LinearIndependent ℂ v) (β : Fin n → ℂ) (x : ℝ → Fin n → ℝ)
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (h0 : (fun j => (x 0 j : ℂ)) = ∑ i, β i • v i) :
    ∀ t : ℝ, (fun j => (x t j : ℂ)) = ∑ i, (β i * Complex.exp (lam i * t)) • v i :=
  LinearSystems.modes_diagonalizable A lam v hv hli β x hx h0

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
        (a i j * Real.cos ((mu i).im * t) + b i j * Real.sin ((mu i).im * t)) :=
  LinearSystems.modes_general A mu hmu x hx k

/-- Helper (no book label, l07:ex:zi2): `e^{At}x₀` solves `ẋ = Ax`. -/
lemma ch07d_expm_sol (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => expm A s *ᵥ x₀) (A *ᵥ (expm A t *ᵥ x₀)) t :=
  ((expm_deriv A).2.2.2.2 x₀).1 t

/-- Helper (no book label, l07:ex:tanks): a planar curve has a derivative iff its entries do. -/
lemma ch07d_vec2_iff {f g : ℝ → ℝ} {v : Fin 2 → ℝ} {t : ℝ} :
    HasDerivAt (fun s => ![f s, g s]) v t ↔ HasDerivAt f (v 0) t ∧ HasDerivAt g (v 1) t := by
  constructor
  · intro h
    exact ⟨by simpa using hasDerivAt_pi.1 h 0, by simpa using hasDerivAt_pi.1 h 1⟩
  · rintro ⟨hf, hg⟩
    have := ch07d_vec2 hf hg
    convert this using 1
    ext i; fin_cases i <;> rfl

/-- Helper (no book label, l07:ex:msd): `e^{At}y(0) = y(t)` along a solution `y`. -/
lemma ch07d_expm_mulVec_sol (A : Matrix (Fin n) (Fin n) ℝ) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t, HasDerivAt y (A *ᵥ y t) t) (t : ℝ) : expm A t *ᵥ y 0 = y t :=
  (ch07d_unique0 A y hy t).symm

/-- Helper (no book label, l07:ex:tanks): the characteristic polynomial of a real `2 × 2`
matrix. -/
lemma ch07d_charpoly2 (A : Matrix (Fin 2) (Fin 2) ℝ) (s q : ℝ) (hs : A 0 0 + A 1 1 = s)
    (hq : A 0 0 * A 1 1 - A 0 1 * A 1 0 = q) :
    A.charpoly = Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C q := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hs, hq]

/-- Helper (no book label, l07:ex:tanks): the spectrum of a real `2 × 2` matrix, from the sum
and product of its two (complex) eigenvalues. -/
lemma ch07d_spectrum2 (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℂ)
    (hs : ((A 0 0 + A 1 1 : ℝ) : ℂ) = a + b)
    (hq : ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) : ℂ) = a * b) :
    spectrum ℂ (toℂ A) = {a, b} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  have e : ∀ i j, toℂ A i j = (A i j : ℂ) := fun _ _ => rfl
  simp only [e]
  push_cast at hs hq
  rw [hs, hq]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  rw [show z ^ 2 - (a + b) * z + a * b = (z - a) * (z - b) by ring, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- Helper (no book label, l07:ex:tanks): `e^{kt} → 0` for `k < 0`. -/
lemma ch07d_tendsto_exp {k : ℝ} (hk : k < 0) :
    Tendsto (fun t => Real.exp (k * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hk)

/-- Helper (no book label, l07:ex:tanks): entrywise limits of a planar curve. -/
lemma ch07d_tendsto_vec2 {f g : ℝ → ℝ} {a b : ℝ} (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) : Tendsto (fun t => ![f t, g t]) atTop (𝓝 ![a, b]) := by
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- Helper (no book label, l07:ex:tanks): `e^{-2t} = (e^{-t})²`. -/
lemma ch07d_exp_two (t : ℝ) : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
  rw [← Real.exp_nat_mul]
  ring_nf

/-- Helper (no book label, l07:ex:msd): a second-order scalar equation as the companion system. -/
lemma ch07d_second_order (κ γ : ℝ) (P : ℝ → ℝ → Prop) (y : ℝ → ℝ)
    (hP : ∀ t a, P t a ↔ a = -κ * y t - γ * deriv y t) :
    ((∀ t, HasDerivAt y (deriv y t) t) ∧ ∀ t, ∃ a, HasDerivAt (deriv y) a t ∧ P t a) ↔
      ∀ t, HasDerivAt (fun s => ![y s, deriv y s]) (!![0, 1; -κ, -γ] *ᵥ ![y t, deriv y t]) t := by
  have hv : ∀ t, !![0, 1; -κ, -γ] *ᵥ ![y t, deriv y t] =
      ![deriv y t, -κ * y t - γ * deriv y t] := fun t => by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  simp only [hv, ch07d_vec2_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2⟩ t
    obtain ⟨a, ha, hPa⟩ := h2 t
    exact ⟨h1 t, ha.congr_deriv ((hP t a).1 hPa)⟩
  · intro h
    exact ⟨fun t => (h t).1, fun t => ⟨_, (h t).2, (hP t _).2 rfl⟩⟩

/-- Helper (no book label, l07:ex:msd): `e^{At}x₀` is any solution `y` with `y(0) = x₀`. -/
lemma ch07d_expm_apply (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) {y : ℝ → Fin n → ℝ}
    (hy : ∀ t, HasDerivAt y (A *ᵥ y t) t) (h0 : y 0 = x₀) (t : ℝ) : expm A t *ᵥ x₀ = y t := by
  rw [← h0]
  exact ch07d_expm_mulVec_sol A hy t

/-- Helper (no book label, l07:ex:msd): `d/dt cos(kt) = -k sin(kt)`. -/
lemma ch07d_hasDerivAt_cos (k t : ℝ) :
    HasDerivAt (fun s => Real.cos (k * s)) (-(k * Real.sin (k * t))) t := by
  have := ((hasDerivAt_id' t).const_mul k).cos
  rw [mul_one] at this
  convert this using 1
  ring

/-- Helper (no book label, l07:ex:msd): `d/dt sin(kt) = k cos(kt)`. -/
lemma ch07d_hasDerivAt_sin (k t : ℝ) :
    HasDerivAt (fun s => Real.sin (k * s)) (k * Real.cos (k * t)) t := by
  have := ((hasDerivAt_id' t).const_mul k).sin
  rw [mul_one] at this
  convert this using 1
  ring

/-- Helper (no book label, l07:ex:msd): arbitrarily late times of the form `x + 2πN`. -/
lemma ch07d_late (T x : ℝ) (hx : 0 ≤ x) : ∃ N : ℕ, T < x + N * (2 * Real.pi) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (T / (2 * Real.pi))
  refine ⟨N, ?_⟩
  have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hN
  linarith

/-- Helper (no book label, l07:ex:msd): `e^{-t}(cos t + sin t)` changes sign at arbitrarily
late times. -/
lemma ch07d_osc_damped :
    (∀ T, ∃ t, T < t ∧ Real.exp (-t) * (Real.cos t + Real.sin t) < 0) ∧
    (∀ T, ∃ t, T < t ∧ 0 < Real.exp (-t) * (Real.cos t + Real.sin t)) := by
  constructor
  · intro T
    obtain ⟨N, hN⟩ := ch07d_late T Real.pi Real.pi_pos.le
    refine ⟨_, hN, ?_⟩
    rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi, Real.sin_pi]
    nlinarith [Real.exp_pos (-(Real.pi + N * (2 * Real.pi)))]
  · intro T
    obtain ⟨N, hN⟩ := ch07d_late T 0 le_rfl
    refine ⟨_, hN, ?_⟩
    rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero, Real.sin_zero]
    nlinarith [Real.exp_pos (-(0 + N * (2 * Real.pi)))]

/-- Helper (no book label, l07:ex:msd): `e^{-t}(cos t + sin t) → 0`. -/
lemma ch07d_tendsto_damped :
    Tendsto (fun t => Real.exp (-t) * (Real.cos t + Real.sin t)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun t => 2 * Real.exp (-1 * t)) atTop (𝓝 0) := by
    simpa using (ch07d_tendsto_exp (k := -1) (by norm_num)).const_mul 2
  refine squeeze_zero_norm (fun t => ?_) h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul]
  have : |Real.cos t + Real.sin t| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos t, Real.neg_one_le_sin t, Real.cos_le_one t,
      Real.sin_le_one t]
  nlinarith [Real.exp_pos (-t)]

/-- `l07:ex:msd` `mq̈ + cq̇ + kq = 0` with `x = (q, q̇)` is `ẋ = Ax`, `A = [0 1; -k/m -c/m]`,
`χ_A = λ² + (c/m)λ + k/m`. With `m = 1`, `k = 2`, from `x₀ = (1, 0)`: overdamped `c = 3`,
`χ_A = (λ+1)(λ+2)`, eigenvalues `-1, -2`, `q(t) = 2e^{-t} - e^{-2t}`, returning to rest without
crossing zero; underdamped `c = 2`, `χ_A = λ² + 2λ + 2`, eigenvalues `-1 ± i`,
`q(t) = e^{-t}(cos t + sin t)`, oscillating while decaying; undamped `c = 0`, eigenvalues
`± i√2`, `q(t) = cos √2t`, oscillating forever; in each case `q(0) = 1`, `q̇(0) = 0`.
DECISION: `m > 0`; `mq̈ + cq̇ + kq = 0` is: `q` differentiable with `q̇ = deriv q`, which has a
derivative `a` with `ma + cq̇ + kq = 0` at every `t`; `q(t)` is the first entry of `e^{At}x₀`;
"returns to rest" is `x(t) → 0`; "without crossing zero" is `q(t) > 0` for `t ≥ 0`;
"oscillates" is: `q` takes both signs at arbitrarily large times; "decaying" is `q(t) → 0`. -/
theorem msd_example :
    ∀ m k c : ℝ, 0 < m →
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -(k / m), -(c / m)]
    let q : ℝ → ℝ := fun t => (expm A t *ᵥ ![1, 0]) 0
    (∀ y : ℝ → ℝ, ((∀ t, HasDerivAt y (deriv y t) t) ∧
        ∀ t, ∃ a, HasDerivAt (deriv y) a t ∧ m * a + c * deriv y t + k * y t = 0) ↔
      ∀ t, HasDerivAt (fun s => ![y s, deriv y s]) (A *ᵥ ![y t, deriv y t]) t) ∧
    A.charpoly = Polynomial.X ^ 2 + Polynomial.C (c / m) * Polynomial.X +
      Polynomial.C (k / m) ∧
    (m = 1 → k = 2 → c = 3 →
      A.charpoly = (Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 2) ∧
      spectrum ℂ (toℂ A) = {-1, -2} ∧ (∀ t, q t = 2 * Real.exp (-t) - Real.exp (-2 * t)) ∧
      (∀ t, 0 ≤ t → 0 < q t) ∧ Tendsto (fun t => expm A t *ᵥ ![1, 0]) atTop (𝓝 0) ∧
      q 0 = 1 ∧ deriv q 0 = 0) ∧
    (m = 1 → k = 2 → c = 2 →
      A.charpoly = Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 ∧
      spectrum ℂ (toℂ A) = {-1 + Complex.I, -1 - Complex.I} ∧
      (∀ t, q t = Real.exp (-t) * (Real.cos t + Real.sin t)) ∧
      Tendsto q atTop (𝓝 0) ∧ (∀ T, ∃ t, T < t ∧ q t < 0) ∧ (∀ T, ∃ t, T < t ∧ 0 < q t) ∧
      q 0 = 1 ∧ deriv q 0 = 0) ∧
    (m = 1 → k = 2 → c = 0 →
      spectrum ℂ (toℂ A) = {Complex.I * Real.sqrt 2, -(Complex.I * Real.sqrt 2)} ∧
      (∀ t, q t = Real.cos (Real.sqrt 2 * t)) ∧
      (∀ T, ∃ t, T < t ∧ q t < 0) ∧ (∀ T, ∃ t, T < t ∧ 0 < q t) ∧
      q 0 = 1 ∧ deriv q 0 = 0) := by
  intro m k c hm A q
  have hq0 : q 0 = 1 := by simp [q, expm_zero]
  have hdq : deriv q 0 = 0 := by
    have h := hasDerivAt_pi.1 (ch07d_expm_sol A ![1, 0] 0) 0
    rw [h.deriv]
    simp [A, expm_zero, mulVec, dotProduct, Fin.sum_univ_two]
  have hcp : A.charpoly = Polynomial.X ^ 2 + Polynomial.C (c / m) * Polynomial.X +
      Polynomial.C (k / m) := by
    rw [ch07d_charpoly2 A (-(c / m)) (k / m) (by simp [A]) (by simp [A]), map_neg]
    ring
  refine ⟨fun y => ch07d_second_order _ _ _ y fun t a => ?_, hcp, ?_, ?_, ?_⟩
  · constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · rintro rfl rfl rfl
    have hy : ∀ t, HasDerivAt (fun s => ![2 * Real.exp (-1 * s) - Real.exp (-2 * s),
        -2 * Real.exp (-1 * s) + 2 * Real.exp (-2 * s)])
        (A *ᵥ ![2 * Real.exp (-1 * t) - Real.exp (-2 * t),
          -2 * Real.exp (-1 * t) + 2 * Real.exp (-2 * t)]) t := fun t => by
      have h1 := ch07d_hasDerivAt_exp (-1) t
      have h2 := ch07d_hasDerivAt_exp (-2) t
      refine (ch07d_vec2 ((h1.const_mul 2).sub h2)
        ((h1.const_mul (-2)).add (h2.const_mul 2))).congr_deriv ?_
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hE := ch07d_expm_apply A ![1, 0] hy (by ext i; fin_cases i <;> simp; norm_num)
    have hqt : ∀ t, q t = 2 * Real.exp (-t) - Real.exp (-2 * t) := fun t => by
      simp only [q, hE]; simp
    refine ⟨?_, ?_, hqt, fun t ht => ?_, ?_, hq0, hdq⟩
    · rw [ch07d_charpoly2 A (-3) 2 (by norm_num [A]) (by norm_num [A])]
      simp only [map_neg, Polynomial.C_ofNat, map_one]
      ring
    · exact ch07d_spectrum2 A (-1) (-2) (by norm_num [A]) (by norm_num [A])
    · rw [hqt, ch07d_exp_two]
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.exp_pos (-t)]
    · simp only [hE]
      rw [show (0 : Fin 2 → ℝ) = ![0, 0] by ext i; fin_cases i <;> rfl]
      have h1 := ch07d_tendsto_exp (k := -1) (by norm_num)
      have h2 := ch07d_tendsto_exp (k := -2) (by norm_num)
      have := ch07d_tendsto_vec2 ((h1.const_mul 2).sub h2)
        ((h1.const_mul (-2)).add (h2.const_mul 2))
      simpa using this
  · rintro rfl rfl rfl
    have hy : ∀ t, HasDerivAt (fun s => ![Real.exp (-1 * s) * (Real.cos s + Real.sin s),
        -2 * Real.exp (-1 * s) * Real.sin s])
        (A *ᵥ ![Real.exp (-1 * t) * (Real.cos t + Real.sin t),
          -2 * Real.exp (-1 * t) * Real.sin t]) t := fun t => by
      have h1 := ch07d_hasDerivAt_exp (-1) t
      refine (ch07d_vec2 (h1.mul ((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)))
        ((h1.const_mul (-2)).mul (Real.hasDerivAt_sin t))).congr_deriv ?_
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    have hE := ch07d_expm_apply A ![1, 0] hy (by ext i; fin_cases i <;> simp)
    have hqt : ∀ t, q t = Real.exp (-t) * (Real.cos t + Real.sin t) := fun t => by
      simp only [q, hE]; simp
    have hqf : q = fun t => Real.exp (-t) * (Real.cos t + Real.sin t) := funext hqt
    refine ⟨?_, ?_, hqt, ?_, ?_, ?_, hq0, hdq⟩
    · rw [hcp]; simp only [div_one]
    · refine ch07d_spectrum2 A _ _ ?_ ?_
      · simp [A]; ring
      · simp [A, Complex.ext_iff]; norm_num
    · rw [hqf]; exact ch07d_tendsto_damped
    · rw [hqf]; exact ch07d_osc_damped.1
    · rw [hqf]; exact ch07d_osc_damped.2
  · rintro rfl rfl rfl
    have hy : ∀ t, HasDerivAt (fun s => ![Real.cos (Real.sqrt 2 * s),
        -Real.sqrt 2 * Real.sin (Real.sqrt 2 * s)])
        (A *ᵥ ![Real.cos (Real.sqrt 2 * t), -Real.sqrt 2 * Real.sin (Real.sqrt 2 * t)]) t :=
      fun t => by
      refine (ch07d_vec2 (ch07d_hasDerivAt_cos (Real.sqrt 2) t)
        ((ch07d_hasDerivAt_sin (Real.sqrt 2) t).const_mul (-Real.sqrt 2))).congr_deriv ?_
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (Real.cos (Real.sqrt 2 * t)) *
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hE := ch07d_expm_apply A ![1, 0] hy (by ext i; fin_cases i <;> simp)
    have hqt : ∀ t, q t = Real.cos (Real.sqrt 2 * t) := fun t => by
      simp only [q, hE]; simp
    have hsp : 0 < Real.sqrt 2 := by positivity
    refine ⟨?_, hqt, fun T => ?_, fun T => ?_, hq0, hdq⟩
    · refine ch07d_spectrum2 A _ _ ?_ ?_
      · simp [A]
      · have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        simp only [A]
        push_cast
        simp
        linear_combination (Complex.I ^ 2) * h2 + 2 * Complex.I_sq
    · obtain ⟨N, hN⟩ := ch07d_late (T * Real.sqrt 2) Real.pi Real.pi_pos.le
      refine ⟨(Real.pi + N * (2 * Real.pi)) / Real.sqrt 2, ?_, ?_⟩
      · rw [lt_div_iff₀ hsp]; exact hN
      · rw [hqt, mul_div_cancel₀ _ hsp.ne', Real.cos_add_nat_mul_two_pi, Real.cos_pi]
        norm_num
    · obtain ⟨N, hN⟩ := ch07d_late (T * Real.sqrt 2) 0 le_rfl
      refine ⟨(0 + N * (2 * Real.pi)) / Real.sqrt 2, ?_, ?_⟩
      · rw [lt_div_iff₀ hsp]; exact hN
      · rw [hqt, mul_div_cancel₀ _ hsp.ne', Real.cos_add_nat_mul_two_pi, Real.cos_zero]
        norm_num

/-- `l07:thm:zit0` For every `t₀ ∈ ℝ` and `x₀ ∈ ℝⁿ`, `ẋ = Ax`, `x(t₀) = x₀` has the unique
solution `x(t) = e^{A(t-t₀)}x₀`, `t ∈ ℝ`.
DECISION: solutions as in `l07:thm:zi` (differentiable on all of `ℝ`). -/
theorem zero_input_t0 (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    (∃! x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧ x t₀ = x₀) ∧
    ((∀ t, HasDerivAt (fun s => expm A (s - t₀) *ᵥ x₀) (A *ᵥ (expm A (t - t₀) *ᵥ x₀)) t) ∧
      expm A (t₀ - t₀) *ᵥ x₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x t₀ = x₀ →
      ∀ t, x t = expm A (t - t₀) *ᵥ x₀ :=
  LinearSystems.zero_input_t0 A t₀ x₀

/-- `l07:def:stm` The state transition matrix of `ẋ = Ax` is `Φ(t, t₀) = e^{A(t-t₀)}`,
`t, t₀ ∈ ℝ`, so that the solution from `x(t₀)` is `x(t) = Φ(t, t₀)x(t₀)`. -/
theorem stm_spec (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ t t₀ : ℝ, stmLTI A t t₀ = expm A (t - t₀)) ∧
    ∀ x : ℝ → Fin n → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      ∀ t t₀ : ℝ, x t = stmLTI A t t₀ *ᵥ x t₀ :=
  LinearSystems.stm_spec A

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
    (stmLTI A t s).det = Real.exp ((t - s) * A.trace) :=
  LinearSystems.stm_props A t s r

/-- `l07:ex:backward` `A = [-3 1; 0 -2]`, `x(1) = (1, 1)`: `x(t) = e^{A(t-1)}(1, 1)
= e^{-2(t-1)}(1, 1)` for all `t ∈ ℝ`, so `x(0) = e²(1, 1)`; `det Φ(t, 1) = e^{-5(t-1)}
= e^{(t-1) tr A}`, `tr A = -5`. -/
theorem backward_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 1 = ![1, 1] →
      (∀ t, x t = expm A (t - 1) *ᵥ ![1, 1] ∧
        expm A (t - 1) *ᵥ ![1, 1] = Real.exp (-2 * (t - 1)) • ![1, 1]) ∧
      x 0 = Real.exp 2 • ![1, 1]) ∧
    A.trace = -5 ∧
    ∀ t : ℝ, (stmLTI A t 1).det = Real.exp (-5 * (t - 1)) ∧
      Real.exp (-5 * (t - 1)) = Real.exp ((t - 1) * A.trace) := by
  intro A
  have hE : ∀ t, expm A t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
      0, Real.exp (-2 * t)] := ch07d_expm_zi2
  have htr : A.trace = -5 := by
    simp [A, Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨fun x hx h1 => ?_, htr, fun t => ⟨?_, ?_⟩⟩
  · have key : ∀ t, expm A (t - 1) *ᵥ ![1, 1] = Real.exp (-2 * (t - 1)) • ![1, 1] := by
      intro t
      rw [hE]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    have hx' : ∀ t, x t = expm A (t - 1) *ᵥ ![1, 1] := fun t => by
      rw [← h1]; exact ch07d_unique A x hx t 1
    refine ⟨fun t => ⟨hx' t, key t⟩, ?_⟩
    rw [hx', key]
    norm_num
  · rw [stmLTI, hE, det_fin_two_of, ← Real.exp_add]
    ring_nf
  · rw [htr]
    ring_nf

/-! ### 7.3 Phase portraits of planar systems -/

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
      Real.sin (β * t), Real.cos (β * t)] :=
  LinearSystems.real_jordan A α β hβ vr vi hv0 hv

/-- `l07:def:node` For `A ∈ ℝ^{2×2}` with real eigenvalues `λ₁ ≠ λ₂`, the origin is a stable
node if `λ₁, λ₂ < 0`, an unstable node if `λ₁, λ₂ > 0`, and a saddle if `λ₁ < 0 < λ₂`.
DECISION: "real eigenvalues `λ₁ ≠ λ₂`" is `χ_A = (X - λ₁)(X - λ₂)` over `ℝ`; the labels are
unordered, so the saddle condition reads `λ₁ < 0 < λ₂` or `λ₂ < 0 < λ₁`. -/
theorem node_spec (A : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (hne : l₁ ≠ l₂)
    (hA : A.charpoly = (Polynomial.X - Polynomial.C l₁) * (Polynomial.X - Polynomial.C l₂)) :
    (IsStableNode A ↔ l₁ < 0 ∧ l₂ < 0) ∧ (IsUnstableNode A ↔ 0 < l₁ ∧ 0 < l₂) ∧
    (IsSaddle A ↔ l₁ < 0 ∧ 0 < l₂ ∨ l₂ < 0 ∧ 0 < l₁) :=
  LinearSystems.node_spec A l₁ l₂ hne hA

/-- Helper (no book label, l07:ex:saddle): two solutions of `ẋ = Ax` with the same `x(0)`
coincide. -/
lemma ch07d_eq_of_sol (A : Matrix (Fin n) (Fin n) ℝ) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x (A *ᵥ x t) t) (hy : ∀ t, HasDerivAt y (A *ᵥ y t) t)
    (h0 : x 0 = y 0) (t : ℝ) : x t = y t := by
  rw [ch07d_unique0 A x hx, ch07d_unique0 A y hy, h0]

/-- `l07:ex:tanks` `ẋ₁ = -x₁`, `ẋ₂ = x₁ - 2x₂`, `A = [-1 0; 1 -2]`: eigenvalues `-1` (eigenvector
`(1, 1)`) and `-2` (eigenvector `(0, 1)`), a stable node; from `x₀ = (1, 0) = (1, 1) - (0, 1)`,
`x(t) = e^{-t}(1, 1) - e^{-2t}(0, 1) = (e^{-t}, e^{-t} - e^{-2t})`; the lower level rises, peaks
at `t = ln 2` with `x₂ = 1/4`, then drains; the trajectory leaves the `x₁`-axis and approaches
the origin tangent to the slow direction `(1, 1)`, the two levels becoming equal.
DECISION: "rises/drains" is strict monotonicity on `[0, ln 2]` / `[ln 2, ∞)`; "leaves the
`x₁`-axis" is `x₂(t) > 0` for `t > 0`; "tangent to `(1, 1)`" is `eᵗx(t) → (1, 1)`. -/
theorem tanks_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 1, -2]
    (∀ x₁ x₂ : ℝ → ℝ, ((∀ t, HasDerivAt x₁ (-x₁ t) t) ∧
        ∀ t, HasDerivAt x₂ (x₁ t - 2 * x₂ t) t) ↔
      ∀ t, HasDerivAt (fun s => ![x₁ s, x₂ s]) (A *ᵥ ![x₁ t, x₂ t]) t) ∧
    spectrum ℂ (toℂ A) = {-1, -2} ∧ A *ᵥ ![1, 1] = (-1 : ℝ) • ![1, 1] ∧
    A *ᵥ ![0, 1] = (-2 : ℝ) • ![0, 1] ∧ IsStableNode A ∧
    (![1, 0] : Fin 2 → ℝ) = ![1, 1] - ![0, 1] ∧
    ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = ![1, 0] →
      (∀ t, x t = Real.exp (-t) • ![1, 1] - Real.exp (-2 * t) • ![0, 1] ∧
        x t = ![Real.exp (-t), Real.exp (-t) - Real.exp (-2 * t)]) ∧
      StrictMonoOn (fun t => x t 1) (Set.Icc 0 (Real.log 2)) ∧
      StrictAntiOn (fun t => x t 1) (Set.Ici (Real.log 2)) ∧ x (Real.log 2) 1 = 1 / 4 ∧
      (∀ t, 0 < t → 0 < x t 1) ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp t • x t) atTop (𝓝 ![1, 1]) := by
  intro A
  refine ⟨fun x₁ x₂ => ?_, ?_, ?_, ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have hv : ∀ t, A *ᵥ ![x₁ t, x₂ t] = ![-x₁ t, x₁ t - 2 * x₂ t] := fun t => by
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; ring
    simp only [hv, ch07d_vec2_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h t => ⟨h.1 t, h.2 t⟩, fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩
  · exact ch07d_spectrum2 A (-1) (-2) (by norm_num [A]) (by norm_num [A])
  · ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨-1, -2, by norm_num, ?_, by norm_num, by norm_num⟩
    rw [ch07d_charpoly2 A (-3) 2 (by simp [A]; norm_num) (by simp [A])]
    simp only [map_neg, Polynomial.C_ofNat, map_one]
    ring
  · ext i; fin_cases i <;> simp
  -- the solution
  have hy : ∀ t, HasDerivAt (fun s => ![Real.exp (-s), Real.exp (-s) - Real.exp (-2 * s)])
      (A *ᵥ ![Real.exp (-t), Real.exp (-t) - Real.exp (-2 * t)]) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (ch07d_hasDerivAt_exp (-1) t)
    refine (ch07d_vec2 h1 (h1.sub (ch07d_hasDerivAt_exp (-2) t))).congr_deriv ?_
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hxt : ∀ t, x t = ![Real.exp (-t), Real.exp (-t) - Real.exp (-2 * t)] := fun t =>
    ch07d_eq_of_sol A hx hy (by rw [h0]; ext i; fin_cases i <;> simp) t
  have hx1 : ∀ t, x t 1 = Real.exp (-t) - Real.exp (-t) ^ 2 := fun t => by
    rw [hxt, ← ch07d_exp_two]; rfl
  have hl2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hmono : ∀ s t, s < t → Real.exp (-t) < Real.exp (-s) := fun s t h =>
    Real.exp_lt_exp.2 (by linarith)
  refine ⟨fun t => ⟨?_, hxt t⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxt]; ext i; fin_cases i <;> simp
  · intro s hs t ht hst
    simp only [hx1]
    have h1 := hmono s t hst
    have h2 : 1 / 2 ≤ Real.exp (-t) := by
      rw [← hl2]; exact Real.exp_le_exp.2 (by linarith [ht.2])
    nlinarith
  · intro s hs t ht hst
    simp only [hx1]
    have h1 := hmono s t hst
    have h2 : Real.exp (-s) ≤ 1 / 2 := by
      rw [← hl2]; exact Real.exp_le_exp.2 (by linarith [Set.mem_Ici.1 hs])
    nlinarith [Real.exp_pos (-t)]
  · rw [hx1, hl2]; norm_num
  · intro t ht
    rw [hx1]
    have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith [Real.exp_pos (-t)]
  · have e : x = fun t => ![Real.exp (-1 * t), Real.exp (-1 * t) - Real.exp (-2 * t)] := by
      funext t; rw [hxt]; simp
    rw [e, show (0 : Fin 2 → ℝ) = ![0, 0 - 0] by ext i; fin_cases i <;> simp]
    exact ch07d_tendsto_vec2 (ch07d_tendsto_exp (by norm_num))
      ((ch07d_tendsto_exp (by norm_num)).sub (ch07d_tendsto_exp (by norm_num)))
  · have e : (fun t => Real.exp t • x t) = fun t => ![1, 1 - Real.exp (-1 * t)] := by
      funext t
      rw [hxt]
      ext i; fin_cases i
      · simp [← Real.exp_add]
      · change Real.exp t * (Real.exp (-t) - Real.exp (-2 * t)) = 1 - Real.exp (-1 * t)
        rw [mul_sub, ← Real.exp_add, ← Real.exp_add, show t + -t = 0 by ring,
          show t + -2 * t = -1 * t by ring, Real.exp_zero]
    rw [e]
    have := (ch07d_tendsto_exp (k := -1) (by norm_num)).const_sub (1 : ℝ)
    simpa using ch07d_tendsto_vec2 tendsto_const_nhds this

/-- Helper (no book label, l07:ex:saddle): `e^{Dt}` for `D = diag(a, b)`. -/
lemma ch07d_expm_diag2 (a b t : ℝ) :
    expm !![a, 0; 0, b] t = !![Real.exp (a * t), 0; 0, Real.exp (b * t)] := by
  refine ch07d_expm2 _ (fun s => Real.exp (a * s)) (fun _ => 0) (fun _ => 0)
    (fun s => Real.exp (b * s)) (fun t => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    ?_ ?_ ?_ ?_ t
  · exact (ch07d_hasDerivAt_exp a t).congr_deriv (by simp)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp)
  · exact (ch07d_hasDerivAt_exp b t).congr_deriv (by simp)
  all_goals simp

/-- Helper (no book label, l07:ex:saddle): `c e^{kt} → ∞` in absolute value for `k > 0`,
`c ≠ 0`. -/
lemma ch07d_tendsto_abs_exp {k c : ℝ} (hk : 0 < k) (hc : c ≠ 0) :
    Tendsto (fun t => |Real.exp (k * t) * c|) atTop atTop := by
  have h := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)).atTop_mul_const
    (abs_pos.2 hc)
  refine h.congr fun t => ?_
  simp [abs_mul, abs_of_pos (Real.exp_pos _)]

/-- `l07:ex:saddle` `A = [1 2; 2 1]`: `χ_A = (λ-1)² - 4 = (λ-3)(λ+1)`, eigenvalues `3` (`v₁ =
(1, 1)`) and `-1` (`v₂ = (1, -1)`); in modal coordinates `z = M⁻¹x`, `M = [1 1; 1 -1]`,
`ż = diag(3, -1)z`, `z₁(t) = e^{3t}z₁(0)`, `z₂(t) = e^{-t}z₂(0)`, and `z₁z₂³` is constant; a
trajectory with `z₁(0) = 0` converges to the origin, every other one leaves along the
`z₁`-axis; `x = z₁v₁ + z₂v₂`; the line of `v₂` is the stable direction, that of `v₁` the
unstable one.
DECISION: "leaves along the `z₁`-axis" is `|z₁(t)| → ∞` and `z₂(t)/z₁(t) → 0`; "stable
direction" is: `x(t) → 0` iff `x(0) ∈ span v₂`; "unstable direction" is: `span v₁` is invariant
and nonzero states on it escape (`x ⬝ x → ∞`). -/
theorem saddle_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
    A.charpoly = (Polynomial.X - Polynomial.C 1) ^ 2 - Polynomial.C 4 ∧
    A.charpoly = (Polynomial.X - Polynomial.C 3) * (Polynomial.X + Polynomial.C 1) ∧
    spectrum ℂ (toℂ A) = {3, -1} ∧
    A *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧ A *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] ∧
    M⁻¹ * A * M = !![3, 0; 0, -1] ∧ IsSaddle A ∧
    ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      let z : ℝ → Fin 2 → ℝ := fun t => M⁻¹ *ᵥ x t
      (∀ t, HasDerivAt z (!![3, 0; 0, -1] *ᵥ z t) t) ∧
      (∀ t, z t 0 = Real.exp (3 * t) * z 0 0 ∧ z t 1 = Real.exp (-t) * z 0 1) ∧
      (∀ t, z t 0 * z t 1 ^ 3 = z 0 0 * z 0 1 ^ 3) ∧
      (z 0 0 = 0 → Tendsto x atTop (𝓝 0)) ∧
      (z 0 0 ≠ 0 → Tendsto (fun t => |z t 0|) atTop atTop ∧
        Tendsto (fun t => z t 1 / z t 0) atTop (𝓝 0)) ∧
      (∀ t, x t = z t 0 • ![1, 1] + z t 1 • ![1, -1]) ∧
      (Tendsto x atTop (𝓝 0) ↔ x 0 ∈ Submodule.span ℝ {![1, -1]}) ∧
      (x 0 ∈ Submodule.span ℝ {![1, 1]} → (∀ t, x t ∈ Submodule.span ℝ {![1, 1]}) ∧
        (x 0 ≠ 0 → Tendsto (fun t => x t ⬝ᵥ x t) atTop atTop)) := by
  intro A M
  have hMinv : M⁻¹ = !![1 / 2, 1 / 2; 1 / 2, -(1 / 2)] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hcp : A.charpoly = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X +
      Polynomial.C (-3) := ch07d_charpoly2 A 2 (-3) (by norm_num [A]) (by norm_num [A])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [hcp]; simp only [map_neg, Polynomial.C_ofNat, map_one]; ring
  · rw [hcp]; simp only [map_neg, Polynomial.C_ofNat, map_one]; ring
  · exact ch07d_spectrum2 A 3 (-1) (by norm_num [A]) (by norm_num [A])
  · ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hMinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, M, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨-1, 3, by norm_num, ?_, by norm_num, by norm_num⟩
    rw [hcp]; simp only [map_neg, Polynomial.C_ofNat, map_one]; ring
  intro z
  have hzx : ∀ t, z t = ![(x t 0 + x t 1) / 2, (x t 0 - x t 1) / 2] := fun t => by
    simp only [z, hMinv]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hzd : ∀ t, HasDerivAt z (!![3, 0; 0, -1] *ᵥ z t) t := fun t => by
    refine (hasDerivAt_const_mulVec M⁻¹ (hx t)).congr_deriv ?_
    rw [hzx, hMinv]
    ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hzt : ∀ t, z t = ![Real.exp (3 * t) * z 0 0, Real.exp (-t) * z 0 1] := fun t => by
    rw [ch07d_unique0 _ z hzd t, ch07d_expm_diag2]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hz0 : ∀ t, z t 0 = Real.exp (3 * t) * z 0 0 := fun t => by rw [hzt]; rfl
  have hz1 : ∀ t, z t 1 = Real.exp (-t) * z 0 1 := fun t => by rw [hzt]; rfl
  have hxz : ∀ t, x t = z t 0 • ![1, 1] + z t 1 • ![1, -1] := fun t => by
    rw [hzx]
    ext i; fin_cases i <;> simp <;> ring
  have hdec : z 0 0 = 0 → Tendsto x atTop (𝓝 0) := by
    intro h
    have e : x = fun t => (Real.exp (-1 * t) * z 0 1) • (![1, -1] : Fin 2 → ℝ) := by
      funext t; rw [hxz, hz0, hz1, h]; simp
    rw [e]
    have := ((ch07d_tendsto_exp (k := -1) (by norm_num)).mul_const (z 0 1)).smul_const
      (![1, -1] : Fin 2 → ℝ)
    simpa using this
  have hesc : z 0 0 ≠ 0 → Tendsto (fun t => |z t 0|) atTop atTop := fun h => by
    exact (ch07d_tendsto_abs_exp (k := 3) (by norm_num) h).congr fun t => by rw [hz0 t]
  refine ⟨hzd, fun t => ⟨hz0 t, hz1 t⟩, fun t => ?_, hdec, fun h => ⟨hesc h, ?_⟩, hxz, ?_, ?_⟩
  · rw [hz0, hz1, mul_pow, ← Real.exp_nat_mul]
    have : Real.exp (3 * t) * Real.exp (↑3 * -t) = 1 := by
      rw [← Real.exp_add]; norm_num
    linear_combination (z 0 0 * z 0 1 ^ 3) * this
  · have e : (fun t => z t 1 / z t 0) = fun t => Real.exp (-4 * t) * (z 0 1 / z 0 0) := by
      funext t
      rw [hz0, hz1]
      have : Real.exp (-t) = Real.exp (-4 * t) * Real.exp (3 * t) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      field_simp
    rw [e]
    simpa using (ch07d_tendsto_exp (k := -4) (by norm_num)).mul_const (z 0 1 / z 0 0)
  · constructor
    · intro hlim
      by_cases h : z 0 0 = 0
      · refine Submodule.mem_span_singleton.2 ⟨z 0 1, ?_⟩
        rw [hxz 0, h, zero_smul, zero_add]
      · exfalso
        have h1 : Tendsto (fun t => |z t 0|) atTop (𝓝 0) := by
          have : Tendsto (fun t => |(x t 0 + x t 1) / 2|) atTop (𝓝 (|(0 + 0) / 2|)) := by
            have h0 := (continuous_apply 0).continuousAt.tendsto.comp hlim
            have h1 := (continuous_apply 1).continuousAt.tendsto.comp hlim
            exact ((h0.add h1).div_const 2).abs
          simp only [add_zero, zero_div, abs_zero] at this
          refine this.congr fun t => ?_
          rw [hzx]; rfl
        exact not_tendsto_nhds_of_tendsto_atTop (hesc h) 0 h1
    · intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
      refine hdec ?_
      rw [hzx, ← hc]
      simp
  · intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have hz01 : z 0 1 = 0 := by rw [hzx, ← hc]; simp
    have hxt : ∀ t, x t = (Real.exp (3 * t) * z 0 0) • ![1, 1] := fun t => by
      rw [hxz, hz0, hz1, hz01]; simp
    refine ⟨fun t => Submodule.mem_span_singleton.2 ⟨_, (hxt t).symm⟩, fun hne => ?_⟩
    have hz00 : z 0 0 ≠ 0 := by
      intro h
      apply hne
      rw [hxt 0, h]
      simp
    have e : (fun t => x t ⬝ᵥ x t) = fun t => 2 * |Real.exp (3 * t) * z 0 0| ^ 2 := by
      funext t
      rw [hxt, sq_abs]
      simp [dotProduct, Fin.sum_univ_two]
      ring
    rw [e]
    exact Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop (by norm_num)).comp (ch07d_tendsto_abs_exp (by norm_num) hz00))

/-- `l07:ex:saddle` (part: every saddle) For every saddle, exactly one line of initial states
leads to the origin, and every initial state off that line (however close to it) produces a
trajectory that escapes to infinity.
DECISION: "a line" is a one-dimensional subspace; "escapes to infinity" is `x ⬝ x → ∞`. -/
theorem saddle_general (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsSaddle A) :
    ∃! L : Submodule ℝ (Fin 2 → ℝ), Module.finrank ℝ L = 1 ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
        (x 0 ∈ L → Tendsto x atTop (𝓝 0)) ∧
        (x 0 ∉ L → Tendsto (fun t => x t ⬝ᵥ x t) atTop atTop) :=
  LinearSystems.saddle_general A hA

/-- Helper (no book label, l07:ex:pendulum): the characteristic polynomial of a real `2 × 2`
matrix with prescribed real roots. -/
lemma ch07d_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (hs : A 0 0 + A 1 1 = a + b)
    (hq : A 0 0 * A 1 1 - A 0 1 * A 1 0 = a * b) :
    A.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [ch07d_charpoly2 A _ _ hs hq, map_add, map_mul]
  ring

/-- Helper (no book label, l07:ex:pendulum): the characteristic polynomial of `toℂ A` for a real
`2 × 2` matrix with prescribed complex roots. -/
lemma ch07d_charpolyC_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℂ)
    (hs : ((A 0 0 + A 1 1 : ℝ) : ℂ) = a + b)
    (hq : ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℝ) : ℂ) = a * b) :
    (toℂ A).charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  have e : ∀ i j, toℂ A i j = (A i j : ℂ) := fun _ _ => rfl
  simp only [e]
  push_cast at hs hq
  rw [hs, hq, map_add, map_mul]
  ring

/-- Helper (no book label, l07:ex:pendulum): `|eᵗp + e^{-t}q| → ∞` for `p ≠ 0`. -/
lemma ch07d_escape {p q : ℝ} (hp : p ≠ 0) :
    Tendsto (fun t => |Real.exp t * p + Real.exp (-t) * q|) atTop atTop := by
  have h1 : Tendsto (fun t => Real.exp t * |p| - |q|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.atTop_mul_const (abs_pos.2 hp))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : |Real.exp (-t) * q| ≤ |q| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) he
  have h3 : |Real.exp t * p| = Real.exp t * |p| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have := abs_sub_abs_le_abs_sub (Real.exp t * p) (-(Real.exp (-t) * q))
  rw [abs_neg, sub_neg_eq_add] at this
  linarith

/-- Helper (no book label, l07:ex:pendulum): the Jacobian of the pendulum vector field. -/
lemma ch07d_jac_pendulum (xbar : Fin 2 → ℝ) :
    jacX (fun (x : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => ![x 1, -Real.sin (x 0)]) xbar 0 =
      !![0, 1; -Real.cos (xbar 0), 0] := by
  have hd : DifferentiableAt ℝ (fun x : Fin 2 → ℝ => ![x 1, -Real.sin (x 0)]) xbar := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · simpa using (differentiable_apply (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    · change DifferentiableAt ℝ (fun x : Fin 2 → ℝ => -Real.sin (x 0)) xbar
      fun_prop
  ext i j
  simp only [jacX, Matrix.of_apply]
  rw [fderiv_pi_single_apply_eq_deriv_update _ xbar hd i j]
  fin_cases i <;> fin_cases j
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]
  · simp [Function.update]

/-- `l07:ex:pendulum` `θ̈ = -sin θ` (`g/ℓ = 1`), `x = (θ, θ̇)`: linearized at the hanging
equilibrium `0` it is `ẋ = [0 1; -1 0]x`, a center; at the upright equilibrium `(π, 0)`, with
`θ = π + φ` and `sin(π + φ) = -sin φ`, it is `ẋ = [0 1; 1 0]x`, `χ_A = λ² - 1`, eigenvalues `±1`,
a saddle with stable direction `(1, -1)` (eigenvalue `-1`) and unstable direction `(1, 1)`; only
initial states with `φ̇ = -φ` return to the equilibrium; every other one falls over; for
instance `(ε, 0)`, `ε ≠ 0`, has the component `(ε/2)(1, 1)` along the unstable direction and
`φ(t) ≈ (ε/2)eᵗ`.
DECISION: the nonlinear model has no input (`Fin 0`); "linearized model" is the approved
`jacX` at the equilibrium (in the shifted coordinates `φ` the Jacobian is the same);
"returns to the equilibrium" is `x(t) → 0`; "falls over" is `|φ(t)| → ∞` in the linear model;
"`φ(t) ≈ (ε/2)eᵗ`" is `φ(t) - (ε/2)eᵗ → 0`. -/
theorem pendulum_example :
    let f : (Fin 2 → ℝ) → (Fin 0 → ℝ) → Fin 2 → ℝ := fun x _ => ![x 1, -Real.sin (x 0)]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    IsEquilibrium f 0 0 ∧ jacX f 0 0 = !![0, 1; -1, 0] ∧ IsCenter !![0, 1; -1, 0] ∧
    IsEquilibrium f ![Real.pi, 0] 0 ∧ (∀ φ : ℝ, Real.sin (Real.pi + φ) = -Real.sin φ) ∧
    jacX f ![Real.pi, 0] 0 = A ∧
    A.charpoly = Polynomial.X ^ 2 - 1 ∧ spectrum ℂ (toℂ A) = {1, -1} ∧ IsSaddle A ∧
    A *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] ∧ A *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] ∧
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      (Tendsto x atTop (𝓝 0) ↔ x 0 1 = -x 0 0) ∧
      (x 0 1 ≠ -x 0 0 → Tendsto (fun t => |x t 0|) atTop atTop)) ∧
    ∀ ε : ℝ, ε ≠ 0 → ![ε, 0] = (ε / 2) • ![1, 1] + (ε / 2) • ![1, -1] ∧
      ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → x 0 = ![ε, 0] →
        Tendsto (fun t => x t 0 - ε / 2 * Real.exp t) atTop (𝓝 0) ∧
        Tendsto (fun t => |x t 0|) atTop atTop := by
  intro f A
  -- the solutions of the linearized upright model
  have hsol : ∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) → ∀ t,
      x t = ![Real.exp t * ((x 0 0 + x 0 1) / 2) + Real.exp (-t) * ((x 0 0 - x 0 1) / 2),
        Real.exp t * ((x 0 0 + x 0 1) / 2) - Real.exp (-t) * ((x 0 0 - x 0 1) / 2)] := by
    intro x hx t
    refine ch07d_eq_of_sol (y := fun s =>
      ![Real.exp s * ((x 0 0 + x 0 1) / 2) + Real.exp (-s) * ((x 0 0 - x 0 1) / 2),
        Real.exp s * ((x 0 0 + x 0 1) / 2) - Real.exp (-s) * ((x 0 0 - x 0 1) / 2)])
      A hx (fun t => ?_) ?_ t
    · have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
      have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (ch07d_hasDerivAt_exp (-1) t)
      refine (ch07d_vec2 ((h1.mul_const _).add (h2.mul_const _))
        ((h1.mul_const _).sub (h2.mul_const _))).congr_deriv ?_
      ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · ext i; fin_cases i <;> simp <;> ring
  refine ⟨?_, ?_, ?_, ?_, fun φ => by rw [add_comm, Real.sin_add_pi], ?_, ?_, ?_, ?_, ?_, ?_,
    fun x hx => ?_, fun ε hε => ⟨?_, fun x hx h0 => ?_⟩⟩
  · ext i; fin_cases i <;> simp [f]
  · rw [ch07d_jac_pendulum]; simp
  · refine ⟨0, 1, one_ne_zero, ch07d_charpolyC_eq _ _ _ ?_ ?_, rfl⟩
    · simp
    · push_cast; ring_nf; simp
  · ext i; fin_cases i <;> simp [f]
  · rw [ch07d_jac_pendulum]; simp [A]
  · rw [ch07d_charpoly2 A 0 (-1) (by simp [A]) (by simp [A])]
    simp [sub_eq_add_neg]
  · exact ch07d_spectrum2 A 1 (-1) (by simp [A]) (by simp [A])
  · exact ⟨-1, 1, by norm_num, ch07d_charpoly_eq A _ _ (by simp [A]) (by simp [A]),
      by norm_num, by norm_num⟩
  · ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
  · have hesc : x 0 1 ≠ -x 0 0 → Tendsto (fun t => |x t 0|) atTop atTop := by
      intro h
      have hp : (x 0 0 + x 0 1) / 2 ≠ 0 := by
        intro h'; apply h; linarith
      refine (ch07d_escape (q := (x 0 0 - x 0 1) / 2) hp).congr fun t => ?_
      rw [hsol x hx t]; rfl
    refine ⟨⟨fun hlim => ?_, fun h => ?_⟩, hesc⟩
    · by_contra h
      have h0 := (continuous_apply 0).continuousAt.tendsto.comp hlim
      have h1 : Tendsto (fun t => |x t 0|) atTop (𝓝 0) := by
        simpa using h0.abs
      exact not_tendsto_nhds_of_tendsto_atTop (hesc h) 0 h1
    · have e : x = fun t => (Real.exp (-1 * t) * ((x 0 0 - x 0 1) / 2)) •
          (![1, -1] : Fin 2 → ℝ) := by
        funext t
        rw [hsol x hx t, h]
        ext i; fin_cases i <;> simp
      rw [e]
      simpa using ((ch07d_tendsto_exp (k := -1) (by norm_num)).mul_const
        ((x 0 0 - x 0 1) / 2)).smul_const (![1, -1] : Fin 2 → ℝ)
  · ext i; fin_cases i <;> simp
  · have h00 : x 0 0 = ε := by rw [h0]; rfl
    have h01 : x 0 1 = 0 := by rw [h0]; rfl
    have hx0 : ∀ t, x t 0 = Real.exp t * (ε / 2) + Real.exp (-t) * (ε / 2) := fun t => by
      rw [hsol x hx t, h00, h01]; simp
    refine ⟨?_, ?_⟩
    · have e : (fun t => x t 0 - ε / 2 * Real.exp t) =
          fun t => Real.exp (-1 * t) * (ε / 2) := by
        funext t; rw [hx0]; ring_nf
      rw [e]
      simpa using (ch07d_tendsto_exp (k := -1) (by norm_num)).mul_const (ε / 2)
    · exact (ch07d_escape (p := ε / 2) (q := ε / 2) (by positivity)).congr fun t => by rw [hx0]

/-- `l07:pro:polar` With `z₁ = r cos θ`, `z₂ = r sin θ`, `r = √(z₁² + z₂²)` and `θ` an angle of
`z` chosen to vary continuously along the trajectory: along every solution of `ż = J_r z`,
`z(0) ≠ 0`, `ṙ = αr` and `θ̇ = β`, hence `r(t) = e^{αt}r(0)` and `θ(t) = θ(0) + βt`.
DECISION: `J_r = [α -β; β α]` with `β ≠ 0` (the section's standing case, l07:lem:realjordan);
solutions on all of `ℝ`; "`θ = atan2(z₂, z₁)` up to a multiple of `2π`, varying continuously" is
any continuous `θ` with `z = r(cos θ, sin θ)` (equivalent, as `r > 0`); the existence of such
a `θ`, presupposed by the book, is stated. -/
theorem polar (α β : ℝ) (hβ : β ≠ 0) (z : ℝ → Fin 2 → ℝ)
    (hz : ∀ t, HasDerivAt z (!![α, -β; β, α] *ᵥ z t) t) (h0 : z 0 ≠ 0) :
    let r : ℝ → ℝ := fun t => Real.sqrt (z t 0 ^ 2 + z t 1 ^ 2)
    (∀ t, HasDerivAt r (α * r t) t) ∧ (∀ t, r t = Real.exp (α * t) * r 0) ∧
    (∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) ∧
    ∀ θ : ℝ → ℝ, Continuous θ →
      (∀ t, z t 0 = r t * Real.cos (θ t) ∧ z t 1 = r t * Real.sin (θ t)) →
      (∀ t, HasDerivAt θ β t) ∧ ∀ t, θ t = θ 0 + β * t :=
  LinearSystems.polar α β hβ z hz h0

/-- `l07:def:focus` For `A ∈ ℝ^{2×2}` with eigenvalues `α ± iβ`, `β ≠ 0`, the origin is a stable
focus if `α < 0`, an unstable focus if `α > 0`, and a center if `α = 0`.
DECISION: "eigenvalues `α ± iβ`" is `χ_{toℂ A} = (X - (α + iβ))(X - (α - iβ))`. -/
theorem focus_spec (A : Matrix (Fin 2) (Fin 2) ℝ) (α β : ℝ) (hβ : β ≠ 0)
    (hA : (toℂ A).charpoly = (Polynomial.X - Polynomial.C ((α : ℂ) + β * Complex.I)) *
      (Polynomial.X - Polynomial.C ((α : ℂ) - β * Complex.I))) :
    (IsStableFocus A ↔ α < 0) ∧ (IsUnstableFocus A ↔ 0 < α) ∧ (IsCenter A ↔ α = 0) :=
  LinearSystems.focus_spec A α β hβ hA

/-- Helper (no book label, l07:ex:focus): `e^{J_r t}` for `J_r = [α -β; β α]`. -/
lemma ch07d_expm_rot (α β t : ℝ) :
    expm !![α, -β; β, α] t = Real.exp (α * t) • !![Real.cos (β * t), -Real.sin (β * t);
      Real.sin (β * t), Real.cos (β * t)] := by
  rw [ch07d_expm2 _ (fun s => Real.exp (α * s) * Real.cos (β * s))
    (fun s => -(Real.exp (α * s) * Real.sin (β * s)))
    (fun s => Real.exp (α * s) * Real.sin (β * s))
    (fun s => Real.exp (α * s) * Real.cos (β * s)) (fun t => ?_) (fun t => ?_) (fun t => ?_)
    (fun t => ?_) (by simp) (by simp) (by simp) (by simp) t]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · exact ((ch07d_hasDerivAt_exp α t).mul (ch07d_hasDerivAt_cos β t)).congr_deriv
      (by simp; ring)
  · exact ((ch07d_hasDerivAt_exp α t).mul (ch07d_hasDerivAt_sin β t)).congr_deriv
      (by simp; ring)
  · exact ((ch07d_hasDerivAt_exp α t).mul (ch07d_hasDerivAt_sin β t)).neg.congr_deriv
      (by simp; ring)
  · exact ((ch07d_hasDerivAt_exp α t).mul (ch07d_hasDerivAt_cos β t)).congr_deriv
      (by simp; ring)

/-- Helper (no book label, l07:ex:focus): `|cos t + sin t| ≤ √2`. -/
lemma ch07d_abs_cos_add_sin (t : ℝ) : |Real.cos t + Real.sin t| ≤ Real.sqrt 2 := by
  apply Real.abs_le_sqrt
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t - Real.sin t)]

/-- `l07:ex:focus` `A = [0 1; -2 -2]`, the damped oscillator `q̈ + 2q̇ + 2q = 0`, `x = (q, q̇)`:
`χ_A = λ² + 2λ + 2`, roots `-1 ± i` (`α = -1`, `β = 1`); the first row of `A - (-1+i)I` is
`(1 - i, 1)`, `v = (1, -1 + i)` is an eigenvector for `-1 + i`, `v_r = (1, -1)`, `v_i = (0, 1)`;
`M = [0 1; 1 -1]`, `M⁻¹AM = [-1 -1; 1 -1] = J_r`, `M⁻¹ = [1 1; 1 0]`;
`e^{At} = Me^{J_rt}M⁻¹ = e^{-t}[cos t + sin t, sin t; -2 sin t, cos t - sin t]`, `I` at `t = 0`,
determinant `e^{-2t}(cos²t + sin²t) = e^{-2t} = e^{t tr A}`; from `(1, 0)`,
`x(t) = e^{-t}(cos t + sin t, -2 sin t)`, the position oscillating with period `2π` inside the
envelope `±√2 e^{-t}`; a stable focus.
DECISION: "oscillates with period `2π` inside the envelope" is `q(t + 2π) = e^{-2π}q(t)` and
`|q(t)| ≤ √2 e^{-t}`, and "oscillates" is (as in `l07:ex:msd`): `q` takes both signs at
arbitrarily large times; the oscillator equation as in `l07:ex:msd`. -/
theorem focus_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, -1]
    let Jr : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, -1]
    let v : Fin 2 → ℂ := ![1, -1 + Complex.I]
    let q : ℝ → ℝ := fun t => (expm A t *ᵥ ![1, 0]) 0
    (∀ y : ℝ → ℝ, ((∀ t, HasDerivAt y (deriv y t) t) ∧
        ∀ t, ∃ a, HasDerivAt (deriv y) a t ∧ a + 2 * deriv y t + 2 * y t = 0) ↔
      ∀ t, HasDerivAt (fun s => ![y s, deriv y s]) (A *ᵥ ![y t, deriv y t]) t) ∧
    A.charpoly = Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2 ∧
    spectrum ℂ (toℂ A) = {-1 + Complex.I, -1 - Complex.I} ∧
    (toℂ A - (-1 + Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 = ![1 - Complex.I, 1] ∧
    toℂ A *ᵥ v = (-1 + Complex.I) • v ∧
    v = (fun j => ((![1, -1] : Fin 2 → ℝ) j : ℂ) + ((![0, 1] : Fin 2 → ℝ) j : ℂ) * Complex.I) ∧
    M⁻¹ * A * M = Jr ∧ M⁻¹ = !![1, 1; 1, 0] ∧
    (∀ t : ℝ, expm A t = M * expm Jr t * M⁻¹ ∧
      expm A t = Real.exp (-t) • !![Real.cos t + Real.sin t, Real.sin t;
        -2 * Real.sin t, Real.cos t - Real.sin t] ∧
      (expm A t).det = Real.exp (-2 * t) * (Real.cos t ^ 2 + Real.sin t ^ 2) ∧
      Real.exp (-2 * t) * (Real.cos t ^ 2 + Real.sin t ^ 2) = Real.exp (-2 * t) ∧
      Real.exp (-2 * t) = Real.exp (t * A.trace)) ∧
    expm A 0 = 1 ∧
    (∀ t : ℝ, expm A t *ᵥ ![1, 0] =
      Real.exp (-t) • ![Real.cos t + Real.sin t, -2 * Real.sin t]) ∧
    (∀ t : ℝ, q (t + 2 * Real.pi) = Real.exp (-2 * Real.pi) * q t ∧
      |q t| ≤ Real.sqrt 2 * Real.exp (-t)) ∧
    (∀ T, ∃ t, T < t ∧ q t < 0) ∧ (∀ T, ∃ t, T < t ∧ 0 < q t) ∧
    IsStableFocus A := by
  intro A M Jr v q
  have hMinv : M⁻¹ = !![1, 1; 1, 0] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hE : ∀ t, expm A t = Real.exp (-t) • !![Real.cos t + Real.sin t, Real.sin t;
      -2 * Real.sin t, Real.cos t - Real.sin t] := by
    intro t
    have h1 : ∀ t, HasDerivAt (fun s => Real.exp (-1 * s)) (-1 * Real.exp (-1 * t)) t :=
      ch07d_hasDerivAt_exp (-1)
    rw [ch07d_expm2 A (fun s => Real.exp (-1 * s) * (Real.cos s + Real.sin s))
      (fun s => Real.exp (-1 * s) * Real.sin s) (fun s => -2 * (Real.exp (-1 * s) * Real.sin s))
      (fun s => Real.exp (-1 * s) * (Real.cos s - Real.sin s)) (fun t => ?_) (fun t => ?_)
      (fun t => ?_) (fun t => ?_) (by simp) (by simp) (by simp) (by simp) t]
    · ext i j; fin_cases i <;> fin_cases j <;> simp
      ring
    · exact ((h1 t).mul ((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t))).congr_deriv
        (by simp [A]; ring)
    · exact (((h1 t).mul (Real.hasDerivAt_sin t)).const_mul (-2)).congr_deriv
        (by simp [A]; ring)
    · exact ((h1 t).mul (Real.hasDerivAt_sin t)).congr_deriv (by simp [A]; ring)
    · exact ((h1 t).mul ((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t))).congr_deriv
        (by simp [A]; ring)
  have hq : ∀ t, q t = Real.exp (-t) * (Real.cos t + Real.sin t) := fun t => by
    simp [q, hE, mulVec, dotProduct, Fin.sum_univ_two]
  have hqf : q = fun t => Real.exp (-t) * (Real.cos t + Real.sin t) := funext hq
  have htr : A.trace = -2 := by simp [A, Matrix.trace, Fin.sum_univ_two]
  refine ⟨fun y => ch07d_second_order _ _ _ y fun t a => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hMinv,
    fun t => ⟨?_, hE t, ?_, ?_, ?_⟩, expm_zero A, fun t => ?_, fun t => ⟨?_, ?_⟩,
    by rw [hqf]; exact ch07d_osc_damped.1, by rw [hqf]; exact ch07d_osc_damped.2, ?_⟩
  · constructor <;> intro h <;> linarith
  · rw [ch07d_charpoly2 A (-2) 2 (by norm_num [A]) (by norm_num [A]), map_neg]
    ring
  · refine ch07d_spectrum2 A _ _ ?_ ?_
    · simp [A]; ring
    · simp [A, Complex.ext_iff]; norm_num
  · ext j; fin_cases j <;> simp [A, toℂ]
    ring
  · ext j; fin_cases j <;> simp [A, v, toℂ, mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf; rw [Complex.I_sq]; ring
  · ext j; fin_cases j <;> simp [v]
  · rw [hMinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, M, Jr, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hE, ch07d_expm_rot (-1) 1 t, hMinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [hE, Matrix.det_smul, det_fin_two_of, Fintype.card_fin, ← Real.exp_nat_mul]
    ring_nf
  · rw [Real.cos_sq_add_sin_sq, mul_one]
  · rw [htr]; ring_nf
  · rw [hE]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hq, hq, Real.cos_add_two_pi, Real.sin_add_two_pi, ← mul_assoc, ← Real.exp_add]
    ring_nf
  · rw [hq, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (ch07d_abs_cos_add_sin t) (Real.exp_pos _).le
  · refine ⟨-1, 1, one_ne_zero, ch07d_charpolyC_eq _ _ _ ?_ ?_, by norm_num⟩
    · simp [A]; ring
    · simp [A, Complex.ext_iff]; norm_num

/-- `l07:pro:tracedet` For `A ∈ ℝ^{2×2}`, `τ = tr A`, `δ = det A`: (i) `δ < 0`: a saddle;
(ii) `δ > 0`, `τ² > 4δ`: a node, stable if `τ < 0`, unstable if `τ > 0`; (iii) `δ > 0`,
`τ² < 4δ`: a focus, stable if `τ < 0`, unstable if `τ > 0`, a center if `τ = 0`; (iv) `δ > 0`,
`τ² = 4δ`: the eigenvalue `τ/2` is repeated, a star node if `A = (τ/2)I` and a degenerate node
otherwise; (v) `δ = 0`: `0` is an eigenvalue and every point of its eigenspace is an
equilibrium.
DECISION: star node and degenerate node are defined in prose (§7.3, repeated eigenvalues): a
repeated real eigenvalue with `A` diagonalizable (then `A = λI`), resp. not diagonalizable;
(iv) is stated as `χ_A = (X - τ/2)²` and `A` diagonalizable iff `A = (τ/2)I`. (v): the
equilibrium is the approved `IsEquilibrium` of `ẋ = Ax`
(no input, `Fin 0`). -/
theorem trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.det < 0 → IsSaddle A) ∧
    (0 < A.det → 4 * A.det < A.trace ^ 2 →
      (IsStableNode A ∨ IsUnstableNode A) ∧ (A.trace < 0 → IsStableNode A) ∧
      (0 < A.trace → IsUnstableNode A)) ∧
    (0 < A.det → A.trace ^ 2 < 4 * A.det →
      (IsStableFocus A ∨ IsUnstableFocus A ∨ IsCenter A) ∧ (A.trace < 0 → IsStableFocus A) ∧
      (0 < A.trace → IsUnstableFocus A) ∧ (A.trace = 0 → IsCenter A)) ∧
    (0 < A.det → A.trace ^ 2 = 4 * A.det →
      A.charpoly = (Polynomial.X - Polynomial.C (A.trace / 2)) ^ 2 ∧
      (IsDiagonalizable A ↔ A = (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (A.det = 0 → (0 : ℂ) ∈ spectrum ℂ (toℂ A) ∧
      ∀ x : Fin 2 → ℝ, A *ᵥ x = 0 →
        IsEquilibrium (fun (z : Fin 2 → ℝ) (_ : Fin 0 → ℝ) => A *ᵥ z) x 0) :=
  LinearSystems.trace_det A

/-! ### 7.4 The response to inputs -/

/-- `l07:thm:forced` Let `u : [0, ∞) → ℝᵐ` be piecewise continuous. `ẋ = Ax + Bu`, `x(0) = x₀`
has exactly one continuous solution on `[0, ∞)`, differentiable wherever `u` is continuous,
namely `x(t) = e^{At}x₀ + ∫₀ᵗ e^{A(t-τ)}Bu(τ) dτ`.
DECISION: solutions are `IsCTSolutionOn A B 0 u x` (continuous on `[0, ∞)`, derivative
`Ax + Bu` wherever `u` is continuous, one-sided at `0`); "exactly one" is: the formula
(`finalState A B t x₀ u`) is a solution with `x(0) = x₀`, and every solution equals it on
`[0, ∞)`. -/
theorem variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous 0 u) :
    (IsCTSolutionOn A B 0 u (fun t => finalState A B t x₀ u) ∧ finalState A B 0 x₀ u = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B 0 u x → x 0 = x₀ →
      ∀ t, 0 ≤ t → x t = finalState A B t x₀ u :=
  LinearSystems.variation_of_constants A B x₀ u hu

/-- Helper (no book label, l07:ex:step): the integral of a planar curve, entrywise. -/
lemma ch07d_integral_vec2 {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    (∫ s in a..b, ![f s, g s]) = ![∫ s in a..b, f s, ∫ s in a..b, g s] := by
  have hc : Continuous fun s => ![f s, g s] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using hf
    · simpa using hg
  ext i
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) a b)
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  fin_cases i <;> rfl

/-- Helper (no book label, l07:ex:step): `∫ₐᵇ e^{ks} ds = (e^{kb} - e^{ka})/k`. -/
lemma ch07d_integral_exp {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    ∫ s in a..b, Real.exp (k * s) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (k * s) / k)
    (fun x _ => ((ch07d_hasDerivAt_exp k x).div_const k).congr_deriv (by field_simp))
    ((by fun_prop : Continuous fun s => Real.exp (k * s)).intervalIntegrable a b)]
  ring

/-- Helper (no book label, l07:ex:step): the zero-state response as a convolution integral. -/
lemma ch07d_finalState_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℝ → Fin m → ℝ) (t : ℝ) :
    finalState A B t 0 u = ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ u τ) := by
  simp [finalState]

/-- `l07:ex:step` `A = [-3 1; 0 -2]`, `B = (0, 1)`, `x₀ = 0`, `u(t) = 1`:
`e^{A(t-τ)}B = (e^{-2(t-τ)} - e^{-3(t-τ)}, e^{-2(t-τ)})`, `x(t) = ∫₀ᵗ (e^{-2s} - e^{-3s}, e^{-2s})
ds = ((1-e^{-2t})/2 - (1-e^{-3t})/3, (1-e^{-2t})/2) = (1/6 - e^{-2t}/2 + e^{-3t}/3,
1/2 - e^{-2t}/2)`; `x(0) = (1/6 - 1/2 + 1/3, 0) = 0`; `ẋ = (e^{-2t} - e^{-3t}, e^{-2t})` and
`Ax + B = (-3x₁ + x₂, -2x₂ + 1) = ẋ`; `x(t) → x_∞ = (1/6, 1/2) = -A⁻¹B`.
DECISION: the unit step is the constant input `1` (only `t ≥ 0` matters); claims at `t ≥ 0`. -/
theorem step_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let u : ℝ → Fin 1 → ℝ := fun _ => ![1]
    let x : ℝ → Fin 2 → ℝ := fun t => finalState A B t 0 u
    (∀ t τ : ℝ, expm A (t - τ) *ᵥ (B *ᵥ ![1]) =
      ![Real.exp (-2 * (t - τ)) - Real.exp (-3 * (t - τ)), Real.exp (-2 * (t - τ))]) ∧
    (∀ t : ℝ, 0 ≤ t →
      x t = (∫ s in (0)..t, ![Real.exp (-2 * s) - Real.exp (-3 * s), Real.exp (-2 * s)]) ∧
      (∫ s in (0)..t, ![Real.exp (-2 * s) - Real.exp (-3 * s), Real.exp (-2 * s)]) =
        ![(1 - Real.exp (-2 * t)) / 2 - (1 - Real.exp (-3 * t)) / 3,
          (1 - Real.exp (-2 * t)) / 2] ∧
      ![(1 - Real.exp (-2 * t)) / 2 - (1 - Real.exp (-3 * t)) / 3,
          (1 - Real.exp (-2 * t)) / 2] =
        ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
          1 / 2 - 1 / 2 * Real.exp (-2 * t)]) ∧
    x 0 = ![1 / 6 - 1 / 2 + 1 / 3, 0] ∧ (![1 / 6 - 1 / 2 + 1 / 3, 0] : Fin 2 → ℝ) = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt x ![Real.exp (-2 * t) - Real.exp (-3 * t), Real.exp (-2 * t)] t ∧
      A *ᵥ x t + B *ᵥ u t = ![-3 * x t 0 + x t 1, -2 * x t 1 + 1] ∧
      ![-3 * x t 0 + x t 1, -2 * x t 1 + 1] =
        ![Real.exp (-2 * t) - Real.exp (-3 * t), Real.exp (-2 * t)]) ∧
    IsUnit A.det ∧ Tendsto x atTop (𝓝 ![1 / 6, 1 / 2]) ∧
    (![1 / 6, 1 / 2] : Fin 2 → ℝ) = -(A⁻¹ *ᵥ (B *ᵥ ![1])) := by
  intro A B u x
  have hK : ∀ t τ : ℝ, expm A (t - τ) *ᵥ (B *ᵥ ![1]) =
      ![Real.exp (-2 * (t - τ)) - Real.exp (-3 * (t - τ)), Real.exp (-2 * (t - τ))] := by
    intro t τ
    rw [show expm A (t - τ) = _ from ch07d_expm_zi2 (t - τ)]
    ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hc2 : Continuous fun s : ℝ => Real.exp (-2 * s) := by fun_prop
  have hc3 : Continuous fun s : ℝ => Real.exp (-3 * s) := by fun_prop
  have hxi : ∀ t, x t =
      ∫ s in (0)..t, ![Real.exp (-2 * s) - Real.exp (-3 * s), Real.exp (-2 * s)] := by
    intro t
    simp only [x, ch07d_finalState_zero, u, hK]
    rw [intervalIntegral.integral_comp_sub_left
      (fun s => ![Real.exp (-2 * s) - Real.exp (-3 * s), Real.exp (-2 * s)]) t]
    simp
  have hint : ∀ t, (∫ s in (0)..t, ![Real.exp (-2 * s) - Real.exp (-3 * s), Real.exp (-2 * s)]) =
      ![(1 - Real.exp (-2 * t)) / 2 - (1 - Real.exp (-3 * t)) / 3,
        (1 - Real.exp (-2 * t)) / 2] := by
    intro t
    rw [ch07d_integral_vec2 (f := fun s => Real.exp (-2 * s) - Real.exp (-3 * s))
      (g := fun s => Real.exp (-2 * s)) (hc2.sub hc3) hc2, intervalIntegral.integral_sub
      (hc2.intervalIntegrable 0 t) (hc3.intervalIntegrable 0 t),
      ch07d_integral_exp (by norm_num : (-2 : ℝ) ≠ 0),
      ch07d_integral_exp (by norm_num : (-3 : ℝ) ≠ 0)]
    ext i; fin_cases i <;> simp <;> ring
  have hform : ∀ t, ![(1 - Real.exp (-2 * t)) / 2 - (1 - Real.exp (-3 * t)) / 3,
      (1 - Real.exp (-2 * t)) / 2] =
      ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
        1 / 2 - 1 / 2 * Real.exp (-2 * t)] := fun t => by
    ext i; fin_cases i <;> simp <;> ring
  have hx : ∀ t, x t = ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
      1 / 2 - 1 / 2 * Real.exp (-2 * t)] := fun t => by rw [hxi, hint, hform]
  have hAinv : A⁻¹ = !![-(1 / 3), -(1 / 6); 0, -(1 / 2)] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hK, fun t _ => ⟨hxi t, hint t, hform t⟩, ?_, ?_, fun t _ => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hx]; ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
    norm_num
  · rw [show x = fun t => ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
      1 / 2 - 1 / 2 * Real.exp (-2 * t)] from funext hx]
    have h2 := ch07d_hasDerivAt_exp (-2) t
    have h3 := ch07d_hasDerivAt_exp (-3) t
    refine (ch07d_vec2 (((h2.const_mul (1 / 2)).const_sub (1 / 6)).add (h3.const_mul (1 / 3)))
      ((h2.const_mul (1 / 2)).const_sub (1 / 2))).congr_deriv ?_
    ext i; fin_cases i <;> simp
    ring
  · ext i; fin_cases i <;> simp [A, B, u, dotProduct, Fin.sum_univ_two]
  · rw [hx]; ext i; fin_cases i <;> simp <;> ring
  · rw [det_fin_two_of]; norm_num
  · rw [show x = fun t => ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
      1 / 2 - 1 / 2 * Real.exp (-2 * t)] from funext hx]
    have h2 := ch07d_tendsto_exp (k := -2) (by norm_num)
    have h3 := ch07d_tendsto_exp (k := -3) (by norm_num)
    have := ch07d_tendsto_vec2 (((h2.const_mul (1 / 2)).const_sub (1 / 6)).add
      (h3.const_mul (1 / 3))) ((h2.const_mul (1 / 2)).const_sub (1 / 2))
    simpa using this
  · rw [hAinv]; ext i; fin_cases i <;> simp [B, dotProduct, Fin.sum_univ_two]

/-- `l07:ex:step` (part: general) At a constant input the state tends to the equilibrium of
`ẋ = Ax + Bū`, `-A⁻¹Bū`, provided the modes decay.
DECISION: "the modes decay" is `IsHurwitz A` (which makes `A` invertible, stated); any `x₀`. -/
theorem step_example_general (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x₀ : Fin n → ℝ) (ubar : Fin m → ℝ) :
    IsUnit A.det ∧ A *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ ubar))) + B *ᵥ ubar = 0 ∧
    Tendsto (fun t => finalState A B t x₀ (fun _ => ubar)) atTop
      (𝓝 (-(A⁻¹ *ᵥ (B *ᵥ ubar)))) :=
  LinearSystems.step_example_general A B hA x₀ ubar

/-- Helper (no book label, l07:ex:motor): `d/dt e^{-t} = -e^{-t}`. -/
lemma ch07d_hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa using ch07d_hasDerivAt_exp (-1) t

/-- Helper (no book label, l07:ex:motor): `e^{-t}g(t) → 0` for bounded `g`. -/
lemma ch07d_tendsto_exp_bdd {g : ℝ → ℝ} {K : ℝ} (hg : ∀ t, |g t| ≤ K) :
    Tendsto (fun t => Real.exp (-t) * g t) atTop (𝓝 0) := by
  have h2 : Tendsto (fun t => K * Real.exp (-1 * t)) atTop (𝓝 0) := by
    simpa using (ch07d_tendsto_exp (k := -1) (by norm_num)).const_mul K
  refine squeeze_zero_norm (fun t => ?_) h2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg t) (Real.exp_pos _).le

/-- `l07:ex:motor` DC motor in normalized units, `x = (i_a, ω)`, `u = v`, `y = ω`:
`A = [-1 -1; 1 -1]`, `B = (1, 0)`, `C = [0 1]`; `A = -I + R₀`, `R₀ = [0 -1; 1 0]`,
`e^{At} = e^{-t}[cos t -sin t; sin t cos t]`; for a unit voltage step from rest,
`x(t) = ∫₀ᵗ e^{As}B ds = ∫₀ᵗ e^{-s}(cos s, sin s) ds = ½(1 - e^{-t}(cos t - sin t),
1 - e^{-t}(cos t + sin t))`, using the antiderivatives `½e^{-s}(sin s - cos s)` of
`e^{-s}cos s` and `-½e^{-s}(sin s + cos s)` of `e^{-s}sin s`; `x(0) = 0`,
`x_∞ = (½, ½) = -A⁻¹B`, `A⁻¹ = ½[-1 1; -1 -1]`; `y(t) = ½ - ½e^{-t}(cos t + sin t)`,
`y(π) = ½(1 + e^{-π}) > ½`, and `y → ½`. With `A = [0 1; -2 -3]`, `B = (0, 1)` (Exercise
l07:prob:step) and `C = [1 4]` the step response is `½ + 3e^{-t} - (7/2)e^{-2t}`, which
exceeds `1.1` at `t = 1`.
DECISION: the motor equations with `L_a = R_a = K = J_m = b = 1` as `↔` with the vector model
(Ch. 5 convention); claims at `t ≥ 0`. "Rises" is: `y` strictly increasing on `[0, π]` (up to
the overshoot at `π`, where `ẏ = e^{-t} sin t` first vanishes); "settles with damped
oscillations" is `y → ½` with `y - ½` taking both signs at arbitrarily large times. -/
theorem motor_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, -1]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let u : ℝ → Fin 1 → ℝ := fun _ => ![1]
    let x : ℝ → Fin 2 → ℝ := fun t => finalState A B t 0 u
    let y : ℝ → ℝ := fun t => (C *ᵥ x t) 0
    (∀ ia ω v : ℝ → ℝ, ((∀ t, HasDerivAt ia (-ia t - ω t + v t) t) ∧
        ∀ t, HasDerivAt ω (ia t - ω t) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => v t) (fun t => ![ia t, ω t])) ∧
    (∀ ia ω : ℝ, C *ᵥ ![ia, ω] = ![ω]) ∧ A = -1 + R₀ ∧
    (∀ t : ℝ, expm A t = Real.exp (-t) • !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]) ∧
    (∀ t : ℝ, 0 ≤ t →
      x t = (∫ s in (0)..t, expm A s *ᵥ (B *ᵥ ![1])) ∧
      (∫ s in (0)..t, expm A s *ᵥ (B *ᵥ ![1])) =
        (∫ s in (0)..t, Real.exp (-s) • ![Real.cos s, Real.sin s]) ∧
      (∫ s in (0)..t, Real.exp (-s) • ![Real.cos s, Real.sin s]) =
        (1 / 2 : ℝ) • ![1 - Real.exp (-t) * (Real.cos t - Real.sin t),
          1 - Real.exp (-t) * (Real.cos t + Real.sin t)]) ∧
    (∀ s : ℝ,
      HasDerivAt (fun s => 1 / 2 * Real.exp (-s) * (Real.sin s - Real.cos s))
        (Real.exp (-s) * Real.cos s) s ∧
      HasDerivAt (fun s => -(1 / 2) * Real.exp (-s) * (Real.sin s + Real.cos s))
        (Real.exp (-s) * Real.sin s) s) ∧
    x 0 = 0 ∧ IsUnit A.det ∧ A⁻¹ = (1 / 2 : ℝ) • !![-1, 1; -1, -1] ∧
    -(A⁻¹ *ᵥ (B *ᵥ ![1])) = ![1 / 2, 1 / 2] ∧ Tendsto x atTop (𝓝 ![1 / 2, 1 / 2]) ∧
    (∀ t : ℝ, 0 ≤ t → y t = 1 / 2 - 1 / 2 * Real.exp (-t) * (Real.cos t + Real.sin t)) ∧
    y Real.pi = 1 / 2 * (1 + Real.exp (-Real.pi)) ∧ 1 / 2 < 1 / 2 * (1 + Real.exp (-Real.pi)) ∧
    StrictMonoOn y (Set.Icc 0 Real.pi) ∧
    Tendsto y atTop (𝓝 (1 / 2)) ∧ (∀ T, ∃ t, T < t ∧ y t < 1 / 2) ∧
    (∀ T, ∃ t, T < t ∧ 1 / 2 < y t) ∧
    (let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
     let B' : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
     let C' : Matrix (Fin 1) (Fin 2) ℝ := !![1, 4]
     (∀ t : ℝ, 0 ≤ t → (C' *ᵥ finalState A' B' t 0 u) 0 =
        1 / 2 + 3 * Real.exp (-t) - 7 / 2 * Real.exp (-2 * t)) ∧
     1.1 < 1 / 2 + 3 * Real.exp (-1) - 7 / 2 * Real.exp (-2 * 1)) := by
  intro A B C R₀ u x y
  have hE : ∀ t, expm A t =
      Real.exp (-t) • !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := fun t => by
    have h := ch07d_expm_rot (-1) 1 t
    simp only [one_mul, neg_one_mul] at h
    exact h
  have hF1 : ∀ s : ℝ, HasDerivAt (fun s => 1 / 2 * Real.exp (-s) * (Real.sin s - Real.cos s))
      (Real.exp (-s) * Real.cos s) s := fun s =>
    (((ch07d_hasDerivAt_exp_neg s).const_mul (1 / 2)).mul
      ((Real.hasDerivAt_sin s).sub (Real.hasDerivAt_cos s))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hF2 : ∀ s : ℝ, HasDerivAt (fun s => -(1 / 2) * Real.exp (-s) * (Real.sin s + Real.cos s))
      (Real.exp (-s) * Real.sin s) s := fun s =>
    (((ch07d_hasDerivAt_exp_neg s).const_mul (-(1 / 2))).mul
      ((Real.hasDerivAt_sin s).add (Real.hasDerivAt_cos s))).congr_deriv
      (by simp only [Pi.add_apply]; ring)
  have hK : ∀ s, expm A s *ᵥ (B *ᵥ ![1]) = Real.exp (-s) • ![Real.cos s, Real.sin s] :=
    fun s => by
    rw [hE]; ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hc1 : Continuous fun s : ℝ => Real.exp (-s) * Real.cos s := by fun_prop
  have hc2 : Continuous fun s : ℝ => Real.exp (-s) * Real.sin s := by fun_prop
  have hxi : ∀ t, x t = ∫ s in (0)..t, expm A s *ᵥ (B *ᵥ ![1]) := fun t => by
    simp only [x, ch07d_finalState_zero, u]
    rw [intervalIntegral.integral_comp_sub_left (fun s => expm A s *ᵥ (B *ᵥ ![1])) t]
    simp
  have hint : ∀ t, (∫ s in (0)..t, Real.exp (-s) • ![Real.cos s, Real.sin s]) =
      (1 / 2 : ℝ) • ![1 - Real.exp (-t) * (Real.cos t - Real.sin t),
        1 - Real.exp (-t) * (Real.cos t + Real.sin t)] := fun t => by
    have e : (fun s => Real.exp (-s) • ![Real.cos s, Real.sin s]) =
        fun s => ![Real.exp (-s) * Real.cos s, Real.exp (-s) * Real.sin s] := by
      funext s; ext i; fin_cases i <;> simp
    rw [e, ch07d_integral_vec2 hc1 hc2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF1 s)
        (hc1.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF2 s)
        (hc2.intervalIntegrable _ _)]
    ext i; fin_cases i <;> simp <;> ring
  have hx : ∀ t, x t = (1 / 2 : ℝ) • ![1 - Real.exp (-t) * (Real.cos t - Real.sin t),
      1 - Real.exp (-t) * (Real.cos t + Real.sin t)] := fun t => by
    rw [hxi, show (fun s => expm A s *ᵥ (B *ᵥ ![1])) =
      fun s => Real.exp (-s) • ![Real.cos s, Real.sin s] from funext hK, hint]
  have hy : ∀ t, y t = 1 / 2 - 1 / 2 * Real.exp (-t) * (Real.cos t + Real.sin t) := fun t => by
    simp only [y, hx, C]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hyf : y = fun t => 1 / 2 - 1 / 2 * Real.exp (-t) * (Real.cos t + Real.sin t) :=
    funext hy
  have hAinv : A⁻¹ = (1 / 2 : ℝ) • !![-1, 1; -1, -1] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hlim : Tendsto (fun t => Real.exp (-t) * (Real.cos t + Real.sin t)) atTop (𝓝 0) :=
    ch07d_tendsto_damped
  refine ⟨fun ia ω v => ?_, fun ia ω => ?_, ?_, hE, fun t _ => ⟨hxi t, ?_, hint t⟩,
    fun s => ⟨hF1 s, hF2 s⟩, ?_, ?_, hAinv, ?_, ?_, fun t _ => hy t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hv : ∀ t, A *ᵥ ![ia t, ω t] + B *ᵥ (fun _ => v t) =
        ![-ia t - ω t + v t, ia t - ω t] := fun t => by
      ext i; fin_cases i <;> simp [A, B, dotProduct] <;> ring
    simp only [IsCTSolution, hv, ch07d_vec2_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h t => ⟨h.1 t, h.2 t⟩, fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩
  · ext i; fin_cases i; simp [C, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, R₀]
  · exact intervalIntegral.integral_congr fun s _ => hK s
  · simp [x, finalState]
  · rw [det_fin_two_of]; norm_num
  · rw [hAinv]; ext i; fin_cases i <;> simp [B, dotProduct, Fin.sum_univ_two]
  · rw [show x = _ from funext hx]
    have h1 : Tendsto (fun t => Real.exp (-t) * (Real.cos t - Real.sin t)) atTop (𝓝 0) := by
      refine ch07d_tendsto_exp_bdd (K := 2) fun t => ?_
      rw [abs_le]
      constructor <;> linarith [Real.neg_one_le_cos t, Real.neg_one_le_sin t, Real.cos_le_one t,
        Real.sin_le_one t]
    have := (ch07d_tendsto_vec2 (h1.const_sub 1) (hlim.const_sub 1)).const_smul (1 / 2 : ℝ)
    convert this using 2
    · ext i; fin_cases i <;> simp
  · rw [hy, Real.cos_pi, Real.sin_pi]; ring
  · nlinarith [Real.exp_pos (-Real.pi)]
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ fun t ht => ?_
    · rw [hyf]; fun_prop
    · rw [interior_Icc] at ht
      have hd : HasDerivAt y (Real.exp (-t) * Real.sin t) t := by
        rw [hyf]
        exact ((((ch07d_hasDerivAt_exp_neg t).const_mul (1 / 2)).mul
          ((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t))).const_sub (1 / 2)).congr_deriv
          (by simp only [Pi.add_apply]; ring)
      rw [hd.deriv]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  · rw [hyf]
    simpa using (hlim.const_mul (1 / 2)).const_sub (1 / 2 : ℝ) |>.congr fun t => by ring
  · intro T
    obtain ⟨t, ht, h⟩ := ch07d_osc_damped.2 T
    exact ⟨t, ht, by rw [hy]; nlinarith⟩
  · intro T
    obtain ⟨t, ht, h⟩ := ch07d_osc_damped.1 T
    exact ⟨t, ht, by rw [hy]; nlinarith⟩
  -- the second system
  intro A' B' C'
  refine ⟨fun t _ => ?_, ?_⟩
  · have hz : ∀ s, HasDerivAt (fun s => ![Real.exp (-1 * s) - Real.exp (-2 * s),
        -Real.exp (-1 * s) + 2 * Real.exp (-2 * s)])
        (A' *ᵥ ![Real.exp (-1 * s) - Real.exp (-2 * s),
          -Real.exp (-1 * s) + 2 * Real.exp (-2 * s)]) s := fun s => by
      have h1 := ch07d_hasDerivAt_exp (-1) s
      have h2 := ch07d_hasDerivAt_exp (-2) s
      refine (ch07d_vec2 (h1.sub h2) (h1.neg.add (h2.const_mul 2))).congr_deriv ?_
      ext i; fin_cases i <;> simp [A', mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hK' : ∀ s, expm A' s *ᵥ (B' *ᵥ ![1]) = ![Real.exp (-1 * s) - Real.exp (-2 * s),
        -Real.exp (-1 * s) + 2 * Real.exp (-2 * s)] := fun s =>
      ch07d_expm_apply A' _ hz (by ext i; fin_cases i <;> norm_num [B', mulVec, dotProduct]) s
    have hc1 : Continuous fun s : ℝ => Real.exp (-1 * s) := by fun_prop
    have hc2 : Continuous fun s : ℝ => Real.exp (-2 * s) := by fun_prop
    have hx' : finalState A' B' t 0 u = ∫ s in (0)..t, ![Real.exp (-1 * s) - Real.exp (-2 * s),
        -Real.exp (-1 * s) + 2 * Real.exp (-2 * s)] := by
      simp only [ch07d_finalState_zero, u]
      rw [intervalIntegral.integral_comp_sub_left (fun s => expm A' s *ᵥ (B' *ᵥ ![1])) t]
      simp [hK']
    rw [hx', ch07d_integral_vec2 (f := fun s => Real.exp (-1 * s) - Real.exp (-2 * s))
      (g := fun s => -Real.exp (-1 * s) + 2 * Real.exp (-2 * s)) (hc1.sub hc2)
      (hc1.neg.add (hc2.const_mul 2)),
      intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t),
      intervalIntegral.integral_add (f := fun s => -Real.exp (-1 * s))
        (g := fun s => 2 * Real.exp (-2 * s)) (hc1.neg.intervalIntegrable 0 t)
        ((hc2.const_mul 2).intervalIntegrable 0 t),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      ch07d_integral_exp (by norm_num : (-1 : ℝ) ≠ 0),
      ch07d_integral_exp (by norm_num : (-2 : ℝ) ≠ 0)]
    simp [C', mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · have he1 := Real.exp_one_gt_d9
    have he2 := Real.exp_one_lt_d9
    have hw : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hw2 : Real.exp (-2 * 1) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hw2]
    have hpos := Real.exp_pos (-1)
    have l1 : 0.3678 < Real.exp (-1) := by nlinarith
    have l2 : Real.exp (-1) < 0.3679 := by nlinarith
    nlinarith

/-- `l07:ex:resonance` `q̈ + q = u`, `x = (q, q̇)`, `A = [0 1; -1 0]`, `B = (0, 1)`,
`e^{At} = [cos t sin t; -sin t cos t]`; from rest with `u(t) = cos t`:
`e^{A(t-τ)}B = (sin(t-τ), cos(t-τ))` and `q(t) = ∫₀ᵗ sin(t-τ)cos τ dτ
= ½∫₀ᵗ (sin t + sin(t - 2τ)) dτ = t sin t/2`, since `∫₀ᵗ sin(t-2τ) dτ = [½cos(t-2τ)]₀ᵗ
= ½(cos t - cos t) = 0`; check: `q̈ = cos t - ½t sin t`, `q̈ + q = cos t`, `q(0) = q̇(0) = 0`;
the amplitude grows without bound although the unforced system is a center with bounded
trajectories; the mode `t sin t` is one `A` alone cannot produce.
DECISION: "grows without bound" is: `|q|` unbounded on `[0, ∞)`; "bounded trajectories" is
`(e^{At}x₀)⬝(e^{At}x₀) ≤ M` for all `t`; "`A` alone cannot produce `t sin t`" is: every entry of
every zero-input solution is `a cos t + b sin t`, and `t sin t / 2` is not.
DECISION: the book does not write out the input generator or the combined system; the
generator is `ẇ = Sw`, `S = [0 1; -1 0]`, `u = c_w w`, `c_w = [1 0]`, which produces `cos t` from
`w(0) = (1, 0)`; its "eigenvalues" are `spectrum ℂ (toℂ S) = {±i}`, those of `A`; the combined
system of state `(x, w)` has the block-triangular matrix `[A Bc_w; 0 S]` (written out as a
`4 × 4` matrix and as `fromBlocks` reindexed to `Fin 4`), with `χ = (λ² + 1)²`, so `i` is a
repeated eigenvalue (algebraic multiplicity `2`). -/
theorem resonance_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let u : ℝ → Fin 1 → ℝ := fun t => ![Real.cos t]
    let q : ℝ → ℝ := fun t => finalState A B t 0 u 0
    (∀ y w : ℝ → ℝ, ((∀ t, HasDerivAt y (deriv y t) t) ∧
        ∀ t, HasDerivAt (deriv y) (-y t + w t) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => w t) (fun t => ![y t, deriv y t])) ∧
    (∀ t : ℝ, expm A t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]) ∧
    (∀ t τ : ℝ, expm A (t - τ) *ᵥ (B *ᵥ ![1]) = ![Real.sin (t - τ), Real.cos (t - τ)]) ∧
    (∀ t : ℝ, 0 ≤ t →
      q t = (∫ τ in (0)..t, Real.sin (t - τ) * Real.cos τ) ∧
      (∫ τ in (0)..t, Real.sin (t - τ) * Real.cos τ) =
        1 / 2 * (∫ τ in (0)..t, (Real.sin t + Real.sin (t - 2 * τ))) ∧
      1 / 2 * (∫ τ in (0)..t, (Real.sin t + Real.sin (t - 2 * τ))) = t * Real.sin t / 2) ∧
    (∀ t : ℝ, (∫ τ in (0)..t, Real.sin (t - 2 * τ)) =
        1 / 2 * Real.cos (t - 2 * t) - 1 / 2 * Real.cos (t - 2 * 0) ∧
      1 / 2 * Real.cos (t - 2 * t) - 1 / 2 * Real.cos (t - 2 * 0) =
        1 / 2 * (Real.cos t - Real.cos t) ∧
      1 / 2 * (Real.cos t - Real.cos t) = 0) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s => s * Real.sin s / 2) ((Real.sin t + t * Real.cos t) / 2) t ∧
      HasDerivAt (fun s => (Real.sin s + s * Real.cos s) / 2)
        (Real.cos t - 1 / 2 * t * Real.sin t) t ∧
      Real.cos t - 1 / 2 * t * Real.sin t + t * Real.sin t / 2 = Real.cos t) ∧
    q 0 = 0 ∧ finalState A B 0 0 u 1 = 0 ∧
    (∀ M : ℝ, ∃ t, 0 ≤ t ∧ M < |q t|) ∧ IsCenter A ∧
    (∀ x₀ : Fin 2 → ℝ, ∃ M : ℝ, ∀ t, (expm A t *ᵥ x₀) ⬝ᵥ (expm A t *ᵥ x₀) ≤ M) ∧
    (∀ x : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt x (A *ᵥ x t) t) →
      ∀ k, ∃ a b : ℝ, ∀ t, x t k = a * Real.cos t + b * Real.sin t) ∧
    (¬ ∃ a b : ℝ, ∀ t, t * Real.sin t / 2 = a * Real.cos t + b * Real.sin t) ∧
    (let S : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
     let cw : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
     let Aaug : Matrix (Fin 4) (Fin 4) ℝ :=
       !![0, 1, 0, 0; -1, 0, 1, 0; 0, 0, 0, 1; 0, 0, -1, 0]
     (∀ t : ℝ, HasDerivAt (fun s => ![Real.cos s, -Real.sin s])
        (S *ᵥ ![Real.cos t, -Real.sin t]) t ∧ cw *ᵥ ![Real.cos t, -Real.sin t] = u t) ∧
     spectrum ℂ (toℂ S) = {Complex.I, -Complex.I} ∧
     spectrum ℂ (toℂ S) = spectrum ℂ (toℂ A) ∧
     Matrix.reindex finSumFinEquiv finSumFinEquiv
       (Matrix.fromBlocks A (B * cw) (0 : Matrix (Fin 2) (Fin 2) ℝ) S) = Aaug ∧
     Aaug.charpoly = (Polynomial.X ^ 2 + 1) ^ 2 ∧ algMult (toℂ Aaug) Complex.I = 2) := by
  intro A B u q
  have hE : ∀ t, expm A t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
    intro t
    refine ch07d_expm2 A Real.cos Real.sin (fun s => -Real.sin s) Real.cos (fun t => ?_)
      (fun t => ?_) (fun t => ?_) (fun t => ?_) (by simp) (by simp) (by simp) (by simp) t
    · exact (Real.hasDerivAt_cos t).congr_deriv (by simp [A])
    · exact (Real.hasDerivAt_sin t).neg.congr_deriv (by simp [A])
    · exact (Real.hasDerivAt_sin t).congr_deriv (by simp [A])
    · exact (Real.hasDerivAt_cos t).congr_deriv (by simp [A])
  have hK : ∀ t τ : ℝ, expm A (t - τ) *ᵥ (B *ᵥ ![1]) = ![Real.sin (t - τ), Real.cos (t - τ)] := by
    intro t τ
    rw [hE]; ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hc : ∀ t, Continuous fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ) := fun t =>
    ((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      (continuous_const.matrix_mulVec (continuous_pi fun i => by fin_cases i; simpa [u] using
        Real.continuous_cos))
  have hq1 : ∀ t, q t = ∫ τ in (0)..t, Real.sin (t - τ) * Real.cos τ := by
    intro t
    have := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
      ((hc t).intervalIntegrable (μ := volume) 0 t)
    simp only [ContinuousLinearMap.proj_apply] at this
    simp only [q, ch07d_finalState_zero, ← this]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [hE]
    simp [B, u, mulVec, dotProduct, Fin.sum_univ_two]
  have hs2 : ∀ t, (∫ τ in (0)..t, Real.sin (t - 2 * τ)) =
      1 / 2 * Real.cos (t - 2 * t) - 1 / 2 * Real.cos (t - 2 * 0) := by
    intro t
    have hd : ∀ τ, HasDerivAt (fun τ => 1 / 2 * Real.cos (t - 2 * τ)) (Real.sin (t - 2 * τ)) τ :=
      fun τ => by
      have := (((hasDerivAt_id' τ).const_mul 2).const_sub t).cos.const_mul (1 / 2)
      exact this.congr_deriv (by ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hd τ)
      ((by fun_prop : Continuous fun τ : ℝ => Real.sin (t - 2 * τ)).intervalIntegrable _ _)
  have hs2' : ∀ t, 1 / 2 * Real.cos (t - 2 * t) - 1 / 2 * Real.cos (t - 2 * 0) =
      1 / 2 * (Real.cos t - Real.cos t) := fun t => by
    rw [show t - 2 * t = -t by ring, Real.cos_neg, mul_zero, sub_zero]; ring
  have hprod : ∀ t, (∫ τ in (0)..t, Real.sin (t - τ) * Real.cos τ) =
      1 / 2 * (∫ τ in (0)..t, (Real.sin t + Real.sin (t - 2 * τ))) := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hval : ∀ t, 1 / 2 * (∫ τ in (0)..t, (Real.sin t + Real.sin (t - 2 * τ))) =
      t * Real.sin t / 2 := by
    intro t
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun τ : ℝ => Real.sin (t - 2 * τ)).intervalIntegrable _ _),
      hs2, hs2', intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hqt : ∀ t, q t = t * Real.sin t / 2 := fun t => by rw [hq1, hprod, hval]
  refine ⟨fun y w => ?_, hE, hK, fun t _ => ⟨hq1 t, hprod t, hval t⟩,
    fun t => ⟨hs2 t, hs2' t, by ring⟩, fun t => ⟨?_, ?_, by ring⟩, ?_, ?_, fun M => ?_, ?_,
    fun x₀ => ⟨x₀ ⬝ᵥ x₀, fun t => ?_⟩, fun x hx k => ?_, ?_, ?_⟩
  · have hv : ∀ t, A *ᵥ ![y t, deriv y t] + B *ᵥ (fun _ => w t) =
        ![deriv y t, -y t + w t] := fun t => by
      ext i; fin_cases i <;> simp [A, B, dotProduct]
    simp only [IsCTSolution, hv, ch07d_vec2_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h t => ⟨h.1 t, h.2 t⟩, fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩
  · exact (((hasDerivAt_id' t).mul (Real.hasDerivAt_sin t)).div_const 2).congr_deriv
      (by simp)
  · exact (((Real.hasDerivAt_sin t).add ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))).div_const
      2).congr_deriv (by ring)
  · simp [q, finalState]
  · simp [finalState]
  · obtain ⟨N, hN⟩ := ch07d_late (2 * M) (Real.pi / 2) (by positivity)
    have hpos : 0 ≤ Real.pi / 2 + N * (2 * Real.pi) := by positivity
    refine ⟨Real.pi / 2 + N * (2 * Real.pi), hpos, ?_⟩
    rw [hqt, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one,
      abs_of_nonneg (by positivity)]
    linarith
  · refine ⟨0, 1, one_ne_zero, ch07d_charpolyC_eq _ _ _ ?_ ?_, rfl⟩
    · simp [A]
    · simp [A]
  · rw [hE]
    apply le_of_eq
    simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (x₀ 0 ^ 2 + x₀ 1 ^ 2) * Real.sin_sq_add_cos_sq t
  · have h := ch07d_unique0 A x hx
    fin_cases k
    · exact ⟨x 0 0, x 0 1, fun t => by
        rw [h t, hE]; simp [mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
    · exact ⟨x 0 1, -x 0 0, fun t => by
        rw [h t, hE]; simp [mulVec, dotProduct, Fin.sum_univ_two]; ring⟩
  · rintro ⟨a, b, h⟩
    have h0 := h 0
    have h1 := h (Real.pi / 2)
    have h2 := h (Real.pi / 2 + 2 * Real.pi)
    simp only [Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero] at h0 h1 h2
    nlinarith [Real.pi_pos]
  -- the input generator and the combined system
  intro S cw Aaug
  have hR : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A (B * cw) (0 : Matrix (Fin 2) (Fin 2) ℝ) S) = Aaug := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, S, cw, Aaug] <;>
      rfl
  have hSc : S.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [ch07d_charpoly2 S 0 1 (by simp [S]) (by simp [S])]
    simp
  have hspS : spectrum ℂ (toℂ S) = {Complex.I, -Complex.I} :=
    ch07d_spectrum2 S _ _ (by simp [S]) (by simp [S])
  have hcp : Aaug.charpoly = (Polynomial.X ^ 2 + 1) ^ 2 := by
    rw [← hR, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, sq]
    exact congrArg₂ (· * ·) hSc hSc
  refine ⟨fun t => ⟨?_, ?_⟩, hspS, rfl, hR, hcp, ?_⟩
  · refine (ch07d_vec2 (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t).neg).congr_deriv ?_
    ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i; simp [cw, u, mulVec, dotProduct, Fin.sum_univ_two]
  · have hC : (toℂ Aaug).charpoly =
        (Polynomial.X - Polynomial.C Complex.I) ^ 2 *
          (Polynomial.X - Polynomial.C (-Complex.I)) ^ 2 := by
      rw [show toℂ Aaug = Aaug.map (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map, hcp]
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
      rw [← mul_pow]
      congr 1
      simp only [map_neg, sub_neg_eq_add]
      ring_nf
      rw [← Polynomial.C_pow, Complex.I_sq, map_neg, Polynomial.C_1]
      ring
    have hne : (Polynomial.X - Polynomial.C Complex.I) ^ 2 *
        (Polynomial.X - Polynomial.C (-Complex.I)) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    rw [algMult, hC, Polynomial.rootMultiplicity_mul hne,
      Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero]
    simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_neg_eq_add]
    rw [← two_mul]
    simp

/-- `l07:cor:forcedt0` For every `t₀` and `x₀`, the unique solution of `ẋ = Ax + Bu`,
`x(t₀) = x₀`, on `[t₀, ∞)` is `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ`, `t ≥ t₀`.
DECISION: `u` piecewise continuous on `[t₀, ∞)` (standing assumption); solutions and
uniqueness as in `l07:thm:forced`, on `[t₀, ∞)`. -/
theorem forced_t0 (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (t₀ : ℝ)
    (x₀ : Fin n → ℝ) (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u) :
    let xf : ℝ → Fin n → ℝ := fun t =>
      expm A (t - t₀) *ᵥ x₀ + ∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)
    (IsCTSolutionOn A B t₀ u xf ∧ xf t₀ = x₀) ∧
    ∀ x : ℝ → Fin n → ℝ, IsCTSolutionOn A B t₀ u x → x t₀ = x₀ →
      ∀ t, t₀ ≤ t → x t = xf t :=
  LinearSystems.forced_t0 A B t₀ x₀ u hu

/-! ### 7.5 The complete response -/

/-- `l07:thm:response` For `ẋ = Ax + Bu`, `y = Cx + Du`, `x(t₀) = x₀`, `u` piecewise continuous
on `[t₀, ∞)`: for all `t ≥ t₀`, `x(t) = e^{A(t-t₀)}x₀ + ∫_{t₀}^t e^{A(t-τ)}Bu(τ) dτ` and
`y(t) = 𝒮(t₀, x₀, u)(t) = Ce^{A(t-t₀)}x₀ + ∫_{t₀}^t Ce^{A(t-τ)}Bu(τ) dτ + Du(t)`.
DECISION: `x` is any solution (`IsCTSolutionOn`) with `x(t₀) = x₀`, `y` any signal with
`y = Cx + Du` on `[t₀, ∞)` (existence: `forced_t0`); `𝒮` is notation for the right side. -/
theorem response (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (t₀ : ℝ) (x₀ : Fin n → ℝ)
    (u : ℝ → Fin m → ℝ) (hu : IsPiecewiseContinuous t₀ u) (x : ℝ → Fin n → ℝ)
    (y : ℝ → Fin p → ℝ) (hx : IsCTSolutionOn A B t₀ u x) (hx₀ : x t₀ = x₀)
    (hy : ∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    ∀ t, t₀ ≤ t →
      x t = expm A (t - t₀) *ᵥ x₀ + (∫ τ in t₀..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) ∧
      y t = C *ᵥ (expm A (t - t₀) *ᵥ x₀) +
        (∫ τ in t₀..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t :=
  LinearSystems.response A B C D t₀ x₀ u hu x y hx hx₀ hy

/-- Helper (no book label, l07 examples): a matrix function with `Ẋ = AX`, `X(0) = I` is
`e^{At}`. -/
lemma ch07e_expm_eq_of_hasDerivAt (A : Matrix (Fin n) (Fin n) ℝ)
    (X : ℝ → Matrix (Fin n) (Fin n) ℝ) (hX : ∀ t, HasDerivAt X (A * X t) t) (h0 : X 0 = 1)
    (t : ℝ) : expm A t = X t := by
  have hL := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) A).lipschitzWith
  have h := ODE_solution_unique_univ (v := fun _ M => A * M) (s := fun _ => Set.univ)
    (t₀ := 0) (fun _ => hL.lipschitzOnWith) (fun t => ⟨(expm_deriv A).2.1 t, trivial⟩)
    (fun t => ⟨hX t, trivial⟩) (by rw [expm_zero, h0])
  exact congrFun h t

/-- Helper (no book label, l07 examples): `e^{At} = e^{at}P + e^{bt}Q` when `P + Q = I`,
`AP = aP`, `AQ = bQ`. -/
lemma ch07e_expm_two_modes (A P Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) (hPQ : P + Q = 1)
    (hP : A * P = a • P) (hQ : A * Q = b • Q) (t : ℝ) :
    expm A t = Real.exp (a * t) • P + Real.exp (b * t) • Q := by
  refine ch07e_expm_eq_of_hasDerivAt A (fun s => Real.exp (a * s) • P + Real.exp (b * s) • Q)
    (fun s => ?_) (by simp [hPQ]) t
  have ha : HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * s) * a) s := by
    simpa using ((hasDerivAt_id s).const_mul a).exp
  have hb : HasDerivAt (fun s => Real.exp (b * s)) (Real.exp (b * s) * b) s := by
    simpa using ((hasDerivAt_id s).const_mul b).exp
  refine ((ha.smul_const P).add (hb.smul_const Q)).congr_deriv ?_
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hP, hQ, smul_smul, smul_smul,
    mul_comm a, mul_comm b]

/-- Helper (no book label, l07 examples): `∫ₐᵇ e^{cs} ds = (e^{cb} - e^{ca})/c`, `c ≠ 0`. -/
lemma ch07e_integral_exp_mul (c : ℝ) (hc : c ≠ 0) (a b : ℝ) :
    ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (c * s) / c)
    (fun s _ => ?_) ((by fun_prop : Continuous fun s => Real.exp (c * s)).intervalIntegrable _ _)]
  · ring
  · refine ((((hasDerivAt_id s).const_mul c).exp).div_const c).congr_deriv ?_
    simp only [id]
    field_simp

/-- Helper (no book label, l07 examples): for `Fin 1`-valued functions the component commutes
with the integral, integrable or not. -/
lemma ch07e_integral_fin_one (g : ℝ → Fin 1 → ℝ) (a b : ℝ) :
    (∫ τ in a..b, g τ) 0 = ∫ τ in a..b, g τ 0 := by
  let e := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  simp only [intervalIntegral, Pi.sub_apply]
  have h1 := e.integral_comp_comm (μ := volume.restrict (Set.Ioc a b)) g
  have h2 := e.integral_comp_comm (μ := volume.restrict (Set.Ioc b a)) g
  exact congrArg₂ (· - ·) h1.symm h2.symm

/-- Helper (no book label, l07 examples): `e^{ct} → 0` as `t → ∞` for `c < 0`. -/
lemma ch07e_tendsto_exp (c : ℝ) (hc : c < 0) :
    Tendsto (fun t => Real.exp (c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hc)

/-- Helper (no book label, l07 examples): a derivative of `t ↦ (f t, g t)` in `ℝ²`. -/
lemma ch07e_hasDerivAt_vec2 (f g : ℝ → ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ![f s, g s]) v t ↔ HasDerivAt f (v 0) t ∧ HasDerivAt g (v 1) t := by
  rw [hasDerivAt_pi]
  refine ⟨fun h => ⟨by simpa using h 0, by simpa using h 1⟩, fun h i => ?_⟩
  fin_cases i
  · simpa using h.1
  · simpa using h.2

/-- Helper (no book label, l07:ex:impulse): `(C(E(Bv)))₀ = (CEB)₀₀ v₀` for one input and one
output. -/
lemma ch07e_mulVec_fin_one (C : Matrix (Fin 1) (Fin n) ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
    (C *ᵥ (E *ᵥ (B *ᵥ v))) 0 = (C * E * B) 0 0 * v 0 := by
  rw [mulVec_mulVec, mulVec_mulVec]
  simp [mulVec, dotProduct]

/-- `l07:ex:impulse` The overdamped mass (`m = 1`, `k = 2`, `c = 3`), `q̈ = -2q - 3q̇ + u`,
`B = (0, 1)`, `C = [1 0]`: the impulse response `h(t) = Ce^{At}B` is the `(1, 2)` entry of
`e^{At}`, `e^{-t} - e^{-2t}`, `t ≥ 0`; it is the zero-input output from `x₀ = B = (0, 1)`;
`h(0) = 0`, `ḣ(0) = -1 + 2 = 1`, `h` peaks at `t = ln 2` with `h = 1/4` and then decays; for a
general force from rest `q(t) = ∫₀ᵗ h(t-τ)u(τ) dτ`, which for the unit step is
`∫₀ᵗ (e^{-s} - e^{-2s}) ds = ½ - e^{-t} + ½e^{-2t}`.
DECISION: "peaks at `ln 2`" is the maximum of `h` on `[0, ∞)`; "then decays" is strictly
decreasing on `[ln 2, ∞)` with limit `0`; the general force is piecewise continuous and the
mass is at rest (`x₀ = 0`, `D = 0`). -/
theorem impulse_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let h : ℝ → ℝ := fun t => (C * expm A t * B) 0 0
    (∀ y w : ℝ → ℝ, ((∀ t, HasDerivAt y (deriv y t) t) ∧
        ∀ t, HasDerivAt (deriv y) (-2 * y t - 3 * deriv y t + w t) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => w t) (fun t => ![y t, deriv y t])) ∧
    (∀ t : ℝ, 0 ≤ t → h t = expm A t 0 1 ∧ h t = Real.exp (-t) - Real.exp (-2 * t) ∧
      (C *ᵥ (expm A t *ᵥ ![0, 1])) 0 = h t) ∧
    B *ᵥ ![1] = ![0, 1] ∧ h 0 = 0 ∧ HasDerivAt h (-1 + 2) 0 ∧ (-1 + 2 : ℝ) = 1 ∧
    IsMaxOn h (Set.Ici 0) (Real.log 2) ∧ h (Real.log 2) = 1 / 4 ∧
    StrictAntiOn h (Set.Ici (Real.log 2)) ∧ Tendsto h atTop (𝓝 0) ∧
    (∀ u : ℝ → Fin 1 → ℝ, IsPiecewiseContinuous 0 u → ∀ t, 0 ≤ t →
      forcedOutput A B C 0 0 u t 0 = ∫ τ in (0)..t, h (t - τ) * u τ 0) ∧
    ∀ t : ℝ, 0 ≤ t → (∫ τ in (0)..t, h (t - τ) * 1) =
        (∫ s in (0)..t, (Real.exp (-s) - Real.exp (-2 * s))) ∧
      (∫ s in (0)..t, (Real.exp (-s) - Real.exp (-2 * s))) =
        1 / 2 - Real.exp (-t) + 1 / 2 * Real.exp (-2 * t) := by
  intro A B C h
  have hE : ∀ t, expm A t = Real.exp (-1 * t) • !![2, 1; -2, -1] +
      Real.exp (-2 * t) • !![-1, -1; 2, 2] := fun t =>
    ch07e_expm_two_modes A _ _ (-1) (-2) (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]) t
  have hE01 : ∀ t, expm A t 0 1 = Real.exp (-t) - Real.exp (-2 * t) := fun t => by
    rw [hE]; simp; ring
  have hhE : ∀ t, h t = expm A t 0 1 := fun t => by
    simp [h, C, B, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  have hh : ∀ t, h t = Real.exp (-t) - Real.exp (-2 * t) := fun t => by rw [hhE, hE01]
  have hhf : h = fun t => Real.exp (-t) - Real.exp (-2 * t) := funext hh
  have hl1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hsq : ∀ t, Real.exp (-2 * t) = Real.exp (-t) ^ 2 := fun t => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hl2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
    rw [hsq, hl1]; norm_num
  refine ⟨fun y w => ?_, fun t _ => ⟨hhE t, hh t, ?_⟩, by ext i; fin_cases i <;> simp [B],
    by rw [hh]; simp, ?_, by norm_num, fun t _ => ?_, by rw [hh, hl1, hl2]; norm_num, ?_, ?_,
    fun u hu t ht => ?_, fun t _ => ⟨?_, ?_⟩⟩
  · simp only [IsCTSolution, ch07e_hasDerivAt_vec2, forall_and]
    have h0 : ∀ t, (A *ᵥ ![y t, deriv y t] + B *ᵥ fun _ => w t) 0 = deriv y t := fun t => by
      simp [A, B]
    have h1 : ∀ t, (A *ᵥ ![y t, deriv y t] + B *ᵥ fun _ => w t) 1 =
        -2 * y t - 3 * deriv y t + w t := fun t => by
      simp [A, B]; ring
    simp only [h0, h1]
  · rw [hhE]; simp [C, mulVec, dotProduct]
  · rw [hhf]
    have h1 := (hasDerivAt_neg (0 : ℝ)).exp
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).exp
    refine (h1.sub h2).congr_deriv ?_
    simp
  · simp only [Set.mem_ofPred_eq, hh, hl1, hl2, hsq]
    nlinarith [sq_nonneg (Real.exp (-t) - 1 / 2)]
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    simp only [hh, hsq]
    have hxa : Real.exp (-a) ≤ 1 / 2 := hl1 ▸ Real.exp_le_exp.mpr (by linarith)
    have hxb : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (-b)]
  · rw [hhf]
    have h1 := ch07e_tendsto_exp (-1) (by norm_num)
    have h2 := ch07e_tendsto_exp (-2) (by norm_num)
    simpa using h1.sub h2
  · have hv := LinearSystems.variation_of_constants A B 0 u hu
    have hr := LinearSystems.response A B C 0 0 0 u hu (fun t => finalState A B t 0 u)
      (fun t => forcedOutput A B C 0 0 u t) hv.1.1 hv.1.2 (fun _ _ => rfl) t ht
    rw [hr.2, Pi.add_apply, Pi.add_apply, ch07e_integral_fin_one]
    simp only [mulVec_zero, zero_mulVec, Pi.zero_apply, zero_add, add_zero, ch07e_mulVec_fin_one,
      sub_zero]
    rfl
  · simp only [mul_one]
    rw [intervalIntegral.integral_comp_sub_left h t, sub_self, sub_zero, hhf]
  · have h1 := ch07e_integral_exp_mul (-1) (by norm_num) 0 t
    simp only [neg_mul, one_mul] at h1
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s => Real.exp (-s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => Real.exp (-2 * s)).intervalIntegrable _ _), h1,
      ch07e_integral_exp_mul (-2) (by norm_num)]
    simp; ring

/-- Helper (no book label, l07 examples): a component of the integral of a continuous vector
function is the integral of the component. -/
lemma ch07e_integral_apply {k : ℕ} (f : ℝ → Fin k → ℝ) (hf : Continuous f) (a b : ℝ)
    (i : Fin k) : (∫ τ in a..b, f τ) i = ∫ τ in a..b, f τ i := by
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) a b)
  simpa using this.symm

/-- Helper (no book label, l07 examples): `∫₀ᵗ e^{c(t-τ)} dτ = (e^{ct} - 1)/c`, `c ≠ 0`. -/
lemma ch07e_integral_exp_sub (c : ℝ) (hc : c ≠ 0) (t : ℝ) :
    ∫ τ in (0)..t, Real.exp (c * (t - τ)) = (Real.exp (c * t) - 1) / c := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (c * s)) t, sub_self, sub_zero,
    ch07e_integral_exp_mul c hc, mul_zero, Real.exp_zero]

/-- Helper (no book label, l07 examples): a component of `∫₀ᵗ e^{A(t-τ)}v dτ` is the integral of
the component. -/
lemma ch07e_integral_expm_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ)
    (i : Fin n) :
    (∫ τ in (0)..t, expm A (t - τ) *ᵥ v) i = ∫ τ in (0)..t, (expm A (t - τ) *ᵥ v) i :=
  ch07e_integral_apply _
    (((continuous_expm A).comp (continuous_const.sub continuous_id)).matrix_mulVec
      continuous_const) 0 t i

/-- Helper (no book label, l07:ex:zi2, l07:ex:step): for `A = [-3 1; 0 -2]`,
`e^{At} = [e^{-3t} e^{-2t} - e^{-3t}; 0 e^{-2t}]`. -/
lemma ch07e_expm_step (t : ℝ) :
    expm !![(-3 : ℝ), 1; 0, -2] t = !![Real.exp (-3 * t), Real.exp (-2 * t) - Real.exp (-3 * t);
      0, Real.exp (-2 * t)] := by
  rw [ch07e_expm_two_modes _ !![1, -1; 0, 0] !![0, 1; 0, 1] (-3) (-2)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- Helper (no book label, l07:ex:step): the step response of `A = [-3 1; 0 -2]`, `B = (0, 1)`
from `0`, `∫₀ᵗ e^{A(t-τ)}B dτ = (1/6 - e^{-2t}/2 + e^{-3t}/3, 1/2 - e^{-2t}/2)`, every `t`. -/
lemma ch07e_step_integral (t : ℝ) :
    (∫ τ in (0)..t, expm !![(-3 : ℝ), 1; 0, -2] (t - τ) *ᵥ (!![(0 : ℝ); 1] *ᵥ ![1])) =
      ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
        1 / 2 - 1 / 2 * Real.exp (-2 * t)] := by
  have h0 : ∀ τ, (expm !![(-3 : ℝ), 1; 0, -2] (t - τ) *ᵥ (!![(0 : ℝ); 1] *ᵥ ![1])) 0 =
      Real.exp (-2 * (t - τ)) - Real.exp (-3 * (t - τ)) := fun τ => by
    rw [ch07e_expm_step]; simp [mulVec, dotProduct]
  have h1 : ∀ τ, (expm !![(-3 : ℝ), 1; 0, -2] (t - τ) *ᵥ (!![(0 : ℝ); 1] *ᵥ ![1])) 1 =
      Real.exp (-2 * (t - τ)) := fun τ => by
    rw [ch07e_expm_step]; simp [mulVec, dotProduct]
  have hc : ∀ c : ℝ, IntervalIntegrable (fun τ => Real.exp (c * (t - τ))) volume 0 t :=
    fun c => (by fun_prop : Continuous fun τ => Real.exp (c * (t - τ))).intervalIntegrable _ _
  ext i; fin_cases i
  · simp only [Fin.zero_eta, ch07e_integral_expm_apply, h0]
    rw [intervalIntegral.integral_sub (hc _) (hc _), ch07e_integral_exp_sub _ (by norm_num),
      ch07e_integral_exp_sub _ (by norm_num)]
    simp; ring
  · simp only [Fin.mk_one, ch07e_integral_expm_apply, h1]
    rw [ch07e_integral_exp_sub _ (by norm_num)]
    simp; ring

/-- Helper (no book label, l07:ex:complete): the step response vector of `l07:ex:step`, a
continuous function vanishing at `0`. -/
lemma ch07e_continuous_step :
    Continuous fun s : ℝ => ![1 / 6 - 1 / 2 * Real.exp (-2 * s) + 1 / 3 * Real.exp (-3 * s),
      1 / 2 - 1 / 2 * Real.exp (-2 * s)] := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero]; fun_prop
  · simp only [Fin.mk_one, cons_val_one, cons_val_zero]; fun_prop

/-- `l07:ex:complete` The system of `l07:ex:step` with `C = [1 0]`, `D = 1`, `t₀ = 0`,
`x₀ = (1, 1)`, `u ≡ 1`: the zero-input state is `e^{-2t}(1, 1)`, and
`y(t) = e^{-2t} + (1/6 - ½e^{-2t} + ⅓e^{-3t}) + 1 = 7/6 + ½e^{-2t} + ⅓e^{-3t}` (the three
terms being `Ce^{At}x₀`, `∫₀ᵗ Ce^{A(t-τ)}B dτ` and `Du(t)`); `y(0) = 7/6 + ½ + ⅓ = 2 = Cx₀ + D`;
`y(t) → 7/6 = C(-A⁻¹B) + D`.
DECISION: `y` is the approved `forcedOutput`; claims at `t ≥ 0`. For the last sentence ("`D`
is visible as the jump of `y` at `t = 0`: the state is continuous, the output is not") the
input before `0` is `0` (the unit step `uₛ` is `0` before `t = 0` by definition), so for
`t < 0` the state is the zero-input `e^{At}x₀` (`finalState`
with `uₛ`); then `x` is continuous at `0`, while `y` has left limit `Cx₀ = 1 ≠ y(0) = Cx₀ + D = 2`.
-/
theorem complete_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let D : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let u : ℝ → Fin 1 → ℝ := fun _ => ![1]
    let y : ℝ → ℝ := fun t => forcedOutput A B C D ![1, 1] u t 0
    (∀ t : ℝ, 0 ≤ t →
      expm A t *ᵥ ![1, 1] = Real.exp (-2 * t) • ![1, 1] ∧
      (C *ᵥ (expm A t *ᵥ ![1, 1])) 0 = Real.exp (-2 * t) ∧
      (∫ τ in (0)..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ))) 0 =
        1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t) ∧
      (D *ᵥ u t) 0 = 1 ∧
      y t = Real.exp (-2 * t) + (1 / 6 - 1 / 2 * Real.exp (-2 * t) +
        1 / 3 * Real.exp (-3 * t)) + 1 ∧
      y t = 7 / 6 + 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t)) ∧
    y 0 = 7 / 6 + 1 / 2 + 1 / 3 ∧ (7 / 6 + 1 / 2 + 1 / 3 : ℝ) = 2 ∧
    (C *ᵥ ![1, 1] + D *ᵥ ![1]) 0 = 2 ∧ IsUnit A.det ∧ Tendsto y atTop (𝓝 (7 / 6)) ∧
    (C *ᵥ (-(A⁻¹ *ᵥ (B *ᵥ ![1]))) + D *ᵥ ![1]) 0 = 7 / 6 ∧
    (let us : ℝ → Fin 1 → ℝ := fun t => if t < 0 then ![0] else ![1]
     let xs : ℝ → Fin 2 → ℝ := fun t => finalState A B t ![1, 1] us
     let ys : ℝ → ℝ := fun t => forcedOutput A B C D ![1, 1] us t 0
     (∀ t, t < 0 → xs t = expm A t *ᵥ ![1, 1]) ∧ ContinuousAt xs 0 ∧
     Tendsto ys (𝓝[<] 0) (𝓝 ((C *ᵥ ![1, 1]) 0)) ∧ (C *ᵥ ![1, 1]) 0 = 1 ∧ ys 0 = 2 ∧
     ¬ ContinuousAt ys 0) := by
  intro A B C D u y
  let G : ℝ → Fin 2 → ℝ := fun s =>
    ![1 / 6 - 1 / 2 * Real.exp (-2 * s) + 1 / 3 * Real.exp (-3 * s),
      1 / 2 - 1 / 2 * Real.exp (-2 * s)]
  have hG : ∀ t, (∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ u τ)) = G t := ch07e_step_integral
  have hG0 : G 0 = 0 := by ext i; fin_cases i <;> simp [G]; norm_num
  have hE : ∀ t : ℝ, expm A t *ᵥ ![1, 1] = Real.exp (-2 * t) • ![1, 1] := fun t => by
    rw [ch07e_expm_step]; ext i; fin_cases i <;> simp
  have hy : ∀ t, y t = 7 / 6 + 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t) :=
    fun t => by
      simp only [y, forcedOutput, finalState, hG, hE]
      simp [C, D, u, G]; ring
  have hAinv : A⁻¹ = !![-1 / 3, -1 / 6; 0, -1 / 2] :=
    inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A])
  refine ⟨fun t _ => ⟨hE t, ?_, ?_, by simp [D, u], ?_, hy t⟩, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]; simp [C]
  · rw [ch07e_integral_fin_one]
    have h := congrFun (hG t) 0
    simp only [u] at h ⊢
    rw [ch07e_integral_expm_apply] at h
    have hCw : ∀ w : Fin 2 → ℝ, (C *ᵥ w) 0 = w 0 := fun w => by simp [C, mulVec, dotProduct]
    simp only [hCw]
    rw [h]; simp [G]
  · rw [hy t]; ring
  · rw [hy 0]; norm_num
  · simp [C, D]; norm_num
  · simp [A, det_fin_two]
  · have h2 := ch07e_tendsto_exp (-2) (by norm_num)
    have h3 := ch07e_tendsto_exp (-3) (by norm_num)
    have := ((h2.const_mul (1 / 2)).const_add (7 / 6)).add (h3.const_mul (1 / 3))
    simp only [mul_zero, add_zero] at this
    exact this.congr fun t => (hy t).symm
  · rw [hAinv]; simp [C, D, B, vecHead, vecTail]; norm_num
  · intro us xs ys
    have hus : ∀ t, ∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ us τ) = G (max t 0) := by
      intro t
      rcases lt_or_ge t 0 with ht | ht
      · rw [max_eq_right ht.le, hG0, intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : Fin 2 → ℝ)),
          MeasureTheory.integral_zero,
          neg_zero]
        intro τ hτ
        simp [us, hτ.2, B]
      · rw [max_eq_left ht, ← hG t]
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [Set.uIcc_of_le ht] at hτ
        simp [us, u, not_lt.mpr hτ.1]
    have hxs : ∀ t, xs t = expm A t *ᵥ ![1, 1] + G (max t 0) := fun t => by
      simp only [xs, finalState, hus]
    have hxc : Continuous xs := by
      rw [show xs = fun t => expm A t *ᵥ ![1, 1] + G (max t 0) from funext hxs]
      exact ((continuous_expm A).matrix_mulVec continuous_const).add
        (ch07e_continuous_step.comp (continuous_id.max continuous_const))
    have hx00 : xs 0 0 = 1 := by rw [hxs, max_self, hG0, expm_zero]; simp
    have hys : ∀ t, ys t = xs t 0 + us t 0 := fun t => by
      simp [ys, forcedOutput, xs, C, D, dotProduct]
    have hys0 : ys 0 = 2 := by rw [hys, hx00]; norm_num [us]
    have hC : (C *ᵥ ![1, 1]) 0 = 1 := by simp [C]
    have hlim : Tendsto ys (𝓝[<] 0) (𝓝 ((C *ᵥ ![1, 1]) 0)) := by
      rw [hC, ← hx00]
      have h := ((continuous_apply 0).comp hxc).continuousAt (x := 0) |>.tendsto
      refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      rw [hys]; simp [us, ht]
    refine ⟨fun t ht => ?_, hxc.continuousAt, hlim, hC, hys0, fun hc => ?_⟩
    · rw [hxs, max_eq_right ht.le, hG0, add_zero]
    · have h := tendsto_nhds_unique hlim (hc.tendsto.mono_left nhdsWithin_le_nhds)
      rw [hC, hys0] at h
      norm_num at h

/-! ### 7.6 Changing state variables -/

/-- `l07:pro:cob` Let `P` be invertible, `z = Px`. If `x` satisfies `ẋ = Ax + Bu`, `y = Cx + Du`,
`x(t₀) = x₀`, then `ż = Âz + B̂u`, `y = Ĉz + D̂u`, `z(t₀) = Px₀` with `Â = PAP⁻¹`, `B̂ = PB`,
`Ĉ = CP⁻¹`, `D̂ = D`; conversely, if `z` satisfies the transformed equations, `x = P⁻¹z`
satisfies the original ones; and `𝒮̂(t₀, Px₀, u) = 𝒮(t₀, x₀, u)` for every `t₀`, `x₀`, `u`.
DECISION: solutions on `[t₀, ∞)` (`IsCTSolutionOn`), `u` piecewise continuous; the response
maps are the output formulas of `l07:thm:response`, compared at every `t ≥ t₀`. -/
theorem change_of_basis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (t₀ : ℝ) (u : ℝ → Fin m → ℝ)
    (hu : IsPiecewiseContinuous t₀ u) :
    let Ah := P * A * P⁻¹
    let Bh := P * B
    let Ch := C * P⁻¹
    let Dh := D
    (∀ (x₀ : Fin n → ℝ) (x : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ), IsCTSolutionOn A B t₀ u x →
      (∀ t, t₀ ≤ t → y t = C *ᵥ x t + D *ᵥ u t) → x t₀ = x₀ →
      IsCTSolutionOn Ah Bh t₀ u (fun t => P *ᵥ x t) ∧
      (∀ t, t₀ ≤ t → y t = Ch *ᵥ (P *ᵥ x t) + Dh *ᵥ u t) ∧ P *ᵥ x t₀ = P *ᵥ x₀) ∧
    (∀ (x₀ : Fin n → ℝ) (z : ℝ → Fin n → ℝ) (y : ℝ → Fin p → ℝ), IsCTSolutionOn Ah Bh t₀ u z →
      (∀ t, t₀ ≤ t → y t = Ch *ᵥ z t + Dh *ᵥ u t) → z t₀ = P *ᵥ x₀ →
      IsCTSolutionOn A B t₀ u (fun t => P⁻¹ *ᵥ z t) ∧
      (∀ t, t₀ ≤ t → y t = C *ᵥ (P⁻¹ *ᵥ z t) + D *ᵥ u t) ∧ P⁻¹ *ᵥ z t₀ = x₀) ∧
    ∀ (x₀ : Fin n → ℝ) (t : ℝ), t₀ ≤ t →
      Ch *ᵥ (expm Ah (t - t₀) *ᵥ (P *ᵥ x₀)) +
          (∫ τ in t₀..t, Ch *ᵥ (expm Ah (t - τ) *ᵥ (Bh *ᵥ u τ))) + Dh *ᵥ u t =
        C *ᵥ (expm A (t - t₀) *ᵥ x₀) +
          (∫ τ in t₀..t, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ))) + D *ᵥ u t :=
  LinearSystems.LTI.change_of_basis A B C D P hP t₀ u hu

/-- Helper (no book label, l07 examples): if `A² = -I` then `e^{At} = (cos t)I + (sin t)A`. -/
lemma ch07e_expm_rot (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A = -1) (t : ℝ) :
    expm A t = Real.cos t • (1 : Matrix (Fin n) (Fin n) ℝ) + Real.sin t • A := by
  refine ch07e_expm_eq_of_hasDerivAt A
    (fun s => Real.cos s • (1 : Matrix (Fin n) (Fin n) ℝ) + Real.sin s • A) (fun s => ?_)
    (by simp) t
  refine (((Real.hasDerivAt_cos s).smul_const (1 : Matrix (Fin n) (Fin n) ℝ)).add
    ((Real.hasDerivAt_sin s).smul_const A)).congr_deriv ?_
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA, Matrix.mul_one, smul_neg,
    neg_smul]
  abel

/-- Helper (no book label, l07 examples): the spectrum of a 2×2 matrix whose characteristic
quadratic `(μ - m₀₀)(μ - m₁₁) - m₀₁m₁₀` factors as `(μ - a)(μ - b)` is `{a, b}`. -/
lemma ch07e_spectrum_fin_two {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (a b : K)
    (h : ∀ μ, (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - a) * (μ - b)) :
    spectrum K M = {a, b} := by
  ext μ
  have hd : (algebraMap K (Matrix (Fin 2) (Fin 2) K) μ - M).det =
      (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 := by
    rw [Algebra.algebraMap_eq_smul_one, det_fin_two]; simp
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hd, h,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Helper (no book label, l07 examples): `e^{At} = [cos t sin t; -sin t cos t]` for
`A = [0 1; -1 0]`. -/
lemma ch07e_expm_rot2 (t : ℝ) :
    expm !![(0 : ℝ), 1; -1, 0] t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := by
  rw [ch07e_expm_rot _ (by ext i j; fin_cases i <;> fin_cases j <;> simp)]
  ext i j; fin_cases i <;> fin_cases j <;> simp

set_option linter.flexible false in
/-- `l07:ex:momentum` `mq̈ + kq = u`, `y = q`, `m = k = 2`, `x = (q, q̇)`: `A = [0 1; -1 0]`,
`B = (0, ½)`, `C = [1 0]`, `D = 0`; `z = (q, p)`, `p = 2q̇`, `z = Px`, `P = diag(1, 2)`;
`Â = [0 ½; -2 0]`, `B̂ = (0, 1)`, `Ĉ = [1 0]`, `D̂ = 0`, Hamilton's equations `q̇ = p/m`,
`ṗ = -kq + u`; both have `χ = λ² + 1`, eigenvalues `±i`, natural frequency `√(k/m) = 1`; both
have impulse response `½ sin t`; from `q(0) = 1`, `q̇(0) = 0` resp. `p(0) = 0` both give
`y(t) = cos t`; the `x`-trajectory is the circle `q² + q̇² = 1`, the `z`-trajectory the ellipse
`q² + p²/4 = 1`, the level set of the energy `½kq² + p²/(2m)`.
DECISION: the physical model as `↔` with the vector model (Ch. 5 convention); outputs and
trajectories with `u = 0` from the corresponding initial states `(1, 0)` and `P(1, 0) = (1, 0)`. -/
theorem momentum_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1 / 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let Ah : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; -2, 0]
    let Bh : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let Ch : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    (∀ y w : ℝ → ℝ, ((∀ t, HasDerivAt y (deriv y t) t) ∧
        ∀ t, ∃ a, HasDerivAt (deriv y) a t ∧ 2 * a + 2 * y t = w t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => w t) (fun t => ![y t, deriv y t])) ∧
    (∀ q v : ℝ, C *ᵥ ![q, v] = ![q] ∧ P *ᵥ ![q, v] = ![q, 2 * v]) ∧
    P = diagonal ![1, 2] ∧ IsUnit P.det ∧
    P * A * P⁻¹ = Ah ∧ P * B = Bh ∧ C * P⁻¹ = Ch ∧ D = 0 ∧
    (∀ q p w : ℝ, Ah *ᵥ ![q, p] + Bh *ᵥ ![w] = ![p / 2, -2 * q + w]) ∧
    A.charpoly = Polynomial.X ^ 2 + 1 ∧ Ah.charpoly = Polynomial.X ^ 2 + 1 ∧
    spectrum ℂ (toℂ A) = {Complex.I, -Complex.I} ∧
    spectrum ℂ (toℂ Ah) = {Complex.I, -Complex.I} ∧ Real.sqrt (2 / 2) = 1 ∧
    (∀ t : ℝ, C * expm A t * B = !![1 / 2 * Real.sin t] ∧
      Ch * expm Ah t * Bh = !![1 / 2 * Real.sin t]) ∧
    P *ᵥ ![1, 0] = ![1, 0] ∧
    (∀ t : ℝ, C *ᵥ (expm A t *ᵥ ![1, 0]) = ![Real.cos t] ∧
      Ch *ᵥ (expm Ah t *ᵥ ![1, 0]) = ![Real.cos t]) ∧
    (∀ t : ℝ, (expm A t *ᵥ ![1, 0]) 0 ^ 2 + (expm A t *ᵥ ![1, 0]) 1 ^ 2 = 1) ∧
    ∀ t : ℝ, (expm Ah t *ᵥ ![1, 0]) 0 ^ 2 + (expm Ah t *ᵥ ![1, 0]) 1 ^ 2 / 4 = 1 ∧
      1 / 2 * 2 * (expm Ah t *ᵥ ![1, 0]) 0 ^ 2 + (expm Ah t *ᵥ ![1, 0]) 1 ^ 2 / (2 * 2) =
        (expm Ah t *ᵥ ![1, 0]) 0 ^ 2 + (expm Ah t *ᵥ ![1, 0]) 1 ^ 2 / 4 := by
  intro A B C D P Ah Bh Ch
  have hE : ∀ t : ℝ, expm A t = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] :=
    ch07e_expm_rot2
  have hEh : ∀ t : ℝ, expm Ah t = !![Real.cos t, Real.sin t / 2; -2 * Real.sin t, Real.cos t] :=
    fun t => by
      rw [ch07e_expm_rot _ (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ah])]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ah] <;> ring
  have hPinv : P⁻¹ = !![1, 0; 0, 1 / 2] :=
    inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P])
  refine ⟨fun y w => ?_, fun q v => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, rfl, fun q p w => ?_, ?_, ?_,
    ?_, ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, fun t => ⟨?_, ?_⟩, fun t => ?_, fun t => ⟨?_, by ring⟩⟩
  · simp only [IsCTSolution, ch07e_hasDerivAt_vec2, forall_and]
    have h0 : ∀ t, (A *ᵥ ![y t, deriv y t] + B *ᵥ fun _ => w t) 0 = deriv y t := fun t => by
      simp [A, B]
    have h1 : ∀ t, (A *ᵥ ![y t, deriv y t] + B *ᵥ fun _ => w t) 1 = -y t + w t / 2 :=
      fun t => by simp [A, B]; ring
    simp only [h0, h1]
    refine and_congr_right fun _ => forall_congr' fun t => ⟨fun ⟨a, ha, h⟩ => ?_, fun h => ?_⟩
    · convert ha using 1; linarith
    · exact ⟨_, h, by ring⟩
  · ext i; fin_cases i; simp [C]
  · ext i; fin_cases i <;> simp [P]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  · simp [P, det_fin_two]
  · rw [hPinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [P, A, Ah, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, B, Bh, Matrix.mul_apply]
  · rw [hPinv]; ext i j; fin_cases i; fin_cases j <;> simp [C, Ch, Matrix.mul_apply]
  · ext i; fin_cases i
    · simp [Ah, Bh]; ring
    · simp [Ah, Bh]; ring
  · rw [charpoly_fin_two]; simp [A, trace_fin_two, det_fin_two]
  · rw [charpoly_fin_two]; simp [Ah, trace_fin_two, det_fin_two]
  · refine ch07e_spectrum_fin_two _ _ _ fun μ => ?_
    simp [toℂ, A]; linear_combination Complex.I_sq
  · refine ch07e_spectrum_fin_two _ _ _ fun μ => ?_
    simp [toℂ, Ah]; linear_combination Complex.I_sq
  · norm_num
  · rw [hE]; ext i j; fin_cases i; fin_cases j; simp [B, C, Matrix.mul_apply]; ring
  · rw [hEh]; ext i j; fin_cases i; fin_cases j; simp [Bh, Ch, Matrix.mul_apply]; ring
  · ext i; fin_cases i <;> simp [P]
  · rw [hE]; ext i; fin_cases i; simp [C, mulVec, dotProduct]
  · rw [hEh]; ext i; fin_cases i; simp [Ch, mulVec, dotProduct]
  · rw [hE]; simp [Real.cos_sq_add_sin_sq]
  · rw [hEh]; simp; nlinarith [Real.sin_sq_add_cos_sq t]

/-- `l07:thm:similarity` Let `Â = PAP⁻¹`, `P` invertible. Then `χ_Â(λ) = χ_A(λ)` for all `λ`;
consequently `A` and `Â` have the same eigenvalues with the same algebraic multiplicities, the
same trace and the same determinant.
DECISION: real `A`, `P`; `χ` equal as polynomials and at every complex `λ`; eigenvalues and
algebraic multiplicities over `ℂ` (`toℂ`). -/
theorem similarity_invariance (A P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    let Ah := P * A * P⁻¹
    Ah.charpoly = A.charpoly ∧
    (∀ lam : ℂ, (toℂ Ah).charpoly.eval lam = (toℂ A).charpoly.eval lam) ∧
    spectrum ℂ (toℂ Ah) = spectrum ℂ (toℂ A) ∧
    (∀ μ : ℂ, algMult (toℂ Ah) μ = algMult (toℂ A) μ) ∧
    Ah.trace = A.trace ∧ Ah.det = A.det :=
  LinearSystems.similarity_invariance A P hP

/-- `l07:pro:invariants` For `Â = PAP⁻¹`, `B̂ = PB`, `Ĉ = CP⁻¹`, `D̂ = D`:
(i) `e^{Ât} = Pe^{At}P⁻¹`, so the Jordan form, the modes and the geometric multiplicities of `Â`
are those of `A`; (ii) `Ĉe^{Ât}B̂ = Ce^{At}B`; (iii) `ĈÂᵏB̂ = CAᵏB` for every `k ≥ 0`; the
eigenvectors of `Â` are `Pv` for the eigenvectors `v` of `A`.
DECISION: `P` invertible (the context of l07:pro:cob); "the
same Jordan form" is: a Jordan matrix `J` is similar to `toℂ A` iff it is similar to `toℂ Â`; "the
same modes" (as in `l07:pro:modes`(iii)): for a list `μ` of the eigenvalues of `A` with repetition,
`μ` is also such a list for `Â`, and every entry of `e^{At}` and of `e^{Ât}` is a complex linear
combination of the same functions `tʲe^{μᵢt}`, `j < n`;
eigenvectors over `ℂ`. -/
theorem invariants (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) :
    let Ah := P * A * P⁻¹
    let Bh := P * B
    let Ch := C * P⁻¹
    (∀ t : ℝ, expm Ah t = P * expm A t * P⁻¹) ∧
    (∀ J : Matrix (Fin n) (Fin n) ℂ, IsJordanForm J →
      ((∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ toℂ A = M * J * M⁻¹) ↔
        ∃ M : Matrix (Fin n) (Fin n) ℂ, IsUnit M.det ∧ toℂ Ah = M * J * M⁻¹)) ∧
    (∀ mu : Fin n → ℂ, (toℂ A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) →
      (toℂ Ah).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i)) ∧
      ∀ a b : Fin n, (∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (expm A t a b : ℂ) =
          ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
        ∃ c : Fin n → Fin n → ℂ, ∀ t : ℝ, (expm Ah t a b : ℂ) =
          ∑ i, ∑ j : Fin n, c i j * (t : ℂ) ^ (j : ℕ) * Complex.exp (mu i * t)) ∧
    (∀ μ : ℂ, geoMult (toℂ Ah) μ = geoMult (toℂ A) μ) ∧
    (∀ t : ℝ, Ch * expm Ah t * Bh = C * expm A t * B) ∧
    (∀ k : ℕ, Ch * Ah ^ k * Bh = C * A ^ k * B) ∧
    ∀ (μ : ℂ) (v : Fin n → ℂ),
      toℂ A *ᵥ v = μ • v ↔ toℂ Ah *ᵥ (toℂ P *ᵥ v) = μ • (toℂ P *ᵥ v) :=
  LinearSystems.invariants A B C P hP

/-- `l07:pro:invariants` (part: by contrast) `‖z(t)‖₂ = ‖Px(t)‖₂` is in general different from
`‖x(t)‖₂` (the proof's witness: `P = diag(2, 1)`, `x = e₁`).
DECISION: "in general different" is: some invertible `P` and some `x` with `‖Px‖₂ ≠ ‖x‖₂`
(squared lengths as dot products), in dimension `2`. -/
theorem invariants_norm :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      IsUnit P.det ∧ (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≠ x ⬝ᵥ x := by
  refine ⟨!![2, 0; 0, 1], ![1, 0], ?_, ?_⟩
  · rw [det_fin_two_of]
    norm_num
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    norm_num

set_option linter.flexible false in
/-- `l07:ex:modal` `A = [-3 1; 0 -2]`, `B = (0, 1)`, `C = [1 0]`, `D = 0`: eigenvectors `(1, 0)`
for `-3` and `(1, 1)` for `-2`, `M = [1 1; 0 1]`, `P = M⁻¹ = [1 -1; 0 1]`, modal form
`Â = diag(-3, -2)`, `B̂ = (-1, 1)`, `Ĉ = [1 1]`, `D̂ = 0`; `ż₁ = -3z₁ - u`, `ż₂ = -2z₂ + u`; the
step response from `z(0) = 0` is `z₁ = -⅓(1 - e^{-3t})`, `z₂ = ½(1 - e^{-2t})`;
`y = z₁ + z₂ = 1/6 - ½e^{-2t} + ⅓e^{-3t}`, the first component of the step response of
`l07:ex:step`; `x = P⁻¹z = (z₁ + z₂, z₂)` reproduces the state; `χ_Â = (λ+3)(λ+2)
= λ² + 5λ + 6 = χ_A`; `ĈB̂ = 0 = CB`, `ĈÂB̂ = 3 - 2 = 1 = CAB`.
DECISION: the step input is the constant `1`; claims at `t ≥ 0`. -/
theorem modal_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 1; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
    let Ah : Matrix (Fin 2) (Fin 2) ℝ := !![-3, 0; 0, -2]
    let Bh : Matrix (Fin 2) (Fin 1) ℝ := !![-1; 1]
    let Ch : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let u : ℝ → Fin 1 → ℝ := fun _ => ![1]
    let z : ℝ → Fin 2 → ℝ := fun t => finalState Ah Bh t 0 u
    A *ᵥ ![1, 0] = (-3 : ℝ) • ![1, 0] ∧ A *ᵥ ![1, 1] = (-2 : ℝ) • ![1, 1] ∧
    P = M⁻¹ ∧ P * A * P⁻¹ = Ah ∧ P * B = Bh ∧ C * P⁻¹ = Ch ∧ D = 0 ∧
    (∀ (w : Fin 2 → ℝ) (v : ℝ), Ah *ᵥ w + Bh *ᵥ ![v] = ![-3 * w 0 - v, -2 * w 1 + v]) ∧
    (∀ t : ℝ, 0 ≤ t →
      z t = ![-(1 / 3) * (1 - Real.exp (-3 * t)), 1 / 2 * (1 - Real.exp (-2 * t))] ∧
      (Ch *ᵥ z t) 0 = z t 0 + z t 1 ∧
      z t 0 + z t 1 = 1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t) ∧
      (Ch *ᵥ z t) 0 = finalState A B t 0 u 0 ∧
      P⁻¹ *ᵥ z t = ![z t 0 + z t 1, z t 1] ∧ P⁻¹ *ᵥ z t = finalState A B t 0 u) ∧
    Ah.charpoly = (Polynomial.X + Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) ∧
    (Polynomial.X + Polynomial.C 3) * (Polynomial.X + Polynomial.C 2) =
      (Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 6 : Polynomial ℝ) ∧
    Ah.charpoly = A.charpoly ∧
    Ch * Bh = 0 ∧ C * B = 0 ∧ Ch * Ah * Bh = !![3 - 2] ∧ (!![3 - 2] : Matrix (Fin 1) (Fin 1) ℝ) =
      !![1] ∧ C * A * B = !![1] := by
  intro A B C D M P Ah Bh Ch u z
  have hPinv : P⁻¹ = M := inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [P, M])
  have hEh : ∀ s : ℝ, expm Ah s = !![Real.exp (-3 * s), 0; 0, Real.exp (-2 * s)] := fun s => by
    rw [ch07e_expm_two_modes Ah !![1, 0; 0, 0] !![0, 0; 0, 1] (-3) (-2)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Ah])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Ah])]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hz : ∀ t, z t = ![-(1 / 3) * (1 - Real.exp (-3 * t)), 1 / 2 * (1 - Real.exp (-2 * t))] := by
    intro t
    have h0 : ∀ τ, (expm Ah (t - τ) *ᵥ (Bh *ᵥ ![1])) 0 = -Real.exp (-3 * (t - τ)) := fun τ => by
      rw [hEh]; simp [Bh, mulVec, dotProduct]
    have h1 : ∀ τ, (expm Ah (t - τ) *ᵥ (Bh *ᵥ ![1])) 1 = Real.exp (-2 * (t - τ)) := fun τ => by
      rw [hEh]; simp [Bh, mulVec, dotProduct]
    simp only [z, finalState, u, mulVec_zero, zero_add]
    ext i; fin_cases i
    · simp only [Fin.zero_eta, ch07e_integral_expm_apply, h0]
      rw [intervalIntegral.integral_neg, ch07e_integral_exp_sub _ (by norm_num)]
      simp; ring
    · simp only [Fin.mk_one, ch07e_integral_expm_apply, h1]
      rw [ch07e_integral_exp_sub _ (by norm_num)]
      simp; ring
  have hx : ∀ t, finalState A B t 0 u =
      ![1 / 6 - 1 / 2 * Real.exp (-2 * t) + 1 / 3 * Real.exp (-3 * t),
        1 / 2 - 1 / 2 * Real.exp (-2 * t)] := fun t => by
    simp only [finalState, u, mulVec_zero, zero_add]
    exact ch07e_step_integral t
  refine ⟨?_, ?_, (inv_eq_left_inv ?_).symm, ?_, ?_, ?_, rfl, fun w v => ?_, fun t _ => ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [A]
  · ext i; fin_cases i <;> norm_num [A]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, M]
  · rw [hPinv]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, A, M, Ah, Matrix.mul_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, B, Bh, Matrix.mul_apply]
  · rw [hPinv]; ext i j; fin_cases i; fin_cases j <;> simp [C, M, Ch, Matrix.mul_apply]
  · ext i; fin_cases i
    · simp [Ah, Bh, vecHead]; ring
    · simp [Ah, Bh, vecHead, vecTail]
  · rw [hz t, hx t, hPinv]
    refine ⟨rfl, by simp [Ch], by simp; ring, by simp [Ch]; ring,
      by ext i; fin_cases i <;> simp [M], by ext i; fin_cases i <;> simp [M] <;> ring⟩
  · rw [charpoly_fin_two]; simp [Ah, trace_fin_two, det_fin_two, map_ofNat]; ring
  · simp only [map_ofNat]; ring
  · rw [charpoly_fin_two, charpoly_fin_two]; simp [Ah, A, trace_fin_two, det_fin_two]
  · ext i j; fin_cases i; fin_cases j; simp [Ch, Bh]
  · ext i j; fin_cases i; fin_cases j; simp [C, B]
  · ext i j; fin_cases i; fin_cases j; simp [Ch, Ah, Bh, Matrix.mul_apply]; norm_num
  · norm_num
  · ext i j; fin_cases i; fin_cases j; simp [C, A, B, Matrix.mul_apply]

/-! ### 7.7 Sampled-data systems -/

/-- `l07:def:zoh` Let `T > 0` be the sampling period. A signal `x` is sampled at `kT`,
`k = 0, 1, 2, …`, producing `x(kT)`; an input `u` is generated by a zero-order hold from the
sequence `u(kT)` if `u(t) = u(kT)` for `kT ≤ t < (k+1)T`.
DECISION: the sampled sequence is `fun k : ℕ => x (k * T)` (no definition needed). -/
theorem zoh_spec {ι : Type*} (T : ℝ) (hT : 0 < T) (u : ℝ → ι → ℝ) :
    IsZOH T u ↔ ∀ k : ℕ, ∀ t, k * T ≤ t → t < (k + 1) * T → u t = u (k * T) :=
  LinearSystems.zoh_spec T hT u

/-- `l07:thm:sampled` If `ẋ = Ax + Bu`, `y = Cx + Du` is driven by a zero-order-hold input with
sampling period `T`, the samples satisfy the discrete-time LTI system
`x((k+1)T) = A_d x(kT) + B_d u(kT)`, `y(kT) = C_d x(kT) + D_d u(kT)`, `k = 0, 1, 2, …`, with
`A_d = e^{AT}`, `B_d = ∫₀ᵀ e^{As}B ds`, `C_d = C`, `D_d = D`.
DECISION: `T > 0` (l07:def:zoh); initial time `0`; `x` a solution on `[0, ∞)`
(`IsCTSolutionOn`), `y = Cx + Du` on `[0, ∞)`; the standing piecewise-continuity of `u` is kept
as a hypothesis (it follows from the hold). -/
theorem sampled (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) (T : ℝ) (hT : 0 < T)
    (u : ℝ → Fin m → ℝ) (hzoh : IsZOH T u) (hu : IsPiecewiseContinuous 0 u)
    (x : ℝ → Fin n → ℝ) (hx : IsCTSolutionOn A B 0 u x) (y : ℝ → Fin p → ℝ)
    (hy : ∀ t, 0 ≤ t → y t = C *ᵥ x t + D *ᵥ u t) :
    IsDTSolution (fun _ => expm A T) (fun _ => sampledB A B T) (fun k : ℕ => u (k * T))
      (fun k : ℕ => x (k * T)) ∧
    (∀ k : ℕ, x ((k + 1) * T) = expm A T *ᵥ x (k * T) + sampledB A B T *ᵥ u (k * T)) ∧
    ∀ k : ℕ, y (k * T) = C *ᵥ x (k * T) + D *ᵥ u (k * T) :=
  LinearSystems.sampled A B C D T hT u hzoh hu x hx y hy

/-- `l07:pro:Bd` With `A_d = e^{AT}`, `B_d = ∫₀ᵀ e^{As}B ds`: (i) `B_d = ∑ₖ AᵏT^{k+1}/(k+1)! B
= (TI + T²/2! A + T³/3! A² + ⋯)B`; (ii) if `A` is invertible, `B_d = A⁻¹(e^{AT} - I)B
= (e^{AT} - I)A⁻¹B`; (iii) for every `A`, `exp([A B; 0 0]T) = [A_d B_d; 0 I]` (zero blocks
`m × n`, `m × m`).
DECISION: `T > 0` (the sampling period); series in the matrix topology; the block matrix is
`Matrix.fromBlocks` indexed by `Fin n ⊕ Fin m`, its exponential `NormedSpace.exp`. -/
theorem sampledB_formulas (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T : ℝ) (hT : 0 < T) :
    HasSum (fun k : ℕ => ((T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * B)
      (sampledB A B T) ∧
    (∃ S : Matrix (Fin n) (Fin n) ℝ,
      HasSum (fun k : ℕ => (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) S ∧
      sampledB A B T = S * B) ∧
    (IsUnit A.det → sampledB A B T = A⁻¹ * (expm A T - 1) * B ∧
      sampledB A B T = (expm A T - 1) * A⁻¹ * B) ∧
    NormedSpace.exp (T • Matrix.fromBlocks A B (0 : Matrix (Fin m) (Fin n) ℝ)
        (0 : Matrix (Fin m) (Fin m) ℝ)) =
      Matrix.fromBlocks (expm A T) (sampledB A B T) 0 1 :=
  LinearSystems.sampledB_formulas A B T hT

/-- Helper (no book label, l07:ex:doubleint): if `A² = 0` then `e^{At} = I + tA`. -/
lemma ch07e_expm_sq_zero (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A = 0) (t : ℝ) :
    expm A t = 1 + t • A := by
  refine ch07e_expm_eq_of_hasDerivAt A (fun s => 1 + s • A) (fun s => ?_) (by simp) t
  refine (((hasDerivAt_id s).smul_const A).const_add 1).congr_deriv ?_
  rw [Matrix.mul_add, Matrix.mul_smul, hA, smul_zero, add_zero, Matrix.mul_one, one_smul]

/-- Helper (no book label, l07:ex:doubleint): if `A³ = 0` then `e^{At} = I + tA + (t²/2)A²`. -/
lemma ch07e_expm_cube_zero (A : Matrix (Fin n) (Fin n) ℝ) (hA : A * (A * A) = 0) (t : ℝ) :
    expm A t = 1 + t • A + (t ^ 2 / 2) • (A * A) := by
  refine ch07e_expm_eq_of_hasDerivAt A (fun s => 1 + s • A + (s ^ 2 / 2) • (A * A))
    (fun s => ?_) (by simp) t
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
    simpa using ((hasDerivAt_pow 2 s).div_const 2)
  refine ((((hasDerivAt_id s).smul_const A).const_add 1).add (h2.smul_const (A * A))).congr_deriv
    ?_
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA, smul_zero, add_zero,
    Matrix.mul_one, one_smul]

set_option linter.flexible false in
/-- `l07:ex:doubleint` The cart `q̈ = u`, `x = (q, q̇)`, `A = [0 1; 0 0]`, `B = (0, 1)`: `A² = 0`,
`A_d = I + AT = [1 T; 0 1]`, `B_d = (TI + (T²/2)A)B = (T²/2, T)`; `A` is singular (so (ii) of
l07:pro:Bd does not apply); `[A B; 0 0]` is `N = [0 1 0; 0 0 1; 0 0 0]`, `NT` is nilpotent with
`e^{NT} = [1 T T²/2; 0 1 T; 0 0 1]`, whose top right `2 × 1` block is `B_d`; the sampled system
is `q((k+1)T) = q(kT) + Tq̇(kT) + (T²/2)u(kT)`, `q̇((k+1)T) = q̇(kT) + Tu(kT)`.
DECISION: `T > 0`; the cart model as `↔` with the vector model; the block matrix reindexed to
`Fin 3` by `finSumFinEquiv`. -/
theorem doubleint_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let N : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    (∀ y w : ℝ → ℝ, ((∀ t, HasDerivAt y (deriv y t) t) ∧ ∀ t, HasDerivAt (deriv y) (w t) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => w t) (fun t => ![y t, deriv y t])) ∧
    A ^ 2 = 0 ∧ ¬ IsUnit A.det ∧
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A B (0 : Matrix (Fin 1) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)) = N ∧
    ∀ T : ℝ, 0 < T →
      expm A T = 1 + T • A ∧ 1 + T • A = !![1, T; 0, 1] ∧
      sampledB A B T = (T • 1 + (T ^ 2 / 2) • A) * B ∧
      (T • 1 + (T ^ 2 / 2) • A) * B = !![T ^ 2 / 2; T] ∧
      IsNilpotent (T • N) ∧ expm N T = !![1, T, T ^ 2 / 2; 0, 1, T; 0, 0, 1] ∧
      sampledB A B T = !![expm N T 0 2; expm N T 1 2] ∧
      ∀ q v w : ℝ, expm A T *ᵥ ![q, v] + sampledB A B T *ᵥ ![w] =
        ![q + T * v + T ^ 2 / 2 * w, v + T * w] := by
  intro A B N
  have hA2 : A * A = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hN3 : N * (N * N) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_three]
  have hE : ∀ s : ℝ, expm A s = !![1, s; 0, 1] := fun s => by
    rw [ch07e_expm_sq_zero A hA2]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hEN : ∀ s : ℝ, expm N s = !![1, s, s ^ 2 / 2; 0, 1, s; 0, 0, 1] := fun s => by
    rw [ch07e_expm_cube_zero N hN3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hS : ∀ T : ℝ, sampledB A B T = !![T ^ 2 / 2; T] := fun T => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampledB, hE, B, Matrix.mul_apply, integral_id]
  refine ⟨fun y w => ?_, by rw [sq]; exact hA2, by simp [A, det_fin_two], ?_, fun T _ => ?_⟩
  · simp only [IsCTSolution, ch07e_hasDerivAt_vec2, forall_and]
    have h0 : ∀ t, (A *ᵥ ![y t, deriv y t] + B *ᵥ fun _ => w t) 0 = deriv y t := fun t => by
      simp [A, B]
    have h1 : ∀ t, (A *ᵥ ![y t, deriv y t] + B *ᵥ fun _ => w t) 1 = w t := fun t => by
      simp [A, B]
    simp only [h0, h1]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · refine ⟨ch07e_expm_sq_zero A hA2 T, ?_, ?_, ?_, ⟨3, ?_⟩, hEN T, ?_, fun q v w => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
    · rw [smul_pow, show N ^ 3 = N * (N * N) by rw [pow_succ', sq], hN3, smul_zero]
    · rw [hS, hEN]; ext i j; fin_cases i <;> fin_cases j <;> simp
    · rw [hE, hS]; ext i; fin_cases i <;> simp <;> ring

/-- `l07:ex:doubleint` (part: every nilpotent `A`) For every nilpotent `A` the sampled matrices
are polynomials in `T`, and `A_d` has the repeated eigenvalue `e^{0·T} = 1`.
DECISION: "polynomials in `T`" is the terminating series (powers below `n`, since `Aⁿ = 0`);
"repeated eigenvalue `1`" is `χ_{A_d} = (X - 1)ⁿ`; `T > 0`. -/
theorem doubleint_example_nilpotent (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hA : IsNilpotent A) (T : ℝ) (hT : 0 < T) :
    expm A T = ∑ k ∈ Finset.range n, (T ^ k / (k.factorial : ℝ)) • A ^ k ∧
    sampledB A B T =
      (∑ k ∈ Finset.range n, (T ^ (k + 1) / ((k + 1).factorial : ℝ)) • A ^ k) * B ∧
    (expm A T).charpoly = (Polynomial.X - Polynomial.C 1) ^ n :=
  LinearSystems.doubleint_example_nilpotent A B hA T hT

set_option linter.flexible false in
/-- `l07:ex:sampledosc` `A = [0 1; -1 0]`, `B = (0, 1)`: `e^{As} = [cos s sin s; -sin s cos s]`,
`A_d = [cos T sin T; -sin T cos T]`, `B_d = ∫₀ᵀ (sin s, cos s) ds = (1 - cos T, sin T)`; check by
l07:pro:Bd(ii): `A⁻¹ = [0 -1; 1 0]`, `A⁻¹(e^{AT} - I)B = [0 -1; 1 0](sin T, cos T - 1)
= (1 - cos T, sin T)`; the eigenvalues of `A_d` are `e^{±iT}`, on the unit circle; for
`T = 2π`, `A_d = I` and `B_d = 0`.
DECISION: `T > 0`. -/
theorem sampledosc_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    (∀ s : ℝ, expm A s = !![Real.cos s, Real.sin s; -Real.sin s, Real.cos s]) ∧
    IsUnit A.det ∧ A⁻¹ = !![0, -1; 1, 0] ∧
    ∀ T : ℝ, 0 < T →
      expm A T = !![Real.cos T, Real.sin T; -Real.sin T, Real.cos T] ∧
      sampledB A B T = !![(∫ s in (0)..T, Real.sin s); (∫ s in (0)..T, Real.cos s)] ∧
      sampledB A B T = !![1 - Real.cos T; Real.sin T] ∧
      A⁻¹ * (expm A T - 1) * B =
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![Real.sin T; Real.cos T - 1] ∧
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![Real.sin T; Real.cos T - 1] =
        !![1 - Real.cos T; Real.sin T] ∧
      spectrum ℂ (toℂ (expm A T)) =
        {Complex.exp (Complex.I * T), Complex.exp (-Complex.I * T)} ∧
      ‖Complex.exp (Complex.I * T)‖ = 1 ∧ ‖Complex.exp (-Complex.I * T)‖ = 1 ∧
      (T = 2 * Real.pi → expm A T = 1 ∧ sampledB A B T = 0) := by
  intro A B
  have hE : ∀ s : ℝ, expm A s = !![Real.cos s, Real.sin s; -Real.sin s, Real.cos s] :=
    ch07e_expm_rot2
  have hinv : A⁻¹ = !![0, -1; 1, 0] :=
    inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [A])
  have hS1 : ∀ T : ℝ,
      sampledB A B T = !![(∫ s in (0)..T, Real.sin s); (∫ s in (0)..T, Real.cos s)] := by
    intro T
    ext i j; fin_cases i <;> fin_cases j <;> simp [sampledB, hE, B, Matrix.mul_apply]
  have hS2 : ∀ T : ℝ, sampledB A B T = !![1 - Real.cos T; Real.sin T] := by
    intro T
    rw [hS1, integral_sin, integral_cos]
    simp
  refine ⟨hE, by simp [A, det_fin_two], hinv, fun T _ => ⟨hE T, hS1 T, hS2 T, ?_, ?_, ?_, ?_, ?_,
    fun hT => ⟨?_, ?_⟩⟩⟩
  · rw [hinv, hE]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hE]
    refine ch07e_spectrum_fin_two _ _ _ fun μ => ?_
    simp only [toℂ, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
      cons_val_fin_one, Complex.ofReal_neg]
    have hc : (Real.cos T : ℂ) =
        (Complex.exp (Complex.I * T) + Complex.exp (-Complex.I * T)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]; ring_nf
    have hs : (Real.sin T : ℂ) =
        (Complex.exp (-Complex.I * T) - Complex.exp (Complex.I * T)) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]; ring_nf
    rw [hc, hs]
    linear_combination ((Complex.exp (Complex.I * T) ^ 2 + Complex.exp (-Complex.I * T) ^ 2) / 4 -
      Complex.exp (Complex.I * T) * Complex.exp (-Complex.I * T) / 2) * Complex.I_sq
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I T
  · rw [show -Complex.I * (T : ℂ) = ((-T : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  · rw [hE, hT]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [hS2, hT]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `l07:pro:sampledeig` If `A` has eigenvalues `λ₁, …, λₙ` with multiplicity, then
`A_d = e^{AT}` has eigenvalues `e^{λ₁T}, …, e^{λₙT}`; in particular `Re λᵢ < 0` iff
`|e^{λᵢT}| < 1`, for every `T > 0`.
DECISION: eigenvalues with multiplicity as `χ = ∏ (X - μᵢ)` over `ℂ` (`conv-eigenvalue-lists`);
`T > 0` (the sampling period) for both claims. -/
theorem sampled_eig (A : Matrix (Fin n) (Fin n) ℝ) (mu : Fin n → ℂ)
    (hmu : (toℂ A).charpoly = ∏ i, (Polynomial.X - Polynomial.C (mu i))) (T : ℝ)
    (hT : 0 < T) :
    (toℂ (expm A T)).charpoly = ∏ i, (Polynomial.X - Polynomial.C (Complex.exp (mu i * T))) ∧
    ∀ i, ((mu i).re < 0 ↔ ‖Complex.exp (mu i * T)‖ < 1) :=
  LinearSystems.sampled_eig A mu hmu T hT

/-- Helper (no book label, l07 examples): `e^{[a]t} = [e^{at}]`. -/
lemma ch07e_expm_scalar (a t : ℝ) : expm !![a] t = !![Real.exp (a * t)] := by
  rw [ch07e_expm_two_modes !![a] 1 0 a 0 (by simp) (by ext i j; fin_cases i; fin_cases j; simp)
    (by simp)]
  ext i j; fin_cases i; fin_cases j; simp

/-- Helper (no book label, l07:ex:sampledrc): `|e^x - 1 - x| ≤ x²` near `0`, as a big-O. -/
lemma ch07e_exp_neg_isBigO :
    (fun T : ℝ => Real.exp (-T) - 1 - -T) =O[𝓝 0] (fun T => T ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with T hT
  rw [Metric.mem_ball, dist_zero_right] at hT
  have h := Real.abs_exp_sub_one_sub_id_le (x := -T) (by rw [abs_neg]; exact hT.le)
  simpa [Real.norm_eq_abs] using h

/-- `l07:ex:sampledrc` `ẋ = -x + u`: `A_d = e^{-T}`, `B_d = ∫₀ᵀ e^{-s} ds = 1 - e^{-T}`, the sampled
model `x((k+1)T) = e^{-T}x(kT) + (1 - e^{-T})u(kT)`; for `T = ln 2` it is
`½x(kT) + ½u(kT)`: each period the state moves halfway from its value to the input; for short
periods `e^{-T} ≈ 1 - T`, `1 - e^{-T} ≈ T`, the Euler model `x(kT) + T(-x(kT) + u(kT))`.
DECISION: scalars are `Fin 1` matrices; `T > 0`; "`≈` for short periods" is `O(T²)` as
`T → 0`. -/
theorem sampledrc_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![-1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    (∀ T : ℝ, 0 < T →
      expm A T = !![Real.exp (-T)] ∧ sampledB A B T = !![(∫ s in (0)..T, Real.exp (-s))] ∧
      (∫ s in (0)..T, Real.exp (-s)) = 1 - Real.exp (-T) ∧
      (∀ x w : ℝ, expm A T *ᵥ ![x] + sampledB A B T *ᵥ ![w] =
        ![Real.exp (-T) * x + (1 - Real.exp (-T)) * w]) ∧
      (T = Real.log 2 → Real.exp (-T) = 1 / 2 ∧ 1 - Real.exp (-T) = 1 / 2)) ∧
    (∀ x w : ℝ, 1 / 2 * x + 1 / 2 * w = x + 1 / 2 * (w - x)) ∧
    (fun T : ℝ => Real.exp (-T) - (1 - T)) =O[𝓝 0] (fun T => T ^ 2) ∧
    (fun T : ℝ => (1 - Real.exp (-T)) - T) =O[𝓝 0] (fun T => T ^ 2) ∧
    ∀ T x w : ℝ, x + T * (-x + w) = (1 - T) * x + T * w := by
  intro A B
  have hE : ∀ T : ℝ, expm A T = !![Real.exp (-T)] := fun T => by
    rw [ch07e_expm_scalar]; simp
  have hI : ∀ T : ℝ, (∫ s in (0)..T, Real.exp (-s)) = 1 - Real.exp (-T) := fun T => by
    have h := ch07e_integral_exp_mul (-1) (by norm_num) 0 T
    simp only [neg_mul, one_mul, mul_zero, Real.exp_zero] at h
    rw [h]; ring
  have hS : ∀ T : ℝ, sampledB A B T = !![(∫ s in (0)..T, Real.exp (-s))] := fun T => by
    ext i j; fin_cases i; fin_cases j
    simp [sampledB, hE, A, B]
  refine ⟨fun T _ => ⟨hE T, hS T, hI T, fun x w => ?_, fun hT => ?_⟩, fun x w => by ring,
    ?_, ?_, fun T x w => by ring⟩
  · rw [hE, hS, hI]
    ext i; fin_cases i; simp; ring
  · rw [hT, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  · exact ch07e_exp_neg_isBigO.congr_left fun T => by ring
  · exact ch07e_exp_neg_isBigO.neg_left.congr_left fun T => by ring

/-- `l07:ex:sampledrc` (part: general) `A_d = I + AT + O(T²)` and `B_d = TB + O(T²)` as `T → 0`
(from l07:pro:Bd(i)).
DECISION: `O(T²)` as `T → 0`, entrywise. -/
theorem sampledrc_example_general (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (∀ i j, (fun T : ℝ => (expm A T - 1 - T • A) i j) =O[𝓝 0] (fun T => T ^ 2)) ∧
    ∀ i j, (fun T : ℝ => (sampledB A B T - T • B) i j) =O[𝓝 0] (fun T => T ^ 2) :=
  LinearSystems.sampledrc_example_general A B

/-- Helper (no book label, l07 examples): a derivative of `t ↦ (f t)` in `ℝ¹`. -/
lemma ch07e_hasDerivAt_vec1 (f : ℝ → ℝ) (v : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ![f s]) v t ↔ HasDerivAt f (v 0) t := by
  rw [hasDerivAt_pi]
  refine ⟨fun h => by simpa using h 0, fun h i => ?_⟩
  fin_cases i; simpa using h

/-- Helper (no book label, l07:ex:cruise): `0.9048374 < e^{-0.1} < 0.90483742`. -/
lemma ch07e_exp_neg_tenth : 0.9048374 < Real.exp (-0.1) ∧ Real.exp (-0.1) < 0.90483742 := by
  have h := Real.exp_bound (x := -0.1) (by norm_num [abs_of_neg]) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- `l07:ex:cruise` Speed only: `Mv̇ = -cv + u`, `M = 1500`, `c = 150`, so
`v̇ = -0.1v + u/1500`; `T = 1`: `A_d = e^{-0.1} ≈ 0.9048`, `B_d = ((1 - e^{-0.1})/0.1)(1/1500)
≈ 6.344 × 10⁻⁴`; the plant `v((k+1)T) = 0.9048 v(kT) + 0.000634 u(kT)`: each second the speed
loses about `9.5%` of itself and gains about `0.63` mm/s per newton; the equilibrium under a
constant `u` is `v = B_d u/(1 - A_d) = u/150`, the continuous-time `u/c`; the Euler
approximation `A_E = 0.9`, `B_E = 6.667 × 10⁻⁴` is off by about `0.5%` in `A` and `5%` in `B`;
the time constant is `M/c = 10` s.
DECISION: `Mv̇ = -cv + u` is `v̇ = (-cv + u)/M` (Ch. 5); "`≈ v`" is `|· - v|` below half a unit in
the last printed digit; "about `x%`" is the relative error `|Euler - exact|/exact` within half a
unit of the last printed digit of `x`; `B_d` in m/s per newton, so `0.63` mm/s is `1000 B_d`;
Euler is `A_E = 1 + AT`, `B_E = TB`. -/
theorem cruise_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![-0.1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 1500]
    let Ad : ℝ := Real.exp (-0.1)
    let Bd : ℝ := (1 - Real.exp (-0.1)) / 0.1 * (1 / 1500)
    (∀ v w : ℝ → ℝ, (∀ t, HasDerivAt v ((-150 * v t + w t) / 1500) t) ↔
      IsCTSolution (fun _ => A) (fun _ => B) (fun t _ => w t) (fun t => ![v t])) ∧
    (150 : ℝ) / 1500 = 0.1 ∧
    expm A 1 = !![Ad] ∧ sampledB A B 1 = !![Bd] ∧
    |Ad - 0.9048| < 0.00005 ∧ |Bd - 6.344e-4| < 0.00000005 ∧
    |Bd - 0.000634| < 0.0000005 ∧
    |(1 - Ad) - 0.095| < 0.0005 ∧ |1000 * Bd - 0.63| < 0.005 ∧
    (∀ w : ℝ, Bd * w / (1 - Ad) = w / 150 ∧ Ad * (w / 150) + Bd * w = w / 150 ∧
      -0.1 * (w / 150) + w / 1500 = 0) ∧
    (1 + (-0.1) * 1 : ℝ) = 0.9 ∧ |1 * (1 / 1500 : ℝ) - 6.667e-4| < 0.00000005 ∧
    |(Ad - 0.9) / Ad - 0.005| < 0.0005 ∧ |(1 / 1500 - Bd) / Bd - 0.05| < 0.005 ∧
    (1500 : ℝ) / 150 = 10 := by
  intro A B Ad Bd
  obtain ⟨hlo, hhi⟩ := ch07e_exp_neg_tenth
  have hAd : Ad = Real.exp (-0.1) := rfl
  have hBd : Bd = (1 - Ad) / 150 := by simp only [Bd, hAd]; ring
  have hE : ∀ s : ℝ, expm A s = !![Real.exp (-0.1 * s)] := fun s => ch07e_expm_scalar _ s
  have hint : ∀ s : ℝ, (expm A s * B) 0 0 = Real.exp (-0.1 * s) * (1 / 1500) := fun s => by
    rw [hE]; simp [B]
  have hpos : 0 < 1 - Ad := by rw [hAd]; linarith
  refine ⟨fun v w => ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w => ⟨?_, ?_, by ring⟩,
    by norm_num, by norm_num [abs_lt], ?_, ?_, by norm_num⟩
  · simp only [IsCTSolution, ch07e_hasDerivAt_vec1]
    refine forall_congr' fun t => ?_
    have : (A *ᵥ ![v t] + B *ᵥ fun _ => w t) 0 = (-150 * v t + w t) / 1500 := by
      simp [A, B, dotProduct]; ring
    rw [this]
  · rw [hE, mul_one]
  · ext i j; fin_cases i; fin_cases j
    have h := ch07e_integral_exp_mul (-0.1) (by norm_num) 0 1
    simp only [sampledB, of_apply]
    rw [show (fun s => (expm A s * B) ((⟨0, by norm_num⟩ : Fin 1)) ((⟨0, by norm_num⟩ : Fin 1)))
      = fun s => Real.exp (-0.1 * s) * (1 / 1500) from funext hint,
      intervalIntegral.integral_mul_const, h]
    simp only [Bd]
    norm_num
    ring
  · rw [abs_lt]; constructor <;> linarith
  · rw [hBd, abs_lt]; constructor <;> linarith
  · rw [hBd, abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [hBd, abs_lt]; constructor <;> linarith
  · rw [hBd]; field_simp
  · rw [hBd]; ring
  · have hA0 : 0 < Ad := by rw [hAd]; positivity
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hA0, div_lt_iff₀ hA0]
    constructor <;> nlinarith
  · have hB0 : 0 < Bd := by rw [hBd]; positivity
    rw [hBd] at hB0 ⊢
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hB0, div_lt_iff₀ hB0]
    constructor <;> nlinarith

end LinearSystemsBook.Ch07

/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import LinearSystemsBook.Ch15
import LinearSystems.Structure.Realization
import LinearSystems.Structure.BalancedTruncation
import LinearSystems.Stability.BIBO

/-!
# Chapter 16 — Realization and Model Reduction

Every mathematical assertion inside a labeled result
of Ch. 16 has a Lean statement. DECISION: `truncation_lower_bound` requires a
nonzero input (`0 < ∫ u ⬝ u`). The book states l16:thm:errorbound without proof; both bounds are
proved, not just cited: `truncation_error_bound` and `truncation_lower_bound`.

Every result is proved. Every declaration carries its book label, a part note where one result maps
to several declarations, and its DECISIONs.

Standing assumption `l16:standing:848`: in §16.4–16.6 (`l16:pro:transform` through
`l16:ex:decoupledhsv`) `A` is Hurwitz, and `W_c`, `W_o` are the infinite-horizon Gramians
`gramianInf A B`, `obsGramianInf A C`; every general declaration in that range carries
`IsHurwitz A`, every example fixes a Hurwitz `A`.

Conventions (approved for Ch. 13–15): "controllable" without a horizon is
`∀ T, 0 < T → ControllableOn A B T`, "observable" is `∀ T, 0 < T → ObservableOn A C T`;
eigenvalues are `spectrum ℂ (toℂ A)`; Euclidean quantities are dot products. Block Hankel,
observability and controllability matrices index rows by `(block, row)` and columns by
`(block, column)`; in the scalar examples they are read as arrays through `submatrix`. Hankel
singular values are indexed from `0`: the book's `σᵢ` is `σ (i - 1)`.

The dictionary definitions these use (`IsRealization`, `markov`, `hankel`, `hankelShift`,
`hankelRank`, `IsMinimalRealization`, `IsHSV`, `IsBalanced`, `PastInput`, `pastReachOp`,
`pastReachAdj`, `obsInfAdj`) were approved with them and are in the library (DICTIONARY.md lists
their
modules).
-/
open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystemsBook.Ch16

open LinearSystems

open LinearSystemsBook.Ch13 hiding
  companion_controllable controllability_notions_tfae controllability_tfae
  controllableOn_iff_gramian_posDef controllableOn_iff_of_pos controllableOn_iff_pbh_rank
  controllableOn_iff_rank_ctrb controllableOn_iff_reachOp_surjective controllable_similarity_iff
  ctrbMatrix_similarity dt_controllable_ge_iff dt_reachableFromZero_iff dt_reachable_iff
  dt_reachable_iff_rank_ctrb dt_reachable_lt_imp gramianInf_posDef_iff_gramian
  gramianInf_posSemidef gramianInf_spec gramian_eq_shifted gramian_hasDerivAt gramian_le_gramianInf
  gramian_posSemidef gramian_similarity gramian_tendsto_gramianInf gramian_test_parts minEnergy
  minEnergy_unique not_controllableOn_iff_exists_left_eigvec pbh_rank_all range_ctrbMatrixN_const
  range_ctrbMatrixN_mono range_ctrbMatrix_similarity range_gramian_eq_range_ctrb range_reachOp
  reachAdj_adjoint reachOp_spec reachable_ellipsoid reachable_parts
open LinearSystemsBook.Ch14 hiding
  adjoint_duality companion_observable dt_obs_defs dt_observable_iff dt_observable_lt_imp
  dt_reconstructible_iff duality kalman_rank_obs knownInput lsq_reconstruct obsAdj_adjoint
  obsGramianInf_spec obsGramian_eq_shifted obsGramian_hasDerivAt obsMatrix_spec obsOp_spec
  obs_invariance obs_nullspace observability_notions_tfae observability_tfae
  observableOn_iff_formula observableOn_iff_injective observableOn_iff_obsGramian outputEnergy
  pbh_eigenvector_obs pbh_rank_obs quiet_ellipsoid unobservable_subspace
open LinearSystemsBook.Ch15 hiding
  controllable_generic ctrb_decomposition ctrb_modes detectable_iff_stabilizable_transpose
  detectable_spec dt_io dt_pbh dt_verbatim feedback_keeps_uncontrollable
  injection_keeps_unobservable invariant_inf_sup io_map kalman_dims kalman_form kalman_pairs
  kalman_subspaces observable_generic obsv_decomposition obsv_modes pbh_detectable pbh_stabilizable
  reachSub_extremal reach_unobs_invariant stabilizable_spec subspaces_spec unobsSub_extremal

variable {n m p : ℕ}

-- Mathlib v4.36 made `Matrix.transpose_of` a simp lemma; the proofs below use the earlier
-- simp normal form for transposes of literal matrices.
attribute [-simp] Matrix.transpose_of

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-! ### Dictionary definitions -/

/-! ### Realizations and Markov parameters -/

/-- `l16:def:realization` `(A, B, C)` is a realization of `h` iff `h(t) = Ce^{At}B` for all
`t ≥ 0` (`IsRealization`, unfolded); two realizations are equivalent (realizations of
the same `h`) iff their impulse responses agree on `t ≥ 0`.
DECISION: "equivalent" is not a separate definition: it is this equality of impulse
responses, which is how `markov_determines` states it. -/
theorem realization_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {k : ℕ}
    (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k) ℝ) :
    (IsRealization A B C h ↔ ∀ t : ℝ, 0 ≤ t → h t = C * expm A t * B) ∧
    ((∃ g : ℝ → Matrix (Fin p) (Fin m) ℝ, IsRealization A B C g ∧ IsRealization A' B' C' g) ↔
      ∀ t : ℝ, 0 ≤ t → C * expm A t * B = C' * expm A' t * B') :=
  LinearSystems.realization_spec A B C h A' B' C'

/-- `l16:def:markov` The Markov parameters of `(A, B, C)` are `h_k = CA^kB` (`markov`,
unfolded). -/
theorem markov_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) :
    markov A B C k = C * A ^ k * B :=
  LinearSystems.markov_spec A B C k

/-- `l16:pro:markov` (part: continuous time) Two realizations, possibly of different
dimensions `n` and `k`, have the same impulse response on `t ≥ 0` iff they have the same Markov
parameters. -/
theorem markov_determines (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∀ t : ℝ, 0 ≤ t → C * expm A t * B = C' * expm A' t * B') ↔
      ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B' :=
  LinearSystems.markov_determines A B C A' B' C'

/-- `l16:pro:markov` (part: discrete time) The zero-state responses of
`x(t+1) = Ax(t) + Bu(t)`, `y(t) = Cx(t)` and of `(A', B', C')` agree for every input at every
time iff the Markov parameters agree. -/
theorem markov_determines_dt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∀ (u : ℕ → Fin m → ℝ) (t : ℕ), C *ᵥ dtState A B 0 u t = C' *ᵥ dtState A' B' 0 u t) ↔
      ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B' :=
  LinearSystems.markov_determines_dt A B C A' B' C'

/-! ### Hankel matrices -/

/-- `l16:def:hankel` The `(i, j)` block of `ℋ_{r,s}` is `h_{i+j}` and that of `ℋ^↑_{r,s}` is
`h_{i+j+1}`; `ℋ^↑_{r,s}` is `ℋ_{r,s}` of the sequence with every index raised by one
(`hankel`, `hankelShift`, unfolded).
DECISION: defined for all `r, s : ℕ` (`r = 0` or `s = 0` gives an empty matrix); the book's
`r, s ≥ 1` is a hypothesis wherever it matters. -/
theorem hankel_spec (h : ℕ → Matrix (Fin p) (Fin m) ℝ) (r s : ℕ) :
    (∀ (i : Fin r) (j : Fin s) (a : Fin p) (b : Fin m),
      hankel h r s (i, a) (j, b) = h ((i : ℕ) + (j : ℕ)) a b) ∧
    (∀ (i : Fin r) (j : Fin s) (a : Fin p) (b : Fin m),
      hankelShift h r s (i, a) (j, b) = h ((i : ℕ) + (j : ℕ) + 1) a b) ∧
    hankelShift h r s = hankel (fun k => h (k + 1)) r s :=
  LinearSystems.hankel_spec h r s

/-- `l16:pro:factor` With `h_k = CA^kB`, `ℋ_{r,s} = 𝒪_r 𝒞_s` and `ℋ^↑_{r,s} = 𝒪_r A 𝒞_s`, where
`𝒪_r = obsMatrixN A C r`, `𝒞_s = ctrbMatrixN A B s`; consequently `rank ℋ_{r,s} ≤ n`. -/
theorem hankel_factor (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    hankel (markov A B C) r s = obsMatrixN A C r * ctrbMatrixN A B s ∧
    hankelShift (markov A B C) r s = obsMatrixN A C r * A * ctrbMatrixN A B s ∧
    (hankel (markov A B C) r s).rank ≤ n :=
  LinearSystems.hankel_factor A B C r s

/-- Helper (no book label, l16:ex:decoupled): `e^{diag(d) t} = diag(e^{d_i t})`. -/
lemma ch16e_expm_diagonal {k : ℕ} (d : Fin k → ℝ) (t : ℝ) :
    expm (Matrix.diagonal d) t = Matrix.diagonal fun i => Real.exp (t * d i) := by
  unfold expm
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i
  simp [Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul]

/-- Helper (no book label, l16:ex:decoupled): if `LMR = I_k` then `rank M ≥ k`. -/
lemma ch16e_le_rank_of_inv {r c k : Type*} [Fintype r] [Fintype c] [Fintype k] [DecidableEq k]
    (M : Matrix r c ℝ) (L : Matrix k r ℝ) (R : Matrix c k ℝ) (h : L * M * R = 1) :
    Fintype.card k ≤ M.rank := by
  have h1 := rank_mul_le_right L M
  have h2 := rank_mul_le_left (L * M) R
  rw [h, rank_one] at h2
  omega

/-- Helper (no book label, l16:ex:decoupled): the derivatives of `e^{-t} + e^{-2t}`. -/
lemma ch16e_iteratedDeriv_exp (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => Real.exp (-t) + Real.exp (-2 * t)) =
      fun t => (-1 : ℝ) ^ k * Real.exp (-t) + (-2 : ℝ) ^ k * Real.exp (-2 * t) := by
  induction k with
  | zero => funext t; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t)) (-2 * Real.exp (-2 * t)) t := by
      exact (((hasDerivAt_id t).const_mul (-2)).exp).congr_deriv (by simp only [id, mul_one]; ring)
    have h3 : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * Real.exp (-t) + (-2 : ℝ) ^ k *
        Real.exp (-2 * t)) ((-1 : ℝ) ^ k * -Real.exp (-t) + (-2 : ℝ) ^ k *
        (-2 * Real.exp (-2 * t))) t :=
      (h1.const_mul ((-1 : ℝ) ^ k)).add (h2.const_mul ((-2 : ℝ) ^ k))
    rw [h3.deriv]
    ring

/-- Helper (no book label, l16:ex:decoupled): the Hankel matrix `ℋ_{3,3}` of a scalar sequence
starting `2, -3, 5` has rank at least `2`. -/
lemma ch16e_hankel_rank_ge (hs : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (h0 : hs 0 0 0 = 2)
    (h1 : hs 1 0 0 = -3) (h2 : hs 2 0 0 = 5) : 2 ≤ (hankel hs 3 3).rank := by
  have := ch16e_le_rank_of_inv (hankel hs 3 3)
    ((!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id Prod.fst)
    ((!![5, 3; 3, 2; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ).submatrix Prod.fst id) ?_
  · simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, hankel, h0, h1, h2] <;>
    norm_num

set_option linter.flexible false in
/-- `l16:ex:decoupled` Two decoupled modes and one sensor. `A = diag(-1, -2)`, `B = (1, 1)ᵀ`,
`C = [1 1]`: `A^k = diag((-1)^k, (-2)^k)`, `h_k = (-1)^k + (-2)^k`, `h₀, …, h₆ = 2, -3, 5, -9,
17, -33, 65`; `h(t) = e^{-t} + e^{-2t}` with Taylor coefficients `h_k / k!` (the `k`-th derivative
at `0` is `h_k`); `ℋ_{3,3}` and `ℋ^↑_{3,3}` as displayed; third row `= -2 r₁ - 3 r₂`, first two
rows independent, `rank ℋ_{3,3} = 2`; `𝒪₃`, `𝒞₃` as displayed with `𝒪₃𝒞₃ = ℋ_{3,3}`;
`h_{k+2} = -3h_{k+1} - 2h_k` for `k = 0, 1, 2`; the characteristic polynomial is `s² + 3s + 2`. -/
theorem decoupled_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let H := (hankel (markov A B C) 3 3).submatrix (fun i : Fin 3 => (i, (0 : Fin 1)))
      (fun j : Fin 3 => (j, (0 : Fin 1)))
    let Hs := (hankelShift (markov A B C) 3 3).submatrix (fun i : Fin 3 => (i, (0 : Fin 1)))
      (fun j : Fin 3 => (j, (0 : Fin 1)))
    let O₃ := (obsMatrixN A C 3).submatrix (fun i : Fin 3 => (i, (0 : Fin 1))) id
    let K₃ := (ctrbMatrixN A B 3).submatrix id (fun j : Fin 3 => (j, (0 : Fin 1)))
    (∀ k : ℕ, A ^ k = !![(-1 : ℝ) ^ k, 0; 0, (-2 : ℝ) ^ k]) ∧
    (∀ k : ℕ, markov A B C k = !![(-1 : ℝ) ^ k + (-2 : ℝ) ^ k]) ∧
    markov A B C 0 = !![2] ∧ markov A B C 1 = !![-3] ∧ markov A B C 2 = !![5] ∧
    markov A B C 3 = !![-9] ∧ markov A B C 4 = !![17] ∧ markov A B C 5 = !![-33] ∧
    markov A B C 6 = !![65] ∧
    (∀ t : ℝ, 0 ≤ t → C * expm A t * B = !![Real.exp (-t) + Real.exp (-2 * t)]) ∧
    (∀ k : ℕ, iteratedDeriv k (fun t : ℝ => Real.exp (-t) + Real.exp (-2 * t)) 0 =
      (-1 : ℝ) ^ k + (-2 : ℝ) ^ k) ∧
    H = !![2, -3, 5; -3, 5, -9; 5, -9, 17] ∧
    Hs = !![-3, 5, -9; 5, -9, 17; -9, 17, -33] ∧
    H 2 = (-2 : ℝ) • H 0 + (-3 : ℝ) • H 1 ∧
    LinearIndependent ℝ ![H 0, H 1] ∧
    (hankel (markov A B C) 3 3).rank = 2 ∧
    O₃ = !![1, 1; -1, -2; 1, 4] ∧ K₃ = !![1, -1, 1; 1, -2, 4] ∧ O₃ * K₃ = H ∧
    (∀ k : ℕ, k ≤ 2 →
      markov A B C (k + 2) = (-3 : ℝ) • markov A B C (k + 1) + (-2 : ℝ) • markov A B C k) ∧
    A.charpoly = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2 := by
  intro A B C H Hs O₃ K₃
  have hAd : A = Matrix.diagonal ![-1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hpow : ∀ k : ℕ, A ^ k = !![(-1 : ℝ) ^ k, 0; 0, (-2 : ℝ) ^ k] := by
    intro k
    rw [hAd, diagonal_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmk : ∀ k : ℕ, markov A B C k = !![(-1 : ℝ) ^ k + (-2 : ℝ) ^ k] := by
    intro k
    simp only [markov, hpow]
    ext i j; fin_cases i; fin_cases j
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hmv : ∀ k : ℕ, ∀ v : ℝ, (-1 : ℝ) ^ k + (-2 : ℝ) ^ k = v → markov A B C k = !![v] := by
    intro k v hv; rw [hmk, hv]
  have hH : H = !![2, -3, 5; -3, 5, -9; 5, -9, 17] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, hankel, hmk] <;> norm_num
  have hO : O₃ = !![1, 1; -1, -2; 1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [O₃, obsMatrixN, hpow, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hK : K₃ = !![1, -1, 1; 1, -2, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [K₃, ctrbMatrixN, hpow, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hpow, hmk, hmv 0 2 (by norm_num), hmv 1 (-3) (by norm_num), hmv 2 5 (by norm_num),
    hmv 3 (-9) (by norm_num), hmv 4 17 (by norm_num), hmv 5 (-33) (by norm_num),
    hmv 6 65 (by norm_num), fun t _ => ?_, fun k => ?_, hH, ?_, ?_, ?_, ?_, hO, hK, ?_,
    fun k _ => ?_, ?_⟩
  · rw [hAd, ch16e_expm_diagonal]
    ext i j; fin_cases i; fin_cases j
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]
    ring_nf
  · rw [ch16e_iteratedDeriv_exp]; simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Hs, hankelShift, hmk] <;> norm_num
  · rw [hH]; ext j; fin_cases j <;> simp <;> norm_num
  · rw [hH, LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · refine le_antisymm (LinearSystemsBook.Ch16.hankel_factor A B C 3 3).2.2 ?_
    exact ch16e_hankel_rank_ge _ (by simp [hmk]; norm_num) (by simp [hmk]; norm_num)
      (by simp [hmk]; norm_num)
  · rw [hO, hK, hH]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [hmk, hmk, hmk]
    ext i j; fin_cases i; fin_cases j
    simp; ring
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [A, Polynomial.C_ofNat]
    ring

/-- `l16:pro:stabilize` Rank stabilization. For the Markov parameters of a realization of
dimension `n`: `𝓝(𝒪_r) = 𝓝(𝒪_n)` for `r ≥ n`, `ℛ(𝒞_s) = ℛ(𝒞_n)` for `s ≥ n`,
`rank ℋ_{r,s} = rank ℋ_{n,n}` for `r, s ≥ n`, and `rank ℋ_{r,s}` is nondecreasing in `r` and in
`s`. -/
theorem rank_stabilizes (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ r : ℕ, n ≤ r →
      LinearMap.ker (obsMatrixN A C r).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin) ∧
    (∀ s : ℕ, n ≤ s → LinearMap.range (ctrbMatrixN A B s).mulVecLin =
      LinearMap.range (ctrbMatrixN A B n).mulVecLin) ∧
    (∀ r s : ℕ, n ≤ r → n ≤ s →
      (hankel (markov A B C) r s).rank = (hankel (markov A B C) n n).rank) ∧
    (∀ r r' s : ℕ, r ≤ r' →
      (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) r' s).rank) ∧
    (∀ r s s' : ℕ, s ≤ s' →
      (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) r s').rank) :=
  LinearSystems.rank_stabilizes A B C

/-- `l16:def:hankelrank` For the Markov parameters of a realization of dimension `n`, the Hankel
rank `ρ(h) = max_{r,s} rank ℋ_{r,s}` (`hankelRank`) bounds every `rank ℋ_{r,s}`, is
attained, and equals `rank ℋ_{n,n}`; the same holds with the dimension `k` of any other
realization with the same Markov parameters; and the impulse response is
`h(t) = ∑ₖ hₖ tᵏ / k!`. -/
theorem hankelRank_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (∀ r s : ℕ, (hankel (markov A B C) r s).rank ≤ hankelRank (markov A B C)) ∧
    (∃ r s : ℕ, (hankel (markov A B C) r s).rank = hankelRank (markov A B C)) ∧
    hankelRank (markov A B C) = (hankel (markov A B C) n n).rank ∧
    (∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
      (C' : Matrix (Fin p) (Fin k) ℝ), (∀ j : ℕ, markov A' B' C' j = markov A B C j) →
        hankelRank (markov A B C) = (hankel (markov A B C) k k).rank) ∧
    ∀ t : ℝ, HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • markov A B C k)
      (C * expm A t * B) :=
  LinearSystems.hankelRank_spec A B C

/-- `l16:def:minimal` A realization of `h` is minimal iff no realization of `h` has smaller
dimension (`IsMinimalRealization`, unfolded). -/
theorem minimal_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (h : ℝ → Matrix (Fin p) (Fin m) ℝ) :
    IsMinimalRealization A B C h ↔
      IsRealization A B C h ∧
        ∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
          (C' : Matrix (Fin p) (Fin k) ℝ), IsRealization A' B' C' h → n ≤ k :=
  LinearSystems.minimal_spec A B C h

/-! ### Minimal realizations -/

/-- `l16:thm:hankelrank` Hankel rank and the Kalman decomposition: `rank ℋ_{n,n} = rank (𝒪𝒞)
= n₁`, `n₁ = dim Z₁` the dimension of the controllable and observable part (l15:thm:kalman);
in particular `ρ(h) = n` iff `(A, B)` is controllable and `(A, C)` observable.
DECISION: `𝒪`, `𝒞` are the `n`-block Kalman matrices `obsMatrix A C`, `ctrbMatrix A B`; `n₁`
is `dim Z₁ = finrank (kalZ A B C 0)`, the size of the first block of every Kalman basis. -/
theorem hankelRank_kalman (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) :
    (hankel (markov A B C) n n).rank = (obsMatrix A C * ctrbMatrix A B).rank ∧
    (obsMatrix A C * ctrbMatrix A B).rank = Module.finrank ℝ (kalZ A B C 0) ∧
    (hankelRank (markov A B C) = n ↔
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T) :=
  LinearSystems.hankelRank_kalman A B C

/-- `l16:thm:minimal` (part: i) Let `h` have a realization `(A₀, B₀, C₀)`, and let
`ρ(h) = hankelRank (markov A₀ B₀ C₀)`. Every minimal realization of `h` has dimension `ρ(h)`.
DECISION: `ρ(h)` is computed from the given realization (by l16:pro:markov every realization of
`h` has the same Markov parameters). -/
theorem minimal_dim (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hmin : IsMinimalRealization A B C h) :
    n = hankelRank (markov A₀ B₀ C₀) :=
  LinearSystems.minimal_dim h A₀ B₀ C₀ h₀ A B C hmin

/-- `l16:thm:minimal` (part: ii) A realization of `h` is minimal iff it is controllable and
observable. -/
theorem minimal_iff (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) :
    IsMinimalRealization A B C h ↔
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T :=
  LinearSystems.minimal_iff h A B C hr

/-- `l16:thm:minimal` (part: iii) The controllable and observable part `(A₁₁, B₁, C₁)` of any
realization of `h`, in any Kalman basis (l15:thm:kalman), is a minimal realization of `h`. -/
theorem minimal_kalman (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    IsMinimalRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
      (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h :=
  LinearSystems.minimal_kalman h A B C hr P hP

/-- Helper (no book label, l16:ex:decoupled): a matrix that factors through `k` columns has
rank at most `k`. -/
lemma ch16e_rank_le_of_factor {r c k : Type*} [Fintype c] [Fintype k]
    (M : Matrix r c ℝ) (X : Matrix r k ℝ) (Y : Matrix k c ℝ) (h : M = X * Y) :
    M.rank ≤ Fintype.card k := by
  rw [h]
  exact (rank_mul_le_left X Y).trans (rank_le_card_width X)

/-- Helper (no book label, l16:ex:match): a single-input pair with nonzero
`det [B AB ⋯]` is controllable on every horizon. -/
lemma ch16e_ctrl_of_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin 1) ℝ)
    (hc : ((ctrbMatrix A B).submatrix id (fun j : Fin k => (j, (0 : Fin 1)))).det ≠ 0) :
    ∀ T : ℝ, 0 < T → ControllableOn A B T :=
  fun _ hT => (controllableOn_iff_det_ctrb A B hT).2 hc

/-- Helper (no book label, l16:ex:match): a single-output pair whose dual has nonzero
`det [Cᵀ AᵀCᵀ ⋯]` is observable on every horizon. -/
lemma ch16e_obs_of_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (C : Matrix (Fin 1) (Fin k) ℝ)
    (ho : ((ctrbMatrix Aᵀ Cᵀ).submatrix id (fun j : Fin k => (j, (0 : Fin 1)))).det ≠ 0) :
    ∀ T : ℝ, 0 < T → ObservableOn A C T :=
  fun _ hT => (observableOn_iff_controllableOn A C hT).2
    ((controllableOn_iff_det_ctrb Aᵀ Cᵀ hT).2 ho)

set_option linter.flexible false in
/-- `l16:ex:tanks` Reducing a three-state model (the tanks of l15:ex:ctrb with the sump level as
output). `𝒞` as displayed; `h₀, …, h₅ = 0, 2, -6, 14, -30, 62`; `A³B`, `A⁴B`, `A⁵B` as
displayed; `ℋ_{3,3}` as displayed, `r₃ = -2r₁ - 3r₂`, first two rows independent,
`rank ℋ_{3,3} = 2 < 3`, so the realization is not minimal; `rank 𝒞 = 2`; the controllable and
observable part is the whole controllable part (`n₁ = 2`); in the coordinates `z = P⁻¹x` of
l15:ex:ctrb, `A₁₁`, `B₁` as found there, `CP = [0 1 0]`, `C₁ = [0 1]`; `C₁B₁ = 0`,
`C₁A₁₁B₁ = 2`, `A₁₁²B₁ = (1, -6)ᵀ`, `C₁A₁₁²B₁ = -6`; `𝒞(A₁₁, B₁)`, `𝒪(A₁₁, C₁)` as displayed and
invertible; the two-state model is controllable, observable and a minimal realization of `h`.
DECISION: "the minimal realization is the controllable and observable part, which here is the
whole controllable part" is stated as `n₁ = 2` together with: the `P` of l15:ex:ctrb is a Kalman
basis whose first block is `{0, 1}` (here `Z₂ = Z₃ = 0`, `Z₄ = span{(1, -1, 0)}`), so the
`(A₁₁, B₁, C₁)` read off `P` is the part of l16:thm:minimal (iii). -/
theorem tanks_minimal_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, -1, 0; 1, 1, -2]
    let B : Matrix (Fin 3) (Fin 1) ℝ := !![1; 1; 0]
    let C : Matrix (Fin 1) (Fin 3) ℝ := !![0, 0, 1]
    let P : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 1, 0, -1; 0, 1, 0]
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 2, -2]
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let C₁ : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
    let h : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => C * expm A t * B
    let H := (hankel (markov A B C) 3 3).submatrix (fun i : Fin 3 => (i, (0 : Fin 1)))
      (fun j : Fin 3 => (j, (0 : Fin 1)))
    (ctrbMatrix A B).submatrix id (fun k : Fin 3 => (k, (0 : Fin 1))) =
      !![1, -1, 1; 1, -1, 1; 0, 2, -6] ∧
    markov A B C 0 = !![0] ∧ markov A B C 1 = !![2] ∧ markov A B C 2 = !![-6] ∧
    A ^ 3 * B = !![-1; -1; 14] ∧ A ^ 4 * B = !![1; 1; -30] ∧ A ^ 5 * B = !![-1; -1; 62] ∧
    markov A B C 3 = !![14] ∧ markov A B C 4 = !![-30] ∧ markov A B C 5 = !![62] ∧
    H = !![0, 2, -6; 2, -6, 14; -6, 14, -30] ∧
    H 2 = (-2 : ℝ) • H 0 + (-3 : ℝ) • H 1 ∧
    LinearIndependent ℝ ![H 0, H 1] ∧
    (hankel (markov A B C) 3 3).rank = 2 ∧
    ¬ IsMinimalRealization A B C h ∧
    (ctrbMatrix A B).rank = 2 ∧
    Module.finrank ℝ (kalZ A B C 0) = 2 ∧
    IsKalmanBasis A B C P ∧ kalIdx A B C 0 = idxSet 0 2 ∧
    (∀ x : Fin 3 → ℝ, P⁻¹ *ᵥ x = ![(x 0 + x 1) / 2, x 2, (x 0 - x 1) / 2]) ∧
    (P⁻¹ * A * P).submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num)) = A₁₁ ∧
    (P⁻¹ * B).submatrix (Fin.castLE (by norm_num)) id = B₁ ∧
    C * P = !![0, 1, 0] ∧
    (C * P).submatrix id (Fin.castLE (by norm_num)) = C₁ ∧
    C₁ * B₁ = !![0] ∧ C₁ * A₁₁ * B₁ = !![2] ∧ A₁₁ ^ 2 * B₁ = !![1; -6] ∧
    C₁ * A₁₁ ^ 2 * B₁ = !![-6] ∧
    (ctrbMatrix A₁₁ B₁).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1))) = !![1, -1; 0, 2] ∧
    (obsMatrix A₁₁ C₁).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id = !![0, 1; 2, -2] ∧
    IsUnit (!![1, -1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ).det ∧
    IsUnit (!![0, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℝ).det ∧
    (∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T) ∧
    (∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T) ∧
    IsMinimalRealization A₁₁ B₁ C₁ h := by
  intro A B C P A₁₁ B₁ C₁ h H
  -- powers `AʲB` and `A₁₁ʲB₁` share their entries
  have hpm : ∀ j : ℕ, ∃ a c : ℝ,
      A ^ j * B = !![a; a; c] ∧ A₁₁ ^ j * B₁ = !![a; c] := by
    intro j
    induction j with
    | zero => exact ⟨1, 0, by rw [pow_zero, Matrix.one_mul], by rw [pow_zero, Matrix.one_mul]⟩
    | succ j ih =>
      obtain ⟨a, c, h1, h2⟩ := ih
      refine ⟨-a, a + a - 2 * c, ?_, ?_⟩
      · rw [pow_succ', Matrix.mul_assoc, h1]
        ext i k; fin_cases i <;> fin_cases k <;>
          simp [A, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      · rw [pow_succ', Matrix.mul_assoc, h2]
        ext i k; fin_cases i <;> fin_cases k <;>
          simp [A₁₁, Matrix.mul_apply, Fin.sum_univ_two]
        ring
  have hmatch : ∀ j : ℕ, C * A ^ j * B = C₁ * A₁₁ ^ j * B₁ := by
    intro j
    obtain ⟨a, c, h1, h2⟩ := hpm j
    rw [Matrix.mul_assoc, h1, Matrix.mul_assoc, h2]
    ext i k; fin_cases i; fin_cases k
    simp [C, C₁, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hr₁ : IsRealization A₁₁ B₁ C₁ h := fun t _ =>
    mul_expm_mul_eq_of_mul_pow_mul_eq A B C A₁₁ B₁ C₁ hmatch t
  have hr : IsRealization A B C h := fun _ _ => rfl
  -- the first powers
  have hAB1 : A * B = !![-1; -1; 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hAB2 : A ^ 2 * B = !![1; 1; -6] := by
    rw [sq, Matrix.mul_assoc, hAB1]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hAB3 : A ^ 3 * B = !![-1; -1; 14] := by
    rw [pow_succ', Matrix.mul_assoc, hAB2]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hAB4 : A ^ 4 * B = !![1; 1; -30] := by
    rw [pow_succ', Matrix.mul_assoc, hAB3]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hAB5 : A ^ 5 * B = !![-1; -1; 62] := by
    rw [pow_succ', Matrix.mul_assoc, hAB4]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
  have hmv : ∀ (k : ℕ) (a c : ℝ), A ^ k * B = !![a; a; c] → markov A B C k = !![c] := by
    intro k a c hk
    rw [markov, Matrix.mul_assoc, hk]
    ext i j; fin_cases i; fin_cases j
    simp [C, Matrix.mul_apply, Fin.sum_univ_three]
  have hm0 : markov A B C 0 = !![0] := hmv 0 1 0 (by rw [pow_zero, Matrix.one_mul])
  have hm1 : markov A B C 1 = !![2] := hmv 1 (-1) 2 (by rw [pow_one, hAB1])
  have hm2 : markov A B C 2 = !![-6] := hmv 2 1 (-6) hAB2
  have hm3 : markov A B C 3 = !![14] := hmv 3 (-1) 14 hAB3
  have hm4 : markov A B C 4 = !![-30] := hmv 4 1 (-30) hAB4
  have hm5 : markov A B C 5 = !![62] := hmv 5 (-1) 62 hAB5
  have hH : H = !![0, 2, -6; 2, -6, 14; -6, 14, -30] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, hankel, hm0, hm1, hm2, hm3, hm4]
  -- the controllability matrix and the reachable subspace (as in l15:ex:ctrb)
  have hC : ctrbMatrix A B = Matrix.of fun i (q : Fin 3 × Fin 1) =>
      (!![1, -1, 1; 1, -1, 1; 0, 2, -6] : Matrix (Fin 3) (Fin 3) ℝ) i q.1 := by
    ext i ⟨k, j⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;>
      simp [ctrbMatrix, A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hR : reachSub A B = Submodule.span ℝ {![1, 1, 0], ![0, 0, 1]} := by
    ext x
    simp only [reachSub, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_span_pair]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v (0, 0) - v (1, 0) + v (2, 0), 2 * v (1, 0) - 6 * v (2, 0), ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      all_goals ring
    · rintro ⟨a, b, rfl⟩
      refine ⟨fun q => if q.1 = 0 then a + b / 2 else if q.1 = 1 then b / 2 else 0, ?_⟩
      ext i
      fin_cases i <;> simp [hC, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      ring
  have hk : Module.finrank ℝ (reachSub A B) = 2 := by
    rw [hR]
    have hli : LinearIndependent ℝ ![(![1, 1, 0] : Fin 3 → ℝ), ![0, 0, 1]] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h2 := congrFun h 2
      simp at h0 h2
      exact ⟨h0, h2⟩
    have hrange : Set.range ![(![1, 1, 0] : Fin 3 → ℝ), ![0, 0, 1]] =
        {![1, 1, 0], ![0, 0, 1]} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
      simp only [cons_val_zero, cons_val_one]
      tauto
    have := finrank_span_eq_card hli
    rw [hrange] at this
    exact this.trans (Fintype.card_fin 2)
  -- the unobservable subspace
  have hU : ∀ x ∈ unobsSub A C, x 2 = 0 ∧ x 0 + x 1 = 0 := by
    intro x hx
    have hx' : obsMatrix A C *ᵥ x = 0 := hx
    rw [obsMatrix_mulVec_eq_zero_iff] at hx'
    have h0 := congrFun (hx' 0) 0
    have h1 := congrFun (hx' 1) 0
    simp [C, A, mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
    exact ⟨h0, by linarith⟩
  have hwU : (![1, -1, 0] : Fin 3 → ℝ) ∈ unobsSub A C := by
    have hAw : ∀ k : ℕ, A ^ k *ᵥ ![1, -1, 0] = ((-1 : ℝ) ^ k) • ![1, -1, 0] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul]
        ext i; fin_cases i <;> simp [A, pow_succ]
    change obsMatrix A C *ᵥ _ = 0
    rw [obsMatrix_mulVec_eq_zero_iff]
    intro k
    rw [hAw, mulVec_smul]
    ext i; fin_cases i
    simp [C]
  have hRU : reachSub A B ⊓ unobsSub A C = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxR, hxU⟩
    obtain ⟨h2, h01⟩ := hU x hxU
    rw [hR] at hxR
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hxR
    simp at h2 h01
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> simp [h2] <;> linarith
  have hsup : reachSub A B ⊔ unobsSub A C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.mem_sup.2 ⟨((x 0 + x 1) / 2) • ![1, 1, 0] + x 2 • ![0, 0, 1], ?_,
      ((x 0 - x 1) / 2) • ![1, -1, 0], Submodule.smul_mem _ _ hwU, ?_⟩
    · rw [hR]
      exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
    · ext i; fin_cases i <;> simp <;> ring
  have hperp_bot : dotPerp (⊥ : Submodule ℝ (Fin 3 → ℝ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _ y hy
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]
  have hperp_top : dotPerp (⊤ : Submodule ℝ (Fin 3 → ℝ)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact dotProduct_self_eq_zero.1 (hx x Submodule.mem_top)
  have hZ0 : kalZ A B C 0 = reachSub A B := by
    change reachSub A B ⊓ dotPerp (reachSub A B ⊓ unobsSub A C) = reachSub A B
    rw [hRU, hperp_bot, inf_top_eq]
  have hZ1 : kalZ A B C 1 = ⊥ := hRU
  have hZ2 : kalZ A B C 2 = ⊥ := by
    change dotPerp (reachSub A B ⊔ unobsSub A C) = ⊥
    rw [hsup, hperp_top]
  have hZ3 : kalZ A B C 3 = unobsSub A C := by
    change unobsSub A C ⊓ dotPerp (reachSub A B ⊓ unobsSub A C) = unobsSub A C
    rw [hRU, hperp_bot, inf_top_eq]
  have hd0 : Module.finrank ℝ (kalZ A B C 0) = 2 := by rw [hZ0]; exact hk
  have hd1 : Module.finrank ℝ (kalZ A B C 1) = 0 := by rw [hZ1]; exact finrank_bot ℝ _
  have hd2 : Module.finrank ℝ (kalZ A B C 2) = 0 := by rw [hZ2]; exact finrank_bot ℝ _
  obtain ⟨k0, k1, k2, k3⟩ := kalIdx_eq_idxSet_of_finrank A B C hd0 hd1 hd2 rfl
  -- the basis `P`
  have hPinv : P⁻¹ = !![1 / 2, 1 / 2, 0; 0, 0, 1; 1 / 2, -1 / 2, 0] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hdet : IsUnit P.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    simp [P]
  have hKB : IsKalmanBasis A B C P := by
    refine ⟨hdet, fun r => ?_⟩
    have b0 : ∀ j ∈ kalIdx A B C 0, (fun i => P i j) ∈ kalZ A B C 0 := by
      intro j hj
      rw [k0, mem_idxSet] at hj
      rw [hZ0, hR]
      fin_cases j
      · refine Submodule.subset_span (Or.inl ?_)
        ext i; fin_cases i <;> rfl
      · refine Submodule.subset_span (Or.inr ?_)
        ext i; fin_cases i <;> rfl
      · simp at hj
    have b1 : ∀ j ∈ kalIdx A B C 1, (fun i => P i j) ∈ kalZ A B C 1 := by
      intro j hj
      rw [k1, mem_idxSet] at hj
      omega
    have b2 : ∀ j ∈ kalIdx A B C 2, (fun i => P i j) ∈ kalZ A B C 2 := by
      intro j hj
      rw [k2, mem_idxSet] at hj
      omega
    have b3 : ∀ j ∈ kalIdx A B C 3, (fun i => P i j) ∈ kalZ A B C 3 := by
      intro j hj
      rw [k3, mem_idxSet] at hj
      have hj2 : j = 2 := Fin.ext (by have := j.isLt; omega)
      subst hj2
      rw [hZ3]
      convert hwU using 1
      ext i; fin_cases i <;> rfl
    fin_cases r
    exacts [b0, b1, b2, b3]
  have hAhat : P⁻¹ * A * P = !![-1, 0, 0; 2, -2, 0; 0, 0, -1] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, A, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hPB : P⁻¹ * B = !![1; 0; 0] := by
    rw [hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hCP : C * P = !![0, 1, 0] := by
    ext i j
    fin_cases i; fin_cases j <;> simp [C, P, Matrix.mul_apply, Fin.sum_univ_three]
  have hc₁ : ((ctrbMatrix A₁₁ B₁).submatrix id (fun j : Fin 2 => (j, (0 : Fin 1)))) =
      !![1, -1; 0, 2] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [ctrbMatrix, A₁₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  have ho₁ : (obsMatrix A₁₁ C₁).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id =
      !![0, 1; 2, -2] := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [obsMatrix, A₁₁, C₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hctrl := ch16e_ctrl_of_det A₁₁ B₁ (by rw [hc₁, det_fin_two]; norm_num)
  have hobs := ch16e_obs_of_det A₁₁ C₁ (by
    rw [det_fin_two]
    norm_num [ctrbMatrix, A₁₁, C₁, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨?_, hm0, hm1, hm2, hAB3, hAB4, hAB5, hm3, hm4, hm5, hH, ?_, ?_, ?_, ?_, hk, hd0, hKB,
    k0, fun x => ?_, ?_, ?_, hCP, ?_, ?_, ?_, ?_, ?_, hc₁, ho₁, ?_, ?_, hctrl, hobs,
    (LinearSystemsBook.Ch16.minimal_iff h A₁₁ B₁ C₁ hr₁).2 ⟨hctrl, hobs⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hC]
  · rw [hH]; ext j; fin_cases j <;> simp <;> norm_num
  · rw [hH, LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    constructor <;> linarith
  · refine le_antisymm ?_ ?_
    · have := ch16e_rank_le_of_factor (hankel (markov A B C) 3 3)
        ((!![1, 0; 0, 1; -2, -3] : Matrix (Fin 3) (Fin 2) ℝ).submatrix Prod.fst id)
        ((!![0, 2, -6; 2, -6, 14] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id Prod.fst) ?_
      · simpa using this
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        norm_num [hankel, hm0, hm1, hm2, hm3, hm4, Matrix.mul_apply, Fin.sum_univ_two]
    · have := ch16e_le_rank_of_inv (hankel (markov A B C) 3 3)
        ((!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id Prod.fst)
        ((!![3 / 2, 1 / 2; 1 / 2, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ).submatrix Prod.fst id) ?_
      · simpa using this
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, hankel, hm0, hm1,
          hm2, Matrix.cons_val_two]
  · intro hmin
    have := hmin.2 2 A₁₁ B₁ C₁ hr₁
    omega
  · rw [hPinv]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · rw [hAhat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hPB]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [hCP]
    ext i j
    fin_cases i; fin_cases j <;> rfl
  · ext i j; fin_cases i; fin_cases j; simp [C₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    norm_num [C₁, A₁₁, B₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A₁₁, B₁, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    norm_num [C₁, A₁₁, B₁, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isUnit_iff_ne_zero, det_fin_two]; norm_num
  · rw [isUnit_iff_ne_zero, det_fin_two]; norm_num

/-- `l16:thm:unique` Minimal realizations are similar. If `(A, B, C)` and `(A', B', C')` are
minimal realizations of the same `h`, of common dimension `n`, with Kalman matrices `𝒪, 𝒞` and
`𝒪', 𝒞'`, then `T = 𝒞𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹` is invertible, `A' = T⁻¹AT`, `B' = T⁻¹B`, `C' = CT`,
`T⁻¹ = (𝒪'ᵀ𝒪')⁻¹𝒪'ᵀ𝒪`, `𝒪' = 𝒪T`, `𝒞' = T⁻¹𝒞`, and `T` is the only invertible matrix with the
three similarity relations. -/
theorem minimal_similar (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    let O := obsMatrix A C
    let K := ctrbMatrix A B
    let O' := obsMatrix A' C'
    let K' := ctrbMatrix A' B'
    let T := K * K'ᵀ * (K' * K'ᵀ)⁻¹
    IsUnit T.det ∧ A' = T⁻¹ * A * T ∧ B' = T⁻¹ * B ∧ C' = C * T ∧
    T⁻¹ = (O'ᵀ * O')⁻¹ * O'ᵀ * O ∧ O' = O * T ∧ K' = T⁻¹ * K ∧
    ∀ T' : Matrix (Fin n) (Fin n) ℝ, IsUnit T'.det → A' = T'⁻¹ * A * T' → B' = T'⁻¹ * B →
      C' = C * T' → T' = T :=
  LinearSystems.minimal_similar h A B C A' B' C' hmin hmin'

set_option linter.flexible false in
/-- `l16:ex:match` Matching two minimal realizations of `h(t) = e^{-t} + e^{-2t}`. The companion
realization `(A', B', C')` realizes `h`: `C'B' = 2`, `C'A' = [0 1]`, `C'A'B' = -3`,
`C'A'² = [-2 -3]`, `C'A'²B' = 5`, the recurrence `h_{k+2} = -3h_{k+1} - 2h_k` holds for every
`k`, and all Markov parameters agree with those of l16:ex:decoupled. Both realizations are
minimal; `𝒞' = [2 -3; -3 5]` with determinant `1`, `𝒪' = I`; `𝒞`, `𝒪` as displayed;
`𝒞'ᵀ(𝒞'𝒞'ᵀ)⁻¹ = 𝒞'⁻¹ = [5 3; 3 2]`; `T = 𝒞𝒞'⁻¹ = [2 1; -1 -1]`, `T⁻¹ = [1 1; -1 -2] = 𝒪'⁻¹𝒪
= 𝒪`; `AT` as displayed, `T⁻¹AT = A'`, `T⁻¹B = B'`, `CT = C'`; the companion coordinates are
`x'₁ = x₁ + x₂ = y`, `x'₂ = CAx = -x₁ - 2x₂ = ẏ - 2u`.
DECISION: "`x'₂ = ẏ - 2u`" is stated pointwise: for every state `x` and input value `v`,
`x'₂ = C(Ax + Bv) - 2v`, `C(Ax + Bv)` being `ẏ` along `ẋ = Ax + Bu`. -/
theorem match_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B' : Matrix (Fin 2) (Fin 1) ℝ := !![2; -3]
    let C' : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let h : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t => !![Real.exp (-t) + Real.exp (-2 * t)]
    let K := (ctrbMatrix A B).submatrix id (fun k : Fin 2 => (k, (0 : Fin 1)))
    let O := (obsMatrix A C).submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id
    let K' := (ctrbMatrix A' B').submatrix id (fun k : Fin 2 => (k, (0 : Fin 1)))
    let O' := (obsMatrix A' C').submatrix (fun k : Fin 2 => (k, (0 : Fin 1))) id
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; -1, -1]
    IsRealization A B C h ∧ IsRealization A' B' C' h ∧
    C' * B' = !![2] ∧ C' * A' = !![0, 1] ∧ C' * A' * B' = !![-3] ∧
    C' * A' ^ 2 = !![-2, -3] ∧ C' * A' ^ 2 * B' = !![5] ∧
    (∀ k : ℕ, markov A' B' C' (k + 2) =
      (-3 : ℝ) • markov A' B' C' (k + 1) + (-2 : ℝ) • markov A' B' C' k) ∧
    (∀ k : ℕ, markov A' B' C' k = markov A B C k) ∧
    IsMinimalRealization A B C h ∧ IsMinimalRealization A' B' C' h ∧
    K' = !![2, -3; -3, 5] ∧ K'.det = 1 ∧ O' = 1 ∧
    K = !![1, -1; 1, -2] ∧ O = !![1, 1; -1, -2] ∧
    K'ᵀ * (K' * K'ᵀ)⁻¹ = K'⁻¹ ∧ K'⁻¹ = !![5, 3; 3, 2] ∧
    K * K'ᵀ * (K' * K'ᵀ)⁻¹ = T ∧ K * K'⁻¹ = T ∧
    T⁻¹ = !![1, 1; -1, -2] ∧ T⁻¹ = O'⁻¹ * O ∧ T⁻¹ = O ∧
    A * T = !![-2, -1; 2, 2] ∧ T⁻¹ * A * T = A' ∧ T⁻¹ * B = B' ∧ C * T = C' ∧
    ∀ x : Fin 2 → ℝ,
      (T⁻¹ *ᵥ x) 0 = x 0 + x 1 ∧ (T⁻¹ *ᵥ x) 0 = (C *ᵥ x) 0 ∧
      (T⁻¹ *ᵥ x) 1 = ((C * A) *ᵥ x) 0 ∧ (T⁻¹ *ᵥ x) 1 = -x 0 - 2 * x 1 ∧
      ∀ v : Fin 1 → ℝ, (T⁻¹ *ᵥ x) 1 = (C *ᵥ (A *ᵥ x + B *ᵥ v)) 0 - 2 * v 0 := by
  intro A B C A' B' C' h K O K' O' T
  have hAd : A = Matrix.diagonal ![-1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hpow : ∀ k : ℕ, A ^ k = !![(-1 : ℝ) ^ k, 0; 0, (-2 : ℝ) ^ k] := by
    intro k
    rw [hAd, diagonal_pow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmk : ∀ k : ℕ, markov A B C k = !![(-1 : ℝ) ^ k + (-2 : ℝ) ^ k] := by
    intro k
    simp only [markov, hpow]
    ext i j; fin_cases i; fin_cases j
    simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : A' ^ 2 = (-3 : ℝ) • A' + (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A', sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hrec : ∀ k : ℕ, markov A' B' C' (k + 2) =
      (-3 : ℝ) • markov A' B' C' (k + 1) + (-2 : ℝ) • markov A' B' C' k := by
    intro k
    simp only [markov, pow_add, hsq, pow_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
  have hmk' : ∀ k : ℕ, markov A' B' C' k = !![(-1 : ℝ) ^ k + (-2 : ℝ) ^ k] ∧
      markov A' B' C' (k + 1) = !![(-1 : ℝ) ^ (k + 1) + (-2 : ℝ) ^ (k + 1)] := by
    intro k
    induction k with
    | zero =>
      constructor <;> (ext i j; fin_cases i; fin_cases j
                       norm_num [markov, A', B', C', Matrix.mul_apply, Fin.sum_univ_two])
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, ih.1, ih.2]
      ext i j; fin_cases i; fin_cases j
      simp
      ring
  have hm : ∀ k : ℕ, markov A' B' C' k = markov A B C k := fun k => by rw [(hmk' k).1, hmk]
  have hr : IsRealization A B C h := by
    intro t _
    rw [hAd, ch16e_expm_diagonal]
    ext i j; fin_cases i; fin_cases j
    simp [h, B, C, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply, vecMul, dotProduct]
    ring_nf
  have hr' : IsRealization A' B' C' h := by
    intro t ht
    rw [hr t ht]
    exact mul_expm_mul_eq_of_mul_pow_mul_eq A B C A' B' C' (fun j => (hm j).symm) t
  have hK' : K' = !![2, -3; -3, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [K', ctrbMatrix, A', B', Matrix.mul_apply, Fin.sum_univ_two]
  have hO' : O' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [O', obsMatrix, A', C', Matrix.mul_apply, Fin.sum_univ_two]
  have hK : K = !![1, -1; 1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [K, ctrbMatrix, hpow, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hO : O = !![1, 1; -1, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [O, obsMatrix, hpow, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : K'.det = 1 := by rw [hK', det_fin_two]; norm_num
  have hKu : IsUnit K'.det := by rw [hdet]; exact isUnit_one
  have hKt : K'ᵀ * (K' * K'ᵀ)⁻¹ = K'⁻¹ := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (by rwa [det_transpose]), Matrix.one_mul]
  have hKi : K'⁻¹ = !![5, 3; 3, 2] := by
    rw [hK']
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hKT : K * K'⁻¹ = T := by
    rw [hKi, hK]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hTi : T⁻¹ = !![1, 1; -1, -2] := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hmin : IsMinimalRealization A B C h := by
    refine (LinearSystemsBook.Ch16.minimal_iff h A B C hr).2 ⟨ch16e_ctrl_of_det A B ?_,
      ch16e_obs_of_det A C ?_⟩ <;>
    · rw [det_fin_two]
      norm_num [ctrbMatrix, A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
  have hmin' : IsMinimalRealization A' B' C' h := by
    refine (LinearSystemsBook.Ch16.minimal_iff h A' B' C' hr').2 ⟨ch16e_ctrl_of_det A' B' ?_,
      ch16e_obs_of_det A' C' ?_⟩ <;>
    · rw [det_fin_two]
      norm_num [ctrbMatrix, A', B', C', Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hr, hr', ?_, ?_, ?_, ?_, ?_, hrec, hm, hmin, hmin', hK', hdet, hO', hK, hO, hKt, hKi,
    by rw [Matrix.mul_assoc, hKt, hKT], hKT, hTi, by rw [hO', inv_one, Matrix.one_mul, hO, hTi],
    by rw [hO, hTi], ?_, ?_, ?_, ?_, fun x => ?_⟩
  · ext i j; fin_cases i; fin_cases j; norm_num [C', B', Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j <;> norm_num [C', A', Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    norm_num [C', A', B', Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j <;>
      norm_num [C', A', sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    norm_num [C', A', B', sq, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, T, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hTi]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, A', T, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hTi]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, B', Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j <;> norm_num [C, C', T, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hTi]
    refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩ <;>
      simp [A, B, C, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

/-- `l16:cor:invariants` (part: minimal realizations) Let `h` have a realization
`(A₀, B₀, C₀)` with Hankel rank `n`. Any two minimal realizations of `h` (of any dimensions
`k`, `k'`) have the same characteristic polynomial, the same eigenvalues with the same algebraic
and geometric multiplicities, and the same Jordan structure.
DECISION: "Jordan structure" is the sequence `dim 𝓝((A - λI)^j)`, `j = 0, 1, …`, for every
`λ ∈ ℂ`, which determines the number and sizes of the Jordan blocks of each eigenvalue (no
Jordan form is needed). Geometric multiplicity is `dim 𝓝(A - λI)` over `ℂ`; algebraic
multiplicity is the root multiplicity in the complex characteristic polynomial. -/
theorem minimal_invariants (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) {k k' : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ)
    (A' : Matrix (Fin k') (Fin k') ℝ) (B' : Matrix (Fin k') (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin k') ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    A.charpoly = A'.charpoly ∧
    spectrum ℂ (toℂ A) = spectrum ℂ (toℂ A') ∧
    (∀ μ : ℂ, (toℂ A).charpoly.rootMultiplicity μ = (toℂ A').charpoly.rootMultiplicity μ) ∧
    (∀ μ : ℂ,
      Module.finrank ℂ (LinearMap.ker (toℂ A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)).mulVecLin) =
        Module.finrank ℂ
          (LinearMap.ker (toℂ A' - μ • (1 : Matrix (Fin k') (Fin k') ℂ)).mulVecLin)) ∧
    ∀ (μ : ℂ) (j : ℕ),
      Module.finrank ℂ
          (LinearMap.ker ((toℂ A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)) ^ j).mulVecLin) =
        Module.finrank ℂ
          (LinearMap.ker ((toℂ A' - μ • (1 : Matrix (Fin k') (Fin k') ℂ)) ^ j).mulVecLin) :=
  LinearSystems.minimal_invariants h A₀ B₀ C₀ h₀ hρ A B C A' B' C' hmin hmin'

/-- `l16:cor:invariants` (part: non-minimal realizations) For any realization `(A, B, C)` of `h`
and any Kalman basis `P`, the characteristic polynomial of `A` is that of any minimal realization
of `h` times the characteristic polynomials of the hidden blocks `A₂₂`, `A₃₃`, `A₄₄`. -/
theorem charpoly_hidden (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ)
    (hmin : IsMinimalRealization A' B' C' h) :
    let I := kalIdx A B C
    let Ahat := P⁻¹ * A * P
    A.charpoly = A'.charpoly * (blk (I 1) (I 1) Ahat).charpoly *
      (blk (I 2) (I 2) Ahat).charpoly * (blk (I 3) (I 3) Ahat).charpoly :=
  LinearSystems.charpoly_hidden h A B C hr P hP A' B' C' hmin

/-! ### The Ho–Kalman algorithm -/

/-- `l16:lem:factor` Full-rank factorizations. If `ℋ ∈ ℝ^{q×ℓ}` has rank `n` and
`ℋ = 𝒪𝒞 = 𝒪'𝒞'` with `𝒪, 𝒪' ∈ ℝ^{q×n}` of full column rank and `𝒞, 𝒞' ∈ ℝ^{n×ℓ}` of full row
rank, there is a unique invertible `T` with `𝒪' = 𝒪T`, `𝒞' = T⁻¹𝒞`; moreover `T = 𝒞𝒞'^♯` for
every right inverse `𝒞'^♯` of `𝒞'` and `T⁻¹ = 𝒪'^♯𝒪` for every left inverse `𝒪'^♯` of `𝒪'`. -/
theorem fullRank_factorization {q l : ℕ} (H : Matrix (Fin q) (Fin l) ℝ) (hH : H.rank = n)
    (O O' : Matrix (Fin q) (Fin n) ℝ) (K K' : Matrix (Fin n) (Fin l) ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : H = O * K) (hf' : H = O' * K') :
    (∃! T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ O' = O * T ∧ K' = T⁻¹ * K) ∧
    ∀ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det → O' = O * T → K' = T⁻¹ * K →
      (∀ R : Matrix (Fin l) (Fin n) ℝ, K' * R = 1 → T = K * R) ∧
      (∀ L : Matrix (Fin n) (Fin q) ℝ, L * O' = 1 → T⁻¹ = L * O) :=
  LinearSystems.fullRank_factorization H hH O O' K K' hO hO' hK hK' hf hf'

/-- `l16:thm:hokalman` (part: the data used) `ℋ_{N,N}` and `ℋ^↑_{N,N}` use exactly the first `2N`
parameters `h₀, …, h_{2N-1}`: sequences that agree there have the same two matrices. -/
theorem hankel_uses_first (N : ℕ) (h h' : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (hh : ∀ j : ℕ, j < 2 * N → h j = h' j) :
    hankel h N N = hankel h' N N ∧ hankelShift h N N = hankelShift h' N N :=
  LinearSystems.hankel_uses_first N h h' hh

/-- `l16:thm:hokalman` (part: minimal realization) Let `h` have a realization `(A₀, B₀, C₀)` of
dimension at most `N`, with Markov parameters `h_j`; let `n = rank ℋ_{N,N}`, `ℋ_{N,N} = 𝒪𝒞` a
full-rank factorization (`𝒪 ∈ ℝ^{Np×n}`, `𝒞 ∈ ℝ^{n×Nm}`, both of rank `n`), `𝒪^♯` a left inverse
of `𝒪` and `𝒞^♯` a right inverse of `𝒞`. Then `A = 𝒪^♯ℋ^↑_{N,N}𝒞^♯`, `B` = the first `m`
columns of `𝒞`, `C` = the first `p` rows of `𝒪`, is a minimal realization of `h`.
DECISION: `0 < N` (for `N = 0` there is no first block to take `B`, `C` from); the
"impulse response with a realization of dimension at most `N`" is `h` with the realization
`(A₀, B₀, C₀)`, and its first `2N` Markov parameters are `markov A₀ B₀ C₀ j`, `j < 2N`
(`hankel_uses_first`: nothing else is used). -/
theorem ho_kalman (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n)
    (O : Matrix (Fin N × Fin p) (Fin n) ℝ) (K : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (L : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1)
    (R : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) :
    IsMinimalRealization (L * hankelShift (markov A₀ B₀ C₀) N N * R)
      (K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b)))
      (O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id) h :=
  LinearSystems.ho_kalman h N hN A₀ B₀ C₀ hk h₀ hn O K hf hO hK L hL R hR

/-- `l16:thm:hokalman` (part: similar realizations) Different factorizations and inverses give
similar realizations: for two choices `(𝒪, 𝒞, 𝒪^♯, 𝒞^♯)` and `(𝒪₂, 𝒞₂, 𝒪₂^♯, 𝒞₂^♯)` the two
triples `(A, B, C)`, `(A₂, B₂, C₂)` satisfy `A₂ = T⁻¹AT`, `B₂ = T⁻¹B`, `C₂ = CT` for an invertible
`T`. DECISION: hypotheses as in `ho_kalman`. -/
theorem ho_kalman_similar (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n)
    (O O₂ : Matrix (Fin N × Fin p) (Fin n) ℝ) (K K₂ : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (hf₂ : hankel (markov A₀ B₀ C₀) N N = O₂ * K₂) (hO₂ : O₂.rank = n) (hK₂ : K₂.rank = n)
    (L L₂ : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1) (hL₂ : L₂ * O₂ = 1)
    (R R₂ : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) (hR₂ : K₂ * R₂ = 1) :
    let A := L * hankelShift (markov A₀ B₀ C₀) N N * R
    let B := K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b))
    let C := O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id
    let A₂ := L₂ * hankelShift (markov A₀ B₀ C₀) N N * R₂
    let B₂ := K₂.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b))
    let C₂ := O₂.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ A₂ = T⁻¹ * A * T ∧ B₂ = T⁻¹ * B ∧
      C₂ = C * T :=
  LinearSystems.ho_kalman_similar h N hN A₀ B₀ C₀ hk h₀ hn O O₂ K K₂ hf hO hK hf₂ hO₂ hK₂ L L₂ hL
    hL₂ R R₂ hR hR₂

/-- Helper (no book label, l16:ex:hokalman): `μ ∈ σ(M)` for a `2 × 2` complex matrix iff
`det(μI - M) = 0`, written out. -/
lemma ch16e_mem_spectrum_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_two]
  simp

set_option linter.flexible false in
/-- `l16:ex:hokalman` Realizing a sequence. From `h₀, …, h₅ = 2, -3, 5, -9, 17, -33` (at most
three states), `N = 3`: `ℋ_{3,3}`, `ℋ^↑_{3,3}` as displayed, `n = rank ℋ_{3,3} = 2`;
`r₃ = -2r₁ - 3r₂`; `𝒪 = [I₂; -2 -3]`, `𝒞` = the first two rows of `ℋ_{3,3}`, `𝒪𝒞 = ℋ_{3,3}`
(a full-rank factorization); `𝒪^♯ = [I₂ 0]` is a left inverse; `[2 -3; -3 5]` has determinant
`1` and inverse `[5 3; 3 2]`; `𝒞^♯ = [5 3; 3 2; 0 0]` is a right inverse; `𝒪^♯ℋ^↑ ` = the first
two rows of `ℋ^↑`, `A = [0 1; -2 -3]`, `B = (2, -3)ᵀ`, `C = [1 0]`, the companion realization,
whose first six Markov parameters are the data; characteristic polynomial `s² + 3s + 2`, modes
`-1`, `-2`.
DECISION: the six numbers are the sequence `hs` (`0` from `h₆` on; `hankel_uses_first`: the
padding is never used). -/
theorem hoKalman_example :
    let hs : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun k => !![[2, -3, 5, -9, 17, -33].getD k 0]
    let H := (hankel hs 3 3).submatrix (fun i : Fin 3 => (i, (0 : Fin 1)))
      (fun j : Fin 3 => (j, (0 : Fin 1)))
    let Hs := (hankelShift hs 3 3).submatrix (fun i : Fin 3 => (i, (0 : Fin 1)))
      (fun j : Fin 3 => (j, (0 : Fin 1)))
    let O : Matrix (Fin 3 × Fin 1) (Fin 2) ℝ :=
      (!![1, 0; 0, 1; -2, -3] : Matrix (Fin 3) (Fin 2) ℝ).submatrix Prod.fst id
    let K : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ :=
      (!![2, -3, 5; -3, 5, -9] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id Prod.fst
    let L : Matrix (Fin 2) (Fin 3 × Fin 1) ℝ :=
      (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id Prod.fst
    let R : Matrix (Fin 3 × Fin 1) (Fin 2) ℝ :=
      (!![5, 3; 3, 2; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ).submatrix Prod.fst id
    let A := L * hankelShift hs 3 3 * R
    let B := K.submatrix id (fun b : Fin 1 => ((0 : Fin 3), b))
    let C := O.submatrix (fun a : Fin 1 => ((0 : Fin 3), a)) id
    H = !![2, -3, 5; -3, 5, -9; 5, -9, 17] ∧
    Hs = !![-3, 5, -9; 5, -9, 17; -9, 17, -33] ∧
    (hankel hs 3 3).rank = 2 ∧
    H 2 = (-2 : ℝ) • H 0 + (-3 : ℝ) • H 1 ∧
    O * K = hankel hs 3 3 ∧ O.rank = 2 ∧ K.rank = 2 ∧
    L * O = 1 ∧
    (!![2, -3; -3, 5] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
    (!![2, -3; -3, 5] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![5, 3; 3, 2] ∧
    K * R = 1 ∧
    L * hankelShift hs 3 3 =
      (!![-3, 5, -9; 5, -9, 17] : Matrix (Fin 2) (Fin 3) ℝ).submatrix id Prod.fst ∧
    A = !![0, 1; -2, -3] ∧ B = !![2; -3] ∧ C = !![1, 0] ∧
    (∀ k : ℕ, k < 6 → markov A B C k = hs k) ∧
    A.charpoly = Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + Polynomial.C 2 ∧
    spectrum ℂ (toℂ A) = {-1, -2} := by
  intro hs H Hs O K L R A B C
  have hH : H = !![2, -3, 5; -3, 5, -9; 5, -9, 17] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, hankel, hs]
  have hHs : Hs = !![-3, 5, -9; 5, -9, 17; -9, 17, -33] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Hs, hankelShift, hs]
  have hOK : O * K = hankel hs 3 3 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      norm_num [O, K, hankel, hs, Matrix.mul_apply, Fin.sum_univ_two]
  have hLO : L * O = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, O, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hKR : K * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, R, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hA : A = !![0, 1; -2, -3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, L, R, hankelShift, hs, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hB : B = !![2; -3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, K]
  have hC : C = !![1, 0] := by
    ext i j; fin_cases i; fin_cases j <;> simp [C, O]
  refine ⟨hH, hHs, ?_, ?_, hOK, ?_, ?_, hLO, ?_, ?_, hKR, ?_, hA, hB, hC, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (ch16e_hankel_rank_ge hs (by simp [hs]) (by simp [hs]) (by simp [hs]))
    simpa using ch16e_rank_le_of_factor _ O K hOK.symm
  · rw [hH]; ext j; fin_cases j <;> simp <;> norm_num
  · refine le_antisymm (by simpa using rank_le_card_width O) ?_
    simpa using ch16e_le_rank_of_inv O L 1 (by rw [Matrix.mul_one, hLO])
  · refine le_antisymm (by simpa using rank_le_card_height K) ?_
    simpa using ch16e_le_rank_of_inv K 1 R (by rw [Matrix.one_mul, hKR])
  · rw [det_fin_two]; norm_num
  · refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases b <;>
      norm_num [L, hankelShift, hs, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rw [hA, hB, hC]
    intro k hk
    interval_cases k <;>
      (ext i j; fin_cases i; fin_cases j
       norm_num [markov, hs, pow_succ, Matrix.mul_apply, Fin.sum_univ_two])
  · rw [hA, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [Polynomial.C_ofNat]
  · rw [hA]
    ext μ
    rw [ch16e_mem_spectrum_fin_two]
    simp only [toℂ, map_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    constructor
    · intro h
      have h' : (μ + 1) * (μ + 2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h | h
      · left; linear_combination h
      · right; linear_combination h
    · rintro (rfl | rfl) <;> norm_num

/-! ### Gramians, their product and the Hankel singular values (`A` Hurwitz) -/

/-- `l16:pro:transform` Gramians under a change of coordinates `x = Pz`: `Ŵ_c = P⁻¹W_cP⁻ᵀ`,
`Ŵ_o = PᵀW_oP`, `Ŵ_cŴ_o = P⁻¹W_cW_oP`; the eigenvalues of the product, with their
multiplicities (the characteristic polynomial), are the same in every coordinate system.
Standing assumption: `A` Hurwitz. -/
theorem gramians_transform (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Wc' := gramianInf (P⁻¹ * A * P) (P⁻¹ * B)
    let Wo' := obsGramianInf (P⁻¹ * A * P) (C * P)
    Wc' = P⁻¹ * Wc * (P⁻¹)ᵀ ∧ Wo' = Pᵀ * Wo * P ∧ Wc' * Wo' = P⁻¹ * (Wc * Wo) * P ∧
    (Wc' * Wo').charpoly = (Wc * Wo).charpoly :=
  LinearSystems.gramians_transform A B C hA P hP

/-- Helper (l16 examples): `μ ∈ σ(M)` for a `2 × 2` matrix iff `det(μI - M) = 0`, written out. -/
theorem ch16f_mem_spectrum_fin_two {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    μ ∈ spectrum K M ↔ (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_two]
  simp

/-- Helper (l16 examples): the spectrum of a real `2 × 2` matrix whose characteristic
polynomial factors as `(s - a)(s - b)` over `ℝ`. -/
theorem ch16f_spectrum_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (h : ∀ μ : ℂ, (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - a) * (μ - b)) :
    spectrum ℂ (toℂ M) = {(a : ℂ), (b : ℂ)} := by
  ext μ
  rw [ch16f_mem_spectrum_fin_two]
  simp only [toℂ, map_apply, h, mul_eq_zero, sub_eq_zero, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Helper (l16 examples): a real `2 × 2` matrix whose characteristic polynomial factors as
`(s - a)(s - b)` with `a, b < 0` is Hurwitz. -/
theorem ch16f_isHurwitz_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (ha : a < 0)
    (hb : b < 0)
    (h : ∀ μ : ℂ, (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - a) * (μ - b)) :
    IsHurwitz M := by
  intro μ hμ
  rw [ch16f_spectrum_fin_two M a b h] at hμ
  rcases hμ with rfl | rfl
  · simpa using ha
  · simpa using hb

/-- Helper (l16 examples): the inverse of a `2 × 2` diagonal matrix with nonzero entries. -/
theorem ch16f_inv_diag_two (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (!![α, 0; 0, β] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![α⁻¹, 0; 0, β⁻¹] := by
  apply Matrix.inv_eq_left_inv
  ext i j; fin_cases i <;> fin_cases j <;> simp [hα, hβ]

set_option linter.flexible false in
/-- `l16:ex:scaling` Scaling the coordinates. `A = diag(-1, -2)`, `B = diag(1, 2)`,
`C = diag(2, 1)`: the Lyapunov equations hold with `W_c = diag(1/2, 1)`, `W_o = diag(2, 1/4)`,
`W_cW_o = diag(1, 1/4)`. For `P = diag(α, β)`, `α, β ≠ 0`: `Ŵ_c = diag(1/(2α²), 1/β²)`,
`Ŵ_o = diag(2α², β²/4)`, `Ŵ_cŴ_o = diag(1, 1/4)`; and the choice of `α, β` makes `Ŵ_c`, and
also `Ŵ_o`, any positive diagonal matrix.
DECISION: "the eigenvalues of `Ŵ_c` can be made anything" is: for all `a, b > 0` there are
`α, β ≠ 0` with `Ŵ_c = diag(a, b)` (a Gramian is positive definite, so "anything" means any
positive values); likewise for `Ŵ_o`. -/
theorem scaling_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let P : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun α β => !![α, 0; 0, β]
    IsHurwitz A ∧
    A * Wc + Wc * Aᵀ = -(B * Bᵀ) ∧ Aᵀ * Wo + Wo * A = -(Cᵀ * C) ∧
    Wc = !![1 / 2, 0; 0, 1] ∧ Wo = !![2, 0; 0, 1 / 4] ∧ Wc * Wo = !![1, 0; 0, 1 / 4] ∧
    (∀ α β : ℝ, α ≠ 0 → β ≠ 0 →
      gramianInf ((P α β)⁻¹ * A * P α β) ((P α β)⁻¹ * B) =
        !![1 / (2 * α ^ 2), 0; 0, 1 / β ^ 2] ∧
      obsGramianInf ((P α β)⁻¹ * A * P α β) (C * P α β) = !![2 * α ^ 2, 0; 0, β ^ 2 / 4] ∧
      gramianInf ((P α β)⁻¹ * A * P α β) ((P α β)⁻¹ * B) *
          obsGramianInf ((P α β)⁻¹ * A * P α β) (C * P α β) = !![1, 0; 0, 1 / 4]) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
      gramianInf ((P α β)⁻¹ * A * P α β) ((P α β)⁻¹ * B) = !![a, 0; 0, b]) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
      obsGramianInf ((P α β)⁻¹ * A * P α β) (C * P α β) = !![a, 0; 0, b]) := by
  intro A B C Wc Wo P
  have hA : IsHurwitz A :=
    ch16f_isHurwitz_fin_two _ (-1) (-2) (by norm_num) (by norm_num) fun μ => by simp [A]
  have hWc : Wc = !![1 / 2, 0; 0, 1] := by
    refine ((gramianInf_spec A B hA).2.2.1 _ ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hWo : Wo = !![2, 0; 0, 1 / 4] := by
    refine ((obsGramianInf_spec A C hA).2.2.2.2.1 _ ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPAP : ∀ α β : ℝ, α ≠ 0 → β ≠ 0 → (P α β)⁻¹ * A * P α β = A := by
    intro α β hα hβ
    have hdet : IsUnit (P α β).det := by
      simpa [P, det_fin_two] using mul_ne_zero hα hβ
    have hcomm : A * P α β = P α β * A := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, P, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]
  have hGc : ∀ α β : ℝ, α ≠ 0 → β ≠ 0 →
      gramianInf ((P α β)⁻¹ * A * P α β) ((P α β)⁻¹ * B) =
        !![1 / (2 * α ^ 2), 0; 0, 1 / β ^ 2] := by
    intro α β hα hβ
    rw [hPAP α β hα hβ]
    refine ((gramianInf_spec A _ hA).2.2.1 _ ?_).symm
    simp only [P, ch16f_inv_diag_two α β hα hβ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> field_simp <;> ring
  have hGo : ∀ α β : ℝ, α ≠ 0 → β ≠ 0 →
      obsGramianInf ((P α β)⁻¹ * A * P α β) (C * P α β) = !![2 * α ^ 2, 0; 0, β ^ 2 / 4] := by
    intro α β hα hβ
    rw [hPAP α β hα hβ]
    refine ((obsGramianInf_spec A _ hA).2.2.2.2.1 _ ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, P, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hA, (gramianInf_spec A B hA).2.1, (obsGramianInf_spec A C hA).2.2.2.1, hWc, hWo, ?_,
    fun α β hα hβ => ⟨hGc α β hα hβ, hGo α β hα hβ, ?_⟩, fun a b ha hb => ?_,
    fun a b ha hb => ?_⟩
  · rw [hWc, hWo]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · rw [hGc α β hα hβ, hGo α β hα hβ]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 2 * a :=
      ⟨Real.sqrt (2 * a), by positivity, Real.sq_sqrt (by positivity)⟩
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = b :=
      ⟨Real.sqrt b, by positivity, Real.sq_sqrt hb.le⟩
    refine ⟨1 / s, 1 / r, by positivity, by positivity, ?_⟩
    rw [hGc _ _ (by positivity) (by positivity)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hs, hr]
    ring
  · obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = a / 2 :=
      ⟨Real.sqrt (a / 2), by positivity, Real.sq_sqrt (by positivity)⟩
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = b :=
      ⟨Real.sqrt b, by positivity, Real.sq_sqrt hb.le⟩
    refine ⟨s, 2 * r, by positivity, by positivity, ?_⟩
    rw [hGo _ _ (by positivity) (by positivity)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_pow, hs, hr] <;> ring

/-- `l16:lem:xyyx` For `X, Y ∈ ℝ^{n×n}`, `det(sI - XY) = det(sI - YX)`; hence `XY` and `YX` have the
same eigenvalues with the same algebraic multiplicities. -/
theorem xy_yx_charpoly (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X * Y).charpoly = (Y * X).charpoly ∧
    spectrum ℂ (toℂ (X * Y)) = spectrum ℂ (toℂ (Y * X)) ∧
    ∀ μ : ℂ, (toℂ (X * Y)).charpoly.rootMultiplicity μ =
      (toℂ (Y * X)).charpoly.rootMultiplicity μ :=
  LinearSystems.xy_yx_charpoly X Y

/-- `l16:pro:product` Eigenvalues of the Gramian product (`A` Hurwitz, standing). For the
positive semidefinite square root `S = W_c^{1/2}`, `W_cW_o` and the symmetric positive
semidefinite `SW_oS` have the same characteristic polynomial; the eigenvalues of `W_cW_o` are
real and nonnegative; the number of nonzero ones, with multiplicity, is `n₁ = dim Z₁`; and all
`n` are positive iff the realization is minimal (for its own impulse response).
DECISION: "the PSD square root" is any `S ⪰ 0` with `S² = W_c` (unique, l04:thm:spectral); the
number of nonzero eigenvalues is `n` minus the multiplicity of the root `0`. -/
theorem gramian_product_eigs (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosSemidef) (hS2 : S * S = gramianInf A B) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    (Wc * Wo).charpoly = (S * Wo * S).charpoly ∧ (S * Wo * S).PosSemidef ∧
    (∀ μ ∈ spectrum ℂ (toℂ (Wc * Wo)), μ.im = 0 ∧ 0 ≤ μ.re) ∧
    n - (Wc * Wo).charpoly.rootMultiplicity 0 = Module.finrank ℝ (kalZ A B C 0) ∧
    ((∀ μ ∈ spectrum ℂ (toℂ (Wc * Wo)), 0 < μ.re) ↔
      IsMinimalRealization A B C (fun t => C * expm A t * B)) :=
  LinearSystems.gramian_product_eigs A B C hA S hS hS2

/-- `l16:def:hsv` `σ` lists the Hankel singular values of `(A, B, C)`, `A` Hurwitz, iff
`σ₁ ≥ ⋯ ≥ σₙ ≥ 0` and the `σᵢ²` are the eigenvalues of `W_cW_o` with multiplicity
(`IsHSV`, unfolded). -/
theorem hsv_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) :
    IsHSV A B C σ ↔ IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      (gramianInf A B * obsGramianInf A C).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (σ i ^ 2)) :=
  LinearSystems.hsv_spec A B C σ

/-- `l16:def:hsv` (part: well defined) For `A` Hurwitz the Hankel singular values exist and are
unique: exactly one antitone nonnegative `σ` has `σᵢ²` as the eigenvalues of `W_cW_o`.
DECISION: the book's definition presupposes this (the eigenvalues are real and nonnegative by
l16:pro:product); it is stated so that "the Hankel singular values" names one vector. -/
theorem hsv_exists_unique (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    ∃! σ : Fin n → ℝ, IsHSV A B C σ :=
  LinearSystems.hsv_exists_unique A B C hA

/-- `l16:thm:hankelop` The Hankel operator (`A` Hurwitz). With `𝓛_{r,∞}u = ∫_{-∞}^0 e^{-Aτ}Bu(τ)dτ`
on finite-energy past inputs (`PastInput`, `pastReachOp`) and `𝓛_{o,∞}x = Ce^{At}x` on
`t ≥ 0` (`obsOp`): `𝓛_{r,∞}^* x = Bᵀe^{-Aᵀτ}x` (`pastReachAdj`) is a finite-energy past input and
the adjoint of `𝓛_{r,∞}`, and `𝓛_{r,∞}𝓛_{r,∞}^* = W_c`; `𝓛_{o,∞}x` is continuous of finite
energy on `[0, ∞)`, `𝓛_{o,∞}^* y = ∫_0^∞ e^{Aᵀt}Cᵀy(t)dt` (`obsInfAdj`) is its adjoint, and
`𝓛_{o,∞}^*𝓛_{o,∞} = W_o`; `Γ = 𝓛_{o,∞}𝓛_{r,∞}` is
`(Γu)(t) = ∫_{-∞}^0 Ce^{A(t-τ)}Bu(τ)dτ = ∫_{-∞}^0 h(t-τ)u(τ)dτ`, `t ≥ 0`; and every nonzero real
`μ` is an eigenvalue of `Γ^*Γ` with multiplicity equal to its multiplicity as an eigenvalue of
`W_cW_o` (in particular `0` when it is not one).
DECISION: input class square-integrable on `(-∞, 0]` (the book: piecewise continuous of finite
energy), outputs continuous of finite energy on `[0, ∞)`, inner products `∫ u ⬝ v`; the adjoints
are given by their formulas, and the adjoint identities are claims; `Γ^* = 𝓛_{r,∞}^*𝓛_{o,∞}^*`;
the multiplicity of an eigenvalue `μ` of the self-adjoint `Γ^*Γ` is the dimension of its
eigenspace (claimed finite-dimensional), that of `W_cW_o` the root multiplicity in its
characteristic polynomial (the eigenvalues of `W_cW_o` are real: l16:pro:product). -/
theorem hankel_operator (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A) :
    let Wc := gramianInf A B
    let Wo := obsGramianInf A C
    let Γ : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun u => obsOp A C (pastReachOp A B u)
    let ΓsΓ : (ℝ → Fin m → ℝ) → ℝ → Fin m → ℝ :=
      fun u => pastReachAdj A B (obsInfAdj A C (Γ u))
    (∀ x : Fin n → ℝ, PastInput (pastReachAdj A B x)) ∧
    (∀ u : ℝ → Fin m → ℝ, PastInput u → ∀ x : Fin n → ℝ,
      pastReachOp A B u ⬝ᵥ x = ∫ τ in Set.Iic 0, u τ ⬝ᵥ pastReachAdj A B x τ) ∧
    (∀ x : Fin n → ℝ, pastReachOp A B (pastReachAdj A B x) = Wc *ᵥ x) ∧
    (∀ x : Fin n → ℝ, ContinuousOn (obsOp A C x) (Set.Ici 0) ∧
      MemLp (obsOp A C x) 2 (volume.restrict (Set.Ioi 0))) ∧
    (∀ y : ℝ → Fin p → ℝ, ContinuousOn y (Set.Ici 0) →
      MemLp y 2 (volume.restrict (Set.Ioi 0)) → ∀ x : Fin n → ℝ,
        ∫ t in Set.Ioi 0, obsOp A C x t ⬝ᵥ y t = x ⬝ᵥ obsInfAdj A C y) ∧
    (∀ x : Fin n → ℝ, obsInfAdj A C (obsOp A C x) = Wo *ᵥ x) ∧
    (∀ u : ℝ → Fin m → ℝ, PastInput u → ∀ t : ℝ, 0 ≤ t →
      Γ u t = ∫ τ in Set.Iic 0, C *ᵥ (expm A (t - τ) *ᵥ (B *ᵥ u τ)) ∧
      Γ u t = ∫ τ in Set.Iic 0, (C * expm A (t - τ) * B) *ᵥ u τ) ∧
    ∀ μ : ℝ, μ ≠ 0 →
      FiniteDimensional ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) ∧
      Module.finrank ℝ (Submodule.span ℝ {u | PastInput u ∧ ΓsΓ u = μ • u}) =
        (Wc * Wo).charpoly.rootMultiplicity μ :=
  LinearSystems.hankel_operator A B C hA

/-- Helper (l16 examples): a `2 × 2` characteristic polynomial from its trace and
determinant. -/
theorem ch16f_charpoly_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ)
    (htr : M.trace = a + b) (hdet : M.det = a * b) :
    M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  rw [Matrix.charpoly_fin_two, htr, hdet, map_add, map_mul]
  ring

/-- Helper (l16 examples): a two-entry vector `![a, b]` with `b ≤ a` is antitone. -/
theorem ch16f_antitone_two (a b : ℝ) (h : b ≤ a) : Antitone ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

set_option linter.flexible false in
/-- `l16:ex:decoupledhsv` Hankel singular values of the two-mode system of l16:ex:decoupled:
`W_c = W_o = W = [1/2 1/3; 1/3 1/4]`, `W_cW_o = W²`; the Hankel singular values are the
eigenvalues `σ₁,₂ = 3/8 ± √73/24` of `W`, approximately `0.731` and `0.019`. In the companion
coordinates (`T = [2 1; -1 -1]`): `T⁻¹WT⁻ᵀ`, `TᵀWT` as displayed, which satisfy the Lyapunov
equations of `(A', B', C')` and are its Gramians; their eigenvalues are `17/8 ± √2593/24`
(about `4.25` and `0.003`) and `1/2 ± √34/12`; `det(Ŵ_cŴ_o - λI) = det(W² - λI)`, with roots
`σ₁²`, `σ₂²`; `σ₁/σ₂ ≈ 38`.
DECISION: "approximately" is within `0.001` (`0.005` for `4.25`, `0.0005` for `0.003`, `0.5`
for `38`). -/
theorem decoupled_hsv_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 3; 1 / 3, 1 / 4]
    let σ₁ : ℝ := 3 / 8 + Real.sqrt 73 / 24
    let σ₂ : ℝ := 3 / 8 - Real.sqrt 73 / 24
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; -1, -1]
    let A' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -2, -3]
    let B' : Matrix (Fin 2) (Fin 1) ℝ := !![2; -3]
    let C' : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let Wc' : Matrix (Fin 2) (Fin 2) ℝ := !![17 / 12, -2; -2, 17 / 6]
    let Wo' : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 12, 1 / 4; 1 / 4, 1 / 12]
    let ν₁ : ℝ := 17 / 8 + Real.sqrt 2593 / 24
    let ν₂ : ℝ := 17 / 8 - Real.sqrt 2593 / 24
    gramianInf A B = W ∧ obsGramianInf A C = W ∧ gramianInf A B * obsGramianInf A C = W * W ∧
    IsHSV A B C ![σ₁, σ₂] ∧ spectrum ℂ (toℂ W) = {(σ₁ : ℂ), (σ₂ : ℂ)} ∧
    |σ₁ - 0.731| < 0.001 ∧ |σ₂ - 0.019| < 0.001 ∧
    T⁻¹ * W * (T⁻¹)ᵀ = Wc' ∧ Tᵀ * W * T = Wo' ∧
    A' * Wc' + Wc' * A'ᵀ = -(B' * B'ᵀ) ∧ A'ᵀ * Wo' + Wo' * A' = -(C'ᵀ * C') ∧
    gramianInf A' B' = Wc' ∧ obsGramianInf A' C' = Wo' ∧
    spectrum ℂ (toℂ Wc') = {(ν₁ : ℂ), (ν₂ : ℂ)} ∧
    |ν₁ - 4.25| < 0.005 ∧ |ν₂ - 0.003| < 0.0005 ∧
    spectrum ℂ (toℂ Wo') =
      {((1 / 2 + Real.sqrt 34 / 12 : ℝ) : ℂ), ((1 / 2 - Real.sqrt 34 / 12 : ℝ) : ℂ)} ∧
    (Wc' * Wo').charpoly = (W * W).charpoly ∧
    (W * W).charpoly =
      (Polynomial.X - Polynomial.C (σ₁ ^ 2)) * (Polynomial.X - Polynomial.C (σ₂ ^ 2)) ∧
    |σ₁ / σ₂ - 38| < 0.5 := by
  intro A B C W σ₁ σ₂ T A' B' C' Wc' Wo' ν₁ ν₂
  have hA : IsHurwitz A :=
    ch16f_isHurwitz_fin_two _ (-1) (-2) (by norm_num) (by norm_num) fun μ => by simp [A]
  have hA' : IsHurwitz A' :=
    ch16f_isHurwitz_fin_two _ (-1) (-2) (by norm_num) (by norm_num) fun μ => by
      simp [A']; ring
  have hWc : gramianInf A B = W := by
    refine ((gramianInf_spec A B hA).2.2.1 _ ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, W, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hWo : obsGramianInf A C = W := by
    refine ((obsGramianInf_spec A C hA).2.2.2.2.1 _ ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, W, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLc : A' * Wc' + Wc' * A'ᵀ = -(B' * B'ᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A', B', Wc', Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hLo : A'ᵀ * Wo' + Wo' * A' = -(C'ᵀ * C') := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A', C', Wo', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  -- `√73`
  have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hs1 : 8.544 < Real.sqrt 73 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : Real.sqrt 73 < 8.5443 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hσ₂ : 0 < σ₂ := by simp only [σ₂]; linarith
  have hσ₁₂ : σ₂ ≤ σ₁ := by simp only [σ₁, σ₂]; linarith [Real.sqrt_nonneg 73]
  have hcp : (W * W).charpoly =
      (Polynomial.X - Polynomial.C (σ₁ ^ 2)) * (Polynomial.X - Polynomial.C (σ₂ ^ 2)) := by
    have h12 : σ₁ * σ₂ = 1 / 72 := by simp only [σ₁, σ₂]; linear_combination (-1 / 576 : ℝ) * hs
    have hp : σ₁ + σ₂ = 3 / 4 := by simp only [σ₁, σ₂]; ring
    refine ch16f_charpoly_fin_two_eq _ _ _ ?_ ?_
    · rw [show σ₁ ^ 2 + σ₂ ^ 2 = (σ₁ + σ₂) ^ 2 - 2 * (σ₁ * σ₂) by ring, h12, hp]
      simp [W, Matrix.trace, Fin.sum_univ_two]
      norm_num
    · rw [show σ₁ ^ 2 * σ₂ ^ 2 = (σ₁ * σ₂) ^ 2 by ring, h12]
      simp [W, det_fin_two]
      norm_num
  -- `√2593`
  have ht : Real.sqrt 2593 ^ 2 = 2593 := Real.sq_sqrt (by norm_num)
  have ht1 : 50.92 < Real.sqrt 2593 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have ht2 : Real.sqrt 2593 < 50.93 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 34 ^ 2 = 34 := Real.sq_sqrt (by norm_num)
  have hTinv : T⁻¹ = !![1, 1; -1, -2] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  refine ⟨hWc, hWo, by rw [hWc, hWo], ⟨hA, ch16f_antitone_two _ _ hσ₁₂, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_, hLc, hLo, ((gramianInf_spec A' B' hA').2.2.1 _ hLc).symm,
    ((obsGramianInf_spec A' C' hA').2.2.2.2.1 _ hLo).symm, ?_, ?_, ?_, ?_, ?_, hcp, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · rw [hWc, hWo, hcp, Fin.prod_univ_two]; simp
  · refine ch16f_spectrum_fin_two _ _ _ fun μ => ?_
    have hsC : ((Real.sqrt 73 : ℝ) : ℂ) ^ 2 = 73 := by exact_mod_cast hs
    simp [W, σ₁, σ₂]
    linear_combination (1 / 576 : ℂ) * hsC
  · simp only [σ₁]; rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · simp only [σ₂]; rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · rw [hTinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Wc', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, W, Wo', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine ch16f_spectrum_fin_two _ _ _ fun μ => ?_
    have htC : ((Real.sqrt 2593 : ℝ) : ℂ) ^ 2 = 2593 := by exact_mod_cast ht
    simp [Wc', ν₁, ν₂]
    linear_combination (1 / 576 : ℂ) * htC
  · simp only [ν₁]; rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · simp only [ν₂]; rw [abs_sub_lt_iff]; constructor <;> norm_num <;> linarith
  · refine ch16f_spectrum_fin_two _ _ _ fun μ => ?_
    have huC : ((Real.sqrt 34 : ℝ) : ℂ) ^ 2 = 34 := by exact_mod_cast hu
    simp [Wo']
    linear_combination (1 / 144 : ℂ) * huC
  · have htr : (Wc' * Wo').trace = (W * W).trace := by
      simp [Wc', Wo', W, Matrix.trace, Fin.sum_univ_two]; norm_num
    have hdt : (Wc' * Wo').det = (W * W).det := by
      simp [Wc', Wo', W, det_fin_two]; norm_num
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdt]
  · rw [abs_sub_lt_iff]
    simp only [σ₁, σ₂]
    have h0 : 0 < 3 / 8 - Real.sqrt 73 / 24 := by linarith
    constructor
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]; norm_num; linarith
    · rw [sub_lt_comm, lt_div_iff₀ h0]; norm_num; linarith

/-! ### Balanced realizations -/

/-- `l16:def:balanced` `(A, B, C)`, `A` Hurwitz, is balanced with `Σ = diag(σ₁, …, σₙ)`,
`σ₁ ≥ ⋯ ≥ σₙ ≥ 0`, iff `W_c = W_o = Σ` (`IsBalanced`, unfolded). -/
theorem balanced_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) :
    IsBalanced A B C σ ↔ IsHurwitz A ∧ Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      gramianInf A B = diagonal σ ∧ obsGramianInf A C = diagonal σ :=
  LinearSystems.balanced_spec A B C σ

/-- `l16:thm:balanced` Balancing transformation. For a minimal realization with `A` Hurwitz:
`W_c > 0` and `W_o > 0`; for any `R` with `W_c = RᵀR` and any spectral decomposition
`RW_oRᵀ = UΣ²Uᵀ` (`U` orthogonal, `σ₁ ≥ ⋯ ≥ σₙ > 0`), `T = RᵀUΣ^{-1/2}` is invertible, the
realization `(T⁻¹AT, T⁻¹B, CT)` is balanced with Gramians `Σ`, and the `σᵢ` are the Hankel
singular values of `(A, B, C)`.
DECISION: "minimal" is minimal for its own impulse response `Ce^{At}B`. -/
theorem balancing (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (hA : IsHurwitz A)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B))
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : gramianInf A B = Rᵀ * R)
    (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (σ : Fin n → ℝ) (hσ : Antitone σ)
    (hσpos : ∀ i, 0 < σ i)
    (hspec : R * obsGramianInf A C * Rᵀ = U * diagonal (fun i => σ i ^ 2) * Uᵀ) :
    let T := Rᵀ * U * diagonal (fun i => 1 / Real.sqrt (σ i))
    (gramianInf A B).PosDef ∧ (obsGramianInf A C).PosDef ∧
    IsUnit T.det ∧ IsBalanced (T⁻¹ * A * T) (T⁻¹ * B) (C * T) σ ∧
    gramianInf (T⁻¹ * A * T) (T⁻¹ * B) = diagonal σ ∧
    obsGramianInf (T⁻¹ * A * T) (C * T) = diagonal σ ∧
    IsHSV A B C σ :=
  LinearSystems.balancing A B C hA hmin R hR U hU σ hσ hσpos hspec

/-- Helper (l16 examples): `e^{diag(d) t} = diag(e^{d_i t})`. -/
theorem ch16f_expm_diagonal (d : Fin n → ℝ) (t : ℝ) :
    expm (Matrix.diagonal d) t = Matrix.diagonal fun i => Real.exp (t * d i) := by
  unfold expm
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i
  simp [Real.exp_eq_exp_ℝ, Pi.smul_apply, smul_eq_mul]

/-- Helper (l16:ex:balance): the pointwise dot product of two square-integrable signals is
integrable. -/
theorem ch16f_integrable_dot {ι : Type*} [Fintype ι] {μ : Measure ℝ} (u v : ℝ → ι → ℝ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun t => u t ⬝ᵥ v t) μ := by
  simp only [dotProduct]
  exact integrable_finsetSum _ fun i _ =>
    (memLp_pi_iff.1 hu i).integrable_mul (memLp_pi_iff.1 hv i)

/-- Helper (l16:ex:balance): minimum energy from rest at `-∞` (from l16:thm:hankelop). If
`W_c η = x`, every past input reaching `x` has energy at least `x ⬝ η`, and the input
`𝓛_{r,∞}^* η` reaches `x` with energy exactly `x ⬝ η`. -/
theorem ch16f_min_energy (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : IsHurwitz A) (x η : Fin n → ℝ) (hη : gramianInf A B *ᵥ η = x) :
    (∀ u : ℝ → Fin m → ℝ, PastInput u → pastReachOp A B u = x →
      x ⬝ᵥ η ≤ ∫ τ in Set.Iic 0, u τ ⬝ᵥ u τ) ∧
    ∃ u : ℝ → Fin m → ℝ, PastInput u ∧ pastReachOp A B u = x ∧
      ∫ τ in Set.Iic 0, u τ ⬝ᵥ u τ = x ⬝ᵥ η := by
  obtain ⟨hk1, hk2, hk3, -⟩ :=
    LinearSystemsBook.Ch16.hankel_operator A B (0 : Matrix (Fin 1) (Fin n) ℝ) hA
  set v := pastReachAdj A B η with hv_def
  have hv : PastInput v := hk1 η
  have hvx : pastReachOp A B v = x := by rw [hk3, hη]
  have hvv : ∫ τ in Set.Iic 0, v τ ⬝ᵥ v τ = x ⬝ᵥ η := by rw [← hk2 v hv η, hvx]
  refine ⟨fun u hu hux => ?_, v, hv, hvx, hvv⟩
  have huv : ∫ τ in Set.Iic 0, u τ ⬝ᵥ v τ = x ⬝ᵥ η := by rw [← hk2 u hu η, hux]
  have iuu := ch16f_integrable_dot u u hu hu
  have iuv := ch16f_integrable_dot u v hu hv
  have ivv := ch16f_integrable_dot v v hv hv
  have h0 : 0 ≤ ∫ τ in Set.Iic 0, (u τ - v τ) ⬝ᵥ (u τ - v τ) :=
    integral_nonneg fun τ => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (fun τ => (u τ - v τ) ⬝ᵥ (u τ - v τ)) =
      fun τ => u τ ⬝ᵥ u τ - 2 * (u τ ⬝ᵥ v τ) + v τ ⬝ᵥ v τ := by
    funext τ
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (v τ) (u τ)]
    ring
  have i1 : Integrable (fun τ => u τ ⬝ᵥ u τ - 2 * (u τ ⬝ᵥ v τ)) (volume.restrict (Set.Iic 0)) :=
    iuu.sub (iuv.const_mul 2)
  rw [hexp, integral_add i1 ivv, integral_sub iuu (iuv.const_mul 2),
    MeasureTheory.integral_const_mul, huv, hvv] at h0
  linarith

set_option linter.flexible false in
/-- `l16:ex:balance` Balancing by a rotation. `A = diag(-1, -4)`, `B = (1, 2)ᵀ`, `C = [1 2]`:
`h(t) = e^{-t} + 4e^{-4t}`; `AW + WAᵀ = [-2w₁ -5w₂; -5w₂ -8w₃]` for symmetric `W`, `BBᵀ` as
displayed, and the observability equation is the same one (`Aᵀ = A`, `CᵀC = BBᵀ`);
`W_c = W_o = W = [1/2 2/5; 2/5 1/2]`, `det(W - λI) = (1/2 - λ)² - 4/25`, eigenvalues `1/2 ± 2/5`,
`σ₁ = 9/10`, `σ₂ = 1/10`, eigenvectors `(1, 1)/√2`, `(1, -1)/√2`; with `R = W^{1/2}`:
`RWRᵀ = W² = UΣ²Uᵀ`, `W^{1/2}U = UΣ^{1/2}`, `T = W^{1/2}UΣ^{-1/2} = U`, `U` orthogonal; in the
balanced coordinates `z = Uᵀx`: `Â`, `B̂`, `Ĉ` as displayed, `ÂΣ + ΣÂᵀ = -B̂B̂ᵀ`, the realization
is balanced with `Σ = diag(9/10, 1/10)`; `z₁ = (x₁ + x₂)/√2`, `z₂ = (x₁ - x₂)/√2`; reaching a
unit of `z₂` (from rest at `-∞`) costs input energy `1/σ₂ = 10` at least, and `10` is attained,
and returns output energy `σ₂ = 1/10`, a round trip (returned over spent) of one per cent; for
`z₁` the numbers are `1/σ₁ = 10/9` and `σ₁ = 9/10`, a round trip of `σ₁² = 0.81`.
DECISION: `W^{1/2}` is any `S ⪰ 0` with `S² = W`; the energy claims are stated for the balanced
system `(Â, B̂, Ĉ)` with `pastReachOp` (past inputs, as in l16:thm:hankelop) and the output
energy `∫_0^∞ |Ĉe^{Ât}z|²`; "a unit of `z₂`" is the state `e₂`. -/
theorem balance_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -4]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 2 / 5; 2 / 5, 1 / 2]
    let σ : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let U : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := !![-5 / 2, 3 / 2; 3 / 2, -5 / 2]
    let Bhat : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • !![3; -1]
    let Chat : Matrix (Fin 1) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![3, -1]
    let e₁ : Fin 2 → ℝ := ![1, 0]
    let e₂ : Fin 2 → ℝ := ![0, 1]
    (∀ t : ℝ, 0 ≤ t → C * expm A t * B = !![Real.exp (-t) + 4 * Real.exp (-4 * t)]) ∧
    (∀ w₁ w₂ w₃ : ℝ, A * !![w₁, w₂; w₂, w₃] + !![w₁, w₂; w₂, w₃] * Aᵀ =
      !![-2 * w₁, -5 * w₂; -5 * w₂, -8 * w₃]) ∧
    B * Bᵀ = !![1, 2; 2, 4] ∧ Aᵀ = A ∧ Cᵀ * C = B * Bᵀ ∧
    gramianInf A B = W ∧ obsGramianInf A C = W ∧
    W.charpoly = (Polynomial.X - Polynomial.C (1 / 2)) ^ 2 - Polynomial.C (4 / 25) ∧
    spectrum ℂ (toℂ W) = {((1 / 2 + 2 / 5 : ℝ) : ℂ), ((1 / 2 - 2 / 5 : ℝ) : ℂ)} ∧
    IsHSV A B C σ ∧
    W *ᵥ ((1 / Real.sqrt 2) • ![1, 1]) = (9 / 10 : ℝ) • ((1 / Real.sqrt 2) • ![1, 1]) ∧
    W *ᵥ ((1 / Real.sqrt 2) • ![1, -1]) = (1 / 10 : ℝ) • ((1 / Real.sqrt 2) • ![1, -1]) ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosSemidef → S * S = W →
      S * W * Sᵀ = W * W ∧ S * U = U * diagonal (fun i => Real.sqrt (σ i)) ∧
      Sᵀ * U * diagonal (fun i => 1 / Real.sqrt (σ i)) = U) ∧
    W * W = U * diagonal (fun i => σ i ^ 2) * Uᵀ ∧ Uᵀ * U = 1 ∧ U⁻¹ = Uᵀ ∧
    Uᵀ * A * U = Ahat ∧ Uᵀ * B = Bhat ∧ C * U = Chat ∧
    Ahat * diagonal σ + diagonal σ * Ahatᵀ = -(Bhat * Bhatᵀ) ∧
    IsBalanced Ahat Bhat Chat σ ∧
    (∀ x : Fin 2 → ℝ,
      (Uᵀ *ᵥ x) 0 = (x 0 + x 1) / Real.sqrt 2 ∧ (Uᵀ *ᵥ x) 1 = (x 0 - x 1) / Real.sqrt 2) ∧
    (∀ u : ℝ → Fin 1 → ℝ, PastInput u → pastReachOp Ahat Bhat u = e₂ →
      10 ≤ ∫ τ in Set.Iic 0, u τ ⬝ᵥ u τ) ∧
    (∃ u : ℝ → Fin 1 → ℝ, PastInput u ∧ pastReachOp Ahat Bhat u = e₂ ∧
      ∫ τ in Set.Iic 0, u τ ⬝ᵥ u τ = 10) ∧
    ∫ t in Set.Ioi 0, obsOp Ahat Chat e₂ t ⬝ᵥ obsOp Ahat Chat e₂ t = 1 / 10 ∧
    (∀ u : ℝ → Fin 1 → ℝ, PastInput u → pastReachOp Ahat Bhat u = e₁ →
      10 / 9 ≤ ∫ τ in Set.Iic 0, u τ ⬝ᵥ u τ) ∧
    (∃ u : ℝ → Fin 1 → ℝ, PastInput u ∧ pastReachOp Ahat Bhat u = e₁ ∧
      ∫ τ in Set.Iic 0, u τ ⬝ᵥ u τ = 10 / 9) ∧
    ∫ t in Set.Ioi 0, obsOp Ahat Chat e₁ t ⬝ᵥ obsOp Ahat Chat e₁ t = 9 / 10 ∧
    (1 / 10 : ℝ) / 10 = 1 / 100 ∧ (9 / 10 : ℝ) / (10 / 9) = 0.81 := by
  intro A B C W σ U Ahat Bhat Chat e₁ e₂
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hs]; norm_num
  have hA : IsHurwitz A :=
    ch16f_isHurwitz_fin_two _ (-1) (-4) (by norm_num) (by norm_num) fun μ => by simp [A]
  have hAh : IsHurwitz Ahat :=
    ch16f_isHurwitz_fin_two _ (-1) (-4) (by norm_num) (by norm_num) fun μ => by
      simp [Ahat]; ring
  have hLc : A * W + W * Aᵀ = -(B * Bᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, W, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hLo : Aᵀ * W + W * A = -(Cᵀ * C) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, C, W, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hWc : gramianInf A B = W := ((gramianInf_spec A B hA).2.2.1 _ hLc).symm
  have hWo : obsGramianInf A C = W := ((obsGramianInf_spec A C hA).2.2.2.2.1 _ hLo).symm
  have hσa : Antitone σ := ch16f_antitone_two _ _ (by norm_num)
  have hσn : ∀ i, 0 ≤ σ i := fun i => by fin_cases i <;> norm_num [σ]
  have hσp : ∀ i, 0 < σ i := fun i => by fin_cases i <;> norm_num [σ]
  have hUU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hinv]
  have hLh : Ahat * diagonal σ + diagonal σ * Ahatᵀ = -(Bhat * Bhatᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ahat, Bhat, σ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply] <;>
        linarith [hinv]
  have hLh' : Ahatᵀ * diagonal σ + diagonal σ * Ahat = -(Chatᵀ * Chat) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ahat, Chat, σ, Matrix.mul_apply, Matrix.diagonal_apply] <;> linarith [hinv]
  have hGc : gramianInf Ahat Bhat = diagonal σ := ((gramianInf_spec _ _ hAh).2.2.1 _ hLh).symm
  have hGo : obsGramianInf Ahat Chat = diagonal σ :=
    ((obsGramianInf_spec _ _ hAh).2.2.2.2.1 _ hLh').symm
  have hcp : (W * W).charpoly = ∏ i : Fin 2, (Polynomial.X - Polynomial.C (σ i ^ 2)) := by
    rw [Fin.prod_univ_two]
    refine ch16f_charpoly_fin_two_eq _ _ _ ?_ ?_
    · simp [W, σ, Matrix.trace, Fin.sum_univ_two]; norm_num
    · simp [W, σ, det_fin_two]; norm_num
  have hout : ∀ x : Fin 2 → ℝ, ∫ t in Set.Ioi 0, obsOp Ahat Chat x t ⬝ᵥ obsOp Ahat Chat x t =
      x ⬝ᵥ (diagonal σ *ᵥ x) := fun x => by
    rw [← hGo]; exact ((obsGramianInf_spec Ahat Chat hAh).2.2.2.2.2.2.1 x).2
  obtain ⟨hlo₂, u₂, hu₂, hux₂, huu₂⟩ := ch16f_min_energy Ahat Bhat hAh e₂ ![0, 10] (by
    rw [hGc]; ext i; fin_cases i <;> simp [σ, e₂])
  obtain ⟨hlo₁, u₁, hu₁, hux₁, huu₁⟩ := ch16f_min_energy Ahat Bhat hAh e₁ ![10 / 9, 0] (by
    rw [hGc]; ext i; fin_cases i <;> simp [σ, e₁])
  have h₂ : e₂ ⬝ᵥ ![0, 10] = 10 := by simp [e₂]
  have h₁ : e₁ ⬝ᵥ ![10 / 9, 0] = 10 / 9 := by simp [e₁]
  refine ⟨fun t _ => ?_, fun w₁ w₂ w₃ => ?_, ?_, ?_, ?_, hWc, hWo, ?_, ?_,
    ⟨hA, hσa, hσn, by rw [hWc, hWo, hcp]⟩, ?_, ?_, fun S hS hSW => ?_, ?_, hUU,
    Matrix.inv_eq_left_inv hUU, ?_, ?_, ?_, hLh, ⟨hAh, hσa, hσn, hGc, hGo⟩, fun x => ?_,
    fun u hu hux => h₂ ▸ hlo₂ u hu hux, ⟨u₂, hu₂, hux₂, h₂ ▸ huu₂⟩, ?_,
    fun u hu hux => h₁ ▸ hlo₁ u hu hux, ⟨u₁, hu₁, hux₁, h₁ ▸ huu₁⟩, ?_, by norm_num,
    by norm_num⟩
  · have hAd : A = diagonal ![-1, -4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    rw [hAd, ch16f_expm_diagonal]
    ext i j; fin_cases i; fin_cases j
    simp [B, C, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.diagonal_apply]
    ring_nf
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.vecMul, dotProduct]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, C, Matrix.mul_apply]
  · rw [ch16f_charpoly_fin_two_eq W (9 / 10) (1 / 10) (by simp [W, Matrix.trace]; norm_num)
      (by simp [W, det_fin_two]; norm_num)]
    have e1 : Polynomial.C (9 / 10 : ℝ) = Polynomial.C (1 / 2) + Polynomial.C (2 / 5) := by
      rw [← map_add]; norm_num
    have e2 : Polynomial.C (1 / 10 : ℝ) = Polynomial.C (1 / 2) - Polynomial.C (2 / 5) := by
      rw [← map_sub]; norm_num
    have e3 : Polynomial.C (4 / 25 : ℝ) = Polynomial.C (2 / 5) ^ 2 := by
      rw [← map_pow]; norm_num
    rw [e1, e2, e3]; ring
  · refine ch16f_spectrum_fin_two W _ _ fun μ => ?_
    simp [W]; ring
  · ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · have hST : Sᵀ = S := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
    have hcomm : S * W = W * S := by rw [← hSW, Matrix.mul_assoc]
    have h10 : S 1 0 = S 0 1 := by
      simpa using congrFun (congrFun hST 0) 1
    have h11 : S 1 1 = S 0 0 := by
      have := congrFun (congrFun hcomm 0) 1
      simp [W, Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith
    have q00 := congrFun (congrFun hSW 0) 0
    have q01 := congrFun (congrFun hSW 0) 1
    simp [W, Matrix.mul_apply, Fin.sum_univ_two, h10, h11] at q00 q01
    have p1 := hS.dotProduct_mulVec_nonneg ![1, 1]
    have p2 := hS.dotProduct_mulVec_nonneg ![1, -1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] at p1 p2
    have hp : Real.sqrt (σ 0) = S 0 0 + S 0 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ S 0 0 + S 0 1)]
      congr 1
      simp only [σ]
      norm_num
      linear_combination -q00 - q01
    have hm : Real.sqrt (σ 1) = S 0 0 - S 0 1 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ S 0 0 - S 0 1)]
      congr 1
      simp only [σ]
      norm_num
      linear_combination -q00 + q01
    have hSU : S * U = U * diagonal (fun i => Real.sqrt (σ i)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, h10, h11, hp, hm] <;>
          ring
    refine ⟨by rw [hST, ← hSW]; simp only [Matrix.mul_assoc], hSU, ?_⟩
    rw [hST, hSU, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : (fun i => Real.sqrt (σ i) * (1 / Real.sqrt (σ i))) = fun _ => 1 :=
      funext fun i => mul_one_div_cancel (Real.sqrt_pos.2 (hσp i)).ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, W, σ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply] <;> linarith [hinv]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, A, Ahat, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hinv]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, B, Bhat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i; fin_cases j <;>
      simp [U, C, Chat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · constructor <;> simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [hout]; simp [e₂, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hout]; simp [e₁, σ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Balanced truncation -/

/-- `l16:thm:truncation` (part: i) Let `(Â, B̂, Ĉ)` be balanced with `Σ = diag σ` (`Â` Hurwitz)
and minimal, partitioned after its `r`th coordinate, with `σ_r > σ_{r+1}`. The truncated model
`(A₁₁, B₁, C₁)` satisfies `A₁₁Σ₁ + Σ₁A₁₁ᵀ = -B₁B₁ᵀ` and `A₁₁ᵀΣ₁ + Σ₁A₁₁ = -C₁ᵀC₁`.
DECISION: "partitioned as above" = the first `r` coordinates (`Fin.castLE`); `σ_r > σ_{r+1}`
forces `0 < r < n`, written as hypotheses; the book's `σ_r`, `σ_{r+1}` are `σ (r-1)`, `σ r`. -/
theorem truncation_lyapunov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    let S₁ := diagonal (σ ∘ ι)
    A₁₁ * S₁ + S₁ * A₁₁ᵀ = -(B₁ * B₁ᵀ) ∧ A₁₁ᵀ * S₁ + S₁ * A₁₁ = -(C₁ᵀ * C₁) :=
  LinearSystems.truncation_lyapunov A B C σ hbal hmin r hr0 hrn hgap

/-- `l16:thm:truncation` (part: ii) Under the hypotheses of `truncation_lyapunov`, `A₁₁` is
Hurwitz. -/
theorem truncation_hurwitz (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    IsHurwitz (A.submatrix (Fin.castLE hrn.le) (Fin.castLE hrn.le)) :=
  LinearSystems.truncation_hurwitz A B C σ hbal hmin r hr0 hrn hgap

/-- `l16:thm:truncation` (part: iii) Under the hypotheses of `truncation_lyapunov`,
`(A₁₁, B₁, C₁)` is controllable and observable, hence minimal (for its own impulse response),
and balanced with Gramians `Σ₁`: its Hankel singular values are `σ₁, …, σ_r`. -/
theorem truncation_minimal (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let A₁₁ := A.submatrix ι ι
    let B₁ := B.submatrix ι id
    let C₁ := C.submatrix id ι
    (∀ T : ℝ, 0 < T → ControllableOn A₁₁ B₁ T) ∧ (∀ T : ℝ, 0 < T → ObservableOn A₁₁ C₁ T) ∧
    IsMinimalRealization A₁₁ B₁ C₁ (fun t => C₁ * expm A₁₁ t * B₁) ∧
    IsBalanced A₁₁ B₁ C₁ (σ ∘ ι) ∧ IsHSV A₁₁ B₁ C₁ (σ ∘ ι) :=
  LinearSystems.truncation_minimal A B C σ hbal hmin r hr0 hrn hgap

/-- Helper (l16 examples): a `1 × 1` matrix `[a]` with `a < 0` is Hurwitz. -/
theorem ch16f_isHurwitz_fin_one (a : ℝ) (ha : a < 0) :
    IsHurwitz (!![a] : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro μ hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one, det_fin_one] at hμ
  simp [toℂ, sub_eq_zero] at hμ
  simpa [hμ] using ha

/-- Helper (l16 examples): `∫₀^∞ e^{at} dt = -1/a` for `a < 0`, with integrability. -/
theorem ch16f_exp_Ioi (a : ℝ) (ha : a < 0) :
    IntegrableOn (fun t => Real.exp (a * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi 0, Real.exp (a * t) = -1 / a :=
  ⟨integrableOn_exp_mul_Ioi ha 0, by rw [integral_exp_mul_Ioi ha 0]; simp⟩

/-- Helper (l16:ex:truncate): `e^{-kt/2} = (e^{-t/2})^k`. -/
theorem ch16f_exp_half_pow (t c : ℝ) (k : ℕ) (hc : c = -(k : ℝ) / 2) :
    Real.exp (c * t) = Real.exp (-t / 2) ^ k := by
  rw [← Real.exp_nat_mul, hc]; ring_nf

/-- Helper (l16:ex:truncate): `y² + 4y⁸ - (9/2)y⁵ ≥ -0.19` for `y ≥ 0`. -/
theorem ch16f_poly_lower (y : ℝ) (hy : 0 ≤ y) : -0.19 ≤ y ^ 2 + 4 * y ^ 8 - 9 / 2 * y ^ 5 := by
  nlinarith [mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 0),
    mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 1),
    mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 2),
    mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 3),
    mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 4),
    mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 5),
    mul_nonneg (sq_nonneg (y - 843 / 1000)) (pow_nonneg hy 6)]

/-- Helper (l16:ex:truncate): `y² + 4y⁸ - (9/2)y⁵ ≤ 1/2` for `0 ≤ y ≤ 1` (Bernstein form). -/
theorem ch16f_poly_upper (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    y ^ 2 + 4 * y ^ 8 - 9 / 2 * y ^ 5 ≤ 1 / 2 := by
  have h1 : 0 ≤ 1 - y := by linarith
  nlinarith [mul_nonneg (pow_nonneg hy 0) (pow_nonneg h1 8),
    mul_nonneg (pow_nonneg hy 1) (pow_nonneg h1 7),
    mul_nonneg (pow_nonneg hy 2) (pow_nonneg h1 6),
    mul_nonneg (pow_nonneg hy 3) (pow_nonneg h1 5), mul_nonneg (pow_nonneg hy 4) (pow_nonneg h1 4),
    mul_nonneg (pow_nonneg hy 5) (pow_nonneg h1 3), mul_nonneg (pow_nonneg hy 6) (pow_nonneg h1 2),
    mul_nonneg (pow_nonneg hy 7) (pow_nonneg h1 1), mul_nonneg (pow_nonneg hy 8) (pow_nonneg h1 0)]

/-- Helper (l16:ex:truncate): `y² + 4y⁸ - (9/2)y⁵ ≤ 0.19` for `0 ≤ y ≤ 10/11` (Bernstein
form). -/
theorem ch16f_poly_upper' (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 10 / 11) :
    y ^ 2 + 4 * y ^ 8 - 9 / 2 * y ^ 5 ≤ 0.19 := by
  have hb : 0 ≤ 10 / 11 - y := by linarith
  nlinarith [mul_nonneg (pow_nonneg hy 0) (pow_nonneg hb 12),
    mul_nonneg (pow_nonneg hy 1) (pow_nonneg hb 11),
    mul_nonneg (pow_nonneg hy 2) (pow_nonneg hb 10),
    mul_nonneg (pow_nonneg hy 3) (pow_nonneg hb 9), mul_nonneg (pow_nonneg hy 4) (pow_nonneg hb 8),
    mul_nonneg (pow_nonneg hy 5) (pow_nonneg hb 7), mul_nonneg (pow_nonneg hy 6) (pow_nonneg hb 6),
    mul_nonneg (pow_nonneg hy 7) (pow_nonneg hb 5),
    mul_nonneg (pow_nonneg hy 8) (pow_nonneg hb 4),
    mul_nonneg (pow_nonneg hy 9) (pow_nonneg hb 3),
    mul_nonneg (pow_nonneg hy 10) (pow_nonneg hb 2),
    mul_nonneg (pow_nonneg hy 11) (pow_nonneg hb 1),
    mul_nonneg (pow_nonneg hy 12) (pow_nonneg hb 0)]

set_option linter.flexible false in
-- The approved statement binds `A`, `B` (the full model), which its claims do not use.
set_option linter.unusedVariables false in
/-- `l16:ex:truncate` Truncating the balanced example of l16:ex:balance to `r = 1`:
`A₁₁ = -5/2`, `B₁ = C₁ = 3/√2`, `h_r(t) = (9/2)e^{-5t/2}`; check of (i):
`2(-5/2)(9/10) = -9/2 = -B₁² = -C₁²`; the reduced model is stable and balanced with the single
Hankel singular value `9/10`; `h(0) = 5`, `h_r(0) = 4.5`; the largest discrepancy on `t ≥ 0` is
`0.5`, at `t = 0`; `|h - h_r| ≤ 0.19` for `t ≥ 0.2`; `∫_0^∞ h² = CW_cCᵀ = 41/10`,
`∫_0^∞ h_r² = C₁Σ₁C₁ᵀ = 81/20`, `∫_0^∞ (h - h_r)² = 73/1820 ≈ 0.040`, about one per cent of the
energy of `h`; `σ₂/(σ₁ + σ₂) = 10%` of the trace and `σ₂² = 1%` round-trip energy.
DECISION: "about 0.5" is stated exactly (`|h(0) - h_r(0)| = 1/2` is the maximum); "within
0.19" is `≤ 0.19`; "≈ 0.040" within `0.0005`; "about one per cent" within `0.001`; each energy
integral comes with its integrability (no junk `0`). -/
theorem truncate_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -4]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := !![1, 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 2 / 5; 2 / 5, 1 / 2]
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := !![-5 / 2, 3 / 2; 3 / 2, -5 / 2]
    let Bhat : Matrix (Fin 2) (Fin 1) ℝ := (1 / Real.sqrt 2) • !![3; -1]
    let Chat : Matrix (Fin 1) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![3, -1]
    let a : Matrix (Fin 1) (Fin 1) ℝ := !![-5 / 2]
    let b : Matrix (Fin 1) (Fin 1) ℝ := !![3 / Real.sqrt 2]
    let c : Matrix (Fin 1) (Fin 1) ℝ := !![3 / Real.sqrt 2]
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := !![9 / 10]
    let h : ℝ → ℝ := fun t => Real.exp (-t) + 4 * Real.exp (-4 * t)
    let hr : ℝ → ℝ := fun t => 9 / 2 * Real.exp (-5 * t / 2)
    Ahat.submatrix (Fin.castLE (by norm_num)) (Fin.castLE (by norm_num)) = a ∧
    Bhat.submatrix (Fin.castLE (by norm_num)) id = b ∧
    Chat.submatrix id (Fin.castLE (by norm_num)) = c ∧
    (∀ t : ℝ, 0 ≤ t → c * expm a t * b = !![hr t]) ∧
    a * S₁ + S₁ * aᵀ = -(b * bᵀ) ∧ aᵀ * S₁ + S₁ * a = -(cᵀ * c) ∧
    2 * (-5 / 2 : ℝ) * (9 / 10) = -(9 / 2) ∧ -(9 / 2 : ℝ) = -(3 / Real.sqrt 2) ^ 2 ∧
    IsHurwitz a ∧ IsBalanced a b c ![9 / 10] ∧ IsHSV a b c ![9 / 10] ∧
    h 0 = 5 ∧ hr 0 = 4.5 ∧
    (∀ t : ℝ, 0 ≤ t → |h t - hr t| ≤ |h 0 - hr 0|) ∧ |h 0 - hr 0| = 1 / 2 ∧
    (∀ t : ℝ, 0.2 ≤ t → |h t - hr t| ≤ 0.19) ∧
    IntegrableOn (fun t => h t ^ 2) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, h t ^ 2 = 41 / 10 ∧
    C * W * Cᵀ = !![41 / 10] ∧
    IntegrableOn (fun t => hr t ^ 2) (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, hr t ^ 2 = 81 / 20 ∧
    c * S₁ * cᵀ = !![81 / 20] ∧
    IntegrableOn (fun t => (h t - hr t) ^ 2) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi 0, (h t - hr t) ^ 2 = 73 / 1820 ∧
    |(73 / 1820 : ℝ) - 0.040| < 0.0005 ∧ |(73 / 1820 : ℝ) / (41 / 10) - 0.01| < 0.001 ∧
    (1 / 10 : ℝ) / (9 / 10 + 1 / 10) = 1 / 10 ∧ (1 / 10 : ℝ) ^ 2 = 1 / 100 := by
  intro A B C W Ahat Bhat Chat a b c S₁ h hr
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  have ha : IsHurwitz a := ch16f_isHurwitz_fin_one _ (by norm_num)
  have hL1 : a * S₁ + S₁ * aᵀ = -(b * bᵀ) := by
    ext i j; fin_cases i; fin_cases j
    simp [a, b, S₁, Matrix.vecMul, dotProduct]
    field_simp
    linear_combination (-90 : ℝ) * hs
  have hL2 : aᵀ * S₁ + S₁ * a = -(cᵀ * c) := by
    ext i j; fin_cases i; fin_cases j
    simp [a, c, S₁, Matrix.mul_apply]
    field_simp
    linear_combination (-90 : ℝ) * hs
  have hD : Matrix.diagonal ![(9 / 10 : ℝ)] = S₁ := by
    rw [Matrix.diagonal_fin_one]; rfl
  have hGc : gramianInf a b = Matrix.diagonal ![9 / 10] :=
    hD ▸ ((gramianInf_spec a b ha).2.2.1 _ hL1).symm
  have hGo : obsGramianInf a c = Matrix.diagonal ![9 / 10] :=
    hD ▸ ((obsGramianInf_spec a c ha).2.2.2.2.1 _ hL2).symm
  have hanti : Antitone (![9 / 10] : Fin 1 → ℝ) := fun i j _ => by
    rw [Subsingleton.elim i j]
  have hnn : ∀ i, 0 ≤ (![9 / 10] : Fin 1 → ℝ) i := fun i => by fin_cases i; norm_num
  -- the error signal in the variable `y = e^{-t/2}`
  have hy' : ∀ t : ℝ, h t = Real.exp (-t / 2) ^ 2 + 4 * Real.exp (-t / 2) ^ 8 ∧
      hr t = 9 / 2 * Real.exp (-t / 2) ^ 5 := by
    intro t
    simp only [h, hr]
    rw [← ch16f_exp_half_pow t (-1) 2 (by norm_num), ← ch16f_exp_half_pow t (-4) 8 (by norm_num),
      ← ch16f_exp_half_pow t (-5 / 2) 5 (by norm_num)]
    constructor <;> ring_nf
  have hy : ∀ t : ℝ, h t - hr t =
      Real.exp (-t / 2) ^ 2 + 4 * Real.exp (-t / 2) ^ 8 - 9 / 2 * Real.exp (-t / 2) ^ 5 := by
    intro t
    rw [(hy' t).1, (hy' t).2]
  have h00 : h 0 - hr 0 = 1 / 2 := by simp only [h, hr]; norm_num
  -- the integrands as sums of exponentials
  have e2 := ch16f_exp_Ioi (-2) (by norm_num)
  have e5 := ch16f_exp_Ioi (-5) (by norm_num)
  have e8 := ch16f_exp_Ioi (-8) (by norm_num)
  have e72 := ch16f_exp_Ioi (-7 / 2) (by norm_num)
  have e132 := ch16f_exp_Ioi (-13 / 2) (by norm_num)
  have hh : (fun t => h t ^ 2) = fun t =>
      Real.exp (-2 * t) + 8 * Real.exp (-5 * t) + 16 * Real.exp (-8 * t) := by
    funext t
    rw [(hy' t).1, ch16f_exp_half_pow t (-2) 4 (by norm_num),
      ch16f_exp_half_pow t (-5) 10 (by norm_num), ch16f_exp_half_pow t (-8) 16 (by norm_num)]
    ring
  have hhr : (fun t => hr t ^ 2) = fun t => 81 / 4 * Real.exp (-5 * t) := by
    funext t
    rw [(hy' t).2, ch16f_exp_half_pow t (-5) 10 (by norm_num)]
    ring
  have hd : (fun t => (h t - hr t) ^ 2) = fun t =>
      Real.exp (-2 * t) + 113 / 4 * Real.exp (-5 * t) + 16 * Real.exp (-8 * t) -
        9 * Real.exp (-7 / 2 * t) - 36 * Real.exp (-13 / 2 * t) := by
    funext t
    rw [hy t, ch16f_exp_half_pow t (-2) 4 (by norm_num), ch16f_exp_half_pow t (-5) 10 (by norm_num),
      ch16f_exp_half_pow t (-8) 16 (by norm_num), ch16f_exp_half_pow t (-7 / 2) 7 (by norm_num),
      ch16f_exp_half_pow t (-13 / 2) 13 (by norm_num)]
    ring
  have ih : IntegrableOn (fun t => Real.exp (-2 * t) + 8 * Real.exp (-5 * t) +
      16 * Real.exp (-8 * t)) (Set.Ioi 0) :=
    (e2.1.add (e5.1.const_mul 8)).add (e8.1.const_mul 16)
  have ihr : IntegrableOn (fun t => 81 / 4 * Real.exp (-5 * t)) (Set.Ioi 0) :=
    e5.1.const_mul _
  have id : IntegrableOn (fun t => Real.exp (-2 * t) + 113 / 4 * Real.exp (-5 * t) +
      16 * Real.exp (-8 * t) - 9 * Real.exp (-7 / 2 * t) - 36 * Real.exp (-13 / 2 * t))
      (Set.Ioi 0) :=
    ((((e2.1.add (e5.1.const_mul _)).add (e8.1.const_mul _)).sub (e72.1.const_mul _)).sub
      (e132.1.const_mul _))
  refine ⟨?_, ?_, ?_, fun t _ => ?_, hL1, hL2, by norm_num, ?_, ha, ⟨ha, hanti, hnn, hGc, hGo⟩,
    ⟨ha, hanti, hnn, ?_⟩, by simp only [h]; norm_num, by simp only [hr]; norm_num,
    fun t ht => ?_, by rw [h00]; norm_num, fun t ht => ?_, hh ▸ ih, ?_, ?_, hhr ▸ ihr, ?_, ?_,
    hd ▸ id, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · ext i j; fin_cases i; fin_cases j; simp [Ahat, a]
  · ext i j; fin_cases i; fin_cases j; simp [Bhat, b]; ring
  · ext i j; fin_cases i; fin_cases j; simp [Chat, c]; ring
  · have : a = Matrix.diagonal ![-5 / 2] := by rw [Matrix.diagonal_fin_one]; rfl
    rw [this, ch16f_expm_diagonal]
    ext i j; fin_cases i; fin_cases j
    simp [b, c, hr]
    rw [show t * (-5 / 2) = -(5 * t) / 2 by ring]
    field_simp
    linear_combination (-9 : ℝ) * hs
  · rw [div_pow, hs]; norm_num
  · rw [hGc, hGo, Matrix.diagonal_mul_diagonal, Matrix.charpoly_diagonal]
    simp [sq]
  · rw [h00, hy t]
    have hy0 : 0 ≤ Real.exp (-t / 2) := (Real.exp_pos _).le
    have hy1 : Real.exp (-t / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_le]
    exact ⟨by linarith [ch16f_poly_lower _ hy0], by linarith [ch16f_poly_upper _ hy0 hy1]⟩
  · rw [hy t]
    have hy0 : 0 ≤ Real.exp (-t / 2) := (Real.exp_pos _).le
    have hy1 : Real.exp (-t / 2) ≤ 10 / 11 := by
      have h1 : (1.1 : ℝ) ≤ Real.exp 0.1 := by
        have := Real.add_one_le_exp (0.1 : ℝ); norm_num at this ⊢; linarith
      have h2 : Real.exp (-t / 2) ≤ Real.exp (-0.1) := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_neg] at h2
      calc Real.exp (-t / 2) ≤ (Real.exp 0.1)⁻¹ := h2
        _ ≤ (1.1 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 10 / 11 := by norm_num
    rw [abs_le]
    exact ⟨ch16f_poly_lower _ hy0, ch16f_poly_upper' _ hy0 hy1⟩
  · rw [hh, integral_add _ (e8.1.const_mul 16), integral_add e2.1 (e5.1.const_mul 8),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, e2.2, e5.2, e8.2]
    · norm_num
    · exact e2.1.add (e5.1.const_mul _)
  · ext i j; fin_cases i; fin_cases j
    simp [C, W, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · rw [hhr, MeasureTheory.integral_const_mul, e5.2]; norm_num
  · ext i j; fin_cases i; fin_cases j
    simp [c, S₁, Matrix.vecMul, dotProduct]
    field_simp
    linear_combination (-810 : ℝ) * hs
  · rw [hd, integral_sub _ (e132.1.const_mul _), integral_sub _ (e72.1.const_mul _),
      integral_add _ (e8.1.const_mul _), integral_add e2.1 (e5.1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, e2.2, e5.2,
      e8.2, e72.2, e132.2]
    · norm_num
    · exact e2.1.add (e5.1.const_mul _)
    · exact (e2.1.add (e5.1.const_mul _)).add (e8.1.const_mul _)
    · exact ((e2.1.add (e5.1.const_mul _)).add (e8.1.const_mul _)).sub (e72.1.const_mul _)

namespace TruncErrorEx

/-- Helper (l16:thm:errorbound): the embedding `E` of the first `r` coordinates. -/
theorem trb_mul_E {k r : ℕ} (hr : r ≤ n) (M : Matrix (Fin k) (Fin n) ℝ) :
    M * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr) =
      M.submatrix id (Fin.castLE hr) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Helper (l16:thm:errorbound): `Eᵀ M` keeps the first `r` rows. -/
theorem trb_Et_mul {k r : ℕ} (hr : r ≤ n) (M : Matrix (Fin n) (Fin k) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr))ᵀ * M =
      M.submatrix (Fin.castLE hr) id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Helper (l16:thm:errorbound): `EᵀE = I`. -/
theorem trb_Et_E {r : ℕ} (hr : r ≤ n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr))ᵀ *
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr) = 1 := by
  rw [trb_Et_mul]
  ext i j
  simp [Matrix.one_apply, Fin.castLE_inj]

/-- Helper (l16:thm:errorbound): `EEᵀ` is the diagonal projection on the first `r`
coordinates. -/
theorem trb_E_Et {r : ℕ} (hr : r ≤ n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr) *
      ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr))ᵀ =
      diagonal fun i : Fin n => if (i : ℕ) < r then 1 else 0 := by
  ext i j
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [submatrix_apply, transpose_apply, id, Matrix.one_apply]
  by_cases hi : (i : ℕ) < r
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · have h1 : Fin.castLE hr ⟨i, hi⟩ = i := Fin.ext rfl
      rw [h1]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, Ne.symm hij]
    · intro b _ hb
      have : i ≠ Fin.castLE hr b := fun h => hb (Fin.ext (by simp [h]))
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro b _
      have : i ≠ Fin.castLE hr b := fun h => hi (by rw [h]; simp)
      simp [this]

/-- Helper (l16:thm:errorbound): `vᵀ(FᵀW + WF)v = 2vᵀWFv` for symmetric `W`. -/
theorem trb_quad_lyap (F W : Matrix (Fin n) (Fin n) ℝ) (hW : Wᵀ = W) (v : Fin n → ℝ) :
    v ⬝ᵥ ((Fᵀ * W + W * F) *ᵥ v) = 2 * (v ⬝ᵥ (W *ᵥ (F *ᵥ v))) := by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Fᵀ,
    vecMul_transpose, dotProduct_mulVec v W, ← mulVec_transpose, hW, dotProduct_comm (F *ᵥ v)]
  ring

/-- Helper (l16:thm:errorbound): `v ⬝ (S w) = (S v) ⬝ w` for symmetric `S`. -/
theorem trb_dot_sym (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (v w : Fin n → ℝ) :
    v ⬝ᵥ (S *ᵥ w) = (S *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS]

/-- Helper (l16:thm:errorbound): `(M v) ⬝ w = v ⬝ (Mᵀ w)`. -/
theorem trb_mulVec_dot {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ) (v : Fin l → ℝ)
    (w : Fin k → ℝ) : (M *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Mᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Helper (l16:thm:errorbound): the pointwise dissipation inequality for the error system of
a truncation whose discarded Hankel singular values all equal `s`, with the storage function
`V(x, z) = (x - Ez)ᵀΣ(x - Ez) + s²(x + Ez)ᵀΣ⁻¹(x + Ez)` (`E` embeds the first `r`
coordinates): `V̇ ≤ -|y - y_r|² + (2s)²|u|²`. -/
theorem trb_pointwise (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) (s : ℝ) (hs : 0 < s)
    (hσ : ∀ i, 0 < σ i) (htail : ∀ i : Fin n, r ≤ (i : ℕ) → σ i = s)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C))
    (x : Fin n → ℝ) (z : Fin r → ℝ) (u : Fin m → ℝ) :
    let E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hr)
    let dz := E *ᵥ (A.submatrix (Fin.castLE hr) (Fin.castLE hr) *ᵥ z +
      B.submatrix (Fin.castLE hr) id *ᵥ u)
    let Si : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (σ i)⁻¹
    2 * ((x - E *ᵥ z) ⬝ᵥ (diagonal σ *ᵥ (A *ᵥ x + B *ᵥ u - dz))) +
      s ^ 2 * (2 * ((x + E *ᵥ z) ⬝ᵥ (Si *ᵥ (A *ᵥ x + B *ᵥ u + dz)))) ≤
    -((C *ᵥ x - C.submatrix id (Fin.castLE hr) *ᵥ z) ⬝ᵥ
        (C *ᵥ x - C.submatrix id (Fin.castLE hr) *ᵥ z)) + (2 * s) ^ 2 * (u ⬝ᵥ u) := by
  intro E dz Si
  set zh := E *ᵥ z with hzh
  set Sg : Matrix (Fin n) (Fin n) ℝ := diagonal σ with hSg
  set Pd : Matrix (Fin n) (Fin n) ℝ := diagonal fun i : Fin n => if (i : ℕ) < r then 1 else 0
    with hPd
  set Qd : Matrix (Fin n) (Fin n) ℝ := diagonal fun i : Fin n => if (i : ℕ) < r then 0 else 1
    with hQd
  have hPQ : Pd + Qd = 1 := by
    rw [hPd, hQd, diagonal_add, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hEEt : E * Eᵀ = Pd := trb_E_Et hr
  have hEtE : Eᵀ * E = 1 := trb_Et_E hr
  set v := A *ᵥ zh + B *ᵥ u with hv
  set q := Qd *ᵥ v with hq
  have hA1 : A.submatrix (Fin.castLE hr) (Fin.castLE hr) = Eᵀ * A * E := by
    rw [Matrix.mul_assoc, trb_mul_E, trb_Et_mul, submatrix_submatrix]
    rfl
  have hB1 : B.submatrix (Fin.castLE hr) id = Eᵀ * B := (trb_Et_mul hr B).symm
  have hC1 : C.submatrix id (Fin.castLE hr) = C * E := (trb_mul_E hr C).symm
  have hdz : dz = Pd *ᵥ v := by
    simp only [dz, hA1, hB1, hv, hzh, ← hEEt, ← mulVec_mulVec, mulVec_add]
  have hPv : Pd *ᵥ v = v - q := by
    rw [hq, eq_sub_iff_add_eq, ← add_mulVec, hPQ, one_mulVec]
  have h1 : A *ᵥ x + B *ᵥ u - dz = A *ᵥ (x - zh) + q := by
    rw [hdz, hPv, mulVec_sub, hv]
    abel
  have h2 : A *ᵥ x + B *ᵥ u + dz = A *ᵥ (x + zh) + (2 : ℝ) • (B *ᵥ u) - q := by
    rw [hdz, hPv, mulVec_add, hv, two_smul]
    abel
  have hSq : Sg *ᵥ q = s • q := by
    ext i
    simp only [hSg, hq, hQd, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · rw [htail i (not_lt.1 hi)]
  have hSiq : Si *ᵥ q = s⁻¹ • q := by
    ext i
    simp only [Si, hq, hQd, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · rw [htail i (not_lt.1 hi)]
  have hzq : zh ⬝ᵥ q = 0 := by
    have hQ : Qd = 1 - E * Eᵀ := by rw [hEEt, ← hPQ, add_sub_cancel_left]
    rw [hzh, trb_mulVec_dot, hq, mulVec_mulVec, hQ, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hEtE, Matrix.one_mul, sub_self, zero_mulVec, dotProduct_zero]
  have hSgT : Sgᵀ = Sg := diagonal_transpose σ
  have hSiT : Siᵀ = Si := diagonal_transpose _
  have hSgSi : Sg * Si = 1 := by
    rw [hSg, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hσ i).ne'
  -- the observability Lyapunov equation
  set δ := x - zh with hδ
  have hobs : 2 * (δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ))) = -((C *ᵥ δ) ⬝ᵥ (C *ᵥ δ)) := by
    rw [← trb_quad_lyap A Sg hSgT δ, ho, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  -- the controllability Lyapunov equation, through `η = Σ⁻¹ω`
  set ω := x + zh with hω
  set η := Si *ᵥ ω with hη
  set b := Bᵀ *ᵥ η with hb
  have hSη : Sg *ᵥ η = ω := by rw [hη, mulVec_mulVec, hSgSi, one_mulVec]
  have hctrl : 2 * (η ⬝ᵥ (A *ᵥ ω)) = -(b ⬝ᵥ b) := by
    have h := trb_quad_lyap Aᵀ Sg hSgT η
    rw [transpose_transpose, hc, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
      dotProduct_mulVec η B, ← mulVec_transpose, trb_dot_sym Sg hSgT, hSη,
      dotProduct_mulVec ω Aᵀ, vecMul_transpose, dotProduct_comm (A *ᵥ ω)] at h
    rw [hb]
    linarith
  have hδq : δ ⬝ᵥ q = x ⬝ᵥ q := by rw [hδ, sub_dotProduct, hzq, sub_zero]
  have hωq : ω ⬝ᵥ q = x ⬝ᵥ q := by rw [hω, add_dotProduct, hzq, add_zero]
  have e1 : δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ + q)) = δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ)) + s * (x ⬝ᵥ q) := by
    rw [mulVec_add, dotProduct_add, hSq, dotProduct_smul, smul_eq_mul, hδq]
  have e2 : ω ⬝ᵥ (Si *ᵥ (A *ᵥ ω + (2 : ℝ) • (B *ᵥ u) - q)) =
      η ⬝ᵥ (A *ᵥ ω) + 2 * (b ⬝ᵥ u) - s⁻¹ * (x ⬝ᵥ q) := by
    rw [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul,
      hSiq, dotProduct_smul, trb_dot_sym Si hSiT ω (A *ᵥ ω), trb_dot_sym Si hSiT ω (B *ᵥ u),
      hωq, ← hη, dotProduct_mulVec η B, ← mulVec_transpose, ← hb, smul_eq_mul, smul_eq_mul]
  have e3 : C *ᵥ x - C.submatrix id (Fin.castLE hr) *ᵥ z = C *ᵥ δ := by
    rw [hC1, ← mulVec_mulVec, ← hzh, hδ, mulVec_sub]
  have hsq : 0 ≤ b ⬝ᵥ b - 4 * (b ⬝ᵥ u) + 4 * (u ⬝ᵥ u) := by
    rw [show b ⬝ᵥ b - 4 * (b ⬝ᵥ u) + 4 * (u ⬝ᵥ u) = ∑ i, (b i - 2 * u i) ^ 2 by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hs' : s ^ 2 * s⁻¹ = s := by field_simp
  rw [h1, h2, e1, e2, e3]
  have key : 2 * (δ ⬝ᵥ (Sg *ᵥ (A *ᵥ δ)) + s * (x ⬝ᵥ q)) +
      s ^ 2 * (2 * (η ⬝ᵥ (A *ᵥ ω) + 2 * (b ⬝ᵥ u) - s⁻¹ * (x ⬝ᵥ q))) =
      -((C *ᵥ δ) ⬝ᵥ (C *ᵥ δ)) - s ^ 2 * (b ⬝ᵥ b) + 4 * s ^ 2 * (b ⬝ᵥ u) := by
    linear_combination hobs + s ^ 2 * hctrl - 2 * (x ⬝ᵥ q) * hs'
  rw [key]
  nlinarith [mul_nonneg (sq_nonneg s) hsq]

/-- Helper (l16:thm:errorbound): `wᵀ diag(d) w ≥ 0` for `d ≥ 0`. -/
theorem trb_diag_quad_nonneg (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (w : Fin n → ℝ) :
    0 ≤ w ⬝ᵥ (diagonal d *ᵥ w) := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_nonneg fun i _ => by nlinarith [hd i, mul_self_nonneg (w i)]

/-- Helper (l16:thm:errorbound): a continuous input is piecewise continuous. -/
theorem trb_pwc_of_continuous {g : ℝ → Fin m → ℝ} (hg : Continuous g) :
    IsPiecewiseContinuous 0 g :=
  fun _ => ⟨∅, fun _ _ _ => hg.continuousWithinAt, fun _ hs => by simp at hs⟩

/-- Helper (l16:thm:errorbound): the finite-horizon one-block bound. If the discarded Hankel
singular values all equal `s > 0` (and all are positive, with the balanced Lyapunov equations),
then for a continuous input the truncation error satisfies
`∫₀ᵀ |y - y_r|² ≤ (2s)² ∫₀ᵀ |u|²`. -/
theorem trb_one_step_finite (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) {r : ℕ} (hr : r ≤ n) (s : ℝ) (hs : 0 < s)
    (hσ : ∀ i, 0 < σ i) (htail : ∀ i : Fin n, r ≤ (i : ℕ) → σ i = s)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C))
    (g : ℝ → Fin m → ℝ) (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) :
    let ι : Fin r → Fin n := Fin.castLE hr
    let e : ℝ → Fin p → ℝ := fun t => forcedOutput A B C 0 0 g t -
      forcedOutput (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) 0 0 g t
    (∫ t in (0)..T, e t ⬝ᵥ e t) ≤ (2 * s) ^ 2 * ∫ t in (0)..T, g t ⬝ᵥ g t := by
  intro ι e
  set A₁ := A.submatrix ι ι
  set B₁ := B.submatrix ι id
  set C₁ := C.submatrix id ι
  set E := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id ι with hE
  set Sg : Matrix (Fin n) (Fin n) ℝ := diagonal σ with hSg
  set Si : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => (σ i)⁻¹ with hSi
  set x : ℝ → Fin n → ℝ := fun t => finalState A B t 0 g with hx
  set z : ℝ → Fin r → ℝ := fun t => finalState A₁ B₁ t 0 g with hz
  have hpwc := trb_pwc_of_continuous hg
  obtain ⟨⟨hxs, hx0⟩, -⟩ := LinearSystems.variation_of_constants A B 0 g hpwc
  obtain ⟨⟨hzs, hz0⟩, -⟩ := LinearSystems.variation_of_constants A₁ B₁ 0 g hpwc
  have he : ∀ t, e t = C *ᵥ x t - C₁ *ᵥ z t := fun t => by
    simp only [e, forcedOutput, zero_mulVec, add_zero, x, z, A₁, B₁, C₁]
  set V : ℝ → ℝ := fun t => (x t - E *ᵥ z t) ⬝ᵥ (Sg *ᵥ (x t - E *ᵥ z t)) +
    s ^ 2 * ((x t + E *ᵥ z t) ⬝ᵥ (Si *ᵥ (x t + E *ᵥ z t))) with hV
  set Φ : (Fin n → ℝ) × (Fin r → ℝ) × (Fin m → ℝ) → ℝ := fun q =>
    2 * ((q.1 - E *ᵥ q.2.1) ⬝ᵥ (Sg *ᵥ (A *ᵥ q.1 + B *ᵥ q.2.2 -
      E *ᵥ (A₁ *ᵥ q.2.1 + B₁ *ᵥ q.2.2)))) +
    s ^ 2 * (2 * ((q.1 + E *ᵥ q.2.1) ⬝ᵥ (Si *ᵥ (A *ᵥ q.1 + B *ᵥ q.2.2 +
      E *ᵥ (A₁ *ᵥ q.2.1 + B₁ *ᵥ q.2.2))))) with hΦ
  have hΦc : Continuous Φ := by rw [hΦ]; fun_prop
  have hxc : ContinuousOn x (Set.Icc 0 T) := hxs.1.mono Set.Icc_subset_Ici_self
  have hzc : ContinuousOn z (Set.Icc 0 T) := hzs.1.mono Set.Icc_subset_Ici_self
  have hF : ContinuousOn (fun t => (x t, z t, g t)) (Set.Icc 0 T) :=
    hxc.prodMk (hzc.prodMk hg.continuousOn)
  have hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt V (Φ (x t, z t, g t)) t := by
    intro t ht
    have hxd : HasDerivAt x (A *ᵥ x t + B *ᵥ g t) t :=
      (hxs.2 t ht.1.le hg.continuousWithinAt).hasDerivAt (Ici_mem_nhds ht.1)
    have hzd : HasDerivAt z (A₁ *ᵥ z t + B₁ *ᵥ g t) t :=
      (hzs.2 t ht.1.le hg.continuousWithinAt).hasDerivAt (Ici_mem_nhds ht.1)
    have hEz := hasDerivAt_const_mulVec E hzd
    have h1 := hasDerivAt_dotProduct_mulVec_self Sg (diagonal_transpose σ) (hxd.sub hEz)
    have h2 := hasDerivAt_dotProduct_mulVec_self Si (diagonal_transpose _) (hxd.add hEz)
    exact h1.add (h2.const_mul (s ^ 2))
  have hV' : IntervalIntegrable (fun t => Φ (x t, z t, g t)) volume 0 T :=
    (hΦc.comp_continuousOn hF).intervalIntegrable_of_Icc hT
  have hVc : ContinuousOn V (Set.Icc 0 T) := by
    have : Continuous fun q : (Fin n → ℝ) × (Fin r → ℝ) =>
        (q.1 - E *ᵥ q.2) ⬝ᵥ (Sg *ᵥ (q.1 - E *ᵥ q.2)) +
          s ^ 2 * ((q.1 + E *ᵥ q.2) ⬝ᵥ (Si *ᵥ (q.1 + E *ᵥ q.2))) := by fun_prop
    exact (this.comp_continuousOn (hxc.prodMk hzc)).congr fun t _ => rfl
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hT hVc hderiv hV'
  have hee : ContinuousOn (fun t => e t ⬝ᵥ e t) (Set.Icc 0 T) := by
    have : Continuous fun q : (Fin n → ℝ) × (Fin r → ℝ) =>
        (C *ᵥ q.1 - C₁ *ᵥ q.2) ⬝ᵥ (C *ᵥ q.1 - C₁ *ᵥ q.2) := by fun_prop
    refine (this.comp_continuousOn (hxc.prodMk hzc)).congr fun t _ => ?_
    simp only [Function.comp_apply, he]
  have hgg : IntervalIntegrable (fun t => g t ⬝ᵥ g t) volume 0 T :=
    (by fun_prop : Continuous fun t => g t ⬝ᵥ g t).intervalIntegrable 0 T
  have heei : IntervalIntegrable (fun t => e t ⬝ᵥ e t) volume 0 T :=
    hee.intervalIntegrable_of_Icc hT
  have hpt : ∀ t, Φ (x t, z t, g t) ≤ -(e t ⬝ᵥ e t) + (2 * s) ^ 2 * (g t ⬝ᵥ g t) := by
    intro t
    rw [he t]
    exact trb_pointwise A B C σ hr s hs hσ htail hc ho (x t) (z t) (g t)
  have hn : IntervalIntegrable (fun t => -(e t ⬝ᵥ e t)) volume 0 T := heei.neg
  have hc2 : IntervalIntegrable (fun t => (2 * s) ^ 2 * (g t ⬝ᵥ g t)) volume 0 T :=
    hgg.const_mul _
  have hmono := intervalIntegral.integral_mono_on hT hV' (hn.add hc2) fun t _ => hpt t
  rw [intervalIntegral.integral_add hn hc2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, hFTC] at hmono
  have hV0 : V 0 = 0 := by
    simp only [hV, hx, hz, hx0, hz0, mulVec_zero, sub_zero, add_zero, dotProduct_zero, mul_zero]
  have hVT : 0 ≤ V T := by
    refine add_nonneg (trb_diag_quad_nonneg σ (fun i => (hσ i).le) _)
      (mul_nonneg (sq_nonneg s) (trb_diag_quad_nonneg _ (fun i => (inv_pos.2 (hσ i)).le) _))
  linarith

/-- Helper (l16:thm:errorbound): a nonnegative quadratic `a - 2xb + x²c` has `b² ≤ ac`. -/
theorem trb_sq_le_of_quad {a b c : ℝ} (h : ∀ x : ℝ, 0 ≤ a - 2 * x * b + x ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  have hd := discrim_le_zero (a := c) (b := -2 * b) (c := a) fun x => (h x).trans_eq (by ring)
  unfold discrim at hd
  nlinarith

/-- Helper (l16:thm:errorbound): `b² ≤ ac` gives `b ≤ √a √c`. -/
theorem trb_le_sqrt_mul_sqrt {a b c : ℝ} (ha : 0 ≤ a) (h : b ^ 2 ≤ a * c) :
    b ≤ Real.sqrt a * Real.sqrt c := by
  rw [← Real.sqrt_mul ha]
  exact (le_abs_self b).trans (Real.abs_le_sqrt h)

/-- Helper (l16:thm:errorbound): `v ⬝ v ≥ 0`. -/
theorem trb_dot_self_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

/-- Helper (l16:thm:errorbound): Minkowski's inequality for the Euclidean `L₂` norm
`(∫_s f ⬝ f)^{1/2}` of square-integrable vector signals. -/
theorem trb_minkowski {s : Set ℝ} {k : ℕ} {f g : ℝ → Fin k → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s)) :
    Real.sqrt (∫ t in s, (f t + g t) ⬝ᵥ (f t + g t)) ≤
      Real.sqrt (∫ t in s, f t ⬝ᵥ f t) + Real.sqrt (∫ t in s, g t ⬝ᵥ g t) := by
  have hff := integrable_dotProduct_of_memLp_two hf hf
  have hfg := integrable_dotProduct_of_memLp_two hf hg
  have hgg := integrable_dotProduct_of_memLp_two hg hg
  have ha : 0 ≤ ∫ t in s, f t ⬝ᵥ f t := integral_nonneg fun t => trb_dot_self_nonneg _
  have hc : 0 ≤ ∫ t in s, g t ⬝ᵥ g t := integral_nonneg fun t => trb_dot_self_nonneg _
  have hquad : ∀ x : ℝ, 0 ≤ (∫ t in s, f t ⬝ᵥ f t) - 2 * x * (∫ t in s, f t ⬝ᵥ g t) +
      x ^ 2 * ∫ t in s, g t ⬝ᵥ g t := by
    intro x
    have hpt : (fun t => (f t - x • g t) ⬝ᵥ (f t - x • g t)) = fun t =>
        f t ⬝ᵥ f t - 2 * x * (f t ⬝ᵥ g t) + x ^ 2 * (g t ⬝ᵥ g t) := by
      funext t
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (g t) (f t)]
      ring
    have h0 : 0 ≤ ∫ t in s, (f t - x • g t) ⬝ᵥ (f t - x • g t) :=
      integral_nonneg fun t => trb_dot_self_nonneg _
    have i1 : Integrable (fun t => f t ⬝ᵥ f t - 2 * x * (f t ⬝ᵥ g t)) (volume.restrict s) :=
      hff.sub (hfg.const_mul _)
    have i2 : Integrable (fun t => x ^ 2 * (g t ⬝ᵥ g t)) (volume.restrict s) := hgg.const_mul _
    have i3 : Integrable (fun t => 2 * x * (f t ⬝ᵥ g t)) (volume.restrict s) := hfg.const_mul _
    rw [hpt, integral_add i1 i2, integral_sub hff i3, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at h0
    exact h0
  have hb := trb_le_sqrt_mul_sqrt ha (trb_sq_le_of_quad hquad)
  have hsum : (fun t => (f t + g t) ⬝ᵥ (f t + g t)) = fun t =>
      f t ⬝ᵥ f t + 2 * (f t ⬝ᵥ g t) + g t ⬝ᵥ g t := by
    funext t
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm (g t) (f t)]
    ring
  have i1 : Integrable (fun t => f t ⬝ᵥ f t + 2 * (f t ⬝ᵥ g t)) (volume.restrict s) :=
    hff.add (hfg.const_mul _)
  have i3 : Integrable (fun t => 2 * (f t ⬝ᵥ g t)) (volume.restrict s) := hfg.const_mul _
  rw [hsum, integral_add i1 hgg, integral_add hff i3, MeasureTheory.integral_const_mul]
  calc _ ≤ Real.sqrt ((Real.sqrt (∫ t in s, f t ⬝ᵥ f t) +
        Real.sqrt (∫ t in s, g t ⬝ᵥ g t)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hc]
        linarith
    _ = _ := Real.sqrt_sq (by positivity)

/-- Helper (l16:thm:errorbound): Cauchy–Schwarz on `(0, T]`:
`(∫_0^T h)² ≤ T ∫_0^T h²`. -/
theorem trb_sq_integral_le {T : ℝ} (hT : 0 ≤ T) {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Ioc 0 T))
    (hh2 : IntegrableOn (fun t => h t ^ 2) (Set.Ioc 0 T)) :
    (∫ t in Set.Ioc 0 T, h t) ^ 2 ≤ (∫ t in Set.Ioc 0 T, h t ^ 2) * T := by
  refine trb_sq_le_of_quad fun x => ?_
  have h0 : 0 ≤ ∫ t in Set.Ioc 0 T, (h t - x) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have hpt : (fun t => (h t - x) ^ 2) = fun t => h t ^ 2 - 2 * x * h t + x ^ 2 := by
    funext t; ring
  have hc : IntegrableOn (fun _ : ℝ => x ^ 2) (Set.Ioc 0 T) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have i1 : IntegrableOn (fun t => h t ^ 2 - 2 * x * h t) (Set.Ioc 0 T) :=
    hh2.sub (hh.const_mul _)
  have i3 : IntegrableOn (fun t => 2 * x * h t) (Set.Ioc 0 T) := hh.const_mul _
  rw [hpt, integral_add i1 hc, integral_sub hh2 i3,
    MeasureTheory.integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hT,
    smul_eq_mul] at h0
  linarith

/-- Helper (l16:thm:errorbound): a continuous matrix function times an integrable signal is
interval integrable. -/
theorem trb_intervalIntegrable_mulVec {k l : ℕ} {F : ℝ → Matrix (Fin k) (Fin l) ℝ}
    (hF : Continuous F) {w : ℝ → Fin l → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntegrableOn w (Set.Ioc a b)) :
    IntervalIntegrable (fun τ => F τ *ᵥ w τ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matNormInf.comp hF).continuousOn (s := Set.Icc a b))
  have hmeas : AEStronglyMeasurable (fun τ => F τ *ᵥ w τ) (volume.restrict (Set.Ioc a b)) := by
    have hF' : Continuous fun τ => Matrix.of.symm (F τ) := hF
    have hg : Continuous fun q : (Fin k → Fin l → ℝ) × (Fin l → ℝ) => Matrix.of q.1 *ᵥ q.2 :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hg.comp_aestronglyMeasurable (hF'.aestronglyMeasurable.prodMk hw.aestronglyMeasurable)
  refine Integrable.mono' (hw.norm.const_mul K) hmeas
    (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => ?_)
  have h1 := hK τ (Set.Ioc_subset_Icc_self hτ)
  rw [Function.comp_apply, Real.norm_eq_abs] at h1
  calc ‖F τ *ᵥ w τ‖ ≤ matNormInf (F τ) * ‖w τ‖ := norm_mulVec_le_matNormInf _ _
    _ ≤ K * ‖w τ‖ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (norm_nonneg _)

/-- Helper (l16:thm:errorbound): the response integral factors as
`∫₀ᵗ e^{A(t-τ)}Bw = e^{At} ∫₀ᵗ e^{-Aτ}Bw`. -/
theorem trb_integral_factor {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (w : ℝ → Fin m → ℝ) (t : ℝ)
    (hint : IntervalIntegrable (fun τ => (expm A (-τ) * B) *ᵥ w τ) volume 0 t) :
    (∫ τ in (0)..t, expm A (t - τ) *ᵥ (B *ᵥ w τ)) =
      expm A t *ᵥ ∫ τ in (0)..t, (expm A (-τ) * B) *ᵥ w τ := by
  have h := ((Matrix.mulVecLin (expm A t)).toContinuousLinearMap).intervalIntegral_comp_comm hint
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← expm_add, sub_eq_add_neg]

/-- Helper (l16:thm:errorbound): the zero-state output of an integrable input is continuous on
`[0, T]`. -/
theorem trb_continuousOn_forcedOutput {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → Fin m → ℝ} (hw : IntegrableOn w (Set.Ioc 0 T)) :
    ContinuousOn (fun t => forcedOutput A B C 0 0 w t) (Set.Icc 0 T) := by
  have hG : Continuous fun τ => expm A (-τ) * B :=
    ((continuous_expm A).comp continuous_neg).matrix_mul continuous_const
  have hGi := trb_intervalIntegrable_mulVec hG hT hw
  have hprim := intervalIntegral.continuousOn_primitive_interval' hGi Set.left_mem_uIcc
  rw [Set.uIcc_of_le hT] at hprim
  have hmv : Continuous fun q : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => C *ᵥ (q.1 *ᵥ q.2) :=
    continuous_const.matrix_mulVec (continuous_fst.matrix_mulVec continuous_snd)
  refine (hmv.comp_continuousOn ((continuous_expm A).continuousOn.prodMk hprim)).congr
    fun t ht => ?_
  have hwt : IntegrableOn w (Set.Ioc 0 t) := hw.mono_set (Set.Ioc_subset_Ioc_right ht.2)
  simp only [Function.comp_apply, forcedOutput, finalState, mulVec_zero, zero_add, zero_mulVec,
    add_zero]
  rw [trb_integral_factor A B w t (trb_intervalIntegrable_mulVec hG ht.1 hwt)]

/-- Helper (l16:thm:errorbound): the zero-state output is linear in integrable inputs. -/
theorem trb_forcedOutput_sub {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) {t : ℝ} (ht : 0 ≤ t)
    {u v : ℝ → Fin m → ℝ} (hu : IntegrableOn u (Set.Ioc 0 t)) (hv : IntegrableOn v (Set.Ioc 0 t)) :
    forcedOutput A B C 0 0 u t - forcedOutput A B C 0 0 v t = forcedOutput A B C 0 0 (u - v) t := by
  have hiu : IntervalIntegrable (fun τ => expm A (t - τ) *ᵥ (B *ᵥ u τ)) volume 0 t := by
    simpa only [mulVec_mulVec] using
      trb_intervalIntegrable_mulVec (continuous_expm_shift_mul A B t) ht hu
  have hiv : IntervalIntegrable (fun τ => expm A (t - τ) *ᵥ (B *ᵥ v τ)) volume 0 t := by
    simpa only [mulVec_mulVec] using
      trb_intervalIntegrable_mulVec (continuous_expm_shift_mul A B t) ht hv
  simp only [forcedOutput, finalState, mulVec_zero, zero_add, zero_mulVec, add_zero]
  rw [← mulVec_sub, ← intervalIntegral.integral_sub hiu hiv]
  congr 1
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [Pi.sub_apply, mulVec_sub]

/-- Helper (l16:thm:errorbound): on `[0, T]` the zero-state output is bounded by the input
energy: `|y(t)|² ≤ K ∫_0^T |w|²`. -/
theorem trb_forcedOutput_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin m) ℝ) (C : Matrix (Fin p) (Fin k) ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K, 0 ≤ K ∧ ∀ w : ℝ → Fin m → ℝ, MemLp w 2 (volume.restrict (Set.Ioc 0 T)) →
      ∀ t ∈ Set.Icc 0 T, forcedOutput A B C 0 0 w t ⬝ᵥ forcedOutput A B C 0 0 w t ≤
        K * ∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_matNormInf.comp (continuous_impulse A B C)).continuousOn (s := Set.Icc 0 T))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hMb : ∀ s ∈ Set.Icc 0 T, matNormInf (C * expm A s * B) ≤ M := fun s hs => by
    have h := hM s hs
    rw [Function.comp_apply, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  refine ⟨p * M ^ 2 * T, by positivity, fun w hw t ht => ?_⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hw1 : IntegrableOn w (Set.Ioc 0 T) := hw.integrable one_le_two
  have hwt : IntegrableOn w (Set.Ioc 0 t) := hw1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
  have hint : IntervalIntegrable (fun τ => (expm A (t - τ) * B) *ᵥ w τ) volume 0 t :=
    trb_intervalIntegrable_mulVec (continuous_expm_shift_mul A B t) ht.1 hwt
  rw [forcedOutput_zero_eq A B C 0 w t hint, zero_mulVec, add_zero]
  set y := ∫ τ in (0)..t, (C * expm A (t - τ) * B) *ᵥ w τ
  set J := ∫ τ in Set.Ioc 0 T, ‖w τ‖
  have hy : ‖y‖ ≤ M * J := by
    have hb : IntervalIntegrable (fun τ => M * ‖w τ‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).2 (hwt.norm.const_mul M)
    calc ‖y‖ ≤ ∫ τ in (0)..t, M * ‖w τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun τ hτ =>
            (norm_mulVec_le_matNormInf _ _).trans (mul_le_mul_of_nonneg_right
              (hMb (t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1, ht.2]⟩) (norm_nonneg _))) hb
      _ = M * ∫ τ in Set.Ioc 0 t, ‖w τ‖ := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.1]
      _ ≤ M * J := mul_le_mul_of_nonneg_left (setIntegral_mono_set hw1.norm
          (Eventually.of_forall fun τ => norm_nonneg _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right ht.2))) hM0
  have hw2 : IntegrableOn (fun τ => ‖w τ‖ ^ 2) (Set.Ioc 0 T) :=
    (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).1 hw
  have hJ := trb_sq_integral_le hT hw1.norm hw2
  have hW : (∫ τ in Set.Ioc 0 T, ‖w τ‖ ^ 2) ≤ ∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ :=
    integral_mono hw2 (integrable_dotProduct_of_memLp_two hw hw)
      fun τ => norm_sq_le_dotProduct_self (w τ)
  calc y ⬝ᵥ y ≤ p * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_sq y
    _ ≤ p * (M * J) ^ 2 := by gcongr
    _ = p * M ^ 2 * J ^ 2 := by ring
    _ ≤ p * M ^ 2 * ((∫ τ in Set.Ioc 0 T, ‖w τ‖ ^ 2) * T) := by gcongr
    _ ≤ p * M ^ 2 * ((∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ) * T) := by gcongr
    _ = p * M ^ 2 * T * ∫ τ in Set.Ioc 0 T, w τ ⬝ᵥ w τ := by ring

/-- Helper (l16:thm:errorbound): a signal continuous on `[0, T]` is square-integrable on
`(0, T]`. -/
theorem trb_memLp_of_continuousOn {k : ℕ} {f : ℝ → Fin k → ℝ} {T : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) : MemLp f 2 (volume.restrict (Set.Ioc 0 T)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact MemLp.of_bound ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    M (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hM t (Set.Ioc_subset_Icc_self ht))

/-- Helper (l16:thm:errorbound): `|a - b|² ≤ 2(|a|² + |b|²)`. -/
theorem trb_dot_sub_le {k : ℕ} (a b : Fin k → ℝ) :
    (a - b) ⬝ᵥ (a - b) ≤ 2 * (a ⬝ᵥ a + b ⬝ᵥ b) := by
  have h := trb_dot_self_nonneg (a + b)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add] at h ⊢
  linarith [dotProduct_comm a b]

/-- Helper (l16:thm:errorbound): if `√x ≤ c + D√ε` for every `ε > 0` then `√x ≤ c`. -/
theorem trb_le_of_forall_sqrt {x c D : ℝ} (hD : 0 ≤ D)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ c + D * Real.sqrt ε) : x ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hD1 : 0 < D + 1 := by linarith
  have hε : 0 < (δ / (D + 1)) ^ 2 := by positivity
  have h1 := h _ hε
  rw [Real.sqrt_sq (by positivity)] at h1
  have h2 : D * (δ / (D + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hD1]
    nlinarith
  linarith

/-- Helper (l16:thm:errorbound): from continuous to finite-energy inputs. If the
difference of the zero-state outputs of two systems satisfies the finite-horizon `L₂` gain
bound `∫₀ᵀ |e|² ≤ γ² ∫₀ᵀ |g|²` for every continuous input `g`, then for every finite-energy
input `u` on `(0, ∞)` the error has finite energy and `‖e‖_{L₂} ≤ γ ‖u‖_{L₂}`. -/
theorem trb_extend {k k' : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin k) ℝ) (A' : Matrix (Fin k') (Fin k') ℝ)
    (B' : Matrix (Fin k') (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k') ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (H : ∀ g : ℝ → Fin m → ℝ, Continuous g → ∀ T : ℝ, 0 ≤ T →
      (∫ t in (0)..T, (forcedOutput A B C 0 0 g t - forcedOutput A' B' C' 0 0 g t) ⬝ᵥ
        (forcedOutput A B C 0 0 g t - forcedOutput A' B' C' 0 0 g t)) ≤
        γ ^ 2 * ∫ t in (0)..T, g t ⬝ᵥ g t)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let e : ℝ → Fin p → ℝ := fun t => forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
    IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∧
      Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤
        γ * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) := by
  intro e
  set E : (ℝ → Fin m → ℝ) → ℝ → Fin p → ℝ := fun w t =>
    forcedOutput A B C 0 0 w t - forcedOutput A' B' C' 0 0 w t with hE
  set U := ∫ t in Set.Ioi 0, u t ⬝ᵥ u t with hU
  have huu : IntegrableOn (fun t => u t ⬝ᵥ u t) (Set.Ioi 0) :=
    integrable_dotProduct_of_memLp_two hu hu
  have hU0 : 0 ≤ U := integral_nonneg fun t => trb_dot_self_nonneg _
  have hũ : MemLp ((Set.Ioi (0 : ℝ)).indicator u) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 hu
  have hũ' : MemLp ((Set.Ioi (0 : ℝ)).indicator u) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat]; exact hũ
  -- the finite-horizon bound
  have hfin : ∀ T : ℝ, 0 ≤ T → IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioc 0 T) ∧
      (∫ t in Set.Ioc 0 T, e t ⬝ᵥ e t) ≤ γ ^ 2 * U := by
    intro T hT
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    have huT : MemLp u 2 (volume.restrict (Set.Ioc 0 T)) :=
      hu.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
    have hEc : ∀ w : ℝ → Fin m → ℝ, IntegrableOn w (Set.Ioc 0 T) →
        ContinuousOn (E w) (Set.Icc 0 T) := fun w hw =>
      (trb_continuousOn_forcedOutput A B C hT hw).sub (trb_continuousOn_forcedOutput A' B' C' hT hw)
    have heL : MemLp e 2 (volume.restrict (Set.Ioc 0 T)) :=
      trb_memLp_of_continuousOn (hEc u (huT.integrable one_le_two))
    have hei : IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioc 0 T) :=
      integrable_dotProduct_of_memLp_two heL heL
    refine ⟨hei, ?_⟩
    set ET := ∫ t in Set.Ioc 0 T, e t ⬝ᵥ e t with hET
    have hET0 : 0 ≤ ET := integral_nonneg fun t => trb_dot_self_nonneg _
    have hUT : (∫ t in Set.Ioc 0 T, u t ⬝ᵥ u t) ≤ U :=
      setIntegral_mono_set huu (Eventually.of_forall fun t => trb_dot_self_nonneg _)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    obtain ⟨K1, hK1, hb1⟩ := trb_forcedOutput_bound A B C hT
    obtain ⟨K2, hK2, hb2⟩ := trb_forcedOutput_bound A' B' C' hT
    set D := Real.sqrt (T * (2 * (K1 + K2)) * m) + γ * Real.sqrt m with hD
    have hD0 : 0 ≤ D := by positivity
    have key : ∀ ε : ℝ, 0 < ε → Real.sqrt ET ≤ γ * Real.sqrt U + D * Real.sqrt ε := by
      intro ε hε
      obtain ⟨g, -, hgε, hgc, hgm⟩ :=
        hũ'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hε
      rw [ENNReal.ofReal_ofNat] at hgm
      simp only [Real.rpow_two] at hgε
      set w : ℝ → Fin m → ℝ := u - g with hw
      have hgT : MemLp g 2 (volume.restrict (Set.Ioc 0 T)) := hgm.restrict _
      have hwT : MemLp w 2 (volume.restrict (Set.Ioc 0 T)) := huT.sub hgT
      have hu1 : IntegrableOn u (Set.Ioc 0 T) := huT.integrable one_le_two
      have hg1 : IntegrableOn g (Set.Ioc 0 T) := hgT.integrable one_le_two
      -- the energy of `w = u - g` on `(0, T]` is at most `mε`
      have hwε : (∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t) ≤ m * ε := by
        have hint := (memLp_two_iff_integrable_sq_norm (hũ.sub hgm).aestronglyMeasurable).1
          (hũ.sub hgm)
        have hw2 := (memLp_two_iff_integrable_sq_norm hwT.aestronglyMeasurable).1 hwT
        calc (∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t) ≤ ∫ t in Set.Ioc 0 T, (m : ℝ) * ‖w t‖ ^ 2 :=
              integral_mono (integrable_dotProduct_of_memLp_two hwT hwT) (hw2.const_mul _)
                fun t => dotProduct_self_le_card_mul_sq (w t)
          _ = m * ∫ t in Set.Ioc 0 T,
                ‖((Set.Ioi (0 : ℝ)).indicator u - g) t‖ ^ 2 := by
              rw [MeasureTheory.integral_const_mul]
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
              simp only [hw, Pi.sub_apply, Set.indicator_of_mem (Set.Ioc_subset_Ioi_self ht)]
          _ ≤ m * ∫ t, ‖((Set.Ioi (0 : ℝ)).indicator u - g) t‖ ^ 2 := by
              exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
                (Eventually.of_forall fun t => by positivity)) (Nat.cast_nonneg _)
          _ ≤ m * ε := by
              gcongr
              exact hgε
      have hlin : ∀ t ∈ Set.Icc 0 T, e t = E w t + E g t := by
        intro t ht
        have hut := hu1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have hgt := hg1.mono_set (Set.Ioc_subset_Ioc_right ht.2)
        have h1 := trb_forcedOutput_sub A B C ht.1 hut hgt
        have h2 := trb_forcedOutput_sub A' B' C' ht.1 hut hgt
        simp only [e, hE, hw]
        rw [← h1, ← h2]
        abel
      have hW0 : 0 ≤ ∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t :=
        integral_nonneg fun t => trb_dot_self_nonneg _
      have hEw : ∀ t ∈ Set.Icc 0 T, E w t ⬝ᵥ E w t ≤ 2 * (K1 + K2) * (m * ε) := by
        intro t ht
        have h0 := trb_dot_sub_le (forcedOutput A B C 0 0 w t) (forcedOutput A' B' C' 0 0 w t)
        have h1 := hb1 w hwT t ht
        have h2 := hb2 w hwT t ht
        have h3 := mul_le_mul_of_nonneg_left hwε hK1
        have h4 := mul_le_mul_of_nonneg_left hwε hK2
        simp only [hE]
        nlinarith
      have hEwL := trb_memLp_of_continuousOn (hEc w (hwT.integrable one_le_two))
      have hEgL := trb_memLp_of_continuousOn (hEc g hg1)
      have hEwint : (∫ t in Set.Ioc 0 T, E w t ⬝ᵥ E w t) ≤ T * (2 * (K1 + K2) * (m * ε)) := by
        calc (∫ t in Set.Ioc 0 T, E w t ⬝ᵥ E w t) ≤
              ∫ _t in Set.Ioc 0 T, 2 * (K1 + K2) * (m * ε) :=
              setIntegral_mono_on (integrable_dotProduct_of_memLp_two hEwL hEwL)
                (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
                fun t ht => hEw t (Set.Ioc_subset_Icc_self ht)
          _ = T * (2 * (K1 + K2) * (m * ε)) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul, sub_zero]
      have hEgint : (∫ t in Set.Ioc 0 T, E g t ⬝ᵥ E g t) ≤
          γ ^ 2 * ∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t := by
        have h := H g hgc T hT
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT] at h
        exact h
      have hgg : Real.sqrt (∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t) ≤
          Real.sqrt U + Real.sqrt m * Real.sqrt ε := by
        have hm := trb_minkowski huT (hgT.sub huT)
        simp only [Pi.sub_apply, add_sub_cancel] at hm
        have e2 : (∫ t in Set.Ioc 0 T, (g t - u t) ⬝ᵥ (g t - u t)) =
            ∫ t in Set.Ioc 0 T, w t ⬝ᵥ w t := by
          congr 1
          funext t
          rw [hw, Pi.sub_apply, ← neg_sub (u t) (g t), neg_dotProduct, dotProduct_neg, neg_neg]
        rw [e2] at hm
        refine hm.trans (add_le_add (Real.sqrt_le_sqrt hUT) ?_)
        rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
        exact Real.sqrt_le_sqrt hwε
      have hee : ET = ∫ t in Set.Ioc 0 T, (E w t + E g t) ⬝ᵥ (E w t + E g t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht => by
          simp only [hlin t (Set.Ioc_subset_Icc_self ht)]
      have hm2 := trb_minkowski hEwL hEgL
      rw [← hee] at hm2
      have hK : 0 ≤ T * (2 * (K1 + K2)) * m := by positivity
      calc Real.sqrt ET ≤ Real.sqrt (∫ t in Set.Ioc 0 T, E w t ⬝ᵥ E w t) +
            Real.sqrt (∫ t in Set.Ioc 0 T, E g t ⬝ᵥ E g t) := hm2
        _ ≤ Real.sqrt (T * (2 * (K1 + K2)) * m * ε) +
            Real.sqrt (γ ^ 2 * ∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t) := by
            refine add_le_add (Real.sqrt_le_sqrt (hEwint.trans_eq (by ring)))
              (Real.sqrt_le_sqrt hEgint)
        _ = Real.sqrt (T * (2 * (K1 + K2)) * m) * Real.sqrt ε +
            γ * Real.sqrt (∫ t in Set.Ioc 0 T, g t ⬝ᵥ g t) := by
            rw [Real.sqrt_mul hK, Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ]
        _ ≤ Real.sqrt (T * (2 * (K1 + K2)) * m) * Real.sqrt ε +
            γ * (Real.sqrt U + Real.sqrt m * Real.sqrt ε) := by gcongr
        _ = γ * Real.sqrt U + D * Real.sqrt ε := by rw [hD]; ring
    have hs := trb_le_of_forall_sqrt hD0 key
    calc ET = Real.sqrt ET ^ 2 := (Real.sq_sqrt hET0).symm
      _ ≤ (γ * Real.sqrt U) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      _ = γ ^ 2 * U := by rw [mul_pow, Real.sq_sqrt hU0]
  -- the infinite horizon
  have hint : ∀ T, IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioc 0 T) := fun T => by
    rcases le_or_gt 0 T with hT | hT
    · exact (hfin T hT).1
    · rw [Set.Ioc_eq_empty (not_lt.2 hT.le)]
      exact integrableOn_empty
  have hpart : ∀ T, 0 ≤ T → (∫ t in (0)..T, e t ⬝ᵥ e t) ≤ γ ^ 2 * U := fun T hT => by
    rw [intervalIntegral.integral_of_le hT]
    exact (hfin T hT).2
  have hIoi : IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (γ ^ 2 * U) 0 (b := id) hint
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hn : ∀ t ∈ Set.uIcc 0 T, ‖e t ⬝ᵥ e t‖ = e t ⬝ᵥ e t := fun t _ =>
      Real.norm_of_nonneg (trb_dot_self_nonneg _)
    rw [id_eq, intervalIntegral.integral_congr hn]
    exact hpart T hT
  have hlim : (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤ γ ^ 2 * U :=
    le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id)
      (by filter_upwards [eventually_ge_atTop 0] with T hT using hpart T hT)
  refine ⟨hIoi, ?_⟩
  calc Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤ Real.sqrt (γ ^ 2 * U) := Real.sqrt_le_sqrt hlim
    _ = γ * Real.sqrt U := by rw [Real.sqrt_mul (sq_nonneg γ), Real.sqrt_sq hγ]

/-- Helper (l16:thm:errorbound): the balanced Lyapunov equations restrict to any set of
coordinates (`Σ` is diagonal). -/
theorem trb_lyap_trunc {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (ι : Fin k → Fin n)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C)) :
    A.submatrix ι ι * diagonal (σ ∘ ι) + diagonal (σ ∘ ι) * (A.submatrix ι ι)ᵀ =
        -(B.submatrix ι id * (B.submatrix ι id)ᵀ) ∧
      (A.submatrix ι ι)ᵀ * diagonal (σ ∘ ι) + diagonal (σ ∘ ι) * A.submatrix ι ι =
        -((C.submatrix id ι)ᵀ * C.submatrix id ι) := by
  constructor
  · ext i j
    have := congrFun (congrFun hc (ι i)) (ι j)
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this
  · ext i j
    have := congrFun (congrFun ho (ι i)) (ι j)
    simp only [Matrix.add_apply, mul_diagonal, diagonal_mul, Matrix.neg_apply] at this ⊢
    simp only [transpose_apply, submatrix_apply, Function.comp_apply, Matrix.mul_apply, id]
      at this ⊢
    exact this

/-- Helper (l16:thm:errorbound): a signal continuous on every `[0, T]` with `∫_0^∞ f ⬝ f < ∞` is
square-integrable on `(0, ∞)`. -/
theorem trb_memLp_Ioi {k : ℕ} {f : ℝ → Fin k → ℝ}
    (hc : ∀ T : ℝ, 0 ≤ T → ContinuousOn f (Set.Icc 0 T))
    (h : IntegrableOn (fun t => f t ⬝ᵥ f t) (Set.Ioi 0)) :
    MemLp f 2 (volume.restrict (Set.Ioi 0)) := by
  have hci : ContinuousOn f (Set.Ici 0) := by
    intro t ht
    have h1 : 0 ≤ t + 1 := by linarith [Set.mem_Ici.1 ht]
    refine (hc (t + 1) h1 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
    (hci.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 (h.mono'
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun t => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact norm_sq_le_dotProduct_self (f t)

/-- Helper (l16:thm:errorbound): one step. Removing one state `k` from the order-`(k+1)`
truncation of a balanced realization with positive Hankel singular values changes the output by
at most `2σ_{k+1}‖u‖_{L₂}`. -/
theorem trb_step (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < σ i)
    (hc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ))
    (ho : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C)) {k : ℕ} (hk : k + 1 ≤ n)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let ι₁ : Fin (k + 1) → Fin n := Fin.castLE hk
    let ι₀ : Fin k → Fin n := Fin.castLE (Nat.le_of_succ_le hk)
    let d : ℝ → Fin p → ℝ := fun t =>
      forcedOutput (A.submatrix ι₁ ι₁) (B.submatrix ι₁ id) (C.submatrix id ι₁) 0 0 u t -
        forcedOutput (A.submatrix ι₀ ι₀) (B.submatrix ι₀ id) (C.submatrix id ι₀) 0 0 u t
    IntegrableOn (fun t => d t ⬝ᵥ d t) (Set.Ioi 0) ∧
      Real.sqrt (∫ t in Set.Ioi 0, d t ⬝ᵥ d t) ≤
        2 * σ ⟨k, hk⟩ * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) := by
  intro ι₁ ι₀ d
  obtain ⟨hc', ho'⟩ := trb_lyap_trunc A B C σ ι₁ hc ho
  have htail : ∀ i : Fin (k + 1), k ≤ (i : ℕ) → (σ ∘ ι₁) i = σ ⟨k, hk⟩ := by
    intro i hi
    simp only [Function.comp_apply]
    congr 1
    exact Fin.ext (by simp only [ι₁, Fin.val_castLE]; omega)
  have H := trb_one_step_finite (A.submatrix ι₁ ι₁) (B.submatrix ι₁ id) (C.submatrix id ι₁)
    (σ ∘ ι₁) (Nat.le_succ k) (σ ⟨k, hk⟩) (hσ _) (fun i => hσ _) htail hc' ho'
  exact trb_extend (A.submatrix ι₁ ι₁) (B.submatrix ι₁ id) (C.submatrix id ι₁)
    (A.submatrix ι₀ ι₀) (B.submatrix ι₀ id) (C.submatrix id ι₀) (2 * σ ⟨k, hk⟩)
    (by linarith [hσ ⟨k, hk⟩]) (fun g hg T hT => H g hg T hT) u hu


/-- Helper (l16:thm:errorbound): adding the index `k` to the window `[r, k)`. -/
theorem trb_sum_succ (σ : Fin n → ℝ) {r k : ℕ} (hrk : r ≤ k) (hk : k + 1 ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k + 1), σ i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k), σ i) + σ ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

end TruncErrorEx

open TruncErrorEx in
/-- `l16:thm:errorbound` (part: upper bound) For a balanced minimal realization with `Â`
Hurwitz and its balanced truncation of order `r`, `σ_r > σ_{r+1}`, driven from rest by the same
finite-energy input `u` on `[0, ∞)`: the output error `y - y_r` has finite energy and
`‖y - y_r‖_{L₂} ≤ 2(σ_{r+1} + ⋯ + σₙ)‖u‖_{L₂}`.
Proved, not just cited: the book states this bound without proof (Notes and References: Enns,
Glover); the Lean proof truncates one state at a time, bounding each step by
`2σ_k` with the bounded-real storage function, and extends from continuous to finite-energy inputs
by density.
DECISION: "finite energy" is square-integrable on `(0, ∞)`; `‖v‖_{L₂} = (∫_0^∞ v ⬝ v)^{1/2}`;
outputs by the variation-of-constants formula (`forcedOutput`, `D = 0`, `x(0) = 0`);
truncation and indexing as in `truncation_lyapunov`. -/
theorem truncation_error_bound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (u : ℝ → Fin m → ℝ) (hu : MemLp u 2 (volume.restrict (Set.Ioi 0))) :
    let ι : Fin r → Fin n := Fin.castLE hrn.le
    let e : ℝ → Fin p → ℝ := fun t =>
      forcedOutput A B C 0 0 u t -
        forcedOutput (A.submatrix ι ι) (B.submatrix ι id) (C.submatrix id ι) 0 0 u t
    IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∧
    Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t) ≤
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i) *
        Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) := by
  -- the gap is not needed: the bound telescopes over one-state truncations, each of which
  -- satisfies the balanced Lyapunov equations (`r > 0` is not needed either)
  have _ := hr0
  have _ := hgap
  intro ι e
  obtain ⟨hA, -, -, hcg, hog⟩ := hbal
  have hLc : A * diagonal σ + diagonal σ * Aᵀ = -(B * Bᵀ) := by
    rw [← hcg]; exact (gramianInf_spec A B hA).2.1
  have hLo : Aᵀ * diagonal σ + diagonal σ * A = -(Cᵀ * C) := by
    rw [← hog]; exact (obsGramianInf_spec A C hA).2.2.2.1
  have hσ : ∀ i, 0 < σ i := by
    have hctrl := ((minimal_iff _ A B C fun _ _ => rfl).1 hmin).1
    have hPD := ((gramianInf_spec A B hA).2.2.2).2 hctrl
    rw [hcg] at hPD
    exact Matrix.posDef_diagonal_iff.1 hPD
  have hu1 : ∀ T : ℝ, IntegrableOn u (Set.Ioc 0 T) := fun T => by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) T)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact (hu.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)).integrable
      one_le_two
  set U := ∫ t in Set.Ioi 0, u t ⬝ᵥ u t with hU
  let Y : (k : ℕ) → k ≤ n → ℝ → Fin p → ℝ := fun k hk t =>
    forcedOutput (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) (B.submatrix (Fin.castLE hk) id)
      (C.submatrix id (Fin.castLE hk)) 0 0 u t
  have hYc : ∀ k (hk : k ≤ n) (T : ℝ), 0 ≤ T → ContinuousOn (Y k hk) (Set.Icc 0 T) :=
    fun _ _ _ hT => trb_continuousOn_forcedOutput _ _ _ hT (hu1 _)
  have main : ∀ k, r ≤ k → ∀ hk : k ≤ n,
      IntegrableOn (fun t => (Y k hk t - Y r hrn.le t) ⬝ᵥ (Y k hk t - Y r hrn.le t))
        (Set.Ioi 0) ∧
      Real.sqrt (∫ t in Set.Ioi 0, (Y k hk t - Y r hrn.le t) ⬝ᵥ (Y k hk t - Y r hrn.le t)) ≤
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k), σ i) *
          Real.sqrt U := by
    intro k hrk
    induction k, hrk using Nat.le_induction with
    | base =>
      intro hk
      have hS : ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < r), σ i =
          0 := Finset.sum_eq_zero fun i hi => by
        simp only [Finset.mem_filter] at hi
        omega
      have hd : ∀ t, Y r hk t - Y r hrn.le t = 0 := fun t => sub_self _
      simp only [hd, zero_dotProduct, integral_zero, Real.sqrt_zero, hS, mul_zero, zero_mul,
        le_refl, and_true]
      exact integrableOn_zero
    | succ k hrk ih =>
      intro hk
      have hk' : k ≤ n := by omega
      obtain ⟨hi1, hb1⟩ := trb_step A B C σ hσ hLc hLo hk u hu
      obtain ⟨hi2, hb2⟩ := ih hk'
      have hm1 : MemLp (fun t => Y (k + 1) hk t - Y k hk' t) 2 (volume.restrict (Set.Ioi 0)) :=
        trb_memLp_Ioi (fun T hT => (hYc (k + 1) hk T hT).sub (hYc k hk' T hT)) hi1
      have hm2 : MemLp (fun t => Y k hk' t - Y r hrn.le t) 2 (volume.restrict (Set.Ioi 0)) :=
        trb_memLp_Ioi (fun T hT => (hYc k hk' T hT).sub (hYc r hrn.le T hT)) hi2
      have hsum : (fun t => Y (k + 1) hk t - Y r hrn.le t) =
          fun t => (Y (k + 1) hk t - Y k hk' t) + (Y k hk' t - Y r hrn.le t) :=
        funext fun t => (sub_add_sub_cancel _ _ _).symm
      have hm : MemLp (fun t => Y (k + 1) hk t - Y r hrn.le t) 2 (volume.restrict (Set.Ioi 0)) :=
        by rw [hsum]; exact hm1.add hm2
      refine ⟨integrable_dotProduct_of_memLp_two hm hm, ?_⟩
      have hmink := trb_minkowski hm1 hm2
      rw [trb_sum_succ σ hrk hk]
      calc Real.sqrt (∫ t in Set.Ioi 0, (Y (k + 1) hk t - Y r hrn.le t) ⬝ᵥ
            (Y (k + 1) hk t - Y r hrn.le t))
          = Real.sqrt (∫ t in Set.Ioi 0, ((Y (k + 1) hk t - Y k hk' t) +
            (Y k hk' t - Y r hrn.le t)) ⬝ᵥ ((Y (k + 1) hk t - Y k hk' t) +
            (Y k hk' t - Y r hrn.le t))) := by simp only [sub_add_sub_cancel]
        _ ≤ _ := hmink
        _ ≤ 2 * σ ⟨k, hk⟩ * Real.sqrt U +
            2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < k), σ i) *
              Real.sqrt U := add_le_add hb1 hb2
        _ = _ := by ring
  obtain ⟨h1, h2⟩ := main n hrn.le le_rfl
  have hS : ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ) ∧ (i : ℕ) < n), σ i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ (i : ℕ)), σ i :=
    Finset.sum_congr (Finset.filter_congr fun i _ => by simp only [i.isLt, and_true]) fun _ _ => rfl
  rw [hS] at h2
  exact ⟨h1, h2⟩

/-- `l16:thm:errorbound` (part: lower bound) No model of order `r` does better than `σ_{r+1}`:
for every realization `(A', B', C')` of dimension `r` and every `ε > 0` there is a nonzero
finite-energy input `u` (`∫_0^∞ u ⬝ u > 0`) with `‖y - y_r‖_{L₂} ≥ (σ_{r+1} - ε)‖u‖_{L₂}`, `y_r`
the output of `(A', B', C')`.
Proved, not just cited: the book states this bound without proof (Notes and References: Enns,
Glover); the proof is the library's `exists_input_error_ge`, which needs neither `hr0` nor `hgap`.
DECISION: "an input `u`" is read as "a nonzero input `u`" (`u = 0`
satisfies the bound trivially).
DECISION: "nonzero" is positive energy `0 < ∫_0^∞ u ⬝ u`; an error of infinite energy
(`¬ IntegrableOn`) satisfies the bound (its `L₂` norm is `∞`), avoiding the junk value `0` of the
integral. -/
theorem truncation_lower_bound (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (σ : Fin n → ℝ) (hbal : IsBalanced A B C σ)
    (hmin : IsMinimalRealization A B C (fun t => C * expm A t * B)) (r : ℕ) (hr0 : 0 < r)
    (hrn : r < n) (hgap : σ ⟨r, hrn⟩ < σ ⟨r - 1, by omega⟩)
    (A' : Matrix (Fin r) (Fin r) ℝ) (B' : Matrix (Fin r) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin r) ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℝ → Fin m → ℝ, MemLp u 2 (volume.restrict (Set.Ioi 0)) ∧
      0 < (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ∧
      let e : ℝ → Fin p → ℝ := fun t =>
        forcedOutput A B C 0 0 u t - forcedOutput A' B' C' 0 0 u t
      (¬ IntegrableOn (fun t => e t ⬝ᵥ e t) (Set.Ioi 0) ∨
        (σ ⟨r, hrn⟩ - ε) * Real.sqrt (∫ t in Set.Ioi 0, u t ⬝ᵥ u t) ≤
          Real.sqrt (∫ t in Set.Ioi 0, e t ⬝ᵥ e t)) := by
  -- the gap `hgap` is not needed (see the docstring); the approved statement keeps it
  have _ := hgap
  obtain ⟨hctrl, -⟩ := (minimal_iff _ A B C fun _ _ => rfl).1 hmin
  exact exists_input_error_ge A B C σ hbal hctrl hrn A' B' C' ε hε

end LinearSystemsBook.Ch16

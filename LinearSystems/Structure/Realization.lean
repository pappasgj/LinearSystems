/-
Copyright (c) 2026 George J. Pappas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George J. Pappas
-/
import Mathlib
import LinearSystems.Foundations.MatrixExp
import LinearSystems.Structure.Controllability
import LinearSystems.Structure.Observability
import LinearSystems.Structure.Kalman

/-!
# Realizations, Markov parameters, Hankel matrices, minimality

State-space realizations of a transfer function, Markov parameters, Hankel matrices and minimality.

## Implementation notes

Part of the `LinearSystems` library (see LIBRARY.md). Moved from the book layer
(`LinearSystemsBook/Ch16.lean`) by the library refactor, in namespace
`LinearSystems`. Docstrings keep the book labels and the book's DECISIONs.

Inputs and outputs are indexed by any finite types `ι`, `κ` (LIBRARY.md, D3); the book
layer instantiates them at `Fin m`, `Fin p`. States stay indexed by `Fin n`.
-/

open Matrix MeasureTheory intervalIntegral Filter Topology
open scoped Matrix

namespace LinearSystems

variable {n m p : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Dictionary entry `isRealization` (book l16:def:realization): `(A, B, C)` is a realization
of the `p × m` matrix function `h` on `[0, ∞)`: `h(t) = Ce^{At}B` for all `t ≥ 0`. Its dimension
is the size `n` of `A`. DECISION: `h` is a function on all of `ℝ`; only `t ≥ 0` is constrained. -/
def IsRealization (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (h : ℝ → Matrix κ ι ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → h t = C * expm A t * B

/-- Dictionary entry `markov` (book l16:def:markov): the Markov parameters `h_k = CA^kB`,
`k = 0, 1, 2, …`. -/
def markov (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (k : ℕ) : Matrix κ ι ℝ :=
  C * A ^ k * B

/-- Dictionary entry `hankel` (book l16:def:hankel): the Hankel matrix `ℋ_{r,s}` of a
sequence of `p × m` matrices `h₀, h₁, …`: the `rp × sm` block matrix whose `(i, j)` block is
`h_{i+j}`. Rows are indexed by `(i, a)` = row `a` of block row `i`, columns by `(j, b)`, as in
`obsMatrixN` and `ctrbMatrixN`. -/
def hankel (h : ℕ → Matrix κ ι ℝ) (r s : ℕ) :
    Matrix (Fin r × κ) (Fin s × ι) ℝ :=
  Matrix.of fun q c => h ((q.1 : ℕ) + (c.1 : ℕ)) q.2 c.2

/-- Dictionary entry `hankelShift` (book l16:def:hankel): the shifted Hankel matrix
`ℋ^↑_{r,s}`, whose `(i, j)` block is `h_{i+j+1}`. -/
def hankelShift (h : ℕ → Matrix κ ι ℝ) (r s : ℕ) :
    Matrix (Fin r × κ) (Fin s × ι) ℝ :=
  Matrix.of fun q c => h ((q.1 : ℕ) + (c.1 : ℕ) + 1) q.2 c.2

/-- Dictionary entry `hankelRank` (book l16:def:hankelrank): the Hankel rank `ρ(h) =
max_{r,s} rank ℋ_{r,s}` of a sequence `h₀, h₁, …`. DECISION: a supremum in `ℕ`, whose junk value
for an unbounded set of ranks is `0`; for the Markov parameters of a realization the ranks are
bounded by the dimension (l16:pro:factor), and the maximum is attained. -/
noncomputable def hankelRank (h : ℕ → Matrix κ ι ℝ) : ℕ :=
  ⨆ r : ℕ, ⨆ s : ℕ, (hankel h r s).rank

/-- Dictionary entry `isMinimalRealization` (book l16:def:minimal): `(A, B, C)` is a minimal
realization of `h`: it is a realization of `h`, and no realization of `h` has smaller dimension. -/
def IsMinimalRealization (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ)
    (C : Matrix κ (Fin n) ℝ) (h : ℝ → Matrix κ ι ℝ) : Prop :=
  IsRealization A B C h ∧
    ∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) ι ℝ)
      (C' : Matrix κ (Fin k) ℝ), IsRealization A' B' C' h → n ≤ k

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
      ∀ t : ℝ, 0 ≤ t → C * expm A t * B = C' * expm A' t * B') := by
  refine ⟨Iff.rfl, ?_, ?_⟩
  · rintro ⟨g, hg, hg'⟩ t ht
    rw [← hg t ht, hg' t ht]
  · intro hh
    exact ⟨fun t => C * expm A t * B, fun _ _ => rfl, fun t ht => hh t ht⟩

/-- `l16:def:markov` The Markov parameters of `(A, B, C)` are `h_k = CA^kB` (`markov`,
unfolded). -/
theorem markov_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (k : ℕ) :
    markov A B C k = C * A ^ k * B := by
  rfl

/-- Helper (no book label, l16:pro:markov): the entry `(a, b)` of `C e^{At} X` has derivative
the entry `(a, b)` of `C e^{At} A X`. -/
theorem hasDerivAt_mul_expm_mul_apply {κ ι : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix κ (Fin n) ℝ) (X : Matrix (Fin n) ι ℝ)
    (a : κ) (b : ι) (t : ℝ) :
    HasDerivAt (fun s => (C * expm A s * X) a b) ((C * expm A t * (A * X)) a b) t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (C * M * X) a b
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expm A t)
  have e : L (expm A t * A) = (C * expm A t * (A * X)) a b := by
    change (C * (expm A t * A) * X) a b = _
    simp only [Matrix.mul_assoc]
  exact h.congr_deriv e

/-- Helper (no book label, l16:pro:markov): equal impulse responses on `t ≥ 0` give
`Ce^{At}AʲB = C'e^{A't}A'ʲB'` for every `j` and `t > 0`. -/
theorem mul_expm_mul_pow_mul_eq_of_impulse_eq {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → C * expm A t * B = C' * expm A' t * B') (j : ℕ) :
    ∀ t : ℝ, 0 < t → C * expm A t * (A ^ j * B) = C' * expm A' t * (A' ^ j * B') := by
  induction j with
  | zero => intro t ht; simpa using h t ht.le
  | succ j ih =>
    intro t ht
    ext a b
    have hG := (hasDerivAt_mul_expm_mul_apply A C (A ^ j * B) a b t).sub
      (hasDerivAt_mul_expm_mul_apply A' C' (A' ^ j * B') a b t)
    have hev : (fun s => (C * expm A s * (A ^ j * B)) a b - (C' * expm A' s * (A' ^ j * B')) a b)
        =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [ih s hs, sub_self]
    have h0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    have := hG.unique h0
    rw [sub_eq_zero] at this
    simpa only [pow_succ', Matrix.mul_assoc] using this

/-- `l16:pro:markov` (part: continuous time) Two realizations, possibly of different
dimensions `n` and `k`, have the same impulse response on `t ≥ 0` iff they have the same Markov
parameters. -/
theorem markov_determines (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∀ t : ℝ, 0 ≤ t → C * expm A t * B = C' * expm A' t * B') ↔
      ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B' := by
  constructor
  · intro h j
    have hpos := mul_expm_mul_pow_mul_eq_of_impulse_eq A B C A' B' C' h j
    have hcl : IsClosed {t : ℝ | C * expm A t * (A ^ j * B) = C' * expm A' t * (A' ^ j * B')} :=
      isClosed_eq ((continuous_const.matrix_mul (continuous_expm A)).matrix_mul continuous_const)
        ((continuous_const.matrix_mul (continuous_expm A')).matrix_mul continuous_const)
    have h0 : (0 : ℝ) ∈ closure (Set.Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
    have := hcl.closure_subset_iff.mpr (fun t ht => hpos t ht) h0
    simpa [expm_zero, Matrix.mul_assoc] using this
  · intro h t _
    exact mul_expm_mul_eq_of_mul_pow_mul_eq A B C A' B' C' h t

/-- `l16:pro:markov` (part: discrete time) The zero-state responses of
`x(t+1) = Ax(t) + Bu(t)`, `y(t) = Cx(t)` and of `(A', B', C')` agree for every input at every
time iff the Markov parameters agree. -/
theorem markov_determines_dt (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) {k : ℕ} (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ) :
    (∀ (u : ℕ → Fin m → ℝ) (t : ℕ), C *ᵥ dtState A B 0 u t = C' *ᵥ dtState A' B' 0 u t) ↔
      ∀ j : ℕ, C * A ^ j * B = C' * A' ^ j * B' := by
  have hform : ∀ {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin l) ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ),
      C *ᵥ dtState A B 0 u t = ∑ i : Fin t, (C * A ^ (t - 1 - i) * B) *ᵥ u i := by
    intro l A B C u t
    rw [dtState_eq, mulVec_zero, zero_add, mulVec_sum]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h j
    ext a b
    let u : ℕ → Fin m → ℝ := fun i => if i = 0 then Pi.single b 1 else 0
    have key : ∀ {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin m) ℝ)
        (C : Matrix (Fin p) (Fin l) ℝ), (C *ᵥ dtState A B 0 u (j + 1)) a = (C * A ^ j * B) a b := by
      intro l A B C
      rw [hform, Finset.sum_eq_single (0 : Fin (j + 1))]
      · simp [u]
      · intro i _ hi
        have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [u, this]
      · simp
    rw [← key A B C, ← key A' B' C', h u (j + 1)]
  · intro h u t
    rw [hform, hform]
    simp only [h]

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
    hankelShift h r s = hankel (fun k => h (k + 1)) r s := by
  exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

/-- `l16:pro:factor` With `h_k = CA^kB`, `ℋ_{r,s} = 𝒪_r 𝒞_s` and `ℋ^↑_{r,s} = 𝒪_r A 𝒞_s`, where
`𝒪_r = obsMatrixN A C r`, `𝒞_s = ctrbMatrixN A B s`; consequently `rank ℋ_{r,s} ≤ n`. -/
theorem hankel_factor (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (r s : ℕ) :
    hankel (markov A B C) r s = obsMatrixN A C r * ctrbMatrixN A B s ∧
    hankelShift (markov A B C) r s = obsMatrixN A C r * A * ctrbMatrixN A B s ∧
    (hankel (markov A B C) r s).rank ≤ n := by
  have h1 : hankel (markov A B C) r s = obsMatrixN A C r * ctrbMatrixN A B s := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have : C * A ^ ((i : ℕ) + (j : ℕ)) * B = (C * A ^ (i : ℕ)) * (A ^ (j : ℕ) * B) := by
      rw [pow_add]; simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    change (C * A ^ ((i : ℕ) + (j : ℕ)) * B) a b =
      ∑ l, (C * A ^ (i : ℕ)) a l * (A ^ (j : ℕ) * B) l b
    rw [this, Matrix.mul_apply]
  refine ⟨h1, ?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    have : C * A ^ ((i : ℕ) + (j : ℕ) + 1) * B =
        (C * A ^ (i : ℕ)) * A * (A ^ (j : ℕ) * B) := by
      rw [show (i : ℕ) + (j : ℕ) + 1 = (i : ℕ) + 1 + (j : ℕ) by omega, pow_add, pow_succ]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    change (C * A ^ ((i : ℕ) + (j : ℕ) + 1) * B) a b =
      ∑ l, (C * A ^ (i : ℕ) * A) a l * (A ^ (j : ℕ) * B) l b
    rw [this, Matrix.mul_apply]
  · rw [h1]
    exact (rank_mul_le_right _ _).trans (rank_le_card_height _ |>.trans (by simp))

/-- Helper (no book label, l16:pro:stabilize): `𝒪_N(A, C) = 𝒞_N(Aᵀ, Cᵀ)ᵀ`. -/
theorem obsMatrixN_eq_transpose_ctrbMatrixN (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (N : ℕ) :
    obsMatrixN A C N = (ctrbMatrixN Aᵀ Cᵀ N)ᵀ := by
  ext ⟨i, a⟩ l
  simp only [obsMatrixN, ctrbMatrixN, of_apply, transpose_apply]
  rw [← transpose_pow, ← transpose_mul, transpose_apply]

/-- Helper (no book label, l16:pro:stabilize): the kernel of `Mᵀ` is determined by the range
of `M`. -/
theorem ker_transpose_eq_of_range_eq {α β β' : Type} [Fintype α] [Fintype β] [Fintype β']
    (M : Matrix α β ℝ) (M' : Matrix α β' ℝ)
    (h : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin) :
    LinearMap.ker Mᵀ.mulVecLin = LinearMap.ker M'ᵀ.mulVecLin := by
  have key : ∀ {γ : Type} [Fintype γ] (N : Matrix α γ ℝ) (x : α → ℝ),
      x ∈ LinearMap.ker Nᵀ.mulVecLin ↔ ∀ y ∈ LinearMap.range N.mulVecLin, x ⬝ᵥ y = 0 := by
    intro γ _ N x
    classical
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · rintro hx _ ⟨v, rfl⟩
      rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, hx, zero_dotProduct]
    · intro hx
      ext c
      have := hx _ ⟨Pi.single c 1, rfl⟩
      rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single,
        mul_one] at this
      exact this
  ext x
  exact (key M x).trans (h ▸ (key M' x).symm)

/-- Helper (no book label, l16:pro:stabilize): `rank (OK)` depends only on `ker O` and
`range K`. -/
theorem rank_mul_eq_of_ker_eq_of_range_eq {α α' β β' : Type} [Fintype β] [Fintype β']
    (O : Matrix α (Fin n) ℝ) (O' : Matrix α' (Fin n) ℝ) (K : Matrix (Fin n) β ℝ)
    (K' : Matrix (Fin n) β' ℝ) (hO : LinearMap.ker O.mulVecLin = LinearMap.ker O'.mulVecLin)
    (hK : LinearMap.range K.mulVecLin = LinearMap.range K'.mulVecLin) :
    (O * K).rank = (O' * K').rank := by
  have aux : ∀ {α β : Type} [Fintype β] (O : Matrix α (Fin n) ℝ)
      (K : Matrix (Fin n) β ℝ), (O * K).rank +
        Module.finrank ℝ ((LinearMap.ker O.mulVecLin).comap
          (LinearMap.range K.mulVecLin).subtype) =
        Module.finrank ℝ (LinearMap.range K.mulVecLin) := by
    intro α β _ O K
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, ← Submodule.range_subtype
      (LinearMap.range K.mulVecLin), ← LinearMap.range_comp, ← LinearMap.ker_comp,
      Submodule.range_subtype]
    exact LinearMap.finrank_range_add_finrank_ker _
  have h1 := aux O K
  have h2 := aux O' K'
  rw [hO, hK] at h1
  omega

/-- Helper (no book label, l16:pro:stabilize): `rank ℋ_{r,s}` is nondecreasing in `r`. -/
theorem rank_hankel_mono_left {κ ι : Type*} [Fintype ι]
    (h : ℕ → Matrix κ ι ℝ) (r r' s : ℕ) (hr : r ≤ r') :
    (hankel h r s).rank ≤ (hankel h r' s).rank := by
  have : hankel h r s =
      (hankel h r' s).submatrix (fun q : Fin r × κ => (Fin.castLE hr q.1, q.2)) id := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [hankel]
  rw [this]
  exact rank_submatrix_le _ _ _

/-- Helper (no book label, l16:pro:stabilize): `rank ℋ_{r,s}` is nondecreasing in `s`. -/
theorem rank_hankel_mono_right {κ ι : Type*} [Fintype ι]
    (h : ℕ → Matrix κ ι ℝ) (r s s' : ℕ) (hs : s ≤ s') :
    (hankel h r s).rank ≤ (hankel h r s').rank := by
  have : hankel h r s =
      (hankel h r s').submatrix id (fun q : Fin s × ι => (Fin.castLE hs q.1, q.2)) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [hankel]
  rw [this]
  exact rank_submatrix_le _ _ _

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
      (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) r s').rank) := by
  have hO : ∀ r : ℕ, n ≤ r →
      LinearMap.ker (obsMatrixN A C r).mulVecLin = LinearMap.ker (obsMatrixN A C n).mulVecLin := by
    intro r hr
    rw [obsMatrixN_eq_transpose_ctrbMatrixN, obsMatrixN_eq_transpose_ctrbMatrixN]
    exact ker_transpose_eq_of_range_eq _ _ ((range_ctrbMatrixN_const Aᵀ Cᵀ).1 r hr)
  have hK := (range_ctrbMatrixN_const A B).1
  refine ⟨hO, hK, ?_, rank_hankel_mono_left _, rank_hankel_mono_right _⟩
  intro r s hr hs
  rw [(hankel_factor A B C r s).1, (hankel_factor A B C n n).1]
  exact rank_mul_eq_of_ker_eq_of_range_eq _ _ _ _ (hO r hr) (hK s hs)

/-- Helper (no book label, l16:pro:markov): `Ce^{At}B = ∑ₖ (tᵏ/k!) CAᵏB` as a `HasSum`. -/
theorem hasSum_mul_expm_mul {κ ι : Type*}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) ι ℝ) (C : Matrix κ (Fin n) ℝ) (t : ℝ) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (C * A ^ k * B)) (C * expm A t * B) := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix κ ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => C * M * B
        map_add' := fun M N => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
  have h1 : HasSum (fun k : ℕ => L ((k.factorial⁻¹ : ℝ) • (t • A) ^ k)) (C * expm A t * B) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL L
  convert h1 using 1
  funext k
  change _ = C * ((k.factorial⁻¹ : ℝ) • (t • A) ^ k) * B
  rw [smul_pow, smul_smul, Matrix.mul_smul, Matrix.smul_mul, div_eq_inv_mul]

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
      (C * expm A t * B) := by
  have main : ∀ {l : ℕ} (A : Matrix (Fin l) (Fin l) ℝ) (B : Matrix (Fin l) (Fin m) ℝ)
      (C : Matrix (Fin p) (Fin l) ℝ),
      (∀ r s : ℕ, (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) l l).rank) ∧
      hankelRank (markov A B C) = (hankel (markov A B C) l l).rank := by
    intro l A B C
    obtain ⟨-, -, hst, hmr, hms⟩ := rank_stabilizes A B C
    have hb : ∀ r s : ℕ,
        (hankel (markov A B C) r s).rank ≤ (hankel (markov A B C) l l).rank := by
      intro r s
      calc (hankel (markov A B C) r s).rank
          ≤ (hankel (markov A B C) (max r l) s).rank := hmr _ _ _ (le_max_left _ _)
        _ ≤ (hankel (markov A B C) (max r l) (max s l)).rank := hms _ _ _ (le_max_left _ _)
        _ = _ := hst _ _ (le_max_right _ _) (le_max_right _ _)
    have hbdd : ∀ r : ℕ, BddAbove (Set.range fun s => (hankel (markov A B C) r s).rank) :=
      fun r => ⟨_, by rintro _ ⟨s, rfl⟩; exact hb r s⟩
    have hsup : ∀ r : ℕ, (⨆ s : ℕ, (hankel (markov A B C) r s).rank) ≤
        (hankel (markov A B C) l l).rank := fun r => ciSup_le (hb r)
    refine ⟨hb, le_antisymm (ciSup_le hsup) ?_⟩
    calc (hankel (markov A B C) l l).rank ≤ ⨆ s : ℕ, (hankel (markov A B C) l s).rank :=
          le_ciSup (hbdd l) l
      _ ≤ hankelRank (markov A B C) :=
          le_ciSup (f := fun r => ⨆ s : ℕ, (hankel (markov A B C) r s).rank)
            ⟨_, by rintro _ ⟨r, rfl⟩; exact hsup r⟩ l
  obtain ⟨hb, heq⟩ := main A B C
  refine ⟨fun r s => heq ▸ hb r s, ⟨n, n, heq.symm⟩, heq, ?_, ?_⟩
  · intro k A' B' C' hk
    have hf : markov A' B' C' = markov A B C := funext hk
    rw [← hf]
    exact (main A' B' C').2
  · intro t
    exact hasSum_mul_expm_mul A B C t

/-- `l16:def:minimal` A realization of `h` is minimal iff no realization of `h` has smaller
dimension (`IsMinimalRealization`, unfolded). -/
theorem minimal_spec (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (h : ℝ → Matrix (Fin p) (Fin m) ℝ) :
    IsMinimalRealization A B C h ↔
      IsRealization A B C h ∧
        ∀ (k : ℕ) (A' : Matrix (Fin k) (Fin k) ℝ) (B' : Matrix (Fin k) (Fin m) ℝ)
          (C' : Matrix (Fin p) (Fin k) ℝ), IsRealization A' B' C' h → n ≤ k := by
  exact Iff.rfl

/-- `l16:thm:hokalman` (part: the data used) `ℋ_{N,N}` and `ℋ^↑_{N,N}` use exactly the first `2N`
parameters `h₀, …, h_{2N-1}`: sequences that agree there have the same two matrices. -/
theorem hankel_uses_first (N : ℕ) (h h' : ℕ → Matrix (Fin p) (Fin m) ℝ)
    (hh : ∀ j : ℕ, j < 2 * N → h j = h' j) :
    hankel h N N = hankel h' N N ∧ hankelShift h N N = hankelShift h' N N := by
  constructor
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [hankel, of_apply]
    rw [hh _ (by omega)]
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [hankelShift, of_apply]
    rw [hh _ (by omega)]

/-- Helper (no book label, l16:lem:factor): a matrix of full column rank `n` has a left inverse. -/
theorem exists_left_inverse_of_rank_eq {ι : Type*} [Fintype ι] (O : Matrix ι (Fin n) ℝ) (hO :
    O.rank = n) :
    ∃ L : Matrix (Fin n) ι ℝ, L * O = 1 := by
  have hu : IsUnit (Oᵀ * O) :=
    (rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_transpose_mul_self, hO])
  exact ⟨(Oᵀ * O)⁻¹ * Oᵀ, by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]⟩

/-- Helper (no book label, l16:lem:factor): a matrix of full row rank `n` has a right inverse. -/
theorem exists_right_inverse_of_rank_eq {κ : Type*} [Fintype κ] (K : Matrix (Fin n) κ ℝ) (hK :
    K.rank = n) :
    ∃ R : Matrix κ (Fin n) ℝ, K * R = 1 := by
  have hu : IsUnit (K * Kᵀ) :=
    (rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_self_mul_transpose, hK])
  exact ⟨Kᵀ * (K * Kᵀ)⁻¹, by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]⟩

/-- Helper (no book label, l16:lem:factor): `fullRank_factorization` for any finite row/column
index types. -/
theorem fullRank_factorization_of_fintype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (O O' : Matrix ι (Fin n) ℝ) (K K' : Matrix (Fin n) κ ℝ)
    (hO : O.rank = n) (hO' : O'.rank = n) (hK : K.rank = n) (hK' : K'.rank = n)
    (hf : O * K = O' * K') :
    (∃! T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ O' = O * T ∧ K' = T⁻¹ * K) ∧
    ∀ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det → O' = O * T → K' = T⁻¹ * K →
      (∀ R : Matrix κ (Fin n) ℝ, K' * R = 1 → T = K * R) ∧
      (∀ L : Matrix (Fin n) ι ℝ, L * O' = 1 → T⁻¹ = L * O) := by
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank_eq O hO
  obtain ⟨L', hL'⟩ := exists_left_inverse_of_rank_eq O' hO'
  obtain ⟨R, hR⟩ := exists_right_inverse_of_rank_eq K hK
  obtain ⟨R', hR'⟩ := exists_right_inverse_of_rank_eq K' hK'
  have hO'eq : O' = O * (K * R') := by
    rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, hR', Matrix.mul_one]
  have hK'eq : K' = L' * O * K := by
    rw [Matrix.mul_assoc, hf, ← Matrix.mul_assoc, hL', Matrix.one_mul]
  have hTU : K * R' * (L' * O) = 1 := by
    calc K * R' * (L' * O) = (L * O) * (K * R' * (L' * O)) * (K * R) := by
          rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
      _ = L * (O * (K * R') * (L' * O * K)) * R := by simp only [Matrix.mul_assoc]
      _ = L * (O * K) * R := by rw [← hO'eq, ← hK'eq, hf]
      _ = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one, hL]
  have hTdet : IsUnit (K * R').det := Matrix.isUnit_det_of_right_inverse hTU
  have hTinv : (K * R')⁻¹ = L' * O := Matrix.inv_eq_right_inv hTU
  refine ⟨⟨K * R', ⟨hTdet, hO'eq, by rw [hTinv]; exact hK'eq⟩, ?_⟩, ?_⟩
  · rintro T₁ ⟨-, h1, -⟩
    rw [show T₁ = L * O' by rw [h1, ← Matrix.mul_assoc, hL, Matrix.one_mul], hO'eq,
      ← Matrix.mul_assoc, hL, Matrix.one_mul]
  · intro T hT hOT hKT
    refine ⟨fun R₁ hR₁ => ?_, fun L₁ hL₁ => ?_⟩
    · have : K = T * K' := by
        rw [hKT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
      rw [this, Matrix.mul_assoc, hR₁, Matrix.mul_one]
    · have : O = O' * T⁻¹ := by
        rw [hOT, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
      rw [this, ← Matrix.mul_assoc, hL₁, Matrix.one_mul]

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
      (∀ L : Matrix (Fin n) (Fin q) ℝ, L * O' = 1 → T⁻¹ = L * O) := by
  -- `rank ℋ = n` follows from the other hypotheses; it is not needed.
  have _ := hH
  exact fullRank_factorization_of_fintype O O' K K' hO hO' hK hK' (hf ▸ hf')

/-- Helper (no book label, l16:thm:hankelrank): `rank (𝒪𝒞) + dim (ℛ(𝒞) ∩ 𝓝(𝒪)) = dim ℛ(𝒞)`. -/
theorem rank_mul_add_finrank_range_inf_ker {ι κ : Type*} [Fintype κ]
    (O : Matrix ι (Fin n) ℝ) (K : Matrix (Fin n) κ ℝ) :
    (O * K).rank + Module.finrank ℝ (LinearMap.range K.mulVecLin ⊓ LinearMap.ker O.mulVecLin :
      Submodule ℝ (Fin n → ℝ)) = Module.finrank ℝ (LinearMap.range K.mulVecLin) := by
  set S := LinearMap.range K.mulVecLin
  have h1 : (O * K).rank = Module.finrank ℝ (LinearMap.range (O.mulVecLin.domRestrict S)) := by
    rw [Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, LinearMap.range_domRestrict]
  have h2 : Module.finrank ℝ (S ⊓ LinearMap.ker O.mulVecLin : Submodule ℝ (Fin n → ℝ)) =
      Module.finrank ℝ (LinearMap.ker (O.mulVecLin.domRestrict S)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rw [h1, h2, LinearMap.finrank_range_add_finrank_ker]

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
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T) := by
  have hfac : hankel (markov A B C) n n = obsMatrix A C * ctrbMatrix A B :=
    (hankel_factor A B C n n).1
  have e := rank_mul_add_finrank_range_inf_ker (obsMatrix A C) (ctrbMatrix A B)
  change _ + Module.finrank ℝ (reachSub A B ⊓ unobsSub A C : Submodule ℝ (Fin n → ℝ)) =
    Module.finrank ℝ (reachSub A B) at e
  have hrK : (ctrbMatrix A B).rank = Module.finrank ℝ (reachSub A B) := rfl
  obtain ⟨d1, d0, d3, d2⟩ := kalman_dims A B C
  beta_reduce at d1 d0 d3 d2
  have hKle : (ctrbMatrix A B).rank ≤ n := by
    simpa using Matrix.rank_le_card_height (ctrbMatrix A B)
  have hOle : (obsMatrix A C).rank ≤ n := by
    simpa using Matrix.rank_le_card_width (obsMatrix A C)
  have h2 : (obsMatrix A C * ctrbMatrix A B).rank = Module.finrank ℝ (kalZ A B C 0) := by
    omega
  refine ⟨by rw [hfac], h2, ?_⟩
  rw [(hankelRank_spec A B C).2.2.1, hfac, h2]
  have hc : (∀ T : ℝ, 0 < T → ControllableOn A B T) ↔ (ctrbMatrix A B).rank = n :=
    ⟨fun h => (controllableOn_iff_rank_ctrb A B one_pos).1 (h 1 one_pos),
      fun h T hT => (controllableOn_iff_rank_ctrb A B hT).2 h⟩
  rw [hc, (kalman_rank_obs A C).2.2]
  omega

/-- Helper (no book label, l16:thm:minimal): every `(A, B, C)` has a Kalman basis (bases of `Z₁,
…, Z₄` in order). -/
theorem exists_isKalmanBasis (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) : ∃ P, IsKalmanBasis A B C P := by
  classical
  obtain ⟨-, -, -, -, hint⟩ := kalman_subspaces A B C
  obtain ⟨-, -, hsum⟩ := finrank_kalZ A B C
  obtain ⟨k0, k1, k2, k3⟩ := kalIdx_eq_idxSet A B C
  let d : Fin 4 → ℕ := fun r => Module.finrank ℝ (kalZ A B C r)
  have hs : d 0 + d 1 + d 2 + d 3 = n := hsum
  let bas : (r : Fin 4) → Module.Basis (Fin (d r)) ℝ (kalZ A B C r) :=
    fun r => Module.finBasis ℝ _
  let cb := hint.collectedBasis bas
  let off : Fin 4 → ℕ := ![0, d 0, d 0 + d 1, d 0 + d 1 + d 2]
  let e : Fin n → (Σ r : Fin 4, Fin (d r)) := fun j =>
    if h0 : (j : ℕ) < d 0 then ⟨0, ⟨j, h0⟩⟩
    else if h1 : (j : ℕ) < d 0 + d 1 then ⟨1, ⟨j - d 0, by omega⟩⟩
    else if h2 : (j : ℕ) < d 0 + d 1 + d 2 then ⟨2, ⟨j - (d 0 + d 1), by omega⟩⟩
    else ⟨3, ⟨j - (d 0 + d 1 + d 2), by have := j.2; omega⟩⟩
  have hcase : ∀ j : Fin n, off (e j).1 + ((e j).2 : ℕ) = j ∧
      ((j : ℕ) < d 0 → (e j).1 = 0) ∧
      (d 0 ≤ (j : ℕ) → (j : ℕ) < d 0 + d 1 → (e j).1 = 1) ∧
      (d 0 + d 1 ≤ (j : ℕ) → (j : ℕ) < d 0 + d 1 + d 2 → (e j).1 = 2) ∧
      (d 0 + d 1 + d 2 ≤ (j : ℕ) → (e j).1 = 3) := by
    intro j
    by_cases h0 : (j : ℕ) < d 0
    · have hej : e j = ⟨0, ⟨j, h0⟩⟩ := dite_eq_left h0
      rw [hej]
      refine ⟨by simp [off], fun _ => rfl, fun h _ => by omega, fun h _ => by omega,
        fun h => by omega⟩
    by_cases h1 : (j : ℕ) < d 0 + d 1
    · have hej : e j = ⟨1, ⟨j - d 0, by omega⟩⟩ := by simp only [e, dite_eq_right h0, dite_eq_left
        h1]
      rw [hej]
      refine ⟨by simp [off]; omega, fun h => by omega, fun _ _ => rfl, fun h _ => by omega,
        fun h => by omega⟩
    by_cases h2 : (j : ℕ) < d 0 + d 1 + d 2
    · have hej : e j = ⟨2, ⟨j - (d 0 + d 1), by omega⟩⟩ := by
        simp only [e, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
      rw [hej]
      refine ⟨by simp [off]; omega, fun h => by omega, fun _ h => by omega, fun _ _ => rfl,
        fun h => by omega⟩
    · have hej : e j = ⟨3, ⟨j - (d 0 + d 1 + d 2), by have := j.2; omega⟩⟩ := by
        simp only [e, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
      rw [hej]
      refine ⟨by simp [off]; omega, fun h => by omega, fun _ h => by omega, fun _ h => by omega,
        fun _ => rfl⟩
  have hv : ∀ j : Fin n, off (e j).1 + ((e j).2 : ℕ) = j := fun j => (hcase j).1
  have he : Function.Injective e := by
    intro j j' h
    have := hv j
    rw [h, hv j'] at this
    exact Fin.ext this.symm
  have hblk : ∀ r : Fin 4, ∀ j ∈ kalIdx A B C r, (e j).1 = r := by
    intro r j hj
    fin_cases r
    · change j ∈ kalIdx A B C 0 at hj
      rw [k0, mem_idxSet] at hj
      replace hj : 0 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 := hj
      exact (hcase j).2.1 (by omega)
    · change j ∈ kalIdx A B C 1 at hj
      rw [k1, mem_idxSet] at hj
      replace hj : d 0 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 + d 1 := hj
      exact (hcase j).2.2.1 (by omega) (by omega)
    · change j ∈ kalIdx A B C 2 at hj
      rw [k2, mem_idxSet] at hj
      replace hj : d 0 + d 1 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 + d 1 + d 2 := hj
      exact (hcase j).2.2.2.1 (by omega) (by omega)
    · change j ∈ kalIdx A B C 3 at hj
      rw [k3, mem_idxSet] at hj
      replace hj : d 0 + d 1 + d 2 ≤ (j : ℕ) ∧ (j : ℕ) < d 0 + d 1 + d 2 + d 3 := hj
      exact (hcase j).2.2.2.2 (by omega)
  refine ⟨Matrix.of fun i j => cb (e j) i, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
    exact cb.linearIndependent.comp e he
  · intro r j hj
    have hm := hint.collectedBasis_mem bas (e j)
    rw [hblk r j hj] at hm
    exact hm

/-- Helper (no book label, l16:pro:markov): two realizations of the same `h` have the same Markov
parameters. -/
theorem markov_eq_of_isRealization {k : ℕ} {h : ℝ → Matrix (Fin p) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    {A' : Matrix (Fin k) (Fin k) ℝ} {B' : Matrix (Fin k) (Fin m) ℝ}
    {C' : Matrix (Fin p) (Fin k) ℝ} (hr : IsRealization A B C h)
    (hr' : IsRealization A' B' C' h) : ∀ j, markov A' B' C' j = markov A B C j := fun j =>
  ((markov_determines A B C A' B' C').1
    (fun t ht => by rw [← hr t ht, ← hr' t ht]) j).symm

/-- Helper (no book label, l16:thm:minimal): `ρ(h)` is at most the dimension of any realization
with the same Markov parameters. -/
theorem hankelRank_markov_le_of_markov_eq {k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n)
    (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (A' : Matrix (Fin k) (Fin k) ℝ)
    (B' : Matrix (Fin k) (Fin m) ℝ) (C' : Matrix (Fin p) (Fin k) ℝ)
    (heq : ∀ j, markov A' B' C' j = markov A B C j) : hankelRank (markov A B C) ≤ k := by
  rw [(hankelRank_spec A B C).2.2.2.1 k A' B' C' heq,
    show markov A B C = markov A' B' C' from funext fun j => (heq j).symm]
  exact (hankel_factor A' B' C' k k).2.2

/-- `l16:thm:minimal` (part: ii) A realization of `h` is minimal iff it is controllable and
observable. -/
theorem minimal_iff (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) :
    IsMinimalRealization A B C h ↔
      (∀ T : ℝ, 0 < T → ControllableOn A B T) ∧ ∀ T : ℝ, 0 < T → ObservableOn A C T := by
  obtain ⟨h1, h2, h3⟩ := hankelRank_kalman A B C
  constructor
  · intro hmin
    obtain ⟨P, hP⟩ := exists_isKalmanBasis A B C
    obtain ⟨hio, -, -⟩ := io_map A B C P hP
    have hr1 : IsRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
        (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h :=
      fun t ht => by rw [hr t ht]; exact hio t ht
    have hle := hmin.2 _ _ _ _ hr1
    have hcard := (kalIdx_partition A B C).1 0
    have hOK : (obsMatrix A C * ctrbMatrix A B).rank ≤ n := by
      have := (Matrix.rank_mul_le_left (obsMatrix A C) (ctrbMatrix A B)).trans
        (Matrix.rank_le_card_width (obsMatrix A C))
      simpa using this
    rw [← h3, (hankelRank_spec A B C).2.2.1, h1, h2]
    omega
  · intro hco
    refine ⟨hr, fun k A' B' C' hr' => ?_⟩
    rw [← h3.2 hco]
    exact hankelRank_markov_le_of_markov_eq A B C A' B' C' (markov_eq_of_isRealization hr hr')

/-- `l16:thm:minimal` (part: i) Let `h` have a realization `(A₀, B₀, C₀)`, and let
`ρ(h) = hankelRank (markov A₀ B₀ C₀)`. Every minimal realization of `h` has dimension `ρ(h)`.
DECISION: `ρ(h)` is computed from the given realization (by l16:pro:markov every realization of
`h` has the same Markov parameters). -/
theorem minimal_dim (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {n₀ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℝ) (B₀ : Matrix (Fin n₀) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin n₀) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hmin : IsMinimalRealization A B C h) :
    n = hankelRank (markov A₀ B₀ C₀) := by
  have hco := (minimal_iff h A B C hmin.1).1 hmin
  rw [← show markov A B C = markov A₀ B₀ C₀ from funext (markov_eq_of_isRealization h₀ hmin.1),
    (hankelRank_kalman A B C).2.2.2 hco]

/-- `l16:thm:minimal` (part: iii) The controllable and observable part `(A₁₁, B₁, C₁)` of any
realization of `h`, in any Kalman basis (l15:thm:kalman), is a minimal realization of `h`. -/
theorem minimal_kalman (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (hr : IsRealization A B C h) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsKalmanBasis A B C P) :
    IsMinimalRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
      (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h := by
  obtain ⟨hio, -, -⟩ := io_map A B C P hP
  have hr1 : IsRealization (blk (kalIdx A B C 0) (kalIdx A B C 0) (P⁻¹ * A * P))
      (rowsOf (kalIdx A B C 0) (P⁻¹ * B)) (colsOf (kalIdx A B C 0) (C * P)) h :=
    fun t ht => by rw [hr t ht]; exact hio t ht
  obtain ⟨-, hc, -, ho⟩ := kalman_pairs A B C P hP
  exact (minimal_iff h _ _ _ hr1).2 ⟨hc, ho⟩

/-- Helper (no book label, l16:thm:unique): `𝒪^♯(𝒪X𝒞)𝒞^♯ = X` for a left inverse of `𝒪` and a
right inverse of `𝒞`. -/
theorem mul_mul_mul_cancel_of_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] {O : Matrix ι (Fin n)
    ℝ}
    {K : Matrix (Fin n) κ ℝ} {L : Matrix (Fin n) ι ℝ} {R : Matrix κ (Fin n) ℝ}
    (hL : L * O = 1) (hR : K * R = 1) (X : Matrix (Fin n) (Fin n) ℝ) :
    L * (O * X * K) * R = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul, Matrix.mul_assoc, hR,
    Matrix.mul_one]

/-- Helper (no book label, l16:thm:unique): `T⁻¹(TXT⁻¹)T = X`. -/
theorem inv_mul_conj_mul_cancel {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    (X : Matrix (Fin n) (Fin n) ℝ) : T⁻¹ * (T * X * T⁻¹) * T = X := by
  rw [Matrix.mul_assoc T X, ← Matrix.mul_assoc T⁻¹ T, Matrix.nonsing_inv_mul _ hT,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.mul_one]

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
      C' = C * T' → T' = T := by
  intro O K O' K' T
  have hr := hmin.1
  have hr' := hmin'.1
  obtain ⟨hc, ho⟩ := (minimal_iff h A B C hr).1 hmin
  obtain ⟨hc', ho'⟩ := (minimal_iff h A' B' C' hr').1 hmin'
  have hK : K.rank = n := (controllableOn_iff_rank_ctrb A B one_pos).1 (hc 1 one_pos)
  have hK' : K'.rank = n := (controllableOn_iff_rank_ctrb A' B' one_pos).1 (hc' 1 one_pos)
  have hO : O.rank = n := (kalman_rank_obs A C).2.2.1 ho
  have hO' : O'.rank = n := (kalman_rank_obs A' C').2.2.1 ho'
  have hmk : markov A B C = markov A' B' C' := funext fun j => (markov_eq_of_isRealization hr hr'
      j).symm
  have hf : O * K = O' * K' := by
    have h1 := (hankel_factor A B C n n).1
    have h2 := (hankel_factor A' B' C' n n).1
    rw [hmk] at h1
    exact h1.symm.trans h2
  have hfs : O * A * K = O' * A' * K' := by
    have h1 := (hankel_factor A B C n n).2.1
    have h2 := (hankel_factor A' B' C' n n).2.1
    rw [hmk] at h1
    exact h1.symm.trans h2
  obtain ⟨⟨T₀, ⟨hT₀, hOT, hKT⟩, huniq⟩, hall⟩ := fullRank_factorization_of_fintype O O' K K' hO hO'
      hK hK' hf
  have hu' : IsUnit (K' * K'ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).1
    ((rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_self_mul_transpose, hK']))
  have hRi : K' * (K'ᵀ * (K' * K'ᵀ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu']
  have hu'' : IsUnit (O'ᵀ * O').det := (Matrix.isUnit_iff_isUnit_det _).1
    ((rank_eq_card_iff_isUnit _).1 (by rw [Matrix.rank_transpose_mul_self, hO']))
  have hLi : (O'ᵀ * O')⁻¹ * O'ᵀ * O' = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu'']
  have hTT : T₀ = T := by
    rw [(hall T₀ hT₀ hOT hKT).1 _ hRi, ← Matrix.mul_assoc]
  rw [hTT] at hT₀ hOT hKT huniq
  have hTinv : T⁻¹ = (O'ᵀ * O')⁻¹ * O'ᵀ * O := (hall T hT₀ hOT hKT).2 _ hLi
  obtain ⟨L₀, hL₀⟩ := exists_left_inverse_of_rank_eq O hO
  obtain ⟨R₀, hR₀⟩ := exists_right_inverse_of_rank_eq K hK
  have hkey : O * (T * A' * T⁻¹) * K = O * A * K := by
    calc O * (T * A' * T⁻¹) * K = (O * T) * A' * (T⁻¹ * K) := by simp only [Matrix.mul_assoc]
      _ = O' * A' * K' := by rw [← hOT, ← hKT]
      _ = O * A * K := hfs.symm
  have hA : T * A' * T⁻¹ = A := by
    rw [← mul_mul_mul_cancel_of_mul_eq_one hL₀ hR₀ (T * A' * T⁻¹), hkey,
        mul_mul_mul_cancel_of_mul_eq_one hL₀ hR₀ A]
  have hA' : A' = T⁻¹ * A * T := by rw [← hA, inv_mul_conj_mul_cancel hT₀]
  have hB' : B' = T⁻¹ * B := by
    ext i b
    have := congrFun (congrFun hKT i) (⟨0, Fin.pos i⟩, b)
    simpa [K, K', ctrbMatrix, Matrix.mul_apply, Matrix.one_apply] using this
  have hC' : C' = C * T := by
    ext a j
    have := congrFun (congrFun hOT (⟨0, Fin.pos j⟩, a)) j
    simpa [O, O', obsMatrix, Matrix.mul_apply, Matrix.one_apply] using this
  refine ⟨hT₀, hA', hB', hC', hTinv, hOT, hKT, fun T' hT' hA'' hB'' hC'' => ?_⟩
  apply huniq
  refine ⟨hT', ?_, ?_⟩
  · change obsMatrix A' C' = obsMatrix A C * T'
    rw [hA'', hC'']
    exact (obs_invariance A C T' hT').1
  · change ctrbMatrix A' B' = T'⁻¹ * ctrbMatrix A B
    rw [hA'', hB'']
    exact ctrbMatrix_similarity A B T' hT'

/-- Helper (no book label, l16:cor:invariants): two minimal realizations of common dimension are
similar. -/
theorem exists_similar_of_isMinimalRealization (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (A : Matrix (Fin
    n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (A' : Matrix (Fin n) (Fin n) ℝ) (B' : Matrix (Fin n) (Fin m) ℝ)
    (C' : Matrix (Fin p) (Fin n) ℝ) (hmin : IsMinimalRealization A B C h)
    (hmin' : IsMinimalRealization A' B' C' h) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧ A' = T⁻¹ * A * T :=
  ⟨_, (minimal_similar h A B C A' B' C' hmin hmin').1,
    (minimal_similar h A B C A' B' C' hmin hmin').2.1⟩

/-- Helper (no book label, l16:cor:invariants): `SS' = 1` gives `charpoly (S'MS) = charpoly M`. -/
theorem charpoly_conj_of_mul_eq_one {R : Type*} [CommRing R] {k : ℕ} (M S S' : Matrix (Fin k) (Fin
    k) R)
    (h : S * S' = 1) : (S' * M * S).charpoly = M.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, h, Matrix.mul_one]

/-- Helper (no book label, l16:cor:invariants): conjugation keeps the dimension of the nullspace. -/
theorem finrank_ker_conj_of_mul_eq_one {k : ℕ} (X S S' : Matrix (Fin k) (Fin k) ℂ) (h1 : S * S' = 1)
    (h2 : S' * S = 1) :
    Module.finrank ℂ (LinearMap.ker (S' * X * S).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker X.mulVecLin) := by
  have e1 := LinearMap.finrank_range_add_finrank_ker (S' * X * S).mulVecLin
  have e2 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  have hr : (S' * X * S).rank = X.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det S _ (Matrix.isUnit_det_of_right_inverse h1),
      Matrix.rank_mul_eq_right_of_isUnit_det S' _ (Matrix.isUnit_det_of_right_inverse h2)]
  have hr' : Module.finrank ℂ (LinearMap.range (S' * X * S).mulVecLin) =
      Module.finrank ℂ (LinearMap.range X.mulVecLin) := hr
  omega

/-- Helper (no book label, l16:cor:invariants): `(S'YS)ʲ = S'YʲS` when `SS' = S'S = 1`. -/
theorem conj_pow_of_two_sided_inverse {R : Type*} [CommRing R] {k : ℕ} (Y S S' : Matrix (Fin k) (Fin
    k) R)
    (h : S * S' = 1) (h2 : S' * S = 1) (j : ℕ) : (S' * Y * S) ^ j = S' * Y ^ j * S := by
  induction j with
  | zero => simp [h2]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc S' * Y ^ j * S * (S' * Y * S) = S' * Y ^ j * (S * S') * Y * S := by
          simp only [Matrix.mul_assoc]
      _ = S' * (Y ^ j * Y) * S := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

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
          (LinearMap.ker ((toℂ A' - μ • (1 : Matrix (Fin k') (Fin k') ℂ)) ^ j).mulVecLin) := by
  -- the Hankel rank `n` itself is not needed: both dimensions equal `ρ(h)` by `minimal_dim`
  have _ := hρ
  have hk := minimal_dim h A₀ B₀ C₀ h₀ A B C hmin
  have hk' := minimal_dim h A₀ B₀ C₀ h₀ A' B' C' hmin'
  have hkk : k = k' := hk.trans hk'.symm
  subst hkk
  obtain ⟨T, hT, rfl⟩ := exists_similar_of_isMinimalRealization h A B C A' B' C' hmin hmin'
  set S := toℂ T
  set S' := toℂ T⁻¹
  have h1 : S * S' = 1 := by
    rw [← toℂ_mul, Matrix.mul_nonsing_inv _ hT, toℂ_one']
  have h2 : S' * S = 1 := by
    rw [← toℂ_mul, Matrix.nonsing_inv_mul _ hT, toℂ_one']
  have hc : toℂ (T⁻¹ * A * T) = S' * toℂ A * S := by rw [toℂ_mul, toℂ_mul]
  have hsub : ∀ μ : ℂ, toℂ (T⁻¹ * A * T) - μ • (1 : Matrix (Fin k) (Fin k) ℂ) =
      S' * (toℂ A - μ • (1 : Matrix (Fin k) (Fin k) ℂ)) * S := by
    intro μ
    rw [hc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h2]
  have hcC : (toℂ (T⁻¹ * A * T)).charpoly = (toℂ A).charpoly := by
    rw [hc, charpoly_conj_of_mul_eq_one _ _ _ h1]
  refine ⟨(charpoly_conj_of_mul_eq_one A T T⁻¹ (Matrix.mul_nonsing_inv _ hT)).symm,
    (spectrum_toℂ_conj A T hT).symm, fun μ => by rw [hcC], fun μ => ?_, fun μ j => ?_⟩
  · rw [hsub, finrank_ker_conj_of_mul_eq_one _ _ _ h1 h2]
  · rw [hsub, conj_pow_of_two_sided_inverse _ _ _ h1 h2, finrank_ker_conj_of_mul_eq_one _ _ _ h1 h2]

/-- Helper (no book label, l16:cor:invariants): the square block of `M` on `{i | b i = a}` has the
characteristic polynomial of `blk s s M` for that index set `s`. -/
theorem charpoly_toSquareBlock_eq_blk {R α : Type*} [CommRing R] [DecidableEq α]
    (M : Matrix (Fin n) (Fin n) R) (b : Fin n → α) (a : α) (s : Finset (Fin n))
    (hs : ∀ i, i ∈ s ↔ b i = a) :
    (M.toSquareBlock b a).charpoly = (blk s s M).charpoly := by
  let σ : Fin s.card ≃ {i // b i = a} :=
    (s.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight hs)
  have hσ : ∀ x, ((σ x : {i // b i = a}) : Fin n) = s.orderEmbOfFin rfl x := fun x => by
    simp [σ, Finset.coe_orderIsoOfFin_apply]
  have : blk s s M = reindex σ.symm σ.symm (M.toSquareBlock b a) := by
    ext x y
    simp [blk, toSquareBlock_def, hσ]
  rw [this, charpoly_reindex]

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
      (blk (I 2) (I 2) Ahat).charpoly * (blk (I 3) (I 3) Ahat).charpoly := by
  classical
  intro I Ahat
  have hPu := hP.1
  have hmk := minimal_kalman h A B C hr P hP
  have h1 : (blk (I 0) (I 0) Ahat).charpoly = A'.charpoly :=
    (minimal_invariants h A B C hr rfl _ _ _ A' B' C' hmk hmin).1
  have hA : A.charpoly = Ahat.charpoly :=
    (charpoly_conj_of_mul_eq_one A P P⁻¹ (Matrix.mul_nonsing_inv _ hPu)).symm
  obtain ⟨-, -, -, z01, z03, z20, z21, z23, z30, z31, -⟩ := kalman_form A B C P hP
  obtain ⟨-, hcov, hdisj⟩ := kalIdx_partition A B C
  let rr : Fin n → Fin 4 := fun i =>
    if i ∈ I 0 then 0 else if i ∈ I 1 then 1 else if i ∈ I 2 then 2 else 3
  have hrr : ∀ i, i ∈ I (rr i) := by
    intro i
    obtain ⟨s, hs⟩ := hcov i
    simp only [rr]
    split_ifs with c0 c1 c2
    · exact c0
    · exact c1
    · exact c2
    · fin_cases s
      · exact absurd hs c0
      · exact absurd hs c1
      · exact absurd hs c2
      · exact hs
  have hmem : ∀ i s, i ∈ I s ↔ rr i = s := by
    intro i s
    constructor
    · intro hs
      by_contra hne
      exact hdisj (rr i) s hne i (hrr i) hs
    · rintro rfl; exact hrr i
  let σ : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  let b : Fin n → Fin 4 := fun i => σ (rr i)
  have hb : Ahat.BlockTriangular b := by
    intro i j hij
    have hi := hrr i
    have hj := hrr j
    simp only [b] at hij
    generalize rr i = ri at hi hij
    generalize rr j = rj at hj hij
    fin_cases ri <;> fin_cases rj <;> simp [σ] at hij
    · exact z01 i hi j hj
    · exact z20 i hi j hj
    · exact z21 i hi j hj
    · exact z23 i hi j hj
    · exact z30 i hi j hj
    · exact z31 i hi j hj
  have hblk : ∀ (a s : Fin 4), (∀ x : Fin 4, σ x = a ↔ x = s) →
      (Ahat.toSquareBlock b a).charpoly = (blk (I s) (I s) Ahat).charpoly := by
    intro a s hs
    exact charpoly_toSquareBlock_eq_blk Ahat b a (I s) (fun i => by
      rw [hmem i s]; exact (hs (rr i)).symm)
  rw [hA, hb.charpoly, Finset.prod_subset (Finset.subset_univ (Finset.image b Finset.univ))]
  · rw [Fin.prod_univ_four, hblk 0 1 (by decide), hblk 1 0 (by decide), hblk 2 3 (by decide),
      hblk 3 2 (by decide), h1]
    ring
  · intro a _ ha
    have : IsEmpty {i // b i = a} :=
      ⟨fun ⟨i, hi⟩ => ha (Finset.mem_image.mpr ⟨i, by simp, hi⟩)⟩
    exact Matrix.charpoly_isEmpty

/-- Helper (no book label, l16:thm:hokalman): `h` has a minimal realization of dimension `ρ(h)`. -/
theorem exists_isMinimalRealization_of_hankelRank (h : ℝ → Matrix (Fin p) (Fin m) ℝ) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hρ : hankelRank (markov A₀ B₀ C₀) = n) :
    ∃ (A₁ : Matrix (Fin n) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin m) ℝ)
      (C₁ : Matrix (Fin p) (Fin n) ℝ), IsMinimalRealization A₁ B₁ C₁ h := by
  obtain ⟨P, hP⟩ := exists_isKalmanBasis A₀ B₀ C₀
  obtain ⟨d, A₁, B₁, C₁, hm⟩ : ∃ (d : ℕ) (A₁ : Matrix (Fin d) (Fin d) ℝ)
      (B₁ : Matrix (Fin d) (Fin m) ℝ) (C₁ : Matrix (Fin p) (Fin d) ℝ),
      IsMinimalRealization A₁ B₁ C₁ h := ⟨_, _, _, _, minimal_kalman h A₀ B₀ C₀ h₀ P hP⟩
  have hd : d = n := (minimal_dim h A₀ B₀ C₀ h₀ A₁ B₁ C₁ hm).trans hρ
  subst hd
  exact ⟨A₁, B₁, C₁, hm⟩

/-- Helper (no book label, l16:thm:hokalman): a realization similar to a minimal one is minimal. -/
theorem isMinimalRealization_conj {h : ℝ → Matrix (Fin p) (Fin m) ℝ} {A₁ : Matrix (Fin n) (Fin n) ℝ}
    {B₁ : Matrix (Fin n) (Fin m) ℝ} {C₁ : Matrix (Fin p) (Fin n) ℝ}
    (hm : IsMinimalRealization A₁ B₁ C₁ h) {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    IsMinimalRealization (T⁻¹ * A₁ * T) (T⁻¹ * B₁) (C₁ * T) h := by
  have hmk : ∀ j : ℕ, C₁ * A₁ ^ j * B₁ = C₁ * T * (T⁻¹ * A₁ * T) ^ j * (T⁻¹ * B₁) := by
    intro j
    rw [inv_mul_mul_pow _ _ hT]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT]
  refine ⟨fun t ht => ?_, fun k A' B' C' hr' => hm.2 k A' B' C' hr'⟩
  rw [hm.1 t ht]
  exact (markov_determines A₁ B₁ C₁ _ _ _).2 hmk t ht

/-- Helper (no book label, l16:thm:hokalman): the Ho–Kalman triple is `(T⁻¹A₁T, T⁻¹B₁, C₁T)` for a
controllable and observable `(A₁, B₁, C₁)` with the same Markov parameters. -/
theorem ho_kalman_triple_eq_conj (N : ℕ) (hN : 0 < N) {k : ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (A₁ : Matrix (Fin n) (Fin n) ℝ)
    (B₁ : Matrix (Fin n) (Fin m) ℝ) (C₁ : Matrix (Fin p) (Fin n) ℝ)
    (hc : (ctrbMatrix A₁ B₁).rank = n) (ho : (obsMatrix A₁ C₁).rank = n)
    (heq : ∀ j, markov A₁ B₁ C₁ j = markov A₀ B₀ C₀ j) (hnN : n ≤ N)
    (O : Matrix (Fin N × Fin p) (Fin n) ℝ) (K : Matrix (Fin n) (Fin N × Fin m) ℝ)
    (hf : hankel (markov A₀ B₀ C₀) N N = O * K) (hO : O.rank = n) (hK : K.rank = n)
    (L : Matrix (Fin n) (Fin N × Fin p) ℝ) (hL : L * O = 1)
    (R : Matrix (Fin N × Fin m) (Fin n) ℝ) (hR : K * R = 1) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T.det ∧
      L * hankelShift (markov A₀ B₀ C₀) N N * R = T⁻¹ * A₁ * T ∧
      K.submatrix id (fun b : Fin m => ((⟨0, hN⟩ : Fin N), b)) = T⁻¹ * B₁ ∧
      O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id = C₁ * T := by
  have hmk : markov A₀ B₀ C₀ = markov A₁ B₁ C₁ := funext fun j => (heq j).symm
  obtain ⟨hf₁, hs₁, -⟩ := hankel_factor A₁ B₁ C₁ N N
  rw [← hmk] at hf₁ hs₁
  obtain ⟨hker, hran, -⟩ := rank_stabilizes A₁ B₁ C₁
  have hO₁ : (obsMatrixN A₁ C₁ N).rank = n := by
    have e1 := LinearMap.finrank_range_add_finrank_ker (obsMatrixN A₁ C₁ N).mulVecLin
    have e2 := LinearMap.finrank_range_add_finrank_ker (obsMatrixN A₁ C₁ n).mulVecLin
    rw [hker N hnN] at e1
    have : (obsMatrixN A₁ C₁ n).rank = n := ho
    change Module.finrank ℝ (LinearMap.range (obsMatrixN A₁ C₁ N).mulVecLin) = n
    change Module.finrank ℝ (LinearMap.range (obsMatrixN A₁ C₁ n).mulVecLin) = n at this
    omega
  have hK₁ : (ctrbMatrixN A₁ B₁ N).rank = n := by
    change Module.finrank ℝ (LinearMap.range (ctrbMatrixN A₁ B₁ N).mulVecLin) = n
    rw [hran N hnN]
    exact hc
  obtain ⟨⟨T, ⟨hT, hOT, hKT⟩, -⟩, -⟩ :=
    fullRank_factorization_of_fintype _ O _ K hO₁ hO hK₁ hK (hf₁.symm.trans hf)
  have eO : obsMatrixN A₁ C₁ N = O * T⁻¹ := by
    rw [hOT, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
  have eK : ctrbMatrixN A₁ B₁ N = T * K := by
    rw [hKT, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul]
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · rw [hs₁, eO, eK, show O * T⁻¹ * A₁ * (T * K) = O * (T⁻¹ * A₁ * T) * K by
      simp only [Matrix.mul_assoc], mul_mul_mul_cancel_of_mul_eq_one hL hR]
  · ext i b
    rw [hKT]
    simp [ctrbMatrixN, Matrix.mul_apply, Matrix.one_apply]
  · ext a j
    rw [hOT]
    simp [obsMatrixN, Matrix.mul_apply, Matrix.one_apply]

/-- Helper (no book label, l16:thm:hokalman): a minimal realization of dimension `n = rank
ℋ_{N,N}`, with full-rank Kalman matrices, the same Markov parameters, and `n ≤ N`. -/
theorem exists_isMinimalRealization_of_rank_hankel (h : ℝ → Matrix (Fin p) (Fin m) ℝ) (N : ℕ) {k :
    ℕ}
    (A₀ : Matrix (Fin k) (Fin k) ℝ) (B₀ : Matrix (Fin k) (Fin m) ℝ)
    (C₀ : Matrix (Fin p) (Fin k) ℝ) (hk : k ≤ N) (h₀ : IsRealization A₀ B₀ C₀ h)
    (hn : (hankel (markov A₀ B₀ C₀) N N).rank = n) :
    ∃ (A₁ : Matrix (Fin n) (Fin n) ℝ) (B₁ : Matrix (Fin n) (Fin m) ℝ)
      (C₁ : Matrix (Fin p) (Fin n) ℝ), IsMinimalRealization A₁ B₁ C₁ h ∧
      (ctrbMatrix A₁ B₁).rank = n ∧ (obsMatrix A₁ C₁).rank = n ∧
      (∀ j, markov A₁ B₁ C₁ j = markov A₀ B₀ C₀ j) ∧ n ≤ N := by
  have hρ : hankelRank (markov A₀ B₀ C₀) = n := by
    rw [(hankelRank_spec A₀ B₀ C₀).2.2.1,
      ← (rank_stabilizes A₀ B₀ C₀).2.2.1 N N hk hk, hn]
  obtain ⟨A₁, B₁, C₁, hm⟩ := exists_isMinimalRealization_of_hankelRank h A₀ B₀ C₀ h₀ hρ
  obtain ⟨hc, ho⟩ := (minimal_iff h _ _ _ hm.1).1 hm
  have hnk : n ≤ k := hm.2 k A₀ B₀ C₀ h₀
  exact ⟨A₁, B₁, C₁, hm, (controllableOn_iff_rank_ctrb A₁ B₁ one_pos).1 (hc 1 one_pos),
    (kalman_rank_obs A₁ C₁).2.2.1 ho, markov_eq_of_isRealization h₀ hm.1, by omega⟩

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
      (O.submatrix (fun a : Fin p => ((⟨0, hN⟩ : Fin N), a)) id) h := by
  obtain ⟨A₁, B₁, C₁, hm, hc, ho, heq, hnN⟩ := exists_isMinimalRealization_of_rank_hankel h N A₀ B₀
      C₀ hk h₀ hn
  obtain ⟨T, hT, hA, hB, hC⟩ :=
    ho_kalman_triple_eq_conj N hN A₀ B₀ C₀ A₁ B₁ C₁ hc ho heq hnN O K hf hO hK L hL R hR
  rw [hA, hB, hC]
  exact isMinimalRealization_conj hm hT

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
      C₂ = C * T := by
  dsimp only
  obtain ⟨A₁, B₁, C₁, -, hc, ho, heq, hnN⟩ := exists_isMinimalRealization_of_rank_hankel h N A₀ B₀
      C₀ hk h₀ hn
  obtain ⟨T₁, hT₁, hA, hB, hC⟩ :=
    ho_kalman_triple_eq_conj N hN A₀ B₀ C₀ A₁ B₁ C₁ hc ho heq hnN O K hf hO hK L hL R hR
  obtain ⟨T₂, hT₂, hA₂, hB₂, hC₂⟩ :=
    ho_kalman_triple_eq_conj N hN A₀ B₀ C₀ A₁ B₁ C₁ hc ho heq hnN O₂ K₂ hf₂ hO₂ hK₂ L₂ hL₂ R₂ hR₂
  have hSinv : (T₁⁻¹ * T₂)⁻¹ = T₂⁻¹ * T₁ := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hT₁]
  refine ⟨T₁⁻¹ * T₂, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact (Matrix.isUnit_nonsing_inv_det _ hT₁).mul hT₂
  · rw [hA, hA₂, hSinv]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT₁]
  · rw [hB, hB₂, hSinv]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT₁]
  · rw [hC, hC₂]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hT₁]

end LinearSystems

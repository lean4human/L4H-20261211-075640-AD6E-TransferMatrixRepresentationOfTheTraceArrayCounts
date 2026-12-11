import Mathlib

open Classical

/-- Source (note.tex, Section 1): trace-admissible `(n+1) × m` binary arrays. -/
def traceAdmissible (n m : ℕ) (A : Fin (n + 1) → Fin m → Bool) : Prop :=
  let e : ℕ → ℕ → ℕ := fun i j =>
    if h : i < n + 1 ∧ j < m then (A ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0
  let t : ℕ → ℕ → ℕ := fun i j => e i j + e (i + 1) (j + 1)
  (∀ i j : ℕ, i < n → j + 2 < m → t i j ≠ t i (j + 1)) ∧
  (∀ i j : ℕ, i + 1 < n → j + 1 < m → t i j ≠ t (i + 1) j)

/-- Number of admissible `(n+1) × m` binary arrays; `a^{(m)}_n` in the source. -/
noncomputable def traceCount (n m : ℕ) : ℕ :=
  Nat.card {A : Fin (n + 1) → Fin m → Bool // traceAdmissible n m A}

/-- Entry `r_j` of a binary row of length `m` as a natural number (0 out of range). -/
def rowVal {m : ℕ} (r : Fin m → Bool) (j : ℕ) : ℕ :=
  if h : j < m then (r ⟨j, h⟩).toNat else 0

/-- Source (Section 2): `τ_j(r,s) = r_j + s_{j+1}` for `0 ≤ j < m-1`. -/
def tau {m : ℕ} (p : (Fin m → Bool) × (Fin m → Bool)) (j : ℕ) : ℕ :=
  rowVal p.1 j + rowVal p.2 (j + 1)

/-- Source (Section 2): the state set `S_m = {(r,s) : τ_j ≠ τ_{j+1} for 0 ≤ j < m-2}`. -/
def inStates (m : ℕ) (p : (Fin m → Bool) × (Fin m → Bool)) : Prop :=
  ∀ j : ℕ, j + 2 < m → tau p j ≠ tau p (j + 1)

/-- The state type `S_m`. -/
abbrev States (m : ℕ) := {p : (Fin m → Bool) × (Fin m → Bool) // inStates m p}

/-- Source (Section 2): transfer matrix `T_m` on `S_m`; entry `((r,s),(s',t))` is `1`
exactly when `s' = s` and `τ_j(r,s) ≠ τ_j(s,t)` for every `0 ≤ j < m-1`
(the target `(s,t)` lies in `S_m` by construction of the index type). -/
noncomputable def transferMatrix (m : ℕ) : Matrix (States m) (States m) ℤ :=
  fun p q => if p.1.2 = q.1.1 ∧ ∀ j : ℕ, j + 1 < m → tau p.1 j ≠ tau q.1 j then 1 else 0

/-- Lemma 2 (stated for width 6; the source notes the same bijection gives every width
`m ≥ 2`): `a^{(m)}_n = 1ᵀ T_m^{n-1} 1` for every `n ≥ 1`. Here `1ᵀ M 1` is the sum of all
entries of `M`. -/
def wishpool_target_prop : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ, 1 ≤ n →
    (traceCount n m : ℤ) = ∑ p : States m, ∑ q : States m, (transferMatrix m ^ (n - 1)) p q

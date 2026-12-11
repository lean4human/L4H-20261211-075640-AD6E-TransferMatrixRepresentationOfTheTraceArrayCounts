import Target

private abbrev Admissible (n m : ℕ) :=
  {A : Fin (n + 1) → Fin m → Bool // traceAdmissible n m A}

private def traceAt {n m : ℕ} (A : Fin (n + 1) → Fin m → Bool) (i j : ℕ) : ℕ :=
  let e : ℕ → ℕ → ℕ := fun r c =>
    if h : r < n + 1 ∧ c < m then (A ⟨r, h.1⟩ ⟨c, h.2⟩).toNat else 0
  e i j + e (i + 1) (j + 1)

private abbrev Walks {ι : Type} (R : ι → ι → Prop) (l : ℕ) :=
  {f : Fin (l + 1) → ι // ∀ i : Fin l, R (f i.castSucc) (f i.succ)}

private abbrev WalksFrom {ι : Type} (R : ι → ι → Prop) (l : ℕ) (p : ι) :=
  {f : Walks R l // f.1 0 = p}

private def walkSucc {ι : Type} (R : ι → ι → Prop) (l : ℕ) (p : ι) :
    WalksFrom R (l + 1) p ≃ Σ q : {q // R p q}, WalksFrom R l q.1 where
  toFun f := ⟨⟨f.1.1 (0 : Fin (l + 1)).succ, by
    have h := f.1.2 (0 : Fin (l + 1))
    rw [Fin.castSucc_zero, f.2] at h
    exact h⟩, ⟨⟨Fin.tail f.1.1, fun i => f.1.2 i.succ⟩, rfl⟩⟩
  invFun f := ⟨⟨Fin.cons p f.2.1.1, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [f.2.2] using f.1.2
    · simpa using f.2.1.2 j⟩, by simp⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    change Fin.cons p (Fin.tail f.1.1) = f.1.1
    calc
      Fin.cons p (Fin.tail f.1.1) = Fin.cons (f.1.1 0) (Fin.tail f.1.1) :=
        congrArg (fun x => Fin.cons x (Fin.tail f.1.1)) f.2.symm
      _ = f.1.1 := Fin.cons_self_tail _
  right_inv f := by
    rcases f with ⟨⟨q, hq⟩, ⟨⟨f, hf⟩, h0⟩⟩
    change f 0 = q at h0
    subst q
    rfl

private def walkStart {ι : Type} (R : ι → ι → Prop) (l : ℕ) :
    Walks R l ≃ Σ p, WalksFrom R l p where
  toFun f := ⟨f.1 0, f, rfl⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨p, f, hf⟩
    subst p
    rfl

private theorem card_walk_zero {ι : Type} (R : ι → ι → Prop) (p : ι) :
    Nat.card (WalksFrom R 0 p) = 1 := by
  have : Nonempty (WalksFrom R 0 p) :=
    ⟨⟨⟨fun _ => p, fun i => Fin.elim0 i⟩, rfl⟩⟩
  have : Subsingleton (WalksFrom R 0 p) := ⟨fun f g => by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simpa [hi] using f.2.trans g.2.symm⟩
  exact Nat.card_unique

private theorem card_walkFrom {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → ι → Prop)
    [DecidableRel R] (T : Matrix ι ι ℤ) (hT : ∀ p q, T p q = if R p q then 1 else 0)
    (l : ℕ) (p : ι) :
    (Nat.card (WalksFrom R l p) : ℤ) = ∑ q, (T ^ l) p q := by
  classical
  induction l generalizing p with
  | zero =>
    rw [card_walk_zero, pow_zero, Nat.cast_one]
    simp [Matrix.one_apply]
  | succ l ih =>
    rw [Nat.card_congr (walkSucc R l p), Nat.card_sigma, Nat.cast_sum]
    simp_rw [ih]
    symm
    calc
      ∑ q, (T ^ (l + 1)) p q =
          ∑ x, if R p x then ∑ q, (T ^ l) x q else 0 := by
            simp_rw [pow_succ', Matrix.mul_apply]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.mul_sum, hT]
            split <;> simp
      _ = ∑ x : {x // R p x}, ∑ q, (T ^ l) x.1 q := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (fun x => by simp) _

private theorem card_walks {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → ι → Prop)
    [DecidableRel R] (T : Matrix ι ι ℤ) (hT : ∀ p q, T p q = if R p q then 1 else 0) (l : ℕ) :
    (Nat.card (Walks R l) : ℤ) = ∑ p, ∑ q, (T ^ l) p q := by
  rw [Nat.card_congr (walkStart R l), Nat.card_sigma, Nat.cast_sum]
  simp_rw [card_walkFrom R T hT l]

private def compatible {m : ℕ} (p q : States m) : Prop :=
  p.1.2 = q.1.1 ∧ ∀ j : ℕ, j + 1 < m → tau p.1 j ≠ tau q.1 j

private def adjacentRows {n m : ℕ} (A : Fin (n + 1) → Fin m → Bool)
    (i : Fin n) : (Fin m → Bool) × (Fin m → Bool) :=
  (A i.castSucc, A i.succ)

private theorem adjacent_trace {n m : ℕ} (A : Fin (n + 1) → Fin m → Bool)
    (i : Fin n) {j : ℕ} (hj : j + 1 < m) :
    tau (adjacentRows A i) j = traceAt A i j := by
  have hj₀ : j < m := by omega
  have hi : i.val < n + 1 := by have := i.isLt; omega
  have hi₁ : i.val + 1 < n + 1 := by have := i.isLt; omega
  simp [tau, adjacentRows, rowVal, traceAt, hi, hi₁, hj₀, hj]
  rfl

private def rowsToWalk {l m : ℕ} (A : Admissible (l + 1) m) :
    Walks (@compatible m) l :=
  ⟨fun i => ⟨adjacentRows A.1 i, by
    intro j hj
    rw [adjacent_trace _ _ (by omega), adjacent_trace _ _ (by omega)]
    exact A.2.1 i j i.isLt hj⟩, by
    intro i
    refine ⟨rfl, ?_⟩
    intro j hj
    change tau (adjacentRows A.1 i.castSucc) j ≠ tau (adjacentRows A.1 i.succ) j
    rw [adjacent_trace _ _ hj, adjacent_trace _ _ hj]
    exact A.2.2 i j (by have := i.isLt; omega) hj⟩

private def walkRows {l m : ℕ} (f : Walks (@compatible m) l) :
    Fin (l + 2) → Fin m → Bool :=
  Fin.cons (f.1 0).1.1 (fun i => (f.1 i).1.2)

private theorem recovered_pair {l m : ℕ} (f : Walks (@compatible m) l)
    (i : Fin (l + 1)) : adjacentRows (walkRows f) i = (f.1 i).1 := by
  apply Prod.ext
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact (f.2 j).1
  · rfl

private def walkToRows {l m : ℕ} (f : Walks (@compatible m) l) :
    Admissible (l + 1) m :=
  ⟨walkRows f, by
    constructor
    · intro i j hi hj
      change traceAt (walkRows f) i j ≠ traceAt (walkRows f) i (j + 1)
      let x : Fin (l + 1) := ⟨i, hi⟩
      change traceAt (walkRows f) x j ≠ traceAt (walkRows f) x (j + 1)
      rw [← adjacent_trace _ x (by omega), ← adjacent_trace _ x (by omega), recovered_pair]
      exact (f.1 x).2 j hj
    · intro i j hi hj
      change traceAt (walkRows f) i j ≠ traceAt (walkRows f) (i + 1) j
      let x : Fin l := ⟨i, by omega⟩
      change traceAt (walkRows f) x.castSucc j ≠ traceAt (walkRows f) x.succ j
      rw [← adjacent_trace _ x.castSucc hj, ← adjacent_trace _ x.succ hj,
        recovered_pair, recovered_pair]
      exact (f.2 x).2 j hj⟩

private def arrayWalkEquiv (l m : ℕ) : Admissible (l + 1) m ≃ Walks (@compatible m) l where
  toFun := rowsToWalk
  invFun := walkToRows
  left_inv A := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv f := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact recovered_pair f i

theorem wishpool_solution : wishpool_target_prop := by
  intro m _ n hn
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  classical
  change (Nat.card (Admissible (l + 1) m) : ℤ) =
    ∑ p, ∑ q, (transferMatrix m ^ (l + 1 - 1)) p q
  rw [Nat.add_sub_cancel, Nat.card_congr (arrayWalkEquiv l m)]
  apply card_walks compatible
  intro p q
  by_cases h : p.1.2 = q.1.1 ∧ ∀ j : ℕ, j + 1 < m → tau p.1 j ≠ tau q.1 j
  · simp [transferMatrix, compatible, h]
  · simp [transferMatrix, compatible, h]

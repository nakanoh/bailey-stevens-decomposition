module

public import BaileyStevens.Counting

/-!
The input table is an arbitrary natural-valued function. Row and column bounds are
imposed by the finite indices. No properties of a generator are assumed.
-/

@[expose] public section

namespace TightHamiltonDecomposition

abbrev Table := ℕ → ℕ → ℕ

def cycles (n m : ℕ) (t : Table) (j : Fin m) (i : Fin n) : Fin n :=
  ⟨t j.val i.val % n, Nat.mod_lt _ i.pos⟩

/-- Scan the first `r` values backwards. Bit `b` records a previous occurrence of `b`. -/
def distinct (f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | r + 1, seen =>
    let b := f r
    !seen.testBit b && distinct f r (seen ||| (1 <<< b))

/-- A successful scan avoids the initial set and has no collisions within the scan. -/
theorem distinct_spec {f : ℕ → ℕ} {r seen : ℕ} (h : distinct f r seen = true) :
    (∀ i < r, seen.testBit (f i) = false) ∧
    (∀ i < r, ∀ j < r, f i = f j → i = j) := by
  induction r generalizing seen with
  | zero => simp
  | succ r ih =>
    rw [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hbits, hinj⟩ := ih h.2
    have fresh (i : ℕ) (hi : i < r) :
        seen.testBit (f i) = false ∧ f r ≠ f i := by
      simpa only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_false_iff, decide_eq_false_iff_not] using hbits i hi
    constructor
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (fresh _ hlt).1
      · exact h.1
    · intro i hi j hj eq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinj _ hi _ hj eq
      · exact ((fresh _ hi).2 eq.symm).elim
      · exact ((fresh _ hj).2 eq).elim
      · rfl

def rowsOK (n : ℕ) (t : Table) : ℕ → Bool
  | 0 => true
  | m + 1 => distinct (fun i ↦ t m i % n) n 0 && rowsOK n t m

theorem rowsOK_spec {n m : ℕ} {t : Table} (h : rowsOK n t m = true) :
    ∀ j, Function.Bijective (cycles n m t j) := by
  have hall : ∀ j < m, distinct (fun i ↦ t j i % n) n 0 = true := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [rowsOK, Bool.and_eq_true] at h
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih h.2 j hj
      · exact h.1
  intro j
  apply Finite.injective_iff_bijective.mp
  intro a b eq
  exact Fin.ext ((distinct_spec (hall j.val j.isLt)).2 _ a.isLt _ b.isLt
    (congrArg Fin.val eq))

/-- The support of this number is the set of vertices in the specified window. -/
def mask (n : ℕ) (row : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mask n row i k ||| (1 <<< (row ((i + k) % n) % n))

theorem mask_bit (n : ℕ) (row : ℕ → ℕ) (i k b : ℕ) :
    (mask n row i k).testBit b = true ↔ ∃ a < k, row ((i + a) % n) % n = b := by
  induction k with
  | zero => simp [mask]
  | succ k ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨a, ha, he⟩ | he)
      · exact ⟨a, Nat.lt_succ_of_lt ha, he⟩
      · exact ⟨k, Nat.lt_succ_self _, he⟩
    · rintro ⟨a, ha, he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
      · exact Or.inl ⟨a, ha, he⟩
      · exact Or.inr he

theorem mask_spec {n m : ℕ} (t : Table) (j : Fin m) (i : Fin n) (k b : ℕ) :
    (mask n (t j.val) i.val k).testBit b = true ↔
      ∃ v ∈ tightEdge k (cycles n m t j) i, v.val = b := by
  rw [mask_bit]
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩, he⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a, Finset.mem_range.mp ha, rfl⟩

def windowCode (n k : ℕ) (t : Table) (z : ℕ) : ℕ :=
  mask n (t (z / n)) (z % n) k

/-- Linearize a cycle and its starting position, putting starts next to each other. -/
def index {n m : ℕ} (p : Fin m × Fin n) := p.2.val + p.1.val * n

theorem index_lt {n m : ℕ} (p : Fin m × Fin n) : index p < m * n := by
  have h := Nat.mul_le_mul_right n p.1.isLt
  rw [Nat.succ_mul] at h
  unfold index
  omega

theorem index_spec {n m : ℕ} (p : Fin m × Fin n) :
    index p / n = p.1.val ∧ index p % n = p.2.val := by
  unfold index
  rw [Nat.add_mul_div_right _ _ p.2.pos, Nat.div_eq_of_lt p.2.isLt,
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl, rfl⟩

theorem code_spec {n m : ℕ} (k : ℕ) (t : Table) (p : Fin m × Fin n) (b : ℕ) :
    (windowCode n k t (index p)).testBit b = true ↔
      ∃ v ∈ tightEdge k (cycles n m t p.1) p.2, v.val = b := by
  rw [windowCode, (index_spec p).1, (index_spec p).2]
  exact mask_spec ..

def check (n m k : ℕ) (t : Table) : Bool :=
  rowsOK n t m && distinct (windowCode n k t) (m * n) 0

/-- Kernel-checked reflection from the two bit scans to the upstream predicate. -/
theorem check_sound {n m k : ℕ} {t : Table} (hk : k ≤ n) (hm : m * n = n.choose k)
    (h : check n m k t = true) : IsTightHamiltonDecomposition k (cycles n m t) := by
  rw [check, Bool.and_eq_true] at h
  apply of_injective hk (rowsOK_spec h.1) _ hm
  intro p q he
  change tightEdge k (cycles n m t p.1) p.2 = tightEdge k (cycles n m t q.1) q.2 at he
  have hi : index p = index q := by
    apply (distinct_spec h.2).2 _ (index_lt p) _ (index_lt q)
    apply Nat.eq_of_testBit_eq
    intro b
    apply Bool.eq_iff_iff.mpr
    rw [code_spec, code_spec, he]
  apply Prod.ext
  · exact Fin.ext (by rw [← (index_spec p).1, ← (index_spec q).1, hi])
  · exact Fin.ext (by rw [← (index_spec p).2, ← (index_spec q).2, hi])

end TightHamiltonDecomposition

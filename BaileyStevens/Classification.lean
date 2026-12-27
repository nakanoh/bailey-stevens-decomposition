module

public import BaileyStevens.Instances
public import BaileyStevens.Complement

/-! A decision for each admissible parameter range up to twelve vertices,
plus the two requested thirteen-vertex instances. -/

@[expose] public section

namespace TightHamiltonDecomposition

/-- The existential proposition on the left of the original conjecture. -/
abbrev Decomposable (n k : ℕ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin n → Fin n), IsTightHamiltonDecomposition k c

theorem necessary {n k : ℕ} (hk : k ≤ n) (h : Decomposable n k) : n ∣ n.choose k := by
  obtain ⟨m, c, hc⟩ := h
  exact ⟨m, (cycle_count hk hc).symm.trans (Nat.mul_comm m n)⟩

theorem impossible {n k : ℕ} (hk : k ≤ n) (hd : ¬ n ∣ n.choose k) :
    ¬ Decomposable n k :=
  fun h ↦ hd (necessary hk h)

theorem exists_5_2 : Decomposable 5 2 :=
  ⟨2, _, decomposition_5_2⟩

theorem exists_5_3 : Decomposable 5 3 :=
  ⟨2, _, complement (k := 2) (by decide) decomposition_5_2⟩

theorem impossible_6_2 : ¬ Decomposable 6 2 :=
  impossible (by decide) (by decide +kernel)

theorem impossible_6_3 : ¬ Decomposable 6 3 :=
  impossible (by decide) (by decide +kernel)

theorem impossible_6_4 : ¬ Decomposable 6 4 :=
  impossible (by decide) (by decide +kernel)

theorem exists_7_2 : Decomposable 7 2 :=
  ⟨3, _, decomposition_7_2⟩

theorem exists_7_3 : Decomposable 7 3 :=
  ⟨5, _, decomposition_7_3⟩

theorem exists_7_4 : Decomposable 7 4 :=
  ⟨5, _, complement (k := 3) (by decide) decomposition_7_3⟩

theorem exists_7_5 : Decomposable 7 5 :=
  ⟨3, _, complement (k := 2) (by decide) decomposition_7_2⟩

theorem impossible_8_2 : ¬ Decomposable 8 2 :=
  impossible (by decide) (by decide +kernel)

theorem exists_8_3 : Decomposable 8 3 :=
  ⟨7, _, decomposition_8_3⟩

theorem impossible_8_4 : ¬ Decomposable 8 4 :=
  impossible (by decide) (by decide +kernel)

theorem exists_8_5 : Decomposable 8 5 :=
  ⟨7, _, complement (k := 3) (by decide) decomposition_8_3⟩

theorem impossible_8_6 : ¬ Decomposable 8 6 :=
  impossible (by decide) (by decide +kernel)

theorem exists_9_2 : Decomposable 9 2 :=
  ⟨4, _, decomposition_9_2⟩

theorem impossible_9_3 : ¬ Decomposable 9 3 :=
  impossible (by decide) (by decide +kernel)

theorem exists_9_4 : Decomposable 9 4 :=
  ⟨14, _, decomposition_9_4⟩

theorem exists_9_5 : Decomposable 9 5 :=
  ⟨14, _, complement (k := 4) (by decide) decomposition_9_4⟩

theorem impossible_9_6 : ¬ Decomposable 9 6 :=
  impossible (by decide) (by decide +kernel)

theorem exists_9_7 : Decomposable 9 7 :=
  ⟨4, _, complement (k := 2) (by decide) decomposition_9_2⟩

theorem impossible_10_2 : ¬ Decomposable 10 2 :=
  impossible (by decide) (by decide +kernel)

theorem exists_10_3 : Decomposable 10 3 :=
  ⟨12, _, decomposition_10_3⟩

theorem exists_10_4 : Decomposable 10 4 :=
  ⟨21, _, decomposition_10_4⟩

theorem impossible_10_5 : ¬ Decomposable 10 5 :=
  impossible (by decide) (by decide +kernel)

theorem exists_10_6 : Decomposable 10 6 :=
  ⟨21, _, complement (k := 4) (by decide) decomposition_10_4⟩

theorem exists_10_7 : Decomposable 10 7 :=
  ⟨12, _, complement (k := 3) (by decide) decomposition_10_3⟩

theorem impossible_10_8 : ¬ Decomposable 10 8 :=
  impossible (by decide) (by decide +kernel)

theorem exists_11_2 : Decomposable 11 2 :=
  ⟨5, _, decomposition_11_2⟩

theorem exists_11_3 : Decomposable 11 3 :=
  ⟨15, _, decomposition_11_3⟩

theorem exists_11_4 : Decomposable 11 4 :=
  ⟨30, _, decomposition_11_4⟩

theorem exists_11_5 : Decomposable 11 5 :=
  ⟨42, _, decomposition_11_5⟩

theorem exists_11_6 : Decomposable 11 6 :=
  ⟨42, _, complement (k := 5) (by decide) decomposition_11_5⟩

theorem exists_11_7 : Decomposable 11 7 :=
  ⟨30, _, complement (k := 4) (by decide) decomposition_11_4⟩

theorem exists_11_8 : Decomposable 11 8 :=
  ⟨15, _, complement (k := 3) (by decide) decomposition_11_3⟩

theorem exists_11_9 : Decomposable 11 9 :=
  ⟨5, _, complement (k := 2) (by decide) decomposition_11_2⟩

theorem impossible_12_2 : ¬ Decomposable 12 2 :=
  impossible (by decide) (by decide +kernel)

theorem impossible_12_3 : ¬ Decomposable 12 3 :=
  impossible (by decide) (by decide +kernel)

theorem impossible_12_4 : ¬ Decomposable 12 4 :=
  impossible (by decide) (by decide +kernel)

theorem exists_12_5 : Decomposable 12 5 :=
  ⟨66, _, decomposition_12_5⟩

theorem exists_12_6 : Decomposable 12 6 :=
  ⟨77, _, decomposition_12_6⟩

theorem exists_12_7 : Decomposable 12 7 :=
  ⟨66, _, complement (k := 5) (by decide) decomposition_12_5⟩

theorem impossible_12_8 : ¬ Decomposable 12 8 :=
  impossible (by decide) (by decide +kernel)

theorem impossible_12_9 : ¬ Decomposable 12 9 :=
  impossible (by decide) (by decide +kernel)

theorem impossible_12_10 : ¬ Decomposable 12 10 :=
  impossible (by decide) (by decide +kernel)

theorem exists_13_3 : Decomposable 13 3 :=
  ⟨22, _, decomposition_13_3⟩

theorem exists_13_4 : Decomposable 13 4 :=
  ⟨55, _, decomposition_13_4⟩

/-- Exactly the upstream equivalence, restricted to the 44 pairs with 5 ≤ n ≤ 12.
The forward implication has no small-order restriction in `necessary`. -/
theorem bailey_stevens_5_12 (n k : ℕ) (hn : 5 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) (hu : n ≤ 12) :
    (∃ (m : ℕ) (c : Fin m → Fin n → Fin n), IsTightHamiltonDecomposition k c) ↔
      n ∣ n.choose k := by
  refine ⟨necessary (by omega), fun hd ↦ ?_⟩
  have hn' : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hs : k = 2 ∨ k = 3 := by omega
    rcases hs with rfl | rfl
    · exact exists_5_2
    · exact exists_5_3
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hs with rfl | rfl | rfl
    · exact False.elim ((by decide +kernel : ¬ 6 ∣ Nat.choose 6 2) hd)
    · exact False.elim ((by decide +kernel : ¬ 6 ∣ Nat.choose 6 3) hd)
    · exact False.elim ((by decide +kernel : ¬ 6 ∣ Nat.choose 6 4) hd)
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hs with rfl | rfl | rfl | rfl
    · exact exists_7_2
    · exact exists_7_3
    · exact exists_7_4
    · exact exists_7_5
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide +kernel : ¬ 8 ∣ Nat.choose 8 2) hd)
    · exact exists_8_3
    · exact False.elim ((by decide +kernel : ¬ 8 ∣ Nat.choose 8 4) hd)
    · exact exists_8_5
    · exact False.elim ((by decide +kernel : ¬ 8 ∣ Nat.choose 8 6) hd)
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_9_2
    · exact False.elim ((by decide +kernel : ¬ 9 ∣ Nat.choose 9 3) hd)
    · exact exists_9_4
    · exact exists_9_5
    · exact False.elim ((by decide +kernel : ¬ 9 ∣ Nat.choose 9 6) hd)
    · exact exists_9_7
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide +kernel : ¬ 10 ∣ Nat.choose 10 2) hd)
    · exact exists_10_3
    · exact exists_10_4
    · exact False.elim ((by decide +kernel : ¬ 10 ∣ Nat.choose 10 5) hd)
    · exact exists_10_6
    · exact exists_10_7
    · exact False.elim ((by decide +kernel : ¬ 10 ∣ Nat.choose 10 8) hd)
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_11_2
    · exact exists_11_3
    · exact exists_11_4
    · exact exists_11_5
    · exact exists_11_6
    · exact exists_11_7
    · exact exists_11_8
    · exact exists_11_9
  · have hs : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim ((by decide +kernel : ¬ 12 ∣ Nat.choose 12 2) hd)
    · exact False.elim ((by decide +kernel : ¬ 12 ∣ Nat.choose 12 3) hd)
    · exact False.elim ((by decide +kernel : ¬ 12 ∣ Nat.choose 12 4) hd)
    · exact exists_12_5
    · exact exists_12_6
    · exact exists_12_7
    · exact False.elim ((by decide +kernel : ¬ 12 ∣ Nat.choose 12 8) hd)
    · exact False.elim ((by decide +kernel : ¬ 12 ∣ Nat.choose 12 9) hd)
    · exact False.elim ((by decide +kernel : ¬ 12 ∣ Nat.choose 12 10) hd)

end TightHamiltonDecomposition

module

public import BaileyStevens.Seeds

/-! Three literal single-block actions have repeated edges.
The negative statements below concern the indicated families of orders only. -/

@[expose] public section

namespace TightHamiltonDecomposition

theorem not_of_collision {m n k : ℕ} {c : Fin m → Fin n → Fin n} (hk : k ≤ n)
    (p q : Fin m × Fin n) (hne : p ≠ q)
    (he : tightEdge k (c p.1) p.2 = tightEdge k (c q.1) q.2) :
    ¬ IsTightHamiltonDecomposition k c := by
  intro h
  have hu := Finset.card_eq_one_iff_existsUnique.mp
    (h.2 _ (tightEdge_card hk (h.1 q.1) q.2))
  exact hne (hu.unique (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

/-- The edge {2, 7, 8} is fixed. -/
theorem single_block_fails_10_3 :
    ¬ IsTightHamiltonDecomposition 3 (cycles 10 12 (seed_10_3.table 1)) :=
  not_of_collision (by decide) (0, 1) (6, 1) (by decide) (by decide +kernel)

/-- The edge {8, 9, 10} is fixed. -/
theorem single_block_fails_11_3 :
    ¬ IsTightHamiltonDecomposition 3 (cycles 11 15 (seed_11_3.table 1)) :=
  not_of_collision (by decide) (0, 6) (3, 6) (by decide) (by decide +kernel)

/-- The edge {5, 7, 8, 9} is fixed. -/
theorem single_block_fails_11_4 :
    ¬ IsTightHamiltonDecomposition 4 (cycles 11 30 (seed_11_4.table 1)) :=
  not_of_collision (by decide) (1, 7) (7, 7) (by decide) (by decide +kernel)

end TightHamiltonDecomposition

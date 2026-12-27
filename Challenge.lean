module

public import BaileyStevens.Definitions

/-! Statements for independent comparison. -/
@[expose] public section

namespace TightHamiltonDecomposition

abbrev Decomposable (n k : ℕ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin n → Fin n), IsTightHamiltonDecomposition k c

namespace Palomar

theorem bailey_stevens_5_12 (n k : ℕ) (hn : 5 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) (hu : n ≤ 12) :
    (∃ (m : ℕ) (c : Fin m → Fin n → Fin n), IsTightHamiltonDecomposition k c) ↔
      n ∣ n.choose k := by
  sorry

theorem exists_13_3 : Decomposable 13 3 := by
  sorry

theorem exists_13_4 : Decomposable 13 4 := by
  sorry

end Palomar
end TightHamiltonDecomposition

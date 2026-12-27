module

public import BaileyStevens

/-! Proofs of the comparison statements from the verified library. -/
@[expose] public section

namespace TightHamiltonDecomposition

namespace Palomar

theorem bailey_stevens_5_12 (n k : ℕ) (hn : 5 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n - 2) (hu : n ≤ 12) :
    (∃ (m : ℕ) (c : Fin m → Fin n → Fin n), IsTightHamiltonDecomposition k c) ↔
      n ∣ n.choose k := by
  exact TightHamiltonDecomposition.bailey_stevens_5_12 n k hn hk hkn hu

theorem exists_13_3 : Decomposable 13 3 := by
  exact TightHamiltonDecomposition.exists_13_3

theorem exists_13_4 : Decomposable 13 4 := by
  exact TightHamiltonDecomposition.exists_13_4

end Palomar
end TightHamiltonDecomposition

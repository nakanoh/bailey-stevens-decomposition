module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Extracted from google-deepmind/formal-conjectures at
-- d3dbc6f0a6e87ee69238d653b045db30ca5a6c63. Only imports and wrapper changed.

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace TightHamiltonDecomposition

/-- The edge of the tight cycle with cyclic vertex order `c` that starts at position `i`: the set
`{c i, c (i + 1), ..., c (i + k - 1)}`, with positions taken mod `n`. -/
def tightEdge {n : ℕ} (k : ℕ) (c : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.range k).image fun j ↦ c ⟨(i + j) % n, Nat.mod_lt _ i.pos⟩

/-- The cyclic orders `c 0, ..., c (m - 1)` form a Hamiltonian decomposition of $K_n^{(k)}$: each
`c j` lists every vertex exactly once, and every `k`-subset of the vertices is the edge of exactly
one cycle at exactly one starting position. -/
def IsTightHamiltonDecomposition {n m : ℕ} (k : ℕ) (c : Fin m → Fin n → Fin n) : Prop :=
  (∀ j, (c j).Bijective) ∧ ∀ e : Finset (Fin n), e.card = k →
    (Finset.univ.filter fun p : Fin m × Fin n ↦ tightEdge k (c p.1) p.2 = e).card = 1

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

module

public import BaileyStevens.Seeds

/-! Direct certificates. Each theorem specifies the actual family and its exact size. -/

@[expose] public section

namespace TightHamiltonDecomposition

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

/-- A zigzag through the finite vertices followed cyclically by the fixed vertex.
Only the four indicated odd orders are needed for the bounded theorem. -/
def zigzag (n : ℕ) (j i : ℕ) : ℕ :=
  if i = 0 then n - 1
  else (j + (if i % 2 = 1 then i / 2 else n - 1 - i / 2)) % (n - 1)

theorem decomposition_5_2 :
    IsTightHamiltonDecomposition 2 (cycles 5 2 (zigzag 5)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_7_2 :
    IsTightHamiltonDecomposition 2 (cycles 7 3 (zigzag 7)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_9_2 :
    IsTightHamiltonDecomposition 2 (cycles 9 4 (zigzag 9)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_11_2 :
    IsTightHamiltonDecomposition 2 (cycles 11 5 (zigzag 11)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_7_3 :
    IsTightHamiltonDecomposition 3 (cycles 7 5 (seed_7_3.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_8_3 :
    IsTightHamiltonDecomposition 3 (cycles 8 7 (seed_8_3.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_9_4 :
    IsTightHamiltonDecomposition 4 (cycles 9 14 (seed_9_4.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

/-- Same supplied orders, with a simultaneous shift in 5 blocks. -/
theorem decomposition_10_3 :
    IsTightHamiltonDecomposition 3 (cycles 10 12 (seed_10_3.table 5)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_10_4 :
    IsTightHamiltonDecomposition 4 (cycles 10 21 (seed_10_4.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

/-- Same supplied orders, with a simultaneous shift in 2 blocks. -/
theorem decomposition_11_3 :
    IsTightHamiltonDecomposition 3 (cycles 11 15 (seed_11_3.table 2)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

/-- Same supplied orders, with a simultaneous shift in 2 blocks. -/
theorem decomposition_11_4 :
    IsTightHamiltonDecomposition 4 (cycles 11 30 (seed_11_4.table 2)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_11_5 :
    IsTightHamiltonDecomposition 5 (cycles 11 42 (seed_11_5.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_12_5 :
    IsTightHamiltonDecomposition 5 (cycles 12 66 (seed_12_5.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_12_6 :
    IsTightHamiltonDecomposition 6 (cycles 12 77 (seed_12_6.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

theorem decomposition_13_3 :
    IsTightHamiltonDecomposition 3 (cycles 13 22 (seed_13_3.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

/-- A single order, five multipliers and eleven shifts give all 715 edges. -/
theorem decomposition_13_4 :
    IsTightHamiltonDecomposition 4 (cycles 13 55 (seed_13_4.table 1)) :=
  check_sound (by decide) (by decide +kernel) (by decide +kernel)

/-- For the single supplied 13-vertex order, the actual image is the entire
family of 4-subsets, and the 55 cycles give exactly 715 distinct edges. -/
theorem coverage_13_4 :
    let c := cycles 13 55 (seed_13_4.table 1)
    let E := (Finset.univ : Finset (Fin 55 × Fin 13)).image
      (fun p ↦ tightEdge 4 (c p.1) p.2)
    seed_13_4.count = 55 ∧ E = Finset.powersetCard 4 Finset.univ ∧ E.card = 715 := by
  intro c E
  have he : E = Finset.powersetCard 4 Finset.univ :=
    edge_support (by decide) decomposition_13_4
  refine ⟨by decide +kernel, he, ?_⟩
  rw [he, Finset.card_powersetCard, Finset.card_fin]
  decide +kernel

end TightHamiltonDecomposition

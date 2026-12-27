module

public import BaileyStevens.Counting

/-! A decomposition also certifies the complementary uniformity with the same orders. -/

@[expose] public section

namespace TightHamiltonDecomposition

open Finset

private def advance {n : ℕ} (d : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + d) % n, Nat.mod_lt _ i.pos⟩

private theorem advance_injective {n : ℕ} (d : ℕ) :
    Function.Injective (advance (n := n) d) := by
  intro i j he
  have h : Nat.ModEq n (i.val + d) (j.val + d) := congrArg Fin.val he
  exact Fin.ext ((h.add_right_cancel' d).eq_of_lt_of_lt i.isLt j.isLt)

/-- The next window of length `k` contains exactly the vertices omitted by the first
window of length `n - k`. -/
private theorem adjacent_windows {n k : ℕ} {c : Fin n → Fin n} (hk : k ≤ n)
    (hc : Function.Bijective c) (i : Fin n) :
    tightEdge k c (advance (n - k) i) = univ \ tightEdge (n - k) c i := by
  apply eq_of_subset_of_card_le
  · intro v hv
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hv'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨b, hb, he⟩ := mem_image.mp hv'
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have he' : (i.val + b) % n = ((i.val + (n - k)) % n + a) % n :=
      congrArg Fin.val (hc.1 he)
    rw [Nat.mod_add_mod, Nat.add_assoc] at he'
    have hmod : Nat.ModEq n b (n - k + a) := Nat.ModEq.add_left_cancel' i.val he'
    have := hmod.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · rw [card_sdiff_of_subset (subset_univ _), card_fin, tightEdge_card (Nat.sub_le _ _) hc,
      tightEdge_card hk hc]
    omega

/-- Complementing the edges requires only a cyclic change of the starting position. -/
theorem complement {n m k : ℕ} {c : Fin m → Fin n → Fin n} (hk : k ≤ n)
    (h : IsTightHamiltonDecomposition k c) : IsTightHamiltonDecomposition (n - k) c := by
  apply of_injective (Nat.sub_le n k) h.1
  · intro p q hpq
    change tightEdge (n - k) (c p.1) p.2 = tightEdge (n - k) (c q.1) q.2 at hpq
    let a : Fin m × Fin n := (p.1, advance (n - k) p.2)
    let b : Fin m × Fin n := (q.1, advance (n - k) q.2)
    have he : tightEdge k (c a.1) a.2 = tightEdge k (c b.1) b.2 := by
      simp only [a, b, adjacent_windows hk (h.1 _), hpq]
    have hu := card_eq_one_iff_existsUnique.mp (h.2 _ (tightEdge_card hk (h.1 b.1) b.2))
    have hab : a = b := hu.unique (mem_filter.mpr ⟨mem_univ _, he⟩)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    have hfst := congrArg Prod.fst hab
    exact Prod.ext hfst
      (advance_injective (n - k) (congrArg Prod.snd hab))
  · rw [Nat.choose_symm hk]
    exact cycle_count hk h

end TightHamiltonDecomposition

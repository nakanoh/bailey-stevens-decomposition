module

public import BaileyStevens.Definitions
public import Mathlib.Data.Nat.ModEq

/-! Counting the cyclic windows, with multiplicity indexed by cycle and start. -/

@[expose] public section

namespace TightHamiltonDecomposition

open Finset

/-- The cyclic reduction of the offsets never identifies two positions of a valid window. -/
theorem tightEdge_card {n k : ℕ} {c : Fin n → Fin n} (hk : k ≤ n)
    (h : Function.Bijective c) (i : Fin n) : (tightEdge k c i).card = k := by
  unfold tightEdge
  refine (card_image_of_injOn ?_).trans (card_range _)
  intro a ha b hb hab
  have he : Nat.ModEq n (i.val + a) (i.val + b) := congrArg Fin.val (h.1 hab)
  exact (Nat.ModEq.add_left_cancel' i.val he).eq_of_lt_of_lt
    (lt_of_lt_of_le (mem_range.mp ha) hk) (lt_of_lt_of_le (mem_range.mp hb) hk)

/-- Distinct windows and the correct count imply that every edge occurs exactly once. -/
theorem of_injective {n m k : ℕ} {c : Fin m → Fin n → Fin n}
    (hk : k ≤ n) (hc : ∀ j, Function.Bijective (c j))
    (hi : Function.Injective (fun p : Fin m × Fin n ↦ tightEdge k (c p.1) p.2))
    (hm : m * n = n.choose k) : IsTightHamiltonDecomposition k c := by
  let f (p : Fin m × Fin n) := tightEdge k (c p.1) p.2
  have hall : univ.image f = powersetCard k (univ : Finset (Fin n)) := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨p, _, rfl⟩ := mem_image.mp he
      exact mem_powersetCard.mpr ⟨subset_univ _, tightEdge_card hk (hc _) _⟩
    · rw [card_image_of_injective _ (show Function.Injective f from hi), card_powersetCard,
        card_fin, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
  refine ⟨hc, ?_⟩
  intro e he
  have he' : e ∈ univ.image f := hall.symm ▸ mem_powersetCard.mpr ⟨subset_univ e, he⟩
  obtain ⟨p, hp, hpe⟩ := mem_image.mp he'
  apply card_eq_one_iff_existsUnique.mpr
  exact ⟨p, mem_filter.mpr ⟨hp, hpe⟩, fun q hq ↦ hi ((mem_filter.mp hq).2.trans hpe.symm)⟩

/-- Counting is also necessary. This applies to arbitrary decompositions, independently
of the choice of witnesses and the verification method. -/
theorem cycle_count {n m k : ℕ} {c : Fin m → Fin n → Fin n} (hk : k ≤ n)
    (h : IsTightHamiltonDecomposition k c) : m * n = n.choose k := by
  let f (p : Fin m × Fin n) := tightEdge k (c p.1) p.2
  have hu (e : Finset (Fin n)) (he : e.card = k) : ∃! p, f p = e := by
    simpa only [mem_filter, mem_univ, true_and, f] using
      card_eq_one_iff_existsUnique.mp (h.2 e he)
  have hcard (p : Fin m × Fin n) : (f p).card = k := tightEdge_card hk (h.1 _) _
  have heq : (univ : Finset (Fin m × Fin n)).card =
      (powersetCard k (univ : Finset (Fin n))).card := by
    refine card_bij (fun p _ ↦ f p) (fun p _ ↦ mem_powersetCard.mpr
      ⟨subset_univ _, hcard p⟩) ?_ ?_
    · intro p _ q _ hpq
      exact (hu _ (hcard q)).unique hpq rfl
    · intro e he
      obtain ⟨p, hp, _⟩ := hu e (mem_powersetCard.mp he).2
      exact ⟨p, mem_univ _, hp⟩
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, card_powersetCard] using heq

/-- Forgetting the indices gives precisely the set of all k-edges. -/
theorem edge_support {n m k : ℕ} {c : Fin m → Fin n → Fin n} (hk : k ≤ n)
    (h : IsTightHamiltonDecomposition k c) :
    (Finset.univ : Finset (Fin m × Fin n)).image (fun p ↦ tightEdge k (c p.1) p.2) =
      Finset.powersetCard k Finset.univ := by
  ext e
  rw [Finset.mem_powersetCard]
  constructor
  · intro hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨Finset.subset_univ _, tightEdge_card hk (h.1 p.1) p.2⟩
  · intro hm
    obtain ⟨p, hp, _⟩ := Finset.card_eq_one_iff_existsUnique.mp (h.2 e hm.2)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mp hp⟩

end TightHamiltonDecomposition

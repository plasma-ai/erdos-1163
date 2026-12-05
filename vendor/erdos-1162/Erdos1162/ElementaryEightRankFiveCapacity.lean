module

public import Erdos1162.ElementaryEightCenterCapacity

/-!
# Center capacity for middle stable kernels on eight labels

Every stable submodule `B` of `BitVec 3 → ℤ/2` has at most 16 elements, exactly 32, 64 or 128
elements, or is the whole space (`regular_kernel_card_cases`). If `|B|` is 32, 64 or 128 and `L` is
stable with `8 |L| < |B|`, then the translations acting trivially modulo `L` and the vectors of `B`
fixed modulo `L` satisfy `|actors| |fixed| ≤ 8 |L|` when `|B| = 128`, and `≤ 16 |L|` otherwise
(`regular_rank_five_center_capacity`).
-/

@[expose] public section

namespace Erdos1162.ElementaryEightModule

private def rowCard (i : Fin 47) : ℕ := 2^(regularRows i).basis.length

set_option maxRecDepth 15000 in
private theorem regular_mask_card : ∀ i : Fin 47, (maskFinset (regularRows i).mask).card = rowCard i := by
  decide +kernel

private theorem rowCard_cases : ∀ i : Fin 47,
    rowCard i ≤ 16 ∨ rowCard i = 32 ∨ rowCard i = 64 ∨ rowCard i = 128 ∨ i = 46 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem last_row_contains : ∀ w : Word, maskHas (regularRows 46).mask w := by
  decide +kernel

/-- The checked table reduces the possible kernel sizes to the small, middle,
augmentation and full cases. -/
theorem regular_kernel_card_cases {B : Submodule K V} (hB : Stable B) :
    Nat.card B ≤ 16 ∨ Nat.card B = 32 ∨ Nat.card B = 64 ∨ Nat.card B = 128 ∨ B = ⊤ := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  have hcard := (card_mask_matches hi).symm.trans (regular_mask_card i)
  rcases rowCard_cases i with h | h | h | h | h
  · exact Or.inl (hcard.trans_le h)
  · exact Or.inr (Or.inl (hcard.trans h))
  · exact Or.inr (Or.inr (Or.inl (hcard.trans h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hcard.trans h))))
  · subst i
    refine Or.inr (Or.inr (Or.inr (Or.inr (top_unique ?_))))
    intro v _
    rw [← decode_encode v]
    exact (hi (encode v)).mp (last_row_contains _)

private def rankFiveCapacityBudget (size : ℕ) : ℕ :=
  if size = 128 then 8 else 16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem rank_five_capacity_checked : ∀ i j : Fin 47,
    (rowCard i = 32 ∨ rowCard i = 64 ∨ rowCard i = 128) →
    8 * rowCard j < rowCard i →
    (actorFinset (regularRows i).mask (regularRows j).mask).card *
      (fixedFinset (regularRows i).mask (regularRows j).mask).card ≤
        rankFiveCapacityBudget (rowCard i) * rowCard j := by
  decide +kernel

/-- Small stable denominators in the middle and augmentation kernels satisfy
a common center-capacity bound. -/
theorem regular_rank_five_center_capacity {B L : Submodule K V}
    (hB : Stable B) (hL : Stable L)
    (hcard : Nat.card B = 32 ∨ Nat.card B = 64 ∨ Nat.card B = 128)
    (hsmall : 8 * Nat.card L < Nat.card B) :
    Nat.card (centerActors B L) * Nat.card (centerFixed B L) ≤
      (if Nat.card B = 128 then 8 else 16) * Nat.card L := by
  obtain ⟨i,hi⟩ := regular_submodule_row B hB
  obtain ⟨j,hj⟩ := regular_submodule_row L hL
  have hcB := (regular_mask_card i).symm.trans (card_mask_matches hi)
  have hcL := (regular_mask_card j).symm.trans (card_mask_matches hj)
  have h := rank_five_capacity_checked i j (by rwa [hcB]) (by rwa [hcB,hcL])
  rwa [actor_card_eq hi hj,fixed_card_eq hi hj,rankFiveCapacityBudget,hcB,hcL] at h

/-- info: 'Erdos1162.ElementaryEightModule.regular_rank_five_center_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_rank_five_center_capacity

end Erdos1162.ElementaryEightModule

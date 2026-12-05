module

public import Erdos1162.PGroupSubgroupCount
public import Erdos1162.SubgroupGrowth
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Log

/-!
# Subgroup count for groups of odd order

`card_subgroups_odd_le` shows that a finite group of odd order at most `3^a` has at most
`(a+1)·3^((a+1)²/4)` subgroups, counting subgroups by the integer part of the base-three logarithm
of their orders.
-/

public section

namespace Erdos1162

private theorem odd_subgroup_growth {G : Type*} [Group G] [Finite G] (hG : Odd (Nat.card G)) :
    SubgroupGrowth G 3 := by
  intro A B h
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le h.le
  have hodd : Odd d := hG.of_dvd_nat ((show d ∣ Nat.card B from ⟨_, hd.trans (Nat.mul_comm ..)⟩).trans
    B.card_subgroup_dvd_card)
  have hgt : Nat.card A < Nat.card B := lt_of_not_ge fun hba =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le hba)
  have hne : d ≠ 1 := by rintro rfl; simp [hd] at hgt
  have hthree : 3 ≤ d := by
    rw [Nat.odd_iff] at hodd
    omega
  rw [hd, Nat.mul_comm (Nat.card A)]
  exact Nat.mul_le_mul_right _ hthree

/-- Count all subgroups of an odd-order group by the integer part of the
base-three logarithm of their orders. -/
theorem card_subgroups_odd_le {G : Type*} [Group G] [Finite G]
    (a : ℕ) (hodd : Odd (Nat.card G)) (horder : Nat.card G ≤ 3 ^ a) :
    Nat.card (Subgroup G) ≤ (a + 1) * 3 ^ ((a + 1) ^ 2 / 4) := by
  classical
  let F (b : Fin (a + 1)) := {H : Subgroup G // Nat.log 3 (Nat.card H) = b.val}
  let forget (x : Σ b, F b) := x.2.val
  have hs : Function.Surjective forget := by
    intro H
    have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      ((Nat.pow_log_le_self 3 (Nat.card_pos (α := H)).ne').trans (H.card_le_card_group.trans horder))
    exact ⟨⟨⟨_, Nat.lt_succ_of_le hb⟩, H, rfl⟩, rfl⟩
  calc
    _ ≤ Nat.card (Σ b, F b) := Nat.card_le_card_of_surjective forget hs
    _ = ∑ b, Nat.card (F b) := Nat.card_sigma
    _ ≤ ∑ _ : Fin (a + 1), 3 ^ ((a + 1) ^ 2 / 4) := by
      apply Finset.sum_le_sum
      intro b _
      apply rank_count_le_quarter_sq_pow (by decide : 0 < 3) (Nat.le_of_lt_succ b.isLt)
      calc
        _ ≤ (Nat.card G) ^ b.val := by
          apply card_subgroup_family_mul_le_tuples (fun H : Subgroup G => Nat.log 3 (Nat.card H) = b.val)
          intro H hH
          rw [← hH]
          exact generatingTuples_card_lower_of_growth (by decide : 2 ≤ 3)
            (Nat.pow_log_le_self 3 (Nat.card_pos (α := H)).ne')
            (Nat.lt_pow_succ_log_self (by decide : 1 < 3) _)
            (odd_subgroup_growth (hodd.of_dvd_nat H.card_subgroup_dvd_card))
        _ ≤ (3 ^ a) ^ b.val := Nat.pow_le_pow_left horder b.val
        _ = 3 ^ (a * b.val) := (pow_mul ..).symm
    _ = _ := by simp

end Erdos1162

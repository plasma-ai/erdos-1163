module

public import Erdos1162.BinaryDegreeThirtyTwoSmallDerivedNormalF
public import Erdos1162.DegreeThirtyTwoUnitWitness

/-!
# Degree-thirty-two unit packet from coarse order bounds

For a normal subgroup `N` inside the derived subgroup, `quotient_derived_card_mul_of_le_commutator`
gives `|(G/N)'| · |N| = |G'|`. For a finite 2-group with `|G'| ≤ 1024` and `|Z(G)| ≤ 32`,
`degreeThirtyTwo_unit_packet_of_coarse_card_bounds` gives `HasUnitWitness N` when `|Z(G/N)| ≤ 256`,
with the stronger bound `128` needed only when `|N| = 2` and `|G'| > 512`.
-/

public section

set_option autoImplicit false

namespace Erdos1162.BinaryNormalF

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- The source derived order factors through the actual denominator and
its retained derived image when the denominator lies in the derived subgroup. -/
theorem quotient_derived_card_mul_of_le_commutator (N : Subgroup G) [N.Normal]
    (hN : N ≤ commutator G) :
    Nat.card (commutator (G ⧸ N)) * Nat.card N = Nat.card (commutator G) := by
  have h := N.relIndex_mul_card (K := commutator G)
  have hi : N.relIndex (commutator G) = Nat.card (commutator (G ⧸ N)) := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N), ← Subgroup.relIndex_ker]
    rw [QuotientGroup.ker_mk']
  rwa [hi, inf_eq_left.mpr hN] at h

/-- The whole quotient supplies the degree-thirty-two unit packet from
coarse derived and center bounds. Order-two denominators are the only
nontrivial denominators requiring a center bound of order 128. -/
theorem degreeThirtyTwo_unit_packet_of_coarse_card_bounds
    (hG : IsPGroup 2 G) (hD : Nat.card (commutator G) ≤ 1024)
    (hZG : Nat.card (Subgroup.center G) ≤ 32)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hZQ : Nat.card (Subgroup.center (G ⧸ N)) ≤ 256)
    (hsmall : Nat.card N = 2 → 512 < Nat.card (commutator G) →
      Nat.card (Subgroup.center (G ⧸ N)) ≤ 128) : HasUnitWitness N := by
  have hprod := quotient_derived_card_mul_of_le_commutator N hN
  have hpacket (d z : ℕ) (hd : Nat.card (commutator (G ⧸ N)) ≤ 2^d)
      (hz : Nat.card (Subgroup.center (G ⧸ N)) ≤ 2^z)
      (hbudget : d + z ≤ 16) (hz8 : z ≤ 8) : HasUnitWitness N := by
    obtain ⟨hda,hza⟩ := top_logs_le_of_card_bounds hd hz
    refine ⟨⊤,inferInstance,(add_le_add hda hza).trans ?_,hza.trans ?_⟩
    · exact_mod_cast hbudget
    · exact_mod_cast hz8
  by_cases hbot : N = ⊥
  · have hcenter : Nat.card (Subgroup.center (G ⧸ N)) ≤ 32 := by
      let e := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
      rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
      exact hZG
    have hqD : Nat.card (commutator (G ⧸ N)) ≤ 1024 := by
      have hcard := (congrArg (fun H : Subgroup G => Nat.card H) hbot).trans Subgroup.card_bot
      rw [hcard,Nat.mul_one] at hprod
      exact hprod.le.trans hD
    exact hpacket 10 5 hqD hcenter (by decide) (by decide)
  have hN2 : 2 ≤ Nat.card N := N.one_lt_card_iff_ne_bot.mpr hbot
  by_cases hD512 : Nat.card (commutator G) ≤ 512
  · have hd := Nat.mul_le_mul_left (Nat.card (commutator (G ⧸ N))) hN2
    rw [hprod] at hd
    have hqD : Nat.card (commutator (G ⧸ N)) ≤ 256 := by omega
    exact hpacket 8 8 hqD hZQ (by decide) (by decide)
  by_cases hNexact : Nat.card N = 2
  · have hqD : Nat.card (commutator (G ⧸ N)) ≤ 512 := by
      rw [hNexact] at hprod
      omega
    exact hpacket 9 7 hqD (hsmall hNexact (by omega)) (by decide) (by decide)
  obtain ⟨k,hk⟩ := (hG.to_subgroup N).exists_card_eq
  have hK : 2 ≤ k := by
    by_contra! hlo
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact (by omega : Nat.card N ≠ 1) (hk.trans (by decide))
    · exact hNexact (hk.trans (by decide))
  have hN4 : 4 ≤ Nat.card N := by
    rw [hk]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hK
  have hd := Nat.mul_le_mul_left (Nat.card (commutator (G ⧸ N))) hN4
  rw [hprod] at hd
  have hqD : Nat.card (commutator (G ⧸ N)) ≤ 256 := by omega
  exact hpacket 8 8 hqD hZQ (by decide) (by decide)

end Erdos1162.BinaryNormalF

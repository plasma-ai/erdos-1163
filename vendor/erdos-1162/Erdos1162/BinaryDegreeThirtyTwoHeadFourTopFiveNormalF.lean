module

public import Erdos1162.BinaryRankFiveTopDerivedOrder
public import Erdos1162.BinarySmallInnerOrderBudget
public import Erdos1162.InnerOrderThirtyTwoModels
public import Erdos1162.InnerOrderThirtyTwoExclusion

/-!
# Unit witness for kernel head four and top rank five

`degreeThirtyTwo_head_four_top_five_normalF` proves `RankNineUnitWitness 4 5`: for a rank-nine
transitive 2-group of degree 32 whose block kernel has normal generation number four and whose
sixteen-block top has rank five, every nonabelian quotient by a normal subgroup inside the derived
subgroup has a unit Normal-F witness.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- An actual head-four kernel and rank-five pair top supply the unit
Normal-F packet in every original rank-preserving degree-thirty-two quotient. -/
theorem degreeThirtyTwo_head_four_top_five_normalF : RankNineUnitWitness 4 5 := by
  apply degreeThirtyTwo_head_four_top_five_normalF_of_inner_order_caps
  · intro G _ F _ E _ hG hRank hHead _ hSmall
    exact (F.rank_nine_small_inner_order_budget E hG hRank hHead hSmall).2
  · intro G _ F _ E _ hG hRank hHead hTop hCard
    have hH := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
    rcases E.rank_five_order_thirty_two_models hH hTop.ge hCard with ⟨p,hp⟩ | ⟨p,B,hp,hm,hTwo⟩
    · let D := E.relabelBlocks p
      have hD : D.blockPerm.range = ExtraspecialBlock.finBlock := hp
      have hSize : Nat.card D.blockPerm.range ≤ 32 := by rw [hD,ExtraspecialBlock.card_finBlock]
      let : Finite (Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
      have hAb : 512 ≤ Nat.card (Abelianization G) := by
        have hc := card_abelianization_sq_ker hG
        rw [hRank] at hc
        exact hc.symm.le.trans (Subgroup.card_le_card_group _)
      exact F.derived_order_of_extraspecial_inner_subgroup D hG hD.ge hHead (Or.inl hSize) hAb
    · exact (F.no_four_head_of_canonical_order_thirty_two (E.relabelBlocks p) hG hp hm hTwo hHead).elim

/-- info: 'Erdos1162.BinaryNormalF.degreeThirtyTwo_head_four_top_five_normalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeThirtyTwo_head_four_top_five_normalF

end Erdos1162.BinaryNormalF

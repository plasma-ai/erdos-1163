module

public import Erdos1162.DegreeThirtyTwoUnitWitness
public import Erdos1162.BinaryExtraspecialK12Exclusion
public import Erdos1162.BinaryRankNineExtraspecialK13NormalF
public import Erdos1162.BinaryRankNineExtraspecialK14NormalF
public import Erdos1162.BinaryRankNineRegular45NormalF
import Mathlib.Tactic

/-!
# Unit witnesses for rank-nine sources with a rank-six top

A head-two invariant subspace of the binary permutation module of the extraspecial top on eight
points has order 8, 32 or 128. For a transitive 2-group of rank nine and degree 32 with pair kernel
of normal generation number at least three and block top of rank six,
`degreeThirtyTwo_head_at_least_three_top_six_normalF` supplies a unit witness for every nonabelian
quotient by a normal subgroup inside the derived subgroup. This gives `RankNineUnitWitness 3 6` and
`RankNineUnitWitness 4 6`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

open ElementaryEightModule ExtraspecialBinaryModule

private def rankSixInnerExtraspecialBases : Fin 3 → List (BitVec 8) :=
  ![[15,51,195],[3,12,48,85,149],[3,5,9,17,33,65,129]]

private theorem rankSixInnerExtraspecialBases_matches : ∀ j : Fin 3,
    (codedSpan (rankSixInnerExtraspecialBases j)).Nodup ∧
      ∀ w : BitVec 8, inMask (headTwoMasks[j.val]'(by simpa only [headTwoMasks,List.length_cons,List.length_nil] using j.isLt)).1 w = true ↔
        w ∈ codedSpan (rankSixInnerExtraspecialBases j) := by
  decide +kernel

private theorem codedSpan_card (L : List (BitVec 8)) : (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => decide
  | cons a L ih => simp [codedSpan,ih,pow_succ,Nat.mul_two]

private theorem rankSixInnerExtraspecialBases_card (j : Fin 3) :
    (codedSpan (rankSixInnerExtraspecialBases j)).length = 8 ∨
      (codedSpan (rankSixInnerExtraspecialBases j)).length = 32 ∨
      (codedSpan (rankSixInnerExtraspecialBases j)).length = 128 := by
  rw [codedSpan_card]
  fin_cases j <;> norm_num [rankSixInnerExtraspecialBases]

private theorem extraspecial_head_two_card_cases (W : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hW : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock W)
    (hHead : Nat.card W = 4 * Nat.card (binaryAugmentation ExtraspecialBlock.finBlock W)) :
    Nat.card W = 8 ∨ Nat.card W = 32 ∨ Nat.card W = 128 := by
  obtain ⟨row,hr,hrow,_⟩ := exists_headTwoMasks W hW hHead
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
  change Fin 3 at j
  have hb := rankSixInnerExtraspecialBases_matches j
  have hcard := card_of_codedSpan W (rankSixInnerExtraspecialBases j) hb.1 (fun w => (hrow w).trans (hb.2 w))
  exact hcard.symm ▸ rankSixInnerExtraspecialBases_card j

/-- Rank-nine sources with a rank-six top and actual kernel head at least
three satisfy the coefficient-one Normal-F conclusion. -/
theorem degreeThirtyTwo_head_at_least_three_top_six_normalF
    (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
    (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hG : IsPGroup 2 G) (hrank : Group.rank G = 9)
    (hThree : 3 ≤ normalGenerationNumber F.blockKernel) (hRankTop : Group.rank F.blockPerm.range = 6)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (hnonab : ¬ ∀ x y : G ⧸ N, x*y=y*x) : HasUnitWitness N := by
  let H := F.blockPerm.range
  have hH := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hE⟩ := exists_transitive_binary_frame_fin H hH 8 (by decide) (by simp)
  let : IsPretransitive E.blockPerm.range (Fin 8) := hE
  rw [HasUnitWitness]
  by_cases hSq : ∀ g : H, (E.blockPerm g)^2 = 1
  · have hpow (t : E.blockPerm.range) : t^2 = 1 := by
      obtain ⟨g,rfl⟩ := E.blockPerm.rangeRestrict_surjective t
      exact Subtype.ext (hSq g)
    obtain ⟨e,c,hc,he⟩ := elementaryEight_xor_chart (0 : Fin 8) (by simp) hpow
    let K := E.blockKernel
    let D := relativeBurnsideDenominator K
    let hDK : D ≤ K := relativeBurnsideDenominator_le K
    let W := E.normalSpace K le_rfl
    let A := elementaryEightLabelMap e
    let U := W.map A.toLinearMap
    have hK := (E.regular_top_rank_six_profile hH hRankTop.ge hSq).1
    have hU := elementaryEightLabelMap_stable e c hc he (E.normalSpace_stable K le_rfl)
    have hAug : (E.normalSpace D hDK).map A.toLinearMap = augmentation U := by
      rw [E.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
      exact elementaryEightLabelMap_augmentation e c hc he W
    have hSize := D.relIndex_mul_card K
    rw [inf_eq_left.mpr hDK,relativeBurnside_relIndex_eq_pow_normalGen hH,hK] at hSize
    have hHead : Nat.card U = 8 * Nat.card (augmentation U) := by
      rw [←hAug,←Nat.card_congr (A.submoduleMap W).toEquiv,
        ←Nat.card_congr (A.submoduleMap (E.normalSpace D hDK)).toEquiv,
        E.card_normalSpace_eq K le_rfl,E.card_normalSpace_eq D hDK]
      exact hSize.symm
    obtain ⟨i,hi,hRow⟩ := head_three_rows U hU hHead
    rcases hi with rfl | rfl
    · have hSmall := E.regular_top_card_eq_128_of_head_row27 hSq e hRow
      have hNon : ¬ ∀ g : G, (F.blockPerm g)^2 = 1 := by
        intro hsq
        have hC := F.card_top_range_of_elementary (0 : Fin 16) hsq
        rw [Nat.card_fin] at hC
        exact (by decide : (128 : ℕ) ≠ 16) (hSmall.symm.trans hC)
      exact F.rank_nine_small_rank_six_top_normalF hG (by simp) hrank hRankTop hSmall.le
        (by omega) (fun B _ hB => by
          simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hG inferInstance hNon hB)
        N hN hnonab
    · have hUp := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl
        (E.generated_le_three_of_elementary_eight_top_with_pairs hSq
          (fun i j _ => E.regular_top_pairs_of_head_row45 e hRow i j) _
          (F.normalSpace_stable F.blockKernel le_rfl))
      exact F.rank_nine_regular45_normalF E hG (by simp) hrank hRankTop
        (le_antisymm hUp hThree) hSq e c hc he hRow N hN hnonab
  · obtain ⟨_,_,_,r,hr⟩ := E.nonelementary_top_rank_six_profile hH hRankTop.ge hSq
    let E' := E.reindex r
    have hTop : E'.blockPerm.range = ExtraspecialBlock.finBlock := by
      change (E.reindex r).blockPerm.range = _
      rw [E.reindex_range_blockPerm]
      exact hr
    have hK := (E'.extraspecial_rank_six_card_profile hH hTop hRankTop.ge).1
    let K := E'.blockKernel
    let D := relativeBurnsideDenominator K
    let hDK : D ≤ K := relativeBurnsideDenominator_le K
    let W := E'.normalSpace K le_rfl
    have hW : BinaryPermutationGeneration.Stable ExtraspecialBlock.finBlock W := by
      rw [←hTop]
      exact E'.normalSpace_stable K le_rfl
    have hAug : E'.normalSpace D hDK = binaryAugmentation ExtraspecialBlock.finBlock W := by
      rw [←hTop]
      exact E'.normalSpace_relativeDenominator_eq_augmentation K le_rfl
    have hSize := D.relIndex_mul_card K
    rw [inf_eq_left.mpr hDK,relativeBurnside_relIndex_eq_pow_normalGen hH,hK] at hSize
    have hHead : Nat.card W = 4 * Nat.card (binaryAugmentation ExtraspecialBlock.finBlock W) := by
      rw [←hAug,E'.card_normalSpace_eq K le_rfl,E'.card_normalSpace_eq D hDK]
      exact hSize.symm
    have hCases := extraspecial_head_two_card_cases W hW hHead
    rw [E'.card_normalSpace_eq K le_rfl] at hCases
    rcases hCases with hK14 | hK13 | hK12
    · exact F.rank_nine_extraspecial_k14_normalF E' hG (by simp) hrank hRankTop hThree hTop hK14 N hN hnonab
    · exact F.rank_nine_extraspecial_k13_normalF E' hG (by simp) hrank hRankTop hThree hTop hK13 N hN hnonab
    · have hLow := F.normalGen_le_two_of_inner_extraspecial_parity E' hG hTop hK12 F.blockKernel le_rfl
      omega

/-- The actual head-three cell of the rank-nine, rank-six-top dispatcher. -/
theorem degreeThirtyTwo_head_three_top_six_normalF : RankNineUnitWitness 3 6 := by
  intro G hG htrans hrank F hF hhead htop N _ hN hnonab
  let : IsPretransitive G (Fin 32) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  exact degreeThirtyTwo_head_at_least_three_top_six_normalF G F hG hrank hhead.ge htop N hN hnonab

/-- The actual head-four cell of the rank-nine, rank-six-top dispatcher. -/
theorem degreeThirtyTwo_head_four_top_six_normalF : RankNineUnitWitness 4 6 := by
  intro G hG htrans hrank F hF hhead htop N _ hN hnonab
  let : IsPretransitive G (Fin 32) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  exact degreeThirtyTwo_head_at_least_three_top_six_normalF G F hG hrank (by omega) htop N hN hnonab

/-- info: 'Erdos1162.BinaryNormalF.degreeThirtyTwo_head_three_top_six_normalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeThirtyTwo_head_three_top_six_normalF

end Erdos1162.BinaryNormalF

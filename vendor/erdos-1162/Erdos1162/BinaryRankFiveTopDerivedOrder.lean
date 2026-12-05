module

public import Erdos1162.BinaryDegreeThirtyTwoRankFiveTopNormalF
public import Erdos1162.BinaryHighTopDerivedProfile
public import Erdos1162.BinaryHighTopModelDispatch
public import Erdos1162.BinaryRankNineExtraspecialOrderBudget

/-!
# Derived order at rank nine over a rank-five pair top

Let `U` be a rank-nine 2-group with a transitive rank-five top on sixteen pair blocks and at least
four ambient normal generators for the pair kernel. If the inner pair top acts transitively on eight
blocks and has order greater than `32`, then `|[U,U]| ≤ 1024`
(`rank_nine_derived_order_of_large_inner_pair_top`). Assuming the same derived bound in the
transitive degree-thirty-two cases with inner top order at most `16` or exactly `32` gives
`RankNineUnitWitness 4 5` (`degreeThirtyTwo_head_four_top_five_normalF_of_inner_order_caps`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  [IsPretransitive F.blockPerm.range (Fin 16)]

/-- Rank nine with a rank-five pair top has derived order at most 1024
when the eight-point inner pair top has more than 32 elements. -/
theorem rank_nine_derived_order_of_large_inner_pair_top
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (hrank : Group.rank U = 9) (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hTop : Group.rank F.blockPerm.range = 5) (hLarge : 32 < Nat.card E.blockPerm.range) :
    Nat.card (commutator U) ≤ 1024 := by
  let H := F.blockPerm.range
  let : Finite (Abelianization H) := inferInstanceAs (Finite (H ⧸ commutator H))
  let : Finite (Abelianization U) := inferInstanceAs (Finite (U ⧸ commutator U))
  have hH := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hAbH := (degreeSixteen_rank_five_abelianization_and_center H hH hTop).1
  have hhexp : ∀ a : Abelianization H, a^2 = 1 := by
    let K := (powMonoidHom (α := Abelianization H) 2).ker
    have hK : Nat.card K = Nat.card (Abelianization H) := by
      rw [card_abelianization_sq_ker hH,hTop,hAbH]
      decide
    have hfull := K.eq_top_of_card_eq hK
    intro a
    exact (hfull.symm ▸ Subgroup.mem_top a : a ∈ K)
  obtain ⟨p,L,m,k,hModel,hMem,hSub,hD,hPair,_⟩ :=
    E.large_top_rank_five_model_dispatch hH hTop.ge hhexp hLarge
  let D := E.relabelBlocks p
  let : IsPretransitive D.blockPerm.range (Fin 8) := (E.isPretransitive_reindex_iff p).mpr inferInstance
  have hK := D.high_top_normalGen_kernel hH hTop.ge hD
  have h64 := (D.high_top_derived_profile hH hModel hMem hPair hTop hhexp hK).1
  have hAb : 512 ≤ Nat.card (Abelianization U) := by
    have hc := card_abelianization_sq_ker hU
    rw [hrank] at hc
    exact hc.symm.le.trans (Subgroup.card_le_card_group _)
  exact F.derived_order_of_extraspecial_inner_subgroup D hU hSub hwide
    (Or.inr ⟨h64.le,hK.ge⟩) hAb

end Erdos1162.CyclicBlockCoordinates

namespace Erdos1162.BinaryNormalF

/-- The rank-five pair-top cell has two remaining size ranges after the
large inner tops have been handled by their checked extraspecial subgroup. -/
theorem degreeThirtyTwo_head_four_top_five_normalF_of_inner_order_caps
    (h16 : ∀ (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
      (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
      (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)],
      IsPGroup 2 G → Group.rank G = 9 → 4 ≤ normalGenerationNumber F.blockKernel → Group.rank F.blockPerm.range = 5 →
      Nat.card E.blockPerm.range ≤ 16 → Nat.card (commutator G) ≤ 1024)
    (h32 : ∀ (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
      (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
      (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)],
      IsPGroup 2 G → Group.rank G = 9 → 4 ≤ normalGenerationNumber F.blockKernel → Group.rank F.blockPerm.range = 5 →
      Nat.card E.blockPerm.range = 32 → Nat.card (commutator G) ≤ 1024) :
    RankNineUnitWitness 4 5 := by
  apply degreeThirtyTwo_head_four_top_five_normalF_of_derived_order
  intro G _ F _ hG hRank hHead hTop
  have hH := hG.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hE⟩ := exists_transitive_binary_frame_fin F.blockPerm.range hH 8 (by decide) (by simp)
  let : IsPretransitive E.blockPerm.range (Fin 8) := hE
  by_cases hlarge : 32 < Nat.card E.blockPerm.range
  · exact F.rank_nine_derived_order_of_large_inner_pair_top E hG hRank hHead.ge hTop hlarge
  by_cases hsmall : Nat.card E.blockPerm.range ≤ 16
  · exact h16 G F E hG hRank hHead.ge hTop hsmall
  have hP := hH.of_surjective E.blockPerm.rangeRestrict E.blockPerm.rangeRestrict_surjective
  obtain ⟨k,hk⟩ := hP.exists_card_eq
  have hk5 : k ≤ 5 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (by
    rw [← hk]
    omega)
  have hk4 : ¬ k ≤ 4 := by
    intro hh
    apply hsmall
    rw [hk]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hh
  have hcard : Nat.card E.blockPerm.range = 32 := by
    rw [hk,show k = 5 by omega]
    decide
  exact h32 G F E hG hRank hHead.ge hTop hcard

end Erdos1162.BinaryNormalF

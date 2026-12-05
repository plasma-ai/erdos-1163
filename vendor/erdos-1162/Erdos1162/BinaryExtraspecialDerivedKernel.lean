module

public import Erdos1162.BinaryExtraspecialKernelContainment
public import Erdos1162.BinaryExtraspecialAbelianizationSaturation

/-!
# Derived kernel in the saturated extraspecial case

For a 2-group of rank at most five over the extraspecial eight-block top with a proper normal
subgroup of normal generation number at least five,
`extraspecial_relativeDenominator_ker_eq_inf_commutator` identifies the relative Burnside
denominator of the block kernel with `blockKernel ⊓ U'`, and
`extraspecial_card_abelianization_eq_sixty_four` gives `|U^ab| = 64`.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- In the saturated extraspecial case, the flip vectors of all derived kernel elements
are in the augmentation. -/
theorem extraspecial_relativeDenominator_ker_eq_inf_commutator
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    relativeBurnsideDenominator F.blockKernel = F.blockKernel ⊓ commutator U := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  have hidx := F.proper_rank_five_index_two_of_extraspecial_top_of_kernel_le hU e hrank N hN hfive hK
  obtain ⟨_,hker,himage,_⟩ := F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive
  let f := F.blockPerm.rangeRestrict
  have hfk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hk : normalGenerationNumber (N ⊓ f.ker) ≤ 2 := by rw [hfk,hker]
  have hi : normalGenerationNumber (N.map f) ≤ 3 := himage.le
  have hs := (relativeBurnside_saturation_of_intersection_image f F.blockPerm.rangeRestrict_surjective
    hU N 2 3 (by omega) hk hi).2.2.1
  rw [hfk,inf_eq_right.mpr hK] at hs
  apply le_antisymm
  · apply le_inf (relativeBurnsideDenominator_le F.blockKernel)
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨u,k⟩,rfl⟩ | ⟨k,rfl⟩)
    · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top k.val)
    · have h : k.val^2 = 1 := congrArg Subtype.val (F.bits_square_eq_one k)
      change k.val^2 ∈ commutator U
      rw [h]
      exact (commutator U).one_mem
  · rw [hs,inf_comm F.blockKernel]
    exact inf_le_inf_right _ (commutator_le_relativeBurnside_of_index_two N hidx)

/-- For this saturated rank profile, kernel containment and abelianization order 64
already follow from the actual extraspecial action. -/
theorem extraspecial_card_abelianization_eq_sixty_four
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : Nat.card (Abelianization U) = 64 := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have hK := F.proper_rank_five_extraspecial_top_contains_kernel hU htop hrank N hN hfive
  exact (F.proper_rank_five_extraspecial_saturates_abelianization_of_kernel_le
    hU e hrank N hN hfive hK).1

end Erdos1162.CyclicBlockCoordinates

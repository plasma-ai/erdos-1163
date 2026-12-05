module

public import Erdos1162.BinaryExtraspecialKernelContainment

/-!
# Rank-five normals with proper extraspecial top image

For a 2-group `U` with pair coordinates on eight blocks, suppose the top acts transitively and is
isomorphic to `finBlock`. If a normal subgroup `N` has proper top image and needs at least five
ambient normal generators, then `N` needs exactly five, its intersection with the kernel needs two,
and its top image needs three and has index two
(`proper_rank_five_extraspecial_top_profile_of_proper_image`). When the top equals `finBlock`, the
pair kernel lies in `N` and `N` has index two in `U`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- A rank-five normal with proper extraspecial top image saturates both rank contributions.
Its actual top image has index two. -/
theorem proper_rank_five_extraspecial_top_profile_of_proper_image
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) :
    normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
      normalGenerationNumber (N.map F.blockPerm.rangeRestrict) = 3 ∧ (N.map F.blockPerm.rangeRestrict).index = 2 := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let : (N.map f).Normal := Subgroup.Normal.map inferInstance f hf
  let Y := (N.map f).map e.toMonoidHom
  let : Y.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hY : Y ≠ ⊤ := by
    intro ht
    exact hproper (Subgroup.map_injective e.injective
      (ht.trans (Subgroup.map_top_of_surjective _ e.surjective).symm))
  have hy := ExtraspecialBlock.proper_normalGen_finBlock_profile Y hY
  change normalGenerationNumber ((N.map f).map e.toMonoidHom) ≤ 3 ∧
    (3 ≤ normalGenerationNumber ((N.map f).map e.toMonoidHom) →
      ((N.map f).map e.toMonoidHom).index = 2) at hy
  have hi : ((N.map f).map e.toMonoidHom).index = (N.map f).index :=
    Subgroup.index_map_equiv (N.map f) e
  have hn : normalGenerationNumber ((N.map f).map e.toMonoidHom) = normalGenerationNumber (N.map f) :=
    normalGenerationNumber_map_equiv e (N.map f)
  rw [hn,hi] at hy
  have hker : normalGenerationNumber (N ⊓ F.blockKernel) ≤ 2 := by
    have h := F.normalGenerationNumber_le_card_div_four (N := N ⊓ F.blockKernel) hU inferInstance
      (F.exists_nontrivial_square_of_extraspecial_top e) inf_le_right
    simpa only [Nat.card_fin] using h
  have h := normalGenerationNumber_le_add_of_le f hf N le_rfl le_rfl
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _] at h
  change normalGenerationNumber N = 5 ∧ normalGenerationNumber (N ⊓ F.blockKernel) = 2 ∧
    normalGenerationNumber (N.map f) = 3 ∧ (N.map f).index = 2
  exact ⟨by omega,by omega,by omega,hy.2 (by omega)⟩

/-- A rank-five normal with proper image in the literal extraspecial action contains
the whole pair kernel. -/
theorem proper_rank_five_extraspecial_top_contains_kernel_of_proper_image
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : F.blockKernel ≤ N := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  obtain ⟨_,hker,himage,hindex⟩ := F.proper_rank_five_extraspecial_top_profile_of_proper_image
    hU e N hproper hfive
  let f := F.blockPerm.rangeRestrict
  have hfk : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hk : normalGenerationNumber (N ⊓ f.ker) ≤ 2 := by rw [hfk,hker]
  have hi : normalGenerationNumber (N.map f) ≤ 3 := himage.le
  have hs := relativeBurnside_saturation_of_intersection_image f F.blockPerm.rangeRestrict_surjective
    hU N 2 3 (by omega) hk hi
  have hlarge : 8 < Nat.card (N.map F.blockPerm) := by
    let Y := N.map f
    let eY := Subgroup.equivMapOfInjective Y F.blockPerm.range.subtype Subtype.val_injective
    have hcard := Nat.card_congr eY.toEquiv
    rw [Subgroup.map_map] at hcard
    change Nat.card Y = Nat.card (N.map F.blockPerm) at hcard
    have h := Y.index_mul_card
    change Y.index * Nat.card Y = Nat.card F.blockPerm.range at h
    rw [hindex,Nat.card_congr e.toEquiv,ExtraspecialBlock.card_finBlock,hcard] at h
    omega
  apply F.kernel_le_of_extraspecial_augmentation hU htop N hker hlarge
  simpa only [hfk] using hs.2.2.2

/-- A rank-five normal with proper image in the literal extraspecial action has index two. -/
theorem proper_rank_five_extraspecial_top_index_two_of_proper_image
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hproper : N.map F.blockPerm.rangeRestrict ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : N.index = 2 := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  have h := (F.proper_rank_five_extraspecial_top_profile_of_proper_image hU e N hproper hfive).2.2.2
  have hker := F.proper_rank_five_extraspecial_top_contains_kernel_of_proper_image hU htop N hproper hfive
  rw [N.index_map_eq F.blockPerm.rangeRestrict_surjective
    (by simpa only [MonoidHom.ker_rangeRestrict] using hker)] at h
  exact h

end Erdos1162.CyclicBlockCoordinates

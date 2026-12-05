module

public import Erdos1162.BinaryExtraspecialModuleAugmentation
public import Erdos1162.BinaryExtraspecialTopSaturation

/-!
# Pair kernel containment over the extraspecial top

Let `K` be the pair kernel of a 2-group `U` with extraspecial eight-block top. For `N` normal in
`U`, `kernel_le_of_extraspecial_augmentation` gives `K ≤ N` if `N ⊓ K` has ambient normal generation
number two, the top image of `N` has order greater than eight, and `[K,N]` lies in the relative
Burnside denominator of `N ⊓ K`. `proper_rank_five_extraspecial_top_contains_kernel` gives `K ≤ N`
when `N` is proper, its normal generation number is at least five and `U` has rank at most five.
-/

public section

set_option autoImplicit false

open Equiv
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- A rank-two normal flip space contains the entire pair kernel if the normal top image
has order greater than eight and its mixed commutators lie in the augmentation. -/
theorem kernel_le_of_extraspecial_augmentation
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hrank : normalGenerationNumber (N ⊓ F.blockKernel) = 2)
    (hlarge : 8 < Nat.card (N.map F.blockPerm))
    (hcomm : ⁅F.blockKernel,N⁆ ≤ relativeBurnsideDenominator (N ⊓ F.blockKernel)) :
    F.blockKernel ≤ N := by
  let B := N ⊓ F.blockKernel
  let D := relativeBurnsideDenominator B
  let hBker : B ≤ F.blockKernel := inf_le_right
  let hDker : D ≤ F.blockKernel := (relativeBurnsideDenominator_le B).trans hBker
  let M := F.normalSpace B hBker
  let A := binaryAugmentation ExtraspecialBlock.finBlock M
  have hstable : Stable ExtraspecialBlock.finBlock M := by
    rw [← htop]
    exact F.normalSpace_stable B hBker
  have hA : F.normalSpace D hDker = A := by
    change F.normalSpace D hDker = binaryAugmentation ExtraspecialBlock.finBlock M
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation B hBker
  have hcard : Nat.card M = 4 * Nat.card A := by
    change Nat.card (F.normalSpace B hBker) = _
    rw [← hA,F.card_normalSpace_eq,F.card_normalSpace_eq]
    have h := D.relIndex_mul_card (K := B)
    rw [inf_eq_left.mpr (relativeBurnsideDenominator_le B)] at h
    change (relativeBurnsideDenominator B).relIndex B * Nat.card D = Nat.card B at h
    rw [relativeBurnside_relIndex_eq_pow_normalGen hU,hrank] at h
    exact h.symm
  let H := N.map F.blockPerm
  have hH : H ≤ ExtraspecialBlock.finBlock := by
    rw [← htop]
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u,rfl⟩
  have hspaces : F.normalSpace F.blockKernel le_rfl ≤ M := by
    rintro _ ⟨k,rfl⟩
    let x : F.blockKernel := ⟨k.val,k.property⟩
    apply ExtraspecialBinaryModule.mem_of_large_fixing_group M hstable hcard H hH hlarge
    intro g
    have hg := (g⁻¹ : H).property
    obtain ⟨u,hu,hug⟩ := hg
    have hmem : ⁅u,k.val⁆ ∈ D := by
      rw [Subgroup.commutator_comm] at hcomm
      exact hcomm (Subgroup.commutator_mem_commutator hu k.property)
    let y : D := ⟨⁅u,k.val⁆,hmem⟩
    have hy : (⟨y.val,hDker y.property⟩ : F.blockKernel) = MulAut.conjNormal u x * x⁻¹ :=
      Subtype.ext rfl
    have hbits : F.displacement (↑(MulAut.conjNormal u x * x⁻¹) : U) ∈ A := by
      rw [← hA,← hy]
      exact ⟨y,rfl⟩
    have hforward : (fun i => F.displacement x (g.val i) + F.displacement x i) =
        shift (F.blockPerm.rangeRestrict u) (F.displacement x) + F.displacement x := by
      funext i
      apply congrArg (· + F.displacement x i)
      change F.displacement x (g.val i) = F.displacement x ((F.blockPerm u)⁻¹ i)
      rw [hug]
      rfl
    change (fun i => F.displacement x (g.val i) + F.displacement x i) ∈ A
    rw [hforward,← F.bits_commutator_eq_top_difference]
    exact hbits
  exact (F.le_of_normalSpace_le le_rfl hBker hspaces).trans inf_le_left

variable [MulAction.IsPretransitive F.blockPerm.range (Fin 8)]

/-- In the actual extraspecial action, a proper rank-five normal in a group of rank
at most five contains the whole pair kernel. -/
theorem proper_rank_five_extraspecial_top_contains_kernel
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) : F.blockKernel ≤ N := by
  let e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock := MulEquiv.subgroupCongr htop
  obtain ⟨_,hker,himage,hindex⟩ := F.proper_rank_five_extraspecial_top_profile
    hU e hrank N hN hfive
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

end Erdos1162.CyclicBlockCoordinates

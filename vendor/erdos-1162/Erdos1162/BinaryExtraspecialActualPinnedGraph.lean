module

public import Erdos1162.BinaryExtraspecialK14Coordinates
public import Erdos1162.BinaryExtraspecialK14Orientation
public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.BinaryPairLayerRelabel
public import Erdos1162.BinaryRankTenInnerFrames

/-!
# Pinned graph of the outer normal space over K14

`extraspecial_k14_pinned_graph_eq` treats a 2-group `U` whose inner eight-block frame has the
extraspecial top, zero-offset lifts of the whole top and K14 kernel space. If `B` is normal in `U`,
lies in the outer block kernel and has normal generation number at least four in `U`, the pair-sum
and pair-constant layers of its normal space are the spans of `moduleBasis 5` and `moduleBasis 13`,
respectively. Its pinned pair coordinates form the graph of the zero form.
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBinaryModule

local instance pinnedGraph_primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

set_option maxHeartbeats 2000000 in
/-- The actual rank-four outer normal subgroup has the K14 sum layer and
parity constant layer. Its graph in the fixed pinned chart has zero form. -/
theorem extraspecial_k14_pinned_graph_eq (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (hzero : E.zeroLiftTop = ⊤) (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true) :
    let W := F.normalSpace B hB
    E.pairSumLayer W = submoduleOfCodes (moduleBasis 5) ∧
      E.pairConstantLayer W = submoduleOfCodes (moduleBasis 13) ∧
      W.map (E.relabelBlocks pinnedToNative.symm).pairCoordinates = (ExtraspecialPairConfiguration.columnInclusion 0).range := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hKspace : E.normalSpace E.blockKernel le_rfl = submoduleOfCodes (moduleBasis 5) := by
    have hm : k14Masks.1 = moduleMask 5 := by decide +kernel
    apply SetLike.ext
    intro v
    obtain ⟨w,rfl⟩ := vector_surjective v
    rw [hK,hm,moduleMask,inMask_span,mem_submoduleOfCodes]
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hS : Stable ExtraspecialBlock.finBlock S := by
    rw [← htop]
    exact E.pairSumLayer_stable hW
  have hL : Stable ExtraspecialBlock.finBlock L := by
    rw [← htop]
    exact E.pairConstantLayer_stable hW
  have hD : binaryAugmentation ExtraspecialBlock.finBlock L ≤ D := by
    rw [← htop]
    exact E.augmentation_pairConstantLayer_le W
  have hP : ∀ a ∈ submoduleOfCodes (moduleBasis 5), ∀ b ∈ S, a*b ∈ D := by
    intro a ha b hb
    exact E.pair_product_mem_constant_augmentation W (hKspace.symm ▸ ha) hb
  have hd := F.normalGen_add_pair_augmentation_finrank E hU B hB
  have hwide : 4 + Module.finrank (ZMod 2) (binaryAugmentation ExtraspecialBlock.finBlock S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
    change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hd
    rw [htop] at hd
    omega
  obtain ⟨hs,hl⟩ := k14_layers_of_wide S L D hS hL hD hP hwide
  let P := E.relabelBlocks pinnedToNative.symm
  have hpzero : P.zeroLiftTop = ⊤ := E.zeroLiftTop_reindexBlocks _ hzero
  have hpTop : P.blockPerm.range = pinnedTop := by
    change (pinnedToNative.symm.permCongrHom.toMonoidHom.comp E.blockPerm).range = pinnedTop
    rw [MonoidHom.range_comp,htop]
    rfl
  have hpK : P.normalSpace P.blockKernel le_rfl = BinaryRankTenSplitRows.Extraspecial.innerKernel := by
    change (E.relabelBlocks pinnedToNative.symm).normalSpace _ le_rfl = _
    rw [E.normalSpace_top_reindexBlocks,hKspace]
    change (submoduleOfCodes (moduleBasis 5)).map pinnedCoordinateMap.toLinearMap = _
    rw [k14_map_pinned_sum,pinned_innerKernel_eq_sum_range]
  obtain ⟨_,hActors⟩ := P.extraspecial_parity_rows_of_zeroLiftTop hpzero
    (fun j => hpTop.symm ▸ common_regularTranslation_mem_pinnedTop j)
    (hpTop.symm ▸ extraspecial_generatorPerm_mem_pinnedTop 5)
    (hpTop.symm ▸ extraspecial_generatorPerm_mem_pinnedTop 6) hpK.ge
  have hpS : P.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range := by
    change (E.relabelBlocks pinnedToNative.symm).pairSumLayer W = _
    rw [E.pairSumLayer_reindexBlocks]
    change S.map pinnedCoordinateMap.toLinearMap = _
    rw [hs,k14_map_pinned_sum]
  have hpL : P.pairConstantLayer W = BinaryParityGraph.parity.ker := by
    change (E.relabelBlocks pinnedToNative.symm).pairConstantLayer W = _
    rw [E.pairConstantLayer_reindexBlocks]
    change L.map pinnedCoordinateMap.toLinearMap = _
    rw [hl,parity_map_pinned]
  exact ⟨hs,hl,F.extraspecial_inner_parity_graph_zero P hU B hB hrank hpS hpL hActors⟩

end Erdos1162.CyclicBlockCoordinates

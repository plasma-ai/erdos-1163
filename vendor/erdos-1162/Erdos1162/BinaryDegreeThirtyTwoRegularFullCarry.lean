module

public import Erdos1162.BinaryDegreeThirtyTwoRegularCarry
public import Erdos1162.BinaryRegularFullConstantRadical
public import Erdos1162.BinaryRegularOuterCarryLabels
public import Erdos1162.BinaryRegularFullConstantOrbitWitnesses
import Mathlib.Tactic

/-!
# Rank ten in the regular full-constant model

Suppose a 2-group has a transitive, non-elementary top on sixteen pair blocks, with a regular
eight-pair translation frame, zero-offset lifts and the specified regular inner kernel. For a proper
normal `N` with normal generation number at least nine, `ten_le_rank_of_regular_full_constant` gives
ambient rank at least ten if the normal space of `N ⊓ blockKernel` has the affine pair-sum shape and
passes the orbit test. `ten_le_rank_of_regular_full_constant_of_layers` gives the same conclusion
from a full pair-constant layer and a pair-sum layer equal to the inner kernel.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration RegularOuterCarry

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

/-- The regular full-constant model forces rank ten for the original proper
normal case once its exact original-action orbit test is supplied. -/
theorem ten_le_rank_of_regular_full_constant
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hState : (F.normalSpace (N ⊓ F.blockKernel) inf_le_right).map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
        (E.octetPointLabels.trans carryPointLabels).symm).toLinearMap = affinePairSumPointSpace)
    (hWitness : ∀ v : I → ZMod 2, v ∉ F.normalSpace (N ⊓ F.blockKernel) inf_le_right →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range
          (F.normalSpace (N ⊓ F.blockKernel) inf_le_right)) : 10 ≤ Group.rank U := by
  let e := E.octetPointLabels.trans carryPointLabels
  let F' := F.relabelBlocks e
  let B := N ⊓ F.blockKernel
  let hB : B ≤ F.blockKernel := inf_le_right
  let hB' : B ≤ F'.blockKernel := (F.top_ker_reindexBlocks e).symm ▸ hB
  let D := relativeBurnsideDenominator B
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hTop' : F'.blockPerm.range = affineFlipGeneratorGroup :=
    reindex_top_range_eq_affineFlipGeneratorGroup_of_canonical_top_kernel F E hzero hTop hInnerK
  have hState' : F'.normalSpace B hB' = affinePairSumPointSpace :=
    (F.normalSpace_reindexBlocks e B hB).trans hState
  have hLift (i : Fin 6) : ∃ u : U, F'.blockPerm u = affineFlipGeneratorPerm i :=
    F.exists_blockPerm_eq_affineFlipGeneratorPerm e hTop' i
  choose u hu using hLift
  have hGen : Subgroup.closure (Set.range fun i => F'.blockPerm.rangeRestrict (u i)) = ⊤ := by
    apply Subgroup.map_injective F'.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,← Set.range_comp,Subgroup.range_subtype]
    change Subgroup.closure (Set.range fun i => F'.blockPerm (u i)) = F'.blockPerm.range
    rw [funext hu]
    exact hTop'.symm
  let hDB' : D ≤ F'.blockKernel := (relativeBurnsideDenominator_le B).trans hB'
  have hRadical' : F'.normalSpace D hDB' = constantPairSumPointSpace := by
    have hS := F'.normalSpace_stable B hB'
    rw [hState'] at hS
    rw [F'.normalSpace_relativeDenominator_eq_augmentation B hB',hState']
    exact binaryAugmentation_affinePairSumPointSpace_eq_radical_of_generators
      (fun j => F'.blockPerm.rangeRestrict (u j)) (fun j q => by
        change F'.blockPerm (u j) q = _
        rw [hu]
        rfl) hGen hS
  have hRadical : A.map L.toLinearMap = constantPairSumPointSpace := by
    have h := F.normalSpace_reindexBlocks e D ((relativeBurnsideDenominator_le B).trans hB)
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hB] at h
    exact h.symm.trans hRadical'
  exact F.ten_le_rank_of_regular_outer_shape hcard hU hsq N hproper hnine e affineFlipGeneratorPerm
    (fun _ _ => rfl) hTop'.symm hWitness (Or.inr ⟨hState,hRadical⟩)

/-- The two full-constant layer equalities give the exact original-action
orbit and carry conditions for the rank-ten conclusion. -/
theorem ten_le_rank_of_regular_full_constant_of_layers
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hL : E.pairConstantLayer (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) = ⊤)
    (hS : E.pairSumLayer (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) =
      BinaryRankTenSplitRows.Regular.innerKernel) : 10 ≤ Group.rank U := by
  let W := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  obtain ⟨e,c,hc,he,hrow⟩ := exists_regular_xor_chart_with_row27_of_canonical_top_kernel E hTop hInnerK
  have hh : E.pairSumLayer W = E.normalSpace E.blockKernel le_rfl := hS.trans hInnerK.symm
  have hW := E.regular_full_constant_three_orbit_witnesses_of_row27 e c hc he W hL
    (by rw [hh]; exact hrow)
  have hState := map_carryPointCoordinates_eq_affinePairSumPointSpace_of_pair_layers E W hL hS
  exact F.ten_le_rank_of_regular_full_constant hcard hU hsq N hproper hnine E hzero hTop hInnerK hState hW

end Erdos1162.CyclicBlockCoordinates

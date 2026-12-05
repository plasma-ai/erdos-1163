module

public import Erdos1162.BlockKernelSaturation
public import Erdos1162.BinaryKernelThreeOrbitWitnesses
public import Erdos1162.BinaryPairReindexFlipSpace
public import Erdos1162.BinaryRegularOuterCarryOutsideSquare
import Mathlib.Tactic

/-!
# Rank ten from the regular outer kernel shapes

`ten_le_rank_of_regular_outer_shape` treats a 2-group `U` on sixteen pair blocks whose
non-elementary top has the six affine flip generators in a common numbering. For a proper normal `N`
with normal generation number at least nine, let `M` be the normal space of `N ⊓ blockKernel`. If
`M` and its augmentation have one of the regular parity-zero or full-constant shapes, and every
vector outside `M` has three top translates pairwise distinct modulo that augmentation, then `U` has
rank at least ten.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration RegularOuterCarry

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

/-- Both literal regular kernel shapes give the proper-normal rank saving.
The orbit test is in the original group and the carries use the original lifts. -/
theorem ten_le_rank_of_regular_outer_shape
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (e : I ≃ Fin 16) (g : Fin 6 → Perm (Fin 16)) (hg : ∀ j q, g j q = affineFlipGenerator j q)
    (hGen : Subgroup.closure (Set.range g) = (F.relabelBlocks e).blockPerm.range)
    (hWitness : ∀ v : I → ZMod 2, v ∉ F.normalSpace (N ⊓ F.blockKernel) inf_le_right →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range
          (F.normalSpace (N ⊓ F.blockKernel) inf_le_right))
    (hModel : let L := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap
      let M := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
      let R := binaryAugmentation F.blockPerm.range M
      ((M.map L = constantPairSumPointSpace ∧ R.map L = parityZeroPointRadical) ∨
      (M.map L = affinePairSumPointSpace ∧ R.map L = constantPairSumPointSpace))) : 10 ≤ Group.rank U := by
  by_contra! hlow
  obtain ⟨_,_,hIndex,_,_,hDen,hComm⟩ := F.normalGeneration_saturation_of_rank_le_nine
    hU inferInstance hsq hcard (by omega) N hproper hnine
  obtain ⟨hContains,hTwo⟩ := F.kernel_le_and_index_two_of_three_orbit_witnesses N hIndex hComm hWitness
  let F' := F.relabelBlocks e
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let L := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap
  have hK : F'.blockKernel = K := F.top_ker_reindexBlocks e
  have hK' : F'.blockKernel ≤ N := hK.symm ▸ hContains
  have hDenK : D = relativeBurnsideDenominator N ⊓ K := by
    rw [inf_of_le_right hContains] at hDen
    exact hDen
  have hDen' : relativeBurnsideDenominator F'.blockKernel = relativeBurnsideDenominator N ⊓ F'.blockKernel := by
    rw [hK]
    exact hDenK
  have hState' : F'.normalSpace F'.blockKernel le_rfl = (F.normalSpace K le_rfl).map L := by
    simpa only [hK] using F.normalSpace_reindexBlocks e K (show K ≤ F.blockKernel from le_rfl)
  have hRadical' : F'.normalSpace (relativeBurnsideDenominator F'.blockKernel) (relativeBurnsideDenominator_le _) =
      (binaryAugmentation F.blockPerm.range (F.normalSpace K le_rfl)).map L := by
    have h := F.normalSpace_reindexBlocks e D hDK
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl] at h
    simpa only [hK] using h
  have hGenLifts (j : Fin 6) : ∃ u : U, F'.blockPerm u = g j := by
    have h : g j ∈ F'.blockPerm.range := hGen ▸ Subgroup.subset_closure (Set.mem_range_self j)
    exact h
  choose u hu using hGenLifts
  have hTopGen : Subgroup.closure (Set.range fun j => F'.blockPerm.rangeRestrict (u j)) = ⊤ := by
    apply Subgroup.map_injective F'.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top,← Set.range_comp,Subgroup.range_subtype]
    change Subgroup.closure (Set.range fun j => F'.blockPerm (u j)) = F'.blockPerm.range
    rw [funext hu,hGen]
  rcases hModel with ⟨hM,hR⟩ | ⟨hM,hR⟩
  · have hS : F'.normalSpace F'.blockKernel le_rfl = constantPairSumPointSpace :=
      hState'.trans (by simpa only [inf_of_le_right hContains] using hM)
    have hD : F'.normalSpace (relativeBurnsideDenominator F'.blockKernel) (relativeBurnsideDenominator_le _) =
        parityZeroPointRadical := hRadical'.trans (by simpa only [inf_of_le_right hContains] using hR)
    have h := F'.normalGen_succ_le_rank_of_regular_outer_carry hU N hK' hTwo hDen' u
      (fun j q => by rw [hu,hg]) hTopGen (Or.inl ⟨hS,hD⟩)
    omega
  · have hS : F'.normalSpace F'.blockKernel le_rfl = affinePairSumPointSpace :=
      hState'.trans (by simpa only [inf_of_le_right hContains] using hM)
    have hD : F'.normalSpace (relativeBurnsideDenominator F'.blockKernel) (relativeBurnsideDenominator_le _) =
        constantPairSumPointSpace := hRadical'.trans (by simpa only [inf_of_le_right hContains] using hR)
    have h := F'.normalGen_succ_le_rank_of_regular_outer_carry hU N hK' hTwo hDen' u
      (fun j q => by rw [hu,hg]) hTopGen (Or.inr ⟨hS,hD⟩)
    omega

end Erdos1162.CyclicBlockCoordinates

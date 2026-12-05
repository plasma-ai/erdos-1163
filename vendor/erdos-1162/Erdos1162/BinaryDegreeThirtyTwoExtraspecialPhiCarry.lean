module

public import Erdos1162.BlockKernelSaturation
public import Erdos1162.BinaryKernelThreeOrbitWitnesses
public import Erdos1162.BinaryAugmentationCard
public import Erdos1162.BinaryPairReindexFlipSpace
public import Erdos1162.BinaryExtraspecialK14ActualWitness
public import Erdos1162.BinaryExtraspecialOuterCarryGeneration
public import Erdos1162.BinaryExtraspecialOuterCarryOutsideSquare
public import Erdos1162.BinaryExtraspecialOuterCarryPhysicalLayers
import Mathlib.Tactic

/-!
# Rank ten from the extraspecial phi-zero shape

`ten_le_rank_of_extraspecial_phi_zero` treats a 2-group on sixteen transitively permuted pair blocks
whose block top has an eight-block extraspecial frame with a zero-offset lift of its whole top and
K14 inner kernel space. If a proper normal subgroup `N` has normal generation number at least nine
and the physical layers of the normal space of `N ⊓ blockKernel` equal the K14 state, then the group
has rank at least ten.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

/-- The actual extraspecial phi-zero shape gives the rank-ten saving for a
proper rank-nine normal of the original action. -/
theorem ten_le_rank_of_extraspecial_phi_zero
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock)
    (hK : ∀ w : BitVec 8, vector w ∈ E.normalSpace E.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)
    (hPhi : (F.normalSpace (N ⊓ F.blockKernel) inf_le_right).map (ExtraspecialK14.physicalLayers E) =
      ExtraspecialK14.state) : 10 ≤ Group.rank U := by
  by_contra! hlow
  obtain ⟨_,_,hIndex,_,hHead,hDen,hComm⟩ := F.normalGeneration_saturation_of_rank_le_nine
    hU inferInstance hsq hcard (by omega) N hproper hnine
  let K := F.blockKernel
  let B := N ⊓ K
  let hBK : B ≤ K := inf_le_right
  let M := F.normalSpace B hBK
  let L := ExtraspecialK14.physicalLayers E
  let A := binaryAugmentation F.blockPerm.range M
  have hLi : Function.Injective L := ExtraspecialK14.physicalLayers_injective E
  have hMcard : Nat.card M = 1024 := by
    rw [Nat.card_congr (Submodule.equivMapOfInjective _ hLi M).toEquiv,hPhi,ExtraspecialK14.card_state]
  have hAcard : Nat.card A ≤ 64 := by
    have h := F.card_normalSpace_eq_pow_normalGen_mul_augmentation hU B hBK
    change Nat.card M = 2^normalGenerationNumber B * Nat.card A at h
    rw [hMcard,show normalGenerationNumber B = 4 from hHead] at h
    omega
  have hWitness := ExtraspecialK14.three_orbit_witnesses_of_state E hzero htop hK M hPhi hAcard
  obtain ⟨hKN,hTwo⟩ := F.kernel_le_and_index_two_of_three_orbit_witnesses N hIndex hComm hWitness
  have hBK' : B = K := inf_of_le_right hKN
  have hRadical : A.map L = ExtraspecialK14.radical :=
    ExtraspecialK14.map_augmentation_eq_radical_of_card_le E hzero htop hK M hPhi.ge hAcard
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  have hStateK : (F.normalSpace K le_rfl).map L = ExtraspecialK14.state := by
    change (F.normalSpace B hBK).map L = ExtraspecialK14.state at hPhi
    simpa only [hBK'] using hPhi
  have hRadicalK : (F.normalSpace D hDK).map L = ExtraspecialK14.radical := by
    change (binaryAugmentation F.blockPerm.range (F.normalSpace B hBK)).map L = _ at hRadical
    have hSpace : F.normalSpace B hBK = F.normalSpace K le_rfl := by simp only [hBK']
    rw [hSpace] at hRadical
    rw [F.normalSpace_relativeDenominator_eq_augmentation]
    exact hRadical
  let e := E.octetPointLabels
  let F' := F.relabelBlocks e
  have hKer : F'.blockKernel = K := F.top_ker_reindexBlocks e
  have hD' : relativeBurnsideDenominator F'.blockKernel = relativeBurnsideDenominator N ⊓ F'.blockKernel := by
    rw [hKer]
    change relativeBurnsideDenominator B = relativeBurnsideDenominator N ⊓ B at hDen
    simpa only [hBK'] using hDen
  have hproper' : N.map F'.blockPerm.rangeRestrict ≠ ⊤ := by
    intro hfull
    have hk : F'.blockPerm.rangeRestrict.ker ≤ N := by
      rw [MonoidHom.ker_rangeRestrict]
      change F'.blockKernel ≤ N
      exact hKer.symm ▸ hKN
    have h := N.index_map_eq F'.blockPerm.rangeRestrict_surjective hk
    rw [hfull,Subgroup.index_top,hTwo] at h
    omega
  have hgen := ExtraspecialOuterCarry.reindex_top_range_eq_closure_generators F E hzero htop hK
  have hState (k' : F'.blockKernel) : ExtraspecialOuterCarry.pointState (F'.displacement k') := by
    let k : K := ⟨k'.val,hKer ▸ k'.property⟩
    change ExtraspecialOuterCarry.pointState (E.octetPointCoordinates (F.displacement k))
    apply (ExtraspecialOuterCarry.pointState_iff_physicalLayers E _).mpr
    rw [← hStateK]
    exact Submodule.mem_map.mpr ⟨F.displacement k,⟨k,rfl⟩,rfl⟩
  have hRad (k' : F'.blockKernel) : ExtraspecialOuterCarry.pointRadical (F'.displacement k') ↔
      k'.val ∈ relativeBurnsideDenominator F'.blockKernel := by
    let k : K := ⟨k'.val,hKer ▸ k'.property⟩
    change ExtraspecialOuterCarry.pointRadical (E.octetPointCoordinates (F.displacement k)) ↔ _
    have hDK' : relativeBurnsideDenominator F'.blockKernel = D := congrArg relativeBurnsideDenominator hKer
    rw [ExtraspecialOuterCarry.pointRadical_iff_physicalLayers E,← hRadicalK,hDK']
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp h
      change L v = L (F.displacement k) at he
      rw [hLi he] at hv
      obtain ⟨d,hd⟩ := hv
      have hdk : (⟨d.val,hDK d.property⟩ : K) = k := F.displacementVector_injective (congrArg Multiplicative.ofAdd hd)
      have he' : d.val = k'.val := congrArg (fun v : K => v.val) hdk
      exact he' ▸ d.property
    · intro h
      exact Submodule.mem_map.mpr ⟨F.displacement k,⟨⟨k'.val,h⟩,rfl⟩,rfl⟩
  obtain ⟨u,hu,hs⟩ := F'.exists_outside_square_mem_relativeDenominator_of_extraspecial_outer_carry
    N hTwo hproper' hD' hgen.symm hState hRad
  have h := normalGen_succ_le_rank_of_index_two hU N hTwo hu hs
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.ten_le_rank_of_extraspecial_phi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ten_le_rank_of_extraspecial_phi_zero

end Erdos1162.CyclicBlockCoordinates

module

public import Erdos1162.BinaryDegreeThirtyTwoRegularCarry
public import Erdos1162.BinaryRegularParityZeroAugmentation
public import Erdos1162.BinaryRegularParityZeroOrbitOriginal
public import Erdos1162.BinaryRegularOuterCarryLabels
import Mathlib.Tactic

/-!
# Rank ten in the regular parity-zero model

`ten_le_rank_of_regular_parity_zero` treats a 2-group `U` with a transitive, non-elementary top on
sixteen pair blocks. In the inner eight-pair frame, assume the common regular translations generate
the top, every top element has a zero-offset lift, and the kernel normal space equals
`BinaryRankTenSplitRows.Regular.innerKernel`. If `N` is proper and normal in `U`, has normal
generation number at least nine, and the pair coordinates of the normal space of `N ⊓ blockKernel`
give the parity-zero state, then `U` has rank at least ten.
-/

public section

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration RegularOuterCarry
open BinaryRegularParityZeroOrbitWitness (carryRelabel carryRelabel_comp_layerCoordinateMap
  state state_comap_carryRelabel state_eq_carry_state)

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

/-- The regular parity-zero model forces rank ten for the original proper
normal case, with no extra augmentation or square conditions. -/
theorem ten_le_rank_of_regular_parity_zero
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (hTop : E.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation))
    (hInnerK : E.normalSpace E.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel)
    (hFlat : (F.normalSpace (N ⊓ F.blockKernel) inf_le_right).map E.pairCoordinates =
      BinaryRegularParityZeroOrbitWitness.state) : 10 ≤ Group.rank U := by
  let e := E.octetPointLabels.trans carryPointLabels
  let F' := F.relabelBlocks e
  let B := N ⊓ F.blockKernel
  let hB : B ≤ F.blockKernel := inf_le_right
  let hB' : B ≤ F'.blockKernel := (F.top_ker_reindexBlocks e).symm ▸ hB
  let D := relativeBurnsideDenominator B
  let M := F.normalSpace B hB
  let A := binaryAugmentation F.blockPerm.range M
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hL (v : I → ZMod 2) : L v = carryRelabel (E.octetPointCoordinates v) := rfl
  have hFlatIff (v : I → ZMod 2) : E.pairCoordinates v ∈ BinaryRegularParityZeroOrbitWitness.state ↔ v ∈ M := by
    rw [← hFlat]
    constructor
    · intro hv
      obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hv
      exact E.pairCoordinates_injective he ▸ hw
    · intro hv
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  have hStateIff (v : I → ZMod 2) : L v ∈ constantPairSumPointSpace ↔ v ∈ M := by
    rw [← hFlatIff v, hL, E.pairCoordinates_eq_layerCoordinateMap]
    change layerCoordinateMap (carryRelabel (E.octetPointCoordinates v)) ∈ constantPairSumSpace ↔ _
    rw [← state_eq_carry_state]
    change (layerCoordinateMap.comp carryRelabel) (E.octetPointCoordinates v) ∈ state ↔ _
    rw [← carryRelabel_comp_layerCoordinateMap]
    change layerCoordinateMap (E.octetPointCoordinates v) ∈ state.comap carryRelabel ↔ _
    rw [state_comap_carryRelabel]
  have hState : M.map L.toLinearMap = constantPairSumPointSpace := by
    ext w
    obtain ⟨v,rfl⟩ := L.surjective w
    rw [hStateIff]
    constructor
    · intro hv
      obtain ⟨u,hu,he⟩ := Submodule.mem_map.mp hv
      exact L.injective he ▸ hu
    · intro hv
      exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  have hTop' : F'.blockPerm.range = affineFlipGeneratorGroup :=
    reindex_top_range_eq_affineFlipGeneratorGroup_of_canonical_top_kernel F E hzero hTop hInnerK
  have hState' : F'.normalSpace B hB' = constantPairSumPointSpace :=
    (F.normalSpace_reindexBlocks e B hB).trans hState
  have hRadical' := normalSpace_relativeDenominator_eq_parityZeroPointRadical F' hTop' B hB' hState'
  have hRadical : A.map L.toLinearMap = parityZeroPointRadical := by
    have h := F.normalSpace_reindexBlocks e D ((relativeBurnsideDenominator_le B).trans hB)
    rw [F.normalSpace_relativeDenominator_eq_augmentation B hB] at h
    exact h.symm.trans hRadical'
  have hReg (i : Fin 3) : binaryCommonRegularTranslation i ∈ E.blockPerm.range := by
    rw [hTop]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  have hWitness (v : I → ZMod 2) (hv : v ∉ M) :
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j → shift (t i) v + shift (t j) v ∉ A := by
    obtain ⟨t,ht⟩ := E.exists_actual_parity_zero_three_orbit_witnesses hzero hReg hInnerK.ge v
      (fun he => hv ((hFlatIff _).mp he))
    refine ⟨t,fun i j hij hmem => ht i j hij ?_⟩
    apply (E.pairCoordinates_mem_radical_iff_point_radical _).mpr
    rw [← hL, ← hRadical]
    exact Submodule.mem_map.mpr ⟨_,hmem,rfl⟩
  exact F.ten_le_rank_of_regular_outer_shape hcard hU hsq N hproper hnine e affineFlipGeneratorPerm
    (fun j q => rfl) hTop'.symm hWitness (Or.inl ⟨hState,hRadical⟩)

/-- info: 'Erdos1162.CyclicBlockCoordinates.ten_le_rank_of_regular_parity_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ten_le_rank_of_regular_parity_zero

end Erdos1162.CyclicBlockCoordinates

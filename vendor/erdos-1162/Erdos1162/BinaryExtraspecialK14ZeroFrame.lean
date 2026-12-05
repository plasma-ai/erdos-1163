module

public import Erdos1162.BinaryPairFrameSplitAction
public import Erdos1162.BinaryDegreeSixteenRankSixTop
public import Erdos1162.BinaryExtraspecialK14Orientation
import Mathlib.Tactic

/-!
# Zero-offset reorientation in the extraspecial K14 case

`exists_zeroLiftTop_reorient_of_extraspecial_k14` shows that a 2-group of rank at least six with an
eight-block pair action whose top is the extraspecial block, whose kernel normal space is the K14
module and whose augmentation is the K14 augmentation admits a reorientation `F.reorient a` in which
every element of the top has a zero-offset lift.
-/

public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open ExtraspecialBinaryModule TreeSylowEight BinaryPermutationGeneration

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- An actual extraspecial rank-six pair action with the small kernel mask
admits a physical reorientation with zero-offset lifts for its full top. -/
theorem exists_zeroLiftTop_reorient_of_extraspecial_k14
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hM : ∀ w : BitVec 8, vector w ∈ F.normalSpace F.blockKernel le_rfl ↔ inMask k14Masks.1 w = true)
    (hAug : ∀ w : BitVec 8, vector w ∈ binaryAugmentation ExtraspecialBlock.finBlock
      (F.normalSpace F.blockKernel le_rfl) ↔ inMask k14Masks.2 w = true) :
    ∃ a : Fin 8 → ZMod 2, (F.reorient a).zeroLiftTop = ⊤ := by
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDker : D ≤ K := relativeBurnsideDenominator_le K
  let M := F.normalSpace K le_rfl
  let A := binaryAugmentation ExtraspecialBlock.finBlock M
  have hsq := F.exists_nontrivial_square_of_extraspecial_top (MulEquiv.subgroupCongr htop)
  have hD : D = relativeBurnsideDenominator (⊤ : Subgroup U) ⊓ K :=
    (F.nonelementary_top_rank_six_profile hU hrank hsq).2.2.1
  have hc : commutator U ≤ relativeBurnsideDenominator (⊤ : Subgroup U) :=
    commutator_le_relativeBurnsideDenominator ⊤ ⊤
  have hA : F.normalSpace D hDker = A := by
    change F.normalSpace D hDker = binaryAugmentation ExtraspecialBlock.finBlock M
    rw [← htop]
    exact F.normalSpace_relativeDenominator_eq_augmentation K le_rfl
  have hgen_mem (i : Fin 4) : action (word (carryGenerator i)) ∈ F.blockPerm.range := by
    rw [htop,← closure_carryGenerator_actions_eq_finBlock]
    exact Subgroup.subset_closure (Set.mem_range_self i)
  choose u hu using hgen_mem
  have hgen : Subgroup.closure (Set.range fun i : Fin 4 => F.blockPerm (u i)) = F.blockPerm.range := by
    rw [show (fun i => F.blockPerm (u i)) = (fun i => action (word (carryGenerator i))) from funext hu,
      closure_carryGenerator_actions_eq_finBlock,htop]
  let x : Fin 4 → Fin 8 → ZMod 2 := fun i => F.displacement (u i)
  have hs (i : Fin 4) : carryMaskMem k14Masks.1 (carryOffsets (squareLetters i) x) := by
    apply (carryMaskMem_iff hM).mpr
    rw [← F.bits_carrySquare u hu]
    exact ⟨⟨(u i)^2,F.top_square_mem_ker u hu i⟩,rfl⟩
  have hr (r : Fin 11) : carryMaskMem k14Masks.2 (carryOffsets (carryRelator r) x) := by
    apply (carryMaskMem_iff hAug).mpr
    change carryOffsets (carryRelator r) x ∈ A
    rw [← hA,← F.bits_carryRelator u hu]
    let a := evalCarryLetters u (carryRelator r)
    have ha : a ∈ D := by
      rw [hD]
      exact ⟨hc (evalCarryLetters_derived_mem_commutator u (extraspecialRelator r)),F.carryRelator_mem_ker u hu r⟩
    exact ⟨⟨a,ha⟩,rfl⟩
  obtain ⟨a,ha⟩ := k14_exists_source_orientation x hs hr
  let E := F.reorient a
  have htopE : E.blockPerm = F.blockPerm := F.top_reorient a
  have hkerE : E.blockKernel = F.blockKernel := F.moveBasePoints_blockKernel a
  have hspace : E.normalSpace E.blockKernel le_rfl = F.normalSpace F.blockKernel le_rfl := by
    have heq (B : Subgroup U) (hB : E.blockKernel = B) :
        E.normalSpace E.blockKernel le_rfl = E.normalSpace B hB.ge := by
      subst B
      rfl
    exact (heq F.blockKernel hkerE).trans (F.normalSpace_reorient a F.blockKernel le_rfl)
  refine ⟨a,E.zeroLiftTop_eq_top_of_lifts u ?_ ?_⟩
  · apply Subgroup.map_injective E.blockPerm.range.subtype_injective
    rw [MonoidHom.map_closure,Subgroup.map_top]
    change Subgroup.closure (E.blockPerm.range.subtype '' Set.range fun i => E.blockPerm.rangeRestrict (u i)) = _
    rw [← Set.range_comp,Subgroup.range_subtype]
    change Subgroup.closure (Set.range fun i => E.blockPerm (u i)) = E.blockPerm.range
    rwa [htopE]
  · intro i
    have h := (carryMaskMem_iff hM).mp (ha i)
    have hoff : E.displacement (u i) = x i + (fun j => a (bitAction (carryGenerator i) j)) - a := by
      funext j
      change (F.reorient a).displacement (u i) j = _
      rw [F.offset_reorient,hu i,action_word_eq_bitAction]
      change F.displacement (u i) j + a j + a (bitAction (carryGenerator i) j) =
        F.displacement (u i) j + a (bitAction (carryGenerator i) j) - a j
      rw [CharTwo.sub_eq_add,add_right_comm]
    change E.displacement (u i) ∈ E.normalSpace E.blockKernel le_rfl
    rw [hspace,hoff]
    exact h

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_zeroLiftTop_reorient_of_extraspecial_k14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_zeroLiftTop_reorient_of_extraspecial_k14

end Erdos1162.CyclicBlockCoordinates

module

public import Erdos1162.BinaryExtraspecialModuleClassification
public import Erdos1162.BinaryExtraspecialHeadTwoMasks
public import Erdos1162.BinaryKernelAugmentation

/-!
# Augmentations of stable extraspecial modules

For invariant subspaces of the binary permutation module of `finBlock` on eight points,
`augmentation_eq_submoduleOfCodes` identifies the augmentation with the span of the commutator codes
for the corresponding catalogue row. `exists_headTwoMasks` matches every such subspace of head
dimension two with one of three mask pairs. For each such subspace, `mem_of_large_fixing_group`
shows that any vector fixed modulo its augmentation by a subgroup of `finBlock` of order greater
than eight belongs to the subspace.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

def augmentationBasis (i : Fin 15) : List (BitVec 8) :=
  (radicalBasis i).map fun (w,a) => actWord w a ^^^ a

def augmentationMask (i : Fin 15) : BitVec 256 := spanMask (augmentationBasis i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem augmentationBasis_check (i : Fin 15) :
    ((radicalBasis i).all fun (w,a) => blockWordMask.testBit w.val &&
      inMask (moduleMask i) a) = true ∧
      (actionWords.all fun w => (moduleBasis i).all fun a =>
        inMask (augmentationMask i) (actWord w a ^^^ a)) = true := by
  revert i
  decide +kernel

private theorem vector_difference {g : finBlock} {w : Fin 128}
    (hg : g.val = TreeSylowEight.action (TreeSylowEight.word w)) (a : BitVec 8) :
    vector (actWord w a ^^^ a) = shift g⁻¹ (vector a) + vector a := by
  funext j
  rw [vector_xor,Pi.add_apply,Pi.add_apply,vector_actWord,shift_apply,inv_inv]
  change vector a (TreeSylowEight.action (TreeSylowEight.word w) j) + vector a j =
    vector a (g.val j) + vector a j
  rw [hg]

/-- The augmentation of a stable row is represented by its checked commutator basis. -/
theorem augmentation_eq_submoduleOfCodes (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (i : Fin 15) (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    binaryAugmentation finBlock M = submoduleOfCodes (augmentationBasis i) := by
  obtain ⟨hgen,hall⟩ := augmentationBasis_check i
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,m⟩,rfl⟩
    obtain ⟨w,hw,he⟩ := mem_finBlock_iff_exists_masked_word.mp (g⁻¹ : finBlock).property
    have hw' : w ∈ actionWords := List.mem_filter.mpr ⟨List.mem_finRange _,hw⟩
    let T : Module.End (ZMod 2) (Fin 8 → ZMod 2) := shift g + LinearMap.id
    have hword (a : BitVec 8) : vector (actWord w a ^^^ a) = T (vector a) := by
      rw [vector_difference he,inv_inv]
      rfl
    obtain ⟨b,hb⟩ := vector_surjective m.val
    have hb' := (inMask_span b _).mp ((hi b).mp (hb.symm ▸ m.property))
    change T m.val ∈ _
    rw [← hb]
    apply linearMap_codedSpan_mem _ T (moduleBasis i) ?_ b hb'
    intro a ha
    rw [← hword,mem_submoduleOfCodes,← inMask_span]
    exact List.all_eq_true.mp (List.all_eq_true.mp hall w hw') a ha
  · rintro _ ⟨a,ha,rfl⟩
    apply codedSpan_mem _ _ ?_ a ha
    intro b hb
    obtain ⟨⟨w,c⟩,hwc,rfl⟩ := List.mem_map.mp hb
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hgen (w,c) hwc)
    let g : finBlock := ⟨TreeSylowEight.action (TreeSylowEight.word w),
      mem_finBlock_iff_exists_masked_word.mpr ⟨w,h.1,rfl⟩⟩
    let m : M := ⟨vector c,(hi _).mpr h.2⟩
    exact Submodule.subset_span ⟨⟨g⁻¹,m⟩,(vector_difference (g := g) rfl c).symm⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem headTwo_rows_check (i : Fin 15) :
    (codedSpan (moduleBasis i)).Nodup ∧
      (codedSpan (augmentationBasis i)).Nodup ∧
      ((codedSpan (moduleBasis i)).length = 4 * (codedSpan (augmentationBasis i)).length →
        (moduleMask i,augmentationMask i) ∈ headTwoMasks) := by
  revert i
  decide +kernel

/-- Every stable subspace with head dimension two has one of the three checked mask pairs. -/
theorem exists_headTwoMasks (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) (hcard : Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M)) :
    ∃ row ∈ headTwoMasks,
      (∀ a : BitVec 8, vector a ∈ M ↔ inMask row.1 a = true) ∧
      (∀ a : BitVec 8, vector a ∈ binaryAugmentation finBlock M ↔ inMask row.2 a = true) := by
  obtain ⟨i,hi⟩ := exists_moduleMask M hM
  have hA := augmentation_eq_submoduleOfCodes M i hi
  have haug (a : BitVec 8) : vector a ∈ binaryAugmentation finBlock M ↔
      inMask (augmentationMask i) a = true := by
    rw [hA,mem_submoduleOfCodes,augmentationMask,inMask_span]
  obtain ⟨hnd,hndA,hrow⟩ := headTwo_rows_check i
  have hMcard := card_of_codedSpan M (moduleBasis i) hnd
    (fun a => (hi a).trans (inMask_span a _))
  have hAcard := card_of_codedSpan (binaryAugmentation finBlock M) (augmentationBasis i) hndA
    (fun a => (haug a).trans (inMask_span a _))
  exact ⟨(moduleMask i,augmentationMask i),hrow (hMcard ▸ hAcard ▸ hcard),hi,haug⟩

/-- A subgroup of order greater than eight cannot fix an outside vector modulo the augmentation
of a stable subspace with two-dimensional head. -/
theorem mem_of_large_fixing_group (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) (hcard : Nat.card M = 4 * Nat.card (binaryAugmentation finBlock M))
    (H : Subgroup (Equiv.Perm (Fin 8))) (hH : H ≤ finBlock) (hlarge : 8 < Nat.card H)
    (v : Fin 8 → ZMod 2)
    (hfix : ∀ g : H, (fun i => v (g.val i) + v i) ∈ binaryAugmentation finBlock M) :
    v ∈ M := by
  obtain ⟨a,rfl⟩ := vector_surjective v
  obtain ⟨row,hrow,hm,ha⟩ := exists_headTwoMasks M hM hcard
  by_contra hnot
  have hout : inMask row.1 a = false := Bool.eq_false_iff.mpr (fun h => hnot ((hm a).mpr h))
  have hle := card_le_fixingWords_length H hH (binaryAugmentation finBlock M : Set _) row.2 a ha hfix
  have hbound := hle.trans (fixingWords_length_le_eight_of_headTwoMasks a row hrow hout)
  omega

end Erdos1162.ExtraspecialBinaryModule

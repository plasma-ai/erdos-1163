module

public import Erdos1162.InnerOrderThirtyTwoAxis
public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.BinaryExtraspecialPairProducts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Head-rank exclusion for the nonextraspecial order-32 top

Computes the ranks of the nineteen stable axes and their lower augmentation subspaces for the
subgroup with mask `canonicalMask`, with product witnesses for the five axes exceeding their
augmentation rank by two. For a 2-group `U` with block coordinates on sixteen pairs whose block
image has eight-block coordinates with top the canonical order-32 group,
`no_four_head_of_canonical_order_thirty_two` shows that the inner block kernel cannot have normal
generation number at least two while the outer block kernel has at least four.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.InnerOrderThirtyTwo

open BinaryPermutationGeneration ExtraspecialBinaryModule TreeSylowEight

private abbrev V := Fin 8 → ZMod 2
private noncomputable abbrev dim (M : Submodule (ZMod 2) V) := Module.finrank (ZMod 2) M

private def rankAxis (i : Fin 19) : ℕ := (axisBasis i).length

private def lowerAugBasis (i : Fin 19) : List (BitVec 8) :=
  (augmentationWitnesses i).map fun (w,v) => actWord w v ^^^ v

private def rankAug (i : Fin 19) : ℕ := (lowerAugBasis i).length

private def lowerAug (i : Fin 19) : Submodule (ZMod 2) V := submoduleOfCodes (lowerAugBasis i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem lowerAug_check (i : Fin 19) :
    ((augmentationWitnesses i).all fun (w,v) =>
      canonicalMask.getLsbD w.val && inMask (axisMask i) v) = true ∧
    (codedSpan (axisBasis i)).Nodup ∧ (codedSpan (lowerAugBasis i)).Nodup ∧
    rankAxis i ≤ rankAug i + 2 := by
  revert i
  decide +kernel

private def headTwoAxis (i : Fin 5) : Fin 19 := ![8,13,14,15,16] i

private theorem headTwoAxis_complete (i : Fin 19) (hi : rankAxis i = rankAug i + 2) :
    ∃ j, headTwoAxis j = i := by
  revert i
  decide +kernel

private def innerWitness (i : Fin 5) : BitVec 8 := ![15,6,5,3,3] i

private def sumWitness (i : Fin 5) : BitVec 8 := ![51,6,5,3,3] i

private theorem productWitness_mem (i : Fin 5) :
    inMask (axisMask (headTwoAxis i)) (innerWitness i) = true ∧
      inMask (axisMask (headTwoAxis i)) (sumWitness i) = true := by
  revert i
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem productWitness_outside_augmentation (j s l : Fin 5) :
    inMask (spanMask (lowerAugBasis (headTwoAxis l))) (innerWitness j &&& sumWitness s) = false := by
  revert j s l
  decide +kernel

private theorem codedSpan_length (L : List (BitVec 8)) :
    (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    change (codedSpan t ++ (codedSpan t).map (a ^^^ ·)).length = 2^(t.length+1)
    rw [List.length_append,List.length_map,ih,pow_succ]
    omega

private theorem finrank_of_codes (M : Submodule (ZMod 2) V) (L : List (BitVec 8))
    (hL : (codedSpan L).Nodup) (hM : ∀ a, vector a ∈ M ↔ a ∈ codedSpan L) :
    dim M = L.length := by
  have h := card_of_codedSpan M L hL hM
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

private theorem finrank_of_axisMask (M : Submodule (ZMod 2) V) (i : Fin 19)
    (hM : ∀ a, vector a ∈ M ↔ inMask (axisMask i) a = true) : dim M = rankAxis i :=
  finrank_of_codes M _ (lowerAug_check i).2.1 (fun a => (hM a).trans (inMask_span a _))

private theorem finrank_lowerAug (i : Fin 19) : dim (lowerAug i) = rankAug i :=
  finrank_of_codes (lowerAug i) _ (lowerAug_check i).2.2.1 (mem_submoduleOfCodes _)

private theorem lowerAug_le_augmentation {H : Subgroup Element}
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (M : Submodule (ZMod 2) V) (i : Fin 19)
    (hM : ∀ a, vector a ∈ M ↔ inMask (axisMask i) a = true) :
    lowerAug i ≤ binaryAugmentation (H.map elementPermutation) M := by
  rintro _ ⟨a,ha,rfl⟩
  apply codedSpan_mem _ _ ?_ a ha
  intro x hx
  obtain ⟨⟨w,v⟩,hwv,rfl⟩ := List.mem_map.mp hx
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (lowerAug_check i).1 (w,v) hwv)
  let g : H.map elementPermutation := ⟨elementPermutation ⟨w⟩,⟨_,word_mem_of_bit hm w h.1,rfl⟩⟩
  rw [vector_xor,vector_actWord_eq_shift g w rfl v]
  exact Submodule.subset_span ⟨⟨g⁻¹,⟨vector v,(hM v).mpr h.2⟩⟩,rfl⟩

private theorem no_joint_head_four {H : Subgroup Element}
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (J S L D : Submodule (ZMod 2) V)
    (hJ : Stable (H.map elementPermutation) J) (hS : Stable (H.map elementPermutation) S)
    (hL : Stable (H.map elementPermutation) L)
    (hAug : binaryAugmentation (H.map elementPermutation) L ≤ D)
    (hProd : ∀ a ∈ J, ∀ b ∈ S, a*b ∈ D)
    (hTwo : dim (binaryAugmentation (H.map elementPermutation) J) + 2 ≤ dim J)
    (hFour : 4 + dim (binaryAugmentation (H.map elementPermutation) S) + dim D ≤ dim S + dim L) :
    False := by
  obtain ⟨j,hj⟩ := exists_axisMask hm J hJ
  obtain ⟨s,hs⟩ := exists_axisMask hm S hS
  obtain ⟨l,hl⟩ := exists_axisMask hm L hL
  have hj₀ := finrank_of_axisMask J j hj
  have hs₀ := finrank_of_axisMask S s hs
  have hl₀ := finrank_of_axisMask L l hl
  have hJcap := Submodule.finrank_mono (lowerAug_le_augmentation hm J j hj)
  have hScap := Submodule.finrank_mono (lowerAug_le_augmentation hm S s hs)
  have hLcap := (lowerAug_le_augmentation hm L l hl).trans hAug
  have hLdim := Submodule.finrank_mono hLcap
  change dim (lowerAug j) ≤ dim (binaryAugmentation (H.map elementPermutation) J) at hJcap
  change dim (lowerAug s) ≤ dim (binaryAugmentation (H.map elementPermutation) S) at hScap
  change dim (lowerAug l) ≤ dim D at hLdim
  rw [finrank_lowerAug] at hJcap hScap hLdim
  rw [hj₀] at hTwo
  rw [hs₀,hl₀] at hFour
  have hJle := (lowerAug_check j).2.2.2
  have hSle := (lowerAug_check s).2.2.2
  have hLle := (lowerAug_check l).2.2.2
  obtain ⟨i,hi⟩ := headTwoAxis_complete j (by omega)
  obtain ⟨p,hp⟩ := headTwoAxis_complete s (by omega)
  obtain ⟨q,hq⟩ := headTwoAxis_complete l (by omega)
  have hD : lowerAug l = D := Submodule.eq_of_le_of_finrank_eq hLcap (by
    change dim (lowerAug l) = dim D
    rw [finrank_lowerAug]
    omega)
  have haJ : vector (innerWitness i) ∈ J :=
    (hj _).mpr (hi ▸ (productWitness_mem i).1)
  have hbS : vector (sumWitness p) ∈ S :=
    (hs _).mpr (hp ▸ (productWitness_mem p).2)
  have hmem : vector (innerWitness i &&& sumWitness p) ∈ lowerAug l := by
    rw [vector_and,hD]
    exact hProd _ haJ _ hbS
  have htest := (inMask_span _ _).mpr ((mem_submoduleOfCodes _ _).mp hmem)
  have hfalse := productWitness_outside_augmentation i p q
  rw [hq,htest] at hfalse
  contradiction

end Erdos1162.InnerOrderThirtyTwo

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration InnerOrderThirtyTwo TreeSylowEight

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

/-- The remaining order-thirty-two top cannot support both the actual inner
kernel of normal rank two and the outer kernel of normal rank four. -/
theorem no_four_head_of_canonical_order_thirty_two
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) {H : Subgroup Element} (htop : E.blockPerm.range = H.map elementPermutation)
    (hm : IndexTwoCensus.members H = maskRow canonicalMask)
    (hTwo : 2 ≤ normalGenerationNumber E.blockKernel) (hFour : 4 ≤ normalGenerationNumber F.blockKernel) : False := by
  let W := F.normalSpace F.blockKernel le_rfl
  let J := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable _ _
  have hJ : Stable (H.map elementPermutation) J := htop ▸ E.normalSpace_stable _ _
  have hS : Stable (H.map elementPermutation) S := htop ▸ E.pairSumLayer_stable hW
  have hL : Stable (H.map elementPermutation) L := htop ▸ E.pairConstantLayer_stable hW
  apply no_joint_head_four hm J S L D hJ hS hL
  · rw [← htop]
    exact E.augmentation_pairConstantLayer_le W
  · intro a ha b hb
    exact E.pair_product_mem_constant_augmentation W ha hb
  · rw [← htop]
    change Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range J) + 2 ≤
      Module.finrank (ZMod 2) J
    have he := E.normalGen_add_finrank_augmentation
      (hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective) E.blockKernel le_rfl
    change normalGenerationNumber E.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range J) =
      Module.finrank (ZMod 2) J at he
    omega
  · rw [← htop]
    change 4 + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L
    have he := F.normalGen_add_pair_augmentation_finrank E hU F.blockKernel le_rfl
    change normalGenerationNumber F.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at he
    omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.no_four_head_of_canonical_order_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_four_head_of_canonical_order_thirty_two

end Erdos1162.CyclicBlockCoordinates

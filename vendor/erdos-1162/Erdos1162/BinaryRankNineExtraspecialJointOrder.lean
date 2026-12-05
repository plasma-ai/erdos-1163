module

public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.BinaryExtraspecialPairProducts
public import Erdos1162.BinaryExtraspecialNormalFAxisCheck
public import Erdos1162.BinaryExtraspecialTopSaturation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Joint kernel dimension over an extraspecial inner top

Bounds the joint dimension of `finBlock`-stable binary layers under augmentation, product and
dimension hypotheses (`joint_dimension_of_four_head`). For a 2-group with sixteen outer pair blocks,
an outer kernel needing at least four ambient normal generators and an eight-block inner top
containing `finBlock`, let `j` and `w` be the inner and outer kernel flip-space dimensions. Then
`j ≤ 4` and `j + w ≤ 14`, with `j = 3` and `w ≤ 10` if the inner kernel needs at least two ambient
normal generators (`joint_kernel_dimension_of_extraspecial_inner_subgroup`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

namespace ExtraspecialBinaryModule

open BinaryPermutationGeneration ExtraspecialBlock

private abbrev V := Fin 8 → ZMod 2
private noncomputable abbrev dim (M : Submodule (ZMod 2) V) := Module.finrank (ZMod 2) M

private def rowDim (j : Fin 15) : ℕ := (moduleBasis j).length

private def rowAugDim (j : Fin 15) : ℕ := (augmentationBasis j).length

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

private theorem finrank_matches_row (M : Submodule (ZMod 2) V) (i : Fin 15)
    (hM : ∀ a, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    dim M = rowDim i ∧ dim (binaryAugmentation finBlock M) = rowAugDim i := by
  obtain ⟨hn,hna⟩ := axis_codedSpan_nodup i
  refine ⟨finrank_of_codes M _ hn (fun a => (hM a).trans (inMask_span a _)),?_⟩
  apply finrank_of_codes _ _ hna
  intro a
  rw [augmentation_eq_submoduleOfCodes M i hM,mem_submoduleOfCodes]

private theorem row_head_le_two (i : Fin 15) : rowDim i ≤ rowAugDim i+2 := by
  revert i
  decide +kernel

private def headTwoIndex (i : Fin 3) : Fin 15 := ![5,9,13] i

private theorem headTwoIndex_complete (i : Fin 15) (hi : rowDim i = rowAugDim i+2) :
    ∃ j, headTwoIndex j = i := by
  revert i
  decide +kernel

private def productsInAugmentation (j s l : Fin 15) : Bool :=
  (moduleBasis j).all fun a => (moduleBasis s).all fun b =>
    inMask (augmentationMask l) (a &&& b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem joint_dimension_check (j : Fin 15) (s l : Fin 3)
    (hp : productsInAugmentation j (headTwoIndex s) (headTwoIndex l) = true) :
    rowDim j ≤ 4 ∧ rowDim j + rowDim (headTwoIndex s) + rowDim (headTwoIndex l) ≤ 14 ∧
    (rowAugDim j + 2 ≤ rowDim j →
      rowDim j = 3 ∧ rowDim (headTwoIndex s) + rowDim (headTwoIndex l) ≤ 10) := by
  revert j s l
  decide +kernel

/-- Four generators in the original kernel force both pair layers to have
extraspecial head two. Their products with the inner flips bound the joint dimension. -/
theorem joint_dimension_of_four_head
    (J S L D : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hJ : Stable finBlock J) (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hAug : binaryAugmentation finBlock L ≤ D)
    (hProd : ∀ a ∈ J, ∀ b ∈ S, a*b ∈ D)
    (hFour : 4 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L) :
    Module.finrank (ZMod 2) J ≤ 4 ∧ Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤ 14 ∧
      (Module.finrank (ZMod 2) (binaryAugmentation finBlock J) + 2 ≤ Module.finrank (ZMod 2) J →
        Module.finrank (ZMod 2) J = 3 ∧ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤ 10) := by
  obtain ⟨j,hj⟩ := exists_moduleMask J hJ
  obtain ⟨s,hs⟩ := exists_moduleMask S hS
  obtain ⟨l,hl⟩ := exists_moduleMask L hL
  obtain ⟨hj₀,hj₁⟩ := finrank_matches_row J j hj
  obtain ⟨hs₀,hs₁⟩ := finrank_matches_row S s hs
  obtain ⟨hl₀,hl₁⟩ := finrank_matches_row L l hl
  have hdim := Submodule.finrank_mono hAug
  change 4 + dim (binaryAugmentation finBlock S) + dim D ≤ dim S + dim L at hFour
  change dim (binaryAugmentation finBlock L) ≤ dim D at hdim
  rw [hs₀,hs₁,hl₀] at hFour
  rw [hl₁] at hdim
  have hSle := row_head_le_two s
  have hLle := row_head_le_two l
  obtain ⟨p,hp⟩ := headTwoIndex_complete s (by omega)
  obtain ⟨q,hq⟩ := headTwoIndex_complete l (by omega)
  have hD : binaryAugmentation finBlock L = D :=
    Submodule.eq_of_le_of_finrank_eq hAug (by
      change dim (binaryAugmentation finBlock L) = dim D
      rw [hl₁]
      omega)
  have htest : productsInAugmentation j s l = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have haJ := (hj a).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan ha))
    have hbS := (hs b).mpr ((inMask_span _ _).mpr (basis_mem_codedSpan hb))
    have hmem : vector (a &&& b) ∈ binaryAugmentation finBlock L := by
      rw [vector_and,hD]
      exact hProd _ haJ _ hbS
    rw [augmentation_eq_submoduleOfCodes L l hl,mem_submoduleOfCodes] at hmem
    exact (inMask_span _ _).mpr hmem
  change dim J ≤ 4 ∧ dim J + dim S + dim L ≤ 14 ∧
    (dim (binaryAugmentation finBlock J) + 2 ≤ dim J → dim J = 3 ∧ dim S + dim L ≤ 10)
  rw [hj₀,hj₁,hs₀,hl₀,← hp,← hq]
  exact joint_dimension_check j p q (by rwa [hp,hq])

end ExtraspecialBinaryModule

namespace CyclicBlockCoordinates

open BinaryPermutationGeneration ExtraspecialBinaryModule ExtraspecialBlock

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))

private theorem stable_finBlock_of_le {T : Subgroup (Perm (Fin 8))}
    (hT : finBlock ≤ T) {M : Submodule (ZMod 2) (Fin 8 → ZMod 2)} (hM : Stable T M) :
    Stable finBlock M :=
  fun g v hv => hM ⟨g.val,hT g.property⟩ v hv

private theorem augmentation_finBlock_le_of_le {T : Subgroup (Perm (Fin 8))}
    (hT : finBlock ≤ T) (M : Submodule (ZMod 2) (Fin 8 → ZMod 2)) :
    binaryAugmentation finBlock M ≤ binaryAugmentation T M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,v⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨⟨g.val,hT g.property⟩,v⟩,rfl⟩

/-- The actual inner flip space and outer kernel retain a joint dimension
bound when the inner top contains the extraspecial permutation group. -/
theorem joint_kernel_dimension_of_extraspecial_inner_subgroup
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (hT : finBlock ≤ E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel) :
    let j := Module.finrank (ZMod 2) (E.normalSpace E.blockKernel le_rfl)
    let w := Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl)
    j ≤ 4 ∧ j+w ≤ 14 ∧
      (2 ≤ normalGenerationNumber E.blockKernel → j = 3 ∧ w ≤ 10) := by
  let W := F.normalSpace F.blockKernel le_rfl
  let J := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable _ _
  have hJ : Stable finBlock J := stable_finBlock_of_le hT (E.normalSpace_stable _ _)
  have hS : Stable finBlock S := stable_finBlock_of_le hT (E.pairSumLayer_stable hW)
  have hL : Stable finBlock L := stable_finBlock_of_le hT (E.pairConstantLayer_stable hW)
  have hAug : binaryAugmentation finBlock L ≤ D :=
    (augmentation_finBlock_le_of_le hT L).trans (E.augmentation_pairConstantLayer_le W)
  have hProd (a) (ha : a ∈ J) (b) (hb : b ∈ S) : a*b ∈ D :=
    E.pair_product_mem_constant_augmentation W ha hb
  have hExact := F.normalGen_add_pair_augmentation_finrank E hU F.blockKernel le_rfl
  have hSdim := Submodule.finrank_mono (augmentation_finBlock_le_of_le hT S)
  obtain ⟨hj,hdim,hsmall⟩ := joint_dimension_of_four_head J S L D hJ hS hL hAug hProd (by
    change normalGenerationNumber F.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hExact
    omega)
  change Module.finrank (ZMod 2) J ≤ 4 ∧
    Module.finrank (ZMod 2) J + Module.finrank (ZMod 2) W ≤ 14 ∧ _
  have hWdim := E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  change Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hWdim
  rw [hWdim]
  refine ⟨hj,by omega,fun h => hsmall ?_⟩
  have hInner := F.blockPerm.rangeRestrict_surjective
  have hJdim := E.normalGen_add_finrank_augmentation
    (hU.of_surjective F.blockPerm.rangeRestrict hInner) E.blockKernel le_rfl
  have hAugJ := Submodule.finrank_mono (augmentation_finBlock_le_of_le hT J)
  change normalGenerationNumber E.blockKernel + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range J) =
    Module.finrank (ZMod 2) J at hJdim
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.joint_kernel_dimension_of_extraspecial_inner_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms joint_kernel_dimension_of_extraspecial_inner_subgroup

end CyclicBlockCoordinates

end Erdos1162

module

public import Erdos1162.BinaryExtraspecialK14Layers
public import Erdos1162.BinaryPairAugmentationLayers
import all Erdos1162.BinaryExtraspecialK14Layers
import Mathlib.Tactic

/-!
# Head-three layers over the extraspecial K14 inner kernel

For the extraspecial action on eight points, each invariant binary subspace has augmentation
codimension at most two, and the unique invariant subspace of order eight is K14. Every normal
subgroup of the outer 2-group contained in its pair kernel needs at most four normal generators
(`normalGen_le_four_of_inner_extraspecial`). When the inner kernel has order eight and such a
subgroup needs at least three normal generators, its normal space has dimension at most eleven, or
dimension thirteen with pair-sum layer spanned by `moduleBasis 9` and full pair-constant layer.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def extraProducts (i j : Fin 15) : List (BitVec 8 × BitVec 8) :=
  if i = 9 ∧ j = 13 then [(15,85),(51,85)]
  else if i = 13 ∧ j = 14 then [(15,17)]
  else []

private def displacementWords (i j : Fin 15) : List (BitVec 8) :=
  augmentationBasis j ++ (extraProducts i j).map (fun ab => ab.1 &&& ab.2)

private def compatible (i j : Fin 15) : Bool :=
  (moduleBasis 5).all fun a => (moduleBasis i).all fun b => inMask (moduleMask j) (a &&& b)

private theorem extraProducts_check : ∀ i j : Fin 15,
    (extraProducts i j).all (fun ab => inMask (moduleMask 5) ab.1 &&
      inMask (moduleMask i) ab.2) = true := by
  decide +kernel

private theorem displacementWords_nodup (i j : Fin 15) :
    (codedSpan (displacementWords i j)).Nodup := by
  by_cases h₁ : i = 9 ∧ j = 13
  · obtain ⟨rfl,rfl⟩ := h₁
    decide +kernel
  by_cases h₂ : i = 13 ∧ j = 14
  · obtain ⟨rfl,rfl⟩ := h₂
    decide +kernel
  simpa only [displacementWords, extraProducts, h₁, h₂, ite_false, List.map_nil, List.append_nil]
    using (catalogue_check j).2.1

set_option maxHeartbeats 10000000 in
private theorem large_head_three_check : ∀ i j : Fin 15,
    12 ≤ (moduleBasis i).length + (moduleBasis j).length →
    compatible i j = true →
    3 + (augmentationBasis i).length + (displacementWords i j).length ≤
      (moduleBasis i).length + (moduleBasis j).length →
    i = 9 ∧ j = 14 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem displacementWords_le
    (D : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (i j : Fin 15)
    (hAug : submoduleOfCodes (augmentationBasis j) ≤ D)
    (hprod : ∀ a ∈ submoduleOfCodes (moduleBasis 5),
      ∀ b ∈ submoduleOfCodes (moduleBasis i), a*b ∈ D) :
    submoduleOfCodes (displacementWords i j) ≤ D := by
  rintro v ⟨a,ha,rfl⟩
  apply codedSpan_mem D _ ?_ a ha
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hAug ((mem_submoduleOfCodes _ _).mpr (basis_mem_codedSpan hb))
  · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hb
    have hxy' := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp (extraProducts_check i j) (x,y) hxy)
    rw [vector_and]
    exact hprod _ ((mem_submoduleOfCodes _ _).mpr ((inMask_span _ _).mp hxy'.1))
      _ ((mem_submoduleOfCodes _ _).mpr ((inMask_span _ _).mp hxy'.2))

/-- A head-three space of dimension at least twelve over K14 has the
five-dimensional sum layer and all pair constants. -/
theorem k14_large_head_three_layers (S L D : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ submoduleOfCodes (moduleBasis 5), ∀ b ∈ S, a*b ∈ L ∧ a*b ∈ D)
    (hlarge : 12 ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L)
    (hhead : 3 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) +
      Module.finrank (ZMod 2) D ≤ Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L) :
    S = submoduleOfCodes (moduleBasis 9) ∧ L = ⊤ := by
  obtain ⟨i,hi⟩ := exists_moduleMask S hS
  obtain ⟨j,hj⟩ := exists_moduleMask L hL
  have hSi := catalogue_eq S i hi
  have hLj := catalogue_eq L j hj
  have hAS := augmentation_eq_submoduleOfCodes S i hi
  have hAL := augmentation_eq_submoduleOfCodes L j hj
  have hcomp : compatible i j = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    have Ha := (mem_submoduleOfCodes (moduleBasis 5) a).mpr (basis_mem_codedSpan ha)
    have Hb : vector b ∈ S := hSi.symm ▸
      (mem_submoduleOfCodes (moduleBasis i) b).mpr (basis_mem_codedSpan hb)
    exact (hj _).mp (vector_and a b ▸ (hproducts _ Ha _ Hb).1)
  have hDle : submoduleOfCodes (displacementWords i j) ≤ D :=
    displacementWords_le D i j (hAL ▸ hD)
      (fun a ha b hb => (hproducts a ha b (hSi.symm ▸ hb)).2)
  have hDimD := Submodule.finrank_mono hDle
  rw [rank_submoduleOfCodes _ (displacementWords_nodup i j)] at hDimD
  have hDimS : Module.finrank (ZMod 2) S = (moduleBasis i).length := by
    rw [hSi, rank_submoduleOfCodes _ (catalogue_check i).1]
  have hDimL : Module.finrank (ZMod 2) L = (moduleBasis j).length := by
    rw [hLj, rank_submoduleOfCodes _ (catalogue_check j).1]
  have hDimAS : Module.finrank (ZMod 2) (binaryAugmentation finBlock S) =
      (augmentationBasis i).length := by
    rw [hAS, rank_submoduleOfCodes _ (catalogue_check i).2.1]
  rw [hDimS,hDimL] at hlarge
  rw [hDimS,hDimL,hDimAS] at hhead
  obtain ⟨rfl,rfl⟩ := large_head_three_check i j hlarge hcomp (by omega)
  refine ⟨hSi, Submodule.eq_top_of_finrank_eq ?_⟩
  rw [hDimL]
  simp [moduleBasis]

private theorem three_dimensional_row : ∀ i : Fin 15, (moduleBasis i).length = 3 → i = 5 := by
  decide +kernel

/-- In the actual extraspecial labels the eight-element inner kernel is K14. -/
theorem eq_k14_of_stable_card_eight (K : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hK : Stable finBlock K) (hCard : Nat.card K = 8) :
    K = submoduleOfCodes (moduleBasis 5) := by
  obtain ⟨i,hi⟩ := exists_moduleMask K hK
  rw [catalogue_eq K i hi]
  have hd := rank_submoduleOfCodes (moduleBasis i) (catalogue_check i).1
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [hCard,Nat.card_zmod,catalogue_eq K i hi,hd] at hc
  have hei : (moduleBasis i).length = 3 :=
    (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) hc.symm
  rw [three_dimensional_row i hei]

/-- Every stable eight-point subspace under the extraspecial top has
augmentation codimension at most two. -/
theorem finrank_le_augmentation_add_two (M : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hM : Stable finBlock M) :
    Module.finrank (ZMod 2) M ≤ Module.finrank (ZMod 2) (binaryAugmentation finBlock M) + 2 := by
  obtain ⟨i,hi⟩ := exists_moduleMask M hM
  obtain ⟨hMnd,hAnd,hcard⟩ := catalogue_check i
  rw [augmentation_eq_submoduleOfCodes M i hi, catalogue_eq M i hi,
    rank_submoduleOfCodes _ hMnd, rank_submoduleOfCodes _ hAnd]
  exact hcard

end Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBlock ExtraspecialBinaryModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- An extraspecial inner top allows at most four normal generators for
every actual normal subgroup contained in the outer pair kernel. -/
theorem normalGen_le_four_of_inner_extraspecial
    (hU : IsPGroup 2 U) (hTop : E.blockPerm.range = finBlock)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 4 := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW := F.normalSpace_stable B hB
  have hS : Stable finBlock S := by rw [← hTop]; exact E.pairSumLayer_stable hW
  have hL : Stable finBlock L := by rw [← hTop]; exact E.pairConstantLayer_stable hW
  have hs := finrank_le_augmentation_add_two S hS
  have hl := finrank_le_augmentation_add_two L hL
  rw [← hTop] at hs hl
  have hp : Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range L) ≤
      Module.finrank (ZMod 2) D :=
    Submodule.finrank_mono (E.augmentation_pairConstantLayer_le W)
  have hEq := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hEq
  omega

/-- In the actual K14 frame a head-three normal submodule either has
dimension at most eleven or has the exact thirteen-dimensional layers. -/
theorem inner_extraspecial_k14_head_three_layers
    (hU : IsPGroup 2 U) (hTop : E.blockPerm.range = finBlock) (hCard : Nat.card E.blockKernel = 8)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hhead : 3 ≤ normalGenerationNumber B) :
    let W := F.normalSpace B hB
    Module.finrank (ZMod 2) W ≤ 11 ∨
      E.pairSumLayer W = submoduleOfCodes (moduleBasis 9) ∧
      E.pairConstantLayer W = ⊤ ∧ Module.finrank (ZMod 2) W = 13 := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  change Module.finrank (ZMod 2) W ≤ 11 ∨
    S = submoduleOfCodes (moduleBasis 9) ∧ L = ⊤ ∧ Module.finrank (ZMod 2) W = 13
  by_cases hsmall : Module.finrank (ZMod 2) W ≤ 11
  · exact Or.inl hsmall
  have hW := F.normalSpace_stable B hB
  have hS : Stable finBlock S := by rw [← hTop]; exact E.pairSumLayer_stable hW
  have hL : Stable finBlock L := by rw [← hTop]; exact E.pairConstantLayer_stable hW
  have hK : E.normalSpace E.blockKernel le_rfl = submoduleOfCodes (moduleBasis 5) :=
    eq_k14_of_stable_card_eight _ (hTop ▸ E.normalSpace_stable E.blockKernel le_rfl)
      ((E.card_normalSpace_eq E.blockKernel le_rfl).trans hCard)
  have hAug : binaryAugmentation finBlock L ≤ D := by
    rw [← hTop]
    exact E.augmentation_pairConstantLayer_le W
  have hp (a : Fin 8 → ZMod 2) (ha : a ∈ submoduleOfCodes (moduleBasis 5))
      (b : Fin 8 → ZMod 2) (hb : b ∈ S) : a*b ∈ L ∧ a*b ∈ D :=
    ⟨E.pair_product_mem_constant_layer W hW (hK.symm ▸ ha) hb,
      E.pair_product_mem_constant_augmentation W (hK.symm ▸ ha) hb⟩
  have hEq := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hEq
  rw [hTop] at hEq
  have hdW : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L :=
    E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  obtain ⟨hSum,hLow⟩ := k14_large_head_three_layers S L D hS hL hAug hp (by omega) (by omega)
  refine Or.inr ⟨hSum,hLow,?_⟩
  rw [hdW,hSum,hLow,finrank_top, Module.finrank_pi, Fintype.card_fin,
    rank_submoduleOfCodes _ (catalogue_check 9).1]
  decide +kernel

/-- info: 'Erdos1162.CyclicBlockCoordinates.inner_extraspecial_k14_head_three_layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inner_extraspecial_k14_head_three_layers

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_le_four_of_inner_extraspecial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_four_of_inner_extraspecial

end Erdos1162.CyclicBlockCoordinates

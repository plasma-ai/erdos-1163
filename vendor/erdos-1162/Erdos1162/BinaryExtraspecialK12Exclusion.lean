module

public import Erdos1162.BinaryExtraspecialPairProducts
public import Erdos1162.BinaryPairAugmentationLayers
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-!
# Head at most two over extraspecial inner kernels of order 64 or 128

For extraspecial-stable eight-point spaces `K,S,L` with `|K| = 64` or `128`, suppose
`aug(L) ≤ D ≤ L` and `D` contains all pointwise products from `K` and `S`. Then
`pair_layer_head_le_two_of_large_kernel` gives `dim S + dim L ≤ 2 + dim aug(S) + dim D`, where `aug`
denotes binary augmentation. For either inner kernel order, every normal subgroup of the outer
2-group contained in its block kernel has normal generation number at most two.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Erdos1162.ExtraspecialBinaryModule

open ExtraspecialBlock BinaryPermutationGeneration

private theorem codedSpan_length (L : List (BitVec 8)) : (codedSpan L).length = 2^L.length := by
  induction L with
  | nil => decide
  | cons a L ih => simp [codedSpan,ih,pow_succ,Nat.mul_two]

private theorem rank_submoduleOfCodes (L : List (BitVec 8)) (hnd : (codedSpan L).Nodup) :
    Module.finrank (ZMod 2) (submoduleOfCodes L) = L.length := by
  have h := card_of_codedSpan (submoduleOfCodes L) L hnd (mem_submoduleOfCodes L)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,codedSpan_length] at h
  exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))) h

private theorem catalogue_eq (M : Submodule (ZMod 2) BinaryEightRows) (i : Fin 15)
    (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    M = submoduleOfCodes (moduleBasis i) := by
  ext v
  obtain ⟨a,rfl⟩ := vector_surjective v
  rw [hi,moduleMask,inMask_span,mem_submoduleOfCodes]

private def noDuplicateWords (seen : BitVec 256) : List (BitVec 8) → Bool
  | [] => true
  | a :: t => !inMask seen a && noDuplicateWords (seen ||| maskOf [a]) t

private theorem noDuplicateWords_sound (L : List (BitVec 8)) (seen : BitVec 256)
    (h : noDuplicateWords seen L = true) :
    L.Nodup ∧ ∀ a ∈ L, inMask seen a = false := by
  induction L generalizing seen with
  | nil => simp
  | cons a t ih =>
    simp only [noDuplicateWords,Bool.and_eq_true] at h
    obtain ⟨ht,htail⟩ := ih _ h.2
    have hseen (b : BitVec 8) (hb : b ∈ t) :
        (inMask seen b || inMask (maskOf [a]) b) = false := by
      simpa only [inMask,BitVec.getLsbD_or] using htail b hb
    refine ⟨List.nodup_cons.mpr ⟨fun ha => ?_,ht⟩,?_⟩
    · have ha' := (inMask_ofList a [a]).mpr List.mem_cons_self
      exact Bool.noConfusion (ha'.symm.trans (Bool.or_eq_false_iff.mp (hseen a ha)).2)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · cases he : inMask seen b <;> simp_all
      · exact (Bool.or_eq_false_iff.mp (hseen b hb)).1

private theorem catalogue_nodup (i : Fin 15) :
    (codedSpan (moduleBasis i)).Nodup ∧ (codedSpan (augmentationBasis i)).Nodup := by
  have h : ∀ j : Fin 15,
      noDuplicateWords 0 (codedSpan (moduleBasis j)) = true ∧
        noDuplicateWords 0 (codedSpan (augmentationBasis j)) = true := by
    decide +kernel
  exact ⟨(noDuplicateWords_sound _ _ (h i).1).1,(noDuplicateWords_sound _ _ (h i).2).1⟩

private def productWords (k i : Fin 15) : List (BitVec 8) :=
  (moduleBasis k).flatMap fun a => (moduleBasis i).map (a &&& ·)

private def extendBasis (state : List (BitVec 8) × List (BitVec 8)) (a : BitVec 8) :
    List (BitVec 8) × List (BitVec 8) :=
  if state.2.contains a then state else (a :: state.1,state.2 ++ state.2.map (a ^^^ ·))

/-- The rank needed from products when the constant-layer augmentation alone is too small. -/
private def productFloor (k i : Fin 15) : ℕ :=
  if i.val = 5 ∨ i.val = 9 ∨ i.val = 13 then 8
  else if i.val = 1 ∨ i.val + 8 = k.val then 6 else 0

/-- Retain independent products up to the required rank. -/
private def productBasis (k i : Fin 15) : List (BitVec 8) :=
  if productFloor k i = 0 then []
  else ((productWords k i).foldl extendBasis ([],[0])).1.take (productFloor k i)

set_option maxHeartbeats 3000000 in
private theorem productBasis_checked : ∀ k i : Fin 15, ((moduleBasis k).length = 6 ∨ (moduleBasis k).length = 7) →
    productFloor k i ≤ (productBasis k i).length ∧
      noDuplicateWords 0 (codedSpan (productBasis k i)) = true ∧
      ((productBasis k i).all fun a => (productWords k i).contains a) = true := by
  decide +kernel

private def compatible (k i j : Fin 15) : Prop :=
  let L := codedSpan (moduleBasis j)
  ((productWords k i).all fun a => L.contains a) = true

set_option maxHeartbeats 3000000 in
private theorem layerRank_checked : ∀ k i j : Fin 15, ((moduleBasis k).length = 6 ∨ (moduleBasis k).length = 7) →
    compatible k i j →
    (moduleBasis i).length + (moduleBasis j).length ≤
      2 + (augmentationBasis i).length + max (augmentationBasis j).length (productFloor k i) := by
  unfold compatible
  decide +kernel

/-- The extraspecial inner flip spaces of orders 64 and 128 force head at most two in the two layers. -/
theorem pair_layer_head_le_two_of_large_kernel
    (K S L D : Submodule (ZMod 2) BinaryEightRows)
    (hK : Stable finBlock K) (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hKcard : Nat.card K = 64 ∨ Nat.card K = 128) (hDL : D ≤ L) (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ D) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤
      2 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D := by
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨i,hi⟩ := exists_moduleMask S hS
  obtain ⟨j,hj⟩ := exists_moduleMask L hL
  have hKe := catalogue_eq K k hk
  have hSe := catalogue_eq S i hi
  have hLe := catalogue_eq L j hj
  have hAS := augmentation_eq_submoduleOfCodes S i hi
  have hAL := augmentation_eq_submoduleOfCodes L j hj
  have hkl : (moduleBasis k).length = 6 ∨ (moduleBasis k).length = 7 := by
    rw [hKe,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod,
      rank_submoduleOfCodes _ (catalogue_nodup k).1] at hKcard
    have hinj := Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    exact hKcard.elim (fun h => Or.inl (hinj (show 2^_ = 2^6 from h)))
      (fun h => Or.inr (hinj (show 2^_ = 2^7 from h)))
  have hword (a : BitVec 8) (ha : a ∈ productWords k i) : vector a ∈ D := by
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    rw [vector_and]
    apply hproducts
    · rw [hKe,mem_submoduleOfCodes]
      exact basis_mem_codedSpan hx
    · rw [hSe,mem_submoduleOfCodes]
      exact basis_mem_codedSpan hy
  have hcompat : compatible k i j :=
    List.all_eq_true.mpr fun a ha => List.contains_iff_mem.mpr
      ((inMask_span a _).mp ((hj a).mp (hDL (hword a ha))))
  obtain ⟨hfloor,hcheck,hselected⟩ := productBasis_checked k i hkl
  have hnd := (noDuplicateWords_sound _ _ hcheck).1
  have hPD : submoduleOfCodes (productBasis k i) ≤ D := by
    rintro _ ⟨a,ha,rfl⟩
    exact codedSpan_mem D _ (fun b hb =>
      hword b (List.contains_iff_mem.mp (List.all_eq_true.mp hselected b hb))) a ha
  have hprodRank := Submodule.finrank_mono hPD
  rw [rank_submoduleOfCodes _ hnd] at hprodRank
  have haugRank := Submodule.finrank_mono hD
  rw [hAL,rank_submoduleOfCodes _ (catalogue_nodup j).2] at haugRank
  rw [hAS,hSe,hLe,rank_submoduleOfCodes _ (catalogue_nodup i).1,
    rank_submoduleOfCodes _ (catalogue_nodup j).1,rank_submoduleOfCodes _ (catalogue_nodup i).2]
  exact (layerRank_checked k i j hkl hcompat).trans (Nat.add_le_add_left
    (max_le haugRank (hfloor.trans hprodRank)) _)

/-- The order-64 case of the extraspecial pair layer bound. -/
theorem pair_layer_head_le_two_of_kernel_card_64
    (K S L D : Submodule (ZMod 2) BinaryEightRows)
    (hK : Stable finBlock K) (hS : Stable finBlock S) (hL : Stable finBlock L)
    (hKcard : Nat.card K = 64) (hDL : D ≤ L) (hD : binaryAugmentation finBlock L ≤ D)
    (hproducts : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ D) :
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤
      2 + Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D :=
  pair_layer_head_le_two_of_large_kernel K S L D hK hS hL (Or.inl hKcard) hDL hD hproducts

end Erdos1162.ExtraspecialBinaryModule

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryPermutationGeneration ExtraspecialBlock ExtraspecialBinaryModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- An extraspecial inner action with 64 or 128 kernel elements bounds the
normal generation of each outer flip subgroup by two. -/
theorem normalGen_le_two_of_inner_extraspecial_large_kernel (hU : IsPGroup 2 U)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 64 ∨ Nat.card E.blockKernel = 128)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 2 := by
  let W := F.normalSpace B hB
  let K := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let D := E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)
  have hW : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hK : Stable finBlock K := by
    rw [← hTop]
    exact E.normalSpace_stable E.blockKernel le_rfl
  have hS : Stable finBlock S := by
    rw [← hTop]
    exact E.pairSumLayer_stable hW
  have hL : Stable finBlock L := by
    rw [← hTop]
    exact E.pairConstantLayer_stable hW
  have hDL : D ≤ L := by
    apply Submodule.comap_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨g,v⟩,rfl⟩
    exact W.add_mem (hW g _ v.property) v.property
  have hD : binaryAugmentation finBlock L ≤ D := by
    rw [← hTop]
    exact E.augmentation_pairConstantLayer_le W
  have hproducts : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ D :=
    fun _ ha _ hb => E.pair_product_mem_constant_augmentation W ha hb
  have hKcard' : Nat.card K = 64 ∨ Nat.card K = 128 :=
    (E.card_normalSpace_eq E.blockKernel le_rfl).symm ▸ hKcard
  have hdim := pair_layer_head_le_two_of_large_kernel K S L D hK hS hL hKcard' hDL hD hproducts
  have h := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at h
  rw [hTop] at h
  let d := Module.finrank (ZMod 2) (binaryAugmentation finBlock S) + Module.finrank (ZMod 2) D
  have hh : normalGenerationNumber B + d = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
    simpa only [d,Nat.add_assoc] using h
  have hbound : Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L ≤ 2 + d := by
    simpa only [d,Nat.add_assoc] using hdim
  exact Nat.le_of_add_le_add_right (hh.trans_le hbound)

/-- The K12 inner action bounds the outer normal head by two. -/
theorem normalGen_le_two_of_inner_extraspecial_k12 (hU : IsPGroup 2 U)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 64)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 2 :=
  F.normalGen_le_two_of_inner_extraspecial_large_kernel E hU hTop (Or.inl hKcard) B hB

/-- The order-128 parity inner action bounds the outer normal head by two. -/
theorem normalGen_le_two_of_inner_extraspecial_parity (hU : IsPGroup 2 U)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 128)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) : normalGenerationNumber B ≤ 2 :=
  F.normalGen_le_two_of_inner_extraspecial_large_kernel E hU hTop (Or.inr hKcard) B hB

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_le_two_of_inner_extraspecial_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_two_of_inner_extraspecial_parity

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_le_two_of_inner_extraspecial_k12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_two_of_inner_extraspecial_k12

end Erdos1162.CyclicBlockCoordinates

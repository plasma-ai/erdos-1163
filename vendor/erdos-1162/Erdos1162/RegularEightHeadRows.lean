module

public import Erdos1162.RegularEightPairProducts
public import Erdos1162.BinaryDegreeSixteenRankSixTop
public import Erdos1162.ElementaryEightAugmentationChart
public import Erdos1162.ElementaryEightSaturation

/-!
# Head rows 27 and 45 of the regular eight-point top

In pair coordinates on eight blocks, row 45 of `regularRows` puts every two-support flip in the
block kernel's flip space (`regular_top_pairs_of_head_row45`). For a `2`-group `U` of rank at least
six with elementary transitive top, a `U`-stable subspace of `X → ZMod 2` requiring more than three
generators under `U` forces row 27 in the regular label chart
(`regular_top_head_row27_of_not_generated_three`). With elementary transitive top, row 27 gives
`|U| = 128` (`regular_top_card_eq_128_of_head_row27`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration ElementaryEightModule Equiv MulAction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem row45_mask_contains_pairs : ∀ i j : BitVec 3,
    maskHas (regularRows 45).mask (encode (Pi.single i 1 + Pi.single j 1)) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem row27_mask_card : (maskFinset (regularRows 27).mask).card = 16 := by
  decide +kernel

private theorem elementaryEightLabelMap_single (e : Fin 8 ≃ BitVec 3) (i : Fin 8) :
    elementaryEightLabelMap e (Pi.single i 1) = Pi.single (e i) 1 := by
  funext j
  change (Pi.single i 1 : Fin 8 → ZMod 2) (e.symm j) = (Pi.single (e i) 1 : BitVec 3 → ZMod 2) j
  by_cases h : j = e i
  · subst j
    simp
  · have h' : e.symm j ≠ i := by
      intro he
      exact h ((e.apply_symm_apply j).symm.trans (congrArg e he))
    simp [h,h']

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- Every literal two-support flip occurs when the actual kernel has row 45
in any given regular label chart. -/
theorem regular_top_pairs_of_head_row45 (e : Fin 8 ≃ BitVec 3)
    (hrow : ∀ v, maskHas (regularRows 45).mask v ↔
      decode v ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (i j : Fin 8) :
    Pi.single i 1 + Pi.single j 1 ∈ F.normalSpace F.blockKernel le_rfl := by
  let L := elementaryEightLabelMap e
  let w : Fin 8 → ZMod 2 := Pi.single i 1 + Pi.single j 1
  have hv : L w = Pi.single (e i) 1 + Pi.single (e j) 1 := by
    change elementaryEightLabelMap e (Pi.single i 1 + Pi.single j 1) = _
    rw [map_add,elementaryEightLabelMap_single,elementaryEightLabelMap_single]
  have h := (hrow _).mp (row45_mask_contains_pairs (e i) (e j))
  rw [decode_encode,← hv] at h
  obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp h
  change L a = L w at he
  change w ∈ F.normalSpace F.blockKernel le_rfl
  rw [← L.injective he]
  exact ha

/-- At source rank six, a stable four-seed witness forces the actual elementary
kernel to have row 27 in the chosen regular label chart. -/
theorem regular_top_head_row27_of_not_generated_three
    [Finite X] [IsPretransitive F.blockPerm.range (Fin 8)] (hU : IsPGroup 2 U)
    (hrank : 6 ≤ Group.rank U) (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M)
    (hwide : ¬ Generated U M 3) :
    ∀ v, maskHas (regularRows 27).mask v ↔
      decode v ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap := by
  obtain ⟨hKrank,_,_⟩ := F.regular_top_rank_six_profile hU hrank hsq
  let K := F.blockKernel
  let D := relativeBurnsideDenominator K
  let hDK : D ≤ K := relativeBurnsideDenominator_le K
  let L := elementaryEightLabelMap e
  let V := F.normalSpace K le_rfl
  let W := V.map L.toLinearMap
  have hW : ElementaryEightModule.Stable W :=
    elementaryEightLabelMap_stable e c hc he (F.normalSpace_stable K le_rfl)
  have hAug : (F.normalSpace D hDK).map L.toLinearMap = ElementaryEightModule.augmentation W := by
    change (F.normalSpace (relativeBurnsideDenominator K) hDK).map L.toLinearMap = _
    rw [F.normalSpace_relativeDenominator_eq_augmentation K le_rfl]
    exact elementaryEightLabelMap_augmentation e c hc he V
  have hHead : Nat.card W = 8*Nat.card (ElementaryEightModule.augmentation W) := by
    have hIdx := relativeBurnside_relIndex_eq_pow_normalGen hU K
    change normalGenerationNumber K = 3 at hKrank
    rw [hKrank] at hIdx
    change D.relIndex K = 8 at hIdx
    have hSize := D.relIndex_mul_card K
    rw [hIdx,inf_of_le_left hDK] at hSize
    rw [← hAug,← Nat.card_congr (L.submoduleMap V).toEquiv,
      ← Nat.card_congr (L.submoduleMap (F.normalSpace D hDK)).toEquiv,
      F.card_normalSpace_eq K le_rfl,F.card_normalSpace_eq D hDK]
    exact hSize.symm
  obtain ⟨i,hi,hrow⟩ := ElementaryEightModule.head_three_rows W hW hHead
  rcases hi with rfl | rfl
  · exact hrow
  · exact (hwide (F.generated_le_three_of_elementary_eight_top_with_pairs hsq
      (fun i j _ => F.regular_top_pairs_of_head_row45 e hrow i j) M hM)).elim

/-- Row 27 has sixteen actual kernel elements and the elementary top has eight. -/
theorem regular_top_card_eq_128_of_head_row27
    [IsPretransitive F.blockPerm.range (Fin 8)] (hsq : ∀ g : U, (F.blockPerm g)^2 = 1)
    (e : Fin 8 ≃ BitVec 3)
    (hrow : ∀ v, maskHas (regularRows 27).mask v ↔
      decode v ∈ (F.normalSpace F.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    Nat.card U = 128 := by
  have hK : Nat.card F.blockKernel = 16 := by
    rw [← F.card_normalSpace_eq F.blockKernel le_rfl,
      Nat.card_congr ((elementaryEightLabelMap e).submoduleMap (F.normalSpace F.blockKernel le_rfl)).toEquiv]
    exact (card_mask_matches hrow).symm.trans row27_mask_card
  rw [← Subgroup.card_ker_mul_card_range F.blockPerm,hK,F.card_top_eq_eight_of_elementary hsq]

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular_top_head_row27_of_not_generated_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_top_head_row27_of_not_generated_three

/-- info: 'Erdos1162.CyclicBlockCoordinates.regular_top_card_eq_128_of_head_row27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_top_card_eq_128_of_head_row27

end Erdos1162.CyclicBlockCoordinates

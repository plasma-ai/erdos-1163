module

public import Erdos1162.BinaryDegreeThirtyTwoExtraspecialPhiCarry
public import Erdos1162.BinaryDegreeThirtyTwoRegularParityCarry
public import Erdos1162.BinaryDegreeThirtyTwoRegularFullCarry
public import Erdos1162.ElementarySixteenBlockNormalGeneration
public import Erdos1162.BinaryInnerWidthFourZeroFrame
public import Erdos1162.BinaryExtraspecialActualPinnedGraph
public import Erdos1162.BinaryExtraspecialK14GraphTransport
public import Erdos1162.BinaryRegularParityZeroGraphBridge
public import Erdos1162.BinaryRegularPinnedLayers
public import Erdos1162.BinaryRankTenInnerFrames
public import Erdos1162.BinaryRegularOuterCarryLabels
import Erdos1162.NumberedGroup
import Mathlib.Tactic

/-!
# Excess classification in degree thirty-two

`ten_le_rank_of_nonelementary_top_of_proper_rank_nine` gives rank at least ten for a 2-group with a
transitive, non-elementary top on sixteen pair blocks and a proper normal subgroup needing at least
nine normal generators. `ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo` gives
the same rank bound from such a subgroup in any transitive permutation 2-group of degree 32.
`BinaryNormalF.excessClassificationAtDegree_thirtyTwo` shows that if a normal subgroup of a
transitive degree-32 permutation `2`-group needs more than eight ambient normal generators, the
group has excess one or two; in the excess-one case, only the whole group needs more than eight.
-/

public section

open Equiv MulAction

namespace Erdos1162

open BinaryPermutationGeneration

namespace CyclicBlockCoordinates

/-- The proper rank-nine normal saving in the non-elementary top case. The
actual saturated intersection is retained through the three possible shapes. -/
theorem ten_le_rank_of_nonelementary_top_of_proper_rank_nine
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hsq : ¬ ∀ u : U, (F.blockPerm u)^2 = 1)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N) : 10 ≤ Group.rank U := by
  by_contra! hlow
  obtain ⟨_,_,_,hTopRank,hHead,_,_⟩ := F.normalGeneration_saturation_of_rank_le_nine
    hU inferInstance hsq hcard (by omega) N hproper hnine
  let B := N ⊓ F.blockKernel
  let hB : B ≤ F.blockKernel := inf_le_right
  let W := F.normalSpace B hB
  have hFour : 4 ≤ normalGenerationNumber B := hHead.ge
  have hM : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hWide : ¬ Generated F.blockPerm.range W 3 := by
    intro h
    have hBsmall := F.normalGen_le_of_top_module_seeds B hB h
    omega
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  obtain ⟨E,hzero,hshape⟩ := exists_inner_width_four_zero_frame F.blockPerm.range hT hcard hTopRank W hM hWide
  rcases hshape with ⟨e,c,hc,he,hrow⟩ | ⟨hTop,hK⟩
  · let P := E.relabelBlocks (regularCommonRelabel e)
    have hLabel : regularCommonRelabel e = e.trans RegularOuterCarry.physicalBlockLabels := by
      have h : regularCommonXorLabel.symm = RegularOuterCarry.physicalBlockLabels := by
        apply Equiv.ext
        decide +kernel
      unfold regularCommonRelabel
      rw [h]
    have hPzero : P.zeroLiftTop = ⊤ :=
      RegularOuterCarry.reindex_zeroLiftTop_eq_top E (regularCommonRelabel e) hzero
    have hPtop : P.blockPerm.range = Subgroup.closure (Set.range binaryCommonRegularTranslation) := by
      change (E.relabelBlocks (regularCommonRelabel e)).blockPerm.range = _
      rw [hLabel]
      exact RegularOuterCarry.reindex_top_eq_of_xor_chart E e c hc he
    have hPK : P.normalSpace P.blockKernel le_rfl = BinaryRankTenSplitRows.Regular.innerKernel := by
      change (E.relabelBlocks (regularCommonRelabel e)).normalSpace _ le_rfl = _
      simp only [hLabel]
      exact RegularOuterCarry.reindex_normalSpace_eq_of_row27 E e hrow
    obtain ⟨_,hLayers⟩ := F.regular_inner_layers_at_pinned_frame E hzero e c hc he hrow hU B hB hFour
    rcases hLayers with ⟨hL,hS⟩ | ⟨hL,hS,hActors⟩
    · exact (not_le_of_gt hlow) (F.ten_le_rank_of_regular_full_constant_of_layers
        hcard hU hsq N hproper hnine P hPzero hPtop hPK hL (hS.trans hPK))
    · have hGraph := F.regular_inner_parity_graph_zero P hU B hB hFour hS hL hActors
      rw [BinaryRegularParityZeroGraphBridge.Regular.columnInclusion_zero_range_eq_state] at hGraph
      exact (not_le_of_gt hlow) (F.ten_le_rank_of_regular_parity_zero
        hcard hU hsq N hproper hnine P hPzero hPtop hPK hGraph)
  · obtain ⟨hS,hL,hGraph⟩ := F.extraspecial_k14_pinned_graph_eq E hU B hB hFour hzero hTop hK
    have hState := ExtraspecialK14.map_physicalLayers_eq_state_of_pinned_zero_graph E W hS hL hGraph
    exact (not_le_of_gt hlow) (F.ten_le_rank_of_extraspecial_phi_zero
      hcard hU hsq N hproper hnine E hzero hTop hK hState)

end CyclicBlockCoordinates

/-- A proper normal subgroup needing nine normal generators forces rank at least ten
in a transitive binary permutation group of degree thirty-two. -/
theorem ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo
    {X : Type*} [Finite X] (U : Subgroup (Perm X)) [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hX : Nat.card X = 32)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hnine : 9 ≤ normalGenerationNumber N) :
    10 ≤ Group.rank U := by
  let e := Finite.equivFinOfCardEq hX
  let φ := numberedGroupEquiv U e
  let V := numberedGroup U e
  let M := N.map φ.toMonoidHom
  let : M.Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hM : M ≠ ⊤ := fun h =>
    hproper (φ.mapSubgroup.injective (h.trans (Subgroup.map_equiv_top φ).symm))
  have hgen : 9 ≤ normalGenerationNumber M := (normalGenerationNumber_map_equiv φ N).symm ▸ hnine
  let : IsPretransitive V (Fin 32) := isPretransitive_numberedGroup_iff.mpr inferInstance
  have hV := hU.of_equiv φ
  obtain ⟨F,hF⟩ := exists_transitive_binary_frame_fin V hV 16 (by decide) (by simp)
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  rw [Group.rank_congr φ]
  by_cases hsq : ∀ v : V, (F.blockPerm v)^2 = 1
  · exact F.ten_le_rank_of_nine_le_normalGenerationNumber_of_elementary_sixteen
      hV (Nat.card_fin 16) hsq M hM hgen
  · exact F.ten_le_rank_of_nonelementary_top_of_proper_rank_nine
      (Nat.card_fin 16) hV hsq M hM hgen

/-- Exact degree-thirty-two excess classification for all literal normal subgroups: the
degree-thirty-two case of Proposition 5.3(i) of Roney-Dougal and Tracey. -/
theorem BinaryNormalF.excessClassificationAtDegree_thirtyTwo : BinaryNormalF.ExcessClassificationAtDegree 32 := by
  intro G hG htrans hhigh
  let : IsPretransitive G (Fin 32) := ⟨htrans⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  have hquarter : ((32 : ℕ) : ℝ) / 4 = 8 := by norm_num
  have htop := normalGenerationNumber_top_eq_rank (G := G)
  have hceiling (V : Subgroup G) [V.Normal] : normalGenerationNumber V ≤ 10 := by
    simpa only [Nat.card_fin] using normalGenerationNumber_le_card_div_four_add_two hG inferInstance V
  have hsave (V : Subgroup G) [V.Normal] (hproper : V ≠ ⊤)
      (hgen : 8 < normalGenerationNumber V) : 10 ≤ Group.rank G :=
    ten_le_rank_of_nine_le_normalGenerationNumber_of_card_eq_thirtyTwo
      G hG (Nat.card_fin 32) V hproper hgen
  have hlarge (V : Subgroup G) [V.Normal] (hgen : 8 < normalGenerationNumber V) :
      normalGenerationNumber V ≤ Group.rank G := by
    by_cases hV : V = ⊤
    · rw [hV,htop]
    · exact (hceiling V).trans (hsave V hV hgen)
  have hrankLower : 9 ≤ Group.rank G := by
    obtain ⟨V,hV,hgen⟩ := hhigh
    let : V.Normal := hV
    rw [hquarter] at hgen
    have hgen' : 8 < normalGenerationNumber V := by exact_mod_cast hgen
    exact hgen'.trans_le (hlarge V hgen')
  have hrankUpper : Group.rank G ≤ 10 := htop ▸ hceiling ⊤
  let i := Group.rank G - 8
  have hi : i = 1 ∨ i = 2 := by dsimp [i]; omega
  have hrank : Group.rank G = 8 + i := by dsimp [i]; omega
  have hreal : (Group.rank G : ℝ) = ((32 : ℕ) : ℝ) / 4 + (i : ℝ) := by
    rw [hquarter]
    exact_mod_cast hrank
  refine ⟨i,hi,⟨⟨⊤,inferInstance,htop ▸ hreal⟩,?_⟩,by decide +kernel,?_,
    fun _ => Or.inr (Or.inr rfl)⟩
  · intro V hV
    let : V.Normal := hV
    rw [← hreal]
    have hle : normalGenerationNumber V ≤ Group.rank G := by
      by_cases hgen : 8 < normalGenerationNumber V
      · exact hlarge V hgen
      · omega
    exact_mod_cast hle
  · intro hone V hV hgen
    let : V.Normal := hV
    by_contra hproper
    rw [hquarter] at hgen
    have hgen' : 8 < normalGenerationNumber V := by exact_mod_cast hgen
    have hten := hsave V hproper hgen'
    omega

/-- info: 'Erdos1162.BinaryNormalF.excessClassificationAtDegree_thirtyTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BinaryNormalF.excessClassificationAtDegree_thirtyTwo

end Erdos1162

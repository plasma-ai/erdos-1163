module

public import Erdos1162.BinaryExtraspecialPhiZeroWitnessProvider
public import Erdos1162.BinaryRegularParityZeroWitnessProvider
public import Erdos1162.BinaryKernelThreeOrbitWitnesses
public import Erdos1162.BinaryInnerWidthFourZeroFrame
public import Erdos1162.BinaryExtraspecialActualPinnedGraph
public import Erdos1162.BinaryExtraspecialK14GraphTransport
public import Erdos1162.BinaryRegularParityZeroGraphBridge
public import Erdos1162.BinaryRegularPinnedLayers
public import Erdos1162.BinaryRegularOuterCarryLabels
public import Erdos1162.BinaryRegularFullConstantOrbitWitnesses
import Erdos1162.BlockKernelNormalGeneration
import Lean.Elab.Tactic.Omega

/-!
# Kernel containment for a rank-six top and rank-four axis

Let `U` be a 2-group with pair kernel `K` and a transitive top of rank at least six on sixteen
blocks. If `B ≤ K` is normal in `U` and needs four ambient normal generators, every vector outside
its flip space has three top translates with pairwise sums outside the augmentation of that space. A
normal subgroup `C` contains `K` and has index two if its image has index two, `C ⊓ K` needs four
ambient normal generators, and `[K,C] ≤ relativeBurnsideDenominator (C ⊓ K)`
(`kernel_le_and_index_two_of_rank_six_axis_four`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration
open scoped commutatorElement

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]

/-- The exact inner models for a rank-six top and rank-four axis provide
three separated translates of each outside function. -/
theorem three_orbit_witnesses_of_rank_six_axis_four
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hFour : normalGenerationNumber B = 4) :
    ∀ v : I → ZMod 2, v ∉ F.normalSpace B hB →
      ∃ t : Fin 3 → F.blockPerm.range, ∀ i j, i ≠ j →
        shift (t i) v + shift (t j) v ∉ binaryAugmentation F.blockPerm.range (F.normalSpace B hB) := by
  let W := F.normalSpace B hB
  have hM : Stable F.blockPerm.range W := F.normalSpace_stable B hB
  have hWide : ¬ Generated F.blockPerm.range W 3 := by
    intro h
    have hSmall := F.normalGenerationNumber_le_of_generated hB h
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
    obtain ⟨_,hLayers⟩ := F.regular_inner_layers_at_pinned_frame E hzero e c hc he hrow hU B hB hFour.ge
    rcases hLayers with ⟨hL,hS⟩ | ⟨hL,hS,hActors⟩
    · obtain ⟨e',c',hc',he',hrow'⟩ :=
        RegularOuterCarry.exists_regular_xor_chart_with_row27_of_canonical_top_kernel P hPtop hPK
      exact P.regular_full_constant_three_orbit_witnesses_of_row27 e' c' hc' he' W hL
        (by rw [hS]; exact hrow')
    · have hGraph := F.regular_inner_parity_graph_zero P hU B hB hFour.ge hS hL hActors
      rw [BinaryRegularParityZeroGraphBridge.Regular.columnInclusion_zero_range_eq_state] at hGraph
      exact F.regular_parity_zero_witness_provider P B hB hPzero hPtop hPK hGraph
  · obtain ⟨hS,hL,hGraph⟩ := F.extraspecial_k14_pinned_graph_eq E hU B hB hFour.ge hzero hTop hK
    have hState := ExtraspecialK14.map_physicalLayers_eq_state_of_pinned_zero_graph E W hS hL hGraph
    exact F.extraspecial_phi_zero_witness_provider E hU B hB hFour hzero hTop hK hState

/-- An index-two top image forces containment of the whole actual flip kernel
when its rank-four intersection absorbs the mixed commutators. -/
theorem kernel_le_and_index_two_of_rank_six_axis_four
    (hcard : Nat.card I = 16) (hU : IsPGroup 2 U) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (C : Subgroup U) [C.Normal] (hFour : normalGenerationNumber (C ⊓ F.blockKernel) = 4)
    (hIndex : (C.map F.blockPerm.rangeRestrict).index = 2)
    (hMixed : ⁅F.blockKernel,C⁆ ≤ relativeBurnsideDenominator (C ⊓ F.blockKernel)) :
    F.blockKernel ≤ C ∧ C.index = 2 :=
  F.kernel_le_and_index_two_of_three_orbit_witnesses C hIndex hMixed
    (F.three_orbit_witnesses_of_rank_six_axis_four hcard hU hTopRank
      (C ⊓ F.blockKernel) inf_le_right hFour)

end Erdos1162.CyclicBlockCoordinates

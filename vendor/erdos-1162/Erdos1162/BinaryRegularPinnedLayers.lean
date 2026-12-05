module

public import Erdos1162.BinaryRegularOuterLayers
public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.BinaryPairLayerRelabel
public import Erdos1162.BinaryRankTenSplitRows
public import Erdos1162.BinaryParityGraphCommonShears
import Lean.Elab.Tactic.Omega

/-!
# Regular inner layer models in the common numbering

Defines `regularCommonRelabel`, which moves a regular labelling of eight blocks to the common XOR
labelling `regularCommonXorLabel`. For a 2-group, a regular inner frame with K46 kernel row whose
zero lifts reach the whole top, and a normal subgroup `B` in the outer block kernel with
`4 ≤ normalGenerationNumber B`, `exists_regular_inner_layer_model` finds a frame with common inner
rows where either the constant layer of the normal space of `B` is full and its sum layer contains
`1`, or these layers are the parity kernel and the span of the regular sum basis and the block group
realizes the seven regular pair generators.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Erdos1162

open Equiv ElementaryEightModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The common eight-point labels expressed as XOR coordinates. -/
def regularCommonXorLabel : Fin 8 ≃ BitVec 3 where
  toFun := ![0, 3, 2, 5, 4, 7, 6, 1]
  invFun b := ![0, 7, 2, 1, 4, 3, 6, 5] b.toFin
  left_inv := by decide +kernel
  right_inv := by
    show ∀ b : BitVec 3,
      (![0, 3, 2, 5, 4, 7, 6, 1] : Fin 8 → BitVec 3)
        ((![0, 7, 2, 1, 4, 3, 6, 5] : Fin 8 → Fin 8) b.toFin) = b
    decide +kernel

def regularCommonDirection : Fin 3 → BitVec 3 := ![1, 2, 4]

private theorem regularCommonXorLabel_translation : ∀ (i : Fin 3) (j : Fin 8),
    regularCommonXorLabel (binaryCommonRegularTranslation i j) =
      regularCommonDirection i ^^^ regularCommonXorLabel j := by
  decide +kernel

private theorem regularCommonKernel_words : ∀ a : Fin 4 → ZMod 2,
    maskHas (regularRows 27).mask
      (encode (elementaryEightLabelMap regularCommonXorLabel
        (linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) a))) := by
  decide +kernel

def regularCommonRelabel (e : Fin 8 ≃ BitVec 3) : Fin 8 ≃ Fin 8 :=
  e.trans regularCommonXorLabel.symm

private theorem regularCommonRelabel_apply (e : Fin 8 ≃ BitVec 3) (x : Fin 8) :
    regularCommonXorLabel (regularCommonRelabel e x) = e x :=
  regularCommonXorLabel.apply_symm_apply (e x)

private theorem regularCommonRelabel_symm_apply (e : Fin 8 ≃ BitVec 3) (x : Fin 8) :
    e ((regularCommonRelabel e).symm x) = regularCommonXorLabel x :=
  e.apply_symm_apply (regularCommonXorLabel x)

private theorem one_span_relabel (q : Fin 8 ≃ Fin 8) :
    (Submodule.span (ZMod 2) ({1} : Set BinaryEightRows)).map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) q.symm).toLinearMap =
      Submodule.span (ZMod 2) ({1} : Set BinaryEightRows) := by
  rw [Submodule.map_span, Set.image_singleton]
  rfl

private theorem parity_relabel (q : Fin 8 ≃ Fin 8) :
    BinaryParityGraph.parity.ker.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) q.symm).toLinearMap = BinaryParityGraph.parity.ker := by
  let A := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) q.symm
  have hA (v : BinaryEightRows) : BinaryParityGraph.parity (A v) = BinaryParityGraph.parity v := by
    change (∑ i : Fin 8, v (q.symm i)) = ∑ i : Fin 8, v i
    exact Equiv.sum_comp q.symm v
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact LinearMap.mem_ker.mpr ((hA w).trans (LinearMap.mem_ker.mp hw))
  · intro hv
    obtain ⟨w, rfl⟩ := A.surjective v
    exact Submodule.mem_map.mpr ⟨w, LinearMap.mem_ker.mpr
      ((hA w).symm.trans (LinearMap.mem_ker.mp hv)), rfl⟩

private theorem one_span_eq_regular_sum_range :
    Submodule.span (ZMod 2) ({1} : Set BinaryEightRows) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range := by
  rw [Fintype.range_linearCombination]
  congr 1
  have h : ∀ j : Fin 1, BinaryParityGraphCommonShears.Regular.sumBasis j = 1 := by
    decide +kernel
  ext v
  constructor
  · rintro rfl
    exact ⟨0, h 0⟩
  · rintro ⟨j, rfl⟩
    exact h j

namespace CyclicBlockCoordinates

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))
  (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)

theorem common_regular_top_reindex (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i) (j : Fin 3) :
    binaryCommonRegularTranslation j ∈ (E.relabelBlocks (regularCommonRelabel e)).blockPerm.range := by
  let q := regularCommonRelabel e
  obtain ⟨g, hg⟩ := hc (regularCommonDirection j)
  obtain ⟨t, ht⟩ := E.blockPerm.rangeRestrict_surjective g
  have htop : E.blockPerm t = g.val := congrArg Subtype.val ht
  refine ⟨t, ?_⟩
  apply Equiv.ext
  intro i
  apply regularCommonXorLabel.injective
  change regularCommonXorLabel (q (E.blockPerm t (q.symm i))) = _
  rw [regularCommonRelabel_apply e, htop]
  change e (g • q.symm i) = _
  rw [he, hg, regularCommonRelabel_symm_apply e]
  exact (regularCommonXorLabel_translation j i).symm

theorem common_regular_kernel_reindex
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap) :
    BinaryRankTenSplitRows.Regular.innerKernel ≤ (E.relabelBlocks (regularCommonRelabel e)).normalSpace
      (E.relabelBlocks (regularCommonRelabel e)).blockKernel le_rfl := by
  let q := regularCommonRelabel e
  intro v hv
  obtain ⟨a, rfl⟩ := hv
  let z : BinaryEightRows := linearMapOfCodes 8 (![135,75,45,30] : Fin 4 → ℕ) a
  let v : BinaryEightRows := fun i => z (q i)
  let w := encode (elementaryEightLabelMap regularCommonXorLabel z)
  have hw : decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap :=
    (hK w).mp (regularCommonKernel_words a)
  have hEq : elementaryEightLabelMap e v = decode w := by
    dsimp only [w]
    rw [decode_encode]
    funext i
    change z (q (e.symm i)) = z (regularCommonXorLabel.symm i)
    change z (regularCommonXorLabel.symm (e (e.symm i))) = z (regularCommonXorLabel.symm i)
    rw [e.apply_symm_apply]
  obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.mp hw
  have hv : v ∈ E.normalSpace E.blockKernel le_rfl :=
    (elementaryEightLabelMap e).injective (hu'.trans hEq.symm) ▸ hu
  rw [E.normalSpace_top_reindexBlocks]
  refine Submodule.mem_map.mpr ⟨v, hv, ?_⟩
  funext i
  change z (q (q.symm i)) = z i
  rw [q.apply_symm_apply]

variable {X : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}

/-- A regular inner frame with a rank-four outer kernel has the common rows
and one of the two literal layer models in the common numbering. -/
theorem regular_inner_layers_at_pinned_frame (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hB4 : 4 ≤ normalGenerationNumber B) :
    let W := F.normalSpace B hB
    let P := E.relabelBlocks (regularCommonRelabel e)
    P.HasCommonInnerRows ∧
      ((P.pairConstantLayer W = ⊤ ∧ P.pairSumLayer W = P.normalSpace P.blockKernel le_rfl) ∨
        (P.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
          P.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range ∧
          ∀ k : Fin 7, ∃ t : F.blockPerm.range, P.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ P.displacement t = RegularPairConfiguration.generatorDisplacement k)) := by
  let W := F.normalSpace B hB
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let q := regularCommonRelabel e
  let P := E.relabelBlocks q
  have hd := F.normalGen_add_pair_augmentation_finrank E hU B hB
  change normalGenerationNumber B + Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
    Module.finrank (ZMod 2) (E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)) =
    Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L at hd
  have hp := Submodule.finrank_mono
    (sup_le (E.augmentation_pairConstantLayer_le W) (E.pairProducts_span_le_constant_augmentation W))
  have hbudget : Module.finrank (ZMod 2) (binaryAugmentation E.blockPerm.range S) +
      Module.finrank (ZMod 2) ↥(binaryAugmentation E.blockPerm.range L ⊔ Submodule.span (ZMod 2) (E.pairProducts W)) + 4 ≤
      Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L := by
    change Module.finrank (ZMod 2) ↥(binaryAugmentation E.blockPerm.range L ⊔ Submodule.span (ZMod 2) (E.pairProducts W)) ≤
      Module.finrank (ZMod 2) (E.pairConstantLayer (binaryAugmentation F.blockPerm.range W)) at hp
    omega
  have hKP := E.common_regular_kernel_reindex e hK
  obtain ⟨hrows,hdisp⟩ := P.regular_parity_rows_of_zeroLiftTop (E.zeroLiftTop_reindexBlocks q hzero)
    (E.common_regular_top_reindex e c hc he) hKP
  refine ⟨hrows, ?_⟩
  rcases BinaryRegularOuterLayers.regular_layers_of_rank_budget E e c hc he W
      (F.normalSpace_stable B hB) hK hbudget with ⟨hSc,hLp⟩ | ⟨hSk,hLt⟩
  · right
    refine ⟨?_, ?_, hdisp⟩
    · change (E.relabelBlocks q).pairConstantLayer W = _
      rw [E.pairConstantLayer_reindexBlocks, hLp, parity_relabel]
    · change (E.relabelBlocks q).pairSumLayer W = _
      rw [E.pairSumLayer_reindexBlocks, hSc, one_span_relabel, one_span_eq_regular_sum_range]
  · left
    constructor
    · change (E.relabelBlocks q).pairConstantLayer W = _
      rw [E.pairConstantLayer_reindexBlocks, hLt, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (LinearEquiv.surjective _)
    · change (E.relabelBlocks q).pairSumLayer W = _
      rw [E.pairSumLayer_reindexBlocks, E.normalSpace_top_reindexBlocks, hSk]

/-- A regular inner frame with a rank-four outer kernel has the common rows
and one of the two literal layer models in the common numbering. -/
theorem exists_regular_inner_layer_model (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hzero : E.zeroLiftTop = ⊤)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hK : ∀ w, maskHas (regularRows 27).mask w ↔
      decode w ∈ (E.normalSpace E.blockKernel le_rfl).map (elementaryEightLabelMap e).toLinearMap)
    (hU : IsPGroup 2 U) (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hB4 : 4 ≤ normalGenerationNumber B) :
    let W := F.normalSpace B hB
    ∃ P : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8), P.HasCommonInnerRows ∧
      ((P.pairConstantLayer W = ⊤ ∧ (1 : BinaryEightRows) ∈ P.pairSumLayer W) ∨
        (P.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
          P.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range ∧
          ∀ k : Fin 7, ∃ t : F.blockPerm.range, P.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ P.displacement t = RegularPairConfiguration.generatorDisplacement k)) := by
  let q := regularCommonRelabel e
  let P := E.relabelBlocks q
  obtain ⟨hrows, hcases⟩ := F.regular_inner_layers_at_pinned_frame E hzero e c hc he hK hU B hB hB4
  refine ⟨P, hrows, ?_⟩
  rcases hcases with ⟨hL,hS⟩ | hparity
  · refine Or.inl ⟨hL,?_⟩
    rw [hS]
    exact E.common_regular_kernel_reindex e hK ⟨1,BinaryRankTenSplitRows.Regular.contains_one⟩
  · exact Or.inr hparity

end CyclicBlockCoordinates
end Erdos1162

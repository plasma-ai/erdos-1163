module

public import Erdos1162.BinaryExtraspecialLargeKernelWidth
public import Erdos1162.BinaryExtraspecialNormalFRank
public import Erdos1162.BinaryPairAugmentationLayers
public import Erdos1162.BinaryFrameRankTransfer
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-!
# Capacities over the extraspecial K13 inner action

For stable eight-point spaces `K,S` under the extraspecial top with `|K| = 32` and `|S| > 8`, their
pointwise products span the full space. In the K13 frame, every normal subgroup of the outer 2-group
lying in its pair kernel needs at most three normal generators if the outer top has rank at least
six. A top-stable subspace on the sixteen outer blocks requiring more than two orbit seeds has
dimension at most eleven, as does the outer kernel normal space when that kernel needs at least
three normal generators.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Erdos1162

open Equiv BinaryPermutationGeneration ExtraspecialBlock ExtraspecialBinaryModule

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace ExtraspecialBinaryModule

private theorem rowCount_checked : ∀ i : Fin 15,
    (codedSpan (moduleBasis i)).Nodup ∧
      ((codedSpan (moduleBasis i)).length = 32 → i = 9) := by
  decide +kernel

private theorem card_stable_row
    (M : Submodule (ZMod 2) BinaryEightRows) {i : Fin 15}
    (hi : ∀ a : BitVec 8, vector a ∈ M ↔ inMask (moduleMask i) a = true) :
    Nat.card M = (codedSpan (moduleBasis i)).length :=
  card_of_codedSpan M (moduleBasis i) (rowCount_checked i).1
    (fun a => (hi a).trans (inMask_span a _))

private def productPairs (j : Fin 3) : List (BitVec 8 × BitVec 8) := ![
  [(3,15),(3,86),(12,15),(12,86),(48,51),(48,86),(85,86),(149,149)],
  [(3,15),(3,85),(12,15),(12,85),(48,51),(48,85),(85,85),(149,150)],
  [(3,3),(12,12),(48,48),(85,3),(85,12),(85,48),(85,192),(149,192)]]
  j

set_option maxHeartbeats 5000000 in
private theorem productPairs_checked : ∀ j : Fin 3,
    ((productPairs j).all fun ab => inMask (moduleMask 9) ab.1) = true ∧
      spanMask ((productPairs j).map fun ab => ab.1 &&& ab.2) = BitVec.allOnes 256 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem productPairs_cover : ∀ i : Fin 15, 8 < (codedSpan (moduleBasis i)).length →
    ∃ j : Fin 3, ((productPairs j).all fun ab => inMask (moduleMask i) ab.2) = true := by
  decide +kernel

/-- A dimension-five stable extraspecial kernel and a pair-sum space of
dimension at least four have products spanning the full eight-point space. -/
theorem eq_top_of_k13_products
    (K S P : Submodule (ZMod 2) BinaryEightRows)
    (hK : Stable finBlock K) (hS : Stable finBlock S)
    (hKcard : Nat.card K = 32) (hScard : 8 < Nat.card S)
    (hP : ∀ a ∈ K, ∀ b ∈ S, a*b ∈ P) : P = ⊤ := by
  obtain ⟨k,hk⟩ := exists_moduleMask K hK
  obtain ⟨i,hi⟩ := exists_moduleMask S hS
  have hk9 : k = 9 := (rowCount_checked k).2 ((card_stable_row K hk).symm.trans hKcard)
  subst k
  obtain ⟨j,hj⟩ := productPairs_cover i (card_stable_row S hi ▸ hScard)
  obtain ⟨hjK,hspan⟩ := productPairs_checked j
  apply top_unique
  intro v _
  obtain ⟨a,rfl⟩ := vector_surjective v
  have ha : inMask (spanMask ((productPairs j).map fun ab => ab.1 &&& ab.2)) a = true := by
    rw [hspan]
    change (BitVec.allOnes 256).getLsbD a.toNat = true
    rw [BitVec.getLsbD_allOnes, decide_eq_true_eq]
    exact a.isLt
  apply codedSpan_mem P _ ?_ a ((inMask_span _ _).mp ha)
  intro p hp
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp hp
  rw [vector_and]
  exact hP _ ((hk x).mpr (List.all_eq_true.mp hjK (x,y) hxy))
    _ ((hi y).mpr (List.all_eq_true.mp hj (x,y) hxy))

end ExtraspecialBinaryModule

namespace CyclicBlockCoordinates

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- Every actual normal subgroup in the outer flip kernel needs at most three
normal generators over the rank-six extraspecial action with kernel order 32. -/
theorem normalGen_le_three_of_inner_extraspecial_k13
    (hU : IsPGroup 2 U) (hrank : 6 ≤ Group.rank F.blockPerm.range)
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 32)
    (A : Subgroup U) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 3 := by
  have hT := hU.of_surjective F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hKrank := (E.extraspecial_rank_six_card_profile hT hTop hrank).1
  apply F.normalGen_le_of_top_module_seeds A hA
  exact E.generated_three_of_large_extraspecial_top_kernel hT hTop hKrank
    (by rw [hKcard]; decide) _ (F.normalSpace_stable A hA)

omit [Finite X] in
/-- A stable sixteen-point space which needs three seeds in the actual K13
action has dimension at most eleven. -/
theorem finrank_le_eleven_of_inner_extraspecial_k13_not_generated_two
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 32)
    (W : Submodule (ZMod 2) (I → ZMod 2)) (hW : Stable F.blockPerm.range W)
    (hwide : ¬ Generated F.blockPerm.range W 2) : Module.finrank (ZMod 2) W ≤ 11 := by
  by_contra! hdim
  let K := E.normalSpace E.blockKernel le_rfl
  let S := E.pairSumLayer W
  let L := E.pairConstantLayer W
  let P := Submodule.span (ZMod 2) (E.pairProducts W)
  have hK : Stable finBlock K := by
    rw [← hTop]
    exact E.normalSpace_stable E.blockKernel le_rfl
  have hS : Stable finBlock S := by
    rw [← hTop]
    exact E.pairSumLayer_stable hW
  have hKcard' : Nat.card K = 32 :=
    (E.card_normalSpace_eq E.blockKernel le_rfl).trans hKcard
  have hL : Module.finrank (ZMod 2) L ≤ 8 := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le L
  have hsum : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) S + Module.finrank (ZMod 2) L :=
    E.finrank_eq_pairSumLayer_add_pairConstantLayer W
  have hScard : 8 < Nat.card S := by
    have hSdim : 4 ≤ Module.finrank (ZMod 2) S := by omega
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact (by decide : 8 < 2^4).trans_le (Nat.pow_le_pow_right (by decide) hSdim)
  have hP : P = ⊤ := eq_top_of_k13_products K S P hK hS hKcard' hScard
    (fun a ha b hb => Submodule.subset_span ⟨a,ha,b,hb,rfl⟩)
  have hs : Generated E.blockPerm.range S 2 := hTop ▸ generated_two S hS
  apply hwide
  have hw := E.generated_of_pair_layers_with_products W hW (b := 0) hs
    ⟨Fin.elim0, by
      change L ≤ _ ⊔ P
      rw [hP, sup_top_eq]
      exact le_top⟩
  exact hw

omit [Finite X] in
/-- The actual outer pair kernel over a K13 top has dimension at most eleven
once its ambient normal rank reaches three. -/
theorem kernel_finrank_le_eleven_of_inner_extraspecial_k13
    (hTop : E.blockPerm.range = finBlock) (hKcard : Nat.card E.blockKernel = 32)
    (hhead : 3 ≤ normalGenerationNumber F.blockKernel) :
    Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 11 := by
  apply F.finrank_le_eleven_of_inner_extraspecial_k13_not_generated_two E hTop hKcard
    _ (F.normalSpace_stable F.blockKernel le_rfl)
  intro h
  have hhead' := F.normalGen_le_of_top_module_seeds F.blockKernel le_rfl h
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.normalGen_le_three_of_inner_extraspecial_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_three_of_inner_extraspecial_k13

/-- info: 'Erdos1162.CyclicBlockCoordinates.kernel_finrank_le_eleven_of_inner_extraspecial_k13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_finrank_le_eleven_of_inner_extraspecial_k13

end CyclicBlockCoordinates
end Erdos1162

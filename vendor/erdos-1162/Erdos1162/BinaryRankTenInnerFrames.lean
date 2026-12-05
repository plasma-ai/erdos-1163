module

public import Erdos1162.BinaryOuterParityDisplacement
public import Erdos1162.BinaryParityGraphCommonShears
public import Erdos1162.BinaryRankTenElementaryWidth

/-!
# Rank-ten width six from the inner pair models

Let `B` be normal in a 2-group `U`, contained in its outer pair kernel and needing at least four
ambient normal generators. Under the regular or extraspecial eight-block layer and generator
hypotheses, the parity form of its flip space vanishes (`regular_inner_parity_graph_zero`,
`extraspecial_inner_parity_graph_zero`). When these hypotheses hold for the whole outer kernel and
the inner frame supplies the common rows, each invariant subspace of the point permutation module
has width at most six, giving `BinaryDegreeThirtyTwoNormalWidth 10 6` assuming
`RankTenInnerPairModels` (`binary_degree_thirty_two_width_six_of_inner_models`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration AlgebraicNormalForm
open AlgebraicNormalForm

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace CyclicBlockCoordinates

private theorem pairRowCoordinates_commonInnerMonomial {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8)) (b : Fin 16) :
    E.pairCoordinates (commonInnerMonomial E b) = BinaryParityGraphCommonShears.commonShearRow b := by
  funext j
  refine Fin.addCases (m := 8) (n := 8) (fun k => ?_) (fun k => ?_) j
  · rw [E.pairCoordinates_left, BinaryParityGraphCommonShears.commonShearRow, Fin.append_left]
    change monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (k,0)))) = _
    rw [Equiv.symm_apply_apply]
  · rw [E.pairCoordinates_right, BinaryParityGraphCommonShears.commonShearRow, Fin.append_right]
    change monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (k,0)))) +
      monomialFunction (digitSet b) (binaryCommonCoordinate (E.coordinateEquiv.symm (E.coordinateEquiv (k,1)))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private theorem generated_six_of_common_row_mem
    {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) (hrows : E.HasCommonInnerRows)
    (hc : ∀ b : Fin 16, digitSet b ∈ commonShearFamily →
      BinaryParityGraphCommonShears.commonShearRow b ∈ (F.normalSpace F.blockKernel le_rfl).map E.pairCoordinates)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  apply F.generated_six_of_common_inner_rows E hrows _ M hM
  intro b hb
  obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp (hc b hb)
  have he' : v = commonInnerMonomial E b := E.pairCoordinates_injective
    (he.trans (E.pairRowCoordinates_commonInnerMonomial b).symm)
  exact he' ▸ hv

variable {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 I) (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- The actual rank-four normal subgroup in the regular parity chart has zero form. -/
theorem regular_inner_parity_graph_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (hS : E.pairSumLayer (F.normalSpace B hB) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace B hB) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k) :
    (F.normalSpace B hB).map E.pairCoordinates = (RegularPairConfiguration.columnInclusion 0).range := by
  obtain ⟨phi,hc⟩ := E.exists_pairCoordinates_eq_parityGraph _ BinaryParityGraphCommonShears.Regular.sumBasis hS hL
  obtain ⟨p,hp⟩ := BinaryParityGraphCommonShears.Regular.exists_form_mask phi
  rw [← hp, BinaryParityGraphCommonShears.Regular.matrix_eq] at hc
  have he := F.regular_outer_parity_form_eq_zero E hU B hB hrank p hc hActors
  simpa only [he] using hc

/-- The actual rank-four normal subgroup in the extraspecial parity chart has zero form. -/
theorem extraspecial_inner_parity_graph_zero (hU : IsPGroup 2 U)
    (B : Subgroup U) [B.Normal] (hB : B ≤ F.blockKernel) (hrank : 4 ≤ normalGenerationNumber B)
    (hS : E.pairSumLayer (F.normalSpace B hB) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace B hB) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k) :
    (F.normalSpace B hB).map E.pairCoordinates = (ExtraspecialPairConfiguration.columnInclusion 0).range := by
  obtain ⟨phi,hc⟩ := E.exists_pairCoordinates_eq_parityGraph _ BinaryParityGraphCommonShears.Extraspecial.sumBasis hS hL
  obtain ⟨p,hp⟩ := BinaryParityGraphCommonShears.Extraspecial.exists_form_mask phi
  rw [← hp, BinaryParityGraphCommonShears.Extraspecial.matrix_eq] at hc
  have he := F.extraspecial_outer_parity_form_eq_zero E hU B hB hrank p hc hActors
  simpa only [he] using hc

/-- The regular split parity branch supplies the common shears. -/
theorem generated_six_of_regular_inner_parity
    (hU : IsPGroup 2 U) (hrank : 4 ≤ normalGenerationNumber F.blockKernel) (hrows : E.HasCommonInnerRows)
    (hS : E.pairSumLayer (F.normalSpace F.blockKernel le_rfl) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace F.blockKernel le_rfl) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  have hc := F.regular_inner_parity_graph_zero E hU F.blockKernel le_rfl hrank hS hL hActors
  apply F.generated_six_of_common_row_mem E hrows _ M hM
  intro b hb
  rw [hc]
  exact BinaryParityGraphCommonShears.Regular.zero_shear_mem b hb

/-- The extraspecial split parity branch supplies the common shears. -/
theorem generated_six_of_extraspecial_inner_parity
    (hU : IsPGroup 2 U) (hrank : 4 ≤ normalGenerationNumber F.blockKernel) (hrows : E.HasCommonInnerRows)
    (hS : E.pairSumLayer (F.normalSpace F.blockKernel le_rfl) =
      (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range)
    (hL : E.pairConstantLayer (F.normalSpace F.blockKernel le_rfl) = BinaryParityGraph.parity.ker)
    (hActors : ∀ k : Fin 7, ∃ t : F.blockPerm.range,
      E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 6 := by
  have hc := F.extraspecial_inner_parity_graph_zero E hU F.blockKernel le_rfl hrank hS hL hActors
  apply F.generated_six_of_common_row_mem E hrows _ M hM
  intro b hb
  rw [hc]
  exact BinaryParityGraphCommonShears.Extraspecial.zero_shear_mem b hb

end CyclicBlockCoordinates

/-- The exact inner model classification used by the non-elementary
rank-ten width-six case. The rows refer to original permutations. -/
def RankTenInnerPairModels : Prop :=
  ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    [IsPretransitive U X] (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
    IsPGroup 2 U → Nat.card X = 32 → Nat.card I = 16 →
    (¬ ∀ u : U, (F.blockPerm u)^2 = 1) → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 6 →
    ∃ E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8), E.HasCommonInnerRows ∧
      let W := F.normalSpace F.blockKernel le_rfl
      (E.pairConstantLayer W = ⊤ ∧ (1 : BinaryEightRows) ∈ E.pairSumLayer W) ∨
      (E.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
        E.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Regular.sumBasis).range ∧
        ∀ k : Fin 7, ∃ t : F.blockPerm.range,
          E.blockPerm t = RegularPairConfiguration.generatorPerm k ∧ E.displacement t = RegularPairConfiguration.generatorDisplacement k) ∨
      (E.pairConstantLayer W = BinaryParityGraph.parity.ker ∧
        E.pairSumLayer W = (Fintype.linearCombination (ZMod 2) BinaryParityGraphCommonShears.Extraspecial.sumBasis).range ∧
        ∀ k : Fin 7, ∃ t : F.blockPerm.range,
          E.blockPerm t = ExtraspecialPairConfiguration.generatorPerm k ∧ E.displacement t = ExtraspecialPairConfiguration.generatorDisplacement k)

/-- All rank-ten width-six branches follow from the exact inner model split. -/
theorem binary_degree_thirty_two_width_six_of_inner_models
    (hmodels : RankTenInnerPairModels) : BinaryDegreeThirtyTwoNormalWidth 10 6 := by
  refine @binary_degree_thirty_two_width_six_of_nonelementary_frames ?_
  intro X I _ _ U _ F _ hU h32 h16 hnonel hK hR M hM
  obtain ⟨E,hrows,hcases⟩ := hmodels F hU h32 h16 hnonel hK hR
  rcases hcases with ⟨hL,hS⟩ | ⟨hL,hS,hA⟩ | ⟨hL,hS,hA⟩
  · exact F.generated_six_of_common_inner_full_constant E hrows hL hS M hM
  · exact F.generated_six_of_regular_inner_parity E hU hK.ge hrows hS hL hA M hM
  · exact F.generated_six_of_extraspecial_inner_parity E hU hK.ge hrows hS hL hA M hM

end Erdos1162

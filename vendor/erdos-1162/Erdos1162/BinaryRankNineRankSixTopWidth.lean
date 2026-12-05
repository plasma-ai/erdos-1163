module

public import Erdos1162.BinaryCriticalTopOriginalLifts
public import Erdos1162.BinaryPairWidth
public import Erdos1162.BinaryRankNineWidthReductionFromRankSixTop
public import Erdos1162.ShearDeletionWidth

/-!
# Width seven at normal generation number nine in degree 32

Let a 2-group `U` act on `X` with a transitive top of rank at least six on sixteen pair blocks. If a
subgroup normal in `U` and contained in the kernel needs at least three ambient normal generators,
every `U`-stable subspace of `X → ZMod 2` is spanned by translates of at most seven vectors
(`CyclicBlockCoordinates.generated_le_seven_of_rank_six_sixteen_top`). The same width bound holds
for any transitive degree-thirty-two 2-group with a normal subgroup needing at least nine ambient
normal generators (`binary_degreeThirtyTwo_normalWidth_nine`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration
open AlgebraicNormalForm (shear_apply mem_digitSet)

local instance : Fact (Nat.Prime 2) := ⟨by decide +kernel⟩

/-- The literal sixteen-point top of rank six gives width seven as soon
as an actual normal subgroup in the pair kernel has normal rank three. -/
theorem CyclicBlockCoordinates.generated_le_seven_of_rank_six_sixteen_top
    {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I]
    (hU : IsPGroup 2 U) (h16 : Nat.card I = 16) (hTopRank : 6 ≤ Group.rank F.blockPerm.range)
    (K : Subgroup U) [K.Normal] (hK : K ≤ F.blockKernel) (hRank : 3 ≤ normalGenerationNumber K)
    (M : Submodule (ZMod 2) (X → ZMod 2)) (hM : Stable U M) : Generated U M 7 := by
  classical
  by_cases hsmall : ∀ W : Submodule (ZMod 2) (I → ZMod 2),
      Stable F.blockPerm.range W → Generated F.blockPerm.range W 3
  · exact Generated.mono hM (by decide +kernel : 2 * 3 ≤ 7) (F.generated_of_top_width M hM 3 hsmall)
  · push Not at hsmall
    obtain ⟨W, hW, hwide⟩ := hsmall
    have hTop := hU.of_surjective _ F.blockPerm.rangeRestrict_surjective
    obtain ⟨E, hzero, hcases⟩ := exists_inner_width_four_zero_frame F.blockPerm.range hTop h16 hTopRank W hW hwide
    obtain ⟨e, htranslations, hextra⟩ := F.exists_common_flip_and_extra_of_inner_width_four E hzero hcases
    exact F.generated_seven_of_kernel_normalGen_ge_three e htranslations
      (by simpa only [shear_apply, mem_digitSet, show (3 : Fin 4).val = 3 by decide +kernel]
        using hextra) K hK hRank M hM

/-- Every actual normal subgroup of rank at least nine in a transitive
binary action on thirty-two points forces natural module width seven. -/
theorem binary_degreeThirtyTwo_normalWidth_nine : BinaryDegreeThirtyTwoNormalWidth 9 7 := by
  apply binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width
  intro X I _ _ U F _ hU h16 hTopRank K _ hK hRank M hM
  exact F.generated_le_seven_of_rank_six_sixteen_top hU h16 hTopRank.ge K hK hRank.ge M hM

/-- info: 'Erdos1162.binary_degreeThirtyTwo_normalWidth_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_degreeThirtyTwo_normalWidth_nine

end Erdos1162

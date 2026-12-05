module

public import Erdos1162.BinaryRankNineHeadFourWidth
public import Erdos1162.BinaryRankNineNormalWidthReduction

/-!
# Reduction of the rank-nine width bound to the rank-six top case

Assume that for a 2-group `U` acting on `X` with a transitive rank-six top on sixteen pair blocks,
the following implication holds. If a subgroup normal in `U` and contained in the pair kernel needs
exactly three ambient normal generators, then every `U`-stable subspace of `X → ZMod 2` is spanned
by translates of at most seven vectors. This assumption implies
`BinaryDegreeThirtyTwoNormalWidth 9 7`
(`binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open Equiv MulAction BinaryPermutationGeneration

/-- The exact rank-nine width bound reduces to the rank-six top case
with an actual kernel intersection of normal rank three. -/
theorem binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width
    (hSix : ∀ {X I : Type} [Finite X] [Finite I] {U : Subgroup (Perm X)}
      (F : CyclicBlockCoordinates U 2 I) [IsPretransitive F.blockPerm.range I],
      IsPGroup 2 U → Nat.card I = 16 → Group.rank F.blockPerm.range = 6 →
      ∀ (K : Subgroup U) [K.Normal], K ≤ F.blockKernel → normalGenerationNumber K = 3 →
      ∀ M : Submodule (ZMod 2) (X → ZMod 2), Stable U M → Generated U M 7) :
    BinaryDegreeThirtyTwoNormalWidth 9 7 := by
  apply binary_degreeThirtyTwo_normalWidth_nine_of_nonelementary_top_width
  · intro X I _ _ U F _ hU h16 hnon K _ hK hRank M hM
    exact F.generated_le_seven_of_nonelementary_sixteen_kernel_rank_four
      hU h16 hnon K hK hRank.ge M hM
  · intro X I _ _ U F _ hU h16 hRank K _ hK hThree M hM
    by_cases hFour : 4 ≤ normalGenerationNumber K
    · have hnon : ¬∀ u : U, (F.blockPerm u)^2 = 1 := by
        intro helem
        let i : I := Classical.choice (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
        have hc := (F.card_top_range_of_elementary i helem).trans h16
        have h := rank_le_natLog_card F.blockPerm.range
        rw [hc, show Nat.log 2 16 = 4 by decide +kernel] at h
        omega
      exact F.generated_le_seven_of_nonelementary_sixteen_kernel_rank_four
        hU h16 hnon K hK hFour M hM
    · exact hSix F hU h16 hRank K hK (by omega) M hM

/-- info: 'Erdos1162.binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_degreeThirtyTwo_normalWidth_nine_of_rank_six_top_width

end Erdos1162

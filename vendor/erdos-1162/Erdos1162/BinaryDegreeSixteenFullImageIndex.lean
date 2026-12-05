module

public import Erdos1162.BinaryElementarySupplementIndex
public import Erdos1162.TransitiveTwoGroupNormalGeneration
import Erdos1162.DegreeEightOrdinaryRank

/-!
# Index two for full-image normal subgroups in degree sixteen

`CyclicBlockCoordinates.index_two_of_full_image_of_five_le_normalGen` shows that, for a transitive
2-group of degree sixteen with a pair frame over eight blocks, a proper normal subgroup with normal
generation number at least five whose image is the whole block action has index two.
-/

public section

open Equiv MulAction

namespace Erdos1162

/-- For a pair frame over eight blocks, a proper normal subgroup with at least
five normal generators whose image covers the whole block action has index
two. The degree is sixteen, so the ambient rank is at most six. -/
theorem CyclicBlockCoordinates.index_two_of_full_image_of_five_le_normalGen
    {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 8)) (hU : IsPGroup 2 U)
    (N : Subgroup U) [N.Normal] (hproper : N ≠ ⊤) (hN : 5 ≤ normalGenerationNumber N)
    (hfull : N.map F.blockPerm.rangeRestrict = ⊤) : N.index = 2 := by
  have hdeg : Nat.card X = 16 := by
    rw [← Nat.card_congr F.coordinateEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_fin]
  have : Group.IsNilpotent U := hU.isNilpotent
  have hrank : Group.rank U ≤ 5 + 1 := by
    have hbound := normalGenerationNumber_le_card_div_four_add_two hU
      (inferInstance : IsPretransitive U X) (⊤ : Subgroup U)
    rw [hdeg, normalGenerationNumber_top_eq_rank] at hbound
    omega
  exact F.index_two_of_full_top_image hU N hfull hproper hN hrank

end Erdos1162

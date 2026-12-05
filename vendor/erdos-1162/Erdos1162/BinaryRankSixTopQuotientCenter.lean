module

public import Erdos1162.BinaryRankSixTopMovingCenter
public import Erdos1162.BinaryRankSixAxisFourContainment
import Erdos1162.BlockKernelNormalGeneration
import Erdos1162.ElementaryBinaryActionChart
import Mathlib.Tactic

/-!
# Quotient centers over a transitive rank-six sixteen-block top

For a 2-group `U` with pair coordinates whose top is transitive of rank six on sixteen blocks, every
nonabelian quotient `U / N` has center of order at most `256`
(`quotient_center_card_le_256_of_rank_six_top`). The proof combines the center bound under index-two
containment with the rank-six axis-four containment.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

/-- In an actual binary pair frame with a transitive rank-six top on sixteen
blocks, every nonabelian quotient has at most 256 central elements. -/
theorem quotient_center_card_le_256_of_rank_six_top
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (hrank : Group.rank F.blockPerm.range = 6) (N : Subgroup U) [N.Normal]
    (hnonab : ¬ IsMulCommutative (U ⧸ N)) : Nat.card (Subgroup.center (U ⧸ N)) ≤ 256 := by
  let beta := F.blockPerm.rangeRestrict
  have hker : beta.ker = F.blockKernel := MonoidHom.ker_rangeRestrict _
  have hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1 := by
    intro hall
    have hTopSq (g : F.blockPerm.range) : g^2 = 1 := by
      obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
      exact Subtype.ext (hall u)
    obtain ⟨_,e,_⟩ := elementaryBinary_action_chart (0 : Fin 16) 4 (by simp) hTopSq
    have hCard : Nat.card F.blockPerm.range = 16 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
        Nat.card_fin, Nat.card_zmod]
      rfl
    have hAb := BinaryNormalF.degreeSixteen_rank_six_abelianization_card F.blockPerm.range
      (hU.of_surjective beta F.blockPerm.rangeRestrict_surjective) hrank
    have hDvd := (commutator F.blockPerm.range).index_dvd_card
    change Nat.card (Abelianization F.blockPerm.range) ∣ Nat.card F.blockPerm.range at hDvd
    rw [hAb,hCard] at hDvd
    exact (by decide : ¬ 64 ∣ 16) hDvd
  have hComm : IsMulCommutative F.blockKernel := IsMulCommutative.of_comm fun a b =>
    F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm])
  let : IsMulCommutative beta.ker := hker.symm ▸ hComm
  refine BinaryNormalF.binary_quotient_center_le_256_of_rank_six_top_containment
    F.blockPerm.range hU beta F.blockPerm.rangeRestrict_surjective ?_ hrank ?_ ?_ N hnonab
  · intro b
    exact congrArg Subtype.val (F.bits_square_eq_one ⟨b.val,hker ▸ b.property⟩)
  · intro A _ hA
    rw [hker] at hA
    simpa only [Nat.card_fin] using F.normalGenerationNumber_le_card_div_four hU inferInstance hsq hA
  · intro C _ hIndex hFour hMixed
    rw [hker] at hFour hMixed ⊢
    exact (F.kernel_le_and_index_two_of_rank_six_axis_four (by simp) hU hrank.ge C hFour hIndex hMixed).1

/-- info: 'Erdos1162.CyclicBlockCoordinates.quotient_center_card_le_256_of_rank_six_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quotient_center_card_le_256_of_rank_six_top

end Erdos1162.CyclicBlockCoordinates

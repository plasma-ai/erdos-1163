module

public import Erdos1162.BinaryExtraspecialK13Capacities
public import Erdos1162.BinaryExtraspecialK13Orders
public import Erdos1162.BinaryMovingNormalKernelImage
public import Erdos1162.BinaryRankNineRankSixTopUnitBudget
import Mathlib.Tactic

/-!
# Unit Normal-F packet for the rank-nine K13 inner action

For a transitive rank-six 2-group `H ≤ S_16` with `|[H,H]| ≤ 2^d` and `d ≥ 2`, each quotient
`Q = H/M` by a normal `M ≤ [H,H]` satisfies `|[Q,Q]| * |Z(Q)| ≤ 2^(d+4)`. Let `U` be a transitive
rank-nine 2-group of degree thirty-two with a rank-six sixteen-block top, an outer pair kernel
needing at least three ambient normal generators, inner top `finBlock` and inner kernel of order
thirty-two. Every nonabelian quotient by a normal `N ≤ [U,U]` has the unit Normal-F packet
(`rank_nine_extraspecial_k13_normalF`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- The original rank-six top has a uniform joint quotient bound once its
original derived order is at most `2^d`, with `d` at least two. -/
theorem degreeSixteen_rank_six_quotient_joint_card_bound (H : Subgroup (Perm (Fin 16)))
    [IsPretransitive H (Fin 16)] (hH : IsPGroup 2 H) (hrank : Group.rank H = 6)
    (d : ℕ) (hd : 2 ≤ d) (hD : Nat.card (commutator H) ≤ 2^d)
    (M : Subgroup H) [M.Normal] (hM : M ≤ commutator H) :
    Nat.card (commutator (H ⧸ M))*Nat.card (Subgroup.center (H ⧸ M)) ≤ 2^(d+4) := by
  let Q := H ⧸ M
  by_cases hAb : IsMulCommutative Q
  · have hbot := (commutator_eq_bot_iff Q).mpr hAb
    have hD1 : Nat.card (commutator Q) = 1 := by rw [hbot,Subgroup.card_bot]
    have hcard := (commutator Q).card_mul_index
    change Nat.card (commutator Q)*Nat.card (Abelianization Q) = Nat.card Q at hcard
    rw [hD1,one_mul,abelianization_card_eq_of_quotient_le_commutator M hM,
      degreeSixteen_rank_six_abelianization_card H hH hrank] at hcard
    rw [hD1,one_mul]
    calc
      _ ≤ Nat.card Q := (Subgroup.card_le_of_le (show Subgroup.center Q ≤ ⊤ from le_top)).trans_eq Subgroup.card_top
      _ = 2^6 := hcard.symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  · have hZ := degreeSixteen_rank_six_quotient_center_card_le_sixteen H hH hrank M hAb
    have hD' : Nat.card (commutator Q) ≤ 2^d := by
      rw [←map_commutator_of_surjective (QuotientGroup.mk'_surjective M)]
      exact (Nat.le_of_dvd Nat.card_pos ((commutator H).card_map_dvd (QuotientGroup.mk' M))).trans hD
    rw [pow_add]
    exact Nat.mul_le_mul hD' hZ

end Erdos1162.BinaryNormalF

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- The K13 inner action supplies the unit packet on the same original
quotient by its exact kernel dimension and retained top capacities. -/
theorem rank_nine_extraspecial_k13_normalF
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hTop : Group.rank F.blockPerm.range = 6) (hThree : 3 ≤ normalGenerationNumber F.blockKernel)
    (hE : E.blockPerm.range = ExtraspecialBlock.finBlock) (hK : Nat.card E.blockKernel = 32)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hP := hU.of_surjective beta hbeta
  obtain ⟨hD,hZ⟩ := E.extraspecial_k13_derived_center hP hE hTop.ge hK
  have hbound (A : Subgroup U) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 3 :=
    F.normalGen_le_three_of_inner_extraspecial_k13 E hU hTop.ge hE hK A hA
  by_cases hk : N ≤ F.blockKernel
  · have hDim := F.kernel_finrank_le_eleven_of_inner_extraspecial_k13 E hE hK hThree
    have hSize : Nat.card F.blockKernel ≤ 2^11 := by
      rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hDim
    have hW : Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 2^11 :=
      (Nat.le_of_dvd Nat.card_pos (F.blockKernel.card_map_dvd (QuotientGroup.mk' N))).trans hSize
    apply F.rank_nine_rank_six_top_normalF_of_actual_card_budgets hU hCard hrank hTop 3 11 5
      (by decide) hbound N hN hnonab hW ?_ (by decide)
    intro M _ he
    have hMbot : M = ⊥ := by
      rw [he,Subgroup.map_eq_bot_iff,F.blockPerm.ker_rangeRestrict]
      exact hk
    let e : (F.blockPerm.range ⧸ M) ≃* F.blockPerm.range :=
      (QuotientGroup.quotientMulEquivOfEq hMbot).trans QuotientGroup.quotientBot
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv,
      Nat.card_congr (e.subgroupMap (commutator (F.blockPerm.range ⧸ M))).toEquiv,
      map_commutator_of_surjective e.surjective,hD]
    exact Nat.mul_le_mul_left 16 hZ
  · apply F.rank_nine_rank_six_top_normalF_of_actual_card_budgets hU hCard hrank hTop 3 8 8
      (by decide) hbound N hN hnonab (F.moving_normal_kernel_image_card_le_256 hU N hk) ?_ (by decide)
    intro M _ he
    have hM' : M ≤ commutator F.blockPerm.range := by
      rw [he,←map_commutator_of_surjective hbeta]
      exact Subgroup.map_mono hN
    exact degreeSixteen_rank_six_quotient_joint_card_bound F.blockPerm.range hP hTop 4 (by decide) hD.le M hM'

end Erdos1162.CyclicBlockCoordinates

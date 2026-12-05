module

public import Erdos1162.BinaryExtraspecialK14HeadThree
public import Erdos1162.BinaryExtraspecialK14Orders
public import Erdos1162.BinaryMovingNormalKernelImage
public import Erdos1162.BinaryRankNineRankSixTopUnitBudget
public import Erdos1162.BinarySmallRetainedTopNormalF32
import Mathlib.Tactic

/-!
# Unit Normal-F packet for the rank-nine K14 inner action

For a transitive 2-group `U` of degree `32` and rank nine with pair coordinates on sixteen blocks
whose top has rank six and whose kernel has at least three normal generators, and inner coordinates
with top `finBlock` and inner kernel of order `8`, every nonabelian quotient by a normal
`N ≤ [U, U]` has a normal subgroup `V` with `commutatorLog V + centralizerLog V ≤ 16` and
`centralizerLog V ≤ 8` (`rank_nine_extraspecial_k14_normalF`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryNormalF

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The actual rank-nine action with K14 inner kernel has the unit packet
in every nonabelian quotient by an original derived normal subgroup. -/
theorem rank_nine_extraspecial_k14_normalF {X : Type} [Finite X]
    {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hTop : Group.rank F.blockPerm.range = 6) (hThree : 3 ≤ normalGenerationNumber F.blockKernel)
    (hE : E.blockPerm.range = ExtraspecialBlock.finBlock) (hK : Nat.card E.blockKernel = 8)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y = y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let K := F.blockKernel
  let β := F.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let M := N.map β
  let Q := U ⧸ N
  let Z := Subgroup.center Q
  let P := Z.comap q
  let : M.Normal := Subgroup.Normal.map inferInstance β F.blockPerm.rangeRestrict_surjective
  let f := binaryRetainedTopMap β N
  have hf := binaryRetainedTopMap_surjective β F.blockPerm.rangeRestrict_surjective N
  have hβker : β.ker = K := MonoidHom.ker_rangeRestrict F.blockPerm
  have hker := binaryRetainedTopMap_ker β N
  have hfK : f.ker = K.map q := by
    change (binaryRetainedTopMap β N).ker = _
    rw [hker,hβker]
  let : IsMulCommutative β.ker := by
    rw [hβker]
    exact ⟨⟨fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm])⟩⟩
  have hb (A : Subgroup U) [A.Normal] (hA : A ≤ β.ker) : normalGenerationNumber A ≤ 4 :=
    F.normalGen_le_four_of_inner_extraspecial E hU hE A (show A ≤ K from hβker ▸ hA)
  have hpow (k : β.ker) : (k : U)^2 = 1 := by
    have hk : k.val ∈ K := hβker ▸ k.property
    exact congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hk⟩)
  have hH : Nat.card F.blockPerm.range = 256 := by
    have h := Subgroup.card_ker_mul_card_of_surjective E.blockPerm.rangeRestrict_surjective
    rw [MonoidHom.ker_rangeRestrict,hK,hE,ExtraspecialBlock.card_finBlock] at h
    exact h.symm
  have hAb := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQAb : Nat.card (Abelianization Q) = 512 :=
    (abelianization_card_eq_of_quotient_le_commutator N hND).trans hAb
  by_cases hNK : N ≤ K
  · have hMbot : M = ⊥ := by
      apply bot_unique
      rintro _ ⟨u,hu,rfl⟩
      exact Subgroup.mem_bot.mpr (MonoidHom.mem_ker.mp (hβker.symm ▸ hNK hu))
    have hCenter := binary_quotient_center_card_le_map_mul_pow hU β hpow N f hker 4 hb
    by_cases hsmall : Nat.card f.ker ≤ 256
    · have hSZ : Nat.card (Subgroup.center (F.blockPerm.range ⧸ M)) ≤ 4 := by
        let relabel : (F.blockPerm.range ⧸ M) ≃* F.blockPerm.range :=
          (QuotientGroup.quotientMulEquivOfEq hMbot).trans QuotientGroup.quotientBot
        rw [Nat.card_congr (Subgroup.centerCongr relabel).toEquiv]
        exact (E.extraspecial_k14_derived_center
          (hU.of_surjective β F.blockPerm.rangeRestrict_surjective) hE hTop.ge hK).2
      have hZmap : Nat.card (Z.map f) ≤ 4 :=
        (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hSZ
      have hZ : Nat.card Z ≤ 64 := hCenter.trans (Nat.mul_le_mul_right _ hZmap)
      have hRetained : Nat.card (F.blockPerm.range ⧸ M) ≤ 256 :=
        (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective M)).trans_eq hH
      have hQ : Nat.card Q ≤ 65536 :=
        (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hsmall hRetained)
      have hD := commutator_card_le_of_card_and_abelianization_lower 512 128 hQAb.ge hQ (by decide)
      refine ⟨⊤,inferInstance,?_⟩
      simpa only [Nat.cast_ofNat] using
        commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
          ((Nat.mul_le_mul hD hZ).trans (by decide)) (hZ.trans (by decide))
    · have hSurvives : 256 < Nat.card (K.map q) := hfK ▸ (Nat.lt_of_not_ge hsmall)
      have hP : P ≤ K := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hU N hSurvives
      have hZmap : Z.map f = ⊥ := by
        rw [show f = binaryRetainedTopMap β N from rfl,binaryRetainedTopMap_center_image]
        apply bot_unique
        rintro _ ⟨t,ht,rfl⟩
        obtain ⟨u,hu,rfl⟩ := ht
        have he : u ∈ β.ker := hβker.symm ▸ hP hu
        rw [MonoidHom.mem_ker.mp he,map_one]
        exact Subgroup.one_mem _
      rw [hZmap,Subgroup.card_bot] at hCenter
      have hZ : Nat.card Z ≤ 16 := by omega
      have hdim : Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 13 := by
        rcases F.inner_extraspecial_k14_head_three_layers E hU hE hK F.blockKernel le_rfl hThree
          with h | ⟨_,_,h⟩ <;> omega
      have hKsize : Nat.card F.blockKernel ≤ 8192 := by
        rw [← F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hdim
      have hUsize : Nat.card U ≤ 2097152 := by
        have hc := Subgroup.card_ker_mul_card_of_surjective F.blockPerm.rangeRestrict_surjective
        rw [hβker,hH] at hc
        exact hc.symm.le.trans (Nat.mul_le_mul_right 256 hKsize)
      have hQ : Nat.card Q ≤ 2097152 :=
        (Nat.card_le_card_of_surjective q (QuotientGroup.mk'_surjective N)).trans hUsize
      have hD := commutator_card_le_of_card_and_abelianization_lower 512 4096 hQAb.ge hQ (by decide)
      refine ⟨⊤,inferInstance,?_⟩
      simpa only [Nat.cast_ofNat] using
        commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
          ((Nat.mul_le_mul hD hZ).trans (by decide)) (hZ.trans (by decide))
  · have hM : M ≠ ⊥ := by
      intro h
      apply hNK
      intro u hu
      have he : β u ∈ M := ⟨u,hu,rfl⟩
      rw [h] at he
      exact hβker ▸ MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp he)
    have hM2 : 2 ≤ Nat.card M := M.one_lt_card_iff_ne_bot.mpr hM
    have hMprod := M.card_eq_card_quotient_mul_card_subgroup
    rw [hH] at hMprod
    have hRetained : Nat.card (F.blockPerm.range ⧸ M) ≤ 128 := by
      have h := Nat.mul_le_mul_left (Nat.card (F.blockPerm.range ⧸ M)) hM2
      omega
    have hW : Nat.card f.ker ≤ 256 :=
      hfK.symm ▸ F.moving_normal_kernel_image_card_le_256 hU N hNK
    have hQ : Nat.card Q ≤ 32768 :=
      (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hW hRetained)
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 64 hQAb.ge hQ (by decide)
    have hZ := binary_quotient_center_le_256_of_rank_six_top F.blockPerm.range hU β
      F.blockPerm.rangeRestrict_surjective hpow hAb hTop hb N hND hnonab
    refine ⟨⊤,inferInstance,?_⟩
    simpa only [Nat.cast_ofNat] using
      commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
        ((Nat.mul_le_mul hD hZ).trans (by decide)) hZ

/-- info: 'Erdos1162.CyclicBlockCoordinates.rank_nine_extraspecial_k14_normalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rank_nine_extraspecial_k14_normalF

end Erdos1162.CyclicBlockCoordinates

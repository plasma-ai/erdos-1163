module

public import Erdos1162.BinaryLargeKernelCenter
public import Erdos1162.BinaryMovingNormalKernelImage
public import Erdos1162.BinaryOuterKernelProper
public import Erdos1162.BinaryRankNineRankSixTopUnitBudget
public import Erdos1162.BinarySmallRetainedTopNormalF32
import Mathlib.Tactic

/-!
# Unit Normal-F packet for small rank-six tops at rank nine

For a 2-group `U` with sixteen transitively permuted pair blocks, let `d` bound ambient normal
generators for all normal subgroups inside the pair kernel. A quotient in which more than `256`
kernel elements survive has center of order at most `2^d`. If `d = 4`, `U` is transitive of degree
thirty-two and rank nine, the top has rank six and order at most `128`, and the kernel needs at
least two ambient normal generators, every nonabelian quotient by a normal `N ≤ [U,U]` has the unit
Normal-F packet (`rank_nine_small_rank_six_top_normalF`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]

/-- A surviving pair kernel of order greater than 256 contains the actual
quotient center, whose order is bounded by the width of normal kernel subgroups. -/
theorem quotient_center_card_le_pow_of_large_surviving_kernel
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hK : 256 < Nat.card (F.blockKernel.map (QuotientGroup.mk' N))) (d : ℕ)
    (hbound : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel → normalGenerationNumber A ≤ d) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^d := by
  let beta := F.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let : (N.map beta).Normal := Subgroup.Normal.map inferInstance beta F.blockPerm.rangeRestrict_surjective
  let f := binaryRetainedTopMap beta N
  have hker := binaryRetainedTopMap_ker beta N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hPre := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hU N hK
  have hmap : Z.map f = ⊥ := by
    change (Subgroup.center (U ⧸ N)).map (binaryRetainedTopMap beta N) = ⊥
    rw [binaryRetainedTopMap_center_image,(Subgroup.map_eq_bot_iff (Z.comap q)).mpr (hbker.symm ▸ hPre),Subgroup.map_bot]
  have hpow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  have hZ := binary_quotient_center_card_le_map_mul_pow hU beta hpow N f hker d
    (fun A _ hA => hbound A (hbker ▸ hA))
  rwa [hmap,Subgroup.card_bot,one_mul] at hZ

/-- Every derived-denominator quotient of a rank-nine degree-thirty-two source
with rank-six top of order at most 128 has the unit Normal-F packet. -/
theorem rank_nine_small_rank_six_top_normalF [IsPretransitive U X]
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hrankTop : Group.rank F.blockPerm.range = 6) (hTop : Nat.card F.blockPerm.range ≤ 128)
    (hTwo : 2 ≤ normalGenerationNumber F.blockKernel)
    (hbound : ∀ (A : Subgroup U) [A.Normal], A ≤ F.blockKernel → normalGenerationNumber A ≤ 4)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  let q := QuotientGroup.mk' N
  let Z := Subgroup.center (U ⧸ N)
  let : (N.map beta).Normal := Subgroup.Normal.map inferInstance beta F.blockPerm.rangeRestrict_surjective
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta F.blockPerm.rangeRestrict_surjective N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hker : f.ker = F.blockKernel.map q := (binaryRetainedTopMap_ker beta N).trans (by rw [hbker])
  have hQuotTop := (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (N.map beta))).trans hTop
  have hSize := Subgroup.card_ker_mul_card_range F.blockPerm
  have hK := F.pair_kernel_card_le_32768_of_normal_rank_two hTwo
  have hTotal : Nat.card U ≤ 4194304 := hSize.symm.le.trans (Nat.mul_le_mul hK hTop)
  have hAb := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQab := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hAb
  let : IsMulCommutative beta.ker := by
    rw [hbker]
    exact IsMulCommutative.of_comm (fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm]))
  have hpow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  have hZ := binary_quotient_center_le_256_of_rank_six_top F.blockPerm.range hU beta
    F.blockPerm.rangeRestrict_surjective hpow hAb hrankTop (fun A _ hA => hbound A (hbker ▸ hA)) N hN hnonab
  have hTrivial (hNbot : N = ⊥) (hLarge : 256 < Nat.card f.ker) : Nat.card Z ≤ 2 := by
    have hSurv : 256 < Nat.card (F.blockKernel.map q) := hker ▸ hLarge
    have hPre := F.center_preimage_le_kernel_of_surviving_kernel_gt_256 hU N hSurv
    have hZK : Subgroup.center U ≤ F.blockKernel := by
      intro g hg
      apply hPre
      exact Subgroup.map_center_le_center (QuotientGroup.mk'_surjective N) ⟨g,hg,rfl⟩
    have hZZ := F.center_inter_pair_kernel_card_le_two
    rw [inf_eq_left.mpr hZK] at hZZ
    let e : (U ⧸ N) ≃* U := (QuotientGroup.quotientMulEquivOfEq hNbot).trans QuotientGroup.quotientBot
    change Nat.card (Subgroup.center (U ⧸ N)) ≤ 2
    rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact hZZ
  obtain ⟨V,hV,hCost,hZV⟩ := degreeThirtyTwo_small_retained_top_packet N f hf hQuotTop hTotal hQab.ge hZ
    (fun h => F.quotient_center_card_le_pow_of_large_surviving_kernel hU N (hker ▸ h) 4 hbound)
    hTrivial (e := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨V,hV,by simpa only [one_mul] using hCost,hZV⟩

end Erdos1162.CyclicBlockCoordinates

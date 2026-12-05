module

public import Erdos1162.BinaryDegreeThirtyTwoRegular45Tiny
public import Erdos1162.BinaryRankNineSmallRankSixTopNormalF
public import Erdos1162.BinaryRegularLargeLayers
public import Erdos1162.BinaryRegularEvenLayers
public import Erdos1162.BinaryLargeSectionCenter
public import Erdos1162.BlockKernelSections
import Mathlib.Tactic

/-!
# Unit Normal-F packet for the rank-nine regular45 inner kernel

For a transitive 2-group `U` of degree `32` and rank nine with pair coordinates on sixteen blocks, a
rank-six top and exactly three kernel normal generators, and inner coordinates whose top acts by
translations on `BitVec 3` with inner kernel the regular layer row `45`, every nonabelian quotient
by a normal `N ≤ [U, U]` has a normal `V` with `commutatorLog V + centralizerLog V ≤ 16` and
`centralizerLog V ≤ 8` (`rank_nine_regular45_normalF`).
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

open ElementaryEightModule BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} [IsPretransitive U X]
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8)) [IsPretransitive E.blockPerm.range (Fin 8)]

/-- A rank-nine source with regular45 inner kernel has the unit packet for
all original derived-denominator nonabelian quotients. -/
theorem rank_nine_regular45_normalF
    (hU : IsPGroup 2 U) (hCard : Nat.card X = 32) (hrank : Group.rank U = 9)
    (hRankTop : Group.rank F.blockPerm.range = 6) (hThree : normalGenerationNumber F.blockKernel = 3)
    (hSq : ∀ t : F.blockPerm.range, (E.blockPerm t)^2 = 1)
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3) (hc : Function.Surjective c)
    (he : ∀ t i,e (t • i) = c t ^^^ e i)
    (hRow : RegularLayerRow e (E.normalSpace E.blockKernel le_rfl) 45)
    (N : Subgroup U) [N.Normal] (hN : N ≤ commutator U)
    (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    ∃ V : Subgroup (U ⧸ N), V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
  let beta := F.blockPerm.rangeRestrict
  let H := F.blockPerm.range
  let q := QuotientGroup.mk' N
  let M := N.map beta
  have hbeta := F.blockPerm.rangeRestrict_surjective
  have hP := hU.of_surjective beta hbeta
  let : M.Normal := Subgroup.Normal.map inferInstance beta hbeta
  let Q := U ⧸ N
  let f := binaryRetainedTopMap beta N
  have hf := binaryRetainedTopMap_surjective beta hbeta N
  have hbker : beta.ker = F.blockKernel := F.blockPerm.ker_rangeRestrict
  have hfker : f.ker = F.blockKernel.map q := (binaryRetainedTopMap_ker beta N).trans (by rw [hbker])
  have hIcard : Nat.card E.blockKernel = 128 := by
    rw [←E.card_normalSpace_eq E.blockKernel le_rfl,
      Nat.card_congr ((elementaryEightLabelMap e).submoduleMap (E.normalSpace E.blockKernel le_rfl)).toEquiv]
    exact (card_mask_matches hRow).symm.trans regular_row45_mask_card
  have hHCard : Nat.card H = 1024 := by
    have h := Subgroup.card_ker_mul_card_range E.blockPerm
    rw [hIcard,E.card_top_eq_eight_of_elementary hSq] at h
    exact h.symm
  have hHCenter : Nat.card (Subgroup.center H) ≤ 2 := by
    have hlarge : 16 * Nat.card ((⊥ : Subgroup H) ⊓ E.blockKernel : Subgroup H) < Nat.card E.blockKernel := by
      rw [bot_inf_eq,Subgroup.card_bot,hIcard]
      decide
    apply E.card_center_le_two_of_le_blockKernel
    intro g hg
    exact E.center_preimage_le_kernel_of_large_section hP ⊥ hlarge
      (Subgroup.map_center_le_center (QuotientGroup.mk'_surjective (⊥ : Subgroup H)) ⟨g,hg,rfl⟩)
  have hBound (A : Subgroup U) [A.Normal] (hA : A ≤ F.blockKernel) : normalGenerationNumber A ≤ 3 := by
    apply F.normalGen_le_of_top_module_seeds A hA
    exact E.generated_le_three_of_elementary_eight_top_with_pairs hSq
      (fun i j _ => E.regular_top_pairs_of_head_row45 e hRow i j) _ (F.normalSpace_stable A hA)
  have hBound' (A : Subgroup U) [A.Normal] (hA : A ≤ beta.ker) : normalGenerationNumber A ≤ 3 := hBound A (hbker ▸ hA)
  have hUab := card_abelianization_of_rank_eq_nine_of_card_eq_thirtyTwo U hU hCard hrank
  have hQab := (abelianization_card_eq_of_quotient_le_commutator N hN).trans hUab
  have hPow (k : beta.ker) : (k : U)^2 = 1 :=
    congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hbker ▸ k.property⟩)
  by_cases hNK : N ≤ F.blockKernel
  · have hMbot : M = ⊥ := (Subgroup.map_eq_bot_iff N).mpr (hbker.symm ▸ hNK)
    let eM : H ⧸ M ≃* H := (QuotientGroup.quotientMulEquivOfEq hMbot).trans QuotientGroup.quotientBot
    have hBCard : Nat.card (H ⧸ M) = 1024 := (Nat.card_congr eM.toEquiv).trans hHCard
    have hFinish (hW : Nat.card f.ker ≤ 4096) :
        ∃ V : Subgroup Q, V.Normal ∧ commutatorLog V + centralizerLog V ≤ 16 ∧ centralizerLog V ≤ 8 := by
      have hTotal := Subgroup.card_ker_mul_card_of_surjective hf
      rw [hBCard] at hTotal
      by_cases hsmall : Nat.card f.ker ≤ 256
      · have hZTop : Nat.card (Subgroup.center (H ⧸ M)) ≤ 2 :=
          (Nat.card_congr (Subgroup.centerCongr eM).toEquiv).le.trans hHCenter
        have hZMap := (Subgroup.card_le_of_le (Subgroup.map_center_le_center hf)).trans hZTop
        have hZ := (binary_quotient_center_card_le_map_mul_pow hU beta hPow N f
          (binaryRetainedTopMap_ker beta N) 3 hBound').trans (Nat.mul_le_mul_right _ hZMap)
        have hQ : Nat.card Q ≤ 512*512 := calc
          _ = Nat.card f.ker*1024 := hTotal.symm
          _ ≤ 256*1024 := Nat.mul_le_mul_right 1024 hsmall
          _ = _ := by norm_num
        have hD := commutator_card_le_of_card_and_abelianization_lower 512 512 hQab.ge hQ (by norm_num)
        refine ⟨⊤,inferInstance,?_⟩
        simpa only [Nat.cast_ofNat] using
          commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
            ((Nat.mul_le_mul hD hZ).trans (by norm_num)) (hZ.trans (by norm_num))
      · have hLarge : 256 < Nat.card (F.blockKernel.map q) := hfker ▸ lt_of_not_ge hsmall
        have hZ := F.quotient_center_card_le_pow_of_large_surviving_kernel hU N hLarge 3 hBound
        have hQ : Nat.card Q ≤ 512*8192 := calc
          _ = Nat.card f.ker*1024 := hTotal.symm
          _ ≤ 4096*1024 := Nat.mul_le_mul_right 1024 hW
          _ = _ := by norm_num
        have hD := commutator_card_le_of_card_and_abelianization_lower 512 8192 hQab.ge hQ (by norm_num)
        refine ⟨⊤,inferInstance,?_⟩
        simpa only [Nat.cast_ofNat] using
          commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
            ((Nat.mul_le_mul hD hZ).trans (by norm_num)) (hZ.trans (by norm_num))
    by_cases hDim : Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) ≤ 12
    · apply hFinish
      have hSize : Nat.card F.blockKernel ≤ 4096 := by
        rw [←F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) hDim
      rw [hfker]
      exact (Nat.le_of_dvd Nat.card_pos (F.blockKernel.card_map_dvd q)).trans hSize
    · have hLargeDim : 11 < Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl) := by omega
      obtain ⟨hL,hS | hS⟩ := F.regular45_large_head_three_layers E e c hc he hRow hU hThree hLargeDim
      · by_cases hSmall : Nat.card N ≤ 8
        · have hEvenI := regularRow45_eq_evenSpace _ e hRow
          have hEvenO := E.eq_evenSpace_of_full_pair_layers _ hL (regularRow45_eq_evenSpace _ e hS.1)
          exact F.regular45_augmentation_tiny_normalF_packet E hU e c hc he hEvenI hEvenO N hNK hSmall
        · apply hFinish
          have hWCard : Nat.card F.blockKernel ≤ 32768 := F.pair_kernel_card_le_32768_of_normal_rank_two (by omega)
          have hEq := q.ker.relIndex_mul_card (K := F.blockKernel)
          rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',inf_eq_left.mpr hNK,←hfker] at hEq
          have h := Nat.mul_le_mul_left (Nat.card f.ker) (show 8 ≤ Nat.card N from by omega)
          omega
      · exact False.elim (hDim hS.2.le)
  · have hMne : M ≠ ⊥ := fun hm => hNK (hbker ▸ (Subgroup.map_eq_bot_iff N).mp hm)
    have hMtwo : 2 ≤ Nat.card M := M.one_lt_card_iff_ne_bot.mpr hMne
    have hMcard := M.card_mul_index
    change Nat.card M * Nat.card (H ⧸ M) = Nat.card H at hMcard
    rw [hHCard] at hMcard
    have hBCard : Nat.card (H ⧸ M) ≤ 512 := by
      have h := Nat.mul_le_mul_right (Nat.card (H ⧸ M)) hMtwo
      omega
    have hW : Nat.card f.ker ≤ 256 := hfker.symm ▸ F.moving_normal_kernel_image_card_le_256 hU N hNK
    have hTotal : Nat.card Q ≤ 131072 :=
      (Subgroup.card_ker_mul_card_of_surjective hf).symm.le.trans (Nat.mul_le_mul hW hBCard)
    have hD := commutator_card_le_of_card_and_abelianization_lower 512 256 hQab.ge hTotal (by decide)
    let : IsMulCommutative beta.ker := by
      rw [hbker]
      exact IsMulCommutative.of_comm (fun a b => F.displacementVector_injective (by rw [map_mul,map_mul,mul_comm]))
    have hZ := binary_quotient_center_le_256_of_rank_six_top H hU beta hbeta hPow hUab hRankTop
      (fun A _ hA => (hBound' A hA).trans (by decide)) N hN hnonab
    refine ⟨⊤,inferInstance,?_⟩
    simpa only [Nat.cast_ofNat] using
      commutatorLog_top_add_centralizerLog_top_le_of_card_mul_le (b := 16) (c := 8)
        ((Nat.mul_le_mul hD hZ).trans (by norm_num)) hZ

end Erdos1162.CyclicBlockCoordinates

module

public import Erdos1162.BinaryDegreeThirtyTwoCoarseUnit
public import Erdos1162.BinaryLargeKernelCenter
public import Erdos1162.BinaryQuotientJointBudget
public import Erdos1162.BinaryRetainedTop
public import Erdos1162.BinaryRankFiveTopCenter
public import Erdos1162.ElementaryBinaryActionChart

/-!
# Quotient centers above a rank-five pair top

For a 2-group `U` with a transitive rank-five top on sixteen pair blocks,
`rank_five_top_quotient_center_bounds` gives `|Z(U/N)| ≤ 256` whenever `N` is normal in `U`,
`N ≤ U'` and `U/N` is nonabelian. The bound improves to 128 when `|N| = 2`. Assuming the derived
order bound `|G'| ≤ 1024` for the rank-nine degree-32 sources with kernel head four and top rank
five, `degreeThirtyTwo_head_four_top_five_normalF_of_derived_order` gives `RankNineUnitWitness 4 5`.
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  [IsPretransitive F.blockPerm.range (Fin 16)]

/-- The quotient center above a rank-five pair top has order at most 256.
An order-two derived denominator reduces this to 128. -/
theorem rank_five_top_quotient_center_bounds (hU : IsPGroup 2 U)
    (hrank : Group.rank F.blockPerm.range = 5) (N : Subgroup U) [N.Normal]
    (hN : N ≤ commutator U) (hnonab : ¬ ∀ x y : U ⧸ N, x*y=y*x) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 256 ∧
      (Nat.card N = 2 → Nat.card (Subgroup.center (U ⧸ N)) ≤ 128) := by
  let beta := F.blockPerm.rangeRestrict
  let H := F.blockPerm.range
  let J := N.map beta
  let Z := Subgroup.center (U ⧸ N)
  let q := QuotientGroup.mk' N
  let P := Z.comap q
  let M := P.map beta
  let A := P ⊓ beta.ker
  let B := N ⊓ beta.ker
  have hb := F.blockPerm.rangeRestrict_surjective
  have hBetaK : beta.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
  have hH := hU.of_surjective beta hb
  let : J.Normal := Subgroup.Normal.map inferInstance beta hb
  let qH := QuotientGroup.mk' J
  let f := binaryRetainedTopMap beta N
  let I := Z.map f
  have hf := binaryRetainedTopMap_surjective beta hb N
  have hfker := binaryRetainedTopMap_ker beta N
  have hi : I ≤ Subgroup.center (H ⧸ J) := by
    rintro _ ⟨z,hz,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    obtain ⟨y,rfl⟩ := hf x
    simpa only [map_mul] using congrArg f (Subgroup.mem_center_iff.mp hz y)
  obtain ⟨hAb,hQZ⟩ := degreeSixteen_rank_five_abelianization_and_center H hH hrank
  have hJ : J ≤ commutator H := (Subgroup.map_mono hN).trans_eq (map_commutator_of_surjective hb)
  have hNleP : N ≤ P := by
    intro x hx
    change q x ∈ Z
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Z.one_mem
  have hnonfull : M ≠ ⊤ := by
    intro hM
    have hComm : IsMulCommutative F.blockKernel := IsMulCommutative.of_comm (fun a b => by
      apply F.displacementVector_injective
      rw [map_mul,map_mul,mul_comm])
    let : IsMulCommutative beta.ker := hBetaK.symm ▸ hComm
    exact hnonab (quotient_commutes_of_center_preimage_maps_top beta N hM)
  have hI : Nat.card I ≤ 16 := by
    by_cases hcomm : IsMulCommutative (H ⧸ J)
    · have hJeq : J = commutator H := le_antisymm hJ
        (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm)
      have hQ : Nat.card (H ⧸ J) = 32 :=
        (Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hJeq).toEquiv).trans hAb
      have hIeq : I = M.map qH := binaryRetainedTopMap_center_image beta N
      have hIproper : I ≠ ⊤ := by
        intro hh
        apply hnonfull
        have hjM := Subgroup.map_mono (f := beta) hNleP
        have hm : qH.ker ≤ M := (QuotientGroup.ker_mk' J).trans_le hjM
        rw [hIeq] at hh
        rw [← Subgroup.comap_map_eq_self hm,hh,Subgroup.comap_top]
      have hc := I.index_mul_card
      have htwo : 2 ≤ I.index := I.one_lt_index_of_ne_top hIproper
      have h := Nat.mul_le_mul_right (Nat.card I) htwo
      rw [hc,hQ] at h
      omega
    · exact (Subgroup.card_le_of_le hi).trans (hQZ J hJ (fun hh => hcomm (IsMulCommutative.of_comm hh)))
  have hsq : ¬ ∀ g : U, (F.blockPerm g)^2 = 1 := by
    intro hs
    have hpow (t : H) : t^2 = 1 := by
      obtain ⟨g,rfl⟩ := hb t
      exact Subtype.ext (hs g)
    obtain ⟨_,c,_⟩ := elementaryBinary_action_chart (0 : Fin 16) 4 (by simp) hpow
    have hc : Nat.card H = 16 := by
      rw [Nat.card_congr c.toEquiv]
      change Nat.card (Fin 4 → ZMod 2) = 16
      rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]
      decide
    have h := Nat.card_le_card_of_surjective (Abelianization.of : H →* Abelianization H)
      (QuotientGroup.mk'_surjective (commutator H))
    omega
  have hbnd : Nat.card Z ≤ Nat.card I * 16 := by
    apply binary_quotient_center_card_le_map_mul_pow hU beta
      (fun k => congrArg Subtype.val (F.bits_square_eq_one ⟨k.val,hBetaK ▸ k.property⟩)) N f hfker 4
    intro C hC hCK
    let : C.Normal := hC
    have h := F.normalGenerationNumber_le_card_div_four hU inferInstance hsq (hBetaK ▸ hCK)
    simpa only [Nat.card_fin] using h
  refine ⟨hbnd.trans ((Nat.mul_le_mul_right 16 hI).trans (by decide)),?_⟩
  intro hN2
  by_cases hNK : N ≤ beta.ker
  · have hjbot : J = ⊥ := (Subgroup.map_eq_bot_iff N).mpr hNK
    let e : H ⧸ J ≃* H := (QuotientGroup.quotientMulEquivOfEq hjbot).trans QuotientGroup.quotientBot
    have hZ : Nat.card (Subgroup.center (H ⧸ J)) ≤ 8 := by
      rw [Nat.card_congr (Subgroup.centerCongr e).toEquiv]
      exact degreeSixteen_rank_five_center_le_eight H hH hrank
    exact hbnd.trans ((Nat.mul_le_mul_right 16 ((Subgroup.card_le_of_le hi).trans hZ)).trans (by decide))
  have hjne : J ≠ ⊥ := fun hh => hNK ((Subgroup.map_eq_bot_iff N).mp hh)
  have hjtwo : 2 ≤ Nat.card J := J.one_lt_card_iff_ne_bot.mpr hjne
  have hcard := beta.ker.relIndex_mul_card (K := N)
  rw [Subgroup.relIndex_ker,inf_comm,hN2] at hcard
  have hbcard : Nat.card B = 1 := by
    have hm := Nat.mul_le_mul_right (Nat.card B) hjtwo
    change Nat.card J * Nat.card B = 2 at hcard
    rw [hcard] at hm
    have hp : 0 < Nat.card B := Nat.card_pos
    omega
  have hB : B = ⊥ := by
    by_contra hn
    have h := B.one_lt_card_iff_ne_bot.mpr hn
    omega
  have hAC : A ≤ Subgroup.center U ⊓ F.blockKernel := by
    intro a ha
    refine ⟨Subgroup.mem_center_iff.mpr ?_,hBetaK ▸ ha.2⟩
    intro g
    apply commutatorElement_eq_one_iff_mul_comm.mp
    have hNmem : ⁅g,a⁆ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q ⁅g,a⁆ = 1
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha.1 (q g))
    have hKmem : ⁅g,a⁆ ∈ beta.ker :=
      Subgroup.commutator_le_right ⊤ beta.ker
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) ha.2)
    exact Subgroup.mem_bot.mp (hB ▸ (⟨hNmem,hKmem⟩ : ⁅g,a⁆ ∈ B))
  have hA2 := (Subgroup.card_le_of_le hAC).trans F.center_inter_pair_kernel_card_le_two
  have hZeq := binary_quotient_center_card_mul_card_kernel_intersection beta N f hfker
  change Nat.card Z * Nat.card B = Nat.card I * Nat.card A at hZeq
  rw [hbcard,mul_one] at hZeq
  exact hZeq.le.trans ((Nat.mul_le_mul hI hA2).trans (by decide))

end Erdos1162.CyclicBlockCoordinates

namespace Erdos1162.BinaryNormalF

/-- A source derived-order bound closes the rank-nine Normal-F cell with
actual kernel head four and actual top rank five. -/
theorem degreeThirtyTwo_head_four_top_five_normalF_of_derived_order
    (hD : ∀ (G : Subgroup (Perm (Fin 32))) [IsPretransitive G (Fin 32)]
      (F : CyclicBlockCoordinates G 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)],
      IsPGroup 2 G → Group.rank G = 9 → normalGenerationNumber F.blockKernel = 4 → Group.rank F.blockPerm.range = 5 →
      Nat.card (commutator G) ≤ 1024) : RankNineUnitWitness 4 5 := by
  intro G hG htrans hRank F hF hHead hTop N hNormal hN hnonab
  let : IsPretransitive G (Fin 32) := htrans
  let : IsPretransitive F.blockPerm.range (Fin 16) := hF
  have hZG : Nat.card (Subgroup.center G) ≤ 32 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _
      (faithful_transitive_center_eval_injective (0 : Fin 32))
  obtain ⟨hZQ,hZsmall⟩ := F.rank_five_top_quotient_center_bounds hG hTop N hN hnonab
  exact degreeThirtyTwo_unit_packet_of_coarse_card_bounds hG (hD G F hG hRank hHead hTop) hZG
    N hN hZQ (fun h _ => hZsmall h)

end Erdos1162.BinaryNormalF

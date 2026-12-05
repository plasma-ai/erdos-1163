module

public import Erdos1162.BinaryHighTopModelDispatch
public import Erdos1162.BinaryHighTopDerivedProfile
public import Erdos1162.BinaryHighTopQuotientEnvelope
public import Erdos1162.BinaryHighTopProperFData
public import Erdos1162.BinaryExtraspecialNormalFUnitCore
public import Erdos1162.NormalGenerationGapAbelianization
import Erdos1162.RegularDegreeSixteenExcessOneNormalF

/-!
# Unit Normal-F packet for the large pair-top branch

In the large pair-top branch of degree-sixteen excess one: for a 2-group `U` of rank five with
exponent-two abelianization and pair coordinates on eight transitively permuted blocks whose top has
order more than `32`, every normal `N ≤ [U, U]` with nonabelian quotient gives a normal subgroup `W`
of `U / N` with `commutatorLog W + centralizerLog W ≤ 8` and `centralizerLog W ≤ 4`
(`large_top_rank_five_normalF_packet`). The same holds with exponent two replaced by
`|Abelianization U| = 32` (`large_top_rank_five_normalF_packet_of_abelianization_card`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction TreeSylowEight BinaryPermutationGeneration ExtraspecialBinaryModule
open BinaryHighTop BinaryNormalF

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))
  [IsPretransitive F.blockPerm.range (Fin 8)]

/-- Every actual nonabelian rank-preserving denominator for the large pair-top
branch of degree-sixteen excess one has the unit Normal-F packet. -/
theorem large_top_rank_five_normalF_packet
    (hU : IsPGroup 2 U) (hrank : Group.rank U = 5)
    (hexp : ∀ a : Abelianization U, a^2 = 1) (hlarge : 32 < Nat.card F.blockPerm.range)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  obtain ⟨p,G,m,k,ht,hG,hE,hlarge',hpair,_,hK,hR⟩ :=
    F.large_top_rank_five_model_dispatch hU hrank.ge hexp hlarge
  let P := F.relabelBlocks p
  let : IsPretransitive P.blockPerm.range (Fin 8) := (F.isPretransitive_reindex_iff p).mpr inferInstance
  let K := P.normalSpace P.blockKernel le_rfl
  let R := binaryAugmentation P.blockPerm.range K
  let B := N ⊓ P.blockKernel
  let A := P.normalSpace B inf_le_right
  let J := N.map P.blockPerm
  let CJ := J.comap elementPermutation
  have hKg := P.high_top_normalGen_kernel hU hrank.ge hlarge'
  obtain ⟨_,_,hderived,hDK,hdmask⟩ :=
    P.high_top_derived_profile hU ht hG hpair hrank hexp hKg
  have hAker : A ≤ R := by
    rw [show R = binaryAugmentation P.blockPerm.range K from rfl,
      ← P.normalSpace_relativeDenominator_eq_augmentation P.blockKernel le_rfl]
    apply P.normalSpace_mono _ _
    rw [hDK]
    exact le_inf inf_le_right (inf_le_left.trans hND)
  have hstabA : Stable ExtraspecialBlock.finBlock A := by
    intro g v hv
    exact P.normalSpace_stable B inf_le_right ⟨g.val,hE g.property⟩ v hv
  obtain ⟨a,ha⟩ := exists_moduleMask A hstabA
  obtain ⟨j,hjlist,hj⟩ := fast_census_complete CJ
  have hJderived : J ≤ (commutator P.blockPerm.range).map P.blockPerm.range.subtype := by
    change N.map (P.blockPerm.range.subtype.comp P.blockPerm.rangeRestrict) ≤ _
    rw [← Subgroup.map_map]
    apply Subgroup.map_mono
    rw [← map_commutator_of_surjective P.blockPerm.rangeRestrict_surjective]
    exact Subgroup.map_mono hND
  have hJmask := subgroup_mask_join hj hdmask (Subgroup.comap_mono hJderived)
  have hJtop : J ≤ P.blockPerm.range := Subgroup.map_le_range P.blockPerm N
  have hJrange : J ≤ elementPermutation.range := by
    rw [ht] at hJtop
    exact hJtop.trans (Subgroup.map_le_range elementPermutation G)
  have hJcard : Nat.card J = (maskRow j).card :=
    (card_comap_elementPermutation J hJrange).symm.trans (subgroup_card_eq_row hj)
  have hAcard : Nat.card A = axisCodeCount a := card_of_codedSpan A (moduleBasis a)
    (axis_codedSpan_nodup a).1 (fun v => (ha v).trans (inMask_span _ _))
  have hKcard' : Nat.card K = axisCodeCount k := card_of_codedSpan K (moduleBasis k)
    (axis_codedSpan_nodup k).1 (fun v => (hK v).trans (inMask_span _ _))
  have hKcard : Nat.card P.blockKernel = axisCodeCount k :=
    (P.card_normalSpace_eq _ _).symm.trans hKcard'
  have hNcard : Nat.card N = denominatorSize a j := by
    have hc := P.blockKernel.relIndex_mul_card (K := N)
    rw [Subgroup.relIndex_ker,inf_comm] at hc
    change Nat.card J * Nat.card B = Nat.card N at hc
    rw [← P.card_normalSpace_eq B inf_le_right,hAcard,hJcard,Nat.mul_comm] at hc
    exact hc.symm
  have hprod : Nat.card (commutator (U ⧸ N)) * Nat.card N = 2 * axisCodeCount k := by
    have hc := N.relIndex_mul_card (K := commutator U)
    have hidx : N.relIndex (commutator U) = Nat.card (commutator (U ⧸ N)) := by
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N),← Subgroup.relIndex_ker]
      exact congrArg (fun H : Subgroup U => H.relIndex (commutator U))
        (QuotientGroup.ker_mk' N).symm
    rwa [hidx,inf_eq_left.mpr hND,hderived,hKcard] at hc
  have hnoncomm : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
  have hnonbot : commutator (U ⧸ N) ≠ ⊥ := fun h => hnoncomm ((commutator_eq_bot_iff _).mp h)
  have hlt : denominatorSize a j < 2 * axisCodeCount k := by
    rw [← hNcard,← hprod]
    have hc := (commutator (U ⧸ N)).one_lt_card_iff_ne_bot.mpr hnonbot
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hc (Nat.card_pos (α := N))
  have htriv := denominator_top_test P N hj hK ha
  rcases quotientEnvelopeCheck m k a j hjlist hpair (mask_join_of_subspace_le ha hR hAker)
      hJmask hlt htriv with ⟨he,rfl,hsmall⟩ | ⟨hd,hz,hcost,hz4⟩
  · rw [he] at hG
    exact P.high_top_properF_packet G ht hG hK N a hsmall ha
  · have hD : Nat.card (commutator (U ⧸ N)) ≤ 2 ^ highDerivedBits k a j := by
      rw [← hNcard,Nat.mul_comm (Nat.card N)] at hd
      exact Nat.le_of_mul_le_mul_right (hprod.trans_le hd) Nat.card_pos
    have hZ : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2 ^ highCenterBits (highDerivedBits k a j) := by
      have hc := P.center_card_le_top_axes rfl N
      have hfixed := fixedAxis_card_le_codes hE hK ha
      have hactors := topAxis_card_le_codes ht hG hj hpair hK ha
      have hm := hc.trans ((Nat.mul_le_mul hfixed hactors).trans hz)
      rw [← hNcard,Nat.mul_comm (Nat.card N)] at hm
      exact Nat.le_of_mul_le_mul_right hm Nat.card_pos
    exact exists_normal_subgroup_log_bound_of_card_bounds hD hZ hcost hz4

/-- The source rank and abelianization order suffice to supply square-triviality. -/
theorem large_top_rank_five_normalF_packet_of_abelianization_card
    (hU : IsPGroup 2 U) (hlarge : 32 < Nat.card F.blockPerm.range) (hrank : Group.rank U = 5)
    (hAb : Nat.card (Abelianization U) = 32) (N : Subgroup U) [N.Normal]
    (hND : N ≤ commutator U) (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let : Finite (Abelianization U) := Finite.of_surjective Abelianization.of
    (QuotientGroup.mk'_surjective (commutator U))
  let s := powMonoidHom (α := Abelianization U) 2
  have hs : Nat.card s.ker = 2^Group.rank U := card_abelianization_sq_ker hU
  have ht : s.ker = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [Subgroup.card_top,hAb,hs,hrank]
    decide)
  have hexp (a : Abelianization U) : a^2 = 1 := by
    have ha : a ∈ s.ker := by rw [ht]; exact Subgroup.mem_top _
    exact MonoidHom.mem_ker.mp ha
  exact F.large_top_rank_five_normalF_packet hU hrank hexp hlarge N hND hnonab

end Erdos1162.CyclicBlockCoordinates

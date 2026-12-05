module

public import Erdos1162.BinaryExtraspecialNormalFUnitEnvelopes
public import Erdos1162.QuotientLogarithms
import Erdos1162.RegularDegreeSixteenExcessOneNormalF
public import Erdos1162.BinarySmallOrderStructure

/-!
# Unit packet from the whole quotient over the extraspecial top

For a pair frame with extraspecial eight-block top and `|Uᵃᵇ| = 32`, let `N` be normal in `U` with
`N ≤ U'` and `U/N` nonabelian. `extraspecial_unit_packet_of_full_axes` gives a normal subgroup `W`
of `U/N` with `commutatorLog W + centralizerLog W ≤ 8` and `centralizerLog W ≤ 4`, assuming this
conclusion in the case where the kernel normal space is full, `N` lies in the block kernel and its
axis is zero or constant.
-/

public section

set_option autoImplicit false

namespace Erdos1162

namespace BinaryNormalF

end BinaryNormalF

namespace CyclicBlockCoordinates

open Equiv BinaryNormalF BinaryPermutationGeneration ExtraspecialBinaryModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

omit [Finite X] in
private theorem quotient_derived_mul_card (N : Subgroup U) [N.Normal]
    (hN : N ≤ commutator U) :
    Nat.card (commutator (U ⧸ N)) * Nat.card N = Nat.card (commutator U) := by
  have h := N.relIndex_mul_card (K := commutator U)
  have hidx : N.relIndex (commutator U) = Nat.card (commutator (U ⧸ N)) := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N),← Subgroup.relIndex_ker]
    exact congrArg (fun H : Subgroup U => H.relIndex (commutator U))
      (QuotientGroup.ker_mk' N).symm
  rwa [hidx,inf_eq_left.mpr hN] at h

private theorem normalF_unit_center_le_of_source_card (N : Subgroup U) [N.Normal]
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a)
    (b k z : ℕ) (hb : 0 < b) (hN : 2*b ≤ Nat.card N)
    (hsource : Nat.card U = 32*k) (hsmall : 4*k ≤ b*2^z) :
    Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^z := by
  let Z := Subgroup.center (U ⧸ N)
  have hnoncomm : ¬ IsMulCommutative (U ⧸ N) := fun h => hnonab h.is_comm.comm
  have hcenter : 4 * Nat.card Z ≤ Nat.card (U ⧸ N) := by
    rw [← Z.index_mul_card]
    exact Nat.mul_le_mul_right _ (four_le_index_center_of_not_isMulCommutative hnoncomm)
  have hprod := N.card_eq_card_quotient_mul_card_subgroup
  have hc : (Nat.card Z * b) * 8 ≤ (2^z * b) * 8 := calc
    _ = (4 * Nat.card Z) * (2 * b) := by
      rw [show (8 : ℕ) = 4*2 by decide]
      ac_rfl
    _ ≤ Nat.card (U ⧸ N) * Nat.card N := Nat.mul_le_mul hcenter hN
    _ = 32*k := hprod.symm.trans hsource
    _ = (4*k)*8 := by
      rw [show (32 : ℕ) = 4*8 by decide]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ((hsmall).trans_eq (Nat.mul_comm _ _))
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hc (by decide)) hb

/-- Except for the zero and constant axes in the full kernel, the whole quotient
provides the unit Normal-F packet for the actual rank-preserving denominator. -/
theorem extraspecial_unit_packet_of_full_axes
    (htop : F.blockPerm.range = ExtraspecialBlock.finBlock) (hAb : Nat.card (Abelianization U) = 32)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a)
    (hproperF : F.normalSpace F.blockKernel le_rfl = ⊤ → N ≤ F.blockKernel →
      ∀ a : Fin 15, a = 0 ∨ a = 1 →
        (∀ v : BitVec 8, vector v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right ↔
          inMask (moduleMask a) v = true) →
        ∃ W : Subgroup (U ⧸ N), W.Normal ∧
          commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let B := N ⊓ F.blockKernel
  let K := F.normalSpace F.blockKernel le_rfl
  let A := F.normalSpace B inf_le_right
  have hcardK : Nat.card K = Nat.card F.blockKernel := F.card_normalSpace_eq _ _
  have hcardA : Nat.card A = Nat.card B := F.card_normalSpace_eq _ _
  have hsource : Nat.card U = 32 * Nat.card K := by
    have hc := Subgroup.card_ker_mul_card_range F.blockPerm
    have ht : Nat.card ExtraspecialBlock.finBlock = 32 :=
      (Nat.card_congr ExtraspecialBlock.relabel.toEquiv).symm.trans ExtraspecialBlock.card_block
    rw [htop,ht,← hcardK] at hc
    exact hc.symm.trans (Nat.mul_comm _ _)
  have hD : Nat.card (commutator U) = Nat.card K := by
    have hc := (commutator U).index_mul_card
    change Nat.card (Abelianization U) * Nat.card (commutator U) = Nat.card U at hc
    rw [hAb,hsource] at hc
    exact Nat.eq_of_mul_eq_mul_left (by decide) hc
  have hprod := quotient_derived_mul_card N hND
  rw [hD] at hprod
  have hstabK : Stable ExtraspecialBlock.finBlock K := by
    rw [← htop]
    exact F.normalSpace_stable _ _
  have hstabA : Stable ExtraspecialBlock.finBlock A := by
    rw [← htop]
    exact F.normalSpace_stable _ _
  have hAK : A ≤ K := F.normalSpace_mono _ _ inf_le_right
  obtain ⟨hker,hnonker⟩ := unitAxisEnvelope hstabK hstabA hAK
  have hcenter := F.normalF_center_axis_capacities htop N
  by_cases hN : N ≤ F.blockKernel
  · rcases hker with ⟨hfull,a,ha,hmask⟩ | ⟨d,z,hd,hz,hbudget,hz4⟩
    · exact hproperF hfull hN a ha hmask
    · have ha : Nat.card A = Nat.card N := by
        rw [hcardA,show B = N from inf_eq_left.mpr hN]
      have hdQ : Nat.card (commutator (U ⧸ N)) ≤ 2^d := by
        rw [ha,Nat.mul_comm] at hd
        exact Nat.le_of_mul_le_mul_right (hprod.trans_le hd) Nat.card_pos
      have hc := (hcenter.2 hN).trans hz
      rw [ha] at hc
      have hzQ := Nat.le_of_mul_le_mul_right (hc.trans_eq (Nat.mul_comm _ _))
        (Nat.card_pos (α := N))
      exact exists_normal_subgroup_log_bound_of_card_bounds hdQ hzQ hbudget hz4
  · have hdouble : 2 * Nat.card A ≤ Nat.card N := by
      have hcard := F.blockKernel.relIndex_mul_card (K := N)
      rw [Subgroup.relIndex_ker,inf_comm] at hcard
      have hmap : N.map F.blockPerm ≠ ⊥ := by
        intro he
        apply hN
        intro u hu
        have hm : F.blockPerm u ∈ N.map F.blockPerm := ⟨u,hu,rfl⟩
        rw [he] at hm
        exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp hm)
      rw [hcardA,← hcard]
      exact Nat.mul_le_mul_right _ ((N.map F.blockPerm).one_lt_card_iff_ne_bot.mpr hmap)
    obtain ⟨d,z,hd,hz,hbudget,hz4⟩ := hnonker
    have hdQ : Nat.card (commutator (U ⧸ N)) ≤ 2^d := by
      have hc := Nat.mul_le_mul_left (Nat.card (commutator (U ⧸ N))) hdouble
      rw [hprod] at hc
      exact Nat.le_of_mul_le_mul_right (hc.trans (hd.trans_eq (Nat.mul_comm _ _)))
        (Nat.mul_pos (by decide) (Nat.card_pos (α := A)))
    have hzQ : Nat.card (Subgroup.center (U ⧸ N)) ≤ 2^z := by
      rcases hz with hc | hc
      · have hmul := Nat.mul_le_mul_right (2^z) hdouble
        have hcap := (hcenter.1.trans hc).trans hmul
        exact Nat.le_of_mul_le_mul_right (hcap.trans_eq (Nat.mul_comm _ _))
          (Nat.card_pos (α := N))
      · exact normalF_unit_center_le_of_source_card N hnonab _ _ _ Nat.card_pos hdouble hsource hc
    exact exists_normal_subgroup_log_bound_of_card_bounds hdQ hzQ hbudget hz4

end CyclicBlockCoordinates

end Erdos1162

module

public import Erdos1162.BinaryExtraspecialNormalFUnitCore
public import Erdos1162.ExtraspecialFullProperF
public import Erdos1162.ExtraspecialFullProperFData
public import Erdos1162.NormalGenerationGapAbelianization

/-!
# Unit Normal-F packets over the extraspecial top

`extraspecial_unit_normalF_packet_of_derived_denominator` shows that over the extraspecial
eight-block top with `|U^ab| = 32`, every nonabelian quotient by a normal subgroup inside the
derived subgroup has a normal subgroup `W` with `commutatorLog W + centralizerLog W ≤ 8` and
`centralizerLog W ≤ 4`. `extraspecial_rank_five_normalF_packet` gives the same packet for
rank-preserving nonabelian quotients of rank-five actions whose abelianization has exponent two, the
extraspecial degree-sixteen excess-one case.
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv BinaryNormalF ExtraspecialBinaryModule

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- A literal extraspecial top with abelianization order 32 and derived
denominator has the unit Normal-F packet in the actual nonabelian quotient. -/
theorem extraspecial_unit_normalF_packet_of_derived_denominator
    (htop : F.blockPerm.range = ExtraspecialBlock.finBlock) (hAb : Nat.card (Abelianization U) = 32)
    (N : Subgroup U) [N.Normal] (hND : N ≤ commutator U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  apply F.extraspecial_unit_packet_of_full_axes htop hAb N hND hnonab
  intro hfull _ a ha hA
  obtain ⟨B,C,hC,hAC,hzdisp,hBdisp,hCcard,hcenter⟩ :=
    exists_fullProperF_axis_data _ a ha hA
  exact F.extraspecial_full_properF_packet htop hfull N
    properF_centralTop properF_centralTop_mem_center B C hC hAC hzdisp hBdisp hCcard hcenter

/-- The extraspecial degree-sixteen excess-one case for every rank-preserving
nonabelian quotient of the original rank-five action. -/
theorem extraspecial_rank_five_normalF_packet
    (hU : IsPGroup 2 U) (htop : F.blockPerm.range = ExtraspecialBlock.finBlock)
    (hrank : Group.rank U = 5) (hexp : ∀ a : Abelianization U, a^2 = 1)
    (N : Subgroup U) [N.Normal] (hquot : Group.rank (U ⧸ N) = Group.rank U)
    (hnonab : ¬ ∀ a b : U ⧸ N, a*b = b*a) :
    ∃ W : Subgroup (U ⧸ N), W.Normal ∧
      commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  have hAb := card_abelianization_of_sq_eq_one hU hexp
  rw [hrank] at hAb
  have hND := ker_le_commutator_of_rank_eq hU
    (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hexp hquot
  rw [QuotientGroup.ker_mk'] at hND
  exact F.extraspecial_unit_normalF_packet_of_derived_denominator htop hAb N hND hnonab

/-- info: 'Erdos1162.CyclicBlockCoordinates.extraspecial_rank_five_normalF_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extraspecial_rank_five_normalF_packet

end Erdos1162.CyclicBlockCoordinates

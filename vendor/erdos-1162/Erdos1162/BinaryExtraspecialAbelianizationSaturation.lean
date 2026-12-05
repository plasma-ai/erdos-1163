module

public import Erdos1162.BinaryExtraspecialTopSaturation
public import Erdos1162.BinaryIndexTwoAbelianization
public import Erdos1162.BinaryAbelianizationKernelBound
import Mathlib.GroupTheory.Schreier

/-!
# Abelianization saturation over the extraspecial top

Suppose a 2-group `U` has a transitive top on eight pair blocks isomorphic to
`ExtraspecialBlock.finBlock`, whose abelianization has order sixteen. If a proper normal subgroup
containing the pair kernel has normal generation number at least five and `U` has rank at most five,
then `|Uᵃᵇ| = 64 = 2^(normalGenerationNumber blockKernel) · |topᵃᵇ|`. Given such a proper normal
subgroup, `six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two` gives rank at
least six when every element of `Uᵃᵇ` squares to one.
-/

public section

open Equiv MulAction

namespace Erdos1162

namespace ExtraspecialBlock

/-- The extraspecial top has abelianization of order sixteen. -/
theorem card_abelianization_finBlock : Nat.card (Abelianization finBlock) = 16 := by
  change (commutator finBlock).index = 16
  rw [commutator_finBlock_eq_center,← defectClosure_top_eq_center,← Subgroup.relIndex_top_right]
  exact defectClosure_top_relIndex_eq_sixteen

end ExtraspecialBlock

namespace CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8)) [IsPretransitive F.blockPerm.range (Fin 8)]

/-- Once the rank-five normal contains the pair kernel, the actual abelianization
saturates the binary elementary kernel bound over the extraspecial top. -/
theorem proper_rank_five_extraspecial_saturates_abelianization_of_kernel_le
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (hrank : Group.rank U ≤ 5) (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤)
    (hfive : 5 ≤ normalGenerationNumber N) (hkernel : F.blockKernel ≤ N) :
    Nat.card (Abelianization U) = 64 ∧
      Nat.card (Abelianization U) =
        2^normalGenerationNumber F.blockKernel * Nat.card (Abelianization F.blockPerm.range) := by
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hi := F.proper_rank_five_index_two_of_extraspecial_top_of_kernel_le
    hU e hrank N hN hfive hkernel
  have hprofile := F.proper_rank_five_extraspecial_top_profile hU e hrank N hN hfive
  have hker : normalGenerationNumber F.blockKernel = 2 := by
    simpa only [inf_eq_right.mpr hkernel] using hprofile.2.1
  have htopCard : Nat.card (Abelianization F.blockPerm.range) = 16 :=
    (Nat.card_congr e.abelianizationCongr.toEquiv).trans ExtraspecialBlock.card_abelianization_finBlock
  have hlo := two_pow_normalGen_succ_le_card_abelianization_of_index_two hU N hi
  rw [hprofile.1] at hlo
  have hexp (k : f.ker) : k^2 = 1 := by
    have hker : f.ker = F.blockKernel := MonoidHom.ker_rangeRestrict F.blockPerm
    have hk : k.val ∈ F.blockKernel := by rw [← hker]; exact k.property
    let x : F.blockKernel := ⟨k.val,hk⟩
    have hx : x^2 = 1 := by
      apply F.displacementVector_injective
      rw [map_pow,map_one]
      change (2 : ℕ) • (F.displacementVector x).toAdd = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod 2),ZMod.natCast_self,zero_smul]
    apply Subtype.ext
    exact congrArg (fun y : F.blockKernel => y.val) hx
  have hup := card_abelianization_le_of_binary_elementary_kernel f hf hexp
  rw [show f.ker = F.blockKernel from MonoidHom.ker_rangeRestrict _,hker,htopCard] at hup
  have hc : Nat.card (Abelianization U) = 64 := by omega
  exact ⟨hc,by rw [hc,hker,htopCard]; norm_num⟩

/-- Kernel containment and square-trivial abelianization finish the original
extraspecial-top rank-five contradiction. -/
theorem six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two
    (hU : IsPGroup 2 U) (e : F.blockPerm.range ≃* ExtraspecialBlock.finBlock)
    (N : Subgroup U) [N.Normal] (hN : N ≠ ⊤) (hfive : 5 ≤ normalGenerationNumber N)
    (hkernel : F.blockKernel ≤ N) (hexp : ∀ a : Abelianization U, a^2 = 1) :
    6 ≤ Group.rank U := by
  by_contra h
  have hr : Group.rank U ≤ 5 := by omega
  have hc := (F.proper_rank_five_extraspecial_saturates_abelianization_of_kernel_le
    hU e hr N hN hfive hkernel).1
  let : Finite (Abelianization U) := inferInstanceAs (Finite (U ⧸ commutator U))
  have hab := Group.rank_le_of_surjective (Abelianization.of : U →* Abelianization U)
    (QuotientGroup.mk'_surjective (commutator U))
  have hpow := Nat.le_of_dvd (by positivity : 0 < 2^Group.rank (Abelianization U))
    (card_dvd_exponent_pow_rank' (Abelianization U) hexp)
  rw [hc] at hpow
  have hh : 2^Group.rank (Abelianization U) ≤ 2^5 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (hab.trans hr)
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms six_le_rank_of_extraspecial_top_of_kernel_le_of_abelianization_pow_two

end CyclicBlockCoordinates

end Erdos1162

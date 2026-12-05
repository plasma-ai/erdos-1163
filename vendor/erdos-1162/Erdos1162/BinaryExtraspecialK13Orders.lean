module

public import Erdos1162.BinaryExtraspecialNormalFRank
public import Erdos1162.BinaryLargeSectionCenter
public import Erdos1162.BlockKernelSections

/-!
# Derived subgroup and center in the K13 case

`extraspecial_k13_derived_center` shows that a 2-group of rank at least six with an eight-block pair
action whose top is the extraspecial block and whose block kernel has order thirty-two has derived
subgroup of order sixteen and center of order at most two.
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction

/-- An actual rank-six pair action with extraspecial top and kernel of order
thirty-two has derived order sixteen and center of order at most two. -/
theorem extraspecial_k13_derived_center {I : Type} [Finite I] {H : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates H 2 (Fin 8)) (hH : IsPGroup 2 H)
    (htop : E.blockPerm.range = ExtraspecialBlock.finBlock) (hrank : 6 ≤ Group.rank H)
    (hcard : Nat.card E.blockKernel = 32) :
    Nat.card (commutator H) = 16 ∧ Nat.card (Subgroup.center H) ≤ 2 := by
  let : IsPretransitive E.blockPerm.range (Fin 8) := by
    rw [htop]
    exact ⟨ExtraspecialBlock.finBlock_transitive⟩
  obtain ⟨hhead, _, hderived⟩ := E.extraspecial_rank_six_card_profile hH htop hrank
  let D := relativeBurnsideDenominator E.blockKernel
  have hDK : D ≤ E.blockKernel := relativeBurnsideDenominator_le _
  have hR : E.normalSpace D hDK =
      binaryAugmentation ExtraspecialBlock.finBlock (E.normalSpace E.blockKernel le_rfl) := by
    rw [← htop]
    exact E.normalSpace_relativeDenominator_eq_augmentation E.blockKernel le_rfl
  have hSize := D.relIndex_mul_card E.blockKernel
  rw [inf_eq_left.mpr hDK, hcard] at hSize
  change (relativeBurnsideDenominator E.blockKernel).relIndex E.blockKernel * Nat.card D = 32 at hSize
  rw [relativeBurnside_relIndex_eq_pow_normalGen hH, hhead] at hSize
  rw [← hR, E.card_normalSpace_eq D hDK] at hderived
  refine ⟨by omega, ?_⟩
  have hsmall : 16 * Nat.card ((⊥ : Subgroup H) ⊓ E.blockKernel : Subgroup H) < Nat.card E.blockKernel := by
    rw [bot_inf_eq, Subgroup.card_bot, hcard]
    decide
  have hCK := E.center_preimage_le_kernel_of_large_section hH (⊥ : Subgroup H) hsmall
  apply E.card_center_le_two_of_le_blockKernel
  intro u hu
  apply hCK
  let q := QuotientGroup.mk' (⊥ : Subgroup H)
  change q u ∈ Subgroup.center (H ⧸ (⊥ : Subgroup H))
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (⊥ : Subgroup H) y
  simpa only [map_mul] using congrArg q (Subgroup.mem_center_iff.mp hu v)

/-- info: 'Erdos1162.CyclicBlockCoordinates.extraspecial_k13_derived_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extraspecial_k13_derived_center

end Erdos1162.CyclicBlockCoordinates

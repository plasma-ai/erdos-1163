module

public import Erdos1162.BinaryRankNineExtraspecialJointOrder

/-!
# Order budget at rank nine over an extraspecial inner top

Let `U` be a 2-group with outer top `T` on sixteen pair blocks, and suppose the outer pair kernel
needs at least four ambient normal generators. Let the eight-block inner top `H` contain `finBlock`,
with either `|H| ≤ 32` or both `|H| ≤ 64` and at least two ambient normal generators for the inner
kernel. Then `|T| ≤ 512` and `|U| ≤ 524288` (`joint_order_of_extraspecial_inner_subgroup`), and
`|Abelianization U| ≥ 512` implies `|[U,U]| ≤ 1024`
(`derived_order_of_extraspecial_inner_subgroup`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 16))
  (E : CyclicBlockCoordinates F.blockPerm.range 2 (Fin 8))

/-- An extraspecial inner subgroup gives simultaneous top and source order bounds. -/
theorem joint_order_of_extraspecial_inner_subgroup
    (hU : IsPGroup 2 U) (hT : ExtraspecialBlock.finBlock ≤ E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hsize : Nat.card E.blockPerm.range ≤ 32 ∨
      (Nat.card E.blockPerm.range ≤ 64 ∧ 2 ≤ normalGenerationNumber E.blockKernel)) :
    Nat.card F.blockPerm.range ≤ 512 ∧ Nat.card U ≤ 524288 := by
  let j := Module.finrank (ZMod 2) (E.normalSpace E.blockKernel le_rfl)
  let w := Module.finrank (ZMod 2) (F.normalSpace F.blockKernel le_rfl)
  obtain ⟨hj,hjoint,hsmall⟩ := F.joint_kernel_dimension_of_extraspecial_inner_subgroup E hU hT hwide
  have hjcard : Nat.card E.blockKernel = 2^j := by
    rw [← E.card_normalSpace_eq E.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have hwcard : Nat.card F.blockKernel = 2^w := by
    rw [← F.card_normalSpace_eq F.blockKernel le_rfl,Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
  have htop : Nat.card F.blockPerm.range = 2^j * Nat.card E.blockPerm.range := by
    rw [← hjcard]
    exact (Subgroup.card_ker_mul_card_range E.blockPerm).symm
  have hsource : Nat.card U = 2^(j+w) * Nat.card E.blockPerm.range := by
    rw [← Subgroup.card_ker_mul_card_range F.blockPerm,hwcard,htop,pow_add]
    ac_rfl
  rcases hsize with hs | ⟨hs,hhead⟩
  · rw [htop,hsource]
    exact ⟨(Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) hs).trans (by decide),
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hjoint) hs).trans (by decide)⟩
  · have h := hsmall hhead
    change j = 3 ∧ w ≤ 10 at h
    rw [htop,hsource,h.1]
    exact ⟨(Nat.mul_le_mul_left _ hs).trans (by decide),
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (show 3+w ≤ 13 by omega)) hs).trans (by decide)⟩

/-- The same joint order bound gives derived order at most 1024 at rank nine. -/
theorem derived_order_of_extraspecial_inner_subgroup
    (hU : IsPGroup 2 U) (hT : ExtraspecialBlock.finBlock ≤ E.blockPerm.range)
    (hwide : 4 ≤ normalGenerationNumber F.blockKernel)
    (hsize : Nat.card E.blockPerm.range ≤ 32 ∨
      (Nat.card E.blockPerm.range ≤ 64 ∧ 2 ≤ normalGenerationNumber E.blockKernel))
    (hAb : 512 ≤ Nat.card (Abelianization U)) :
    Nat.card (commutator U) ≤ 1024 := by
  have hsource := (F.joint_order_of_extraspecial_inner_subgroup E hU hT hwide hsize).2
  have hcard := (commutator U).card_mul_index
  change Nat.card (commutator U) * Nat.card (Abelianization U) = Nat.card U at hcard
  have h := Nat.mul_le_mul_left (Nat.card (commutator U)) hAb
  rw [hcard] at h
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.derived_order_of_extraspecial_inner_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms derived_order_of_extraspecial_inner_subgroup

end Erdos1162.CyclicBlockCoordinates

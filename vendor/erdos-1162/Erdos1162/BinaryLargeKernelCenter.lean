module

public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.PrimeCycleFixedSpace
import Erdos1162.CyclicBlockCoordinateExistence
import Mathlib.Tactic

/-!
# Center of a 2-group with a large pair kernel

Under a transitive block action, each kernel element central in the acting group has constant flip
bits (`central_kernel_bits_constant`). For a group acting faithfully on the points of sixteen
transitively permuted pairs, the center meets the pair kernel in at most two elements
(`center_inter_pair_kernel_card_le_two`). For a 2-group on these pairs with kernel order at least
`512`, the whole center lies in the kernel (`original_center_le_kernel_of_large_kernel`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.CyclicBlockCoordinates

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

private theorem bits_fixed_of_commute (u : U) (k : F.blockKernel)
    (h : u*k.val = k.val*u) (i : I) : F.displacement k (F.blockPerm u i) = F.displacement k i := by
  have hconj : MulAut.conjNormal u k = k := by
    apply Subtype.ext
    change u*k.val*u⁻¹ = k.val
    rw [h,mul_inv_cancel_right]
  have he : F.displacement (MulAut.conjNormal u k : U) (F.blockPerm u i) =
      F.displacement k ((F.blockPerm u)⁻¹ (F.blockPerm u i)) := by
    rw [MulAut.conjNormal_apply]
    exact F.displacement_conj u k.property _
  rw [hconj] at he
  simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using he

/-- Central kernel flips have constant bits on the transitive block action. -/
theorem central_kernel_bits_constant [IsPretransitive F.blockPerm.range I]
    (k : F.blockKernel) (hk : k.val ∈ Subgroup.center U) (i j : I) : F.displacement k i = F.displacement k j := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq F.blockPerm.range i j
  obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
  change F.blockPerm u i = j at hg
  rw [← hg]
  exact (F.bits_fixed_of_commute u k (Subgroup.mem_center_iff.mp hk u) i).symm

/-- The intersection of the original center with the flip kernel has at most two elements. -/
theorem center_inter_pair_kernel_card_le_two (F : CyclicBlockCoordinates U 2 (Fin 16))
    [IsPretransitive F.blockPerm.range (Fin 16)] :
    Nat.card (Subgroup.center U ⊓ F.blockKernel : Subgroup U) ≤ 2 := by
  let f (u : (Subgroup.center U ⊓ F.blockKernel : Subgroup U)) : ZMod 2 :=
    F.displacement (⟨u.val,u.property.2⟩ : F.blockKernel) 0
  have hf : Function.Injective f := by
    intro u v h
    have hbits : F.displacement (⟨u.val,u.property.2⟩ : F.blockKernel) =
        F.displacement (⟨v.val,v.property.2⟩ : F.blockKernel) := by
      funext i
      exact (F.central_kernel_bits_constant ⟨u.val,u.property.2⟩ u.property.1 i 0).trans
        (h.trans (F.central_kernel_bits_constant ⟨v.val,v.property.2⟩ v.property.1 i 0).symm)
    exact Subtype.ext (congrArg (fun k : F.blockKernel => k.val)
      (F.displacementVector_injective (congrArg Multiplicative.ofAdd hbits)))
  exact (Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_zmod 2)

/-- A central element moving the pair labels would force the flip space into
the fixed space of a fixed-point-free involution on sixteen labels. -/
theorem original_center_le_kernel_of_large_kernel (F : CyclicBlockCoordinates U 2 (Fin 16))
    [IsPretransitive F.blockPerm.range (Fin 16)] (hU : IsPGroup 2 U) (hlarge : 512 ≤ Nat.card F.blockKernel) :
    Subgroup.center U ≤ F.blockKernel := by
  intro z hz
  by_contra hn
  let t := F.blockPerm.rangeRestrict z
  have htne : t ≠ 1 := fun h => hn (congrArg Subtype.val h)
  have htZ : t ∈ Subgroup.center F.blockPerm.range := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨u,rfl⟩ := F.blockPerm.rangeRestrict_surjective g
    change F.blockPerm.rangeRestrict u * F.blockPerm.rangeRestrict z =
      F.blockPerm.rangeRestrict z * F.blockPerm.rangeRestrict u
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hz u]
  let C := Subgroup.zpowers t
  have hC : C ≠ ⊥ := fun h => htne (Subgroup.zpowers_eq_bot.mp h)
  let : Nontrivial C := (Subgroup.nontrivial_iff_ne_bot C).mpr hC
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTop : IsPGroup 2 F.blockPerm.range := hU.of_surjective
    F.blockPerm.rangeRestrict F.blockPerm.rangeRestrict_surjective
  have hdvd : 2 ∣ Nat.card C :=
    (hTop.to_subgroup C).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hcZ : c.val ∈ Subgroup.center F.blockPerm.range :=
    Subgroup.zpowers_le.mpr htZ c.property
  have hcOrder : orderOf (c.val : Perm (Fin 16)) = 2 :=
    (Subgroup.orderOf_coe c.val).trans ((Subgroup.orderOf_coe c).trans hc)
  obtain ⟨n,hnc⟩ := Subgroup.mem_zpowers_iff.mp c.property
  let u := z ^ n
  have hu : F.blockPerm u = (c.val : Perm (Fin 16)) := by
    change F.blockPerm (z ^ n) = _
    rw [map_zpow]
    exact congrArg Subtype.val hnc
  have huZ : u ∈ Subgroup.center U := (Subgroup.center U).zpow_mem hz n
  have hcne : c.val ≠ 1 := by
    intro h
    rw [h,Subgroup.coe_one,orderOf_one] at hcOrder
    exact (by decide : (1 : ℕ) ≠ 2) hcOrder
  have hfree (i : Fin 16) : (c.val : Perm (Fin 16)) i ≠ i :=
    apply_ne_of_mem_center inferInstance hcZ hcne i
  let L := F.normalSpace F.blockKernel le_rfl
  have hfixed (v : Fin 16 → ZMod 2) (hv : v ∈ L) (i : Fin 16) :
      v ((c.val : Perm (Fin 16)) i) = v i := by
    obtain ⟨k,rfl⟩ := hv
    rw [← hu]
    exact F.bits_fixed_of_commute u k (Subgroup.mem_center_iff.mp huZ k.val).symm i
  have hdim := finrank_le_div_of_prime_cycle_fixed Nat.prime_two
    (c.val : Perm (Fin 16)) hcOrder hfree L hfixed
  have hdim8 : Module.finrank (ZMod 2) L ≤ 8 := by simpa only [Nat.card_fin] using hdim
  have hcard : Nat.card L ≤ 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hdim8
  rw [show Nat.card L = Nat.card F.blockKernel from F.card_normalSpace_eq _ _] at hcard
  omega

/-- info: 'Erdos1162.CyclicBlockCoordinates.original_center_le_kernel_of_large_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_center_le_kernel_of_large_kernel

end Erdos1162.CyclicBlockCoordinates

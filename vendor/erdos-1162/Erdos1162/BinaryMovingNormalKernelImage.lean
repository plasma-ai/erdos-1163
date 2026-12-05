module

public import Erdos1162.BinaryFrameRankTransfer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# Surviving pair flips under a block-moving normal subgroup

Let `U` be a 2-group with a transitive top on sixteen pair blocks, kernel `K` and normal subgroup
`N`. If a normal subgroup `C` of `U` moves a block and `[C,K] ≤ N`, the image of `K` in `U / N` has
order at most `256` (`kernel_image_card_le_256_of_moving_commutator`), in particular when `N` moves
a block. If that image has order greater than `256`, the preimage of the quotient center lies in `K`
(`center_preimage_le_kernel_of_surviving_kernel_gt_256`).
-/

public section

set_option autoImplicit false

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

/-- At most eight independent pair flips survive if a normal subgroup
moves a block and commutes with the flip kernel modulo the denominator. -/
theorem kernel_image_card_le_256_of_moving_commutator
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (C : Subgroup U) [C.Normal] (hC : ¬ C ≤ F.blockKernel)
    (hcomm : ⁅C, F.blockKernel⁆ ≤ N) :
    Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 256 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := F.blockKernel
  let B := N ⊓ K
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  let M := C.map f
  have hM : M ≠ ⊥ := by
    intro h
    apply hC
    intro n hn
    have hm : f n ∈ M := ⟨n,hn,rfl⟩
    rw [h] at hm
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp hm))
  let : M.Normal := Subgroup.Normal.map inferInstance f hf
  have hTop : IsPGroup 2 F.blockPerm.range := hU.of_surjective f hf
  let : Group.IsNilpotent F.blockPerm.range := hTop.isNilpotent
  let E := M ⊓ Subgroup.center F.blockPerm.range
  have hE : E ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hM
  let : Nontrivial E := (Subgroup.nontrivial_iff_ne_bot E).mpr hE
  have hdvd : 2 ∣ Nat.card E :=
    (hTop.to_subgroup E).card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  let c : F.blockPerm.range := z.val
  have hcZ : c ∈ Subgroup.center F.blockPerm.range := z.property.2
  have hcOrder : orderOf c = 2 := (Subgroup.orderOf_coe z).trans hz
  have hcM : c ∈ M := z.property.1
  obtain ⟨u,hu,hu'⟩ := hcM
  have htop : F.blockPerm u = (c : Perm (Fin 16)) := congrArg Subtype.val hu'
  have horder : orderOf (F.blockPerm u) = 2 :=
    (congrArg orderOf htop).trans ((Subgroup.orderOf_coe c).trans hcOrder)
  have hfree (i : Fin 16) : F.blockPerm u i ≠ i := by
    intro he
    have hfix : ((c : Perm (Fin 16))^(1 : ℤ)) i = i := by
      rwa [zpow_one,← htop]
    have h := congrArg Subtype.val
      (zpow_eq_one_of_mem_center_of_apply_eq inferInstance hcZ 1 hfix)
    rw [Subgroup.coe_zpow,Subgroup.coe_one,zpow_one,← htop] at h
    exact (by decide : (1 : ℕ) ≠ 2) (by simpa only [h,orderOf_one] using horder)
  let : CommGroup K := MonoidHom.commGroupOfInjective F.displacementVector F.displacementVector_injective
  let δ : K →* K := (MulAut.conjNormal u).toMonoidHom * (MonoidHom.id K)⁻¹
  have hδ : δ.range ≤ B.subgroupOf K := by
    rintro _ ⟨k,rfl⟩
    change ((δ k : K) : U) ∈ N ⊓ K
    refine ⟨?_,(δ k).property⟩
    change ⁅u,(k : U)⁆ ∈ N
    exact hcomm (Subgroup.commutator_mem_commutator hu k.property)
  have hcardRange : Nat.card δ.range ≤ Nat.card B := by
    refine (Subgroup.card_le_of_le hδ).trans_eq ?_
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show B ≤ K from inf_le_right)).toEquiv
  let T : Module.End (ZMod 2) (Fin 16 → ZMod 2) := BinaryPermutationGeneration.shift (F.blockPerm u)
  let L := (T - 1).ker
  have hfixed (v : Fin 16 → ZMod 2) (hv : v ∈ L) (i : Fin 16) : v (F.blockPerm u i) = v i := by
    change T v - v = 0 at hv
    have h := congrFun (sub_eq_zero.mp hv) (F.blockPerm u i)
    change v ((F.blockPerm u)⁻¹ (F.blockPerm u i)) = v (F.blockPerm u i) at h
    simpa only [Equiv.Perm.inv_def,Equiv.symm_apply_apply] using h.symm
  let ev (k : δ.ker) : L := ⟨F.displacement k.val,by
    have hk : MulAut.conjNormal u k.val = k.val := by
      have h : δ k.val = 1 := k.property
      change MulAut.conjNormal u k.val * k.val⁻¹ = 1 at h
      exact eq_of_mul_inv_eq_one h
    change T (F.displacement k.val) - F.displacement k.val = 0
    apply sub_eq_zero.mpr
    funext i
    change F.displacement k.val ((F.blockPerm u)⁻¹ i) = F.displacement k.val i
    have hconj : F.displacement (MulAut.conjNormal u k.val : U) i =
        F.displacement k.val ((F.blockPerm u)⁻¹ i) := by
      rw [MulAut.conjNormal_apply]
      exact F.displacement_conj u k.val.2 i
    rw [← hconj,hk]⟩
  have hev : Function.Injective ev := by
    intro a b h
    apply Subtype.ext
    apply F.displacementVector_injective
    exact congrArg Multiplicative.ofAdd (congrArg Subtype.val h)
  have hdim := finrank_le_div_of_prime_cycle_fixed Nat.prime_two (F.blockPerm u) horder hfree L hfixed
  have hcardL : Nat.card L ≤ 256 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    have height : Module.finrank (ZMod 2) L ≤ 8 := by simpa only [Nat.card_fin] using hdim
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) height
  have hcardKer := (Nat.card_le_card_of_injective ev hev).trans hcardL
  have hle := Nat.mul_le_mul hcardKer hcardRange
  rw [Subgroup.card_ker_mul_card_range] at hle
  let q := QuotientGroup.mk' N
  have hprod := q.ker.relIndex_mul_card (K := K)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at hprod
  change Nat.card (K.map q) * Nat.card B = Nat.card K at hprod
  apply Nat.le_of_mul_le_mul_right (c := Nat.card B) _ Nat.card_pos
  rw [hprod]
  exact hle

/-- If a normal subgroup moves the sixteen block labels, at most eight
independent pair flips survive in the original quotient. -/
theorem moving_normal_kernel_image_card_le_256
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal] (hN : ¬ N ≤ F.blockKernel) :
    Nat.card (F.blockKernel.map (QuotientGroup.mk' N)) ≤ 256 :=
  F.kernel_image_card_le_256_of_moving_commutator hU N N hN
    (Subgroup.commutator_le_left N F.blockKernel)

/-- When more than 256 pair flips survive, every central class in the
quotient is represented by an original flip. -/
theorem center_preimage_le_kernel_of_surviving_kernel_gt_256
    {X : Type} [Finite X] {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U 2 (Fin 16)) [IsPretransitive F.blockPerm.range (Fin 16)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hcard : 256 < Nat.card (F.blockKernel.map (QuotientGroup.mk' N))) :
    (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N) ≤ F.blockKernel := by
  let q := QuotientGroup.mk' N
  let C := (Subgroup.center (U ⧸ N)).comap q
  let : C.Normal := inferInstanceAs ((Subgroup.center (U ⧸ N)).comap q).Normal
  change C ≤ F.blockKernel
  by_contra hC
  have hcomm : ⁅C, F.blockKernel⁆ ≤ N := by
    apply Subgroup.commutator_le.mpr
    intro u hu v _
    have hz : q u ∈ Subgroup.center (U ⧸ N) := hu
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅u,v⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hz (q v)).symm
  exact (not_lt_of_ge (F.kernel_image_card_le_256_of_moving_commutator hU N C hC hcomm)) hcard

/-- info: 'Erdos1162.CyclicBlockCoordinates.kernel_image_card_le_256_of_moving_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kernel_image_card_le_256_of_moving_commutator

/-- info: 'Erdos1162.CyclicBlockCoordinates.moving_normal_kernel_image_card_le_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms moving_normal_kernel_image_card_le_256

/-- info: 'Erdos1162.CyclicBlockCoordinates.center_preimage_le_kernel_of_surviving_kernel_gt_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms center_preimage_le_kernel_of_surviving_kernel_gt_256

end Erdos1162.CyclicBlockCoordinates

module

public import Erdos1162.BinaryFrameRankTransfer
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# Central quotient classes over a large kernel section

For a 2-group `U` with transitive pair coordinates on eight blocks, block kernel `K` and a normal
subgroup `N` with `16 |N ⊓ K| < |K|`, the preimage of the center of `U / N` lies in `K`
(`center_preimage_le_kernel_of_large_section`), so a central quotient class cannot move the pair
labels.
-/

@[expose] public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

variable {X : Type} [Finite X] {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- A central quotient class cannot move the pair labels when the original
kernel section has order greater than sixteen. -/
theorem center_preimage_le_kernel_of_large_section [IsPretransitive F.blockPerm.range (Fin 8)]
    (hU : IsPGroup 2 U) (N : Subgroup U) [N.Normal]
    (hlarge : 16 * Nat.card (N ⊓ F.blockKernel : Subgroup U) < Nat.card F.blockKernel) :
    (Subgroup.center (U ⧸ N)).comap (QuotientGroup.mk' N) ≤ F.blockKernel := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q := QuotientGroup.mk' N
  let C := (Subgroup.center (U ⧸ N)).comap q
  let K := F.blockKernel
  let B := N ⊓ K
  let f := F.blockPerm.rangeRestrict
  have hf := F.blockPerm.rangeRestrict_surjective
  have hfker : f.ker = K := F.blockPerm.ker_rangeRestrict
  change C ≤ K
  rw [← hfker, ← Subgroup.map_eq_bot_iff]
  by_contra hne
  let M := C.map f
  have hM : M ≠ ⊥ := hne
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
  have hcM : c ∈ C.map f := z.property.1
  obtain ⟨u,hu,hu'⟩ := hcM
  have htop : F.blockPerm u = (c : Perm (Fin 8)) := congrArg Subtype.val hu'
  have horder : orderOf (F.blockPerm u) = 2 :=
    (congrArg orderOf htop).trans ((Subgroup.orderOf_coe c).trans hcOrder)
  have hfree (i : Fin 8) : F.blockPerm u i ≠ i := by
    intro he
    have hfix : ((c : Perm (Fin 8))^(1 : ℤ)) i = i := by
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
    apply (QuotientGroup.eq_one_iff ⁅u,(k : U)⁆).mp
    change q ⁅u,(k : U)⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hu (q k.val)).symm
  have hcardRange : Nat.card δ.range ≤ Nat.card B := by
    refine (Subgroup.card_le_of_le hδ).trans_eq ?_
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show B ≤ K from inf_le_right)).toEquiv

  let T : Module.End (ZMod 2) (Fin 8 → ZMod 2) := BinaryPermutationGeneration.shift (F.blockPerm u)
  let L := (T - 1).ker
  have hfixed (v : Fin 8 → ZMod 2) (hv : v ∈ L) (i : Fin 8) : v (F.blockPerm u i) = v i := by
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
  have hcardL : Nat.card L ≤ 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2),Nat.card_zmod]
    have hfour : Module.finrank (ZMod 2) L ≤ 4 := by simpa only [Nat.card_fin] using hdim
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hfour
  have hcardKer := (Nat.card_le_card_of_injective ev hev).trans hcardL
  have hle := Nat.mul_le_mul hcardKer hcardRange
  rw [Subgroup.card_ker_mul_card_range] at hle
  exact (not_lt_of_ge hle) hlarge

/-- info: 'Erdos1162.CyclicBlockCoordinates.center_preimage_le_kernel_of_large_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms center_preimage_le_kernel_of_large_section

end Erdos1162.CyclicBlockCoordinates

module

public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.QuotientLogarithms
public import Erdos1162.ElementaryEightOffsetCarry
import Mathlib.Tactic

/-!
# Unit Normal-F packet from a zero-offset central lift

For pair coordinates on eight blocks with top `H`, every element of `[H, H]` has a zero-offset lift
if the kernel contains all even flips (`exists_zeroOffset_derived_lift`). Let `N` be normal in the
acting group `U`. Given a central top element with a zero-offset lift and kernel flip spaces
satisfying the stability, containment, displacement and counting hypotheses relative to `N`, the
quotient `U / N` has a normal subgroup `W` satisfying `commutatorLog W + centralizerLog W ≤ 8` and
`centralizerLog W ≤ 4` (`binary_top_properF_packet`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 (Fin 8))

private abbrev Flip := Fin 8 → ZMod 2

variable {H : Subgroup (Perm (Fin 8))}

private def topLabel (htop : F.blockPerm.range = H) (u : U) :
    H :=
  ⟨F.blockPerm u, htop ▸ ⟨u,rfl⟩⟩

private theorem shift_label_inv (htop : F.blockPerm.range = H)
    (u : U) (v : Flip) :
    shift (F.topLabel htop u)⁻¹ v = shift (F.blockPerm.rangeRestrict u⁻¹) v := by
  funext i
  change v (F.blockPerm u i) = v ((F.blockPerm u⁻¹)⁻¹ i)
  rw [map_inv,inv_inv]

private theorem shift_lift_inv (z : H) (l : U)
    (hl : F.blockPerm l = z.val) (v : Flip) :
    shift z⁻¹ v = shift (F.blockPerm.rangeRestrict l⁻¹) v := by
  funext i
  change v (z.val i) = v ((F.blockPerm l⁻¹)⁻¹ i)
  rw [map_inv,inv_inv,hl]

private def offsetParity : U →* Multiplicative (ZMod 2) where
  toFun u := Multiplicative.ofAdd (∑ i, F.displacement u i)
  map_one' := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, (F.coordinateEquiv.symm (F.coordinateEquiv (i,0))).2) = 0
    simp
  map_mul' u v := by
    apply Multiplicative.ofAdd.injective
    change (∑ i, F.displacement (u*v) i) = (∑ i, F.displacement u i) + (∑ i, F.displacement v i)
    simp only [F.displacement_mul,Finset.sum_add_distrib]
    rw [Fintype.sum_equiv (F.blockPerm v) (fun i => F.displacement u (F.blockPerm v i)) (F.displacement u)
      (fun _ => rfl),add_comm]

/-- A derived top element has a zero-offset lift when the kernel contains every
even-parity flip. The original derived lift has even offset parity. -/
theorem exists_zeroOffset_derived_lift (htop : F.blockPerm.range = H)
    (z : H) (hz : z ∈ commutator H)
    (hEven : ∀ v : Fin 8 → ZMod 2, (∑ i, v i) = 0 → v ∈ F.normalSpace F.blockKernel le_rfl) :
    ∃ l : U, F.blockPerm l = z.val ∧ F.displacement l = 0 := by
  subst H
  have hzmap : z ∈ (commutator U).map F.blockPerm.rangeRestrict := by
    rwa [map_commutator_of_surjective F.blockPerm.rangeRestrict_surjective]
  obtain ⟨u,hu,huz⟩ := hzmap
  have hparity : (∑ i, F.displacement u i) = 0 := by
    have hker := Abelianization.commutator_subset_ker F.offsetParity hu
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hker)
  obtain ⟨k,hk⟩ : ∃ k : F.blockKernel, F.displacement k = F.displacement u :=
    hEven (F.displacement u) hparity
  have hkv : F.blockPerm k.val = 1 := k.property
  refine ⟨u*k.val,by rw [map_mul,hkv,mul_one]; exact congrArg Subtype.val huz,?_⟩
  funext i
  rw [F.displacement_mul,hkv]
  change F.displacement k i + F.displacement u i = 0
  rw [hk]
  exact CharTwo.add_self_eq_zero _

private def flipGroup (C : Submodule (ZMod 2) Flip) : Subgroup U :=
  (C.toAddSubgroup.toSubgroup.comap F.displacementVector).map F.blockKernel.subtype

private theorem flipGroup_le_ker (C : Submodule (ZMod 2) Flip) : F.flipGroup C ≤ F.blockKernel := by
  rintro _ ⟨k,_,rfl⟩
  exact k.property

private theorem mem_flipGroup (C : Submodule (ZMod 2) Flip) (k : F.blockKernel) :
    k.val ∈ F.flipGroup C ↔ F.displacement k ∈ C := by
  constructor
  · rintro ⟨l,hl,he⟩
    change F.displacement l ∈ C at hl
    exact Subtype.ext he ▸ hl
  · exact fun hk => ⟨k,hk,rfl⟩

private theorem flipGroup_normal (C : Submodule (ZMod 2) Flip)
    (htop : F.blockPerm.range = H) (hC : Stable H C) :
    (F.flipGroup C).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨k,hk,rfl⟩ u
  refine ⟨MulAut.conjNormal u k,?_,rfl⟩
  change F.displacement (MulAut.conjNormal u k) ∈ C
  have he : F.displacement (MulAut.conjNormal u k) = shift (F.topLabel htop u) (F.displacement k) := by
    funext i
    change F.displacement (MulAut.conjNormal u k) i = F.displacement k ((F.blockPerm u)⁻¹ i)
    rw [MulAut.conjNormal_apply]
    exact F.displacement_conj u k.property i
  rw [he]
  exact hC _ _ hk

private theorem normalSpace_flipGroup (C : Submodule (ZMod 2) Flip)
    (hCker : C ≤ F.normalSpace F.blockKernel le_rfl) :
    F.normalSpace (F.flipGroup C) (F.flipGroup_le_ker C) = C := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact (F.mem_flipGroup C ⟨v.val,F.flipGroup_le_ker C v.property⟩).mp v.property
  · intro v hv
    obtain ⟨k,rfl⟩ := hCker hv
    exact ⟨⟨k.val,(F.mem_flipGroup C k).mpr hv⟩,rfl⟩

private theorem comm_left_in_flipGroup (C : Submodule (ZMod 2) Flip) (u : U)
    (k : F.blockKernel) (h : shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ C) :
    ⁅u,k.val⁆ ∈ F.flipGroup C := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  apply (F.mem_flipGroup C d).mpr
  rw [show d = MulAut.conjNormal u k * k⁻¹ from rfl,F.bits_commutator_eq_top_difference]
  exact h

private theorem comm_zeroOffset_in_flipGroup (htop : F.blockPerm.range = H)
    (z : H) (hz : z ∈ Subgroup.center H)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0)
    (C : Submodule (ZMod 2) Flip) (hC : Stable H C)
    (hzdisp : ∀ v : Flip, shift z⁻¹ v + v ∈ C) (u : U) :
    ⁅u,l⁆ ∈ F.flipGroup C := by
  have hk : ⁅u,l⁆ ∈ F.blockKernel := by
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,hl]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (F.topLabel htop u))
  let k : F.blockKernel := ⟨⁅u,l⁆,hk⟩
  apply (F.mem_flipGroup C k).mpr
  let p := F.topLabel htop (l*u)
  have he : F.displacement k = shift p (shift z⁻¹ (F.displacement u) + F.displacement u) := by
    funext j
    let i := (F.blockPerm (l*u))⁻¹ j
    have hi : F.blockPerm (l*u) i = j := Equiv.apply_symm_apply (F.blockPerm (l*u)) j
    have hg : ⁅u,l⁆ * (l*u) = u*l := by rw [commutatorElement_def]; group
    have ho := F.displacement_mul (⁅u,l⁆) (l*u) i
    rw [hg,hi,F.displacement_mul u l,F.displacement_mul l u,hl0,hl] at ho
    have hcancel : F.displacement ⁅u,l⁆ j = F.displacement u (z.val i) + F.displacement u i := by
      simp only [Pi.zero_apply,zero_add,add_zero] at ho
      calc
        F.displacement ⁅u,l⁆ j = (F.displacement u i + F.displacement ⁅u,l⁆ j) + F.displacement u i := by
          rw [add_comm (F.displacement u i) _,add_assoc,CharTwo.add_self_eq_zero,add_zero]
        _ = _ := by rw [← ho]
    exact hcancel
  rw [he]
  exact hC p _ (hzdisp _)

private theorem card_comap_quotient (N : Subgroup U) [N.Normal] (S : Subgroup (U ⧸ N)) :
    Nat.card (S.comap (QuotientGroup.mk' N)) = Nat.card S * Nat.card N := by
  let q := QuotientGroup.mk' N
  let P := S.comap q
  have h := q.ker.relIndex_mul_card (K := P)
  rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk'] at h
  have hN : N ≤ P := by
    intro n hn
    change (n : U ⧸ N) ∈ S
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact S.one_mem
  rw [inf_eq_left.mpr hN] at h
  change Nat.card ((S.comap q).map q) * Nat.card N = _ at h
  rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h
  exact h.symm

private theorem bits_mem_denominator_axis (N : Subgroup U) (u : U) (k : F.blockKernel)
    (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈
      F.normalSpace (N ⊓ F.blockKernel) inf_le_right := by
  let d : F.blockKernel := MulAut.conjNormal u k * k⁻¹
  have hd : d.val ∈ N ⊓ F.blockKernel := ⟨h,d.property⟩
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨d.val,hd⟩,rfl⟩

/-- A zero-offset central lift and a body of actual kernel flips give the
unit Normal-F packet for the original quotient. -/
theorem binary_top_properF_packet [Finite X]
    (htop : F.blockPerm.range = H)
    (N : Subgroup U) [N.Normal]
    (z : H) (hz : z ∈ Subgroup.center H)
    (l : U) (hl : F.blockPerm l = z.val) (hl0 : F.displacement l = 0)
    (B C : Submodule (ZMod 2) (Fin 8 → ZMod 2))
    (hBker : B ≤ F.normalSpace F.blockKernel le_rfl)
    (hCker : C ≤ F.normalSpace F.blockKernel le_rfl)
    (hC : Stable H C)
    (hAC : F.normalSpace (N ⊓ F.blockKernel) inf_le_right ≤ C)
    (hzdisp : ∀ v : Fin 8 → ZMod 2, shift z⁻¹ v + v ∈ C)
    (hBdisp : ∀ g : H, ∀ v ∈ B, shift g⁻¹ v + v ∈ C)
    (hCcard : Nat.card C ≤ Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) * 16)
    (hcenter : Nat.card {v : Fin 8 → ZMod 2 // v ∈ F.normalSpace F.blockKernel le_rfl ∧
        shift z⁻¹ v + v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right} *
      Nat.card {g : H // ∀ v ∈ B, shift g⁻¹ v + v ∈ F.normalSpace (N ⊓ F.blockKernel) inf_le_right} ≤
        Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) * 16) :
    ∃ W : Subgroup (U ⧸ N),
      W.Normal ∧ commutatorLog W + centralizerLog W ≤ 8 ∧ centralizerLog W ≤ 4 := by
  let A := F.normalSpace (N ⊓ F.blockKernel) inf_le_right
  let K := F.normalSpace F.blockKernel le_rfl
  let D := F.flipGroup C
  let : D.Normal := F.flipGroup_normal C htop hC
  let qD := QuotientGroup.mk' D
  let V := (Subgroup.center (U ⧸ D)).comap qD
  let q := QuotientGroup.mk' N
  let W := V.map q
  let : W.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective N)
  have hmemV (x : U) (hx : ∀ u : U, ⁅u,x⁆ ∈ D) : x ∈ V := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective D y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hx u)
  have hlV : l ∈ V :=
    hmemV l (F.comm_zeroOffset_in_flipGroup htop z hz l hl hl0 C hC hzdisp)
  have hbodyV (k : F.blockKernel) (hk : F.displacement k ∈ B) : k.val ∈ V := by
    apply hmemV
    intro u
    apply F.comm_left_in_flipGroup
    have hd := hBdisp (F.topLabel htop u⁻¹) (F.displacement k) hk
    rw [F.shift_label_inv,inv_inv] at hd
    exact hd
  have hcomm : Nat.card (⁅W, (⊤ : Subgroup (U ⧸ N))⁆ : Subgroup (U ⧸ N)) ≤ 16 := by
    have hVD : ⁅V,(⊤ : Subgroup U)⁆ ≤ D := by
      apply Subgroup.commutator_le.mpr
      intro a ha b _
      change qD a ∈ Subgroup.center (U ⧸ D) at ha
      apply (QuotientGroup.eq_one_iff _).mp
      change qD ⁅a,b⁆ = 1
      rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp ha (qD b)).symm
    have hWD := Subgroup.map_mono (f := q) hVD
    rw [Subgroup.map_commutator,Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N)] at hWD
    apply (Subgroup.card_le_of_le hWD).trans
    have hAD : N ⊓ F.blockKernel ≤ N ⊓ D :=
      le_inf inf_le_left (F.le_of_normalSpace_le _ (F.flipGroup_le_ker C) (by
        rw [F.normalSpace_flipGroup C hCker]
        exact hAC))
    have hAc : Nat.card A ≤ Nat.card (N ⊓ D : Subgroup U) := by
      change Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) ≤ _
      rw [F.card_normalSpace_eq]
      exact Subgroup.card_le_of_le hAD
    have hDc : Nat.card D = Nat.card C := by
      rw [← F.normalSpace_flipGroup C hCker,F.card_normalSpace_eq]
    have hprod := q.ker.relIndex_mul_card (K := D)
    rw [Subgroup.relIndex_ker,QuotientGroup.ker_mk',hDc] at hprod
    have hbound := hprod.trans_le (hCcard.trans (Nat.mul_le_mul_right 16 hAc))
    exact Nat.le_of_mul_le_mul_right (hbound.trans_eq (Nat.mul_comm _ _)) Nat.card_pos
  let S := Subgroup.centralizer (W : Set (U ⧸ N))
  let P := S.comap q
  have hcommN (p x : U) (hp : p ∈ P) (hx : x ∈ V) : ⁅p,x⁆ ∈ N := by
    have hqx : q x ∈ W := ⟨x,hx,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change q ⁅p,x⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_centralizer_iff.mp hp _ hqx).symm
  have hkernel : Nat.card (F.blockKernel ⊓ P : Subgroup U) ≤
      Nat.card {v : Flip // v ∈ K ∧ shift z⁻¹ v + v ∈ A} := by
    let f (x : (F.blockKernel ⊓ P : Subgroup U)) : {v : Flip // v ∈ K ∧ shift z⁻¹ v + v ∈ A} := by
      let k : F.blockKernel := ⟨x.val,x.property.1⟩
      refine ⟨F.displacement k,⟨k,rfl⟩,?_⟩
      rw [F.shift_lift_inv z l hl]
      have h : ⁅x.val,l⁻¹⁆ ∈ N := hcommN x.val l⁻¹ x.property.2 (V.inv_mem hlV)
      have h' : ⁅l⁻¹,x.val⁆ ∈ N := by
        rw [← commutatorElement_inv]
        exact N.inv_mem h
      exact F.bits_mem_denominator_axis N l⁻¹ k h'
    refine Nat.card_le_card_of_injective f ?_
    intro a b he
    apply Subtype.ext
    have hb : F.displacement (⟨a.val,a.property.1⟩ : F.blockKernel) =
        F.displacement (⟨b.val,b.property.1⟩ : F.blockKernel) :=
      congrArg Subtype.val he
    exact congrArg (fun k : F.blockKernel => k.val) (F.displacementVector_injective (congrArg Multiplicative.ofAdd hb))
  have htopCount : Nat.card (P.map F.blockPerm) ≤
      Nat.card {g : H // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} := by
    let topImage (x : P.map F.blockPerm) : H :=
      ⟨x.val,htop ▸ Subgroup.map_le_range F.blockPerm P x.property⟩
    let f (x : P.map F.blockPerm) : {g : H // ∀ v ∈ B, shift g⁻¹ v + v ∈ A} := by
      refine ⟨topImage x,?_⟩
      intro v hv
      obtain ⟨k,rfl⟩ := hBker hv
      obtain ⟨u,hu,he⟩ := x.property
      have hlabel : F.topLabel htop u = topImage x := Subtype.ext he
      rw [← hlabel,F.shift_label_inv htop u]
      exact F.bits_mem_denominator_axis N u⁻¹ k
        (hcommN u⁻¹ k.val (P.inv_mem hu) (hbodyV k hv))
    exact Nat.card_le_card_of_injective f
      (fun _ _ he => Subtype.ext (congrArg (fun x => x.val.val) he))
  have hcS : Nat.card S ≤ 16 := by
    have hprod := F.blockKernel.relIndex_mul_card (K := P)
    rw [Subgroup.relIndex_ker] at hprod
    change _ = Nat.card (S.comap (QuotientGroup.mk' N)) at hprod
    rw [card_comap_quotient N S] at hprod
    have hm := (Nat.mul_le_mul hkernel htopCount).trans hcenter
    rw [Nat.mul_comm (Nat.card (F.blockKernel ⊓ P : Subgroup U)),hprod] at hm
    have hAc : Nat.card A ≤ Nat.card N := by
      change Nat.card (F.normalSpace (N ⊓ F.blockKernel) inf_le_right) ≤ _
      rw [F.card_normalSpace_eq]
      exact Subgroup.card_le_of_le inf_le_left
    exact Nat.le_of_mul_le_mul_right
      ((hm.trans (Nat.mul_le_mul_right 16 hAc)).trans_eq (Nat.mul_comm _ _)) Nat.card_pos
  have hL : commutatorLog W ≤ 4 := (commutatorLog_le_iff W 4).mpr hcomm
  have hzL : centralizerLog W ≤ 4 := (centralizerLog_le_iff W 4).mpr hcS
  exact ⟨W,inferInstance,by linarith,hzL⟩

/-- info: 'Erdos1162.CyclicBlockCoordinates.exists_zeroOffset_derived_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_zeroOffset_derived_lift

/-- info: 'Erdos1162.CyclicBlockCoordinates.binary_top_properF_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_top_properF_packet

end Erdos1162.CyclicBlockCoordinates

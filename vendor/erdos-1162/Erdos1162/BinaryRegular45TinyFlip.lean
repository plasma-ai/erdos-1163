module

public import Erdos1162.BinaryRegular45TinyLayers

/-!
# Derived all-pairs flip and flip subgroups

For eight pair blocks whose top realizes all translations on `BitVec 3` and whose kernel flip space
is the even space, the all-pairs flip is central and lies in the derived subgroup
(`exists_regular45_derived_constant_flip`). The subgroup `flipSubgroup` associated to a subspace of
the kernel flip space recovers that subspace and is normal when the subspace is top-stable. Mixed
commutators with kernel elements are detected by differences between their displacements and top
translates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration

/-- The actual all-pairs flip occurs as an inner commutator. -/
theorem exists_regular45_derived_constant_flip {I : Type} {T : Subgroup (Perm I)}
    (E : CyclicBlockCoordinates T 2 (Fin 8))
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (hInner : E.normalSpace E.blockKernel le_rfl = evenSpace (Fin 8)) :
    ∃ z : E.blockKernel, E.displacement z = 1 ∧ z.val ∈ Subgroup.center T ∧ z.val ∈ commutator T := by
  let L := elementaryEightLabelMap e
  let v := L.symm (ElementaryEightModule.decode 85)
  have hsum (w : Fin 8 → ZMod 2) : ∑ j : Fin 8, L w (BitVec.ofFin j) = ∑ j, w j :=
    Fintype.sum_equiv (BitVec.equivFin.toEquiv.symm.trans e.symm) _ _ (fun _ => rfl)
  have hv : v ∈ E.normalSpace E.blockKernel le_rfl := by
    rw [hInner,mem_evenSpace,← hsum v]
    simp only [v,LinearEquiv.apply_symm_apply]
    decide +kernel
  change ∃ k : E.blockKernel, E.displacement k = v at hv
  obtain ⟨k,hk⟩ := hv
  obtain ⟨g,hg⟩ := hc 1
  obtain ⟨t,ht⟩ := E.blockPerm.rangeRestrict_surjective g⁻¹
  let z := MulAut.conjNormal t k * k⁻¹
  have hword : ElementaryEightModule.displacement 1 85 = 255 := by decide +kernel
  have hones : ElementaryEightModule.decode 255 = 1 := by
    have hh : ∀ j : Fin 8, ElementaryEightModule.decode 255 (BitVec.ofFin j) = 1 := by decide +kernel
    exact funext (fun i => hh i.toFin)
  have hbits : E.displacement z = 1 := by
    apply L.injective
    change L (E.displacement (↑(MulAut.conjNormal t k * k⁻¹) : T)) = (1 : BitVec 3 → ZMod 2)
    rw [E.bits_commutator_eq_top_difference,show E.displacement k = v from hk,map_add,
      elementaryEightLabelMap_shift e c he,ht,inv_inv,hg]
    change (fun i => L v (1 ^^^ i)) + L v = 1
    simp only [v,LinearEquiv.apply_symm_apply]
    change (fun i => ElementaryEightModule.decode 85 (1 ^^^ i) +
      ElementaryEightModule.decode 85 i) = 1
    rw [← ElementaryEightModule.decode_displacement,hword,hones]
  refine ⟨z,hbits,?_,?_⟩
  · apply Subgroup.mem_center_iff.mpr
    intro a
    have hb : E.displacement (MulAut.conjNormal a z) = E.displacement z := by
      rw [hbits]
      funext j
      change E.displacement (a * z.val * a⁻¹) j = 1
      rw [E.displacement_conj a z.property, hbits]
      rfl
    have hconj : MulAut.conjNormal a z = z := E.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
    have hh : a*z.val*a⁻¹ = z.val := congrArg Subtype.val hconj
    exact mul_inv_eq_iff_eq_mul.mp hh
  · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top t) (Subgroup.mem_top k.val)

variable {X I : Type} {U : Subgroup (Perm X)} (F : CyclicBlockCoordinates U 2 I)

/-- A subspace of flip coordinates determines the corresponding actual subgroup. -/
def flipSubgroup (C : Submodule (ZMod 2) (I → ZMod 2)) : Subgroup U :=
  (C.toAddSubgroup.toSubgroup.comap F.displacementVector).map F.blockKernel.subtype

theorem flipSubgroup_le_ker (C : Submodule (ZMod 2) (I → ZMod 2)) : F.flipSubgroup C ≤ F.blockKernel := by
  rintro _ ⟨k,_,rfl⟩
  exact k.property

theorem mem_flipSubgroup (C : Submodule (ZMod 2) (I → ZMod 2)) (k : F.blockKernel) :
    k.val ∈ F.flipSubgroup C ↔ F.displacement k ∈ C := by
  constructor
  · rintro ⟨l,hl,he⟩
    change F.displacement l ∈ C at hl
    exact Subtype.ext he ▸ hl
  · exact fun hk => ⟨k,hk,rfl⟩

theorem flipSubgroup_normal (C : Submodule (ZMod 2) (I → ZMod 2)) (hC : Stable F.blockPerm.range C) :
    (F.flipSubgroup C).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨k,hk,rfl⟩ u
  refine ⟨MulAut.conjNormal u k,?_,rfl⟩
  change F.displacement (MulAut.conjNormal u k) ∈ C
  have he : F.displacement (MulAut.conjNormal u k) = shift (F.blockPerm.rangeRestrict u) (F.displacement k) :=
    F.displacement_conj_eq_comp u k.property
  rw [he]
  exact hC _ _ hk

theorem normalSpace_flipSubgroup (C : Submodule (ZMod 2) (I → ZMod 2))
    (hC : C ≤ F.normalSpace F.blockKernel le_rfl) :
    F.normalSpace (F.flipSubgroup C) (F.flipSubgroup_le_ker C) = C := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact (F.mem_flipSubgroup C ⟨v.val,F.flipSubgroup_le_ker C v.property⟩).mp v.property
  · intro v hv
    obtain ⟨k,rfl⟩ := hC hv
    exact ⟨⟨k.val,(F.mem_flipSubgroup C k).mpr hv⟩,rfl⟩

theorem commutator_mem_of_bits_displacement (C : Submodule (ZMod 2) (I → ZMod 2))
    (u : U) (k : F.blockKernel) (h : shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ C) :
    ⁅u,k.val⁆ ∈ F.flipSubgroup C := by
  apply (F.mem_flipSubgroup C (MulAut.conjNormal u k * k⁻¹)).mpr
  rw [F.bits_commutator_eq_top_difference]
  exact h

theorem bits_displacement_mem_of_commutator_mem (N : Subgroup U) (hN : N ≤ F.blockKernel)
    (u : U) (k : F.blockKernel) (h : ⁅u,k.val⁆ ∈ N) :
    shift (F.blockPerm.rangeRestrict u) (F.displacement k) + F.displacement k ∈ F.normalSpace N hN := by
  rw [← F.bits_commutator_eq_top_difference]
  exact ⟨⟨⁅u,k.val⁆,h⟩,rfl⟩

end Erdos1162.CyclicBlockCoordinates

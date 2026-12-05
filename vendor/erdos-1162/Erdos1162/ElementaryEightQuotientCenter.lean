module

public import Erdos1162.ElementaryEightAugmentationChart

/-!
# Quotient centers over an elementary eight-block top

Let `U` permute sixteen points in eight pairs, with XOR labels on the pairs given by a surjective
labelling of the top, and let `L` be a normal subgroup of `U` contained in the pair kernel. Then
`|Z(U ⧸ L)|` times the size of the flip space of `L` is at most the number of translations whose
displacements send the kernel flip space into that of `L`, times the number of kernel flip vectors
whose displacements all lie in the flip space of `L`
(`elementaryEight_quotient_center_card_mul_le`).
-/

@[expose] public section

open Equiv MulAction
open scoped commutatorElement

namespace Erdos1162.CyclicBlockCoordinates

open BinaryPermutationGeneration

variable {X : Type} {U : Subgroup (Perm X)}
  (F : CyclicBlockCoordinates U 2 (Fin 8))

/-- The quotient center is bounded by its top translations and the fixed
kernel vectors. The kernel of the quotient map contributes the factor on the left. -/
theorem elementaryEight_quotient_center_card_mul_le
    (e : Fin 8 ≃ BitVec 3) (c : F.blockPerm.range → BitVec 3)
    (hc : Function.Surjective c) (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (L : Subgroup U) [L.Normal] (hL : L ≤ F.blockKernel) :
    let E := elementaryEightLabelMap e
    let KSpace := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
    let LSpace := (F.normalSpace L hL).map E.toLinearMap
    Nat.card (Subgroup.center (U ⧸ L)) * Nat.card LSpace ≤
      Nat.card {a : BitVec 3 // ∀ v ∈ KSpace, (fun x => v (a ^^^ x) + v x) ∈ LSpace} *
      Nat.card {v : BitVec 3 → ZMod 2 // v ∈ KSpace ∧
        ∀ a : BitVec 3, (fun x => v (a ^^^ x) + v x) ∈ LSpace} := by
  let E := elementaryEightLabelMap e
  let KSpace := (F.normalSpace F.blockKernel le_rfl).map E.toLinearMap
  let LSpace := (F.normalSpace L hL).map E.toLinearMap
  let A := {a : BitVec 3 // ∀ v ∈ KSpace, (fun x => v (a ^^^ x) + v x) ∈ LSpace}
  let V := {v : BitVec 3 → ZMod 2 // v ∈ KSpace ∧
    ∀ a : BitVec 3, (fun x => v (a ^^^ x) + v x) ∈ LSpace}
  change Nat.card (Subgroup.center (U ⧸ L)) * Nat.card LSpace ≤ Nat.card A * Nat.card V
  let q := QuotientGroup.mk' L
  let P := (Subgroup.center (U ⧸ L)).comap q
  let p : P →* Subgroup.center (U ⧸ L) := (q.comp P.subtype).codRestrict _ (fun u => u.property)
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective L z.val
    refine ⟨⟨u,?_⟩,Subtype.ext hu⟩
    change q u ∈ Subgroup.center (U ⧸ L)
    rw [hu]
    exact z.property
  have hpker : p.ker = L.subgroupOf P := by
    ext u
    change p u = 1 ↔ u.val ∈ L
    rw [← QuotientGroup.eq_one_iff]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have hLP : L ≤ P := by
    intro u hu
    change q u ∈ Subgroup.center (U ⧸ L)
    rw [show q u = 1 from (QuotientGroup.eq_one_iff u).mpr hu]
    exact Subgroup.one_mem _
  have hP := Subgroup.card_ker_mul_card_of_surjective hp
  rw [hpker,Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLP).toEquiv] at hP
  have hLSpace : Nat.card LSpace = Nat.card L := by
    have h := Nat.card_congr
      (Submodule.equivMapOfInjective E.toLinearMap E.injective (F.normalSpace L hL)).toEquiv
    exact h.symm.trans (F.card_normalSpace_eq L hL)
  have hci : Function.Injective c := by
    intro g h hh
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply e.injective
    change e (g • i) = e (h • i)
    simp only [he,hh]
  have hdisp (u : U) (k : F.blockKernel) (hz : u ∈ P ∨ (k : U) ∈ P) :
      (fun x => E (F.displacement k) (c (F.blockPerm.rangeRestrict u)⁻¹ ^^^ x) + E (F.displacement k) x) ∈ LSpace := by
    let l : F.blockKernel := MulAut.conjNormal u k * k⁻¹
    have hl : l.val ∈ L := by
      rw [← QuotientGroup.eq_one_iff]
      change q ⁅u,(k : U)⁆ = 1
      rw [map_commutatorElement]
      apply commutatorElement_eq_one_iff_mul_comm.mpr
      rcases hz with hu | hk
      · exact (Subgroup.mem_center_iff.mp hu (q k.val)).symm
      · exact Subgroup.mem_center_iff.mp hk (q u)
    refine Submodule.mem_map.mpr ⟨F.displacement l,⟨⟨l.val,hl⟩,rfl⟩,?_⟩
    change E (F.displacement (↑(MulAut.conjNormal u k * k⁻¹) : U)) = _
    rw [F.bits_commutator_eq_top_difference,map_add,elementaryEightLabelMap_shift e c he]
    rfl
  let f : P →* F.blockPerm.range := F.blockPerm.rangeRestrict.comp P.subtype
  let actor (t : f.range) : A := ⟨c t.val⁻¹, by
    intro v hv
    obtain ⟨u,hu⟩ := t.property
    change F.blockPerm.rangeRestrict u.val = t.val at hu
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    change ∃ k : F.blockKernel, F.displacement k = w at hw
    obtain ⟨k,rfl⟩ := hw
    rw [← hu]
    exact hdisp u.val k (Or.inl u.property)⟩
  have hai : Function.Injective actor := by
    intro t s h
    apply Subtype.ext
    apply inv_injective
    apply hci
    exact congrArg (fun x : A => x.val) h
  let toKernel (x : f.ker) : F.blockKernel := ⟨x.val.val, by
    have hx : f x.val = 1 := x.property
    exact congrArg (fun t : F.blockPerm.range => t.val) hx⟩
  let fixed (x : f.ker) : V := ⟨E (F.displacement (toKernel x)), by
    refine ⟨Submodule.mem_map.mpr ⟨_,⟨toKernel x,rfl⟩,rfl⟩,?_⟩
    intro a
    obtain ⟨t,ht⟩ := hc a
    obtain ⟨u,hu⟩ := F.blockPerm.rangeRestrict_surjective t⁻¹
    have ha : c (F.blockPerm.rangeRestrict u)⁻¹ = a := by rw [hu,inv_inv,ht]
    rw [← ha]
    exact hdisp u (toKernel x) (Or.inr x.val.property)⟩
  have hvi : Function.Injective fixed := by
    intro x y h
    have hb := E.injective (congrArg (fun v : V => v.val) h)
    have hk := F.displacementVector_injective (congrArg Multiplicative.ofAdd hb)
    exact Subtype.ext (Subtype.ext (congrArg (fun a : F.blockKernel => a.val) hk))
  let : Finite (BitVec 3) := Finite.of_surjective c hc
  let : Finite (BitVec 3 → ZMod 2) := Finite.of_injective E.symm E.symm.injective
  have ha := Nat.card_le_card_of_injective actor hai
  have hv := Nat.card_le_card_of_injective fixed hvi
  have hf := Subgroup.card_ker_mul_card_range f
  rw [Nat.mul_comm] at hf
  rw [hLSpace,Nat.mul_comm,hP,← hf]
  exact Nat.mul_le_mul ha hv

/-- info: 'Erdos1162.CyclicBlockCoordinates.elementaryEight_quotient_center_card_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementaryEight_quotient_center_card_mul_le

end Erdos1162.CyclicBlockCoordinates

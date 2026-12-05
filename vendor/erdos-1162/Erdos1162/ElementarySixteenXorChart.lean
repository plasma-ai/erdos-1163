module

public import Erdos1162.BinaryKernelAugmentation
public import Erdos1162.ElementaryBinaryActionChart
public import Erdos1162.ElementarySixteenMoment
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# XOR chart for elementary sixteen-point actions

A faithful transitive action of a finite group of exponent two on sixteen points becomes the regular
XOR action on `BitVec 4` after one relabelling (`elementarySixteen_xor_chart`). A proper subgroup
with at least three elements, in a group with injective additive XOR labels, gives three independent
nonzero directions, two inside and one outside (`exists_three_xor_directions_of_proper`). The
relabelling `elementarySixteenLabelMap` turns pullback into XOR translation and, when the top acts
by every translation, carries stable submodules and the augmentation of the top to their regular
versions (`elementarySixteenLabelMap_augmentation`).
-/

@[expose] public section

set_option autoImplicit false

open MulAction

namespace Erdos1162

open BinaryPermutationGeneration

private theorem elementarySixteen_word_coord :
    ∀ a : BitVec 4, ElementarySixteenMoment.coordCode (ElementarySixteenMoment.coord a) = a := by
  decide +kernel

private theorem elementarySixteen_word_add : ∀ v w : Fin 4 → ZMod 2,
    ElementarySixteenMoment.coordCode (v+w) =
      ElementarySixteenMoment.coordCode v ^^^ ElementarySixteenMoment.coordCode w := by
  decide +kernel

private def elementarySixteenWordEquiv : (Fin 4 → ZMod 2) ≃ BitVec 4 :=
  ⟨ElementarySixteenMoment.coordCode, ElementarySixteenMoment.coord,
    fun v => funext (ElementarySixteenMoment.coord_coordCode v), elementarySixteen_word_coord⟩

/-- A faithful elementary sixteen-point action is the regular action by XOR
on four-bit labels after one reindexing of the original points. -/
theorem elementarySixteen_xor_chart
    {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (x₀ : X) (hcard : Nat.card X = 16) (hsq : ∀ g : G, g^2 = 1) :
    ∃ (e : X ≃ BitVec 4) (c : G → BitVec 4), Function.Surjective c ∧
      ∀ g x, e (g • x) = c g ^^^ e x := by
  obtain ⟨e,c,h⟩ := elementaryBinary_action_chart x₀ 4 hcard hsq
  refine ⟨e.trans elementarySixteenWordEquiv, fun g => ElementarySixteenMoment.coordCode (c g).toAdd, ?_, ?_⟩
  · intro b
    obtain ⟨g,hg⟩ := c.surjective (Multiplicative.ofAdd (ElementarySixteenMoment.coord b))
    refine ⟨g,?_⟩
    change ElementarySixteenMoment.coordCode (c g).toAdd = b
    rw [hg]
    exact elementarySixteen_word_coord b
  · intro g x
    change ElementarySixteenMoment.coordCode (e (g • x)) =
      ElementarySixteenMoment.coordCode (c g).toAdd ^^^ ElementarySixteenMoment.coordCode (e x)
    rw [h, elementarySixteen_word_add]

/-- An actual proper subgroup of size at least three supplies two distinct
nonidentity directions and a third direction outside it. -/
theorem exists_three_xor_directions_of_proper {G : Type*} [Group G] [Finite G]
    (P : Subgroup G) (hP : P ≠ ⊤) (hcard : 3 ≤ Nat.card P) {w : ℕ}
    (c : G → BitVec w) (hci : Function.Injective c)
    (hcmul : ∀ t s, c (t*s) = c t ^^^ c s) :
    ∃ t p q : G, t ∉ P ∧ p ∈ P ∧ q ∈ P ∧
      c t ≠ 0 ∧ c p ≠ 0 ∧ c q ≠ 0 ∧
      c t ≠ c p ∧ c t ≠ c q ∧ c p ≠ c q ∧ c t ^^^ c p ≠ c q := by
  classical
  obtain ⟨t,ht⟩ : ∃ t : G, t ∉ P := by
    by_contra! hall
    exact hP (top_unique fun u _ => hall u)
  have hP₃ : 3 ≤ ENat.card P := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  obtain ⟨p,hp,_⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) (1 : P)
  obtain ⟨q,hq,hqp⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) p
  have h1 : c 1 = 0 := by simpa only [one_mul, BitVec.xor_self, BitVec.ofNat_eq_ofNat] using hcmul 1 1
  have hzero {u : G} (hu : u ≠ 1) : c u ≠ 0 := fun h => hu (hci (h.trans h1.symm))
  refine ⟨t,p,q,ht,p.property,q.property,hzero ?_,hzero ?_,hzero ?_,?_,?_,?_,?_⟩
  · exact fun h => ht (h.symm ▸ P.one_mem)
  · exact fun h => hp (Subtype.ext h)
  · exact fun h => hq (Subtype.ext h)
  · exact fun h => ht (hci h ▸ p.property)
  · exact fun h => ht (hci h ▸ q.property)
  · exact fun h => hqp (Subtype.ext (hci h).symm)
  · intro h
    have he : t * (p : G) = q := hci ((hcmul t p).trans h)
    have hpq : t * (p : G) ∈ P := he.symm ▸ q.property
    exact ht (by simpa only [mul_inv_cancel_right] using P.mul_mem hpq (P.inv_mem p.property))

section Chart

variable {K I : Type} [Group K] [MulAction K I]
  (e : I ≃ BitVec 4) (c : K → BitVec 4)

/-- Change from the original function coordinates to the sixteen regular labels. -/
abbrev elementarySixteenLabelMap : (I → ZMod 2) ≃ₗ[ZMod 2] (BitVec 4 → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm

/-- Pullback by an actual top permutation is XOR translation in the regular chart. -/
theorem elementarySixteenLabelMap_shift (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (g : K) (v : I → ZMod 2) :
    elementarySixteenLabelMap e (shift g v) = fun i => elementarySixteenLabelMap e v (c g⁻¹ ^^^ i) := by
  funext i
  change v (g⁻¹ • e.symm i) = v (e.symm (c g⁻¹ ^^^ i))
  apply congrArg v
  apply e.injective
  rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

/-- The stable module remains stable in the regular chart. -/
theorem elementarySixteenLabelMap_stable (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable K M) :
    ElementarySixteenMoment.Stable (M.map (elementarySixteenLabelMap e).toLinearMap) := by
  intro b v hv
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨g,hg⟩ := hc b
  refine Submodule.mem_map.mpr ⟨shift g⁻¹ u,hM _ _ hu,?_⟩
  change elementarySixteenLabelMap e (shift g⁻¹ u) = fun i => elementarySixteenLabelMap e u (b ^^^ i)
  rw [elementarySixteenLabelMap_shift e c he,inv_inv,hg]

/-- Relabeling carries the augmentation for the actual top to the augmentation of
its XOR action on the regular labels. -/
theorem elementarySixteenLabelMap_augmentation (hc : Function.Surjective c)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (M : Submodule (ZMod 2) (I → ZMod 2)) :
    (binaryAugmentation K M).map (elementarySixteenLabelMap e).toLinearMap =
      ElementarySixteenMoment.augmentation (M.map (elementarySixteenLabelMap e).toLinearMap) := by
  let L := elementarySixteenLabelMap e
  let W := M.map L.toLinearMap
  rw [binaryAugmentation,Submodule.map_span,ElementarySixteenMoment.augmentation]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨⟨g,v⟩,rfl⟩,rfl⟩
    let Lv : W := ⟨L v.val,Submodule.mem_map.mpr ⟨v.val,v.property,rfl⟩⟩
    refine ⟨⟨c g⁻¹,Lv⟩,?_⟩
    change (fun i => L v.val (c g⁻¹ ^^^ i) + L v.val i) = L (shift g v.val + v.val)
    rw [map_add,elementarySixteenLabelMap_shift e c he]
    rfl
  · rintro ⟨⟨b,v⟩,rfl⟩
    obtain ⟨u,hu,huv⟩ := Submodule.mem_map.mp v.property
    obtain ⟨g,hg⟩ := hc b
    refine ⟨shift g⁻¹ u + u,⟨⟨g⁻¹,⟨u,hu⟩⟩,rfl⟩,?_⟩
    change L (shift g⁻¹ u + u) = fun i => v.val (b ^^^ i) + v.val i
    change L u = v.val at huv
    rw [map_add,elementarySixteenLabelMap_shift e c he,inv_inv,hg,huv]
    rfl

end Chart

end Erdos1162

module

public import Erdos1162.BinaryPairProducts
public import Erdos1162.ElementaryEightAugmentationChart
public import Erdos1162.ElementaryEightDirections
public import Erdos1162.ElementaryEightAugmentation

/-!
# Trivial normal stabilizers in the regular45 tiny case

The pair-constant map is injective, and on eight transitive blocks every nonidentity kernel element
central in the acting group is the all-pairs flip (`bits_eq_one_of_center_of_ne_one`). For a 2-group
with regular translation top, let `A` be a block subspace of order at most eight and `B` a point
subspace containing all pair constants and a vector with pair sum outside `A`. A normal subgroup is
trivial if all its translate differences on `B` are pair-constant extensions of vectors in `A`
(`regular45_normal_stabilizer_eq_bot`).
-/

public section

set_option autoImplicit false

namespace Erdos1162.CyclicBlockCoordinates

open Equiv MulAction BinaryPermutationGeneration

local instance : Fintype (BitVec 3) :=
  Fintype.ofEquiv (Fin (2 ^ 3)) BitVec.equivFin.toEquiv.symm

private def displacementChoice (g : Fin 8) (a : Fin 16) : BitVec 8 :=
  if 4 ≤ g.val then BitVec.ofNat 8 a.val
  else if 2 ≤ g.val then BitVec.ofNat 8 ((a.val % 4) + 16 * (a.val / 4))
  else BitVec.ofNat 8 ((a.val % 2) + 4 * (a.val / 2 % 2) +
    16 * (a.val / 4 % 2) + 64 * (a.val / 8))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem displacementChoice_check : ∀ (g : Fin 8) (a b : Fin 16), g ≠ 0 →
    ElementaryEightModule.displacement (BitVec.ofFin g) (displacementChoice g a) =
      ElementaryEightModule.displacement (BitVec.ofFin g) (displacementChoice g b) → a = b := by
  decide +kernel

private theorem sixteen_le_card_of_all_regular_displacements
    (A : Submodule (ZMod 2) (BitVec 3 → ZMod 2)) (g : BitVec 3) (hg : g ≠ 0)
    (hA : ∀ v : BitVec 3 → ZMod 2, (fun i => v (g ^^^ i) + v i) ∈ A) :
    16 ≤ Nat.card A := by
  let f (a : Fin 16) : A := ⟨ElementaryEightModule.decode
    (ElementaryEightModule.displacement g (displacementChoice g.toFin a)), by
      rw [ElementaryEightModule.decode_displacement]
      exact hA _⟩
  have hi : Function.Injective f := by
    intro a b h
    have he := ElementaryEightModule.decode_injective (congrArg Subtype.val h)
    have hg' : g.toFin ≠ 0 := fun h => hg (BitVec.equivFin.injective h)
    exact displacementChoice_check g.toFin a b hg' he
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hi

variable {I : Type} {T : Subgroup (Perm I)} (E : CyclicBlockCoordinates T 2 (Fin 8))

theorem pairConstant_injective : Function.Injective E.pairConstant := by
  exact LinearMap.funLeft_injective_of_surjective (ZMod 2) (ZMod 2) _
    (Prod.fst_surjective.comp E.coordinateEquiv.symm.surjective)

private theorem pairConstant_shift_regular (t : T) (v : Fin 8 → ZMod 2) :
    shift t (E.pairConstant v) = E.pairConstant (shift (E.blockPerm.rangeRestrict t) v) := by
  funext x
  obtain ⟨⟨i,a⟩,rfl⟩ := E.coordinateEquiv.surjective x
  change v (E.coordinateEquiv.symm (t⁻¹.val (E.coordinateEquiv (i,a)))).1 =
    v ((E.blockPerm t)⁻¹ (E.coordinateEquiv.symm (E.coordinateEquiv (i,a))).1)
  rw [E.apply_coordinateEquiv, E.coordinateEquiv.symm_apply_apply, E.coordinateEquiv.symm_apply_apply, map_inv]

/-- Any nonidentity central inner flip is the constant flip. -/
theorem bits_eq_one_of_center_of_ne_one [IsPretransitive E.blockPerm.range (Fin 8)]
    (z : E.blockKernel) (hz : z.val ∈ Subgroup.center T) (hne : z.val ≠ 1) : E.displacement z = 1 := by
  have hc (i j : Fin 8) : E.displacement z j = E.displacement z i := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq E.blockPerm.range i j
    obtain ⟨t,rfl⟩ := E.blockPerm.rangeRestrict_surjective g
    have hconj : MulAut.conjNormal t z = z := by
      apply Subtype.ext
      change t * z.val * t⁻¹ = z.val
      rw [Subgroup.mem_center_iff.mp hz t,mul_inv_cancel_right]
    change E.blockPerm t i = j at hg
    have he : E.displacement (MulAut.conjNormal t z : T) j =
        E.displacement z ((E.blockPerm t)⁻¹ j) := by
      rw [MulAut.conjNormal_apply]
      exact E.displacement_conj t z.property j
    rw [hconj, ← hg, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at he
    exact hg ▸ he
  by_cases hzero : E.displacement z 0 = 0
  · have hb : E.displacement z = 0 := funext (fun j => (hc 0 j).trans hzero)
    exfalso
    apply hne
    have he : z = 1 := by
      apply E.displacementVector_injective
      rw [map_one]
      exact congrArg Multiplicative.ofAdd hb
    exact congrArg (fun k : E.blockKernel => k.val) he
  · have hone : E.displacement z 0 = 1 := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (E.displacement z 0) with h | h
      · exact (hzero h).elim
      · exact h
    exact funext (fun j => (hc 0 j).trans hone)

/-- A normal subgroup of the actual inner action cannot fix the lifted
interval modulo a lower subspace of order at most eight. -/
theorem regular45_normal_stabilizer_eq_bot [Finite I] [IsPretransitive E.blockPerm.range (Fin 8)]
    (hT : IsPGroup 2 T) (P : Subgroup T) [P.Normal]
    (e : Fin 8 ≃ BitVec 3) (c : E.blockPerm.range → BitVec 3)
    (he : ∀ g i, e (g • i) = c g ^^^ e i)
    (A : Submodule (ZMod 2) (Fin 8 → ZMod 2)) (hA : Nat.card A ≤ 8)
    (B : Submodule (ZMod 2) (I → ZMod 2))
    (hL : E.pairConstant.range ≤ B)
    (hB : ∃ v ∈ B, E.pairSum v ∉ A)
    (hdisp : ∀ t ∈ P, ∀ v ∈ B, shift t v + v ∈ A.map E.pairConstant) : P = ⊥ := by
  have hPK : P ≤ E.blockKernel := by
    intro t ht
    let g := E.blockPerm.rangeRestrict t
    let L := elementaryEightLabelMap e
    have hLcard : Nat.card (A.map L.toLinearMap) ≤ 8 :=
      (Nat.card_congr (L.submoduleMap A).toEquiv).symm.trans_le hA
    have hshift (v : Fin 8 → ZMod 2) : shift g v + v ∈ A := by
      have hv := hdisp t ht (E.pairConstant v) (hL ⟨v,rfl⟩)
      rw [E.pairConstant_shift_regular, ← map_add] at hv
      obtain ⟨a,ha,heq⟩ := Submodule.mem_map.mp hv
      exact E.pairConstant_injective heq ▸ ha
    have hmodel (v : BitVec 3 → ZMod 2) : (fun i => v (c g⁻¹ ^^^ i) + v i) ∈ A.map L.toLinearMap := by
      have hd := Submodule.mem_map_of_mem (f := L.toLinearMap) (hshift (L.symm v))
      change L (shift g (L.symm v) + L.symm v) ∈ _ at hd
      rw [map_add,elementaryEightLabelMap_shift e c he,LinearEquiv.apply_symm_apply] at hd
      exact hd
    have hzero : c g⁻¹ = 0 := by
      by_contra hneq
      have hh := sixteen_le_card_of_all_regular_displacements _ _ hneq hmodel
      omega
    have h1 : c 1 = 0 := by simpa only [one_mul,BitVec.xor_self,BitVec.ofNat_eq_ofNat] using xor_actor_mul he 1 1
    have hinv : g⁻¹ = 1 := (injective_xor_actor e.injective he) (hzero.trans h1.symm)
    exact congrArg Subtype.val (inv_eq_one.mp hinv)
  by_contra hne
  let : Group.IsNilpotent T := hT.isNilpotent
  have hcen := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  obtain ⟨t,htone⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hcen
  let z : E.blockKernel := ⟨t.val,hPK t.property.1⟩
  have hb := E.bits_eq_one_of_center_of_ne_one z t.property.2 (fun h => htone (Subtype.ext h))
  obtain ⟨v,hv,hnot⟩ := hB
  have hd := hdisp z.val⁻¹ (P.inv_mem t.property.1) v hv
  have h := E.shift_sub_eq_pair_product z v
  rw [hb] at h
  simp only [Pi.one_apply,one_mul] at h
  have hadd : shift z.val⁻¹ v - v = shift z.val⁻¹ v + v := by
    funext j
    exact CharTwo.sub_eq_add _ _
  rw [hadd] at h
  rw [h] at hd
  obtain ⟨a,ha,heq⟩ := Submodule.mem_map.mp hd
  have he : a = E.pairSum v := E.pairConstant_injective heq
  exact hnot (he ▸ ha)

end Erdos1162.CyclicBlockCoordinates

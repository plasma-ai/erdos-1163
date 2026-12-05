module

public import Erdos1162.TreeSylowEight
import Mathlib.Algebra.Group.InjSurj

/-!
# Group operations on switch words

Defines the product and inverse of switch words in `Fin 128`, compatible with the group law of the
binary-tree wreath group (`word_product`, `word_inverse`), and the computational copy `Element`, a
`2`-group with `elementEquiv : Element ≃* W`. Every `2`-subgroup of `S_8` is conjugate into the
image of the binary-tree action (`conjugate_into`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.TreeSylowEight

/-- Compose two switch words by composing their actions and reading the switches. -/
def product (u v : Fin 128) : Fin 128 :=
  decode (fun x => bitAction u (bitAction v x))

theorem word_product (u v : Fin 128) : word (product u v) = word u * word v := by
  change wordEquiv (product u v) = word u * word v
  apply wordEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change product u v = decode (action (word u * word v))
  unfold product
  rw [map_mul]
  congr 1
  funext x
  change bitAction u (bitAction v x) = action (word u) (action (word v) x)
  rw [action_word_eq_bitAction,action_word_eq_bitAction]

theorem bitAction_zero : ∀ x : Fin 8, bitAction 0 x = x := by decide +kernel

theorem word_zero : word 0 = 1 := by
  apply action_injective
  rw [map_one]
  ext x
  rw [action_word_eq_bitAction,bitAction_zero]
  rfl

/-- Every element has order dividing eight, so its inverse is its seventh power. -/
def inverse (u : Fin 128) : Fin 128 :=
  let u₂ := product u u
  let u₄ := product u₂ u₂
  product (product u₄ u₂) u

set_option maxHeartbeats 1000000 in
theorem product_inverse : ∀ u : Fin 128, product u (inverse u) = 0 := by decide +kernel

theorem word_inverse (u : Fin 128) : word (inverse u) = (word u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right (a := word u)
  rw [← word_product,product_inverse,word_zero]

/-- Conjugation into the fixed binary-tree subgroup covers every binary action on eight labels. -/
theorem conjugate_into (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K) :
    ∃ p : Perm (Fin 8), K.map ((MulAut.conj p).toMonoidHom) ≤ action.range := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := hK.exists_le_sylow
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Perm (Fin 8)) P sylow
  use g
  have hs : (sylow : Subgroup (Perm (Fin 8))) = action.range := rfl
  rw [← hs,← hg,Sylow.coe_subgroup_smul,Subgroup.pointwise_smul_def]
  exact Subgroup.map_mono hP

/-- The switch labels form a computational copy of the binary-tree group. -/
structure Element where
  val : Fin 128
  deriving DecidableEq

def elementLabel : Element ≃ Fin 128 where
  toFun := Element.val
  invFun := Element.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype Element := Fintype.ofEquiv (Fin 128) elementLabel.symm

instance : Group Element where
  one := ⟨0⟩
  mul u v := ⟨product u.val v.val⟩
  inv u := ⟨inverse u.val⟩
  mul_assoc u v w := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product (product u.val v.val) w.val) =
      word (product u.val (product v.val w.val))
    simp only [word_product,mul_assoc]
  one_mul u := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product 0 u.val) = word u.val
    rw [word_product,word_zero,one_mul]
  mul_one u := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product u.val 0) = word u.val
    rw [word_product,word_zero,mul_one]
  inv_mul_cancel u := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product (inverse u.val) u.val) = word 0
    rw [word_product,word_inverse,word_zero,inv_mul_cancel]

def elementEquiv : Element ≃* W where
  toEquiv := elementLabel.trans wordEquiv
  map_mul' u v := word_product u.val v.val

theorem element_isPGroup : IsPGroup 2 Element := by
  apply IsPGroup.of_card (n := 7)
  rw [Nat.card_congr elementLabel,Nat.card_fin]
  decide +kernel

/-- info: 'Erdos1162.TreeSylowEight.word_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms word_product

/-- info: 'Erdos1162.TreeSylowEight.word_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms word_inverse

/-- info: 'Erdos1162.TreeSylowEight.conjugate_into' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conjugate_into

end Erdos1162.TreeSylowEight

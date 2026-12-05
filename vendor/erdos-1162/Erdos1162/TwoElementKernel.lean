module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Binary coordinate of a group of order two

Every element of `ZMod 2` is `0` or `1` (`binary_bit_eq_zero_or_one`). For a group `G` of order two
and an element `g ≠ 1` with `g² = 1`, `binaryFlipEquiv` is the isomorphism `C₂ ≃* G` sending the
nonzero bit to `g`.
-/

@[expose] public section

namespace Erdos1162

theorem binary_bit_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The binary coordinate of a two-element group, with the prescribed flip
representing its nonzero bit. -/
noncomputable def binaryFlipEquiv {G : Type*} [Group G] (g : G)
    (hc : Nat.card G = 2) (hne : g ≠ 1) (hsq : g^2 = 1) : Multiplicative (ZMod 2) ≃* G := by
  let f : Multiplicative (ZMod 2) →* G :=
    { toFun := fun a => g^a.toAdd.val
      map_one' := by change g^(0:ℕ) = 1; exact pow_zero g
      map_mul' := by
        intro a b
        change g^(a.toAdd+b.toAdd).val = g^a.toAdd.val * g^b.toAdd.val
        generalize a.toAdd = x, b.toAdd = y
        rcases binary_bit_eq_zero_or_one x with rfl | rfl <;> rcases binary_bit_eq_zero_or_one y with rfl | rfl <;>
          simp only [zero_add, add_zero, show (1 : ZMod 2)+1 = 0 by decide,
            show (0:ZMod 2).val=0 by decide, show (1:ZMod 2).val=1 by decide,
            pow_zero, pow_one, one_mul, mul_one, ← pow_two, hsq, one_pow] }
  have hzero : f (Multiplicative.ofAdd 0) = 1 := pow_zero g
  have hone : f (Multiplicative.ofAdd 1) = g := pow_one g
  apply MulEquiv.ofBijective f
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
    rcases binary_bit_eq_zero_or_one x with rfl | rfl <;> rcases binary_bit_eq_zero_or_one y with rfl | rfl
    · rfl
    · exact (hne ((hzero.symm.trans h).trans hone).symm).elim
    · exact (hne ((hone.symm.trans h).trans hzero)).elim
    · rfl
  · obtain ⟨x, _, hx⟩ := (Nat.card_eq_two_iff' (1 : G)).mp hc
    intro y
    by_cases hy : y = 1
    · exact ⟨Multiplicative.ofAdd 0, hzero.trans hy.symm⟩
    · exact ⟨Multiplicative.ofAdd 1, hone.trans ((hx g hne).trans (hx y hy).symm)⟩

@[simp] theorem binaryFlipEquiv_apply {G : Type*} [Group G] (g : G)
    (hc : Nat.card G = 2) (hne : g ≠ 1) (hsq : g^2 = 1) (a : Multiplicative (ZMod 2)) :
    binaryFlipEquiv g hc hne hsq a = g^a.toAdd.val := rfl

end Erdos1162

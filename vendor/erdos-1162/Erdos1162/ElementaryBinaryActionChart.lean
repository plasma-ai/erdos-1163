module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.NormNum

/-!
# Coordinates for faithful elementary binary actions

A faithful transitive action of a finite group `G` of exponent two on `2^k` points is the regular
translation action of `(ℤ/2)^k` after relabelling: there are a bijection `e : X ≃ (ℤ/2)^k` and an
isomorphism `c : G ≃ (ℤ/2)^k` with `e(g • x) = c(g) + e(x)` (`elementaryBinary_action_chart`).
-/

public section

open MulAction

namespace Erdos1162

set_option maxHeartbeats 1000000 in
/-- A faithful transitive elementary binary action can be numbered by the
vectors of its regular translation group. -/
theorem elementaryBinary_action_chart
    {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (x₀ : X) (k : ℕ) (hcard : Nat.card X = 2^k)
    (hsq : ∀ g : G, g^2 = 1) :
    ∃ (e : X ≃ (Fin k → ZMod 2)) (c : G ≃* Multiplicative (Fin k → ZMod 2)),
      ∀ g x, e (g • x) = (c g).toAdd + e x := by
  let gGroup : Group G := inferInstance
  let : CommGroup G := { gGroup with
    mul_comm a b := (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (hsq g)) a b).eq }
  let point (g : G) := g • x₀
  have hs : Function.Surjective point := fun y => MulAction.exists_smul_eq G x₀ y
  have hi : Function.Injective point := by
    intro a b h
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := hs y
    change a • (g • x₀) = b • (g • x₀)
    rw [← mul_smul, mul_comm a g, mul_smul, ← mul_smul b g, mul_comm b g, mul_smul]
    exact congrArg (fun x : X => g • x) h
  let orbit := Equiv.ofBijective point ⟨hi,hs⟩
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun g =>
    show g.toMul^2 = 1 from hsq g.toMul
  let : Fintype (Additive G) := Fintype.ofFinite _
  have hA : Fintype.card (Additive G) = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr orbit).trans hcard
  have hDim := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  rw [hA,ZMod.card] at hDim
  have hDim' : Module.finrank (ZMod 2) (Additive G) = k := le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hDim.ge)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hDim.le)
  let b := (Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hDim').equivFun
  let c : G ≃* Multiplicative (Fin k → ZMod 2) := b.toAddEquiv.toMultiplicative
  let e₀ : G ≃ (Fin k → ZMod 2) := b.toEquiv
  refine ⟨orbit.symm.trans e₀,c,?_⟩
  intro g y
  have h : orbit.symm (g • y) = g * orbit.symm y := by
    apply orbit.injective
    rw [Equiv.apply_symm_apply]
    change g • y = (g * orbit.symm y) • x₀
    rw [mul_smul]
    exact congrArg (fun y : X => g • y) (orbit.apply_symm_apply y).symm
  change (c (orbit.symm (g • y))).toAdd = (c g).toAdd + (c (orbit.symm y)).toAdd
  rw [h,map_mul]
  rfl

/-- info: 'Erdos1162.elementaryBinary_action_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms elementaryBinary_action_chart

end Erdos1162

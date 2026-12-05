module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Projective action on the ternary plane

`ternaryPlaneProjectiveAction` lets an additive automorphism of the plane `(ℤ/3)²` act on its four
projective directions, labelled by `Fin 4`. An automorphism preserving all four directions is the
identity or negation, so the kernel of this action is central of order at most two
(`ternaryPlaneProjectiveAction_kernel`).
-/

public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

abbrev TernaryPlane := Fin 2 → ZMod 3

private def inversePairLabel (x : TernaryPlane) : Fin 4 :=
  if x 0 = 0 then 0 else if x 1 = 0 then 1 else if x 0 = x 1 then 2 else 3

private def pairRepresentative : Fin 4 → TernaryPlane
  | 0 => ![0,1]
  | 1 => ![1,0]
  | 2 => ![1,1]
  | 3 => ![1,2]

private theorem pairRepresentative_ne_zero : ∀ i, pairRepresentative i ≠ 0 := by decide

private theorem inversePairLabel_representative : ∀ i, inversePairLabel (pairRepresentative i) = i := by
  decide

private theorem inversePairLabel_eq_iff : ∀ x y : TernaryPlane,
    x ≠ 0 → y ≠ 0 → (inversePairLabel x = inversePairLabel y ↔ x = y ∨ x = -y) := by
  decide

private theorem inversePairLabel_map_aux (f : AddAut TernaryPlane) (x y : TernaryPlane)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : inversePairLabel x = inversePairLabel y) :
    inversePairLabel (f x) = inversePairLabel (f y) := by
  apply (inversePairLabel_eq_iff _ _ (f.map_ne_zero_iff.mpr hx) (f.map_ne_zero_iff.mpr hy)).mpr
  rcases (inversePairLabel_eq_iff x y hx hy).mp h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (by rw [h,map_neg])

private theorem inversePairLabel_map (f : AddAut TernaryPlane) {x : TernaryPlane} (hx : x ≠ 0) :
    inversePairLabel (f (pairRepresentative (inversePairLabel x))) = inversePairLabel (f x) :=
  inversePairLabel_map_aux f _ x (pairRepresentative_ne_zero _) hx (inversePairLabel_representative _)

private def planeProjectivePerm (f : AddAut TernaryPlane) : Perm (Fin 4) where
  toFun i := inversePairLabel (f (pairRepresentative i))
  invFun i := inversePairLabel (f.symm (pairRepresentative i))
  left_inv i := by
    change inversePairLabel (f.symm (pairRepresentative
      (inversePairLabel (f (pairRepresentative i))))) = i
    rw [inversePairLabel_map f.symm (f.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i)),
      f.symm_apply_apply,inversePairLabel_representative]
  right_inv i := by
    change inversePairLabel (f (pairRepresentative
      (inversePairLabel (f.symm (pairRepresentative i))))) = i
    rw [inversePairLabel_map f (f.symm.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i)),
      f.apply_symm_apply,inversePairLabel_representative]

abbrev TernaryPlaneAut := Multiplicative (AddAut TernaryPlane)

/-- The four projective directions retain the actual action of a ternary
plane automorphism. -/
def ternaryPlaneProjectiveAction : TernaryPlaneAut →* Perm (Fin 4) where
  toFun f := planeProjectivePerm f.toAdd
  map_one' := by
    apply Equiv.ext
    intro i
    exact inversePairLabel_representative i
  map_mul' f g := by
    apply Equiv.ext
    intro i
    change inversePairLabel (f.toAdd (g.toAdd (pairRepresentative i))) =
      inversePairLabel (f.toAdd (pairRepresentative (inversePairLabel (g.toAdd (pairRepresentative i)))))
    symm
    exact inversePairLabel_map f.toAdd (g.toAdd.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i))

private def ternaryNegation : TernaryPlaneAut := Multiplicative.ofAdd (AddEquiv.neg _)

private theorem ternary_basis_sum (x : TernaryPlane) :
    x = (x 0).val • pairRepresentative 1 + (x 1).val • pairRepresentative 0 := by
  funext i
  fin_cases i <;> simp [pairRepresentative,nsmul_eq_mul]

private theorem ternary_equal_on_basis (f g : AddAut TernaryPlane)
    (h₀ : f (pairRepresentative 0) = g (pairRepresentative 0))
    (h₁ : f (pairRepresentative 1) = g (pairRepresentative 1)) : f = g := by
  ext x
  conv_lhs => rw [ternary_basis_sum x]
  conv_rhs => rw [ternary_basis_sum x]
  rw [map_add,map_add,map_nsmul,map_nsmul,map_nsmul,map_nsmul,h₀,h₁]

private theorem ternary_same_sign_of_preserve_sum (a b : TernaryPlane)
    (ha : a = pairRepresentative 0 ∨ a = -pairRepresentative 0)
    (hb : b = pairRepresentative 1 ∨ b = -pairRepresentative 1)
    (hab : a+b = pairRepresentative 2 ∨ a+b = -pairRepresentative 2) :
    (a = pairRepresentative 0 ∧ b = pairRepresentative 1) ∨
      (a = -pairRepresentative 0 ∧ b = -pairRepresentative 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl ⟨rfl,rfl⟩
  · exfalso
    revert hab
    decide
  · exfalso
    revert hab
    decide
  · exact Or.inr ⟨rfl,rfl⟩

private theorem eq_one_or_negation_of_mem_ker (f : ternaryPlaneProjectiveAction.ker) :
    f.val = 1 ∨ f.val = ternaryNegation := by
  have h (i : Fin 4) : f.val.toAdd (pairRepresentative i) = pairRepresentative i ∨
      f.val.toAdd (pairRepresentative i) = -pairRepresentative i := by
    apply (inversePairLabel_eq_iff _ _ (f.val.toAdd.map_ne_zero_iff.mpr (pairRepresentative_ne_zero i))
      (pairRepresentative_ne_zero i)).mp
    rw [inversePairLabel_representative]
    change ternaryPlaneProjectiveAction f.val i = i
    exact (congrArg (fun g : Perm (Fin 4) => g i) (MonoidHom.mem_ker.mp f.property)).trans rfl
  have hsum : pairRepresentative 0 + pairRepresentative 1 = pairRepresentative 2 := by decide
  have hsign := ternary_same_sign_of_preserve_sum _ _ (h 0) (h 1)
    (by simpa only [← map_add,hsum] using h 2)
  rcases hsign with h | h
  · exact Or.inl (Multiplicative.toAdd.injective (ternary_equal_on_basis _ _ h.1 h.2))
  · exact Or.inr (Multiplicative.toAdd.injective (ternary_equal_on_basis _ _ h.1 h.2))

/-- A plane automorphism preserving all four directions is the identity or
negation. The projective kernel is central and has order at most two. -/
theorem ternaryPlaneProjectiveAction_kernel :
    ternaryPlaneProjectiveAction.ker ≤ Subgroup.center TernaryPlaneAut ∧
      Nat.card ternaryPlaneProjectiveAction.ker ≤ 2 := by
  classical
  constructor
  · intro f hf
    have he : f = 1 ∨ f = ternaryNegation := eq_one_or_negation_of_mem_ker ⟨f,hf⟩
    rcases he with he | he
    · simpa only [he] using (Subgroup.center TernaryPlaneAut).one_mem
    · rw [he]
      apply Subgroup.mem_center_iff.mpr
      intro g
      apply Multiplicative.toAdd.injective
      apply AddEquiv.ext
      intro x
      change g.toAdd (-x) = -g.toAdd x
      exact map_neg g.toAdd x
  · let f (g : ternaryPlaneProjectiveAction.ker) : Fin 2 := if g.val = 1 then 0 else 1
    have hf : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      change (if a.val = 1 then (0 : Fin 2) else 1) =
        (if b.val = 1 then 0 else 1) at he
      rcases eq_one_or_negation_of_mem_ker a with ha|ha <;>
        rcases eq_one_or_negation_of_mem_ker b with hb|hb
      · exact ha.trans hb.symm
      · by_contra hne
        have hb' : b.val ≠ 1 := fun h => hne (ha.trans h.symm)
        simp [ha,hb'] at he
      · by_contra hne
        have ha' : a.val ≠ 1 := fun h => hne (h.trans hb.symm)
        simp [ha',hb] at he
      · exact ha.trans hb.symm
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- info: 'Erdos1162.ternaryPlaneProjectiveAction_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ternaryPlaneProjectiveAction_kernel

end Erdos1162

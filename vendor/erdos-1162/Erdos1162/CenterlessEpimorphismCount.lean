module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Epimorphisms onto a centerless group

For a centerless target `U`, two epimorphisms that agree on the commutator subgroup have the same
kernel, so the remaining choices are automorphisms. `card_epimorphisms_le_commutator_characters`
deduces that the number of epimorphisms `G → U` is at most the number of homomorphisms from `[G, G]`
to `C` times `|Aut U|`, where `C` is isomorphic to a subgroup of `U` containing `[U, U]`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators commutatorElement

namespace Erdos1162

private theorem ker_le_of_eq_on_commutator {G U : Type*} [Group G] [Group U]
    (hcenter : ∀ a : U, (∀ b : U, Commute a b) → a = 1)
    (f g : G →* U) (hg : Function.Surjective g)
    (h : ∀ x ∈ commutator G, f x = g x) : f.ker ≤ g.ker := by
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply hcenter
  intro a
  obtain ⟨y,rfl⟩ := hg a
  have hm : ⁅x,y⁆ ∈ commutator G := Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have he := h ⁅x,y⁆ hm
  rw [map_commutatorElement,map_commutatorElement,MonoidHom.mem_ker.mp hx] at he
  apply commutatorElement_eq_one_iff_commute.mp
  simpa [commutatorElement_def] using he.symm

/-- For a centerless target, epimorphisms with the same commutator
restriction have the same kernel. The remaining choices are automorphisms. -/
theorem card_epimorphisms_le_commutator_characters {G U C : Type*}
    [Group G] [Group U] [Group C] [Finite G] [Finite U] [Finite C]
    (P : Subgroup U) (hP : commutator U ≤ P) (e : P ≃* C)
    (hcenter : ∀ a : U, (∀ b : U, Commute a b) → a = 1) :
    Nat.card {f : G →* U // Function.Surjective f} ≤
      Nat.card (commutator G →* C) * Nat.card (U ≃* U) := by
  classical
  let : Finite (G →* U) := Finite.of_injective (fun f : G →* U => (f : G → U)) DFunLike.coe_injective
  let E := {f : G →* U // Function.Surjective f}
  let D := commutator G
  let : Finite (D →* C) := Finite.of_injective (fun f : D →* C => (f : D → C)) DFunLike.coe_injective
  let : Fintype (D →* C) := Fintype.ofFinite _
  let restrict (f : E) : D →* C := e.toMonoidHom.comp ((f.val.comp D.subtype).codRestrict P (fun x => by
    apply hP
    rw [← map_commutator_of_surjective f.property]
    exact ⟨x.val,x.property,rfl⟩))
  have hker {f g : E} (h : restrict f = restrict g) : f.val.ker = g.val.ker := by
    have he (x : G) (hx : x ∈ D) : f.val x = g.val x := by
      have hi := e.injective (DFunLike.congr_fun h (⟨x,hx⟩ : D))
      exact congrArg Subtype.val hi
    exact le_antisymm (ker_le_of_eq_on_commutator hcenter f.val g.val g.property he)
      (ker_le_of_eq_on_commutator hcenter g.val f.val f.property (fun x hx => (he x hx).symm))
  have hcount (c : D →* C) : Nat.card {f : E // restrict f = c} ≤ Nat.card (U ≃* U) := by
    let X := {f : E // restrict f = c}
    by_cases hX : Nonempty X
    · obtain ⟨f⟩ := hX
      let a (g : X) : U ≃* U :=
        ((QuotientGroup.quotientKerEquivOfSurjective f.val.val f.val.property).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (hker (f.property.trans g.property.symm)))).trans
            (QuotientGroup.quotientKerEquivOfSurjective g.val.val g.val.property)
      have ha (g : X) (x : G) : a g (f.val.val x) = g.val.val x := by
        let F := QuotientGroup.quotientKerEquivOfSurjective f.val.val f.val.property
        have hF : F.symm (f.val.val x) = QuotientGroup.mk' f.val.val.ker x := by
          apply F.injective
          rw [F.apply_symm_apply]
          rfl
        change (QuotientGroup.quotientKerEquivOfSurjective g.val.val g.val.property)
          ((QuotientGroup.quotientMulEquivOfEq (hker (f.property.trans g.property.symm))) (F.symm (f.val.val x))) = g.val.val x
        rw [hF]
        rfl
      apply Nat.card_le_card_of_injective a
      intro g k h
      apply Subtype.ext
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      rw [← ha g x, ← ha k x,h]
    · let noEpic (f : X) : U ≃* U := (hX ⟨f⟩).elim
      exact Nat.card_le_card_of_injective noEpic (fun f _ _ => (hX ⟨f⟩).elim)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv restrict),Nat.card_sigma]
  apply (Finset.sum_le_sum (fun c _ => hcount c)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  rfl

/-- info: 'Erdos1162.card_epimorphisms_le_commutator_characters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_epimorphisms_le_commutator_characters

end Erdos1162

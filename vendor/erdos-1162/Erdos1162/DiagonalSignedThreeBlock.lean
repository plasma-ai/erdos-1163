module

public import Erdos1162.WreathProduct
public import Erdos1162.WreathProductAction
public import Erdos1162.WreathProductMap
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Diagonal signed quotients on three blocks

For `φ : A → W(ℤ/2,Q,I)` on three blocks, `signedWreathTotalSign` records the product of the signs
and the top element in `Q`. If elements with trivial top have constant signs, this map is injective
on `φ(A)`, and `A ⧸ ker φ ≅ ℤ/2 × Q` if the projection of `φ(A)` onto `Q` is onto and its kernel
realizes a nontrivial sign (`diagonalSignedQuotientEquiv`). With constant signs on the top kernel
and a faithful action of `Q` on the blocks, the quotient acts faithfully on five labels.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators

namespace Erdos1162

open WreathProduct

variable {A Q I : Type*} [Group A] [Group Q] [MulAction Q I] [Fintype I]

/-- Multiply the local signs while retaining the actual permutation of the blocks. -/
def signedWreathTotalSign :
    WreathProduct (Multiplicative (ZMod 2)) Q I →*
      Multiplicative (ZMod 2) × Q where
  toFun w := (∏ i, w.left i, w.right)
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · change (∏ i, x.left i*y.left (x.right⁻¹ • i)) = (∏ i, x.left i)*(∏ i, y.left i)
      rw [Finset.prod_mul_distrib]
      exact congrArg ((∏ i, x.left i) * ·)
        (Equiv.prod_comp (MulAction.toPerm (β := I) x.right⁻¹) y.left)
    · rfl

variable (φ : A →* WreathProduct (Multiplicative (ZMod 2)) Q I)

private theorem diagonal_totalSign (hI : Fintype.card I = 3) (a : A)
    (hdiag : ∀ i j : I, (φ a).left i = (φ a).left j) (j : I) :
    (∏ i, (φ a).left i) = (φ a).left j := by
  have h : (∏ i, (φ a).left i) = ∏ _i : I, (φ a).left j :=
    Finset.prod_congr rfl (fun i _ => hdiag i j)
  rw [h,Finset.prod_const,Finset.card_univ,hI]
  apply Multiplicative.toAdd.injective
  rw [pow_succ,pow_two]
  exact (by decide : ∀ x : ZMod 2, x+x+x=x) _

/-- The total sign and block top distinguish all elements of the literal
signed image when its base kernel is diagonal. -/
theorem diagonal_signed_range_injective (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j) :
    Function.Injective (signedWreathTotalSign.comp φ.range.subtype) := by
  let f := signedWreathTotalSign.comp φ.range.subtype
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply le_bot_iff.mp
  intro w hw
  obtain ⟨a,ha⟩ := w.property
  have hwa : φ.rangeRestrict a = w := Subtype.ext ha
  subst w
  have h := MonoidHom.mem_ker.mp hw
  change ((∏ i, (φ a).left i),(φ a).right) = (1,1) at h
  have ht := congrArg Prod.snd h
  have hs := congrArg Prod.fst h
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext j
    exact (diagonal_totalSign φ hI a (hdiag a ht) j).symm.trans hs
  · exact ht

private theorem binary_sign_cases (u v : Multiplicative (ZMod 2)) (hu : u ≠ 1) :
    v = 1 ∨ v = u := by
  have h := (by decide : ∀ u v : ZMod 2, u ≠ 0 → v = 0 ∨ v = u) u.toAdd v.toAdd
    (fun he => hu (Multiplicative.toAdd.injective he))
  rcases h with hv | hv
  · exact Or.inl (Multiplicative.toAdd.injective hv)
  · exact Or.inr (Multiplicative.toAdd.injective hv)

/-- A nontrivial diagonal sign kernel supplies both signs independently
of the block permutation. -/
theorem diagonal_signed_range_surjective (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j)
    (htop : Function.Surjective (fun a : A => (φ a).right))
    (hne : ∃ a : A, (φ a).right = 1 ∧ ∃ i : I, (φ a).left i ≠ 1) :
    Function.Surjective (signedWreathTotalSign.comp φ.range.subtype) := by
  let f := signedWreathTotalSign.comp φ.range.subtype
  change Function.Surjective f
  obtain ⟨a,ha,i,hi⟩ := hne
  have hb (v : Multiplicative (ZMod 2)) : ∃ x : φ.range, f x = (v,1) := by
    rcases binary_sign_cases ((φ a).left i) v hi with rfl | rfl
    · exact ⟨1,f.map_one⟩
    · exact ⟨φ.rangeRestrict a,Prod.ext (diagonal_totalSign φ hI a (hdiag a ha) i) ha⟩
  rintro ⟨s,q⟩
  obtain ⟨b,hbq⟩ := htop q
  let x := φ.rangeRestrict b
  obtain ⟨y,hy⟩ := hb (s*(f x).1⁻¹)
  refine ⟨y*x,?_⟩
  rw [map_mul,hy]
  apply Prod.ext
  · change s*(f x).1⁻¹*(f x).1 = s
    rw [inv_mul_cancel_right]
  · change 1*(f x).2 = q
    rw [one_mul]
    exact hbq

/-- The signed quotient of the original group is the direct product of
the global sign and the original block top. -/
noncomputable def diagonalSignedQuotientEquiv (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j)
    (htop : Function.Surjective (fun a : A => (φ a).right))
    (hne : ∃ a : A, (φ a).right = 1 ∧ ∃ i : I, (φ a).left i ≠ 1) :
    A ⧸ φ.ker ≃* Multiplicative (ZMod 2) × Q :=
  (QuotientGroup.quotientKerEquivRange φ).trans
    (MulEquiv.ofBijective (signedWreathTotalSign.comp φ.range.subtype)
      ⟨diagonal_signed_range_injective φ hI hdiag,diagonal_signed_range_surjective φ hI hdiag htop hne⟩)

@[simp] theorem diagonalSignedQuotientEquiv_mk' (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j)
    (htop : Function.Surjective (fun a : A => (φ a).right))
    (hne : ∃ a : A, (φ a).right = 1 ∧ ∃ i : I, (φ a).left i ≠ 1) (a : A) :
    diagonalSignedQuotientEquiv φ hI hdiag htop hne (QuotientGroup.mk' φ.ker a) =
      ((∏ i, (φ a).left i),(φ a).right) := rfl

/-- A diagonal signed quotient on three blocks has a faithful action on a
regular pair and the original three block labels. -/
theorem diagonal_signed_range_has_five_label_action [FaithfulSMul Q I]
    (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j) :
    ∃ f : φ.range →* Perm (Fin 5), Function.Injective f := by
  let C := Multiplicative (ZMod 2)
  let : Fintype C := Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm
  let e : C ⊕ I ≃ Fin 5 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,hI,Fintype.card_congr (Multiplicative.toAdd : C ≃ ZMod 2),ZMod.card])
  let f := signedWreathTotalSign.comp φ.range.subtype
  let g : C × Q →* Perm (C ⊕ I) := (Perm.sumCongrHom C I).comp
    ((MulAction.toPermHom C C).prodMap (MulAction.toPermHom Q I))
  have hg : Function.Injective g := Perm.sumCongrHom_injective.comp
    (MulAction.toPerm_injective.prodMap MulAction.toPerm_injective)
  exact ⟨e.permCongrHom.toMonoidHom.comp (g.comp f),e.permCongrHom.injective.comp
    (hg.comp (diagonal_signed_range_injective φ hI hdiag))⟩

/-- The faithful comparison also applies directly to the quotient of the
original group by its literal translation kernel. -/
theorem diagonal_signed_quotient_has_five_label_action [FaithfulSMul Q I]
    (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j) :
    ∃ f : A ⧸ φ.ker →* Perm (Fin 5), Function.Injective f := by
  obtain ⟨f,hf⟩ := diagonal_signed_range_has_five_label_action φ hI hdiag
  let e := QuotientGroup.quotientKerEquivRange φ
  exact ⟨f.comp e.toMonoidHom,hf.comp e.injective⟩

end Erdos1162

/-- info: 'Erdos1162.diagonalSignedQuotientEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.diagonalSignedQuotientEquiv

/-- info: 'Erdos1162.diagonal_signed_quotient_has_five_label_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.diagonal_signed_quotient_has_five_label_action

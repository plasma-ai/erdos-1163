module

public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push

/-!
# Automorphisms acting on inverse pairs

For a finite commutative group `A` of odd order, the nonidentity elements fall into `(|A| - 1)/2`
inverse pairs, and an automorphism fixing every pair acts as the identity or as inversion. Hence a
faithful action of `R` by automorphisms of `A` gives a homomorphism `R → S_{(|A|-1)/2}` with kernel
of order at most two (`exists_comparison`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped IsMulCommutative

namespace Erdos1162.InversePairComparison

private abbrev Nonidentity (A : Type) [One A] := {a : A // a ≠ 1}

private def inverseSetoid (A : Type) [Group A] : Setoid (Nonidentity A) where
  r a b := a.val = b.val ∨ a.val = b.val⁻¹
  iseqv := by
    refine ⟨fun _ => Or.inl rfl,?_,?_⟩
    · rintro a b (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by simpa using congrArg Inv.inv h.symm)
    · rintro a b c (h | h) (k | k)
      · exact Or.inl (h.trans k)
      · exact Or.inr (h.trans k)
      · exact Or.inr (h.trans (congrArg Inv.inv k))
      · exact Or.inl (by simpa using h.trans (congrArg Inv.inv k))

private abbrev Pairs (A : Type) [Group A] := Quotient (inverseSetoid A)

private def pairOf {A : Type} [Group A] (a : Nonidentity A) : Pairs A := Quotient.mk (inverseSetoid A) a

private def invNonidentity {A : Type} [Group A] (a : Nonidentity A) : Nonidentity A :=
  ⟨a.val⁻¹, fun h => a.property (inv_eq_one.mp h)⟩

private theorem inversePair_card {A : Type} [Group A] [Finite A]
    (hno : ∀ a : A, a = a⁻¹ → a = 1) : Nat.card (Pairs A) = (Nat.card A-1)/2 := by
  classical
  let : Finite (Pairs A) :=
    Finite.of_surjective pairOf (fun z => Quotient.inductionOn z (fun a => ⟨a,rfl⟩))
  let : Fintype (Pairs A) := Fintype.ofFinite _
  have hfibre (x : Pairs A) : Nat.card {a : Nonidentity A // pairOf a = x} = 2 := by
    refine Quotient.inductionOn x fun a => ?_
    change Nat.card {a' : Nonidentity A // pairOf a' = pairOf a} = 2
    let f (b : Bool) : {a' : Nonidentity A // pairOf a' = pairOf a} :=
      if b then ⟨invNonidentity a, Quotient.sound (s := inverseSetoid A) (Or.inr rfl)⟩ else ⟨a,rfl⟩
    have hneq : invNonidentity a ≠ a := fun he =>
      a.property (hno a.val (congrArg Subtype.val he).symm)
    have hi : Function.Injective f := by
      intro b c h
      cases b <;> cases c
      · rfl
      · exact False.elim (hneq (congrArg Subtype.val h).symm)
      · exact False.elim (hneq (congrArg Subtype.val h))
      · rfl
    have hs : Function.Surjective f := by
      rintro ⟨b,hb⟩
      have hr := Quotient.exact (s := inverseSetoid A) hb
      change b.val = a.val ∨ b.val = a.val⁻¹ at hr
      rcases hr with he | he
      · exact ⟨false, Subtype.ext (Subtype.ext he.symm)⟩
      · exact ⟨true, Subtype.ext (Subtype.ext he.symm)⟩
    simp [Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm, Nat.card_eq_fintype_card]
  have hn : Nat.card (Nonidentity A) = Nat.card A - 1 := by
    let : Fintype A := Fintype.ofFinite _
    simp [Nonidentity, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  have hs := Nat.card_congr (Equiv.sigmaFiberEquiv (pairOf (A := A)))
  rw [Nat.card_sigma, hn] at hs
  simp_rw [hfibre] at hs
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card] at hs
  omega

private def pairPerm {A : Type} [Group A] (g : MulAut A) : Perm (Pairs A) where
  toFun := Quotient.map' (fun a => ⟨g a.val,fun h => a.property (g.injective (h.trans g.map_one.symm))⟩)
    (by
      rintro a b (h | h)
      · exact Or.inl (congrArg g h)
      · exact Or.inr ((congrArg g h).trans (map_inv g _)))
  invFun := Quotient.map' (fun a => ⟨g.symm a.val,fun h => a.property (g.symm.injective (h.trans g.symm.map_one.symm))⟩)
    (by
      rintro a b (h | h)
      · exact Or.inl (congrArg g.symm h)
      · exact Or.inr ((congrArg g.symm h).trans (map_inv g.symm _)))
  left_inv a := Quotient.inductionOn a (fun x => Quotient.sound' (Or.inl (g.symm_apply_apply x.val)))
  right_inv a := Quotient.inductionOn a (fun x => Quotient.sound' (Or.inl (g.apply_symm_apply x.val)))

private def pairAction (A : Type) [Group A] : MulAut A →* Perm (Pairs A) where
  toFun := pairPerm
  map_one' := by
    ext a
    refine Quotient.inductionOn a fun x => ?_
    exact Quotient.sound' (Or.inl rfl)
  map_mul' g h := by
    ext a
    refine Quotient.inductionOn a fun x => ?_
    exact Quotient.sound' (Or.inl rfl)

private theorem pointwise_of_pair_kernel {A : Type} [Group A]
    (g : MulAut A) (hg : g ∈ (pairAction A).ker) :
    ∀ a : A, g a = a ∨ g a = a⁻¹ := by
  intro a
  by_cases h : a = 1
  · subst a
    exact Or.inl g.map_one
  have he := congrArg (fun f : Perm (Pairs A) => f (pairOf ⟨a,h⟩)) (MonoidHom.mem_ker.mp hg)
  exact Quotient.exact (s := inverseSetoid A) he

private theorem pair_kernel_eq_one_or_inv {A : Type} [Group A] [IsMulCommutative A]
    (g : MulAut A) (hg : g ∈ (pairAction A).ker) :
    (∀ a : A, g a = a) ∨ (∀ a : A, g a = a⁻¹) := by
  classical
  have hs := pointwise_of_pair_kernel g hg
  by_cases h : ∀ a : A, g a = a
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have hxi := (hs x).resolve_left hx
  right
  intro y
  rcases hs y with hy | hy
  · by_contra hyi
    rcases hs (x*y) with hxy | hxy
    · apply hx
      rw [map_mul, hy] at hxy
      exact mul_right_cancel hxy
    · apply hyi
      rw [map_mul,hxi,hy,mul_inv_rev,mul_comm y⁻¹] at hxy
      exact hy.trans (mul_left_cancel hxy)
  · exact hy

/-- A faithful automorphism group of a finite abelian group of odd order
acts on inverse pairs of nonidentity elements with a kernel of order at most two. -/
theorem exists_comparison {A R : Type} [Group A] [IsMulCommutative A] [Finite A] [Group R] [Finite R]
    (ρ : R →* MulAut A) (hρ : Function.Injective ρ)
    (hodd : Odd (Nat.card A)) :
    ∃ f : R →* Perm (Fin ((Nat.card A-1)/2)), Nat.card f.ker ≤ 2 := by
  classical
  have hno (a : A) (ha : a = a⁻¹) : a = 1 := by
    have hp : a^2 = 1 := by
      calc
        a^2 = a*a := pow_two a
        _ = a*a⁻¹ := congrArg (a*·) ha
        _ = 1 := mul_inv_cancel a
    have hd := orderOf_dvd_of_pow_eq_one hp
    have hc := orderOf_dvd_natCard a
    have : orderOf a = 1 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd with h | h
      · exact h
      · rw [h] at hc
        obtain ⟨k,hk⟩ := hodd
        omega
    exact orderOf_eq_one_iff.mp this
  let : Finite (Pairs A) :=
    Finite.of_surjective pairOf (fun z => Quotient.inductionOn z (fun a => ⟨a,rfl⟩))
  let e := Finite.equivFinOfCardEq (inversePair_card hno)
  let f := (e.permCongrHom.toMonoidHom.comp (pairAction A)).comp ρ
  refine ⟨f,?_⟩
  let assign (r : f.ker) : Bool := decide (∀ a : A, ρ r.val a = a)
  have hclass (r : f.ker) :
      (∀ a : A, ρ r.val a = a) ∨ (∀ a : A, ρ r.val a = a⁻¹) := by
    apply pair_kernel_eq_one_or_inv
    rw [MonoidHom.mem_ker]
    apply e.permCongrHom.injective
    simpa only [f,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_one] using MonoidHom.mem_ker.mp r.property
  have hi : Function.Injective assign := by
    intro y z he
    apply Subtype.ext
    apply hρ
    ext a
    by_cases h : ∀ a : A, ρ y.val a = a
    · have h' : ∀ a : A, ρ z.val a = a := by
        simpa [assign,h] using he.symm
      exact (h a).trans (h' a).symm
    · have h' : ¬ ∀ a : A, ρ z.val a = a := by simpa [assign,h] using he.symm
      exact ((hclass y).resolve_left h a).trans ((hclass z).resolve_left h' a).symm
  simpa using Nat.card_le_card_of_injective assign hi

end Erdos1162.InversePairComparison

/-- info: 'Erdos1162.InversePairComparison.exists_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.InversePairComparison.exists_comparison

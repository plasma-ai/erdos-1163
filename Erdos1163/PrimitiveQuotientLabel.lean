module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.Index
import Mathlib.Order.Atoms.Finite

/-!
# Primitive quotient labels of transitive actions

The structure `PrimitiveQuotientLabel G X` records an equivariant surjective label map from `X` onto
a preprimitive action on at least two labels, all of whose fibers have the same positive size. Every
transitive action of a finite group on at least two points has one
(`exists_primitive_quotient_label`), obtained as a coset quotient from a coatom above a point
stabilizer.
-/

@[expose] public section

open MulAction

namespace Erdos1163

universe u v

/-- Equivariant labels for a nontrivial preprimitive quotient of an action.
All fibers have the same positive number of points. -/
structure PrimitiveQuotientLabel (G : Type u) (X : Type v) [Group G] [MulAction G X] where
  Labels : Type u
  [fintypeLabels : Fintype Labels]
  [mulActionLabels : MulAction G Labels]
  isPreprimitive : IsPreprimitive G Labels
  degree_ge_two : 2 ≤ Nat.card Labels
  fiberSize : ℕ
  fiberSize_pos : 0 < fiberSize
  label : X → Labels
  surjective : Function.Surjective label
  card_fiber : ∀ y, Nat.card {x : X // label x = y} = fiberSize
  card_eq : Nat.card X = fiberSize * Nat.card Labels
  equivariant : ∀ (g : G) (x : X), label (g • x) = g • label x

attribute [instance] PrimitiveQuotientLabel.fintypeLabels PrimitiveQuotientLabel.mulActionLabels

/-- A coatom above a point stabilizer gives a primitive coset quotient
and an equivariant label map with constant fiber size. -/
theorem exists_primitive_quotient_label {G : Type u} {X : Type v} [Group G] [Finite G] [Finite X]
    [MulAction G X] [IsPretransitive G X] (hX : 2 ≤ Nat.card X) :
    Nonempty (PrimitiveQuotientLabel G X) := by
  classical
  let _ : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let a : X := Classical.choice inferInstance
  let H := stabilizer G a
  have hproper : H ≠ ⊤ := by
    intro heq
    have h := index_stabilizer_of_transitive G a
    change H.index = Nat.card X at h
    rw [heq, Subgroup.index_top] at h
    omega
  obtain ⟨K, hcoat, hHK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hproper
  let Y := G ⧸ K
  let Z := K ⧸ H.subgroupOf K
  let _ : Fintype Y := Fintype.ofFinite Y
  have hdegree : 2 ≤ Nat.card Y := K.one_lt_index_of_ne_top hcoat.ne_top
  let _ : Nontrivial Y := Finite.one_lt_card_iff_nontrivial.mp hdegree
  have hprim : IsPreprimitive G Y := by
    apply (isCoatom_stabilizer_iff_preprimitive G ((1 : G) : Y)).mp
    rw [stabilizer_quotient]
    exact hcoat
  let eOrbit : X ≃ orbit G a :=
    { toFun := fun x => ⟨x, by rw [orbit_eq_univ]; exact Set.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := orbitEquivQuotientStabilizer G a
  let eX : X ≃ Y × Z := (eOrbit.trans e).trans (Subgroup.quotientEquivProdOfLE hHK)
  let label (x : X) : Y := (eX x).1
  have hlabel (g : G) : label (g • a) = (g : Y) := by
    have heq : e (eOrbit (g • a)) = (g : G ⧸ H) := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Subtype.ext (orbitEquivQuotientStabilizer_symm_apply G a g).symm
    calc
      _ = (Subgroup.quotientEquivProdOfLE hHK (e (eOrbit (g • a)))).1 := rfl
      _ = (Subgroup.quotientEquivProdOfLE hHK (g : G ⧸ H)).1 := by rw [heq]
      _ = (g : Y) := rfl
  have hequiv (g : G) (x : X) : label (g • x) = g • label x := by
    obtain ⟨h, rfl⟩ := exists_smul_eq G a x
    calc
      _ = label ((g * h) • a) := by rw [mul_smul]
      _ = (g * h : G) := hlabel _
      _ = g • (h : Y) := rfl
      _ = _ := congrArg (g • ·) (hlabel h).symm
  let z : Z := QuotientGroup.mk 1
  have hsurj (y : Y) : ∃ x, label x = y :=
    ⟨eX.symm (y, z), congrArg Prod.fst (eX.apply_symm_apply (y, z))⟩
  have hcardFiber (y : Y) : Nat.card {x : X // label x = y} = Nat.card Z := by
    let eFiber : {x : X // label x = y} ≃ Z :=
      { toFun := fun x => (eX x.val).2
        invFun := fun u => ⟨eX.symm (y, u), congrArg Prod.fst (eX.apply_symm_apply _)⟩
        left_inv := fun x => Subtype.ext (eX.injective
          ((eX.apply_symm_apply _).trans (Prod.ext x.property.symm rfl)))
        right_inv := fun u => congrArg Prod.snd (eX.apply_symm_apply (y, u)) }
    exact Nat.card_congr eFiber
  have hcard : Nat.card X = Nat.card Z * Nat.card Y := by
    rw [Nat.card_congr eX, Nat.card_prod, mul_comm]
  exact ⟨{
    Labels := Y
    isPreprimitive := hprim
    degree_ge_two := hdegree
    fiberSize := Nat.card Z
    fiberSize_pos := Nat.card_pos
    label := label
    surjective := hsurj
    card_fiber := hcardFiber
    card_eq := hcard
    equivariant := hequiv }⟩

end Erdos1163

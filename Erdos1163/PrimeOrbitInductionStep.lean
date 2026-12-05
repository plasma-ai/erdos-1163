module

public import Erdos1163.PrimeOrbitFixedPointBudget
public import Erdos1163.RestrictedLargePrimeSupport
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Fixed-point induction on a supported orbit

The primitive quotient of a smaller orbit bounds its fixed points.
Equal small fibers retain the slack in that bound.
-/

@[expose] public section

namespace Erdos1163

open Equiv Equiv.Perm MulAction

universe u

/-- The primitive-quotient estimate on a smaller supported orbit carries
one unit of fixed-point slack. -/
theorem prime_orbit_induction_step {X : Type u}
    [Fintype X] [DecidableEq X] {G : Subgroup (Perm X)}
    {A : Set (Perm X)} (hAG : A ⊆ G) {S : Finset X} {a₀ : X} (ha₀ : a₀ ∉ S)
    {p : ℕ} (hp : p.Prime) (hd : Nat.card X < p ^ 2)
    (hAorder : ∀ a ∈ A, orderOf a = p)
    (hsection : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y]
      (J : Subgroup G) (f : J →* Perm Y), p ≤ Nat.card Y → ¬ alternatingGroup Y ≤ f.range)
    (hind : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] {J : Subgroup (Perm Y)},
      Nat.card Y < Nat.card X → IsPreprimitive J Y → ¬ alternatingGroup Y ≤ J →
      ∀ g : J, orderOf g = p →
        p * ((g : Perm Y).supportᶜ.card + 1) ≤ 21 * (g : Perm Y).support.card)
    (g : supportGenerated A S) (hg : orderOf g = p)
    (o : orbitRel.Quotient (supportGenerated A S) X)
    (hmove : ∃ x : o.orbit, g • x ≠ x) :
    p * (Nat.card {x : o.orbit // g • x = x} + 1) ≤
      21 * Nat.card {x : o.orbit // g • x ≠ x} := by
  classical
  let H := supportGenerated A S
  let B : Set H := {a | a.val ∈ A ∧ a.val.support ⊆ S}
  have hHG : H ≤ G := (Subgroup.closure_le G).mpr fun _ hb => hAG hb.1
  have hB : H.subtype '' B = {a | a ∈ A ∧ a.support ⊆ S} := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hb
      exact ⟨⟨a, Subgroup.subset_closure hb⟩, hb, rfl⟩
  have hgen : Subgroup.closure B = ⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    rw [MonoidHom.map_closure, hB, Subgroup.map_top, H.range_subtype]
    rfl
  have hBord (a : H) (ha : a ∈ B) : orderOf a = p :=
    (Subgroup.orderOf_coe a).symm.trans (hAorder a.val ha.1)
  obtain ⟨x, hx⟩ := hmove
  let _ : Nontrivial o.orbit := ⟨⟨g • x, x, hx⟩⟩
  have ho₂ : 2 ≤ Nat.card o.orbit := Finite.one_lt_card
  obtain ⟨D, hDdeg, hDfiber⟩ := exists_primitive_quotient_label_of_prime_generators_on_orbit
    hp hBord hgen hd o ho₂
  have hnotOrbit : a₀ ∉ o.orbit := by
    intro ha
    obtain ⟨t, ht⟩ := exists_smul_eq H (⟨a₀, ha⟩ : o.orbit) x
    have ht' : t.val a₀ = x.val := congrArg Subtype.val ht
    have hfix : t.val a₀ = a₀ := (mem_fixingSubgroup_iff _).mp
      (supportGenerated_le_fixingSubgroup A S t.property) a₀ ha₀
    have hxa : x.val = a₀ := ht'.symm.trans hfix
    apply hx
    apply Subtype.ext
    change g.val x.val = x.val
    rw [hxa]
    exact (mem_fixingSubgroup_iff _).mp (supportGenerated_le_fixingSubgroup A S g.property) a₀ ha₀
  have hOdeg : Nat.card o.orbit < Nat.card X := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    apply Set.ncard_lt_ncard _ Set.finite_univ
    exact Set.ssubset_univ_iff.mpr fun he => hnotOrbit (he.symm ▸ Set.mem_univ a₀)
  have hYdeg : Nat.card D.Labels < Nat.card X := by
    refine (show Nat.card D.Labels ≤ Nat.card o.orbit from ?_).trans_lt hOdeg
    rw [D.card_eq]
    exact Nat.le_mul_of_pos_left _ D.fiberSize_pos
  let f := toPermHom H D.Labels
  let _ : IsPreprimitive H D.Labels := D.isPreprimitive
  let j : D.Labels →ₑ[f.rangeRestrict] D.Labels :=
    { toFun := id
      map_smul' := fun _ _ => rfl }
  have hprim : IsPreprimitive f.range D.Labels :=
    IsPreprimitive.of_surjective (f := j) Function.surjective_id
  let e := Subgroup.subgroupOfEquivOfLe hHG
  have hrange : (f.comp e.toMonoidHom).range = f.range := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨e.symm a, by change f (e (e.symm a)) = f a; rw [e.apply_symm_apply]⟩
  have hAlt : ¬ alternatingGroup D.Labels ≤ f.range := by
    rw [← hrange]
    exact hsection (H.subgroupOf G) (f.comp e.toMonoidHom) hDdeg
  let h : f.range := f.rangeRestrict g
  have hmov : g • D.label x ≠ D.label x :=
    fun he => hx ((D.smul_eq_self_iff_label_fixed_of_fiber_lt hp hDfiber hg x).mpr he)
  have hne : h ≠ 1 := by
    intro he
    exact hmov (congrArg (fun a : f.range => a.val (D.label x)) he)
  have horder : orderOf h = p :=
    (hp.eq_one_or_self_of_dvd _ (hg ▸ orderOf_map_dvd f.rangeRestrict g)).resolve_left
      (orderOf_eq_one_iff.not.mpr hne)
  have hbudget := hind hYdeg hprim hAlt h horder
  apply D.mul_card_fixed_add_slack_le_of_label_budget hp hDfiber hg
  have hfixed :
      Nat.card {y : D.Labels // g • y = y} = h.val.supportᶜ.card := by
    let e' : {y : D.Labels // g • y = y} ≃ (h.val.supportᶜ : Finset D.Labels) :=
      Equiv.subtypeEquivRight fun y => by
        change h.val y = y ↔ y ∈ h.val.supportᶜ
        simp [Perm.mem_support]
    rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmoved :
      Nat.card {y : D.Labels // g • y ≠ y} = h.val.support.card := by
    let e' : {y : D.Labels // g • y ≠ y} ≃ h.val.support :=
      Equiv.subtypeEquivRight fun y => by
        change h.val y ≠ y ↔ y ∈ h.val.support
        exact Perm.mem_support.symm
    rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_coe]
  rwa [hfixed, hmoved]

end Erdos1163

/-- info: 'Erdos1163.prime_orbit_induction_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1163.prime_orbit_induction_step

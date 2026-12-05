module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-!
# Ternary quotient of the alternating group of degree four

`alternating_four_ternary_quotient` gives a surjection `π : A₄ → ZMod 3` whose kernel, the Klein
four-group, lies in every nontrivial normal subgroup of `A₄` and in its own commutator with `A₄`.
Private lemmas record the orders twelve, four and index three and that the Klein four-group contains
its centralizer.
-/

@[expose] public section

set_option autoImplicit false

open scoped commutatorElement

namespace Erdos1162

private abbrev A := alternatingGroup (Fin 4)
private abbrev V := alternatingGroup.kleinFour (Fin 4)

private instance : V.Normal := alternatingGroup.normal_kleinFour (by simp)

private theorem card_alternatingFour : Nat.card A = 12 :=
  alternatingGroup.card_of_card_eq_four (by simp)

private theorem card_alternatingFour_klein : Nat.card V = 4 :=
  alternatingGroup.kleinFour_card_of_card_eq_four (by simp)

private theorem index_alternatingFour_klein : V.index = 3 := by
  rw [Subgroup.index_eq_card_div,card_alternatingFour,card_alternatingFour_klein]

private theorem centralizer_alternatingFour_klein_le :
    Subgroup.centralizer (V : Set A) ≤ V := by
  let C := Subgroup.centralizer (V : Set A)
  let : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour (by simp)
  let : IsMulCommutative V := IsKleinFour.isMulCommutative
  have hVC : V ≤ C := Subgroup.le_centralizer V
  have hdiv : C.index ∣ 3 := index_alternatingFour_klein ▸ Subgroup.index_dvd_of_le hVC
  rcases (Nat.dvd_prime Nat.prime_three).mp hdiv with h | h
  · have hv := Subgroup.centralizer_eq_top_iff_subset.mp (Subgroup.index_eq_one.mp h)
    rw [alternatingGroup.center_eq_bot (by simp)] at hv
    have hbot : V = ⊥ := eq_bot_iff.mpr hv
    have hc := card_alternatingFour_klein
    rw [hbot,Subgroup.card_bot] at hc
    omega
  · have hc := C.index_mul_card
    rw [h,card_alternatingFour] at hc
    have hc' : Nat.card C = 4 := by omega
    exact (Subgroup.eq_of_le_of_card_ge hVC (by rw [hc',card_alternatingFour_klein])).ge

private theorem alternatingFour_normal_card_ne_two (N : Subgroup A) [N.Normal] :
    Nat.card N ≠ 2 := by
  intro h
  obtain ⟨x,hx,hunique⟩ := (Nat.card_eq_two_iff' (1 : N)).mp h
  have hc : x.val ∈ Subgroup.center A := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    let c := MulAut.conjNormal (H := N) g
    have hne : c x ≠ 1 := fun he => hx (c.injective (he.trans (map_one c).symm))
    have he := congrArg Subtype.val (hunique (c x) hne)
    change g*x.val*g⁻¹ = x.val at he
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (·*g) he
  rw [alternatingGroup.center_eq_bot (by simp)] at hc
  exact hx (Subtype.ext (Subgroup.mem_bot.mp hc))

private theorem alternatingFour_klein_le_of_normal_ne_bot
    (N : Subgroup A) [N.Normal] (hN : N ≠ ⊥) : V ≤ N := by
  have hmeet : N ⊓ V ≠ ⊥ := by
    intro h
    have hcomm : ⁅N,V⁆ = ⊥ := by
      rw [eq_bot_iff,← h]
      exact Subgroup.commutator_le_inf (H₁ := N) (H₂ := V)
    have hle := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm).trans
      centralizer_alternatingFour_klein_le
    exact hN ((inf_eq_left.mpr hle).symm.trans h)
  have hle : N ⊓ V ≤ V := inf_le_right
  have hd : Nat.card (N ⊓ V : Subgroup A) ∣ 4 := by
    simpa only [card_alternatingFour_klein] using Subgroup.card_dvd_of_le hle
  have hlo := (N ⊓ V).one_lt_card_iff_ne_bot.mpr hmeet
  have hhi := Nat.le_of_dvd (by decide) hd
  have hne := alternatingFour_normal_card_ne_two (N ⊓ V)
  have hcard : Nat.card (N ⊓ V : Subgroup A) = 4 := by
    interval_cases h : Nat.card (N ⊓ V : Subgroup A) <;> omega
  have he := Subgroup.eq_of_le_of_card_ge hle (by rw [card_alternatingFour_klein,hcard])
  exact he ▸ (show N ⊓ V ≤ N from inf_le_left)

private theorem alternatingFour_klein_le_commutator :
    V ≤ ⁅(⊤ : Subgroup A),V⁆ := by
  apply alternatingFour_klein_le_of_normal_ne_bot
  intro h
  have hv : (⊤ : Subgroup A) ≤ V := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp h).trans
    centralizer_alternatingFour_klein_le
  have hi := index_alternatingFour_klein
  rw [top_unique hv,Subgroup.index_top] at hi
  omega

/-- The ternary quotient of the natural alternating group has an absorbed
kernel contained in every nontrivial normal subgroup. -/
theorem alternating_four_ternary_quotient :
    ∃ π : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3), Function.Surjective π ∧
      (∀ N : Subgroup (alternatingGroup (Fin 4)), N.Normal → N ≠ ⊥ → π.ker ≤ N) ∧
      π.ker ≤ ⁅(⊤ : Subgroup (alternatingGroup (Fin 4))),π.ker⁆ := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : (A ⧸ V) ≃* Multiplicative (ZMod 3) :=
    mulEquivOfPrimeCardEq (V.index_eq_card.symm.trans index_alternatingFour_klein)
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3))
  let π := e.toMonoidHom.comp (QuotientGroup.mk' V)
  have hker : π.ker = V := by
    ext g
    rw [MonoidHom.mem_ker]
    change e (QuotientGroup.mk' V g) = 1 ↔ g ∈ V
    rw [e.map_eq_one_iff,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  refine ⟨π,e.surjective.comp (QuotientGroup.mk'_surjective V),?_⟩
  rw [hker]
  refine ⟨fun N hN hne => ?_,alternatingFour_klein_le_commutator⟩
  let : N.Normal := hN
  exact alternatingFour_klein_le_of_normal_ne_bot N hne

/-- info: 'Erdos1162.alternating_four_ternary_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alternating_four_ternary_quotient

end Erdos1162

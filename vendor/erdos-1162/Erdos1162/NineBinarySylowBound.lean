module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
# Binary subgroups of A₉ without double transpositions

`binary_subgroup_card_le_eight_of_no_support_four` shows that a 2-subgroup of `A₉` with no
involution of support four has order at most `8`, since it fixes one point and acts freely on the
others. `nine_group_card_dvd_eight_mul_three_pow_of_no_support_four` deduces that a subgroup of `A₉`
of order `2^a·3^b` with the same property has order dividing `8·3^b`.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem even_nine_involution_support
    (a : Perm (Fin 9)) (ha : a ^ 2 = 1) (hne : a ≠ 1)
    (hsgn : Perm.sign a = 1) (hfour : a.support.card ≠ 4) :
    a.support.card = 8 := by
  have hpos : 0 < a.support.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (fun h => hne (Perm.support_eq_empty_iff.mp h)))
  have hcard := a.support.card_le_univ
  rw [Fintype.card_fin] at hcard
  rw [Perm.sign_of_pow_two_eq_one ha,Perm.card_fixedPoints,Perm.sum_cycleType,
    Fintype.card_fin,Nat.sub_sub_self hcard] at hsgn
  have he := (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp hsgn
  obtain ⟨k,hk⟩ := he
  obtain ⟨m,hm⟩ := Perm.two_dvd_card_support ha
  omega

private theorem even_nine_involution_fixed_unique
    (a : Perm (Fin 9)) (ha : a ^ 2 = 1) (hne : a ≠ 1)
    (hsgn : Perm.sign a = 1) (hfour : a.support.card ≠ 4)
    {x y : Fin 9} (hx : a x = x) (hy : a y = y) : x = y := by
  classical
  have hcard := even_nine_involution_support a ha hne hsgn hfour
  have hc : (a.supportᶜ : Finset (Fin 9)).card = 1 := by
    rw [Finset.card_compl,hcard,Fintype.card_fin]
  have hx' : x ∈ (a.supportᶜ : Finset (Fin 9)) :=
    Finset.mem_compl.mpr (fun h => Perm.mem_support.mp h hx)
  have hy' : y ∈ (a.supportᶜ : Finset (Fin 9)) :=
    Finset.mem_compl.mpr (fun h => Perm.mem_support.mp h hy)
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc
  rw [hz,Finset.mem_singleton] at hx' hy'
  exact hx'.trans hy'.symm

/-- An even binary action on nine points without a double transposition
fixes one point and acts freely on its other points. -/
theorem binary_subgroup_card_le_eight_of_no_support_four
    (B : Subgroup (Perm (Fin 9))) (hB : IsPGroup 2 B)
    (hsgn : B ≤ alternatingGroup (Fin 9))
    (hfour : ∀ g ∈ B, g ^ 2 = 1 → g.support.card ≠ 4) : Nat.card B ≤ 8 := by
  classical
  obtain ⟨x,hx⟩ := hB.nonempty_fixed_point_of_prime_not_dvd_card (Fin 9)
    (by rw [Nat.card_fin]; decide)
  obtain ⟨y,hy⟩ := exists_ne x
  have hone (g : B) (hg : g.val y = y) : g = 1 := by
    by_contra hne
    obtain ⟨k,hk⟩ := hB.exists_orderOf_eq_pow g
    have hkpos : 0 < k := by
      by_contra! hh
      exact hne (orderOf_eq_one_iff.mp (by rwa [Nat.eq_zero_of_le_zero hh,pow_zero] at hk))
    let h := g^(2^(k-1))
    have horder : orderOf h = 2 := by
      change orderOf (g^(2^(k-1))) = 2
      have he : 2^k = 2^(k-1)*2 := by
        rw [← pow_succ,Nat.sub_add_cancel hkpos]
      rw [orderOf_pow_of_dvd (by positivity) (by rw [hk,he]; exact dvd_mul_right _ _),
        hk,he,Nat.mul_div_cancel_left]
      positivity
    have horder' : orderOf h.val = 2 := (Subgroup.orderOf_coe h).trans horder
    have hne' : h.val ≠ 1 := fun he => by rw [he,orderOf_one] at horder'; contradiction
    have hs : h.val ^ 2 = 1 := by rw [← horder',pow_orderOf_eq_one]
    have hy' : h.val y = y := by
      change (g^(2^(k-1))) • y = y
      exact mem_stabilizer_iff.mp (Subgroup.pow_mem _ (mem_stabilizer_iff.mpr hg) _)
    have hx' : h.val x = x := mem_fixedPoints.mp hx h
    have hs' := Perm.mem_alternatingGroup.mp (hsgn h.property)
    exact hy (even_nine_involution_fixed_unique h.val hs hne' hs'
      (hfour h.val h.property hs) hy' hx')
  let f (g : B) : {z : Fin 9 // z ∈ ({x} : Set (Fin 9))ᶜ} := ⟨g.val y,by
    intro h
    apply hy
    have hfix : g.val x = x := mem_fixedPoints.mp hx g
    exact g.val.injective ((Set.mem_singleton_iff.mp h).trans hfix.symm)⟩
  have hf : Function.Injective f := by
    intro g h he
    have hh : (h⁻¹*g).val y = y := by
      change h.val⁻¹ (g.val y) = y
      rw [show g.val y = h.val y from congrArg Subtype.val he]
      exact h.val.symm_apply_apply y
    exact (inv_mul_eq_one.mp (hone (h⁻¹*g) hh)).symm
  have hcount := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq,Set.ncard_compl,Set.ncard_singleton,Nat.card_fin] at hcount
  exact hcount

/-- With no prime other than two and three, the binary subgroup bound
limits the group order to a divisor of eight times the ternary factor. -/
theorem nine_group_card_dvd_eight_mul_three_pow_of_no_support_four
    (M : Subgroup (Perm (Fin 9))) (hsgn : M ≤ alternatingGroup (Fin 9))
    (hfour : ∀ g ∈ M, g ^ 2 = 1 → g.support.card ≠ 4)
    {a b : ℕ} (hcard : Nat.card M = 2^a*3^b) :
    Nat.card M ∣ 8*3^b := by
  let P : Sylow 2 M := Classical.choice inferInstance
  let B := (P : Subgroup M).map M.subtype
  have hB : IsPGroup 2 B := P.isPGroup'.map M.subtype
  have hBM : B ≤ M := Subgroup.map_subtype_le _
  have hP : Nat.card P ≤ 8 := by
    have hBcard := binary_subgroup_card_le_eight_of_no_support_four B hB
      (hBM.trans hsgn) (fun g hg => hfour g (hBM hg))
    rwa [Subgroup.card_map_of_injective M.subtype_injective] at hBcard
  have hd : 2^a ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card (hcard.symm ▸ dvd_mul_right _ _)
  have ha : a ≤ 3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_of_dvd Nat.card_pos hd).trans hP)
  rw [hcard]
  exact Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (dvd_refl _)

/-- info: 'Erdos1162.nine_group_card_dvd_eight_mul_three_pow_of_no_support_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_group_card_dvd_eight_mul_three_pow_of_no_support_four

end Erdos1162

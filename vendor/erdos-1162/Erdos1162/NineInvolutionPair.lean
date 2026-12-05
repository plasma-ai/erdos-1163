module

public import Erdos1162.BochertCommutator
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Finite

/-!
# Odd intersections of four-point involutions in degree nine

`no_support_four_involution_pair_odd_intersection` shows that in a subgroup of `S₉` with no
three-cycles and no elements of order five, the supports of two involutions that each move four
points cannot meet in one or three points.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 2048

open Equiv

namespace Erdos1162

private theorem support_four_involution_even {X : Type*} [Fintype X] [DecidableEq X]
    (g : Perm X) (hg : g ^ 2 = 1) (hs : g.support.card = 4) : Perm.sign g = 1 := by
  rw [Perm.sign_of_pow_two_eq_one hg, g.card_fixedPoints,
    Nat.sub_sub_self g.sum_cycleType_le, g.sum_cycleType, hs]
  decide

private theorem fin_five_even_of_square_ne_one :
    ∀ g : Perm (Fin 5), Perm.sign g = 1 → g ^ 2 ≠ 1 →
      g.support.card = 3 ∨ g ^ 5 = 1 := by
  decide

private theorem inverse_eq_self_of_square_eq_one {G : Type*} [Group G] {g : G}
    (h : g ^ 2 = 1) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)

private theorem exists_extend_domain_eq_of_support_subset {X : Type*} [Fintype X]
    [DecidableEq X] {s : Finset X} {k : ℕ} (e : Fin k ≃ ↥s) {g : Perm X}
    (hg : g.support ⊆ s) : ∃ g₀ : Perm (Fin k), Perm.extendDomainHom e g₀ = g := by
  let ι₀ : Perm ↥s →* Perm X := Perm.ofSubtype
  have h : g ∈ ι₀.range := Perm.mem_range_ofSubtype_iff.mpr (fun _ hx => hg hx)
  obtain ⟨g₁, hg₁⟩ := h
  refine ⟨e.permCongr.symm g₁, (show _ = ι₀ g₁ from ?_).trans hg₁⟩
  change (e.permCongr.symm g₁).extendDomain e = Perm.ofSubtype g₁
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ s
  · rw [Perm.extendDomain_apply_subtype _ _ hx, Perm.ofSubtype_apply_of_mem _ hx]
    exact congrArg (fun f : Perm ↥s => (f ⟨x, hx⟩ : X)) (e.permCongr.apply_symm_apply g₁)
  · rw [Perm.extendDomain_apply_not_subtype _ _ hx, Perm.ofSubtype_apply_of_not_mem _ hx]

/-- In a group with no three-cycles or elements of order five, the supports of
two involutions moving four points cannot have odd intersection size. -/
theorem no_support_four_involution_pair_odd_intersection (M : Subgroup (Perm (Fin 9)))
    (hthree : ∀ g ∈ M, ¬ g.IsThreeCycle) (hfive : ∀ g ∈ M, orderOf g ≠ 5)
    (p q : Perm (Fin 9)) (hp : p ∈ M) (hq : q ∈ M) (hp₂ : p ^ 2 = 1) (hq₂ : q ^ 2 = 1)
    (hp4 : p.support.card = 4) (hq4 : q.support.card = 4) :
    (p.support ∩ q.support).card ≠ 1 ∧ (p.support ∩ q.support).card ≠ 3 := by
  constructor
  · intro hcard
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx' : x ∈ p.support ∩ q.support := by
      rw [hx]
      exact Finset.mem_singleton_self _
    obtain ⟨hxp, hxq⟩ := Finset.mem_inter.mp hx'
    have hqx : q x ∉ p.support := by
      intro hm
      have ht : q x ∈ p.support ∩ q.support :=
        Finset.mem_inter.mpr ⟨hm, Perm.apply_mem_support.mpr hxq⟩
      rw [hx, Finset.mem_singleton] at ht
      exact (Perm.mem_support.mp hxq) ht
    let c := (p * q) * (q * p)⁻¹
    have hcM : c ∈ M := M.mul_mem (M.mul_mem hp hq) (M.inv_mem (M.mul_mem hq hp))
    have hcne : c ≠ 1 := perm_commutator_ne_one_of_maps_support_outside p q hxp hqx
    have hcLe : c.support.card ≤ 3 := by
      simpa only [c, hcard, mul_one] using perm_commutator_support_card_le_three_inter p q
    have hcSign : Perm.sign c = 1 := by
      simp only [c, map_mul, map_inv]
      rw [mul_comm (Perm.sign q) (Perm.sign p), mul_inv_cancel]
    have hc₂ : c.support.card ≠ 2 := by
      intro ht
      have hs := (Perm.card_support_eq_two.mp ht).sign_eq
      rw [hcSign] at hs
      exact (by decide : (1 : ℤˣ) ≠ -1) hs
    have hc₃ : c.support.card = 3 := by
      have := Perm.two_le_card_support_of_ne_one hcne
      omega
    exact hthree c hcM (card_support_eq_three_iff.mp hc₃)
  · intro hcard
    have hd := Finset.card_sdiff_add_card_inter q.support p.support
    rw [Finset.inter_comm q.support p.support, hcard, hq4] at hd
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (show (q.support \ p.support).card = 1 by omega)
    have hx' : x ∈ q.support \ p.support := by
      rw [hx]
      exact Finset.mem_singleton_self _
    obtain ⟨hxq, hxp⟩ := Finset.mem_sdiff.mp hx'
    have hqxp : q x ∈ p.support := by
      by_contra h
      have ht : q x ∈ q.support \ p.support :=
        Finset.mem_sdiff.mpr ⟨Perm.apply_mem_support.mpr hxq, h⟩
      rw [hx, Finset.mem_singleton] at ht
      exact (Perm.mem_support.mp hxq) ht
    have hqxx : q (q x) = x := by
      simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using
        congrArg (fun g : Perm (Fin 9) => g x) hq₂
    have hnonComm : p * q ≠ q * p :=
      perm_mul_ne_mul_of_maps_support_outside p q hqxp (by rwa [hqxx])
    have hsquare : (p * q) ^ 2 ≠ 1 := by
      intro hs
      apply hnonComm
      calc
        p * q = (p * q)⁻¹ := (inverse_eq_self_of_square_eq_one hs).symm
        _ = q * p := by
          rw [mul_inv_rev, inverse_eq_self_of_square_eq_one hp₂,
            inverse_eq_self_of_square_eq_one hq₂]
    let U := p.support ∪ q.support
    have hU : U.card = 5 := by
      have h := Finset.card_union_add_card_inter p.support q.support
      rw [hp4, hq4, hcard] at h
      change (p.support ∪ q.support).card = 5
      omega
    let e : Fin 5 ≃ ↥U := (Finset.equivFinOfCardEq hU).symm
    let ι : Perm (Fin 5) →* Perm (Fin 9) := Perm.extendDomainHom e
    obtain ⟨P, hP⟩ := exists_extend_domain_eq_of_support_subset e
      (g := p) (fun _ hx => Finset.mem_union_left _ hx)
    obtain ⟨Q, hQ⟩ := exists_extend_domain_eq_of_support_subset e
      (g := q) (fun _ hx => Finset.mem_union_right _ hx)
    change ι P = p at hP
    change ι Q = q at hQ
    have hι : Function.Injective ι := Perm.extendDomainHom_injective e
    have hP₂ : P ^ 2 = 1 := hι (by rw [map_pow, map_one, hP, hp₂])
    have hQ₂ : Q ^ 2 = 1 := hι (by rw [map_pow, map_one, hQ, hq₂])
    have hcardι (g : Perm (Fin 5)) : (ι g).support.card = g.support.card :=
      Perm.card_support_extend_domain e
    have hP4 : P.support.card = 4 := by rw [← hcardι, hP, hp4]
    have hQ4 : Q.support.card = 4 := by rw [← hcardι, hQ, hq4]
    have hPQ : ι (P * Q) = p * q := by rw [map_mul, hP, hQ]
    have hsq : (P * Q) ^ 2 ≠ 1 := by
      intro he
      apply hsquare
      have hh := congrArg (fun g => ι g) he
      rwa [map_pow, map_one, hPQ] at hh
    have hsign : Perm.sign (P * Q) = 1 := by
      rw [map_mul, support_four_involution_even P hP₂ hP4,
        support_four_involution_even Q hQ₂ hQ4, mul_one]
    rcases fin_five_even_of_square_ne_one (P * Q) hsign hsq with h₃ | h₅
    · apply hthree (p * q) (M.mul_mem hp hq)
      exact card_support_eq_three_iff.mp (by rw [← hPQ, hcardι, h₃])
    · have hpow : (p * q) ^ 5 = 1 := by
        have hh := congrArg (fun g => ι g) h₅
        rwa [map_pow, map_one, hPQ] at hh
      have hne : p * q ≠ 1 := fun h => hsquare (by simp [h])
      let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      exact hfive (p * q) (M.mul_mem hp hq) (orderOf_eq_prime hpow hne)

/--
info: 'Erdos1162.no_support_four_involution_pair_odd_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_support_four_involution_pair_odd_intersection

end Erdos1162

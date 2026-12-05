module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Element orders bounded by minimal motion

For a prime `p` dividing the order `m` of a permutation `g` of a finite set,
`mem_support_pow_div_iff_order_factorization_le_cycle` shows that `g^(m/p)` moves exactly the points
whose cycle lengths have the same `p`-adic valuation as `m`. For a faithful action on a nonempty
finite set `X` and a natural number `a`, `orderOf_le_card_pow_of_motion` bounds every element order
by `|X|^a` if `|X| ≤ a·|{x ∈ X : g • x ≠ x}|` for every nonidentity `g`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators Classical

namespace Erdos1162.OrderFromMotion

private theorem power_fixes_iff_cycle_order_dvd
    {X : Type*} [Fintype X] (g : Perm X)
    [DecidableRel g.SameCycle] (x : X) (k : ℕ) :
    (g^k) x = x ↔ orderOf (g.cycleOf x) ∣ k := by
  rw [← g.cycleOf_pow_apply_self x,orderOf_dvd_iff_pow_eq_one]
  by_cases h : g x = x
  · simp [(Perm.cycleOf_eq_one_iff g).mpr h]
  · have hx : g.cycleOf x x ≠ x := by rwa [Perm.cycleOf_apply_self]
    exact ((Perm.isCycle_cycleOf g h).pow_eq_one_iff' hx).symm

/-- Removing one prime factor from the permutation order moves exactly
the points whose cycles carry the full power of that prime. -/
theorem mem_support_pow_div_iff_order_factorization_le_cycle
    {X : Type*} [Fintype X] [DecidableEq X] (g : Perm X)
    [DecidableRel g.SameCycle] {p : ℕ} (hp : p.Prime) (hdiv : p ∣ orderOf g)
    {x : X} :
    x ∈ (g^(orderOf g/p)).support ↔
      (orderOf g).factorization p ≤ (orderOf (g.cycleOf x)).factorization p := by
  let m := orderOf g
  let c := orderOf (g.cycleOf x)
  have hm : 0 < m := orderOf_pos g
  have hc : c ≠ 0 := (orderOf_pos (g.cycleOf x)).ne'
  have hpdiv : p ∣ m := hdiv
  have hd : m/p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hpdiv) hp.pos).ne'
  have hcd : c ∣ m := (power_fixes_iff_cycle_order_dvd g x m).mp (by
    rw [show g^m = 1 from pow_orderOf_eq_one g]
    rfl)
  have hle := (Nat.factorization_le_iff_dvd hc hm.ne').mpr hcd
  change x ∈ (g^(m/p)).support ↔ m.factorization p ≤ c.factorization p
  rw [Perm.mem_support,ne_eq,power_fixes_iff_cycle_order_dvd]
  change ¬(c ∣ m/p) ↔ m.factorization p ≤ c.factorization p
  rw [← Nat.factorization_le_iff_dvd hc hd,Nat.factorization_div hpdiv,hp.factorization]
  constructor
  · intro h
    by_contra! hlt
    apply h
    intro q
    rw [Finsupp.tsub_apply]
    by_cases hq : q = p
    · subst q
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hq,tsub_zero]
      exact hle q
  · intro h hdvd
    have hw := hdvd p
    rw [Finsupp.tsub_apply,Finsupp.single_eq_same] at hw
    have hp0 := hp.factorization_pos_of_dvd hm.ne' hpdiv
    omega

/-- A linear lower bound on the support of every nonidentity element
bounds element orders. Count each prime exponent in the product of the
cycle lengths, one factor for every point. -/
theorem orderOf_le_card_pow_of_motion {G X : Type*} [Group G] [Finite X] [Nonempty X]
    [MulAction G X] [FaithfulSMul G X] (a : ℕ)
    (hmove : ∀ g : G, g ≠ 1 → Nat.card X ≤ a * Nat.card {x : X // g • x ≠ x})
    (g : G) : orderOf g ≤ (Nat.card X)^a := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let n := Nat.card X
  have hn : 0 < n := Nat.card_pos
  let f := MulAction.toPermHom G X
  let u := f g
  let m := orderOf u
  have hm : 0 < m := orderOf_pos u
  have hmg : m = orderOf g := orderOf_injective f MulAction.toPerm_injective g
  let len (x : X) := orderOf (u.cycleOf x)
  let L := ∏ x : X, len x
  have hlpos (x : X) : 0 < len x := orderOf_pos _
  have hLpos : 0 < L := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun x _ => (hlpos x).ne')
  have hlle (x : X) : len x ≤ n := by
    by_cases hx : u x = x
    · have h := (Perm.cycleOf_eq_one_iff u).mpr hx
      simpa only [len,h,orderOf_one] using (Nat.succ_le_of_lt hn)
    · have h := (Perm.isCycle_cycleOf u hx).orderOf
      rw [show len x = _ from h]
      simpa only [n,Nat.card_eq_fintype_card] using
        (u.cycleOf x).support.card_le_univ
  have hL : L ≤ n^n := by
    calc
      _ ≤ ∏ _ : X, n := Finset.prod_le_prod (fun x _ => hlle x)
      _ = _ := by rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card]
  have hdiv : m^n ∣ L^a := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne') (pow_ne_zero _ hLpos.ne')).mp
    rw [Finsupp.le_def]
    intro p
    rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul]
    by_cases hz : m.factorization p = 0
    · simp [hz]
    have hp : p.Prime := by
      by_contra hp
      exact hz (m.factorization_eq_zero_of_not_prime hp)
    have hdp : p ∣ m :=
      (hp.dvd_iff_one_le_factorization hm.ne').mpr (Nat.pos_of_ne_zero hz)
    have hpow : g^(m/p) ≠ 1 := by
      intro he
      have hd := orderOf_dvd_of_pow_eq_one he
      rw [← hmg] at hd
      have hmp : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hdp) hp.pos
      exact (not_le_of_gt (Nat.div_lt_self hm hp.one_lt)) (Nat.le_of_dvd hmp hd)
    let q := u^(m/p)
    have hset : (q.support : Set X) = {x | g^(m/p) • x ≠ x} := by
      ext x
      change x ∈ q.support ↔ g^(m/p) • x ≠ x
      rw [Perm.mem_support,show q = f (g^(m/p)) by rw [map_pow]]
      rfl
    have hc : Nat.card {x : X // g^(m/p) • x ≠ x} = q.support.card := by
      change Nat.card ↥{x : X | g^(m/p) • x ≠ x} = q.support.card
      rw [← hset,Nat.card_coe_set_eq,Set.ncard_coe_finset]
    have hM : n ≤ a*q.support.card := by
      have h := hmove (g^(m/p)) hpow
      rwa [hc] at h
    have hf : q.support.card * m.factorization p ≤ L.factorization p := by
      calc
        _ = ∑ _ ∈ q.support, m.factorization p := by
          simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
        _ ≤ ∑ x ∈ q.support, (len x).factorization p :=
          Finset.sum_le_sum (fun _ hx =>
            (mem_support_pow_div_iff_order_factorization_le_cycle u hp hdp).mp hx)
        _ ≤ ∑ x : X, (len x).factorization p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := (Nat.factorization_prod_apply (fun x _ => (hlpos x).ne')).symm
    calc
      _ ≤ (a*q.support.card)*m.factorization p := Nat.mul_le_mul_right _ hM
      _ = a*(q.support.card*m.factorization p) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  have hbound : m^n ≤ (n^a)^n := by
    calc
      _ ≤ L^a := Nat.le_of_dvd (Nat.pow_pos hLpos) hdiv
      _ ≤ (n^n)^a := Nat.pow_le_pow_left hL _
      _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm n a]
  rw [← hmg]
  exact (Nat.pow_le_pow_iff_left hn.ne').mp hbound

end Erdos1162.OrderFromMotion

/-- info: 'Erdos1162.OrderFromMotion.orderOf_le_card_pow_of_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.OrderFromMotion.orderOf_le_card_pow_of_motion

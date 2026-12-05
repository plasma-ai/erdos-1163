module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Transfer

/-!
# Sylow subgroups in prime degree

In a finite transitive group acting faithfully on `p` points, every Sylow `p`-subgroup has order `p`
(`prime_degree_sylow_card`). In a perfect finite group, a Sylow subgroup of prime order `p` has
normalizer of order at least `2p` (`prime_sylow_two_mul_le_normalizer`), by transfer.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A Sylow subgroup at the prime degree has exactly that order. -/
theorem prime_degree_sylow_card {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [MulAction G (Fin p)] [FaithfulSMul G (Fin p)]
    [IsPretransitive G (Fin p)] (P : Sylow p G) : Nat.card P = p := by
  have hp : p.Prime := Fact.out
  have hd : Nat.card G ∣ p.factorial := by
    simpa only [Nat.card_perm,Nat.card_fin] using
      Subgroup.card_dvd_of_injective (MulAction.toPermHom G (Fin p)) MulAction.toPerm_injective
  let x : Fin p := ⟨0,hp.pos⟩
  have hdiv : p ∣ Nat.card G := by
    have h := (stabilizer G x).index_dvd_card
    rwa [index_stabilizer_of_transitive,Nat.card_fin] at h
  have hfac : p.factorial.factorization p = 1 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hnot : ¬p ∣ n.factorial := by
      intro h
      have hle := hp.dvd_factorial.mp h
      omega
    have hz : n.factorial.factorization p = 0 := by
      have hone := (hp.dvd_iff_one_le_factorization n.factorial_ne_zero).not.mp hnot
      omega
    calc
      p.factorial.factorization p = (p*n.factorial).factorization p := by
        rw [hn,Nat.factorial_succ]
      _ = 1 := by
        rw [Nat.factorization_mul hp.ne_zero n.factorial_ne_zero,Finsupp.add_apply,
          hp.factorization_self,hz,add_zero]
  have hval : (Nat.card G).factorization p = 1 := by
    have hhi := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' p.factorial_ne_zero).mpr hd p
    have hlo := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hdiv
    omega
  rw [P.card_eq_multiplicity,hval,pow_one]

/-- In a perfect finite group a Sylow subgroup of prime order has a strictly
larger normalizer, by transfer. -/
theorem prime_sylow_two_mul_le_normalizer {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [Group.IsPerfect G] (P : Sylow p G)
    (hP : Nat.card P = p) : 2*p ≤ Nat.card (Subgroup.normalizer (P : Set G)) := by
  let N := Subgroup.normalizer (P : Set G)
  have hPN : (P : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hlt : p < Nat.card N := by
    by_contra! h
    have he : (P : Subgroup G) = N := Subgroup.eq_of_le_of_card_ge hPN (h.trans_eq hP.symm)
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hc : N ≤ Subgroup.centralizer (P : Set G) := by
      rw [← he]
      exact Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
    have hs : Function.Surjective ((MonoidHom.transferSylow P hc).domRestrict (P : Subgroup G)) := by
      exact (MonoidHom.transferSylow_domRestrict_eq_pow P hc).symm ▸
        (P.2.powEquiv' P.not_dvd_index).surjective
    have ht : Function.Surjective (MonoidHom.transferSylow P hc) := by
      intro x
      obtain ⟨y,hy⟩ := hs x
      exact ⟨y.val,hy⟩
    let : Group.IsPerfect P := Group.IsPerfect.ofSurjective ht
    let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp
      (hP.symm ▸ (Fact.out : p.Prime).one_lt)
    exact Group.IsPerfect.not_isMulCommutative P inferInstance
  obtain ⟨k,hk⟩ := hP ▸ Subgroup.card_dvd_of_le hPN
  have hk2 : 2 ≤ k := by
    by_contra! hn
    apply (not_le_of_gt hlt)
    rw [hk]
    simpa using Nat.mul_le_mul_left p (show k ≤ 1 by omega)
  rw [hk,mul_comm 2 p]
  exact Nat.mul_le_mul_left p hk2

/-- info: 'Erdos1162.prime_sylow_two_mul_le_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prime_sylow_two_mul_le_normalizer

end Erdos1162

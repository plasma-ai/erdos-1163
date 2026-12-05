module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Complement
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Two Sylow factors of a biprime permutation group

`exists_sylow_factors_of_card_primeFactors_le_two` shows that a subgroup of `S_n`, `n ≥ 2`, whose
order has at most two distinct prime divisors is contained in the set of products `xy` with `x` and
`y` in two Sylow subgroups of `S_n` for primes at most `n`.
-/

public section

namespace Erdos1162

/-- A subgroup whose order has at most two distinct prime divisors is contained
in the set of products of elements of two ambient Sylow subgroups. -/
theorem exists_sylow_factors_of_card_primeFactors_le_two {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n))) (hn : 2 ≤ n)
    (h : (Nat.card H).primeFactors.card ≤ 2) :
    ∃ (p q : {i : Fin (n + 1) // (i : ℕ).Prime})
      (P : Sylow (p.val : ℕ) (Equiv.Perm (Fin n)))
      (Q : Sylow (q.val : ℕ) (Equiv.Perm (Fin n))),
      ∀ g : H, ∃ x : P, ∃ y : Q, x.val * y.val = g.val := by
  classical
  let primes := (Finset.range (n + 1)).filter Nat.Prime
  have hdiv : Nat.card H ∣ n.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using H.card_subgroup_dvd_card
  have hsub : (Nat.card H).primeFactors ⊆ primes := by
    intro p hp
    obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hp'.dvd_factorial.mp (hd.trans hdiv))), hp'⟩
  have hfactor := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := H)).ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hfactor
  by_cases ht : (Nat.card H).primeFactors.card = 2
  · obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp ht
    rw [he] at hsub
    have hpm := Finset.mem_filter.mp (hsub (Finset.mem_insert_self p {q}))
    have hqm := Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
    let : Fact p.Prime := ⟨hpm.2⟩
    let : Fact q.Prime := ⟨hqm.2⟩
    let P : Sylow p H := Classical.choice inferInstance
    let Q : Sylow q H := Classical.choice inferInstance
    have hcard : Nat.card P * Nat.card Q = Nat.card H := by
      rw [P.card_eq_multiplicity, Q.card_eq_multiplicity]
      rwa [he, Finset.prod_pair hpq] at hfactor
    have hc := Subgroup.isComplement'_of_card_mul_and_disjoint hcard
      (IsPGroup.disjoint_of_ne p q hpq (P : Subgroup H) (Q : Subgroup H) P.isPGroup' Q.isPGroup')
    obtain ⟨P', hP⟩ := (P.isPGroup'.map H.subtype).exists_le_sylow
    obtain ⟨Q', hQ⟩ := (Q.isPGroup'.map H.subtype).exists_le_sylow
    refine ⟨⟨⟨p, Finset.mem_range.mp hpm.1⟩, hpm.2⟩,
      ⟨⟨q, Finset.mem_range.mp hqm.1⟩, hqm.2⟩, P', Q', ?_⟩
    intro g
    obtain ⟨⟨x, y⟩, hxy⟩ := hc.2 g
    exact ⟨⟨x.val.val, hP ⟨x.val, x.property, rfl⟩⟩,
      ⟨y.val.val, hQ ⟨y.val, y.property, rfl⟩⟩, congrArg Subtype.val hxy⟩
  · have hpos : 1 ≤ primes.card := Finset.card_pos.mpr
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
    obtain ⟨s, hs, hsp, hs1⟩ := Finset.exists_subsuperset_card_eq hsub (by omega : _ ≤ 1) hpos
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hs1
    have hpm := Finset.mem_filter.mp (hsp (Finset.mem_singleton_self p))
    have hPgroup : IsPGroup p H := by
      apply IsPGroup.of_card (n := (Nat.card H).factorization p)
      apply hfactor.symm.trans
      apply Finset.prod_eq_single p
      · exact fun q hq hqp => (hqp (Finset.mem_singleton.mp (hs hq))).elim
      · intro hp
        rw [← Nat.support_factorization] at hp
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    obtain ⟨P, hP⟩ := hPgroup.exists_le_sylow
    let i : {i : Fin (n + 1) // (i : ℕ).Prime} :=
      ⟨⟨p, Finset.mem_range.mp hpm.1⟩, hpm.2⟩
    exact ⟨i, i, P, P, fun g => ⟨⟨g.val, hP g.property⟩, 1, mul_one _⟩⟩

end Erdos1162

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Large valuations or large prime powers

For fixed natural numbers `B`, `L` and `M`, `eventually_large_valuation_or_other_prime_power` shows
that all sufficiently large `s` satisfy a dichotomy for every natural number `p ≤ B`. Either
`L ≤ s.factorization p`, where this exponent is zero for nonprime `p`, or `s` has a prime factor
`q ≠ p` with `q^(s.factorization q) ≥ M`.
-/

public section

open Filter
open scoped BigOperators

namespace Erdos1162

/-- At a sufficiently large degree, either the valuation at the bounded
characteristic is large, or a different prime contributes a large power. -/
theorem eventually_large_valuation_or_other_prime_power (B L M : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ p ≤ B,
      L ≤ s.factorization p ∨ ∃ q ∈ s.primeFactors, q ≠ p ∧ M ≤ q^(s.factorization q) := by
  classical
  let K := max 2 (max (B^L) M)
  filter_upwards [eventually_ge_atTop (K^(K+1)+1)] with s hs
  intro p hp
  by_cases hL : L ≤ s.factorization p
  · exact Or.inl hL
  right
  by_contra hM
  have hpow (q : ℕ) (hq : q ∈ s.primeFactors) : q^(s.factorization q) ≤ K := by
    by_cases hqp : q = p
    · subst q
      have hpB : 0 < B := (Nat.prime_of_mem_primeFactors hq).pos.trans_le hp
      exact ((Nat.pow_le_pow_left hp _).trans
        (Nat.pow_le_pow_right hpB (Nat.le_of_lt (Nat.lt_of_not_ge hL)))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · have hsmall : ¬ M ≤ q^(s.factorization q) := fun h => hM ⟨q,hq,hqp,h⟩
      exact (Nat.le_of_lt (Nat.lt_of_not_ge hsmall)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hcard : s.primeFactors.card ≤ K+1 := by
    have hsub : s.primeFactors ⊆ Finset.range (K+1) := by
      intro q hq
      have hne : s.factorization q ≠ 0 := Finsupp.mem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hq)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hne q).trans (hpow q hq)))
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hK : 0 < K := (by decide : 0 < 2).trans_le (le_max_left _ _)
  have hsne : s ≠ 0 := by omega
  have hbound : s ≤ K^(K+1) := calc
    s = ∏ q ∈ s.primeFactors, q^(s.factorization q) :=
      Nat.prod_primeFactors_pow_factorization hsne
    _ ≤ ∏ _q ∈ s.primeFactors, K := Finset.prod_le_prod hpow
    _ = K^s.primeFactors.card := Finset.prod_const K
    _ ≤ K^(K+1) := Nat.pow_le_pow_right hK hcard
  omega

/-- info: 'Erdos1162.eventually_large_valuation_or_other_prime_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_large_valuation_or_other_prime_power

end Erdos1162

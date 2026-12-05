module

public import Erdos1162.PyberDyadicPrimes
public import Erdos1162.PyberOddCycleOrder
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Even permutations of high order

Using forty-eight disjoint odd prime cycles, `high_order_alternating_perm` builds, for `j ≥ 51`, an
even permutation of `2^j` points of order at least `2^(48(j-50))`. With `m = ⌊⌊log₂ n⌋/4⌋`,
`high_order_alternating_perm_scaled` gives an even permutation of `2^m` points of order greater than
`n^10` once `⌊log₂ n⌋ ≥ 1300`, the tenth power used for the permutation-section obstruction, and
`high_order_alternating_perm_scaled_eventually` states this for all large `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162.PyberHighOrder

/-- Forty-eight odd cycles give the required fixed power of the dyadic
degree. -/
theorem high_order_alternating_perm {j : ℕ} (hj : 51 ≤ j) :
    ∃ g : Perm (Fin (2^j)), g ∈ alternatingGroup (Fin (2^j)) ∧ 2^(48*(j-50)) ≤ orderOf g := by
  obtain ⟨p,hi,hp,ho,hl,hs⟩ := pyber_exists_dyadic_primes hj
  obtain ⟨g,hg,hoG⟩ := exists_even_perm_order_eq_prod_of_odd_primes p hi hp ho hs
  refine ⟨g,hg,?_⟩
  rw [hoG]
  calc
    2^(48*(j-50)) = ∏ _ : Fin 48, 2^(j-50) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm]
    _ ≤ _ := Finset.prod_le_prod (fun i _ => hl i)

theorem high_order_alternating_perm_eventually :
    ∀ᶠ j : ℕ in atTop,
      ∃ g : Perm (Fin (2^j)), g ∈ alternatingGroup (Fin (2^j)) ∧ 2^(48*(j-50)) ≤ orderOf g := by
  filter_upwards [eventually_ge_atTop 51] with j hj
  exact high_order_alternating_perm hj

/-- The element on the smaller comparison set beats the ambient tenth
power used for the permutation-section obstruction. -/
theorem high_order_alternating_perm_scaled {n : ℕ} (hn : 1300 ≤ Nat.log 2 n) :
    ∃ g : Perm (Fin (2^(Nat.log 2 n/4))),
      g ∈ alternatingGroup (Fin (2^(Nat.log 2 n/4))) ∧ n^10 < orderOf g := by
  let l := Nat.log 2 n
  let j := l/4
  have hl : 1300 ≤ l := hn
  have hj : 51 ≤ j := by dsimp [j]; omega
  obtain ⟨g,hg,ho⟩ := high_order_alternating_perm hj
  refine ⟨g,hg,?_⟩
  have hn₀ : n ≤ 2^(l+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have h₁ : n^10 ≤ 2^((l+1)*10) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn₀ _
  have h₂ : (l+1)*10 < 48*(j-50) := by dsimp [j]; omega
  exact (h₁.trans_lt (Nat.pow_lt_pow_right (by decide) h₂)).trans_le ho

private theorem eventually_log_ge (L : ℕ) : ∀ᶠ n : ℕ in atTop, L ≤ Nat.log 2 n := by
  filter_upwards [eventually_ge_atTop (2^L : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem high_order_alternating_perm_scaled_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∃ g : Perm (Fin (2^(Nat.log 2 n/4))),
        g ∈ alternatingGroup (Fin (2^(Nat.log 2 n/4))) ∧ n^10 < orderOf g := by
  filter_upwards [eventually_log_ge 1300] with n hn
  exact high_order_alternating_perm_scaled hn

end Erdos1162.PyberHighOrder

/-- info: 'Erdos1162.PyberHighOrder.high_order_alternating_perm_scaled_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.PyberHighOrder.high_order_alternating_perm_scaled_eventually

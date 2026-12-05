module

public import Mathlib.NumberTheory.Bertrand

/-!
# Odd primes in dyadic intervals

`pyber_exists_dyadic_primes` uses Bertrand's postulate to find, for `j ≥ 51`, forty-eight distinct
odd primes, each at least `2^(j-50)`, whose sum is at most `2^j`, leaving room for disjoint cycles
of those lengths.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

/-- Bertrand's postulate supplies 48 distinct odd primes in successive
dyadic intervals, with enough room for disjoint cycles of those lengths. -/
theorem pyber_exists_dyadic_primes {j : ℕ} (hj : 51 ≤ j) :
    ∃ p : Fin 48 → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime) ∧
      (∀ i, Odd (p i)) ∧ (∀ i, 2^(j-50) ≤ p i) ∧ (∑ i,p i) ≤ 2^j := by
  let a := j-50
  have ha : 1 ≤ a := by dsimp [a]; omega
  have h (i : Fin 48) := Nat.exists_prime_lt_and_le_two_mul (2^(a+i.val))
    (Nat.two_pow_pos _).ne'
  choose p hprime hlower hupper using h
  have hupper' (i : Fin 48) : p i ≤ 2^(a+(i.val+1)) := by
    rw [← Nat.add_assoc,pow_succ,Nat.mul_comm]
    exact hupper i
  have hinj : Function.Injective p := by
    apply StrictMono.injective
    intro i k hik
    have hik' : a+(i.val+1) ≤ a+k.val := by
      have : i.val < k.val := hik
      omega
    exact (hupper' i).trans_lt ((Nat.pow_le_pow_right (by decide) hik').trans_lt (hlower k))
  have hodd (i : Fin 48) : Odd (p i) := by
    apply (hprime i).odd_of_ne_two
    have hlarge : 2 ≤ 2^(a+i.val) :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a+i.val by omega))
    exact ne_of_gt (hlarge.trans_lt (hlower i))
  have hlow (i : Fin 48) : 2^(j-50) ≤ p i :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right a i.val)).trans (hlower i).le
  refine ⟨p,hinj,hprime,hodd,hlow,?_⟩
  have hgeom : (∑ i : Fin 48, (2:ℕ)^(i.val+1)) ≤ 2^50 := by decide
  calc
    _ ≤ ∑ i : Fin 48, (2:ℕ)^(a+(i.val+1)) := Finset.sum_le_sum fun i _ => hupper' i
    _ = 2^a * (∑ i : Fin 48, (2:ℕ)^(i.val+1)) := by simp only [pow_add,Finset.mul_sum]
    _ ≤ 2^a * 2^50 := Nat.mul_le_mul_left _ hgeom
    _ = 2^j := by rw [← pow_add]; congr 1; dsimp [a]; omega

end Erdos1162

/-- info: 'Erdos1162.pyber_exists_dyadic_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.pyber_exists_dyadic_primes

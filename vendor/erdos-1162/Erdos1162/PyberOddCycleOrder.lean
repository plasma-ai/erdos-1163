module

public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Even permutations from disjoint odd prime cycles

`exists_even_perm_order_eq_prod_of_odd_primes` shows that `k` distinct odd primes with sum at most
`n` give disjoint cycles forming an even permutation of `n` points whose order is the product of the
primes.
-/

@[expose] public section

set_option autoImplicit false

open Equiv
open scoped BigOperators

namespace Erdos1162.PyberHighOrder

/-- Distinct odd primes specify disjoint odd cycles. The resulting
permutation is even and its order is the product of the cycle lengths. -/
theorem exists_even_perm_order_eq_prod_of_odd_primes {k n : ℕ} (p : Fin k → ℕ)
    (hi : Function.Injective p) (hp : ∀ i, (p i).Prime) (ho : ∀ i, Odd (p i))
    (hs : ∑ i, p i ≤ n) :
    ∃ g : Perm (Fin n), g ∈ alternatingGroup (Fin n) ∧ orderOf g = ∏ i, p i := by
  classical
  let m := (Finset.univ : Finset (Fin k)).val.map p
  have hm₁ : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hs
  have hm₂ (a : ℕ) (ha : a ∈ m) : 2 ≤ a := by
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact (hp i).two_le
  obtain ⟨g,hg⟩ := (Perm.exists_with_cycleType_iff (Fin n)).mpr ⟨hm₁,hm₂⟩
  refine ⟨g,?_,?_⟩
  · rw [Perm.mem_alternatingGroup,Perm.sign_of_cycleType',hg]
    apply Multiset.prod_eq_one
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hq
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    rw [(ho i).neg_one_pow,neg_neg]
  · rw [← Perm.lcm_cycleType,hg]
    change (Finset.univ : Finset (Fin k)).lcm p = _
    apply Finset.lcm_eq_prod
    intro i _ j _ hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hi h))

end Erdos1162.PyberHighOrder

/-- info: 'Erdos1162.PyberHighOrder.exists_even_perm_order_eq_prod_of_odd_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.PyberHighOrder.exists_even_perm_order_eq_prod_of_odd_primes

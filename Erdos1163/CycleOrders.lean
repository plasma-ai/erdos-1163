module

public import Erdos1163.Statement
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Subgroup orders from disjoint prime cycles

If `P` is a finite set of primes whose sum is at most `n`, then `∏ p ∈ P, p` is the order of a
subgroup of `S_n` (`prod_mem_attainableOrders`): disjoint cycles of these prime lengths generate a
cyclic subgroup of that order. These orders feed the lower bound for the number of distinct subgroup
orders.
-/

@[expose] public section

namespace Erdos1163

/-- Disjoint cycles of distinct prime lengths generate a cyclic subgroup
whose order is the product of the lengths. -/
theorem prod_mem_attainableOrders {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hsum : ∑ p ∈ P, p ≤ n) :
    (∏ p ∈ P, p) ∈ attainableOrders n := by
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin n) (m := P.val)).mpr
    ⟨by simpa [Finset.sum_val] using hsum, fun p hp => (hP p hp).two_le⟩
  refine ⟨Subgroup.zpowers σ, ?_⟩
  change Nat.card (Subgroup.zpowers σ) = _
  rw [Nat.card_zpowers, ← Equiv.Perm.lcm_cycleType, hσ]
  have hcop : Set.Pairwise (P : Set ℕ) (Nat.Coprime.onFun id) :=
    fun a ha b hb hab => (Nat.coprime_primes (hP a ha) (hP b hb)).mpr hab
  simpa [Finset.lcm_def] using Finset.lcm_eq_prod hcop

end Erdos1163

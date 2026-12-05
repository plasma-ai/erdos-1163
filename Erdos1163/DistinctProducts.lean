module

public import Erdos1163.CycleOrders
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Set.Card
public import Mathlib.Data.SetLike.Fintype

/-!
# Distinct subgroup orders from sets of primes

If `P` is a set of primes with sum at most `n`, distinct subsets of `P` have distinct products, all
attained as subgroup orders of `S_n`, so `2 ^ |P|` is at most the number of attainable orders
(`two_pow_card_le_attainableOrders`). Taking logarithms gives `|P| log 2 ≤ logCount n`
(`card_mul_log_two_le_logCount`).
-/

@[expose] public section

namespace Erdos1163

/-- Distinct subsets of the primes in the degree budget yield distinct subgroup orders. -/
theorem two_pow_card_le_attainableOrders {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hsum : ∑ p ∈ P, p ≤ n) :
    2 ^ P.card ≤ (attainableOrders n).ncard := by
  classical
  have hfinite : (attainableOrders n).Finite := Set.finite_range _
  have h := Set.ncard_le_ncard_of_injOn (s := (P.powerset : Set (Finset ℕ)))
    (t := attainableOrders n) (fun T => ∏ p ∈ T, p) (by
      intro T hT
      have hsub := Finset.mem_powerset.mp hT
      exact prod_mem_attainableOrders T (fun p hp => hP p (hsub hp))
        ((Finset.sum_le_sum_of_subset hsub).trans hsum)) (by
      intro S hS T hT heq
      have hS' := Nat.primeFactors_prod (fun p hp => hP p (Finset.mem_powerset.mp hS hp))
      have hT' := Nat.primeFactors_prod (fun p hp => hP p (Finset.mem_powerset.mp hT hp))
      exact hS'.symm.trans ((congrArg Nat.primeFactors heq).trans hT')) hfinite
  simpa only [Set.ncard_coe_finset, Finset.card_powerset] using h

/-- Each affordable prime contributes at least log 2 to the logarithmic count. -/
theorem card_mul_log_two_le_logCount {n : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hsum : ∑ p ∈ P, p ≤ n) :
    (P.card : ℝ) * Real.log 2 ≤ logCount n := by
  have h : (2 : ℝ) ^ P.card ≤ ((attainableOrders n).ncard : ℝ) := by
    exact_mod_cast two_pow_card_le_attainableOrders P hP hsum
  simpa only [logCount, Real.log_pow] using Real.log_le_log (pow_pos (by norm_num) _) h

end Erdos1163

module

public import Erdos1163.DistinctOrderUpperExplicit
public import Erdos1163.DistinctOrderUpperUnconditional
public import Erdos1163.FinalAssembly
public import Erdos1163.PalomarOrderModel
public import Erdos1163.PrimeFactors

/-!
# Proof of Erdős Problem 1163: the law of uniform subgroup orders

Comparator selects the seven theorems in this module for comparison with the Mathlib-only
statements in `Challenge.lean`.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace Erdos1163

/-- The parity-dependent order event has probability tending to one. -/
theorem uniform_subgroup_order :
    Tendsto (fun n => fraction n (fun H => goodOrder n (Nat.card H))) atTop (𝓝 1) :=
  uniform_subgroup_order_proved

/-- With probability tending to one, the prime factors are exactly `{2}` in even
degree and `{2, 3}` in odd degree. -/
theorem uniform_subgroup_prime_factors :
    Tendsto (fun n => fraction n (fun H =>
      (Nat.card H).primeFactors = if n % 2 = 0 then {2} else {2, 3})) atTop (𝓝 1) :=
  uniform_subgroup_prime_factors_proved

/-- The normalized exponent of two converges in distribution to the standard normal,
with centering and scaling given by a positive saddle parameter in every degree `n ≥ 2`. -/
theorem uniform_subgroup_exponent_gaussian :
    ∃ r : ℕ → ℝ, (∀ n ≥ 2, 0 < r n) ∧
      (∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96) ∧
      ∀ t : ℝ, Tendsto (fun n => fraction n (fun H =>
        (((Nat.card H).factorization 2 : ℝ) - exponentCenter n (r n)) /
          (r n / Real.sqrt 24) ≤ t))
        atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  uniform_subgroup_exponent_gaussian_proved

/-- The uniform subgroup order law approaches the explicit model in total variation. -/
theorem uniform_subgroup_order_total_variation_model :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ orders : Set ℕ,
      |fraction n (fun H => Nat.card H ∈ orders) - orderModelProbability n orders| < ε := by
  simpa only [orderModelProbability_eq_configuration] using uniform_subgroup_order_total_variation

/-- The explicit lower bound for the number of distinct subgroup orders in large degree. -/
theorem distinct_order_count_lower :
    ∃ N : ℕ, ∀ n ≥ N,
      (Real.log 2)^2 / 4 * Real.sqrt ((n : ℝ) / Real.log n) ≤ logCount n :=
  distinct_order_count_lower_proved

/-- The matching upper bound for the logarithmic count of distinct subgroup orders. -/
theorem distinct_order_count_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) :=
  distinct_order_count_upper_proved

/-- The logarithmic count of distinct subgroup orders is at most
`125 * √(n / log n)` in large degree. -/
theorem distinct_order_count_upper_explicit :
    ∃ N : ℕ, ∀ n ≥ N, logCount n ≤ 125 * Real.sqrt ((n : ℝ) / Real.log n) :=
  distinct_order_count_upper_explicit_proved

end Erdos1163

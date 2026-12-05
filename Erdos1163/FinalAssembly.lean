module

public import Erdos1162.Saddle
public import Erdos1163.DistinctProducts
public import Erdos1163.Exponent
public import Erdos1163.PrimeBudget

/-!
# Assembly of the proofs for Erdős Problem 1163: the law of uniform subgroup orders

The labelled configuration model gives the parity law, which transfers to all
subgroups using the count asymptotic. The parity law and the Gaussian law for
the log order give the limit for the exponent. Disjoint prime cycles give
the lower bound for distinct orders.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace Erdos1163

/-- The parity-dependent order event has probability tending to one. -/
theorem uniform_subgroup_order_proved :
    Tendsto (fun n => fraction n (fun H => goodOrder n (Nat.card H))) atTop (𝓝 1) :=
  uniform_subgroup_order_of_counting_asymptotic Erdos1162.subgroup_count_asymptotic_proved

/-- The normalized exponent of two converges in distribution to the standard normal,
with centering and scaling given by a positive saddle parameter in every degree `n ≥ 2`. -/
theorem uniform_subgroup_exponent_gaussian_proved :
    ∃ r : ℕ → ℝ, (∀ n ≥ 2, 0 < r n) ∧
      (∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96) ∧
      ∀ t : ℝ, Tendsto (fun n => fraction n (fun H =>
        (((Nat.card H).factorization 2 : ℝ) - exponentCenter n (r n)) /
          (r n / Real.sqrt 24) ≤ t))
        atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  obtain ⟨r, hpos, hsaddle⟩ := Erdos1162.exists_saddle_sequence
  exact ⟨r, hpos, hsaddle, uniform_subgroup_exponent_gaussian_of_saddle r hpos hsaddle⟩

/-- The explicit lower bound for the number of distinct subgroup orders in large degree. -/
theorem distinct_order_count_lower_proved :
    ∃ N : ℕ, ∀ n ≥ N,
      (Real.log 2)^2 / 4 * Real.sqrt ((n : ℝ) / Real.log n) ≤ logCount n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 eventually_prime_budget
  refine ⟨max N 2, ?_⟩
  intro n hn
  obtain ⟨P, hP, hsum, hsize⟩ := hN n ((le_max_left N 2).trans hn)
  rw [show (Real.log 2) ^ 2 / 4 = Real.log 2 / 4 * Real.log 2 by ring]
  exact hsize.trans (card_mul_log_two_le_logCount P hP hsum)

end Erdos1163

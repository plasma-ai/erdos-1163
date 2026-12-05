module

public import Erdos1163.Statement
import Erdos1163.DistinctOrderUpperShells
import Erdos1163.FinalAssembly
import Erdos1163.LargePrimeFixedPointInduction

/-!
# Unconditional bounds on the number of distinct subgroup orders

The logarithm of the number of distinct subgroup orders of `S_n` satisfies
`logCount n ≤ C √(n / log n)` for some `C > 0` in large degree
(`distinct_order_count_upper_proved`), by combining the large-prime fixed-point estimate, proved for
some cutoff, with the shell upper bound. Together with the lower bound,
`(log 2) ^ 2 / 4 · √(n / log n) ≤ logCount n` holds as well in large degree
(`distinct_order_count_two_sided_proved`).
-/

@[expose] public section

namespace Erdos1163

/-- The logarithmic count of distinct subgroup orders is at most a constant
times `sqrt (n / log n)` in large degree. -/
theorem distinct_order_count_upper_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) := by
  obtain ⟨R, hR, hfixed⟩ := exists_largePrimeFixedPointBoundAt.{0}
  exact distinct_order_count_upper_of_fixed_points_at (by decide) hR hfixed

/-- The explicit lower bound and matching upper bound hold together in large degree. -/
theorem distinct_order_count_two_sided_proved :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      (Real.log 2) ^ 2 / 4 * Real.sqrt ((n : ℝ) / Real.log n) ≤ logCount n ∧
        logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) := by
  obtain ⟨L, hL⟩ := distinct_order_count_lower_proved
  obtain ⟨C, hC, U, hU⟩ := distinct_order_count_upper_proved
  exact ⟨C, hC, max L U, fun n hn =>
    ⟨hL n ((le_max_left L U).trans hn), hU n ((le_max_right L U).trans hn)⟩⟩

/-- info: 'Erdos1163.distinct_order_count_upper_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_order_count_upper_proved

/-- info: 'Erdos1163.distinct_order_count_two_sided_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms distinct_order_count_two_sided_proved

end Erdos1163

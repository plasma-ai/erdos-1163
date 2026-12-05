module

public import Erdos1162.CountingFormula
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Negligibility from exponential decay against configurations

`subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le` shows that if eventually `count n · 2^n` is
at most the number of labelled configurations `LabelledConfiguration (n/2) (n odd)`, then
`count n / subgroupCountBenchmark n` tends to zero.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- A count bounded by the number of configurations times an exponentially
decaying factor is negligible relative to the exact subgroup benchmark. -/
theorem subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le {count : ℕ → ℕ}
    (h : ∀ᶠ n : ℕ in atTop, count n * 2 ^ n ≤
      Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1)))) :
    Tendsto (fun n => (count n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  have hdec : Tendsto (fun n : ℕ => ((2 : ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  apply squeeze_zero' _ _ hdec
  · filter_upwards with n
    rw [← card_configuration_eq_benchmark]
    positivity
  · filter_upwards [h] with n hn
    rw [← card_configuration_eq_benchmark]
    have hpos : (0 : ℝ) < Nat.card (LabelledConfiguration (n/2) (decide (n%2 = 1))) :=
      by exact_mod_cast Nat.card_pos
    rw [← one_div, div_le_div_iff₀ hpos (by positivity), one_mul]
    exact_mod_cast hn

end Erdos1162

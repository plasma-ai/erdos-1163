module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.ConfigurationLaw
public import Erdos1162.CountingFormula
public import Erdos1162.CountTransfer
public import Erdos1162.NativeSharpCounting
public import Erdos1162.OrderConcentration
import Mathlib.Data.SetLike.Fintype

/-!
# Assembly of Erdős Problem 1162: counts and orders of subgroups of the symmetric group

`NativeSharpCounting` proves the counting asymptotic. The labelled configurations that
project fully onto every block embed into the subgroups of `S_n` with the prescribed orders
(`ConfigurationEmbedding`), so the Gaussian law for configurations (`ConfigurationLaw`)
gives the lower bounds without an upper count, and `CountTransfer` moves the order law and
the concentration at `3/8` to all subgroups once the counting asymptotic holds.
-/

@[expose] public section

open Filter ProbabilityTheory

namespace Erdos1162

/-- The uniform law on subgroups has total mass one. -/
theorem fraction_true (n : ℕ) : fraction n (fun _ => True) = 1 := by
  simp [fraction]

/-- The Gaussian order law for a uniform subgroup in the canonical family. -/
theorem canonical_subgroup_order_gaussian (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => uniformFraction (fun H : Set.range (configurationEmbedding n) =>
      (Real.logb 2 (Nat.card H.val) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  canonical_subgroup_order_event_limit
    (fun n m => (Real.logb 2 m - center n (r n)) / (r n / Real.sqrt 24) ≤ t)
    (configuration_order_gaussian _ r hpos hsaddle t)

/-- Without an upper count hypothesis, the number of subgroups at or below a normalized
order threshold is eventually at least the Gaussian probability, less any fixed
`δ > 0`, times the leading term. -/
theorem subgroup_order_count_lower_proved (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (((gaussianReal 0 1) (Set.Iic t)).toReal - δ) * subgroupCountBenchmark n ≤
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t} : ℝ) := by
  let E (n m : ℕ) := (Real.logb 2 m - center n (r n)) / (r n / Real.sqrt 24) ≤ t
  have h := event_card_lower_of_partial_embedding (fun _ => ConfigurationFull)
    configurationEmbedding
    (fun n x => E n (configurationOrder x)) (fun n H => E n (Nat.card H))
    (fun n x hx => by
      change E n (Nat.card (configurationEmbedding n x))
      rw [card_configurationEmbedding]
      exact hx)
    configurationFull_failure_tendsto_degree (configuration_order_gaussian _ r hpos hsaddle t)
    δ hδ
  simpa only [DegreeConfiguration, card_configuration_eq_benchmark] using h

/-- Without an upper count hypothesis, the number of subgroups is eventually at least
`(1 - δ)` times the leading term, for every `δ > 0`. -/
theorem subgroup_count_benchmark_lower_proved (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * subgroupCountBenchmark n ≤
      (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) := by
  simpa only [DegreeConfiguration, card_configuration_eq_benchmark] using
    subgroup_count_lower δ hδ

/-- An asymptotic upper bound on the total number of subgroups by the leading term. -/
def SubgroupCountUpperBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) ≤
    (1 + δ) * subgroupCountBenchmark n

/-- The canonical lower bound reduces the relative counting asymptotic to its upper half. -/
theorem subgroupCountingAsymptotic_iff_upper :
    SubgroupCountingAsymptotic ↔ SubgroupCountUpperBound := by
  have hpos (n : ℕ) : 0 < subgroupCountBenchmark n := by
    rw [← card_configuration_eq_benchmark]
    exact_mod_cast Nat.card_pos
  constructor
  · intro h δ hδ
    have hu := h.eventually_lt_const (show (1 : ℝ) < 1 + δ by linarith)
    filter_upwards [hu] with n hn
    exact ((div_lt_iff₀ (hpos n)).mp hn).le
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    have hh : 0 < δ / 2 := half_pos hδ
    filter_upwards [subgroup_count_benchmark_lower_proved _ hh, h _ hh] with n hlo hhi
    rw [Real.dist_eq, abs_lt]
    have hl := (le_div_iff₀ (hpos n)).mpr hlo
    have hu := (div_le_iff₀ (hpos n)).mpr hhi
    constructor <;> linarith

/-- If the number of subgroups is asymptotic to the leading term, then for a uniform
subgroup the standardized base-two logarithm of its order converges in distribution to
the standard normal law. -/
theorem subgroup_order_gaussian_of_counting_asymptotic_proved
    (hcount : SubgroupCountingAsymptotic)
    (r : ℕ → ℝ) (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_limit_of_count_ratio (fun _ => ConfigurationFull) (fun _ => configurationOrder)
    configurationEmbedding (fun n x => (card_configurationEmbedding n x).symm)
    configurationFull_failure_tendsto_degree (configuration_count_ratio hcount)
    (fun n m => (Real.logb 2 m - center n (r n)) / (r n / Real.sqrt 24) ≤ t)
    (configuration_order_gaussian _ r hpos hsaddle t)

/-- An upper estimate on counts is the only external input in this form of the order law. -/
theorem subgroup_order_gaussian_of_count_upper (hupper : SubgroupCountUpperBound)
    (r : ℕ → ℝ) (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_of_counting_asymptotic_proved
    (subgroupCountingAsymptotic_iff_upper.mpr hupper) r hpos hsaddle t

/-- The number of subgroups of `Equiv.Perm (Fin n)` divided by Sarid's explicit leading term
tends to one. -/
theorem subgroup_count_asymptotic_proved : SubgroupCountingAsymptotic :=
  native_subgroup_count_asymptotic

/-- For a uniform subgroup of `Equiv.Perm (Fin n)`, the standardized base-two logarithm of
its order converges in distribution to the standard normal law: the cumulative distribution
converges at every real threshold. For `n ≥ 2` the equation in `hsaddle` has exactly one
positive root, so `hpos` and `hsaddle` determine `r n`. -/
theorem subgroup_order_gaussian_proved (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => fraction n (fun H =>
      (Real.logb 2 (Nat.card H) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (nhds (((gaussianReal 0 1) (Set.Iic t)).toReal)) :=
  subgroup_order_gaussian_of_counting_asymptotic_proved subgroup_count_asymptotic_proved
    r hpos hsaddle t

end Erdos1162

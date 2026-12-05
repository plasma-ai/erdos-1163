module

public import Erdos1162.FinalAssembly
public import Erdos1162.OrderCoupling
public import Erdos1163.Statement

/-!
# Total variation limit of the subgroup order law

The order of a uniformly chosen subgroup of `S_n` converges in total variation to the configuration
order of a uniform labelled configuration: for every `ε > 0`, eventually every set of orders has
probabilities under the two laws differing by less than `ε`
(`uniform_subgroup_order_total_variation`). The proof couples the two laws through the configuration
embedding and uses the subgroup count asymptotic.
-/

@[expose] public section

open Erdos1162 Filter
open scoped Topology

namespace Erdos1163

/-- The order distribution of a uniformly chosen subgroup converges in total
variation to the labelled configuration order law. -/
theorem uniform_subgroup_order_total_variation :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ orders : Set ℕ,
      |fraction n (fun H => Nat.card H ∈ orders) -
        uniformFraction (fun x : DegreeConfiguration n => configurationOrder x ∈ orders)| < ε := by
  have hcount := Erdos1162.subgroup_count_asymptotic_proved
  unfold SubgroupCountingAsymptotic at hcount
  have hexcess : Tendsto (fun n => max 0
      ((Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n - 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max
      (hcount.sub (tendsto_const_nhds (x := (1 : ℝ))))
  have herr := configurationFull_failure_tendsto_degree.add hexcess
  rw [zero_add] at herr
  intro ε hε
  filter_upwards [herr.eventually_lt_const hε] with n hn
  intro orders
  rw [abs_sub_comm]
  refine lt_of_le_of_lt ?_ hn
  have hcouple := uniformFraction_coupling_error ConfigurationFull (configurationEmbedding n)
    (fun x => configurationOrder x ∈ orders) (fun H => Nat.card H ∈ orders)
    (fun x => by
      rw [card_configurationEmbedding]
      rfl)
  rwa [card_configuration_eq_benchmark] at hcouple

end Erdos1163

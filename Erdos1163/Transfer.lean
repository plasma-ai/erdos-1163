module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.ConfigurationLaw
public import Erdos1162.CountTransfer
public import Erdos1162.CountingFormula
public import Erdos1162.Statement
public import Erdos1163.Model
public import Erdos1163.Statement

/-!
# Transfer of the parity law to all subgroups

The proposition `UniformSubgroupOrderLaw` says that the order of a uniform subgroup of `S_n`
satisfies `goodOrder` with probability tending to one. Assuming `SubgroupCountingAsymptotic`, the
configuration embedding transfers this law to uniform subgroups
(`uniform_subgroup_order_of_counting_asymptotic`). Assuming `UniformSubgroupOrderLaw`,
`even_order_limit` gives probability tending to one for power-of-two orders along even degrees, and
`odd_order_limit` gives the same limit for three times a power of two along odd degrees.
-/

@[expose] public section

open Erdos1162 Filter
open scoped Topology

namespace Erdos1163

/-- The parity-dependent order event has probability tending to one. -/
def UniformSubgroupOrderLaw : Prop :=
  Tendsto (fun n => fraction n (fun H => goodOrder n (Nat.card H))) atTop (𝓝 1)

/-- The configuration embedding transfers the parity law to all actual
subgroups once the relative subgroup-count asymptotic is known. -/
theorem uniform_subgroup_order_of_counting_asymptotic
    (hcount : SubgroupCountingAsymptotic) : UniformSubgroupOrderLaw :=
  subgroup_order_limit_of_count_ratio (fun _ => ConfigurationFull)
    (fun _ => configurationOrder) configurationEmbedding
    (fun n x => (card_configurationEmbedding n x).symm)
    configurationFull_failure_tendsto_degree (configuration_count_ratio hcount)
    goodOrder configuration_model_good_order_limit

/-- Along even degrees, the parity law selects power-of-two orders. -/
theorem even_order_limit (h : UniformSubgroupOrderLaw) :
    Tendsto (fun R => fraction (2*R) (fun H => ∃ k : ℕ, Nat.card H = 2^k))
      atTop (𝓝 1) := by
  have hlarge : Tendsto (fun R : ℕ => 2*R) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun R hR => by omega
  unfold UniformSubgroupOrderLaw at h
  refine (h.comp hlarge).congr fun R => congrArg (fraction (2*R)) (funext fun _ => propext ?_)
  simp [goodOrder, show (2*R)%2 = 0 by omega]

/-- Along odd degrees, the parity law selects three times a power of two. -/
theorem odd_order_limit (h : UniformSubgroupOrderLaw) :
    Tendsto (fun R => fraction (2*R+1) (fun H => ∃ k : ℕ, Nat.card H = 3 * 2^k))
      atTop (𝓝 1) := by
  have hlarge : Tendsto (fun R : ℕ => 2*R+1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun R hR => by omega
  unfold UniformSubgroupOrderLaw at h
  refine (h.comp hlarge).congr fun R => congrArg (fraction (2*R+1)) (funext fun _ => propext ?_)
  simp [goodOrder]

end Erdos1163

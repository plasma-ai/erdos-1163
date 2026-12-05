module

public import Erdos1162.CanonicalCount
public import Erdos1162.ConfigurationRecovery
public import Erdos1162.ConfigurationValidity
public import Erdos1162.DegreeTransport
public import Erdos1162.SmallBlocks
import Mathlib.Data.SetLike.Fintype

/-!
# Embedding of labelled configurations into subgroups of S_n

`DegreeConfiguration n` is a labelled configuration at rank `n / 2` and the parity of `n`, and
`configurationEmbedding` sends each full configuration to a distinct subgroup of `S_n` with the
model order (`card_configurationEmbedding`). `subgroup_count_lower` gives the unconditional lower
bound `(1 - δ) |DegreeConfiguration n| ≤ |Sub(S_n)|` for every `δ > 0` and all large `n`, and
`canonical_subgroup_order_event_limit` transfers limits of configuration order events to the uniform
law on the realized subgroups.
-/

@[expose] public section

open Filter

namespace Erdos1162

/-- A labelled configuration at the rank and parity of the given degree. -/
abbrev DegreeConfiguration (n : ℕ) := LabelledConfiguration (n / 2) (decide (n % 2 = 1))

/-- Each valid configuration determines a distinct subgroup on the original numbered points. -/
noncomputable def configurationEmbedding (n : ℕ) :
    {x : DegreeConfiguration n // ConfigurationFull x} ↪ Subgroup (Equiv.Perm (Fin n)) :=
  (⟨fun x => realizeProfileConfiguration profileBlock x.val,
    realizeProfileConfiguration_injective_on_full profileBlock⟩ :
      {x : DegreeConfiguration n // ConfigurationFull x} ↪ _).trans
    (subgroupDegreeEquiv (degree_from_rank_parity n)).toEmbedding

/-- The full subspace projects onto every block, so the realized family is nonempty in every degree. -/
theorem canonical_subgroups_nonempty (n : ℕ) : (Set.range (configurationEmbedding n)).Nonempty := by
  obtain ⟨p, l, _⟩ := Classical.choice (inferInstance : Nonempty (DegreeConfiguration n))
  let x : DegreeConfiguration n := ⟨p, l, ⊤⟩
  have hx : ConfigurationFull x := by
    intro i
    change Submodule.map (configurationProjection p i) ⊤ = ⊤
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact configurationProjection_surjective p i
  exact ⟨configurationEmbedding n ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩

/-- Subgroup order after transferring the realization to the original degree. -/
theorem card_configurationEmbedding (n : ℕ) (x : {x : DegreeConfiguration n // ConfigurationFull x}) :
    Nat.card (configurationEmbedding n x) =
      2 ^ (Module.finrank (ZMod 2) x.val.2.2 + x.val.1.val.1.1.1.1 + x.val.1.val.1.2) *
      3 ^ x.val.1.val.2.toNat := by
  change Nat.card (subgroupDegreeEquiv _ _) = _
  rw [card_subgroupDegreeEquiv]
  exact card_realizeProfileConfiguration profileBlock x.val

/-- The configurations give an unconditional asymptotic lower bound on the total subgroup count. -/
theorem subgroup_count_lower (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * Nat.card (DegreeConfiguration n) ≤
      (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) :=
  eventual_card_lower_of_partial_embedding (fun _ => ConfigurationFull) configurationEmbedding
    configurationFull_failure_tendsto_degree δ hδ

/-- The uniform law on the family of realized subgroups inherits limits of configuration order events. -/
theorem canonical_subgroup_order_event_limit (event : ℕ → ℕ → Prop) {L : ℝ}
    (hmodel : Tendsto (fun n => uniformFraction (fun x : DegreeConfiguration n =>
      event n (2 ^ (Module.finrank (ZMod 2) x.2.2 + x.1.val.1.1.1.1 + x.1.val.1.2) *
        3 ^ x.1.val.2.toNat))) atTop (nhds L)) :
    Tendsto (fun n => uniformFraction (fun H : Set.range (configurationEmbedding n) =>
      event n (Nat.card H.val))) atTop (nhds L) :=
  image_event_limit_of_partial_embedding (fun _ => ConfigurationFull) configurationEmbedding
    _ (fun n H => event n (Nat.card H))
    (fun n x => (congrArg (event n) (card_configurationEmbedding n x).symm).to_iff)
    configurationFull_failure_tendsto_degree hmodel

end Erdos1162

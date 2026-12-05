module

public import Erdos1162.RemainderCount
import Mathlib.Data.SetLike.Fintype

/-!
# Subgroups realized by configurations with failed projections

`configurationRealization n x` is the subgroup attached to any layout and subspace, allowing failed
projections, and it agrees with `configurationEmbedding` on full configurations
(`configurationEmbedding_eq_realization`). The extra subgroups have vanishing relative count
(`nonfull_realized_subgroup_ratio_tendsto`), so
`subgroupCountingAsymptotic_iff_outside_realizations` reduces `SubgroupCountingAsymptotic` to the
subgroups outside all realizations and outside any further family of negligible relative count.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- The actual subgroup attached to any layout and subspace, allowing failed projections. -/
noncomputable def configurationRealization (n : ℕ) (x : DegreeConfiguration n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  subgroupDegreeEquiv (degree_from_rank_parity n) (realizeProfileConfiguration profileBlock x)

/-- Every subgroup realized by a full configuration is also realized in the unrestricted family. -/
theorem configurationEmbedding_eq_realization (n : ℕ) (x : {x : DegreeConfiguration n // ConfigurationFull x}) :
    configurationEmbedding n x = configurationRealization n x.val := rfl

/-- Allowing failed projections adds only a vanishing relative number of actual subgroups. -/
theorem nonfull_realized_subgroup_ratio_tendsto :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H ∈ Set.range (configurationRealization n) ∧
      H ∉ Set.range (configurationEmbedding n))) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark]; positivity)
    _ configurationFull_failure_tendsto_degree
  intro n
  classical
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // H ∈ Set.range (configurationRealization n) ∧
    H ∉ Set.range (configurationEmbedding n)}
  let witness (H : A) := Classical.choose H.property.1
  have hw (H : A) : configurationRealization n (witness H) = H.val := Classical.choose_spec H.property.1
  have hf (H : A) : ¬ConfigurationFull (witness H) := fun h =>
    H.property.2 ⟨⟨witness H, h⟩, hw H⟩
  let f (H : A) : {x : DegreeConfiguration n // ¬ConfigurationFull x} := ⟨witness H, hf H⟩
  have hi : Function.Injective f := by
    intro H K h
    apply Subtype.ext
    rw [← hw H, ← hw K]
    exact congrArg (configurationRealization n)
      (congrArg (fun x : {x : DegreeConfiguration n // ¬ConfigurationFull x} => x.val) h)
  rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark, uniformFraction]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective f hi) (by positivity)

/-- To prove the total count, it suffices to control the groups outside all realized layouts
and any further family already known to have negligible relative count. -/
theorem subgroupCountingAsymptotic_iff_outside_realizations
    (P : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0)) :
    SubgroupCountingAsymptotic ↔ Tendsto (fun n => subgroupFamilyRatio n
      (fun H => H ∉ Set.range (configurationRealization n) ∧ ¬P n H)) atTop (𝓝 0) := by
  let F (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := H ∈ Set.range (configurationEmbedding n)
  let R (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := H ∈ Set.range (configurationRealization n)
  have hFR (n H) : F n H → R n H := by
    rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  have heq (n : ℕ) : (fun H => ¬F n H ∧ ¬((R n H ∧ ¬F n H) ∨ P n H)) =
      (fun H => ¬R n H ∧ ¬P n H) := by
    funext H
    exact propext (by specialize hFR n H; tauto)
  have he := subgroupCountingAsymptotic_iff_outside _
    (subgroupFamilyRatio_union_tendsto nonfull_realized_subgroup_ratio_tendsto hP)
  change SubgroupCountingAsymptotic ↔ Tendsto (fun n => subgroupFamilyRatio n
    (fun H => ¬F n H ∧ ¬((R n H ∧ ¬F n H) ∨ P n H))) atTop (𝓝 0) at he
  simpa only [heq] using he

end Erdos1162

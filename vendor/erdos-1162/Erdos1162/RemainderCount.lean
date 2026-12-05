module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.CountingFormula
import Mathlib.Data.SetLike.Fintype

/-!
# Relative counts of subgroup families

`subgroupFamilyRatio n P` is the number of labelled subgroups of `S_n` in the family `P` divided by
`subgroupCountBenchmark n`; it is nonnegative, monotone and additive over splittings, and vanishing
relative counts survive unions and removals. A negligible family has probability tending to zero
under the uniform law on all subgroups (`fraction_tendsto_zero_of_subgroupFamilyRatio`), the
canonical subgroups have relative count tending to one (`canonical_subgroup_ratio_tendsto`), and
`subgroupCountingAsymptotic_iff_outside` reduces `SubgroupCountingAsymptotic` to the subgroups
outside the canonical ones and a negligible family.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- The labelled count of a family of subgroups relative to the leading term. -/
noncomputable def subgroupFamilyRatio (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) : ℝ :=
  Nat.card {H // P H} / subgroupCountBenchmark n

theorem familyRatio_nonneg (n : ℕ) (P : Subgroup (Equiv.Perm (Fin n)) → Prop) :
    0 ≤ subgroupFamilyRatio n P := by
  rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark]
  positivity

theorem familyRatio_mono (n : ℕ) {P Q : Subgroup (Equiv.Perm (Fin n)) → Prop}
    (h : ∀ H, P H → Q H) : subgroupFamilyRatio n P ≤ subgroupFamilyRatio n Q := by
  let f : {H // P H} → {H // Q H} := fun H => ⟨H.val, h H.val H.property⟩
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun H : {H // Q H} => H.val) he)
  rw [subgroupFamilyRatio, subgroupFamilyRatio, ← card_configuration_eq_benchmark]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.card_le_card_of_injective f hi) (by positivity)

theorem familyRatio_split (n : ℕ) (P Q : Subgroup (Equiv.Perm (Fin n)) → Prop) :
    subgroupFamilyRatio n (fun H => P H ∧ Q H) + subgroupFamilyRatio n (fun H => P H ∧ ¬Q H) =
      subgroupFamilyRatio n P := by
  classical
  let e (T : Subgroup (Equiv.Perm (Fin n)) → Prop) : {H // P H ∧ T H} ≃ {H : {H // P H} // T H} :=
    ⟨fun H => ⟨⟨H.val, H.property.1⟩, H.property.2⟩, fun H => ⟨H.val.val, H.val.property, H.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [subgroupFamilyRatio, subgroupFamilyRatio, subgroupFamilyRatio, ← add_div,
    ← Nat.cast_add, Nat.card_congr (e Q), Nat.card_congr (e (fun H => ¬ Q H)), ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl (fun H : {H // P H} => Q H))]

/-- A union of two families with vanishing relative counts also has vanishing relative count. -/
theorem subgroupFamilyRatio_union_tendsto {P Q : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop}
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0))
    (hQ : Tendsto (fun n => subgroupFamilyRatio n (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => P n H ∨ Q n H)) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => familyRatio_nonneg ..) _ (by simpa using hP.add hQ)
  intro n
  rw [← familyRatio_split n (fun H => P n H ∨ Q n H) (P n)]
  exact add_le_add (familyRatio_mono n (fun _ h => h.2))
    (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))

/-- Removing a family of vanishing relative count preserves negligibility in both directions. -/
theorem subgroupFamilyRatio_tendsto_zero_iff_outside
    {P Q : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop}
    (hQ : Tendsto (fun n => subgroupFamilyRatio n (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0) ↔
      Tendsto (fun n => subgroupFamilyRatio n (fun H => P n H ∧ ¬Q n H)) atTop (𝓝 0) := by
  constructor
  · intro hP
    exact squeeze_zero (fun n => familyRatio_nonneg ..)
      (fun n => familyRatio_mono n (fun _ h => h.1)) hP
  · intro hout
    have hin : Tendsto (fun n => subgroupFamilyRatio n (fun H => P n H ∧ Q n H)) atTop (𝓝 0) :=
      squeeze_zero (fun n => familyRatio_nonneg ..) (fun n => familyRatio_mono n (fun _ h => h.2)) hQ
    simpa only [familyRatio_split, add_zero] using hin.add hout

/-- A family negligible relative to the benchmark has probability tending to zero
under the actual uniform law on all subgroups. The canonical lower bound suffices. -/
theorem fraction_tendsto_zero_of_subgroupFamilyRatio
    (P : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0)) :
    Tendsto (fun n => fraction n (P n)) atTop (𝓝 0) := by
  have hdec : Tendsto (fun n => 2 * subgroupFamilyRatio n (P n)) atTop (𝓝 0) := by
    simpa using hP.const_mul 2
  apply squeeze_zero' (Eventually.of_forall fun n => by unfold fraction; positivity) _ hdec
  filter_upwards [subgroup_count_lower (1 / 2) (by norm_num)] with n hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hn
  have hc : (0 : ℝ) < Nat.card (DegreeConfiguration n) := by exact_mod_cast Nat.card_pos
  have ht : (0 : ℝ) < Nat.card (Subgroup (Equiv.Perm (Fin n))) := by exact_mod_cast Nat.card_pos
  rw [fraction, subgroupFamilyRatio, ← card_configuration_eq_benchmark, ← mul_div_assoc,
    div_le_div_iff₀ ht hc]
  have hle : (Nat.card (DegreeConfiguration n) : ℝ) ≤ 2 * Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity :
    (0 : ℝ) ≤ Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P n H})
  nlinarith only [hmul]

/-- The relative count of the canonical subgroups tends to one without any upper estimate. -/
theorem canonical_subgroup_ratio_tendsto :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H ∈ Set.range (configurationEmbedding n)))
      atTop (𝓝 1) := by
  classical
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub configurationFull_failure_tendsto_degree
  rw [sub_zero] at h
  apply h.congr
  intro n
  let P := @ConfigurationFull (n / 2) (decide (n % 2 = 1))
  have hc : (Nat.card {x : DegreeConfiguration n // P x} : ℝ) +
      Nat.card {x : DegreeConfiguration n // ¬P x} = Nat.card (DegreeConfiguration n) := by
    exact_mod_cast (Nat.card_sum (α := {x // P x}) (β := {x // ¬ P x})).symm.trans
      (Nat.card_congr (Equiv.sumCompl P))
  have hpos : (Nat.card (DegreeConfiguration n) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [subgroupFamilyRatio, ← card_configuration_eq_benchmark,
    ← Nat.card_congr (Equiv.ofInjective (configurationEmbedding n) (configurationEmbedding n).injective)]
  change 1 - (Nat.card {x : DegreeConfiguration n // ¬P x} : ℝ) / Nat.card (DegreeConfiguration n) =
    (Nat.card {x : DegreeConfiguration n // P x} : ℝ) / Nat.card (DegreeConfiguration n)
  field_simp
  linarith

/-- The exact residual count after excluding the canonical subgroups and any negligible family. -/
theorem subgroupCountingAsymptotic_iff_outside
    (P : (n : ℕ) → Subgroup (Equiv.Perm (Fin n)) → Prop)
    (hP : Tendsto (fun n => subgroupFamilyRatio n (P n)) atTop (𝓝 0)) :
    SubgroupCountingAsymptotic ↔ Tendsto (fun n => subgroupFamilyRatio n
      (fun H => H ∉ Set.range (configurationEmbedding n) ∧ ¬P n H)) atTop (𝓝 0) := by
  let A (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := H ∈ Set.range (configurationEmbedding n)
  let B (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := ¬A n H ∧ P n H
  let C (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := ¬A n H ∧ ¬P n H
  have hB : Tendsto (fun n => subgroupFamilyRatio n (B n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => familyRatio_nonneg ..) (fun n => familyRatio_mono n (fun _ h => h.2)) hP
  have hAB := canonical_subgroup_ratio_tendsto.add hB
  rw [add_zero] at hAB
  have heq (n : ℕ) : (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n =
      (subgroupFamilyRatio n (A n) + subgroupFamilyRatio n (B n)) + subgroupFamilyRatio n (C n) := by
    have hc : (Nat.card {H // A n H} : ℝ) + Nat.card {H // ¬A n H} =
        Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
      classical
      exact_mod_cast (Nat.card_sum (α := {H // A n H}) (β := {H // ¬A n H})).symm.trans
        (Nat.card_congr (Equiv.sumCompl (A n)))
    rw [add_assoc, familyRatio_split n (fun H => ¬A n H) (P n), subgroupFamilyRatio,
      subgroupFamilyRatio, ← add_div, hc]
  constructor
  · intro h
    have hz := h.sub hAB
    rw [sub_self] at hz
    exact hz.congr fun n => by
      change (Nat.card (Subgroup (Equiv.Perm (Fin n))) : ℝ) / subgroupCountBenchmark n -
        (subgroupFamilyRatio n (A n) + subgroupFamilyRatio n (B n)) = subgroupFamilyRatio n (C n)
      rw [heq n]
      ring
  · intro h
    have hz := hAB.add h
    rw [add_zero] at hz
    exact hz.congr fun n => (heq n).symm

end Erdos1162

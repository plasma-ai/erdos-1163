module

public import Erdos1162.RelativeRecurrence
public import Erdos1162.RemainingCases

/-!
# Weighted recurrence for the remaining subgroups

Let `a m` be the family ratio of all subgroups at degree `m`. Suppose that eventually the family
ratio of the remaining subgroups at degree `n` is at most `scalar n + ∑_{m ≤ n} (kernel n m · a m)`,
with `kernel n m ≥ 0` for all `m ≤ n`. If `scalar n → 0` and `∑_{m ≤ n} kernel n m → 0`, then
`remainingSubgroupsNegligible_of_weighted_recurrence` gives `RemainingSubgroupsNegligible`.
-/

public section

open Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- A relative recurrence for the remaining subgroup family suffices for the full count.
The weight at the current degree is allowed if the entire row sum tends to zero. -/
theorem remainingSubgroupsNegligible_of_weighted_recurrence
    {scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ}
    (hkernel : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (n + 1), 0 ≤ kernel n m)
    (hrec : ∀ᶠ n in atTop,
      subgroupFamilyRatio n (fun H =>
        H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) ≤
        scalar n + ∑ m ∈ Finset.range (n + 1), kernel n m * subgroupFamilyRatio m (fun _ => True))
    (hscalar : Tendsto scalar atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ Finset.range (n + 1), kernel n m) atTop (𝓝 0)) :
    RemainingSubgroupsNegligible := by
  let C (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :=
    H ∈ Set.range (configurationRealization n) ∨ negligibleSubgroupCases n H
  let F (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :=
    H ∈ Set.range (configurationEmbedding n)
  have hFC (n H) : F n H → C n H := by
    rintro ⟨x, rfl⟩
    exact Or.inl ⟨x.val, (configurationEmbedding_eq_realization n x).symm⟩
  have hfull : Tendsto (fun n => subgroupFamilyRatio n (fun H => C n H ∧ F n H)) atTop (𝓝 1) := by
    apply canonical_subgroup_ratio_tendsto.congr
    intro n
    congr 1
    funext H
    exact propext ⟨fun h => ⟨hFC n H h, h⟩, And.right⟩
  have hextra : Tendsto (fun n => subgroupFamilyRatio n (fun H => C n H ∧ ¬F n H)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => familyRatio_nonneg ..) _
      (subgroupFamilyRatio_union_tendsto nonfull_realized_subgroup_ratio_tendsto
        negligibleSubgroupCases_div_benchmark_tendsto)
    exact fun n => familyRatio_mono n fun _ h => h.1.elim (fun hR => Or.inl ⟨hR, h.2⟩) Or.inr
  have hcore : Tendsto (fun n => subgroupFamilyRatio n (C n)) atTop (𝓝 1) := by
    simpa only [familyRatio_split, add_zero] using hfull.add hextra
  have hsplit (n : ℕ) : subgroupFamilyRatio n (fun _ => True) =
      subgroupFamilyRatio n (C n) + subgroupFamilyRatio n (fun H =>
        H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) := by
    simpa only [true_and, C, not_or] using (familyRatio_split n (fun _ => True) (C n)).symm
  exact weighted_remainder_tendsto_zero hsplit (fun n => familyRatio_nonneg ..)
    (fun n => familyRatio_nonneg ..) hcore hkernel hrec hscalar hrow

end Erdos1162

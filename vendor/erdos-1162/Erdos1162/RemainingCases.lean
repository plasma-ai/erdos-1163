module

public import Erdos1162.AbelianSubgroups
public import Erdos1162.BiprimeCounting
public import Erdos1162.LowIndex
public import Erdos1162.PrimeSubgroupExtensions
public import Erdos1162.RealizedRemainder
public import Erdos1162.RegularOddSubgroups

/-!
# Remaining subgroups after the negligible cases

`negligibleSubgroupCases n H` collects low-rank subgroups, extensions of large-prime subgroups,
bounded-rank biprime subgroups, odd-order subgroups with regular orbit images, abelian subgroups and
subgroups of small index; their union has relative count and probability tending to zero
(`negligibleSubgroupCases_div_benchmark_tendsto`, `fraction_negligibleSubgroupCases_tendsto`).
`RemainingSubgroupsNegligible` asks that the subgroups outside all configuration realizations and
these cases have relative count tending to zero, and `subgroupCountingAsymptotic_iff_remaining`
shows that it is equivalent to `SubgroupCountingAsymptotic`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- Families of actual subgroups whose combined relative count tends to zero. -/
def negligibleSubgroupCases (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  Group.rank H ≤ lowRankCutoff n ∨ IsGeneratedOverLargePrime n H ∨ IsBoundedRankBiprime n H ∨
    (Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H) ∨ IsMulCommutative H ∨
    H.index ≤ lowIndexCutoff n

/-- The union is negligible even where the different descriptions overlap. -/
theorem negligibleSubgroupCases_div_benchmark_tendsto :
    Tendsto (fun n => subgroupFamilyRatio n (negligibleSubgroupCases n)) atTop (𝓝 0) :=
  subgroupFamilyRatio_union_tendsto lowRankSubgroupCount_div_benchmark_tendsto <|
    subgroupFamilyRatio_union_tendsto generatedOverLargePrimeCount_div_benchmark_tendsto <|
      subgroupFamilyRatio_union_tendsto boundedRankBiprimeCount_div_benchmark_tendsto <|
        subgroupFamilyRatio_union_tendsto regularOddSubgroupCount_div_benchmark_tendsto <|
          subgroupFamilyRatio_union_tendsto abelianSubgroupCount_div_benchmark_tendsto
            lowIndex_subgroupFamilyRatio_tendsto_zero

/-- These cases also have vanishing probability among all actual subgroups, with no assumption. -/
theorem fraction_negligibleSubgroupCases_tendsto :
    Tendsto (fun n => fraction n (negligibleSubgroupCases n)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _ negligibleSubgroupCases_div_benchmark_tendsto

/-- The unresolved count concerns groups outside all block realizations and all proved small families. -/
def RemainingSubgroupsNegligible : Prop :=
  Tendsto (fun n => subgroupFamilyRatio n (fun H =>
    H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H)) atTop (𝓝 0)

theorem subgroupCountingAsymptotic_iff_remaining :
    SubgroupCountingAsymptotic ↔ RemainingSubgroupsNegligible :=
  subgroupCountingAsymptotic_iff_outside_realizations _ negligibleSubgroupCases_div_benchmark_tendsto

end Erdos1162

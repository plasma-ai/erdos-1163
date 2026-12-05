module

public import Erdos1162.AbelianOrbitCover
public import Erdos1162.OddSubgroupCount
public import Erdos1162.AbelianOrbitBudget
public import Erdos1162.BenchmarkDecay
public import Erdos1162.LowRankUpperBound
import Mathlib.Data.SetLike.Fintype

/-!
# Odd-order subgroups with regular orbit images

For `n > 0`, `regularOddSubgroupCount_le` bounds the number of odd-order subgroups of `S_n` acting
regularly through each orbit image by `n^n (n!)^⌊log₂ n⌋ (⌊n/3⌋+2)·3^⌊(⌊n/3⌋+2)²/4⌋`. This count
includes every abelian odd-order subgroup and, after multiplication by `2^n`, is eventually at most
the number of labelled configurations. Both counts divided by `subgroupCountBenchmark n` tend to
zero.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- Odd-order permutation groups in which each orbit image acts regularly. -/
noncomputable def regularOddSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H}

/-- Odd-order abelian groups on the numbered points, counting every conjugate. -/
noncomputable def abelianOddSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ IsMulCommutative H}

open AbelianOrbit in
theorem regularOddSubgroupCount_le {n : ℕ} (hn : 0 < n) :
    regularOddSubgroupCount n ≤ n^n * n.factorial ^ (Nat.log 2 n) *
      ((n / 3 + 2) * 3 ^ ((n / 3 + 2)^2 / 4)) := by
  apply card_subgroups_of_cover
  rintro H ⟨hodd, hreg⟩
  obtain ⟨f, t, ho, hsize, h⟩ := exists_odd_cover hn H hreg hodd
  exact ⟨f, t, card_subgroups_odd_le (n/3+1) ho hsize, h⟩

/-- The odd regular-orbit family has exponentially small relative mass. -/
theorem regularOddSubgroupCount_mul_pow_le :
    ∀ᶠ n : ℕ in atTop, regularOddSubgroupCount n * 2^n ≤
      Nat.card (LabelledConfiguration (n/2) (decide (n%2 = 1))) := by
  filter_upwards [eventually_ge_atTop 1, eventually_abelianThree_orbit_budget] with n hn hb
  exact ((Nat.mul_le_mul_right _ (regularOddSubgroupCount_le hn)).trans hb).trans (by
    simpa only [Nat.div_div_eq_div_mul] using pow_le_configuration_card (n/2) (decide (n%2 = 1)))

theorem abelianOddSubgroupCount_le_regularOdd (n : ℕ) :
    abelianOddSubgroupCount n ≤ regularOddSubgroupCount n := by
  let f (x : {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ IsMulCommutative H}) :
      {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H} := by
    let := x.property.2
    exact ⟨x.val, x.property.1, AbelianOrbit.regularOrbitImages_of_commutative x.val⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun y : {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H} => y.val) h))

/-- The regular-orbit contribution relative to the subgroup count benchmark tends to zero. -/
theorem regularOddSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (regularOddSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) :=
  subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le regularOddSubgroupCount_mul_pow_le

/-- All abelian odd-order permutation groups together have zero relative mass in the limit. -/
theorem abelianOddSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (abelianOddSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [regularOddSubgroupCount_mul_pow_le] with n hn
  exact (Nat.mul_le_mul_right _ (abelianOddSubgroupCount_le_regularOdd n)).trans hn

end Erdos1162

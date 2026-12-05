module

public import Erdos1162.Statement
public import Erdos1162.DegreeTransport
public import Erdos1162.LabelledProfiles
public import Erdos1162.ProfileSeries

/-!
# Configuration count and the subgroup benchmark

`card_configuration_eq_benchmark` shows that the number of labelled configurations at rank `n / 2`
and the parity of `n` equals `subgroupCountBenchmark n`. Under `SubgroupCountingAsymptotic`,
`configuration_count_ratio` shows that this number divided by the number of subgroups of `S_n` tends
to one, the direction needed for the injection argument.
-/

@[expose] public section

open Filter PowerSeries

namespace Erdos1162

/-- The leading term counts the finite labelled configurations exactly. -/
theorem card_configuration_eq_benchmark (n : ℕ) :
    (Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) : ℝ) =
      subgroupCountBenchmark n := by
  let R := n / 2
  let ε := decide (n % 2 = 1)
  have hdeg : 2 * R + ε.toNat = n := degree_from_rank_parity n
  have hε : ε.toNat = n % 2 := by dsimp [R] at hdeg; omega
  change (Nat.card (LabelledConfiguration R ε) : ℝ) =
    n.factorial * (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) *
      coeff R ((1 + C (1 / 6 : ℝ) * X) ^ (n % 2) *
        (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 + C (1 / 384 : ℝ) * X ^ 4))
  conv_rhs => rw [← hε, coeff_profile_series]
  change (Nat.card (Σ p : ↥(profileFiber R ε), ProfileLayout ε p.val ×
    Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul]
  simp_rw [card_profileLayout (R := R) (ε := ε) (hp := Subtype.property _), hdeg]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_coe_sort]
  ring

/-- The relative count in the direction required for the injection argument. -/
theorem configuration_count_ratio (hcount : SubgroupCountingAsymptotic) :
    Tendsto (fun n => (Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) : ℝ) /
      Nat.card (Subgroup (Equiv.Perm (Fin n)))) atTop (nhds 1) := by
  have h := hcount.inv₀ (by norm_num)
  simpa only [card_configuration_eq_benchmark, inv_div, inv_one] using h

end Erdos1162

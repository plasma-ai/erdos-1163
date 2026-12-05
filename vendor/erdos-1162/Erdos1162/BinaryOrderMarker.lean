module

public import Erdos1162.ConfigurationLaw
public import Erdos1162.CountingFormula

/-!
# Two-power orders among labelled configurations

A labelled configuration has two-power order exactly when it contains no triple
(`configurationOrder_is_two_power_iff`). In degree `2R+1`, the uniform fraction of such
configurations is the unmarked profile weight divided by the total profile weight at rank `R`
(`configuration_two_power_fraction`). For `B = subgroupCountBenchmark`, this fraction equals
`(2R+1) * B(2R) / B(2R+1)` (`configuration_two_power_fraction_eq_benchmark`).
-/

public section

namespace Erdos1162

/-- In a configuration, the order is a power of two exactly in the sector without a triple. -/
theorem configurationOrder_is_two_power_iff {R : ℕ} {ε : Bool} (x : LabelledConfiguration R ε) :
    (∃ k : ℕ, configurationOrder x = 2^k) ↔ x.1.val.2 = false := by
  simp only [configurationOrder, idealOrder]
  cases hm : x.1.val.2 with
  | false => simp
  | true =>
    simp only [Bool.toNat_true, pow_one, Bool.true_eq_false, iff_false, not_exists]
    intro k hk
    have h : 3 ∣ 2^k := hk ▸ dvd_mul_left _ _
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)

/-- In odd degree the model probability of a two-power order is the ratio of
the unmarked profile weight to the total profile weight at the same rank. -/
theorem configuration_two_power_fraction (R : ℕ) :
    uniformFraction (fun x : LabelledConfiguration R true => ∃ k : ℕ, configurationOrder x = 2^k) =
      (∑ p ∈ profileFiber R false, profileWeight p) / (∑ p ∈ profileFiber R true, profileWeight p) := by
  classical
  simp_rw [configurationOrder_is_two_power_iff]
  let S := Submodule (ZMod 2) (Fin R → ZMod 2)
  have h := labelledConfiguration_probability 1 (by norm_num) true R (fun p (_ : S) => p.2 = false)
  rw [profile_conditional_expectation 1 (by norm_num)] at h
  rw [h]
  congr 1
  have prob (p : OrbitProfile) : uniformFraction (fun _ : S => p.2 = false) =
      if p.2 = false then 1 else 0 := by
    cases p.2 <;> simp [uniformFraction, S]
  simp_rw [prob, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, mem_profileFiber]
  cases p.2 <;> simp [and_comm]

/-- The fixed marker has the same adjusted count as the even-degree benchmark
with the choice of one additional label. -/
theorem configuration_two_power_fraction_eq_benchmark (R : ℕ) :
    uniformFraction (fun x : LabelledConfiguration R true => ∃ k : ℕ, configurationOrder x = 2^k) =
      ((2*R+1:ℕ) : ℝ) * subgroupCountBenchmark (2*R) / subgroupCountBenchmark (2*R+1) := by
  rw [configuration_two_power_fraction, subgroupCountBenchmark, subgroupCountBenchmark]
  have hr : (2*R)/2 = R := by omega
  have hr' : (2*R+1)/2 = R := by omega
  have he : 2*R % 2 = 0 := by omega
  have ho : (2*R+1) % 2 = 1 := by omega
  rw [hr, hr', he, ho, ← Bool.toNat_false, ← Bool.toNat_true, coeff_profile_series, coeff_profile_series]
  simp only [Bool.toNat_true]
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hF : 0 < ((2*R).factorial:ℝ) := by positivity
  have hn : 0 < ((2*R+1:ℕ):ℝ) := by positivity
  have hS : 0 < (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) := by exact_mod_cast Nat.card_pos
  have hW := profileWeight_sum_pos R true
  field_simp

end Erdos1162

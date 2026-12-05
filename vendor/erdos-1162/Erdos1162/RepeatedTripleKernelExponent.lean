module

public import Erdos1162.RepeatedTripleKernelCharge
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Binary exponent for the repeated triple kernel charge

`repeatedTripleKernelCharge_le_exponent` shows that for `2 ≤ t` and `d ≤ t` the repeated triple
kernel charge is at most `2^(c t² + 5t)`, with `c = 2/5` when `5d ≤ 4t` and `c = 2/125` otherwise,
using `3^e ≤ 2^((8/5)e)`.
-/

@[expose] public section

namespace Erdos1162

private theorem ternary_power_le_binary_charge (e : ℕ) :
    (3 : ℝ) ^ e ≤ (2 : ℝ) ^ ((8 / 5 : ℝ) * e) := by
  have hlog : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have hpow : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
    have h := (Real.log_le_log_iff (by positivity) (by positivity)).2 hpow
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hlog]) (Nat.cast_nonneg e)

/-- Both bounds for the repeated triple kernel fit the uniform binary charge. -/
theorem repeatedTripleKernelCharge_le_exponent (t d : ℕ) (ht : 2 ≤ t) (hd : d ≤ t) :
    (repeatedTripleKernelCharge t d : ℝ) ≤
      (2 : ℝ) ^ ((if 5 * d ≤ 4 * t then (2 / 5 : ℝ) else 2 / 125) * (t : ℝ) ^ 2 + 5 * t) := by
  by_cases h : 5 * d ≤ 4 * t
  · simp only [repeatedTripleKernelCharge, ite_eq_left h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    let e := (t + 1) ^ 2 / 4
    have he : (e : ℝ) ≤ ((t : ℝ) + 1) ^ 2 / 4 := by
      calc
        (e : ℝ) ≤ (((t + 1) ^ 2 : ℕ) : ℝ) / 4 := Nat.cast_div_le
        _ = _ := by
          push_cast
          rfl
    have ht₁ : ((t + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast Nat.succ_le_of_lt t.lt_two_pow_self
    calc
      _ ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ ((8 / 5 : ℝ) * e) :=
        mul_le_mul ht₁ (ternary_power_le_binary_charge e) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((t : ℝ) + (8 / 5 : ℝ) * e) := by
        rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [he, show (2 : ℝ) ≤ t by exact_mod_cast ht]
  · simp only [repeatedTripleKernelCharge, ite_eq_right h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    let e := (t - d) ^ 2 / 4 + t
    have he : (e : ℝ) ≤ ((t : ℝ) - d) ^ 2 / 4 + t := by
      have hdiv := Nat.cast_div_le (α := ℝ) (m := (t - d) ^ 2) (n := 4)
      simpa only [e, Nat.cast_pow, Nat.cast_sub hd, Nat.cast_ofNat, Nat.cast_add] using
        add_le_add hdiv (le_refl (t : ℝ))
    have htd : (t : ℝ) - d ≤ (t : ℝ) / 5 := by
      have h' : (4 : ℝ) * t < 5 * d := by exact_mod_cast (show 4 * t < 5 * d by omega)
      linarith only [h']
    have hsq := pow_le_pow_left₀
      (sub_nonneg.mpr (show (d : ℝ) ≤ t by exact_mod_cast hd)) htd 2
    calc
      _ ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ ((8 / 5 : ℝ) * e) :=
        mul_le_mul_of_nonneg_left (ternary_power_le_binary_charge e) (by positivity)
      _ = (2 : ℝ) ^ ((t : ℝ) + (8 / 5 : ℝ) * e) := by
        rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith only [he, hsq, Nat.cast_nonneg (α := ℝ) t]

end Erdos1162

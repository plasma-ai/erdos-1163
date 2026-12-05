module

public import Erdos1162.BenchmarkPointingSquare
import Erdos1162.FixedWidthColdBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform budget for repeated marker rows

For every real `C` and all sufficiently large `n`, let `n = b + 3t` with `t ≥ 2` even and `d ≤ t`.
Require `q ≤ (2/5)t² + Ct` when `5d ≤ 4t` and `q ≤ (2/125)t² + Ct` when `5d > 4t`. Then
`marker_comparison_eventually_le` bounds
`n^(3t) t^t 3^t 2^q · subgroupCountBenchmark (b + 2d) / subgroupCountBenchmark n` by
`2^(-t n / 2400)` uniformly in these parameters.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- The binary logarithm of the placement factor `2 (n + 1)` is eventually at most
`n / 38400`. -/
private theorem eventually_logb_placement_le :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (2 * ((n : ℝ) + 1)) ≤ (n : ℝ) / 38400 := by
  have hsmall : ∀ᶠ y : ℝ in atTop, Real.log y ≤ 1 / 307200 * y := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 307200 by norm_num),
      eventually_ge_atTop 1] with y hy hy1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1), id,
      abs_of_nonneg (by linarith)] at hy
  have hgrow : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [hgrow.eventually hsmall, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hscale : (n : ℝ) / 38400 * (1 / 2) ≤ (n : ℝ) / 38400 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (by positivity)
  rw [Real.logb, div_le_iff₀ (by linarith)]
  linarith

/-- The quadratic part of the marker budget against the pointing gain `k (n - k) / 4`. -/
private theorem marker_square_le_pointing_gain {n t d k : ℕ} (hn : 3 * t ≤ n) (hd : d ≤ t)
    (hk : 2 * k + 2 * d = 3 * t) :
    (if 5 * d ≤ 4 * t then (2 / 5 : ℝ) else 2 / 125) * (t : ℝ) ^ 2 + (t : ℝ) * n / 1200 ≤
      (k : ℝ) * ((n : ℝ) - k) / 4 := by
  have hnR : 3 * (t : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (d : ℝ) ≤ t := by exact_mod_cast hd
  have hkR : 2 * (k : ℝ) + 2 * d = 3 * t := by exact_mod_cast hk
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hslack : 0 ≤ (t : ℝ) * (n - 3 * t) := mul_nonneg ht0 (by linarith)
  split_ifs with hsplit
  · have h54 : 5 * (d : ℝ) ≤ 4 * t := by exact_mod_cast hsplit
    -- `k` is at least `7 t / 10` and at most `n / 2`, where `x (n - x)` increases.
    have hmono : 0 ≤ ((k : ℝ) - 7 * t / 10) * (n - k - 7 * t / 10) := by
      apply mul_nonneg <;> linarith
    nlinarith
  · -- `k` is at least `t / 2` and at most `n / 2`.
    have hmono : 0 ≤ ((k : ℝ) - t / 2) * (n - k - t / 2) := by
      apply mul_nonneg <;> linarith
    nlinarith

/-- Uniform comparison budget for the repeated marker rows: the placement polynomial, the
marker charges and the benchmark ratio for the deleted labels decay like `2 ^ (-(t n) / 2400)`. -/
theorem marker_comparison_eventually_le (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (b t d : ℕ) (q : ℝ), n = b + 3 * t → 2 ≤ t → Even t → d ≤ t →
      q ≤ (if 5 * d ≤ 4 * t then (2 / 5 : ℝ) else 2 / 125) * (t : ℝ) ^ 2 + C * t →
      ((n : ℝ) ^ (3 * t) * (t : ℝ) ^ t * (3 : ℝ) ^ t * (2 : ℝ) ^ q) *
          (subgroupCountBenchmark (b + 2 * d) / subgroupCountBenchmark n) ≤
        (2 : ℝ) ^ (-(t : ℝ) * n / 2400) := by
  filter_upwards [eventually_logb_placement_le, eventually_ge_atTop ⌈4800 * (4 + |C|)⌉₊]
    with n hlog hbig
  intro b t d q hdeg ht hev hd hq
  obtain ⟨r, hr⟩ := hev
  obtain ⟨k, hk⟩ : ∃ k, 2 * k + 2 * d = 3 * t := ⟨3 * r - d, by omega⟩
  set m := b + 2 * d with hm
  set w := 3 * t - 2 * d with hw
  have hmw : m + w = n := by omega
  have hpoint := benchmark_pointing_le_with_half_square m w k (by omega)
  rw [hmw] at hpoint
  -- Drop the descending factorial, which is at least one.
  have hdesc : (1 : ℝ) ≤ (n.descFactorial w : ℝ) := by
    have hne : n.descFactorial w ≠ 0 := fun h => by
      rw [Nat.descFactorial_eq_zero_iff_lt] at h
      omega
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hratio : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      4 * (2 : ℝ) ^ (((k : ℝ) + 1) / 4) * (2 * ((n : ℝ) + 1)) ^ (w + 2) *
        (2 : ℝ) ^ (-((k : ℝ) / 4) * m - (k : ℝ) ^ 2 / 4) := by
    refine le_trans ?_ hpoint
    rw [mul_div_assoc]
    exact le_mul_of_one_le_left
      (div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le) hdesc
  -- Write every factor as a power of two, with exponent `L` for the placement factor.
  set X := 2 * ((n : ℝ) + 1) with hX
  set L := Real.logb 2 X with hL
  have hX0 : 0 < X := by positivity
  have hXL : (2 : ℝ) ^ L = X := Real.rpow_logb (by norm_num) (by norm_num) hX0
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by linarith)
  have hXpow : ∀ j : ℕ, X ^ j = (2 : ℝ) ^ (L * j) := fun j => by
    rw [← hXL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hpowX : ∀ (y : ℝ) (j : ℕ), 0 ≤ y → y ≤ X → y ^ j ≤ (2 : ℝ) ^ (L * j) :=
    fun y j hy hyX => (pow_le_pow_left₀ hy hyX j).trans (hXpow j).le
  have htn : t ≤ n := by omega
  have hnR : (n : ℝ) ≤ X := by linarith
  have htX : (t : ℝ) ≤ X := by
    have : (t : ℝ) ≤ n := by exact_mod_cast htn
    linarith
  have hthree : (3 : ℝ) ^ t ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hfour : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    norm_num
  have hratio' : subgroupCountBenchmark m / subgroupCountBenchmark n ≤
      (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (((k : ℝ) + 1) / 4) * (2 : ℝ) ^ (L * ((w + 2 : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-((k : ℝ) / 4) * m - (k : ℝ) ^ 2 / 4) := by
    rw [← hfour, ← hXpow (w + 2)]
    exact hratio
  have hfront : (n : ℝ) ^ (3 * t) * (t : ℝ) ^ t * (3 : ℝ) ^ t * (2 : ℝ) ^ q ≤
      (2 : ℝ) ^ (L * ((3 * t : ℕ) : ℝ)) * (2 : ℝ) ^ (L * (t : ℝ)) * (2 : ℝ) ^ (2 * (t : ℝ)) *
        (2 : ℝ) ^ q := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul ?_ hthree (by positivity) (by positivity)
    exact mul_le_mul (hpowX _ _ (Nat.cast_nonneg _) hnR) (hpowX _ _ (Nat.cast_nonneg _) htX)
      (by positivity) (Real.rpow_nonneg zero_le_two _)
  refine (mul_le_mul hfront hratio'
    (div_nonneg (subgroupCountBenchmark_pos m).le (subgroupCountBenchmark_pos n).le)
    (by positivity)).trans ?_
  simp only [← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  -- Compare exponents.
  have hwk : w = 2 * k := by omega
  have hwR : (w : ℝ) = 2 * k := by exact_mod_cast hwk
  have hmR : (m : ℝ) = n - 2 * k := by
    have : ((m + w : ℕ) : ℝ) = n := by exact_mod_cast hmw
    push_cast at this
    linarith
  have hmargin := marker_square_le_pointing_gain (n := n) (by omega) hd hk
  have htwo : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hkt : 2 * (k : ℝ) ≤ 3 * t := by
    have : 2 * k ≤ 3 * t := by omega
    exact_mod_cast this
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htL : (t : ℝ) * L ≤ t * ((n : ℝ) / 38400) := mul_le_mul_of_nonneg_left hlog ht0
  have hkL : 2 * (k : ℝ) * L ≤ 3 * t * L := mul_le_mul_of_nonneg_right hkt hL0
  have h2L : 2 * L ≤ t * L := mul_le_mul_of_nonneg_right htwo hL0
  have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht0
  have hbigR : (4 + |C|) * t ≤ t * n / 4800 := by
    have hceil : 4800 * (4 + |C|) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hbig)
    nlinarith
  push_cast
  rw [hwR, hmR]
  linarith

end Erdos1162

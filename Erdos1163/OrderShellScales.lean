module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Dyadic scales for the shell encoding

Every `x ≥ 1` lies in some interval `[2 ^ j, 2 ^ (j + 1))` (`exists_dyadic_cutoff`). There are
constants `A, D > 0` such that in large degree some small-prime cutoff `L ≥ 1` and center `J`
satisfy `(2 ^ L + 1) log (n + 1) ≤ D √(n / log n)`, `n ≤ 2 √(n / log n) 2 ^ J` and
`π(2 ^ (j + 1)) ≤ A √(n / log n) 2 ^ j / 2 ^ J` for all `j ≥ L` (`eventually_order_shell_scales`).
-/

public section

open Real Filter

namespace Erdos1163

theorem exists_dyadic_cutoff {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, (2 : ℝ)^j ≤ x ∧ x < (2 : ℝ)^(j + 1) := by
  let j := Nat.log 2 ⌊x⌋₊
  have hx₀ : 0 ≤ x := by linarith
  have hfloor : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hlo : (2 ^ j : ℕ) ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfloor.ne'
  have hhi : ⌊x⌋₊ + 1 ≤ (2 ^ (j + 1) : ℕ) :=
    Nat.lt_pow_succ_log_self (by decide) ⌊x⌋₊
  refine ⟨j, ?_, ?_⟩
  · exact (show (2 : ℝ)^j ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hlo).trans (Nat.floor_le hx₀)
  · exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hhi)

private theorem eventually_log_le_eighth_power :
    ∀ᶠ x : ℝ in atTop, log x ≤ x ^ (1 / 8 : ℝ) := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 8) (by norm_num)).bound
    (show 0 < (1 : ℝ) by norm_num)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
  have hx₀ : 0 ≤ x := by linarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx₁),
    abs_of_nonneg (rpow_nonneg hx₀ _), one_mul] using hx

/-- For large degree, the small primes have a bounded encoding cost on the
scale `√(n / log n)`. The dyadic prime counts grow at most geometrically
from the shell containing `√(n log n)`. -/
theorem eventually_order_shell_scales :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∃ L J : ℕ,
      1 ≤ L ∧ 0 < sqrt ((n : ℝ) / log n) ∧
      (((2 ^ L + 1 : ℕ) : ℝ) * log ((n + 1 : ℕ) : ℝ) ≤ D * sqrt ((n : ℝ) / log n)) ∧
      (n : ℝ) ≤ 2 * sqrt ((n : ℝ) / log n) * (2 : ℝ)^J ∧
      ∀ j : ℕ, L ≤ j → (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤
        A * sqrt ((n : ℝ) / log n) * (2 : ℝ)^j / (2 : ℝ)^J := by
  let A := 16 * (log 4 + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, 4, hA, by norm_num, ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (show 0 < (1 : ℝ) by norm_num))
  have heighth : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1 / 8 : ℝ) by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hlog_tendsto : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), heighth.eventually_ge_atTop 2,
    heighth.eventually_ge_atTop T, hlog_tendsto.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually eventually_log_le_eighth_power]
    with n hn htwo hTx hlog₁ hlogx
  let x := (n : ℝ) ^ (1 / 8 : ℝ)
  let y := sqrt ((n : ℝ) * log n)
  let b := sqrt ((n : ℝ) / log n)
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : 0 < log (n : ℝ) := by linarith
  have hx₁ : 1 ≤ x := by change 2 ≤ x at htwo; linarith
  have hx₀ : 0 ≤ x := by linarith
  have hy₁ : 1 ≤ y := by
    apply le_sqrt_of_sq_le
    nlinarith [mul_nonneg hn₀ (show 0 ≤ log (n : ℝ) - 1 by linarith)]
  have hb : 0 < b := sqrt_pos.2 (div_pos (by linarith) hlog)
  have hby : b * y = n := by
    dsimp [b, y]
    rw [sqrt_div hn₀, sqrt_mul hn₀]
    field_simp
    nlinarith [sq_sqrt hn₀]
  have hblog : b * log n = y := by
    dsimp [b, y]
    rw [sqrt_div hn₀, sqrt_mul hn₀]
    field_simp
    nlinarith [sq_sqrt hlog.le]
  obtain ⟨L, hLlo, hLhi⟩ := exists_dyadic_cutoff hx₁
  obtain ⟨J, hJlo, hJhi⟩ := exists_dyadic_cutoff hy₁
  have hL : 1 ≤ L := by
    by_contra! h
    have hzero : L = 0 := by omega
    simp [hzero] at hLhi
    exact hLhi.not_ge htwo
  have hlog_succ : log ((n + 1 : ℕ) : ℝ) ≤ 2 * log (n : ℝ) := by
    have hh : (n : ℝ) + 1 ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ) - 2)]
    simpa only [Nat.cast_add, Nat.cast_one, log_pow, Nat.cast_ofNat] using
      (log_le_log (by positivity : 0 < (n : ℝ) + 1) hh)
  have hxpow : x ^ 8 = (n : ℝ) := by
    dsimp [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn₀]
    norm_num
  have hxb : x ^ 2 ≤ b := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ hlog).2
    have hx4 : x ≤ x ^ 4 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hx₁ (by decide : 1 ≤ 4))
    calc
      (x ^ 2) ^ 2 * log n ≤ (x ^ 2) ^ 2 * x ^ 4 :=
        mul_le_mul_of_nonneg_left (hlogx.trans hx4) (by positivity)
      _ = n := by rw [← hxpow]; ring
  refine ⟨L, J, hL, hb, ?_, ?_, ?_⟩
  · calc
      ((2 ^ L + 1 : ℕ) : ℝ) * log ((n + 1 : ℕ) : ℝ) ≤
          (x + 1) * (2 * x) := by
        apply mul_le_mul
        · push_cast
          linarith
        · exact hlog_succ.trans (mul_le_mul_of_nonneg_left hlogx (by norm_num))
        · positivity
        · positivity
      _ ≤ 4 * (x ^ 2) := by nlinarith [mul_nonneg hx₀ (show 0 ≤ x - 1 by linarith)]
      _ ≤ 4 * b := mul_le_mul_of_nonneg_left hxb (by norm_num)
  · calc
      (n : ℝ) = b * y := hby.symm
      _ ≤ b * (2 : ℝ)^(J + 1) := mul_le_mul_of_nonneg_left hJhi.le hb.le
      _ = 2 * b * (2 : ℝ)^J := by rw [pow_succ]; ring
  · intro j hj
    let z := (2 : ℝ)^(j + 1)
    have hxz : x ≤ z := hLhi.le.trans
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hj 1))
    have hz : 0 ≤ z := by positivity
    have hchebyshev : (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤ (log 4 + 1) * z / log z := by
      have hh : T ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
        push_cast
        exact hTx.trans hxz
      have hp := hT ((2 ^ (j + 1) : ℕ) : ℝ) hh
      rw [Nat.floor_natCast] at hp
      simpa only [Nat.cast_pow, Nat.cast_ofNat, z] using hp
    have hlog_z : log (n : ℝ) / 8 ≤ log z := by
      calc
        log (n : ℝ) / 8 = log x := by
          rw [show x = (n : ℝ) ^ (1 / 8 : ℝ) from rfl, log_rpow (by linarith)]
          ring
        _ ≤ log z := log_le_log (by linarith) hxz
    have hratio : 1 / log (n : ℝ) ≤ b / (2 : ℝ)^J := by
      apply (div_le_div_iff₀ hlog (by positivity)).2
      rw [one_mul, hblog]
      exact hJlo
    calc
      (Nat.primeCounting (2 ^ (j + 1)) : ℝ) ≤ (log 4 + 1) * z / log z := hchebyshev
      _ ≤ (log 4 + 1) * z / (log (n : ℝ) / 8) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) hz) (by positivity) hlog_z
      _ = (A * (2 : ℝ)^j) * (1 / log n) := by
        dsimp [A, z]
        rw [pow_succ]
        ring
      _ ≤ (A * (2 : ℝ)^j) * (b / (2 : ℝ)^J) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = A * b * (2 : ℝ)^j / (2 : ℝ)^J := by ring

end Erdos1163

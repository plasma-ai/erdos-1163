module

public import Erdos1162.UniformMarkerBudget
import all Erdos1162.MarkedComparator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison budget for odd marker multiplicity

For all large `n`, `odd_uniform_marker_comparison_budget` applies uniformly to `n = b+3t` with odd
`t ≥ 3` and `1 ≤ d ≤ t`. Multiplying `subgroupCountBenchmark (b+2d) / subgroupCountBenchmark n` by
`n^(3t)·t^t·3^t·2^q` gives at most `24576·2^(-tn/7200)`, where `q = (2/5)t² + 5t` if `5d ≤ 4t` and
`q = (2/125)t² + 5t` otherwise.
-/

public section

open Filter

namespace Erdos1162

/-- At odd marker multiplicity, move one triple and its sign pair to the
exterior comparison and bound the additional predecessor cost. -/
theorem odd_uniform_marker_comparison_budget :
    ∀ᶠ n : ℕ in atTop, ∀ b t d : ℕ, n = b+3*t → 3 ≤ t → Odd t → 1 ≤ d → d ≤ t →
      let q : ℝ := (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) * (t:ℝ)^2 + 5*t
      (((n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q) *
        (subgroupCountBenchmark (b+2*d) / subgroupCountBenchmark n)) ≤
          24576 * (2:ℝ)^(-(t:ℝ)*n/7200) := by
  filter_upwards [marker_comparison_eventually_le 12,
    eventually_shifted_pow_le_mul_two_rpow 1 7 (c := 1/7200) (by norm_num)] with n hEven hdec
  intro b t d hn ht hOdd hd₁ hd
  let p := t-1
  let e := d-1
  let m := b+2*d
  let C : ℝ := ((n+1:ℕ):ℝ)
  let q : ℝ := (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) * (t:ℝ)^2 + 5*t
  let q' : ℝ := q+p
  let V : ℝ := (n:ℝ)^(3*t) * (t:ℝ)^t * (3:ℝ)^t * (2:ℝ)^q
  let W : ℝ := (n:ℝ)^(3*p) * (p:ℝ)^p * (3:ℝ)^p * (2:ℝ)^q'
  change V * (subgroupCountBenchmark m / subgroupCountBenchmark n) ≤ _
  have hp : 2 ≤ p := by dsimp [p]; omega
  have htp : t = p+1 := by dsimp [p]; omega
  have htp' : (t:ℝ) = (p:ℝ)+1 := by exact_mod_cast htp
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hdp : e ≤ p := by dsimp [p, e]; omega
  have hparity : Even p := by
    obtain ⟨j,hj⟩ := hOdd
    exact ⟨j,by dsimp [p]; omega⟩
  have hdeg : n = (b+3)+3*p := by dsimp [p]; omega
  have hm : (b+3)+2*e = m+1 := by dsimp [e, m]; omega
  have hcoeff : (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) ≤
      (if 5*e ≤ 4*p then (2/5 : ℝ) else 2/125) := by
    by_cases h : 5*d ≤ 4*t
    · have h' : 5*e ≤ 4*p := by dsimp [e,p]; omega
      simp only [ite_eq_left h, ite_eq_left h', le_refl]
    · simp only [ite_eq_right h]
      split_ifs <;> norm_num
  have hq₀ : q' ≤ (if 5*d ≤ 4*t then (2/5 : ℝ) else 2/125) * (p:ℝ)^2 + 12*p := by
    dsimp only [q', q]
    rw [htp']
    split_ifs <;> nlinarith only [hp']
  have hq' : q' ≤ (if 5*e ≤ 4*p then (2/5 : ℝ) else 2/125) * (p:ℝ)^2 + 12*p :=
    hq₀.trans (add_le_add
      (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (p:ℝ))) le_rfl)
  have hbudget := hEven (b+3) p e q' hdeg hp hparity hdp hq'
  rw [hm] at hbudget
  have hW : W * (subgroupCountBenchmark (m+1) / subgroupCountBenchmark n) ≤
      (2:ℝ)^(-(p:ℝ)*n/2400) := hbudget
  have hpowT : (t:ℝ)^t ≤ (t:ℝ) * ((p:ℝ)^p * (2:ℝ)^p) := by
    have hbase : (t:ℝ) ≤ (p:ℝ)*2 := by exact_mod_cast (show t ≤ p*2 by omega)
    calc
      _ = (t:ℝ)*(t:ℝ)^p := by
        calc
          _ = (t:ℝ)^(p+1) := congrArg (fun k : ℕ => (t:ℝ)^k) htp
          _ = _ := pow_succ' _ _
      _ ≤ (t:ℝ)*(((p:ℝ)*2)^p) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (by positivity)
      _ = _ := by rw [mul_pow]
  have hpowN : (n:ℝ)^(3*t) = (n:ℝ)^(3*p)*(n:ℝ)^3 := by
    rw [show 3*t = 3*p+3 by omega, pow_add]
  have hpow3 : (3:ℝ)^t = (3:ℝ)^p*3 := by
    calc
      _ = (3:ℝ)^(p+1) := congrArg (fun k : ℕ => (3:ℝ)^k) htp
      _ = _ := pow_succ _ _
  have hV : V ≤ (3*(n:ℝ)^3*t)*W := by
    calc
      _ = ((n:ℝ)^(3*p)*(n:ℝ)^3) * (t:ℝ)^t * ((3:ℝ)^p*3) * (2:ℝ)^q := by
        dsimp only [V]
        rw [hpowN, hpow3]
      _ ≤ ((n:ℝ)^(3*p)*(n:ℝ)^3) * ((t:ℝ)*((p:ℝ)^p*(2:ℝ)^p)) *
          ((3:ℝ)^p*3) * (2:ℝ)^q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowT (by positivity)) (by positivity)) (by positivity)
      _ = _ := by
        dsimp only [W]
        rw [show (2:ℝ)^q' = (2:ℝ)^q*(2:ℝ)^p by
          dsimp only [q']
          rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]]
        ring
  have hmC : (m:ℝ)+2 ≤ C := by
    change (m:ℝ)+2 ≤ ((n+1:ℕ):ℝ)
    exact_mod_cast (show m+2 ≤ n+1 by dsimp [m]; omega)
  have hpred : subgroupCountBenchmark m / subgroupCountBenchmark (m+1) ≤ 64*C^3 := by
    have hexp : (2:ℝ)^(-((m%2:ℕ):ℝ)/4*m) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)) (Nat.cast_nonneg _))
    calc
      _ ≤ 64*((m:ℝ)+2)^3*(2:ℝ)^(-((m%2:ℕ):ℝ)/4*m) :=
        benchmark_predecessor_div_le_parity m
      _ ≤ 64*((m:ℝ)+2)^3 := mul_le_of_le_one_right (by positivity) hexp
      _ ≤ 64*C^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hmC 3) (by norm_num)
  have hratio : subgroupCountBenchmark m / subgroupCountBenchmark n =
      (subgroupCountBenchmark m / subgroupCountBenchmark (m+1)) *
        (subgroupCountBenchmark (m+1) / subgroupCountBenchmark n) := by
    field_simp [(subgroupCountBenchmark_pos (m+1)).ne', (subgroupCountBenchmark_pos n).ne']
  have hpoly : (3*(n:ℝ)^3*t)*(64*C^3) ≤ 192*C^7 := by
    have hnC : (n:ℝ) ≤ C := by
      change (n:ℝ) ≤ ((n+1:ℕ):ℝ)
      exact_mod_cast Nat.le_succ n
    have htC : (t:ℝ) ≤ C :=
      (show (t:ℝ) ≤ n by exact_mod_cast (show t ≤ n by omega)).trans hnC
    calc
      _ ≤ (3*C^3*C)*(64*C^3) := by
        have hpN := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) n) hnC 3
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hpN (by norm_num)) htC
            (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  have hRpos : 0 ≤ subgroupCountBenchmark m / subgroupCountBenchmark (m+1) :=
    div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le
  have hQpos : 0 ≤ subgroupCountBenchmark (m+1) / subgroupCountBenchmark n :=
    div_nonneg (subgroupCountBenchmark_pos _).le (subgroupCountBenchmark_pos _).le
  have hWpos : 0 ≤ W := by dsimp [W]; positivity
  have hsmall : V * (subgroupCountBenchmark m / subgroupCountBenchmark n) ≤
      (192*C^7)*(2:ℝ)^(-(p:ℝ)*n/2400) := by
    rw [hratio]
    calc
      _ ≤ ((3*(n:ℝ)^3*t)*W)*(64*C^3*(subgroupCountBenchmark (m+1) / subgroupCountBenchmark n)) :=
        mul_le_mul hV (mul_le_mul_of_nonneg_right hpred hQpos) (mul_nonneg hRpos hQpos)
          (mul_nonneg (by positivity) hWpos)
      _ = ((3*(n:ℝ)^3*t)*(64*C^3)) *
          (W*(subgroupCountBenchmark (m+1) / subgroupCountBenchmark n)) := by ring
      _ ≤ (192*C^7)*(2:ℝ)^(-(p:ℝ)*n/2400) :=
        mul_le_mul hpoly hW (mul_nonneg hWpos hQpos) (by positivity)
  have hrate : (2:ℝ)^(-(p:ℝ)*n/2400) ≤
      (2:ℝ)^(-(1/7200:ℝ)*n)*(2:ℝ)^(-(t:ℝ)*n/7200) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hp₀ : (t:ℝ)+1 ≤ 3*(p:ℝ) := by linarith only [htp', hp']
    nlinarith only [mul_le_mul_of_nonneg_right hp₀ (Nat.cast_nonneg (α := ℝ) n)]
  have hdec' : C^7*(2:ℝ)^(-(1/7200:ℝ)*n) ≤ 128 := by
    have hE : (2:ℝ)^(-((1/7200:ℝ)/2)*n) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hmul : ((n+1:ℕ):ℝ)^7*(2:ℝ)^(-(1/7200:ℝ)*n) ≤
        ((1+1:ℕ):ℝ)^7*(2:ℝ)^(-((1/7200:ℝ)/2)*n) := by
      have h := mul_le_mul_of_nonneg_right hdec (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(1/7200:ℝ)*n))
      rwa [mul_assoc,← Real.rpow_add (by norm_num),
        show (1/7200:ℝ)*n/2+-(1/7200:ℝ)*n = -((1/7200:ℝ)/2)*n by ring] at h
    calc
      _ ≤ ((1+1:ℕ):ℝ)^7*(2:ℝ)^(-((1/7200:ℝ)/2)*n) := hmul
      _ ≤ 128 := by
        have he := mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ ((1+1:ℕ):ℝ)^7) hE
        norm_num at he ⊢
        exact he
  calc
    _ ≤ (192*C^7)*(2:ℝ)^(-(p:ℝ)*n/2400) := hsmall
    _ ≤ (192*C^7)*((2:ℝ)^(-(1/7200:ℝ)*n)*(2:ℝ)^(-(t:ℝ)*n/7200)) :=
      mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = 192*(C^7*(2:ℝ)^(-(1/7200:ℝ)*n))*(2:ℝ)^(-(t:ℝ)*n/7200) := by ring
    _ ≤ 24576*(2:ℝ)^(-(t:ℝ)*n/7200) := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdec' (by norm_num : (0:ℝ) ≤ 192))
        (by positivity : (0:ℝ) ≤ (2:ℝ)^(-(t:ℝ)*n/7200))
      norm_num at h ⊢
      exact h

end Erdos1162

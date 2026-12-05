module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Numerical budget for large odd affine blocks

For `p ≥ 2`, `prime_character_logb_slope_le` gives `log₂(p)/p ≤ 5/9`, and
`prime_character_power_le_of_logb_slope` converts a slope bound into an exponential estimate. For an
odd prime power `r = p^d ≥ 32`, `large_odd_affine_degree_dimension_budget` gives `9d+9 ≤ r`. If
`w = r·s` with `s ≥ 2`, `large_odd_affine_block_margin` gives
`⌊w/2⌋/4 - (5d/9 + 1/2)s - ⌊(r-1)/2⌋s/8 ≥ 1/8`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

private theorem prime_le_two_power_slope {p : ℕ} (hp : 2 ≤ p) : p^9 ≤ 2^(5*p) := by
  have hsquare (q : ℕ) (hq : 4 ≤ q) : q^2 ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => decide
    | succ q hq ih =>
      calc
        _ ≤ 2*q^2 := by nlinarith
        _ ≤ 2*2^q := Nat.mul_le_mul_left 2 ih
        _ = _ := (pow_succ' 2 q).symm
  by_cases h4 : 4 ≤ p
  · calc
      _ = (p^2)^4*p := by rw [← pow_mul]; ring
      _ ≤ (2^p)^4*2^p := Nat.mul_le_mul (Nat.pow_le_pow_left (hsquare p h4) 4) p.lt_two_pow_self.le
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  · interval_cases p <;> decide

/-- The slope of the prime-character bound is uniformly at most `5/9`. -/
theorem prime_character_logb_slope_le {p : ℕ} (hp : 2 ≤ p) : Real.logb 2 p/p ≤ 5/9 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow : (p:ℝ)^9 ≤ (2:ℝ)^(5*p:ℕ) := by exact_mod_cast prime_le_two_power_slope hp
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < (p:ℝ)^9) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] at h
  apply (div_le_iff₀ hpos).mpr
  push_cast at h
  linarith

/-- Convert the floor-divided prime-character exponent to a real slope. -/
theorem prime_character_power_le_of_logb_slope (p b t : ℕ) (hp : 1 ≤ p)
    (a : ℝ) (ha : 0 ≤ a) (hslope : Real.logb 2 p/p ≤ a) :
    (p:ℝ)^((b/p)*t:ℕ) ≤ (2:ℝ)^((a*t)*b) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hmul : (p:ℝ)*((b/p:ℕ):ℝ) ≤ b := by exact_mod_cast (Nat.mul_div_le b p)
  calc
    _ = ((2:ℝ)^(Real.logb 2 p))^((b/p)*t:ℕ) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hpR]
    _ = (2:ℝ)^(Real.logb 2 p * ((b/p*t:ℕ):ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h := (div_le_iff₀ hpR).mp hslope
      push_cast
      calc
        _ = (Real.logb 2 p * ((b/p:ℕ):ℝ))*t := by ring
        _ ≤ ((a*p)*((b/p:ℕ):ℝ))*t := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = (a*((p:ℝ)*((b/p:ℕ):ℝ)))*t := by ring
        _ ≤ (a*b)*t := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmul ha) (Nat.cast_nonneg _)
        _ = _ := by ring

/-- An odd prime-power degree of at least thirty-two fits the comparison
using the full elementary dimensions in both layers. -/
theorem large_odd_affine_degree_dimension_budget {r p d : ℕ} (hr : 32 ≤ r) (hodd : Odd r)
    (hp : p.Prime) (hd : r = p^d) : 9*d+9 ≤ r := by
  have hdpos : 0 < d := by
    by_contra hn
    rw [show d=0 by omega,pow_zero] at hd
    omega
  have hp2 : p ≠ 2 := by
    intro he
    apply Nat.not_even_iff_odd.mpr hodd
    rw [hd,he]
    exact even_two.pow_of_ne_zero hdpos.ne'
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases h4 : 4 ≤ d
  · have hbound (k : ℕ) (hk : 4 ≤ k) : 9*k+9 ≤ 3^k := by
      induction k,hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ']
        exact (show 9*(k+1)+9 ≤ 3*(9*k+9) by omega).trans (Nat.mul_le_mul_left 3 ih)
    exact (hbound d h4).trans (hd ▸ Nat.pow_le_pow_left hp3 d)
  · by_cases h3 : d = 3
    · subst d
      have hne : p ≠ 3 := by intro he; norm_num [he] at hd; omega
      have hp4 : 4 ≤ p := by omega
      calc
        _ ≤ 4^3 := by decide
        _ ≤ p^3 := Nat.pow_le_pow_left hp4 _
        _ = r := hd.symm
    · omega

/-- The degree reduction to inverse pairs pays for both elementary layers. -/
theorem large_odd_affine_block_margin {w r s d : ℕ} (hr : 9*d+9 ≤ r)
    (hodd : Odd r) (hs : 2 ≤ s) (hw : r*s = w) :
    (1/8:ℝ) ≤ ((w/2:ℕ):ℝ)/4 - (((5/9:ℝ)*d+1/2)*s) -
      ((((r-1)/2)*s:ℕ):ℝ)/8 := by
  have hr' : (9:ℝ)*d+9 ≤ r := by exact_mod_cast hr
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hw' : (r:ℝ)*s = w := by exact_mod_cast hw
  have hv : 2*((r-1)/2) = r-1 := by obtain ⟨m,hm⟩ := hodd; omega
  have hv' : (2:ℝ)*(((r-1)/2:ℕ):ℝ) = (r:ℝ)-1 := by
    have h : (2:ℝ)*(((r-1)/2:ℕ):ℝ) = ((r-1:ℕ):ℝ) := by exact_mod_cast hv
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at h
  have hb : (w:ℝ) ≤ 2*((w/2:ℕ):ℝ)+1 := by exact_mod_cast (show w ≤ 2*(w/2)+1 by omega)
  push_cast
  nlinarith only [hs',hw',hb,mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg s),
    congrArg (fun x : ℝ => x*s) hv',mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (Nat.cast_nonneg s)]

end Erdos1162

/-- info: 'Erdos1162.large_odd_affine_block_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_odd_affine_block_margin

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd forward rows from even predecessors

For `a m ≥ 0` and `D ≥ 0`, suppose `q n ≤ D(n+1)^p e(n-1)` eventually at odd degrees. Suppose also
that for each `k` there is `C ≥ 0` such that `e n ≤ C(1 + ∑_{m ≤ n} a m)/(n+1)^k` eventually at even
degrees. Then `odd_forward_row_of_even_predecessor` gives, for each `k`, a constant `K ≥ 0` such
that `q n ≤ K(1 + ∑_{m < n} a m)/(n+1)^k` eventually at odd degrees.
-/

public section

open Filter
open scoped BigOperators

namespace Erdos1162

/-- An arbitrarily strong polynomial forward bound at even degrees absorbs
the fixed cost of transferring a marked family from the predecessor. -/
theorem odd_forward_row_of_even_predecessor
    (a e q : ℕ → ℝ) (ha : ∀ m, 0 ≤ a m)
    (p : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hcmp : ∀ᶠ n : ℕ in atTop, Odd n →
      q n ≤ D*((n+1:ℕ):ℝ)^p*e (n-1))
    (heven : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      e n ≤ C/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range (n+1), a m)) :
    ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      q n ≤ K/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, a m) := by
  intro k
  obtain ⟨C,hC,h⟩ := heven (p+k)
  let t : ℝ := (2:ℝ)^(p+k)
  refine ⟨D*C*t,by positivity,?_⟩
  filter_upwards [hcmp,(tendsto_sub_atTop_nat 1).eventually h,eventually_ge_atTop 1]
    with n hn hm hn₁ ho
  have hne : n-1+1 = n := by omega
  have hpar : Even (n-1) := by
    obtain ⟨r,hr⟩ := ho
    exact ⟨r,by omega⟩
  specialize hm hpar
  rw [hne] at hm
  let B : ℝ := (n:ℝ)+1
  let S : ℝ := 1+∑ m ∈ Finset.range n, a m
  have hS : 0 ≤ S := add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => ha m)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : B^(p+k) ≤ t*(n:ℝ)^(p+k) := by
    have hb : B ≤ 2*(n:ℝ) := by
      dsimp [B]
      have hnR' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
      linarith
    exact (pow_le_pow_left₀ hB.le hb _).trans_eq (mul_pow ..)
  have hratio : B^p/(n:ℝ)^(p+k) ≤ t/B^k := by
    apply (div_le_div_iff₀ (pow_pos hnR _) (pow_pos hB _)).mpr
    simpa only [← pow_add] using hpow
  have hq := hn ho
  push_cast at hq
  change q n ≤ D*B^p*e (n-1) at hq
  calc
    q n ≤ D*B^p*e (n-1) := hq
    _ ≤ D*B^p*(C/(n:ℝ)^(p+k)*S) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (D*C)*(B^p/(n:ℝ)^(p+k))*S := by ring
    _ ≤ (D*C)*(t/B^k)*S := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) hS
    _ = (D*C*t)/((n+1:ℕ):ℝ)^k * (1+∑ m ∈ Finset.range n, a m) := by
      rw [Nat.cast_add,Nat.cast_one]
      change _ = (D*C*t)/B^k*S
      ring

/-- info: 'Erdos1162.odd_forward_row_of_even_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms odd_forward_row_of_even_predecessor

end Erdos1162

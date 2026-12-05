module

public import Erdos1162.ProfileCountBounds
public import Erdos1162.BenchmarkDecay
public import Erdos1162.LowRankUpperBound
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Factorial reserve of the octet profile

For each fixed natural number `C`, `eventually_octet_profile_factorial_reserve` gives
`2^(Cn)·n^⌊4n/5⌋·⌊n/8⌋! ≤ n!` for all large `n`. `binary_square_le_card_subspaces` gives at least
`2^(⌊n/4⌋²)` subspaces in the binary space of dimension `⌊n/2⌋`.
`subgroupCount_tendsto_of_octet_profile` shows that a count eventually bounded by
`2^(Cn)·n^⌊4n/5⌋·2^(⌊n/4⌋²)` has ratio to `subgroupCountBenchmark n` tending to zero.
-/

public section

open Filter
open scoped Topology

namespace Erdos1162

/-- Even after paying any fixed exponential factor, the labeled layouts in the
octet profile dominate the cost of choosing at most four fifths of the points. -/
theorem eventually_octet_profile_factorial_reserve (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2^(C*n) * n^(4*n/5) * (n/8).factorial ≤ n.factorial := by
  filter_upwards [eventually_ge_atTop (16 * 2^(16*(C+4)) + 40)] with n hn
  let k := n / 8
  let m := 4 * n / 5
  let r := n - k - m
  have hk : 2^(16*(C+4)) ≤ k := by dsimp [k]; omega
  have hnk : n ≤ 16*k := by dsimp [k]; omega
  have hm : m ≤ n := by dsimp [m]; omega
  have hr : n ≤ 16*r := by dsimp [r,k,m]; omega
  have he : C*n + 4*m ≤ 16*(C+4)*r := by
    nlinarith only [Nat.mul_le_mul_left (C+4) hr, hm]
  have hc : 2^(C*n+4*m) ≤ k^r := calc
    _ ≤ 2^(16*(C+4)*r) := Nat.pow_le_pow_right (by decide) he
    _ = _ := pow_mul ..
    _ ≤ _ := Nat.pow_le_pow_left hk _
  have hpow : 2^(C*n) * n^m ≤ k^(n-k) := calc
    _ ≤ 2^(C*n) * (16*k)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnk _)
    _ = 2^(C*n+4*m) * k^m := by
      rw [pow_add (2 : ℕ) (C*n) (4*m), pow_mul (2 : ℕ) 4 m, mul_pow]
      norm_num only [show (2 : ℕ)^4 = 16 by decide]
      ring
    _ ≤ k^r * k^m := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_add]; congr 1; dsimp [r,k,m]; omega
  calc
    _ ≤ k^(n-k) * k.factorial := Nat.mul_le_mul_right k.factorial hpow
    _ ≤ (k+1).ascFactorial (n-k) * k.factorial := Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left (Nat.le_succ k) _).trans (Nat.pow_succ_le_ascFactorial ..))
    _ = _ := by rw [Nat.mul_comm, Nat.factorial_mul_ascFactorial]; congr 1; dsimp [k]; omega


/-- The central binary rank already contributes at least this many subspaces. -/
theorem binary_square_le_card_subspaces (n : ℕ) :
    2^((n/4)^2) ≤ Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2)) := by
  let R := n/2
  have h : n/4 ≤ R := by dsimp [R]; omega
  calc
    _ ≤ 2^((R-n/4)*(n/4)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by dsimp [R]; omega)
    _ ≤ binaryRankCount R (n/4) := pow_le_binaryRankCount R _ h
    _ ≤ _ := Finite.card_subtype_le _

/-- A count on numbered points which uses at most four fifths of the label
choices and the binary subspace term has an exponentially small relative mass. -/
theorem subgroupCount_tendsto_of_octet_profile {count : ℕ → ℕ} (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, count n ≤ 2^(C*n) * n^(4*n/5) * 2^((n/4)^2)) :
    Tendsto (fun n => (count n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [h, eventually_octet_profile_factorial_reserve (C+11), eventually_ge_atTop 6] with n hc hfac hn
  let k := n/8
  let r := n/2%4
  let D := 384^k*k.factorial*2^r*r.factorial
  let V := Nat.card (Submodule (ZMod 2) (Fin (n/2) → ZMod 2))
  have hr : r ≤ 3 := by dsimp [r]; omega
  have hsmall : 2^r*r.factorial ≤ 2^6 :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) (Nat.factorial_le hr)).trans (by decide)
  have hweight : 384^k*(2^r*r.factorial) ≤ 2^(10*n) := calc
    _ ≤ (2^9)^k*2^6 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hsmall
    _ = 2^(9*k+6) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hnum : D * (count n * 2^n) ≤ n.factorial * V := calc
    _ ≤ D * ((2^(C*n) * n^(4*n/5) * 2^((n/4)^2)) * 2^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = ((384^k*(2^r*r.factorial)) * (2^(C*n)*2^n)) * n^(4*n/5) * k.factorial * 2^((n/4)^2) := by dsimp [D]; ring
    _ ≤ (2^(10*n) * (2^(C*n)*2^n)) * n^(4*n/5) * k.factorial * V :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hweight)))
        (binary_square_le_card_subspaces _)
    _ = (2^((C+11)*n)*n^(4*n/5)*k.factorial)*V := by
      rw [← pow_add, ← pow_add]
      congr 4
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hfac
  have hreal : (D : ℝ) * (count n * 2^n : ℕ) ≤ (n.factorial : ℝ) * V := by exact_mod_cast hnum
  have hw : (n.factorial : ℝ) * V ≤ (D : ℝ) * subgroupCountBenchmark n := by
    simpa only [D, k, r, V, Nat.div_div_eq_div_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using octetProfile_benchmark_lower n
  have hpos : (0 : ℝ) < D := by dsimp [D]; positivity
  have hlast := (mul_le_mul_iff_right₀ hpos).mp (hreal.trans hw)
  rw [← card_configuration_eq_benchmark] at hlast
  exact_mod_cast hlast

end Erdos1162

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical budget for the abelian 3-subgroup orbit count

For `n ≥ 2^20`, `log_square_le_of_large` gives `2000 (⌊log₂ n⌋ + 1)² ≤ n`. With `k = ⌊n/3⌋ + 2`,
`eventually_abelianThree_orbit_budget` shows that `n^n (n!)^⌊log₂ n⌋ k 3^⌊k²/4⌋ 2^n ≤ 2^(⌊n/4⌋²)`
for all sufficiently large `n`.
-/

@[expose] public section

open Filter

namespace Erdos1162

private theorem square_log_budget (j : ℕ) (hj : 20 ≤ j) :
    2000 * (j + 1) ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ (2 : ℕ) j]
    have hsq : 2 * (j + 1) ^ 2 ≥ (j + 2) ^ 2 := by
      nlinarith only [Nat.mul_le_mul hj hj, hj]
    nlinarith only [ih, hsq]

/-- Two logarithmic factors per encoded point fit within a linear exponent. -/
theorem log_square_le_of_large {n : ℕ} (hn : 2 ^ 20 ≤ n) :
    2000 * (Nat.log 2 n + 1) ^ 2 ≤ n := by
  have hnpos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hn
  have hl : 20 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) hnpos.ne').2 hn
  exact (square_log_budget _ hl).trans (Nat.pow_log_le_self 2 hnpos.ne')

/-- The orbit actions and all subgroups of an ambient group of order at most
`3^(n/3+1)` fit below the binary subspace count with an exponential saving. -/
theorem eventually_abelianThree_orbit_budget :
    ∀ᶠ n : ℕ in atTop, (n ^ n * n.factorial ^ Nat.log 2 n) *
      ((n / 3 + 2) * 3 ^ ((n / 3 + 2) ^ 2 / 4)) * 2 ^ n ≤ 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_ge_atTop (2 ^ 20 : ℕ)] with n hn
  let l := Nat.log 2 n + 1
  let a := n / 3 + 2
  let t := a ^ 2 / 4
  let k := n / 4
  have hlog : 1000 * l ^ 2 ≤ n := by
    have h := log_square_le_of_large hn
    change 2000 * l ^ 2 ≤ n at h
    omega
  have he : 1000 * (l ^ 2 * n) ≤ n ^ 2 := by
    simpa only [Nat.mul_assoc, pow_two] using Nat.mul_le_mul_right n hlog
  have hfact : n ^ n * n.factorial ^ Nat.log 2 n ≤ 2 ^ (l ^ 2 * n) := calc
    _ ≤ (n ^ n) ^ l := by
      dsimp only [l]
      rw [pow_succ, mul_comm (n ^ n)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.factorial_le_pow _)
    _ ≤ ((2 ^ l) ^ n) ^ l := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le n) l
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hsize : 3 * a ≤ n + 6 := by dsimp [a]; omega
  have hdim : 36 * t ≤ (n + 6) ^ 2 := by
    dsimp only [t]
    nlinarith only [Nat.mul_div_le (a ^ 2) 4, Nat.pow_le_pow_left hsize 2]
  have hnk : n ≤ 4 * k + 3 := by dsimp [k]; omega
  have hkk : 1000 * k ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right k (by dsimp [k]; omega : 1000 ≤ k)
  have hbudget : l ^ 2 * n + (n + 2 * t) + n ≤ k ^ 2 := by
    nlinarith only [he, hdim, hnk, Nat.pow_le_pow_left hnk 2, hkk,
      (show 1000 ≤ k by dsimp [k]; omega)]
  have ha : a ≤ 2 ^ n :=
    (show a ≤ n + 1 by dsimp [a]; omega).trans Nat.lt_two_pow_self
  calc
    _ ≤ 2 ^ (l ^ 2 * n) * (2 ^ n * (2 ^ 2) ^ t) * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hfact
        (Nat.mul_le_mul ha (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) t)))
    _ = 2 ^ (l ^ 2 * n + (n + 2 * t) + n) := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

end Erdos1162

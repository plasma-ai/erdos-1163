module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Index cutoff for the low-index count

Defines `lowIndexCutoff n = ⌊n²/(256(⌊log₂ n⌋+1))⌋`, which eventually is at least `n`
(`eventually_le_lowIndexCutoff`). With `c` the cutoff, `eventually_lowIndex_budget` shows
`(c+1)²·(c!)²·2^n ≤ 2^{⌊n/4⌋²}` for large `n`, leaving a factor `2^n` against the binary subspace
lower bound.
-/

@[expose] public section

open Filter

namespace Erdos1162

/-- Maximum index in the range controlled by a pair of permutations of the cosets. -/
def lowIndexCutoff (n : ℕ) : ℕ := n ^ 2 / (256 * (Nat.log 2 n + 1))

private theorem eventually_log_bound :
    ∀ᶠ n : ℕ in atTop, 256 * (Nat.log 2 n + 1) ≤ n := by
  have hpow (k : ℕ) (hk : 16 ≤ k) : 256 * (k + 1) ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  filter_upwards [eventually_ge_atTop (2 ^ 16 : ℕ)] with n hn
  have hn0 : n ≠ 0 := by omega
  exact (hpow _ ((Nat.le_log_iff_pow_le (by decide) hn0).2 hn)).trans
    (Nat.pow_log_le_self 2 hn0)

/-- The cutoff eventually includes the point stabilizers. -/
theorem eventually_le_lowIndexCutoff : ∀ᶠ n : ℕ in atTop, n ≤ lowIndexCutoff n := by
  filter_upwards [eventually_log_bound] with n hn
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 256 * (Nat.log 2 n + 1))).2
  simpa only [pow_two] using Nat.mul_le_mul_left n hn

/-- Two permutations of at most the cutoff number of cosets leave a factor
of at least `2 ^ n` compared with the binary subspace lower bound. -/
theorem eventually_lowIndex_budget :
    ∀ᶠ n : ℕ in atTop, (lowIndexCutoff n + 1) ^ 2 * (lowIndexCutoff n).factorial ^ 2 *
      2 ^ n ≤ 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_log_bound, eventually_ge_atTop 400] with n hlog hn
  let l := Nat.log 2 n + 1
  let m := lowIndexCutoff n
  let k := n / 4
  have hl : 256 * l ≤ n := hlog
  have hm : m * (256 * l) ≤ n ^ 2 := Nat.div_mul_le_self _ _
  have hnexp : n + 1 ≤ 2 ^ l := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hmsq : m ≤ n ^ 2 := Nat.div_le_self _ _
  have hmexp : m + 1 ≤ 2 ^ (2 * l) := calc
    _ ≤ (n + 1) ^ 2 := by nlinarith only [hmsq, hn]
    _ ≤ (2 ^ l) ^ 2 := Nat.pow_le_pow_left hnexp 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm l 2]
  have hfac : (m + 1).factorial ≤ (2 ^ (2 * l)) ^ (m + 1) :=
    (m + 1).factorial_le_pow.trans (Nat.pow_le_pow_left hmexp _)
  have hnk : n ≤ 5 * k := by dsimp [k]; omega
  have hkk : 64 * k ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right k (by dsimp [k]; omega : 64 ≤ k)
  have hbudget : 4 * l * (m + 1) + n ≤ k ^ 2 := by
    nlinarith only [hm, hl, hnk, Nat.pow_le_pow_left hnk 2, hkk]
  calc
    _ = (m + 1).factorial ^ 2 * 2 ^ n := by rw [Nat.factorial_succ, mul_pow]
    _ ≤ ((2 ^ (2 * l)) ^ (m + 1)) ^ 2 * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfac _)
    _ = 2 ^ (4 * l * (m + 1) + n) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

end Erdos1162

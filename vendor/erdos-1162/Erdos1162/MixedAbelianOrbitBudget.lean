module

public import Erdos1162.AbelianOrbitBudget
public import Erdos1162.MixedOrbitRankBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical budget for mixed abelian orbits

For all large `n` and all `a`, `B` with `B ≤ n` and `16a + B ≤ 8n`,
`eventually_mixedAbelian_orbit_budget` shows that
`(n+1)·2^n·n^{n-⌊(n-B)/4⌋}·2^{24n}·n^{B⌊log₂ n⌋}·(a+1)2^{⌊(a+1)²/4⌋}·(b+1)3^{⌊(b+1)²/4⌋}`, with
`b = ⌊(n-2a)/3⌋ + 1`, is at most `2^{40n}·n^{⌊4n/5⌋}·2^{⌊n/4⌋²}`. The loss in subgroup rank on the
exceptional points covers the cost of recording a partition and a generating tuple there.
-/

public section

open Filter

namespace Erdos1162

/-- The loss in subgroup rank on the exceptional points covers the cost of
recording a partition and a generating tuple there. -/
theorem eventually_mixedAbelian_orbit_budget :
    ∀ᶠ n : ℕ in atTop, ∀ a B : ℕ, B ≤ n → 16 * a + B ≤ 8 * n →
      let b := (n - 2 * a) / 3 + 1
      (n + 1) * 2 ^ n * n ^ (n - (n - B) / 4) * 2 ^ (24 * n) * n ^ (B * Nat.log 2 n) *
          ((a + 1) * 2 ^ ((a + 1) ^ 2 / 4)) * ((b + 1) * 3 ^ ((b + 1) ^ 2 / 4)) ≤
        2 ^ (40 * n) * n ^ (4 * n / 5) * 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_ge_atTop (2 ^ 20 : ℕ)] with n hn
  intro a B hBn hdef
  let b := (n - 2 * a) / 3 + 1
  let α := (a + 1) ^ 2 / 4
  let β := (b + 1) ^ 2 / 4
  let c := n - (n - B) / 4
  let m := Nat.log 2 n
  let q := 4 * n / 5
  let k := n / 4
  let w := (m + 1) ^ 2 * B
  change (n + 1) * 2 ^ n * n ^ c * 2 ^ (24 * n) * n ^ (B * m) *
    ((a + 1) * 2 ^ α) * ((b + 1) * 3 ^ β) ≤ 2 ^ (40 * n) * n ^ q * 2 ^ (k ^ 2)
  have hnc : c ≤ q + B := by dsimp [c, q]; omega
  have hcode : n ^ c * n ^ (B * m) ≤ n ^ q * 2 ^ w := calc
    _ = n ^ (c + B * m) := (pow_add ..).symm
    _ ≤ n ^ (q + B * (m + 1)) := Nat.pow_le_pow_right (by omega)
      (by nlinarith only [hnc])
    _ = n ^ q * n ^ (B * (m + 1)) := pow_add ..
    _ ≤ n ^ q * (2 ^ (m + 1)) ^ (B * (m + 1)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _)
    _ = _ := by rw [← pow_mul]; dsimp [w]; congr 2; ring
  have hr := mixedOrbitRank_budget hdef
  change 1152 * (α + 2 * β) + n * B ≤ 72 * n ^ 2 + 768 * n + 2592 at hr
  have hw : 2000 * w ≤ n * B := by
    simpa only [w, m, Nat.mul_assoc] using Nat.mul_le_mul_right B (log_square_le_of_large hn)
  have hnk : n ≤ 4 * k + 3 := by dsimp [k]; omega
  have hexp : w + (α + 2 * β) ≤ k ^ 2 + 12 * n := by
    nlinarith only [hr, hw, Nat.pow_le_pow_left hnk 2,
      (show k ≤ n from Nat.div_le_self n 4), hn, Nat.zero_le w]
  have hn1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have ha1 : a + 1 ≤ 2 ^ n := (show a + 1 ≤ n + 1 by omega).trans hn1
  have hb1 : b + 1 ≤ 2 ^ n := (show b + 1 ≤ n + 1 by dsimp [b]; omega).trans hn1
  have hpows : 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ (24 * n) * 2 ^ w * 2 ^ α * (2 ^ 2) ^ β =
      2 ^ (28 * n + w + (α + 2 * β)) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    ring
  calc
    _ = ((n + 1) * (a + 1) * (b + 1)) * (2 ^ n * 2 ^ (24 * n)) *
        (n ^ c * n ^ (B * m)) * (2 ^ α * 3 ^ β) := by ring
    _ ≤ (2 ^ n * 2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ (24 * n)) *
        (n ^ q * 2 ^ w) * (2 ^ α * (2 ^ 2) ^ β) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul hn1 ha1) hb1)) hcode)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _))
    _ = n ^ q * (2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ (24 * n) * 2 ^ w * 2 ^ α * (2 ^ 2) ^ β) := by ring
    _ ≤ n ^ q * 2 ^ (40 * n + k ^ 2) := by
      rw [hpows]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by rw [pow_add]; ring

end Erdos1162

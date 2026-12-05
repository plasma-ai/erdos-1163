module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting budget for extensions of large-prime subgroups

Write `d = primeExtensionCutoff n = ⌊n/(256(⌊log₂ n⌋+1))⌋`. For all sufficiently large `n` and every
`p ≥ 5`, setting `a = ⌊n/(p-1)⌋`, `eventually_primeSubgroup_extension_budget` gives
`(n+1)n!(a+1)p^⌊(a+1)²/4⌋ (n!)^d 2^n ≤ 2^(⌊n/4⌋²)`. The factor `(n!)^d` counts ordered tuples of
extra generators, and `eventually_primeSubgroup_dimension_budget` gives the bound with that factor
omitted.
-/

@[expose] public section

open Filter

namespace Erdos1162

private theorem linear_le_two_pow (c b : ℕ) (hb : c * (b + 1) ≤ 2 ^ b)
    (k : ℕ) (hk : b ≤ k) : c * (k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => exact hb
  | succ k _ ih =>
    rw [pow_succ]
    have hc : c ≤ c * (k + 1) := by
      simpa using Nat.mul_le_mul_left c (by omega : 1 ≤ k + 1)
    nlinarith only [hc, ih]

/-- Number of extra generators allowed after choosing a large-prime subgroup. -/
def primeExtensionCutoff (n : ℕ) : ℕ := n / (256 * (Nat.log 2 n + 1))

/-- The choices of a prime, a subgroup order, a Sylow subgroup and a tuple of
additional generators leave a factor of at least `2 ^ n` in the benchmark. -/
theorem eventually_primeSubgroup_extension_budget :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 5 ≤ p →
      (n + 1) * (n.factorial * ((n / (p - 1) + 1) *
        p ^ ((n / (p - 1) + 1) ^ 2 / 4))) * n.factorial ^ primeExtensionCutoff n * 2 ^ n ≤
        2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_ge_atTop 2800] with n hn
  intro p hp
  let a := n / (p - 1)
  let q := 3 * (p - 1) / 4
  let t := (a + 1) ^ 2 / 4
  let d := n / 200
  let k := n / 4
  let l := Nat.log 2 n + 1
  let e := primeExtensionCutoff n
  have hpq : p ≤ 2 ^ q :=
    (show p ≤ 2 * (q + 1) by dsimp [q]; omega).trans
      (linear_le_two_pow 2 3 (by decide) q (by dsimp [q]; omega))
  have hnd : n + 1 ≤ 2 ^ d :=
    (show n + 1 ≤ 200 * (d + 1) by dsimp [d]; omega).trans
      (linear_le_two_pow 200 14 (by decide) d (by dsimp [d]; omega))
  have hpa : (p - 1) * a ≤ n := Nat.mul_div_le n (p - 1)
  have hqa : 4 * q * a ≤ 3 * n := calc
    _ ≤ 3 * (p - 1) * a :=
      Nat.mul_le_mul_right a (Nat.mul_div_le (3 * (p - 1)) 4)
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 hpa
  have ha : 4 * a ≤ n :=
    (Nat.mul_le_mul_right a (by omega : 4 ≤ p - 1)).trans hpa
  have hdim : 4 * t ≤ a ^ 2 + 3 * a := by
    by_cases h : a = 0
    · simp [t, h]
    · dsimp [t]
      nlinarith only [Nat.mul_div_le ((a + 1) ^ 2) 4, (show 1 ≤ a by omega)]
  have hprime : 64 * (q * t) ≤ 3 * n ^ 2 + 36 * n := by
    nlinarith only [Nat.mul_le_mul hqa ha, hqa, Nat.mul_le_mul_left q hdim]
  have hfac : 200 * (d * (n + 2)) ≤ n * (n + 2) := by
    simpa only [← Nat.mul_assoc] using
      Nat.mul_le_mul_right (n + 2) (Nat.mul_div_le n 200)
  have hnk : n ≤ 4 * k + 3 := by dsimp [k]; omega
  have hkk : 100 * k ≤ k ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right k (by dsimp [k]; omega : 100 ≤ k)
  have he : e * (256 * l) ≤ n := Nat.div_mul_le_self n _
  have htuple : 256 * (l * n * e) ≤ n ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right n he]
  have hbudget : d * (n + 2) + q * t + l * n * e + n ≤ k ^ 2 := by
    nlinarith only [hprime, hfac, htuple, hnk, Nat.pow_le_pow_left hnk 2, hkk,
      (show 100 ≤ k by dsimp [k]; omega)]
  have hf : n.factorial ≤ (2 ^ d) ^ n :=
    n.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega : n ≤ 2 ^ d) n)
  have hfe : n.factorial ^ e ≤ 2 ^ (l * n * e) := calc
    _ ≤ (n ^ n) ^ e := Nat.pow_le_pow_left n.factorial_le_pow e
    _ ≤ ((2 ^ l) ^ n) ^ e := Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _) _
    _ = _ := by simp only [pow_mul]
  have had : a + 1 ≤ 2 ^ d := (by omega : a + 1 ≤ n + 1).trans hnd
  calc
    _ ≤ 2 ^ d * ((2 ^ d) ^ n * (2 ^ d * (2 ^ q) ^ t)) * 2 ^ (l * n * e) * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hnd (Nat.mul_le_mul hf
        (Nat.mul_le_mul had (Nat.pow_le_pow_left hpq t)))) hfe)
    _ = 2 ^ (d * (n + 2) + q * t + l * n * e + n) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

/-- The two linear factors count the choices of prime and subgroup order. -/
theorem eventually_primeSubgroup_dimension_budget :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 5 ≤ p →
      (n + 1) * (n.factorial * ((n / (p - 1) + 1) *
        p ^ ((n / (p - 1) + 1) ^ 2 / 4))) * 2 ^ n ≤ 2 ^ ((n / 4) ^ 2) := by
  filter_upwards [eventually_primeSubgroup_extension_budget] with n hn
  intro p hp
  apply le_trans _ (hn p hp)
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_right _ (pow_pos n.factorial_pos _)

end Erdos1162

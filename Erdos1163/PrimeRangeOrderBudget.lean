module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Prime-range weight from a logarithmic order bound

For `0 < m ≤ 2^b`, `j` times the number of prime factors of `m` at least `2^j`, counted with
multiplicity, is at most `b` (`mul_sum_factorization_le_of_le_two_pow`). For positive `m,d`, put
`L = Nat.log 2 d + 1`. If `m ≤ 2^(C*(Nat.sqrt d + 1)*L²)` and `x² ≤ R²*d`, the prime weight on
primes up to `2x` is at most `8*R*C*d*L²` (`sum_prime_range_weight_le_of_sqrt_log_bound_at`), with
`R = 4` in `sum_prime_range_weight_le_of_sqrt_log_bound`.
-/

@[expose] public section

namespace Erdos1163

/-- Each prime occurrence in a range above `2 ^ j` consumes at least `j`
units of a base-two logarithmic order budget. -/
theorem mul_sum_factorization_le_of_le_two_pow {m b j : ℕ} (s : Finset ℕ) (hm : 0 < m)
    (hcut : ∀ p ∈ s, 2 ^ j ≤ p) (horder : m ≤ 2 ^ b) :
    j * (∑ p ∈ s, m.factorization p) ≤ b := by
  have hdiv : (∏ p ∈ s, p ^ m.factorization p) ∣ m := by
    have hprod : (∏ p ∈ s ∪ m.primeFactors, p ^ m.factorization p) = m := by
      calc
        _ = m.factorization.prod (· ^ ·) := by
          rw [Finsupp.prod]
          refine (Finset.prod_subset Finset.subset_union_right ?_).symm
          intro p _ hp
          rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
        _ = m := Nat.prod_factorization_pow_eq_self hm.ne'
    exact (Finset.prod_dvd_prod_of_subset s (s ∪ m.primeFactors)
      (fun p => p ^ m.factorization p) Finset.subset_union_left).trans (dvd_of_eq hprod)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (j * (∑ p ∈ s, m.factorization p)) = ∏ p ∈ s, (2 ^ j) ^ m.factorization p := by
      rw [pow_mul, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ s, p ^ m.factorization p := by
      exact Finset.prod_le_prod fun p hp => Nat.pow_le_pow_left (hcut p hp) _
    _ ≤ m := Nat.le_of_dvd hm hdiv
    _ ≤ 2 ^ b := horder

/-- A logarithmic order bound gives a linear degree budget with a squared
logarithmic loss when the range cutoff is at most `R` times the square root of the degree. -/
theorem sum_prime_range_weight_le_of_sqrt_log_bound_at {m C d x R : ℕ} (s : Finset ℕ)
    (hm : 0 < m) (hd : 0 < d) (hx : x ^ 2 ≤ R ^ 2 * d)
    (hrange : ∀ p ∈ s, 2 ≤ p ∧ p ≤ 2 * x)
    (horder : m ≤ 2 ^ (C * (Nat.sqrt d + 1) * (Nat.log 2 d + 1) ^ 2)) :
    ∑ p ∈ s, (p - 1) * m.factorization p ≤ (8 * R) * C * d * (Nat.log 2 d + 1) ^ 2 := by
  let a := Nat.sqrt d
  have ha : 1 ≤ a := Nat.le_sqrt.mpr (by omega)
  have ha₂ : a * a ≤ d := Nat.sqrt_le d
  have hxa : x ≤ R * (a + 1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact hx.trans (Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' d).le)
  have hs : x * (a + 1) ≤ (4 * R) * d := by
    have ha' : a + 1 ≤ 2 * a := by omega
    calc
      _ ≤ (R * (a + 1)) * (a + 1) := Nat.mul_le_mul_right _ hxa
      _ ≤ (R * (2 * a)) * (2 * a) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha') ha'
      _ = (4 * R) * (a * a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ha₂
  have hsum : (∑ p ∈ s, m.factorization p) ≤ C * (a + 1) * (Nat.log 2 d + 1) ^ 2 := by
    simpa using mul_sum_factorization_le_of_le_two_pow (j := 1) s hm
      (fun p hp => (hrange p hp).1) horder
  calc
    _ ≤ ∑ p ∈ s, (2 * x) * m.factorization p := Finset.sum_le_sum fun p hp =>
      Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (hrange p hp).2)
    _ = (2 * x) * ∑ p ∈ s, m.factorization p := (Finset.mul_sum ..).symm
    _ ≤ (2 * x) * (C * (a + 1) * (Nat.log 2 d + 1) ^ 2) := Nat.mul_le_mul_left _ hsum
    _ = (2 * C * (Nat.log 2 d + 1) ^ 2) * (x * (a + 1)) := by ac_rfl
    _ ≤ (2 * C * (Nat.log 2 d + 1) ^ 2) * ((4 * R) * d) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

/-- The degree budget at a cutoff of four times the square root of the degree. -/
theorem sum_prime_range_weight_le_of_sqrt_log_bound {m C d x : ℕ} (s : Finset ℕ)
    (hm : 0 < m) (hd : 0 < d) (hx : x ^ 2 ≤ 16 * d)
    (hrange : ∀ p ∈ s, 2 ≤ p ∧ p ≤ 2 * x)
    (horder : m ≤ 2 ^ (C * (Nat.sqrt d + 1) * (Nat.log 2 d + 1) ^ 2)) :
    ∑ p ∈ s, (p - 1) * m.factorization p ≤ 32 * C * d * (Nat.log 2 d + 1) ^ 2 :=
  sum_prime_range_weight_le_of_sqrt_log_bound_at (R := 4) s hm hd hx hrange horder

end Erdos1163

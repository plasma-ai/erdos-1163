module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Residual quartet block counts

`quartet_residual_counts_of_not_dvd_twelve` shows that a number `s ≥ 3` of quartet blocks with no
odd prime-power divisor `q^e ≥ 5`, not of the form `2^k` with `k ≥ 3` and not divisible by twelve is
`3`, `4` or `6`. Excluding only multiples of `24` instead leaves `3`, `4`, `6` and `12`.
-/

public section

set_option autoImplicit false

namespace Erdos1162

/-- The quartet block counts left after excluding larger odd prime powers,
pure binary powers of exponent at least three, and multiples of 24. -/
private theorem quartet_residual_counts {s : ℕ} (hs : 3 ≤ s)
    (hOdd : ∀ p e : ℕ, p.Prime → p ≠ 2 → 5 ≤ p ^ e → ¬ p ^ e ∣ s)
    (hTwo : ∀ k : ℕ, 3 ≤ k → s ≠ 2 ^ k) (h24 : ¬ 24 ∣ s) :
    s = 3 ∨ s = 4 ∨ s = 6 ∨ s = 12 := by
  obtain ⟨k, m, hm, hsplit⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : s ≠ 0) 2 (by decide)
  have hms : m ∣ s := by
    rw [hsplit]
    exact dvd_mul_left m (2 ^ k)
  have prime_eq_three {p : ℕ} (hp : p.Prime) (hpm : p ∣ m) : p = 3 := by
    have hp₂ : p ≠ 2 := by
      rintro rfl
      exact hm hpm
    have hlt : p < 5 := by
      by_contra! hle
      exact hOdd p 1 hp hp₂ (by simpa only [pow_one] using hle)
        (by simpa only [pow_one] using hpm.trans hms)
    have hp₄ : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have hmin := hp.two_le
    omega
  have hmCases : m = 1 ∨ m = 3 := by
    by_cases hm₁ : m = 1
    · exact Or.inl hm₁
    right
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm₁
    have hthree : 3 ∣ m := by simpa only [prime_eq_three hp hpm] using hpm
    obtain ⟨t, ht⟩ := hthree
    have ht₁ : t = 1 := by
      by_contra ht₁
      obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht₁
      have hqm : q ∣ m := by
        rw [ht]
        exact hqt.mul_left 3
      have hthree_t : 3 ∣ t := by simpa only [prime_eq_three hq hqm] using hqt
      have h₉ : 3 ^ 2 ∣ m := by
        rw [ht, pow_two]
        exact mul_dvd_mul_left 3 hthree_t
      exact hOdd 3 2 Nat.prime_three (by decide) (by decide) (h₉.trans hms)
    simpa only [ht₁, mul_one] using ht
  rcases hmCases with hm₁ | hm₃
  · have hsPow : s = 2 ^ k := by simpa only [hm₁, mul_one] using hsplit
    have hk : k < 3 := by
      by_contra! hle
      exact hTwo k hle hsPow
    interval_cases k <;> norm_num at hsPow <;> omega
  · have hsThree : s = 2 ^ k * 3 := by simpa only [hm₃] using hsplit
    have hk : k < 3 := by
      by_contra! hle
      apply h24
      rw [hsThree, show (24 : ℕ) = 2 ^ 3 * 3 by decide]
      exact mul_dvd_mul_right (pow_dvd_pow 2 hle) 3
    interval_cases k <;> norm_num at hsThree <;> omega

/-- Excluding multiples of 12 leaves the three smaller quartet block counts. -/
theorem quartet_residual_counts_of_not_dvd_twelve {s : ℕ} (hs : 3 ≤ s)
    (hOdd : ∀ p e : ℕ, p.Prime → p ≠ 2 → 5 ≤ p ^ e → ¬ p ^ e ∣ s)
    (hTwo : ∀ k : ℕ, 3 ≤ k → s ≠ 2 ^ k) (h12 : ¬ 12 ∣ s) :
    s = 3 ∨ s = 4 ∨ s = 6 := by
  have h24 : ¬ 24 ∣ s := fun h => h12 ((by decide : 12 ∣ 24).trans h)
  rcases quartet_residual_counts hs hOdd hTwo h24 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · subst s
    exact (h12 (dvd_refl 12)).elim

end Erdos1162

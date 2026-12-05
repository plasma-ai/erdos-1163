module

public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Factorial valuations on prime shells

Factorial valuations decrease as the prime increases (`factorial_valuation_antitone`). For primes
listed in nondecreasing order above a positive cutoff `t`, `factorialShellValuations` sums the
valuations of the factorials `(d j)!` at each prime, giving a nonincreasing list with entries at
most `(∑ j, d j) / t` (`factorialShellValuations_le`). If every `d j ≥ 2` and `R > 0`, the valuation
of `R * ∏ j, ((d j)! / 2)` at any odd prime is the valuation of `R` plus the sum of the factorial
valuations (`factorization_alternating_product`).
-/

@[expose] public section

namespace Erdos1163

/-- Legendre's formula decreases with the prime when the factorial is fixed. -/
theorem factorial_valuation_antitone {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (m : ℕ) : m.factorial.factorization q ≤ m.factorial.factorization p := by
  rw [Nat.factorization_factorial hq ((Nat.log_le_self q m).trans_lt (Nat.lt_succ_self m)),
    Nat.factorization_factorial hp ((Nat.log_le_self p m).trans_lt (Nat.lt_succ_self m))]
  exact Finset.sum_le_sum fun i _ =>
    Nat.div_le_div_left (Nat.pow_le_pow_left hpq i) (pow_pos hp.pos i)

/-- The factorial contribution to the prime valuations on one shell. -/
def factorialShellValuations {k M : ℕ} (d : Fin k → ℕ) (p : Fin M → ℕ) (i : Fin M) : ℕ :=
  ∑ j, (d j).factorial.factorization (p i)

theorem factorialShellValuations_antitone {k M : ℕ} (d : Fin k → ℕ) (p : Fin M → ℕ)
    (hp : ∀ i, (p i).Prime) (hmono : Monotone p) : Antitone (factorialShellValuations d p) := by
  intro i j hij
  exact Finset.sum_le_sum fun s _ => factorial_valuation_antitone (hp i) (hp j) (hmono hij) (d s)

/-- On primes above a positive cutoff, the total degree bounds each valuation. -/
theorem factorialShellValuations_le {k M : ℕ} (d : Fin k → ℕ) (p : Fin M → ℕ)
    (hp : ∀ i, (p i).Prime) {t : ℕ} (ht : 0 < t) (hcut : ∀ i, t < p i) (i : Fin M) :
    factorialShellValuations d p i ≤ (∑ j, d j) / t := by
  apply (Nat.le_div_iff_mul_le ht).mpr
  rw [factorialShellValuations, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hpred : t ≤ p i - 1 := Nat.le_pred_of_lt (hcut i)
  calc
    _ ≤ (p i - 1) * (d j).factorial.factorization (p i) := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ hpred
    _ ≤ d j := by rw [Nat.sub_one_mul_factorization_factorial (hp i)]; exact Nat.sub_le _ _

/-- Removing the factor of two from each factorial preserves its valuation at primes above two. -/
theorem factorization_alternating_product {k : ℕ} (d : Fin k → ℕ) (hd : ∀ j, 2 ≤ d j)
    {R p : ℕ} (hR : 0 < R) (hp : 2 < p) :
    (R * ∏ j, ((d j).factorial / 2)).factorization p =
      R.factorization p + ∑ j, (d j).factorial.factorization p := by
  have hpos (j : Fin k) : (d j).factorial / 2 ≠ 0 :=
    (Nat.div_pos ((hd j).trans (d j).self_le_factorial) (by decide)).ne'
  have ht : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  rw [Nat.factorization_mul hR.ne' (Finset.prod_ne_zero_iff.mpr fun j _ => hpos j),
    Finsupp.add_apply, Nat.factorization_prod_apply fun j _ => hpos j]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.factorization_div (Nat.dvd_factorial (by decide : 0 < 2) (hd j)),
    Finsupp.tsub_apply, ht, Nat.sub_zero]

end Erdos1163

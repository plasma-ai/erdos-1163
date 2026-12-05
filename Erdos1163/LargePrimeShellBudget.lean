module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Prime weight on a large-prime shell

For a finite set `s` of primes greater than `x` with `d < x²`, if each `p ∈ s` divides `d-f > 0` for
some `f ∈ ℕ` with `f ≤ F`, then `|s| ≤ F+1` (`card_primes_le_of_dvd_sub`). For a finite set `s` of
primes in `(x,2x]` with multiplicities `v p ≤ 1`, assume `d < x²` and each prime of nonzero weight
divides `d-f > 0` for some `f ∈ ℕ` with `f ≤ F*d/x`. Then `∑ p ∈ s, (p-1)*v p ≤ 2*(F+1)*d`, giving
`10d` for `F = 4` (`sum_large_prime_shell_weight_le_mul_degree`,
`sum_large_prime_shell_weight_le_ten_mul_degree`).
-/

@[expose] public section

namespace Erdos1163

/-- Each prime larger than `x` can be assigned a distinct fixed-point count
when the degree is smaller than `x ^ 2`. -/
theorem card_primes_le_of_dvd_sub {s : Finset ℕ} {x d F : ℕ} (hd : d < x ^ 2)
    (hprime : ∀ p ∈ s, p.Prime ∧ x < p)
    (hfix : ∀ p ∈ s, ∃ f ≤ F, 0 < d - f ∧ p ∣ d - f) : s.card ≤ F + 1 := by
  classical
  choose f hf hpos hdiv using hfix
  let assign (p : s) : Fin (F + 1) := ⟨f p p.property, Nat.lt_succ_of_le (hf p p.property)⟩
  have hinj : Function.Injective assign := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have he : f p p.property = f q q.property := congrArg Fin.val hpq
    obtain ⟨hp, hxp⟩ := hprime p p.property
    obtain ⟨hq, hxq⟩ := hprime q q.property
    have hdvd : (p : ℕ) * (q : ℕ) ∣ d - f p p.property :=
      (Nat.coprime_primes hp hq).mpr hne |>.mul_dvd_of_dvd_of_dvd (hdiv p p.property)
        (he.symm ▸ hdiv q q.property)
    have hmul := Nat.le_of_dvd (hpos p p.property) hdvd
    have hpow : x ^ 2 ≤ (p : ℕ) * (q : ℕ) := by
      simpa only [pow_two] using Nat.mul_le_mul hxp.le hxq.le
    exact (not_le_of_gt hd) (hpow.trans (hmul.trans (Nat.sub_le _ _)))
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective assign hinj

/-- With fixed-point count at most `F * d / x` and valuation at most one,
active primes in `(x, 2x]` contribute weight at most `2 * (F + 1) * d`. -/
theorem sum_large_prime_shell_weight_le_mul_degree {x d F : ℕ} (s : Finset ℕ) (v : ℕ → ℕ)
    (hd : d < x ^ 2) (hprime : ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ 2 * x)
    (hval : ∀ p ∈ s, v p ≤ 1)
    (hfix : ∀ p ∈ s, v p ≠ 0 → ∃ f ≤ F * d / x, 0 < d - f ∧ p ∣ d - f) :
    (∑ p ∈ s, (p - 1) * v p) ≤ (2 * (F + 1)) * d := by
  let active := s.filter fun p => v p ≠ 0
  have hsum : (∑ p ∈ active, (p - 1) * v p) = ∑ p ∈ s, (p - 1) * v p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h : v p = 0 <;> simp [h]
  rw [← hsum]
  by_cases he : active.Nonempty
  · have hactive (p : ℕ) (hp : p ∈ active) := Finset.mem_filter.mp hp
    have hcard : active.card ≤ F * d / x + 1 :=
      card_primes_le_of_dvd_sub hd
        (fun p hp => ⟨(hprime p (hactive p hp).1).1, (hprime p (hactive p hp).1).2.1⟩)
        (fun p hp => hfix p (hactive p hp).1 (hactive p hp).2)
    obtain ⟨p, hp⟩ := he
    obtain ⟨f, _, hfpos, hfdiv⟩ := hfix p (hactive p hp).1 (hactive p hp).2
    have hxd : x ≤ d := (hprime p (hactive p hp).1).2.1.le.trans
      ((Nat.le_of_dvd hfpos hfdiv).trans (Nat.sub_le _ _))
    calc
      _ ≤ ∑ _ ∈ active, 2 * x := Finset.sum_le_sum fun p hp => by
        calc
          (p - 1) * v p ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (hval p (hactive p hp).1)
          _ ≤ 2 * x := by simpa only [mul_one] using (Nat.sub_le p 1).trans (hprime p (hactive p hp).1).2.2
      _ = active.card * (2 * x) := by simp [Finset.sum_const]
      _ ≤ (F * d / x + 1) * (2 * x) := Nat.mul_le_mul_right _ hcard
      _ = 2 * (F * d / x * x + x) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_left_comm (F * d / x) 2 x]
      _ ≤ 2 * (F * d + d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) hxd)
      _ = (2 * (F + 1)) * d := by rw [Nat.mul_assoc 2 (F + 1) d, Nat.add_mul, Nat.one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    exact Nat.zero_le _

/-- A fixed-point count at most `4 * d / x` gives shell weight at most `10 * d`. -/
theorem sum_large_prime_shell_weight_le_ten_mul_degree {x d : ℕ} (s : Finset ℕ) (v : ℕ → ℕ)
    (hd : d < x ^ 2) (hprime : ∀ p ∈ s, p.Prime ∧ x < p ∧ p ≤ 2 * x)
    (hval : ∀ p ∈ s, v p ≤ 1)
    (hfix : ∀ p ∈ s, v p ≠ 0 → ∃ f ≤ 4 * d / x, 0 < d - f ∧ p ∣ d - f) :
    (∑ p ∈ s, (p - 1) * v p) ≤ 10 * d :=
  sum_large_prime_shell_weight_le_mul_degree (F := 4) s v hd hprime hval hfix

end Erdos1163

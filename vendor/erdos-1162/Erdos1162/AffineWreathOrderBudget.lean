module

public import Erdos1162.LargeOddAffineBudget
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-factor weights for affine wreath orders

`affinePrimeFactorWeight p` is `1/2` for `p = 2` and `5/9` otherwise, and bounds `log₂ p / p` for
prime `p`. On positive integers, `affineWreathOrderBudget` sums these weights over prime factors
with multiplicity, takes products to sums and is monotone under divisibility. Its value on a prime
power `p^d` is `d · affinePrimeFactorWeight p`, and `affineWreathOrderBudget_le_of_le_two_pow`
bounds it by `(5/9)m` for `0 < n ≤ 2^m`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- A binary composition factor costs one half. Each odd prime factor
uses the common upper bound for the prime-character slope. -/
noncomputable def affinePrimeFactorWeight (p : ℕ) : ℝ :=
  if p = 2 then 1/2 else 5/9

theorem affinePrimeFactorWeight_nonneg (p : ℕ) : 0 ≤ affinePrimeFactorWeight p := by
  unfold affinePrimeFactorWeight
  split_ifs <;> norm_num

theorem affinePrimeFactorWeight_le (p : ℕ) : affinePrimeFactorWeight p ≤ 5/9 := by
  unfold affinePrimeFactorWeight
  split_ifs <;> norm_num

theorem prime_character_slope_le_affine_weight {p : ℕ} (hp : p.Prime) :
    Real.logb 2 p/p ≤ affinePrimeFactorWeight p := by
  by_cases h : p = 2
  · subst p
    norm_num [affinePrimeFactorWeight,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  · simpa only [affinePrimeFactorWeight,ite_eq_right h] using prime_character_logb_slope_le hp.two_le

/-- Add the prime-character charges across the prime factors of the local
component order, with multiplicity. -/
noncomputable def affineWreathOrderBudget (n : ℕ) : ℝ :=
  (n.primeFactorsList.map affinePrimeFactorWeight).sum

theorem affineWreathOrderBudget_nonneg (n : ℕ) : 0 ≤ affineWreathOrderBudget n := by
  unfold affineWreathOrderBudget
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact affinePrimeFactorWeight_nonneg p)

@[simp] theorem affineWreathOrderBudget_one : affineWreathOrderBudget 1 = 0 := by
  simp [affineWreathOrderBudget]

theorem affineWreathOrderBudget_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    affineWreathOrderBudget (m*n) = affineWreathOrderBudget m+affineWreathOrderBudget n := by
  unfold affineWreathOrderBudget
  rw [((Nat.perm_primeFactorsList_mul hm hn).map affinePrimeFactorWeight).sum_eq,
    List.map_append,List.sum_append]

theorem affineWreathOrderBudget_prime_pow {p : ℕ} (hp : p.Prime) (d : ℕ) :
    affineWreathOrderBudget (p^d) = affinePrimeFactorWeight p*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,affineWreathOrderBudget_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero,ih,Nat.cast_succ]
    have h : affineWreathOrderBudget p = affinePrimeFactorWeight p := by
      simp [affineWreathOrderBudget,Nat.primeFactorsList_prime hp]
    rw [h]
    ring

theorem affineWreathOrderBudget_mono_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    affineWreathOrderBudget m ≤ affineWreathOrderBudget n := by
  obtain ⟨a,rfl⟩ := h
  rw [affineWreathOrderBudget_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  linarith only [affineWreathOrderBudget_nonneg a]

/-- A power-of-two order bound also bounds the length of the prime factor
list, since each prime factor is at least two. -/
theorem affineWreathOrderBudget_le_of_le_two_pow {n m : ℕ} (hn : n ≠ 0) (h : n ≤ 2^m) :
    affineWreathOrderBudget n ≤ (5/9:ℝ)*m := by
  have hlen (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) : 2^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hl p (by simp)) (ih fun q hq => hl q (List.mem_cons_of_mem p hq))
  have hprod := hlen n.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList hn] at hprod
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hprod.trans h)
  have hsum (l : List ℕ) : (l.map affinePrimeFactorWeight).sum ≤ (5/9:ℝ)*l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith only [ih,affinePrimeFactorWeight_le p]
  exact (hsum _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by norm_num))

end Erdos1162

/-- info: 'Erdos1162.affineWreathOrderBudget_le_of_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.affineWreathOrderBudget_le_of_le_two_pow

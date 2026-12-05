module

public import Erdos1163.Statement
import Erdos1162.OrderConcentration
import Erdos1163.FinalAssembly
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Prime factors of a uniform subgroup order

The parity law determines the odd part. Concentration of logarithmic order
per point rules out the orders with zero exponent of two.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1163

private theorem primeFactors_of_goodOrder {n m : ℕ} (hn : 8 ≤ n) (horder : goodOrder n m)
    (hsize : |Real.logb 2 m / n - 3 / 8| < 1 / 8) :
    m.primeFactors = if n % 2 = 0 then {2} else {2, 3} := by
  obtain ⟨k, hk⟩ := horder
  have hk₀ : k ≠ 0 := by
    intro hzero
    have hm : (0 : ℝ) < m ∧ (m : ℝ) ≤ 4 := by
      rw [hk, hzero, pow_zero, mul_one]
      split <;> norm_num
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hm.1 hm.2
    have hlog₄ : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rw [hlog₄] at hlog
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hdiv := (div_le_iff₀ (show (0 : ℝ) < n by linarith)).2
      (show Real.logb 2 m ≤ 1 / 4 * n by linarith)
    linarith [(abs_lt.mp hsize).1]
  by_cases heven : n % 2 = 0
  · rw [ite_eq_left heven, one_mul] at hk
    rw [ite_eq_left heven, hk, Nat.primeFactors_prime_pow hk₀ Nat.prime_two]
  · rw [ite_eq_right heven] at hk
    rw [ite_eq_right heven, hk, Nat.primeFactors_mul (by decide) (pow_ne_zero _ (by decide)),
      Nat.prime_three.primeFactors, Nat.primeFactors_prime_pow hk₀ Nat.prime_two]
    ext p
    simp [or_comm]

private theorem fraction_le_add_of_cover {n : ℕ}
    {A B C : Set (Subgroup (Equiv.Perm (Fin n)))} (h : A ⊆ B ∪ C) :
    fraction n (· ∈ A) ≤ fraction n (· ∈ B) + fraction n (· ∈ C) := by
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le B C)

/-- With probability tending to one, the prime factors are exactly `{2}` in even
degree and `{2, 3}` in odd degree. -/
theorem uniform_subgroup_prime_factors_proved :
    Tendsto (fun n => fraction n (fun H =>
      (Nat.card H).primeFactors = if n % 2 = 0 then {2} else {2, 3})) atTop (𝓝 1) := by
  let P (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) := goodOrder n (Nat.card H)
  let Q (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :=
    |Real.logb 2 (Nat.card H) / n - 3 / 8| < 1 / 8
  let A (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :=
    (Nat.card H).primeFactors = if n % 2 = 0 then {2} else {2, 3}
  have hP : Tendsto (fun n => fraction n (P n)) atTop (𝓝 1) := uniform_subgroup_order_proved
  have hQ : Tendsto (fun n => fraction n (Q n)) atTop (𝓝 1) :=
    Erdos1162.subgroup_order_concentration_of_counting_asymptotic_proved
      Erdos1162.subgroup_count_asymptotic_proved (1 / 8) (by norm_num)
  have hcompl (n : ℕ) (S : Subgroup (Equiv.Perm (Fin n)) → Prop) :
      fraction n (fun H => ¬ S H) = 1 - fraction n S :=
    Erdos1162.uniformFraction_complement S
  change Tendsto (fun n => fraction n (A n)) atTop (𝓝 1)
  have hlower : Tendsto (fun n => fraction n (P n) + fraction n (Q n) - 1) atTop (𝓝 1) := by
    convert (hP.add hQ).sub (tendsto_const_nhds (x := (1 : ℝ))) using 1
    norm_num
  refine hlower.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 8] with n hn
    have hcover : {H | ¬ A n H} ⊆ {H | ¬ P n H} ∪ {H | ¬ Q n H} := by
      intro H hA
      by_cases hP : P n H
      · right
        exact fun hQ => hA (primeFactors_of_goodOrder hn hP hQ)
      · exact Or.inl hP
    have h := fraction_le_add_of_cover hcover
    simp only [Set.mem_ofPred_eq, hcompl] at h
    change fraction n (P n) + fraction n (Q n) - 1 ≤ fraction n (A n)
    linarith
  · exact Eventually.of_forall fun n =>
      div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le (A n)) (by positivity)

end Erdos1163

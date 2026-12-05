module

public import Erdos1163.Statement
import Erdos1163.OrderShellEncoding
import Erdos1163.OrderShellScales
import Erdos1163.OrderShellSum
import Mathlib.Data.SetLike.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distinct-order upper bound from a common decomposition budget

If every subgroup order `m` of `S_n` has an `OrderDecomposition (B * n) m` for a fixed `B`, then
`logCount n ≤ C √(n / log n)` for some `C > 0` in large degree
(`distinct_order_count_upper_of_decomposition_proved`). The proof combines the dyadic shell encoding
of orders with the shell scales and the dyadic sum of logarithmic shell counts.
-/

@[expose] public section

open Filter

namespace Erdos1163

/-- A common linear budget for the factorial factors and the residual prime
weight gives the matching upper bound on the logarithmic count. -/
theorem distinct_order_count_upper_of_decomposition_proved (B : ℕ)
    (hdecomp : ∀ n m : ℕ, m ∈ attainableOrders n → OrderDecomposition (B * n) m) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      logCount n ≤ C * Real.sqrt ((n : ℝ) / Real.log n) := by
  obtain ⟨A, D, hA, hD, hscales⟩ := eventually_order_shell_scales
  obtain ⟨C, hC, hsum⟩ := sum_log_choose_le_of_dyadic_bounds hA
    (show 0 < 2 * ((B : ℝ) + 1) by positivity)
  refine ⟨D + 2 * C, by positivity, eventually_atTop.1 ?_⟩
  filter_upwards [hscales] with n hn
  obtain ⟨L, J, hL, hb, hsmall, hn, hpi⟩ := hn
  let b := Real.sqrt ((n : ℝ) / Real.log n)
  let s := orderShellIndices n L
  let M (j : ℕ) := (primeShell n j).card
  let K (j : ℕ) := B * n / 2 ^ j
  have hM (j : ℕ) (hj : j ∈ s) :
      (M j : ℝ) ≤ A * b * (2 : ℝ)^j / (2 : ℝ)^J := by
    have hcard : M j ≤ Nat.primeCounting (2 ^ (j + 1)) := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp, _, hle⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hle, (Nat.mem_primesLE.mp hp).2⟩
    exact (show (M j : ℝ) ≤ Nat.primeCounting (2 ^ (j + 1)) by
      exact_mod_cast hcard).trans (hpi j (Finset.mem_filter.mp hj).2)
  have hK (j : ℕ) (_ : j ∈ s) :
      (K j : ℝ) ≤ (2 * ((B : ℝ) + 1)) * b * (2 : ℝ)^J / (2 : ℝ)^j := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hdiv : (K j : ℝ) * (2 : ℝ)^j ≤ (B : ℝ) * n := by
      exact_mod_cast Nat.div_mul_le_self (B * n) (2 ^ j)
    calc
      _ ≤ (B : ℝ) * n := hdiv
      _ ≤ (B : ℝ) * (2 * b * (2 : ℝ)^J) :=
        mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg B)
      _ = (2 * (B : ℝ)) * (b * (2 : ℝ)^J) := by ring
      _ ≤ (2 * ((B : ℝ) + 1)) * (b * (2 : ℝ)^J) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  let q (j : ℕ) : ℝ := (M j + K j).choose (K j)
  have hq (j : ℕ) : 0 < q j := by
    dsimp only [q]
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left (K j) (M j)))
  have hq' : ∀ j ∈ s, q j ^ 2 ≠ 0 := fun j _ => pow_ne_zero _ (hq j).ne'
  have hcard : ((attainableOrders n).ncard : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) ^ (2 ^ L + 1) * ∏ j ∈ s, q j ^ 2 := by
    dsimp only [q, M, K, s]
    exact_mod_cast card_attainableOrders_le_orderShells n (B * n) L hL (hdecomp n)
  have hone : 1 ∈ attainableOrders n := by
    refine ⟨⊥, ?_⟩
    simp
  have hpos : 0 < ((attainableOrders n).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.finite_range _)).2 ⟨1, hone⟩
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    logCount n ≤ Real.log (((n + 1 : ℕ) : ℝ) ^ (2 ^ L + 1) * ∏ j ∈ s, q j ^ 2) :=
      Real.log_le_log hpos hcard
    _ = ((2 ^ L + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) +
        2 * ∑ j ∈ s, Real.log (q j) := by
      rw [Real.log_mul (pow_ne_zero _ hn') (Finset.prod_ne_zero_iff.mpr hq'),
        Real.log_pow, Real.log_prod hq', Finset.mul_sum]
      simp_rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ D * b + 2 * (C * b) :=
      add_le_add hsmall (mul_le_mul_of_nonneg_left (hsum s J M K hb hM hK) (by norm_num))
    _ = (D + 2 * C) * b := by ring

end Erdos1163

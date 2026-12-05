module

public import Erdos1162.MiddleLevelBound
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Middle level numbers at a smaller exponent

Write `β(N) = N.choose (N / 2) / 2 ^ N` for the share of the middle level in the Boolean cube
`[2]^N`. By Pascal's rule and because the middle binomial coefficient is the largest,
`(N + 1).choose ((N + 1) / 2) ≤ 2 * N.choose (N / 2)`, so `β` does not increase. The bound
`2 ^ N * M(p, n) ≤ p ^ n * N.choose (N / 2)` for `N = n * (p - 1)` therefore gives
`M(p, n) ≤ p ^ n * β(e * (p - 1))` for every `e ≤ n`
(`Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow`). The factor `β(e * (p - 1))` is `3 / 8`
for `(p, e) = (2, 3)` and for `(p, e) = (3, 2)` (`Grid.middleLevelNumber_two_le` and
`Grid.middleLevelNumber_three_le`).

Splitting the middle level of `[p]^(n + 1)` by the leading digit puts the tails of each part in one
level of `[p]^n`, which has at most `M(p, n)` words, so `M(p, n + 1) ≤ p * M(p, n)` and
`M(p, k + d) ≤ p ^ d * M(p, k)` (`Grid.middleLevelNumber_add_le`).
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

open scoped Finset

/-- The middle binomial coefficient at most doubles from `N` to `N + 1`. -/
private theorem choose_succ_div_two_le (N : ℕ) :
    (N + 1).choose ((N + 1) / 2) ≤ 2 * N.choose (N / 2) := by
  rcases h : (N + 1) / 2 with _ | m
  · have := Nat.choose_pos (Nat.div_le_self N 2)
    rw [Nat.choose_zero_right]
    omega
  · rw [Nat.choose_succ_succ']
    have h₁ := Nat.choose_le_middle m N
    have h₂ := Nat.choose_le_middle (m + 1) N
    omega

/-- The share `N.choose (N / 2) / 2 ^ N` of the middle level of the Boolean cube `[2]^N` does not
increase with `N`. -/
private theorem antitone_choose_div_two_div_two_pow :
    Antitone fun N : ℕ => (N.choose (N / 2) : ℝ) / 2 ^ N := by
  refine antitone_nat_of_succ_le fun N => ?_
  have h : ((N + 1).choose ((N + 1) / 2) : ℝ) ≤ 2 * N.choose (N / 2) := by
    exact_mod_cast choose_succ_div_two_le N
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos, pow_succ]
  nlinarith

/-- **Middle levels at a smaller exponent.** For `p ≥ 1`, `e ≤ n` and `E = e * (p - 1)`,
`M(p, n) ≤ p ^ n * E.choose (E / 2) / 2 ^ E`. -/
theorem Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow {p n e : ℕ} (hp : 1 ≤ p)
    (hen : e ≤ n) :
    (Grid.middleLevelNumber p n : ℝ) ≤
      p ^ n * (((e * (p - 1)).choose (e * (p - 1) / 2) : ℝ) / 2 ^ (e * (p - 1))) := by
  -- `M(p, n) ≤ p ^ n * β(n * (p - 1))` by the bound against the Boolean cube
  have hbound : (2 ^ (n * (p - 1)) * Grid.middleLevelNumber p n : ℝ) ≤
      p ^ n * (n * (p - 1)).choose (n * (p - 1) / 2) := by
    exact_mod_cast Grid.two_pow_mul_middleLevelNumber_le hp n
  have hM : (Grid.middleLevelNumber p n : ℝ) ≤
      p ^ n * (((n * (p - 1)).choose (n * (p - 1) / 2) : ℝ) / 2 ^ (n * (p - 1))) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  -- `β` does not increase and `e * (p - 1) ≤ n * (p - 1)`
  have hβ := antitone_choose_div_two_div_two_pow (Nat.mul_le_mul_right (p - 1) hen)
  exact hM.trans (mul_le_mul_of_nonneg_left hβ (by positivity))

/-- For `n ≥ 3`, `M(2, n) ≤ 2 ^ n * 3 / 8`. -/
theorem Grid.middleLevelNumber_two_le {n : ℕ} (hn : 3 ≤ n) :
    (Grid.middleLevelNumber 2 n : ℝ) ≤ 2 ^ n * (3 / 8) := by
  have h := Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow (p := 2) (by norm_num) hn
  rw [show Nat.choose (3 * (2 - 1)) (3 * (2 - 1) / 2) = 3 from rfl] at h
  norm_num at h
  linarith

/-- For `n ≥ 2`, `M(3, n) ≤ 3 ^ n * 3 / 8`. -/
theorem Grid.middleLevelNumber_three_le {n : ℕ} (hn : 2 ≤ n) :
    (Grid.middleLevelNumber 3 n : ℝ) ≤ 3 ^ n * (3 / 8) := by
  have h := Grid.middleLevelNumber_le_pow_mul_choose_div_two_pow (p := 3) (by norm_num) hn
  rw [show Nat.choose (2 * (3 - 1)) (2 * (3 - 1) / 2) = 6 from rfl] at h
  norm_num at h
  linarith

/-- Dropping the leading digit: `M(p, n + 1) ≤ p * M(p, n)`. The middle-level words of
`[p]^(n + 1)` with leading digit `a` have tails in one level of `[p]^n`, which has at most
`M(p, n)` words. -/
private theorem Grid.middleLevelNumber_succ_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Grid.middleLevelNumber p (n + 1) ≤ p * Grid.middleLevelNumber p n := by
  classical
  rw [Grid.middleLevelNumber_def,
    Finset.card_eq_sum_card_fiberwise (f := fun w : Grid p (n + 1) => w 0) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
  -- the words with leading digit `a` embed, by their tails, in a level of `[p]^n`
  have hfiber (a : Fin p) :
      #{w ∈ {w : Grid p (n + 1) | Grid.digitSum w = (n + 1) * (p - 1) / 2} | w 0 = a} ≤
        Grid.middleLevelNumber p n := by
    refine le_trans (Finset.card_le_card_of_injOn Fin.tail
      (t := {u : Grid p n | Grid.digitSum u = (n + 1) * (p - 1) / 2 - a}) ?_ ?_)
      (Grid.card_filter_digitSum_le_half hp _)
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw ⊢
      rw [Grid.digitSum_eq_add_digitSum_tail, hw.2] at hw
      omega
    · intro w hw w' hw' h
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw hw'
      rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h, hw.2, hw'.2]
  calc ∑ a : Fin p, #{w ∈ {w : Grid p (n + 1) | Grid.digitSum w = (n + 1) * (p - 1) / 2} |
          w 0 = a}
      ≤ ∑ _a : Fin p, Grid.middleLevelNumber p n := Finset.sum_le_sum fun a _ => hfiber a
    _ = p * Grid.middleLevelNumber p n := by simp

/-- Adding digits: `M(p, k + d) ≤ p ^ d * M(p, k)` for `p ≥ 1`. -/
theorem Grid.middleLevelNumber_add_le {p : ℕ} (hp : 1 ≤ p) (k d : ℕ) :
    Grid.middleLevelNumber p (k + d) ≤ p ^ d * Grid.middleLevelNumber p k := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc Grid.middleLevelNumber p (k + d + 1)
        ≤ p * Grid.middleLevelNumber p (k + d) := Grid.middleLevelNumber_succ_le hp _
      _ ≤ p * (p ^ d * Grid.middleLevelNumber p k) := Nat.mul_le_mul_left p ih
      _ = p ^ (d + 1) * Grid.middleLevelNumber p k := by rw [pow_succ', mul_assoc]

end Erdos1162

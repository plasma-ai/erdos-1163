module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted recurrence for a vanishing remainder

`weighted_remainder_tendsto_zero` shows that if `total n = core n + remainder n` with nonnegative
total and remainder, `core n → 1`, and eventually
`remainder n ≤ scalar n + ∑_{m ≤ n} kernel n m · total m` with nonnegative weights, `scalar n → 0`
and row sums `∑_{m ≤ n} kernel n m → 0`, then `remainder n → 0`, even though the sum includes the
current index.
-/

public section

open Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- A vanishing weighted recurrence controls the remainder even when the sum includes
the current index. -/
theorem weighted_remainder_tendsto_zero
    {total core remainder scalar : ℕ → ℝ} {kernel : ℕ → ℕ → ℝ}
    (hpartition : ∀ n, total n = core n + remainder n)
    (htotal : ∀ n, 0 ≤ total n) (hrem : ∀ n, 0 ≤ remainder n)
    (hcore : Tendsto core atTop (𝓝 1))
    (hkernel : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (n + 1), 0 ≤ kernel n m)
    (hrec : ∀ᶠ n in atTop, remainder n ≤ scalar n +
      ∑ m ∈ Finset.range (n + 1), kernel n m * total m)
    (hscalar : Tendsto scalar atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ Finset.range (n + 1), kernel n m) atTop (𝓝 0)) :
    Tendsto remainder atTop (𝓝 0) := by
  have hforcing : Tendsto (fun n => core n + scalar n) atTop (𝓝 1) := by
    simpa using hcore.add hscalar
  have heventual : ∀ᶠ n in atTop, core n + scalar n ≤ 2 ∧
      (∑ m ∈ Finset.range (n + 1), kernel n m) ≤ 1 / 2 ∧
      (∀ m ∈ Finset.range (n + 1), 0 ≤ kernel n m) ∧
      remainder n ≤ scalar n + ∑ m ∈ Finset.range (n + 1), kernel n m * total m := by
    filter_upwards [hforcing.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
      hrow.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), hkernel, hrec]
      with n hforce hsum hpos hle
    exact ⟨hforce.le, hsum.le, hpos, hle⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp heventual
  let M : ℝ := max 4 (∑ m ∈ Finset.range N, total m)
  have hM : ∀ n, total n ≤ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · exact (Finset.single_le_sum (f := total) (fun m _ => htotal m)
          (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · obtain ⟨hforce, hsum, hpos, hle⟩ := hN n (Nat.le_of_not_gt hn)
        by_contra! hlarge
        have hprev (m : ℕ) (hm : m ∈ Finset.range (n + 1)) : total m ≤ total n := by
          rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).lt_or_eq with hm | rfl
          · exact (ih m hm).trans hlarge.le
          · exact le_rfl
        have hweighted : (∑ m ∈ Finset.range (n + 1), kernel n m * total m) ≤
            total n / 2 := by
          calc
            _ ≤ ∑ m ∈ Finset.range (n + 1), kernel n m * total n :=
              Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hprev m hm) (hpos m hm)
            _ = (∑ m ∈ Finset.range (n + 1), kernel n m) * total n := (Finset.sum_mul ..).symm
            _ ≤ (1 / 2) * total n := mul_le_mul_of_nonneg_right hsum (htotal n)
            _ = total n / 2 := by linarith
        have hn4 : total n ≤ 4 := by linarith [hpartition n]
        exact hlarge.not_ge (hn4.trans (le_max_left _ _))
  have hupper : ∀ᶠ n in atTop, remainder n ≤
      scalar n + (∑ m ∈ Finset.range (n + 1), kernel n m) * M := by
    filter_upwards [hkernel, hrec] with n hpos hle
    refine hle.trans (add_le_add le_rfl ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hM m) (hpos m hm)
  exact squeeze_zero' (Eventually.of_forall hrem) hupper (by simpa using hscalar.add (hrow.mul_const M))

end Erdos1162

module

public import Erdos1162.BenchmarkDecay
public import Erdos1162.LowIndexBudget
public import Erdos1162.LowRankUpperBound
public import Erdos1162.RemainderCount
import Erdos1162.CosetActionCount
import Erdos1162.SymmetricHomCount
import Mathlib.Data.SetLike.Fintype

/-!
# Negligibility of subgroups of low index

`card_subgroups_index_le` bounds the number of subgroups of `S_n` of index at most `M` by
`(M+1)·(M!)²`. The family with index at most `lowIndexCutoff n` has both family ratio and uniform
probability tending to zero. Under the uniform law, `index_le_degree_fraction_tendsto_zero` gives
the same limit for index at most `n`, and `highOrder_fraction_tendsto_zero` gives it for subgroups
`H` satisfying `n! ≤ lowIndexCutoff n · |H|`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Erdos1162

/-- The number of subgroups of bounded index is controlled by two permutations
of the coset space with one specified point. -/
theorem card_subgroups_index_le (n M : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // H.index ≤ M} ≤
      (M + 1) * M.factorial^2 := by
  let G := Equiv.Perm (Fin n)
  let A (m : Fin (M+1)) := {H : Subgroup G // H.index = m.val}
  let B := {H : Subgroup G // H.index ≤ M}
  let f (x : Σ m, A m) : B := ⟨x.2.1, x.2.2.trans_le (by have := x.1.isLt; omega)⟩
  have hs : Function.Surjective f := by
    rintro ⟨H, hH⟩
    exact ⟨⟨⟨H.index, by omega⟩, H, rfl⟩, rfl⟩
  calc
    _ ≤ Nat.card (Σ m, A m) := Nat.card_le_card_of_surjective f hs
    _ = ∑ m, Nat.card (A m) := Nat.card_sigma
    _ ≤ ∑ _m : Fin (M+1), M.factorial^2 := by
      apply Finset.sum_le_sum
      intro m _
      have hm : m.val ≤ M := by omega
      calc
        _ ≤ Nat.card (G →* Equiv.Perm (Fin m.val)) :=
          card_subgroups_index_eq_le_hom (G := G) m.val
        _ ≤ m.val.factorial^2 := card_monoidHom_perm_le_factorial_sq n m.val
        _ ≤ M.factorial^2 := Nat.pow_le_pow_left (Nat.factorial_le hm) 2
    _ = _ := by simp

private theorem lowIndex_ratio_tendsto_of_eventually_le (bound : ℕ → ℕ)
    (hbound : ∀ᶠ n : ℕ in atTop, bound n ≤ lowIndexCutoff n) :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H.index ≤ bound n)) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [hbound, eventually_lowIndex_budget] with n hn hbudget
  calc
    _ ≤ ((bound n + 1) * (bound n).factorial^2) * 2^n :=
      Nat.mul_le_mul_right _ (card_subgroups_index_le n (bound n))
    _ ≤ ((lowIndexCutoff n + 1)^2 * (lowIndexCutoff n).factorial^2) * 2^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul ((Nat.succ_le_succ hn).trans (by nlinarith))
        (Nat.pow_le_pow_left (Nat.factorial_le hn) 2))
    _ ≤ 2^((n/4)^2) := hbudget
    _ ≤ _ := by simpa only [Nat.div_div_eq_div_mul] using
                  pow_le_configuration_card (n/2) (decide (n%2=1))

/-- The number of subgroups below the index cutoff is negligible compared with
the exact benchmark for the total count. -/
theorem lowIndex_subgroupFamilyRatio_tendsto_zero :
    Tendsto (fun n => subgroupFamilyRatio n (fun H => H.index ≤ lowIndexCutoff n)) atTop (𝓝 0) :=
  lowIndex_ratio_tendsto_of_eventually_le _ (.of_forall fun _ => le_rfl)

/-- The probability of index at most the quadratic-over-logarithmic cutoff tends to zero. -/
theorem lowIndex_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => H.index ≤ lowIndexCutoff n)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _ lowIndex_subgroupFamilyRatio_tendsto_zero

/-- In particular, subgroups whose index is at most the degree have vanishing probability. -/
theorem index_le_degree_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => H.index ≤ n)) atTop (𝓝 0) :=
  fraction_tendsto_zero_of_subgroupFamilyRatio _
    (lowIndex_ratio_tendsto_of_eventually_le _ eventually_le_lowIndexCutoff)

/-- The same estimate bounds the upper tail of the order under the uniform law on
all subgroups of the symmetric group. -/
theorem highOrder_fraction_tendsto_zero :
    Tendsto (fun n => fraction n (fun H => n.factorial ≤ lowIndexCutoff n * Nat.card H)) atTop (𝓝 0) := by
  apply lowIndex_fraction_tendsto_zero.congr
  intro n
  apply congrArg (fraction n)
  funext H
  apply propext
  have hi : H.index * Nat.card H = n.factorial := by
    simpa only [Nat.card_perm, Nat.card_fin] using H.index_mul_card
  rw [← hi]
  exact (Nat.mul_le_mul_right_iff (Nat.card_pos (α := H))).symm

end Erdos1162

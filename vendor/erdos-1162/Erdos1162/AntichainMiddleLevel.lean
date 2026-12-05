module

public import Erdos1162.Grid
public import Mathlib.Order.Antichain

/-!
# Antichains and the width of a product of chains

In a finite ranked set with a symmetric chain decomposition, an antichain meets each chain at most
once and the middle level meets each chain exactly once. Every level of a product of nonempty finite
chains is an antichain, so its width equals the size of its middle level
(`isGreatest_card_antichain_pi_fin`). For `p ≥ 1`, `Grid.isGreatest_card_antichain` identifies the
width of `[p]^n` with `Grid.middleLevelNumber p n`, the number of words of digit sum
`n * (p - 1) / 2`.
-/

@[expose] public section

/-!
# Antichains and the middle level

An antichain of a partial order is a set of pairwise incomparable points, and the width of a
finite partial order is the largest size of an antichain. In a ranked set `(P, rk, N)` with a
symmetric chain decomposition, two points of one chain are comparable, so an antichain meets each
chain at most once, while each chain meets the middle level, of rank `N / 2`, exactly once. Hence
every antichain has at most as many points as the middle level (de Bruijn, van Ebbenhorst
Tengbergen and Kruyswijk).

In a product of chains `[ℓ 0] × ⋯ × [ℓ (r - 1)]` each level is an antichain, since two points
`x ≤ y` with equal coordinate sums are equal. So the width of a product of chains is the size of
its middle level. For the grid `[p]^n` with `p ≥ 1` this size is the middle level number
`Grid.middleLevelNumber p n`, the number of words with digit sum `n * (p - 1) / 2`, and it is
positive.
-/

namespace Erdos1162

open Finset

variable {P ι : Type*}

namespace IsSymmetricChainDecomposition

variable [PartialOrder P] [Fintype P] [Fintype ι] {rk : P → ℕ} {N : ℕ} {chain : P → ι}
  {start : ι → ℕ}

/-- In a ranked set with a symmetric chain decomposition, every antichain has at most as many
points as the middle level, of rank `N / 2`: two points of one chain are comparable, so the
antichain meets each chain at most once, and each chain has one point in the middle level. -/
theorem card_le_card_filter_rank_half (h : IsSymmetricChainDecomposition rk N chain start)
    {s : Finset P} (hs : IsAntichain (· ≤ ·) (s : Set P)) : #s ≤ #{x | rk x = N / 2} := by
  classical
  rw [h.card_filter_rank_half]
  calc
    #s = #(s.image chain) := by
      refine (card_image_of_injOn fun x hx y hy hxy => ?_).symm
      rcases le_total (rk x) (rk y) with hr | hr
      · exact hs.eq hx hy (h.le_of_rank_le hxy hr)
      · exact (hs.eq hy hx (h.le_of_rank_le hxy.symm hr)).symm
    _ ≤ Fintype.card ι := card_le_univ _

end IsSymmetricChainDecomposition

namespace HasSymmetricChainDecomposition

variable [PartialOrder P] [Fintype P] {rk : P → ℕ} {N : ℕ}

/-- In a ranked set with a symmetric chain decomposition, every antichain has at most as many
points as the middle level, of rank `N / 2`. -/
theorem card_le_card_filter_rank_half (h : HasSymmetricChainDecomposition rk N) {s : Finset P}
    (hs : IsAntichain (· ≤ ·) (s : Set P)) : #s ≤ #{x | rk x = N / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_le_card_filter_rank_half hs

/-- A nonempty ranked set with a symmetric chain decomposition has a point in its middle level,
of rank `N / 2`: the chain of any point has one there. -/
theorem card_filter_rank_half_pos [Nonempty P] (h : HasSymmetricChainDecomposition rk N) :
    0 < #{x | rk x = N / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  obtain ⟨y, -, hy⟩ := (h.existsUnique_rank_half (chain (Classical.arbitrary P))).exists
  exact card_pos.mpr ⟨y, (mem_filter_univ y).mpr hy⟩

end HasSymmetricChainDecomposition

/-! ### Products of chains -/

/-- In a product of chains `[ℓ 0] × ⋯ × [ℓ (r - 1)]`, each level, the set of points with a given
coordinate sum `t`, is an antichain: if `x ≤ y` coordinatewise and the coordinate sums agree,
then `x = y`. -/
theorem isAntichain_level_pi_fin {r : ℕ} (ℓ : Fin r → ℕ) (t : ℕ) :
    IsAntichain (· ≤ ·) {x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = t} := by
  intro x hx y hy hne
  change ¬x ≤ y
  intro hxy
  rw [Set.mem_ofPred_eq] at hx hy
  have hle : ∀ i ∈ (univ : Finset (Fin r)), (x i : ℕ) ≤ y i := fun i _ =>
    Fin.le_iff_val_le_val.mp (hxy i)
  have heq := (sum_eq_sum_iff_of_le hle).mp (hx.trans hy.symm)
  exact hne (funext fun i => Fin.ext (heq i (mem_univ i)))

/-- The width of a product of chains `[ℓ 0] × ⋯ × [ℓ (r - 1)]` with all `ℓ i ≥ 1`, the largest
size of an antichain, is the size of its middle level: the number of points with coordinate sum
`(∑ i, (ℓ i - 1)) / 2`. -/
theorem isGreatest_card_antichain_pi_fin {r : ℕ} (ℓ : Fin r → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    IsGreatest
      {k | ∃ s : Finset ((i : Fin r) → Fin (ℓ i)),
        IsAntichain (· ≤ ·) (s : Set ((i : Fin r) → Fin (ℓ i))) ∧ #s = k}
      #{x : (i : Fin r) → Fin (ℓ i) | ∑ i, (x i : ℕ) = (∑ i, (ℓ i - 1)) / 2} := by
  refine ⟨⟨_, ?_, rfl⟩, ?_⟩
  · rw [coe_filter_univ]
    exact isAntichain_level_pi_fin ℓ _
  · rintro _ ⟨s, hs, rfl⟩
    exact (hasSymmetricChainDecomposition_pi_fin ℓ hℓ).card_le_card_filter_rank_half hs

/-! ### The grid -/

namespace Grid

variable {p n : ℕ}

/-- The middle level number `M(p, n)` of the grid: the number of words of `[p]^n` whose digit sum
is the middle rank `n * (p - 1) / 2`. Since `p - 1` is truncated, `M(0, 0) = 1` and `M(0, n) = 0`
for `n ≥ 1`. -/
def middleLevelNumber (p n : ℕ) : ℕ :=
  #{w : Grid p n | digitSum w = n * (p - 1) / 2}

/-- The middle level number `M(p, n)` is the number of words of `[p]^n` with digit sum
`n * (p - 1) / 2`. -/
theorem middleLevelNumber_def (p n : ℕ) :
    middleLevelNumber p n = #{w : Grid p n | digitSum w = n * (p - 1) / 2} :=
  rfl

/-- The grid `[p]^0` has one word, the empty word, and it lies in the middle level:
`M(p, 0) = 1`. -/
@[simp]
theorem middleLevelNumber_zero_right (p : ℕ) : middleLevelNumber p 0 = 1 := by
  rw [middleLevelNumber_def, filter_true_of_mem fun w _ => by simp, card_univ, card, pow_zero]

/-- The grid `[0]^(n + 1)` is empty, so `M(0, n + 1) = 0`. -/
@[simp]
theorem middleLevelNumber_zero_succ (n : ℕ) : middleLevelNumber 0 (n + 1) = 0 := by
  rw [middleLevelNumber_def, card_eq_zero, filter_eq_empty_iff]
  exact fun w => (w 0).elim0

/-- For `p ≥ 1`, every antichain of `[p]^n` under the digitwise order has at most `M(p, n)`
words. -/
theorem card_le_middleLevelNumber (hp : 1 ≤ p) {s : Finset (Grid p n)}
    (hs : IsAntichain (· ≤ ·) (s : Set (Grid p n))) : #s ≤ middleLevelNumber p n :=
  (hasSymmetricChainDecomposition hp n).card_le_card_filter_rank_half hs

/-- For `p ≥ 1`, the middle level number `M(p, n)` is the width of `[p]^n` under the digitwise
order, the largest size of an antichain. -/
theorem isGreatest_card_antichain (hp : 1 ≤ p) (n : ℕ) :
    IsGreatest {k | ∃ s : Finset (Grid p n), IsAntichain (· ≤ ·) (s : Set (Grid p n)) ∧ #s = k}
      (middleLevelNumber p n) := by
  refine ⟨⟨_, ?_, rfl⟩, ?_⟩
  · rw [coe_filter_univ]
    exact isAntichain_level_pi_fin (fun _ => p) _
  · rintro _ ⟨s, hs, rfl⟩
    exact card_le_middleLevelNumber hp hs

/-- For `p ≥ 1`, the middle level of `[p]^n` is nonempty: `M(p, n) ≥ 1`. -/
theorem middleLevelNumber_pos (hp : 1 ≤ p) (n : ℕ) : 0 < middleLevelNumber p n := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact (hasSymmetricChainDecomposition hp n).card_filter_rank_half_pos

end Grid

end Erdos1162

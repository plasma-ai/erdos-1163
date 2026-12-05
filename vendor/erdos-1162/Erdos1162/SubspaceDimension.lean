module

public import Erdos1162.SubspaceCount
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of the dimension of a random binary subspace

`subspaceDimensionTail R w` is the probability that the dimension of a uniformly chosen subspace of
`𝔽₂^R` differs from `R/2` by at least `w`. The rank counts at least double at each step toward the
nearest central rank, giving `subspaceDimensionTail R m ≤ 4 · 2^(-m)` for every natural `m`,
uniformly in `R` (`subspaceDimension_tail_le`). The tail tends to zero along any sequence of window
widths tending to infinity (`subspaceDimensionTail_tendsto`).
-/

@[expose] public section

namespace Erdos1162

private theorem twice_rankCount_le_right (R k : ℕ) (hk : k < R / 2) :
    2 * binaryRankCount R k ≤ binaryRankCount R (k + 1) := by
  have h := binaryRankCount_succ R k (by omega)
  have hn := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 1 + 1 ≤ R - k by omega)
  have ha : 2 ≤ 2 ^ (k + 1) := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega))
  rw [pow_succ] at hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (k + 1) - 1 by omega)
  rw [h]
  calc
    2 * binaryRankCount R k * (2 ^ (k + 1) - 1) =
        binaryRankCount R k * (2 * (2 ^ (k + 1) - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem twice_rankCount_le_left (R k : ℕ) (hmid : R - R / 2 ≤ k) (hk : k < R) :
    2 * binaryRankCount R (k + 1) ≤ binaryRankCount R k := by
  have h := binaryRankCount_succ R k hk
  have hn := Nat.pow_le_pow_right (n := 2) (by decide) (show R - k + 1 ≤ k + 1 by omega)
  have ha : 2 ≤ 2 ^ (R - k) := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega))
  rw [pow_succ] at hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (R - k) - 1 by omega)
  rw [← h]
  calc
    2 * binaryRankCount R (k + 1) * (2 ^ (R - k) - 1) =
        binaryRankCount R (k + 1) * (2 * (2 ^ (R - k) - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem sum_lower_rank_tail_le (f : ℕ → ℕ) (R l m : ℕ) (hl : l ≤ R)
    (hg : ∀ k < l, 2 * f k ≤ f (k + 1)) :
    2 ^ m * (∑ k ∈ Finset.range (R + 1), if k + m ≤ l then f k else 0) ≤
      2 * f l := by
  by_cases hm : m ≤ l
  · have hfil : (Finset.range (R + 1)).filter (fun k => k + m ≤ l) =
        Finset.range (l - m + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hsum (j : ℕ) (hj : j ≤ l) : ∑ k ∈ Finset.range (j + 1), f k ≤ 2 * f j := by
      induction j with
      | zero => simp; omega
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have := ih (by omega)
        have := hg j (by omega)
        omega
    have hpow (j d : ℕ) (hd : j + d ≤ l) : 2 ^ d * f j ≤ f (j + d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, mul_right_comm, ← Nat.add_assoc]
        have := ih (by omega)
        have := hg (j + d) (by omega)
        omega
    rw [← Finset.sum_filter, hfil]
    calc
      _ ≤ 2 ^ m * (2 * f (l - m)) := Nat.mul_le_mul_left _ (hsum _ (by omega))
      _ = 2 * (2 ^ m * f (l - m)) := by ac_rfl
      _ ≤ 2 * f l := by
        apply Nat.mul_le_mul_left
        simpa [Nat.sub_add_cancel hm] using hpow (l - m) m (by omega)
  · have he (k : ℕ) : ¬ k + m ≤ l := by omega
    simp [he]

/-- Doubling toward the two central ranks bounds both tails by geometric decay. -/
private theorem sum_rank_tails_le (f : ℕ → ℕ) (R m : ℕ)
    (hlo : ∀ k < R / 2, 2 * f k ≤ f (k + 1))
    (hhi : ∀ k, R - R / 2 ≤ k → k < R → 2 * f (k + 1) ≤ f k) :
    2 ^ m * (∑ k ∈ (Finset.range (R + 1)).filter
        (fun k => k + m ≤ R / 2 ∨ R - R / 2 + m ≤ k), f k) ≤
      2 * (f (R / 2) + f (R - R / 2)) := by
  have hloSum := sum_lower_rank_tail_le f R (R / 2) m (by omega) hlo
  have hrev (k : ℕ) (hk : k < R / 2) : 2 * f (R - k) ≤ f (R - (k + 1)) := by
    have := hhi (R - (k + 1)) (by omega) (by omega)
    rwa [show R - (k + 1) + 1 = R - k by omega] at this
  have hhiSum := sum_lower_rank_tail_le (fun k => f (R - k)) R (R / 2) m (by omega) hrev
  have hreflect : (∑ k ∈ Finset.range (R + 1),
        if R - R / 2 + m ≤ k then f k else 0) =
      ∑ k ∈ Finset.range (R + 1), if k + m ≤ R / 2 then f (R - k) else 0 := by
    rw [← Finset.sum_range_reflect (fun k => if R - R / 2 + m ≤ k then f k else 0)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp only [Nat.add_one_sub_one]
    by_cases h : k + m ≤ R / 2
    · simp [h, show R - R / 2 + m ≤ R - k by omega]
    · simp [h, show ¬ R - R / 2 + m ≤ R - k by omega]
  rw [← hreflect] at hhiSum
  rw [Finset.sum_filter]
  calc
    _ ≤ 2 ^ m * (∑ k ∈ Finset.range (R + 1),
          ((if k + m ≤ R / 2 then f k else 0) +
          (if R - R / 2 + m ≤ k then f k else 0))) := by
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hloSum hhiSum

/-- Probability that a uniformly drawn binary subspace has dimension at least
`w` away from half the ambient dimension. -/
noncomputable def subspaceDimensionTail (R : ℕ) (w : ℝ) : ℝ :=
  (Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
    w ≤ |(Module.finrank (ZMod 2) S : ℝ) - (R : ℝ) / 2|} : ℝ) /
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))

/-- The centered dimension has a geometric tail uniformly in the ambient rank. -/
theorem subspaceDimension_tail_le (R m : ℕ) :
    subspaceDimensionTail R m ≤ 4 * (1 / 2 : ℝ) ^ m := by
  classical
  let V := Submodule (ZMod 2) (Fin R → ZMod 2)
  let tail (k : ℕ) := k + m ≤ R / 2 ∨ R - R / 2 + m ≤ k
  have htail (k : ℕ) (h : (m : ℝ) ≤ |(k : ℝ) - R / 2|) : tail k := by
    rcases le_abs.mp h with hu | hl
    · right
      have hu' : (R : ℝ) + 2 * m ≤ 2 * k := by linarith
      have : R + 2 * m ≤ 2 * k := by exact_mod_cast hu'
      omega
    · left
      have hl' : 2 * (k : ℝ) + 2 * m ≤ R := by linarith
      have : 2 * k + 2 * m ≤ R := by exact_mod_cast hl'
      omega
  have ha := Nat.card_le_card_of_injective
    (fun S : {S : V // (m : ℝ) ≤ |(Module.finrank (ZMod 2) S : ℝ) - R / 2|} =>
      (⟨S.1, htail _ S.2⟩ : {S : V // tail (Module.finrank (ZMod 2) S)}))
    (by intro a b h; exact Subtype.ext (Subtype.mk.inj h))
  have hc (k) : binaryRankCount R k ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hb := sum_rank_tails_le (binaryRankCount R) R m (twice_rankCount_le_right R)
    (twice_rankCount_le_left R)
  rw [← card_binarySubspace_rank_event R tail] at hb
  have hf := (Nat.mul_le_mul_left (2 ^ m) ha).trans hb
  have hg : 2 ^ m * Nat.card {S : V //
      (m : ℝ) ≤ |(Module.finrank (ZMod 2) S : ℝ) - R / 2|} ≤ 4 * Nat.card V := by
    linarith [hc (R / 2), hc (R - R / 2)]
  have hpos : 0 < (Nat.card V : ℝ) := by exact_mod_cast (Nat.card_pos (α := V))
  unfold subspaceDimensionTail
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ hpos (by positivity)]
  have := Nat.cast_le (α := ℝ).mpr hg
  push_cast at this
  simpa only [mul_comm] using this

open Filter Topology

/-- Every diverging window captures the dimension of a uniformly sampled
binary subspace with probability tending to one. -/
theorem subspaceDimensionTail_tendsto (rank : ℕ → ℕ) (scale : ℕ → ℝ)
    (hs : Tendsto scale atTop atTop) :
    Tendsto (fun n => subspaceDimensionTail (rank n) (scale n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro n
    exact ha.trans_le (by unfold subspaceDimensionTail; positivity)
  · intro b hb
    have hz : Tendsto (fun m : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
    obtain ⟨m, hm⟩ := (hz.eventually_lt_const hb).exists
    filter_upwards [hs.eventually_ge_atTop (m : ℝ)] with n hn
    apply lt_of_le_of_lt _ ((subspaceDimension_tail_le (rank n) m).trans_lt hm)
    unfold subspaceDimensionTail
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact Nat.card_le_card_of_injective
      (fun S => ⟨S.1, hn.trans S.2⟩) (by intro x y h; exact Subtype.ext (Subtype.mk.inj h))

end Erdos1162

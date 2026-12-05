module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic sums of logarithmic shell counts

Bounds `log (choose (m + k) k)` by `(m + k) x - k log x` for any weight `x > 0`
(`log_choose_le_of_weight`). For fixed `A, B > 0` there is `C > 0` such that, if the dimension on
shell `j` is at most `A * b * 2 ^ j / 2 ^ J` and the budget at most `B * b * 2 ^ J / 2 ^ j`, growing
in opposite dyadic directions from the center `J`, the logarithmic shell counts sum to at most
`C * b` for every scale `b > 0` (`sum_log_choose_le_of_dyadic_bounds`).
-/

public section

namespace Erdos1163

/-- Bound a binomial coefficient using a positive weight in the binomial expansion. -/
theorem log_choose_le_of_weight (m k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.log ((m + k).choose k : ℝ) ≤ (m + k) * x - k * Real.log x := by
  have hchoose : (0 : ℝ) < (m + k).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k m)
  have hterm : ((m + k).choose k : ℝ) * x ^ k ≤ (1 + x) ^ (m + k) := by
    rw [add_comm 1 x, add_pow]
    simpa only [one_pow, mul_one, mul_comm] using
      (Finset.single_le_sum
        (f := fun i => x ^ i * (1 : ℝ) ^ (m + k - i) * ((m + k).choose i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left k m))))
  have hlog := Real.log_le_log (mul_pos hchoose (pow_pos hx _)) hterm
  rw [Real.log_mul hchoose.ne' (pow_pos hx _).ne', Real.log_pow, Real.log_pow,
    Nat.cast_add] at hlog
  have hlog_bound : Real.log (1 + x) ≤ x := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)
  linarith only [hlog, mul_le_mul_of_nonneg_left hlog_bound
    (show (0 : ℝ) ≤ m + k by positivity)]

private noncomputable def shellEnvelope (d : ℕ) : ℝ := (1 + 2 * (d : ℝ)) * (1 / 2) ^ d

private theorem shellEnvelope_nonneg (d : ℕ) : 0 ≤ shellEnvelope d := by
  unfold shellEnvelope
  positivity

private theorem log_choose_le_of_geometric_bounds {A B b : ℝ}
    (hA : 0 < A) (hb : 0 < b) {d m k : ℕ}
    (hm : (m : ℝ) ≤ A * b / (1 / 2) ^ d) (hk : (k : ℝ) ≤ B * b * (1 / 2) ^ d) :
    Real.log ((m + k).choose k : ℝ) ≤ (A + B) * b * shellEnvelope d := by
  let z : ℝ := (1 / 2) ^ d
  have hz : 0 < z := by positivity
  have hz1 : z ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz.le hz1
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at hlog2
  have hlog : -Real.log (z ^ 2) ≤ 2 * (d : ℝ) := by
    dsimp only [z]
    rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one,
      zero_sub]
    calc
      _ = 2 * (d : ℝ) * Real.log 2 := by ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 2 * (d : ℝ))
  have hm' : (m : ℝ) * z ^ 2 ≤ A * b * z := by
    calc
      _ ≤ (A * b / z) * z ^ 2 := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by field_simp
  have hk' : (k : ℝ) * z ^ 2 ≤ B * b * z :=
    (mul_le_of_le_one_right (Nat.cast_nonneg k) hz2).trans hk
  have hlog_term : -(k : ℝ) * Real.log (z ^ 2) ≤ (B * b * z) * (2 * (d : ℝ)) := by
    rw [neg_mul, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right hk (by positivity))
  calc
    _ ≤ (m + k) * z ^ 2 - k * Real.log (z ^ 2) := log_choose_le_of_weight m k (by positivity)
    _ ≤ A * b * z + B * b * z + (B * b * z) * (2 * (d : ℝ)) := by
      linarith only [hm', hk', hlog_term]
    _ ≤ A * b * z + B * b * z + ((A + B) * b * z) * (2 * (d : ℝ)) := by
      refine add_le_add le_rfl ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hb.le) hz.le
    _ = _ := by dsimp only [shellEnvelope, z]; ring

private theorem log_choose_le_of_ordered_dyadic_bounds {A B b : ℝ}
    (hA : 0 < A) (hb : 0 < b) {J j m k : ℕ} (hj : J ≤ j)
    (hm : (m : ℝ) ≤ A * b * (2 : ℝ) ^ j / (2 : ℝ) ^ J)
    (hk : (k : ℝ) ≤ B * b * (2 : ℝ) ^ J / (2 : ℝ) ^ j) :
    Real.log ((m + k).choose k : ℝ) ≤ (A + B) * b * shellEnvelope (j - J) := by
  have hpow : (2 : ℝ) ^ j = 2 ^ J * 2 ^ (j - J) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hhalf : (1 / 2 : ℝ) ^ (j - J) = 1 / (2 : ℝ) ^ (j - J) := by
    rw [div_pow, one_pow]
  apply log_choose_le_of_geometric_bounds hA hb
  · refine hm.trans_eq ?_
    rw [hpow, hhalf]
    field_simp
  · refine hk.trans_eq ?_
    rw [hpow, hhalf]
    field_simp

private theorem summable_shellEnvelope : Summable shellEnvelope := by
  have hnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hgeom := summable_geometric_of_norm_lt_one hnorm
  have hweighted := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hfun : shellEnvelope = fun d : ℕ => (1 / 2 : ℝ) ^ d + 2 * ((d : ℝ) ^ 1 * (1 / 2) ^ d) := by
    funext d
    simp [shellEnvelope, add_mul, mul_assoc]
  rw [hfun]
  exact hgeom.add (hweighted.mul_left 2)

/-- If the dimension of the valuation list and its budget grow in opposite
dyadic directions, the sum of the logarithmic shell counts is linear in the
common scale at the center. -/
theorem sum_log_choose_le_of_dyadic_bounds {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (J : ℕ) (M K : ℕ → ℕ) {b : ℝ}, 0 < b →
      (∀ j ∈ s, (M j : ℝ) ≤ A * b * (2 : ℝ) ^ j / (2 : ℝ) ^ J) →
      (∀ j ∈ s, (K j : ℝ) ≤ B * b * (2 : ℝ) ^ J / (2 : ℝ) ^ j) →
      (∑ j ∈ s, Real.log ((M j + K j).choose (K j) : ℝ)) ≤ C * b := by
  let S := ∑' d : ℕ, shellEnvelope d
  have hS : 1 ≤ S := by
    simpa [S, shellEnvelope] using summable_shellEnvelope.sum_le_tsum ({0} : Finset ℕ)
      (fun d _ => shellEnvelope_nonneg d)
  refine ⟨2 * (A + B) * S, by positivity, ?_⟩
  intro s J M K b hb hM hK
  let f (j : ℕ) := Real.log ((M j + K j).choose (K j) : ℝ)
  have bound (t : Finset ℕ) (e : ℕ → ℕ) (he : Set.InjOn e ↑t)
      (ht : ∀ j ∈ t, f j ≤ (A + B) * b * shellEnvelope (e j)) :
      (∑ j ∈ t, f j) ≤ (A + B) * b * S := by
    calc
      _ ≤ ∑ j ∈ t, (A + B) * b * shellEnvelope (e j) := Finset.sum_le_sum ht
      _ = (A + B) * b * ∑ d ∈ t.image e, shellEnvelope d := by
        rw [Finset.mul_sum, Finset.sum_image he]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (summable_shellEnvelope.sum_le_tsum _ (fun d _ => shellEnvelope_nonneg d)) (by positivity)
  have hright : (∑ j ∈ s.filter (J ≤ ·), f j) ≤ (A + B) * b * S := by
    apply bound _ (· - J)
    · intro i hi j hj he
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change i - J = j - J at he
      omega
    · intro j hj
      obtain ⟨hjs, hjJ⟩ := Finset.mem_filter.mp hj
      exact log_choose_le_of_ordered_dyadic_bounds hA hb hjJ (hM j hjs) (hK j hjs)
  have hleft : (∑ j ∈ s.filter (fun j => ¬ J ≤ j), f j) ≤ (A + B) * b * S := by
    apply bound _ (J - ·)
    · intro i hi j hj he
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change J - i = J - j at he
      omega
    · intro j hj
      obtain ⟨hjs, hjJ⟩ := Finset.mem_filter.mp hj
      have h := log_choose_le_of_ordered_dyadic_bounds hB hb
        (Nat.le_of_lt (Nat.lt_of_not_ge hjJ)) (hK j hjs) (hM j hjs)
      change Real.log ((M j + K j).choose (K j) : ℝ) ≤ _
      rw [← Nat.choose_symm_add, add_comm (M j) (K j), add_comm A B]
      exact h
  change (∑ j ∈ s, f j) ≤ _
  calc
    _ = (∑ j ∈ s.filter (J ≤ ·), f j) + (∑ j ∈ s.filter (fun j => ¬ J ≤ j), f j) :=
      (Finset.sum_filter_add_sum_filter_not s (J ≤ ·) f).symm
    _ ≤ (A + B) * b * S + (A + B) * b * S := add_le_add hright hleft
    _ = _ := by ring

end Erdos1163

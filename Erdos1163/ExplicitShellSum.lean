module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Sum
import Erdos1163.OrderShellScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit constant for dyadic shell sums

For `0 < U ≤ 2V`, suppose the dimension `M j` and budget `K j` on each shell in a finite set satisfy
`M j ≤ U * 2^j` and `K j ≤ V / 2^j`. Then the sum of `log (choose (M j + K j) (K j))` is at most
`(3√2/2) * (8/7 + 5 log 2) * √(U*V)` (`sum_log_choose_le_of_dyadic_product_bounds`). The proof
chooses `J` with `2^J ≤ √(2V/U) < 2^(J+1)` and uses weight `4^(−k)` at distance `k = |j − J|`.
-/

public section

namespace Erdos1163

/-- Bound a binomial coefficient by one weighted term of the binomial expansion,
keeping the exact logarithms of both factors. -/
theorem log_choose_le_of_split_weight (m k : ℕ) {w : ℝ} (hw : 0 < w) :
    Real.log ((m + k).choose k : ℝ) ≤ m * Real.log (1 + w) + k * Real.log (1 + w⁻¹) := by
  have hchoose : (0 : ℝ) < (m + k).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left k m)
  have hterm : ((m + k).choose k : ℝ) * w ^ k ≤ (1 + w) ^ (m + k) := by
    rw [add_comm 1 w, add_pow]
    simpa only [one_pow, mul_one, mul_comm] using
      (Finset.single_le_sum
        (f := fun i => w ^ i * (1 : ℝ) ^ (m + k - i) * ((m + k).choose i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left k m))))
  have hlog := Real.log_le_log (mul_pos hchoose (pow_pos hw _)) hterm
  rw [Real.log_mul hchoose.ne' (pow_pos hw _).ne', Real.log_pow, Real.log_pow,
    Nat.cast_add] at hlog
  have hsplit : Real.log (1 + w⁻¹) = Real.log (1 + w) - Real.log w := by
    rw [← Real.log_div (by positivity) hw.ne']
    congr 1
    field_simp
    ring
  rw [hsplit]
  linarith only [hlog]

/-- The central shell uses the balanced weight one. -/
private theorem log_choose_le_of_center {q σ : ℝ} {m l : ℕ}
    (hm : (m : ℝ) ≤ q * σ) (hl : (l : ℝ) ≤ q * σ⁻¹) :
    Real.log ((m + l).choose l : ℝ) ≤ (q * σ + q * σ⁻¹) * Real.log 2 := by
  have h := log_choose_le_of_split_weight m l (w := 1) one_pos
  rw [inv_one, one_add_one_eq_two] at h
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ m * Real.log 2 + l * Real.log 2 := h
    _ ≤ (q * σ) * Real.log 2 + (q * σ⁻¹) * Real.log 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hm h2) (mul_le_mul_of_nonneg_right hl h2)
    _ = _ := by ring

/-- A shell `k` steps from the center uses the weight `4⁻ᵏ`. -/
private theorem log_choose_le_of_dyadic_step {q σ : ℝ} (hq : 0 ≤ q) (hσ : 0 < σ)
    (k m l : ℕ) (hm : (m : ℝ) ≤ q * σ * 2 ^ k) (hl : (l : ℝ) ≤ q * σ⁻¹ * (1 / 2) ^ k) :
    Real.log ((m + l).choose l : ℝ) ≤
      q * σ * (1 / 2) ^ k + q * σ⁻¹ * (2 * Real.log 2 * k * (1 / 2) ^ k + (1 / 8) ^ k) := by
  let w : ℝ := (1 / 4) ^ k
  have hw : 0 < w := by positivity
  have hwinv : 0 < w⁻¹ := inv_pos.mpr hw
  have hlog₁ : Real.log (1 + w) ≤ w := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + w by linarith)]
  have hlog₁₀ : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have hlog₂₀ : 0 ≤ Real.log (1 + w⁻¹) := Real.log_nonneg (by linarith)
  have hlog₂ : Real.log (1 + w⁻¹) ≤ 2 * Real.log 2 * k + w := by
    have heq : 1 + w⁻¹ = w⁻¹ * (1 + w) := by
      field_simp
      ring
    have hquarter : Real.log w⁻¹ = 2 * Real.log 2 * k := by
      rw [Real.log_inv, Real.log_pow, one_div, Real.log_inv,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [heq, Real.log_mul hwinv.ne' (by linarith), hquarter]
    linarith only [hlog₁]
  have e₁ : (2 : ℝ) ^ k * (1 / 4) ^ k = (1 / 2) ^ k := by
    rw [← mul_pow]
    norm_num
  have e₂ : (1 / 2 : ℝ) ^ k * (1 / 4) ^ k = (1 / 8) ^ k := by
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ m * Real.log (1 + w) + l * Real.log (1 + w⁻¹) := log_choose_le_of_split_weight m l hw
    _ ≤ (q * σ * 2 ^ k) * w + (q * σ⁻¹ * (1 / 2) ^ k) * (2 * Real.log 2 * k + w) :=
      add_le_add (mul_le_mul hm hlog₁ hlog₁₀ (by positivity))
        (mul_le_mul hl hlog₂ hlog₂₀ (by positivity))
    _ = _ := by
      linear_combination (q * σ) * e₁ + (q * σ⁻¹) * e₂

private theorem sum_le_of_forall_range_sum_le {f : ℕ → ℝ} {c : ℝ} (hf : ∀ i, 0 ≤ f i)
    (hc : ∀ N, ∑ i ∈ Finset.range N, f i ≤ c) (T : Finset ℕ) :
    ∑ i ∈ T, f i ≤ c := by
  have hsub : T ⊆ Finset.range (T.sup id + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf i)).trans (hc _)

private theorem sum_half_pow_succ_le (T : Finset ℕ) :
    ∑ i ∈ T, (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
  apply sum_le_of_forall_range_sum_le (fun i => by positivity)
  intro N
  have h : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) = 1 - (1 / 2) ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  linarith only [show (0 : ℝ) ≤ (1 / 2) ^ N by positivity]

private theorem sum_succ_mul_half_pow_succ_le (T : Finset ℕ) :
    ∑ i ∈ T, ((i : ℝ) + 1) * (1 / 2) ^ (i + 1) ≤ 2 := by
  apply sum_le_of_forall_range_sum_le (fun i => by positivity)
  intro N
  have h : ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * (1 / 2) ^ (i + 1) =
      2 - ((N : ℝ) + 2) * (1 / 2) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [h]
  linarith only [show (0 : ℝ) ≤ ((N : ℝ) + 2) * (1 / 2) ^ N by positivity]

private theorem sum_eighth_pow_succ_le (T : Finset ℕ) :
    ∑ i ∈ T, (1 / 8 : ℝ) ^ (i + 1) ≤ 1 / 7 := by
  apply sum_le_of_forall_range_sum_le (fun i => by positivity)
  intro N
  have h : ∑ i ∈ Finset.range N, (1 / 8 : ℝ) ^ (i + 1) = (1 - (1 / 8) ^ N) / 7 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  linarith only [show (0 : ℝ) ≤ (1 / 8) ^ N by positivity]

/-- The shells on one side of the center contribute a geometric series. -/
private theorem sum_dyadic_steps_le {q σ : ℝ} (hq : 0 ≤ q) (hσ : 0 < σ) (T : Finset ℕ) :
    ∑ i ∈ T, (q * σ * (1 / 2) ^ (i + 1) + q * σ⁻¹ *
      (2 * Real.log 2 * ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ (i + 1) + (1 / 8) ^ (i + 1))) ≤
      q * σ + q * σ⁻¹ * (4 * Real.log 2 + 1 / 7) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₁ := sum_half_pow_succ_le T
  have h₂ := sum_succ_mul_half_pow_succ_le T
  have h₃ := sum_eighth_pow_succ_le T
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hsum : ∑ i ∈ T, 2 * Real.log 2 * ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ (i + 1) =
      2 * Real.log 2 * ∑ i ∈ T, ((i : ℝ) + 1) * (1 / 2) ^ (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [hsum]
  have hqσ : 0 ≤ q * σ := by positivity
  have hqσ' : 0 ≤ q * σ⁻¹ := by positivity
  calc
    _ ≤ q * σ * 1 + q * σ⁻¹ * (2 * Real.log 2 * 2 + 1 / 7) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hqσ) (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₃) hqσ')
    _ = _ := by ring

/-- If the dimension on shell `j` is at most `U * 2 ^ j` and the budget is at most
`V / 2 ^ j`, the logarithmic shell counts sum to at most a fixed multiple of
`√(U * V)`. Each shell uses the weight `4⁻ᵏ`, where `k` is its signed distance
from the dyadic center of the ratio `V / U`. -/
theorem sum_log_choose_le_of_dyadic_product_bounds {U V : ℝ} (hU : 0 < U) (hUV : U ≤ 2 * V)
    (s : Finset ℕ) (M K : ℕ → ℕ)
    (hM : ∀ j ∈ s, (M j : ℝ) ≤ U * 2 ^ j) (hK : ∀ j ∈ s, (K j : ℝ) ≤ V / 2 ^ j) :
    ∑ j ∈ s, Real.log ((M j + K j).choose (K j) : ℝ) ≤
      3 * Real.sqrt 2 / 2 * (8 / 7 + 5 * Real.log 2) * Real.sqrt (U * V) := by
  classical
  have hV : 0 < V := by linarith
  let a := Real.sqrt U
  let c := Real.sqrt V
  have ha : 0 < a := Real.sqrt_pos.mpr hU
  have hc : 0 < c := Real.sqrt_pos.mpr hV
  have hUa : U = a ^ 2 := (Real.sq_sqrt hU.le).symm
  have hVc : V = c ^ 2 := (Real.sq_sqrt hV.le).symm
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hY : 1 ≤ Real.sqrt 2 * c / a := by
    rw [le_div_iff₀ ha, one_mul, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hUV
  obtain ⟨J, hJlo, hJhi⟩ := exists_dyadic_cutoff hY
  let q := a * c
  let σ := a / c * 2 ^ J
  have hq : 0 ≤ q := by positivity
  have hσ : 0 < σ := by positivity
  have hσhi : σ ≤ Real.sqrt 2 := by
    calc
      σ ≤ a / c * (Real.sqrt 2 * c / a) := mul_le_mul_of_nonneg_left hJlo (by positivity)
      _ = _ := by field_simp
  have hσlo : Real.sqrt 2 ≤ 2 * σ := by
    have h : Real.sqrt 2 * c / a ≤ 2 * 2 ^ J := by
      rw [← pow_succ']
      exact hJhi.le
    calc
      Real.sqrt 2 = a / c * (Real.sqrt 2 * c / a) := by field_simp
      _ ≤ a / c * (2 * 2 ^ J) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hσsum : σ + σ⁻¹ ≤ 3 * Real.sqrt 2 / 2 := by
    rw [← sub_nonneg]
    have hprod : 0 ≤ (Real.sqrt 2 - σ) * (2 * σ - Real.sqrt 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hσ' : σ⁻¹ = 1 / σ := inv_eq_one_div σ
    have hkey : 3 * Real.sqrt 2 / 2 - (σ + σ⁻¹) =
        (Real.sqrt 2 - σ) * (2 * σ - Real.sqrt 2) / (2 * σ) := by
      rw [hσ']
      field_simp
      nlinarith [hr2]
    rw [hkey]
    positivity
  have hsqrt : Real.sqrt (U * V) = q := Real.sqrt_mul hU.le V
  have hMq (j : ℕ) (hj : j ∈ s) : (M j : ℝ) ≤ q * σ * (2 ^ j / 2 ^ J) := by
    refine (hM j hj).trans_eq ?_
    rw [hUa]
    dsimp only [q, σ]
    field_simp
  have hKq (j : ℕ) (hj : j ∈ s) : (K j : ℝ) ≤ q * σ⁻¹ * (2 ^ J / 2 ^ j) := by
    refine (hK j hj).trans_eq ?_
    rw [hVc]
    dsimp only [q, σ]
    field_simp
  let f (j : ℕ) := Real.log ((M j + K j).choose (K j) : ℝ)
  let g (i : ℕ) : ℝ := q * σ * (1 / 2) ^ (i + 1) +
    q * σ⁻¹ * (2 * Real.log 2 * ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ (i + 1) + (1 / 8) ^ (i + 1))
  let g' (i : ℕ) : ℝ := q * σ⁻¹ * (1 / 2) ^ (i + 1) +
    q * σ * (2 * Real.log 2 * ((i + 1 : ℕ) : ℝ) * (1 / 2) ^ (i + 1) + (1 / 8) ^ (i + 1))
  let right := s.filter (J < ·)
  let rest := s.filter (fun j => ¬ J < j)
  let left := rest.filter (· < J)
  let center := rest.filter (fun j => ¬ j < J)
  have hright : ∑ j ∈ right, f j ≤ q * σ + q * σ⁻¹ * (4 * Real.log 2 + 1 / 7) := by
    have hinj : Set.InjOn (fun j => j - J - 1) ↑right := by
      intro i hi j hj he
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change i - J - 1 = j - J - 1 at he
      omega
    calc
      _ ≤ ∑ j ∈ right, g (j - J - 1) := Finset.sum_le_sum fun j hj => by
        obtain ⟨hjs, hJj⟩ := Finset.mem_filter.mp hj
        have hk : j - J - 1 + 1 = j - J := by omega
        have hpow : (2 : ℝ) ^ j / 2 ^ J = 2 ^ (j - J) := (pow_sub₀ _ two_ne_zero hJj.le).symm
        have hpow' : (2 : ℝ) ^ J / 2 ^ j = (1 / 2) ^ (j - J) := by
          rw [one_div_pow, ← hpow, one_div_div]
        change f j ≤ g (j - J - 1)
        dsimp only [f, g]
        rw [hk]
        exact log_choose_le_of_dyadic_step hq hσ (j - J) (M j) (K j)
          ((hMq j hjs).trans_eq (by rw [hpow])) ((hKq j hjs).trans_eq (by rw [hpow']))
      _ = ∑ i ∈ right.image (fun j => j - J - 1), g i := (Finset.sum_image hinj).symm
      _ ≤ _ := sum_dyadic_steps_le hq hσ _
  have hleft : ∑ j ∈ left, f j ≤ q * σ⁻¹ + q * σ * (4 * Real.log 2 + 1 / 7) := by
    have hinj : Set.InjOn (fun j => J - j - 1) ↑left := by
      intro i hi j hj he
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      change J - i - 1 = J - j - 1 at he
      omega
    calc
      _ ≤ ∑ j ∈ left, g' (J - j - 1) := Finset.sum_le_sum fun j hj => by
        obtain ⟨hjr, hjJ⟩ := Finset.mem_filter.mp hj
        have hjs := (Finset.mem_filter.mp hjr).1
        have hk : J - j - 1 + 1 = J - j := by omega
        have hpow : (2 : ℝ) ^ J / 2 ^ j = 2 ^ (J - j) := (pow_sub₀ _ two_ne_zero hjJ.le).symm
        have hpow' : (2 : ℝ) ^ j / 2 ^ J = (1 / 2) ^ (J - j) := by
          rw [one_div_pow, ← hpow, one_div_div]
        change f j ≤ g' (J - j - 1)
        dsimp only [f, g']
        rw [hk, ← Nat.choose_symm_add, add_comm (M j) (K j)]
        have h := log_choose_le_of_dyadic_step hq (inv_pos.mpr hσ) (J - j) (K j) (M j)
          ((hKq j hjs).trans_eq (by rw [hpow])) ((hMq j hjs).trans_eq (by rw [hpow', inv_inv]))
        rwa [inv_inv] at h
      _ = ∑ i ∈ left.image (fun j => J - j - 1), g' i := (Finset.sum_image hinj).symm
      _ ≤ _ := by
        have h := sum_dyadic_steps_le hq (inv_pos.mpr hσ) (left.image fun j => J - j - 1)
        rwa [inv_inv] at h
  have hcenter : ∑ j ∈ center, f j ≤ (q * σ + q * σ⁻¹) * Real.log 2 := by
    have hcard : center.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have hi₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hi₂ := (Finset.mem_filter.mp hi).2
      have hj₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hj₂ := (Finset.mem_filter.mp hj).2
      omega
    have hbound : ∀ j ∈ center, f j ≤ (q * σ + q * σ⁻¹) * Real.log 2 := by
      intro j hj
      have hjs := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      have hj₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hj₂ := (Finset.mem_filter.mp hj).2
      have hjJ : j = J := by omega
      have hone : (2 : ℝ) ^ j / 2 ^ J = 1 := by rw [hjJ, div_self (by positivity)]
      have hone' : (2 : ℝ) ^ J / 2 ^ j = 1 := by rw [hjJ, div_self (by positivity)]
      exact log_choose_le_of_center ((hMq j hjs).trans_eq (by rw [hone, mul_one]))
        ((hKq j hjs).trans_eq (by rw [hone', mul_one]))
    calc
      _ ≤ center.card • ((q * σ + q * σ⁻¹) * Real.log 2) :=
        Finset.sum_le_card_nsmul _ _ _ hbound
      _ ≤ 1 • ((q * σ + q * σ⁻¹) * Real.log 2) :=
        nsmul_le_nsmul_left (by positivity) hcard
      _ = _ := one_nsmul _
  have hsplit :
      ∑ j ∈ s, f j = ∑ j ∈ right, f j + (∑ j ∈ left, f j + ∑ j ∈ center, f j) := by
    rw [Finset.sum_filter_add_sum_filter_not rest (· < J) f,
      Finset.sum_filter_add_sum_filter_not s (J < ·) f]
  change ∑ j ∈ s, f j ≤ _
  rw [hsplit, hsqrt]
  calc
    _ ≤ (q * σ + q * σ⁻¹ * (4 * Real.log 2 + 1 / 7)) +
        ((q * σ⁻¹ + q * σ * (4 * Real.log 2 + 1 / 7)) + (q * σ + q * σ⁻¹) * Real.log 2) :=
      add_le_add hright (add_le_add hleft hcenter)
    _ = q * (σ + σ⁻¹) * (8 / 7 + 5 * Real.log 2) := by ring
    _ ≤ q * (3 * Real.sqrt 2 / 2) * (8 / 7 + 5 * Real.log 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσsum hq) (by positivity)
    _ = _ := by ring

end Erdos1163

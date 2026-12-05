module

public import Erdos1163.OrderShellSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic shell counts below the square-root cutoff

For fixed `A,B > 0`, shell dimensions at most `A*b / 2^(J-j)` and budgets at most `B*b*R*2^(J−j)` on
`j ≤ J` give a logarithmic count sum at most `C*b*(1+log R)`, with `b > 0`, `R ≥ 1` and `C`
depending only on `A,B` (`sum_log_choose_le_of_moderate_dyadic_bounds`). For fixed `U > 0`, if
`log n ≥ 1` and `√n ≤ 2^J ≤ U√n`, the bounds `A*2^j/log n` and `B*n*(log n)²/2^j` on the shells
`j ≤ J` give a sum at most `C' * √(n/log n)`, where `C'` may also depend on `U`
(`sum_log_choose_le_of_moderate_shells_at`).
-/

public section

namespace Erdos1163

private theorem log_choose_le_of_moderate_bounds {A B b R : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hb : 0 < b) (hR : 1 ≤ R) {d m k : ℕ}
    (hm : (m : ℝ) ≤ A * b * (1 / 2) ^ d) (hk : (k : ℝ) ≤ B * b * R / (1 / 2) ^ d) :
    Real.log ((m + k).choose k : ℝ) ≤
      (A + B) * b * (1 + Real.log R) * ((1 + 2 * (d : ℝ)) * (1 / 2) ^ d) := by
  let z : ℝ := (1 / 2) ^ d
  let w := z ^ 2 / R
  have hz : 0 < z := by positivity
  have hz₁ : z ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hR₀ : 0 < R := by linarith
  have hw : 0 < w := by dsimp only [w]; positivity
  have hw₁ : w ≤ 1 := (div_le_iff₀ hR₀).mpr (by simpa using (pow_le_one₀ hz.le hz₁ (n := 2)).trans hR)
  have hlR := Real.log_nonneg hR
  have hl : -Real.log w ≤ 2 * (d : ℝ) + Real.log R := by
    dsimp only [w, z]
    rw [Real.log_div (by positivity) hR₀.ne', Real.log_pow, Real.log_pow,
      Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    nlinarith only [mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) (show 0 ≤ 1 - Real.log 2 by linarith)]
  have hmw : (m : ℝ) * w ≤ A * b * z :=
    (mul_le_of_le_one_right (Nat.cast_nonneg m) hw₁).trans hm
  have hkw : (k : ℝ) * w ≤ B * b * z := by
    calc
      _ ≤ (B * b * R / z) * w := mul_le_mul_of_nonneg_right hk hw.le
      _ = _ := by dsimp only [w]; field_simp
  have hmLog : -(m : ℝ) * Real.log w ≤ (A * b * z) * (2 * (d : ℝ) + Real.log R) := by
    rw [neg_mul, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
  have h := log_choose_le_of_weight k m hw
  rw [← Nat.choose_symm_add, add_comm k m] at h
  calc
    _ ≤ (m + k) * w - m * Real.log w := by simpa only [add_comm (k : ℝ) (m : ℝ)] using h
    _ ≤ A * b * z + B * b * z + (A * b * z) * (2 * (d : ℝ) + Real.log R) := by
      linarith only [hmw, hkw, hmLog]
    _ ≤ A * b * z + B * b * z + ((A + B) * b * z) * (2 * (d : ℝ) + Real.log R) := by
      refine add_le_add le_rfl ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hb.le) hz.le) (by positivity)
    _ = ((A + B) * b * z) * (1 + 2 * (d : ℝ) + Real.log R) := by ring
    _ ≤ ((A + B) * b * z) * ((1 + Real.log R) * (1 + 2 * (d : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) hlR]
    _ = _ := by dsimp only [z]; ring

/-- Below a fixed dyadic scale, the dimension decays geometrically and the
budget grows geometrically. Even if the budget carries an extra factor `R`,
the sum of logarithmic shell counts grows only as `1 + log R`. -/
theorem sum_log_choose_le_of_moderate_dyadic_bounds {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (J : ℕ) (M K : ℕ → ℕ) {b R : ℝ},
      0 < b → 1 ≤ R → (∀ j ∈ s, j ≤ J) →
      (∀ j ∈ s, (M j : ℝ) ≤ A * b * (1 / 2) ^ (J - j)) →
      (∀ j ∈ s, (K j : ℝ) ≤ B * b * R / (1 / 2) ^ (J - j)) →
      (∑ j ∈ s, Real.log ((M j + K j).choose (K j) : ℝ)) ≤ C * b * (1 + Real.log R) := by
  classical
  let e (d : ℕ) : ℝ := (1 + 2 * (d : ℝ)) * (1 / 2) ^ d
  have he₀ (d : ℕ) : 0 ≤ e d := by dsimp only [e]; positivity
  have he : Summable e := by
    have hhalf : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    have hgeom := summable_geometric_of_norm_lt_one hhalf
    have hweighted := summable_pow_mul_geometric_of_norm_lt_one 1 hhalf
    convert hgeom.add (hweighted.mul_left 2) using 1
    ext d
    simp only [e, pow_one]
    ring
  let S := ∑' d : ℕ, e d
  have hS : 1 ≤ S := by
    simpa [S, e] using he.sum_le_tsum ({0} : Finset ℕ) (fun d _ => he₀ d)
  refine ⟨(A + B) * S, by positivity, ?_⟩
  intro s J M K b R hb hR hs hM hK
  have hRlog := Real.log_nonneg hR
  have hinj : Set.InjOn (J - ·) ↑s := by
    intro i hi j hj hij
    have hi' := hs i hi
    have hj' := hs j hj
    change J - i = J - j at hij
    omega
  calc
    _ ≤ ∑ j ∈ s, (A + B) * b * (1 + Real.log R) * e (J - j) :=
      Finset.sum_le_sum (fun j hj => log_choose_le_of_moderate_bounds hA hB hb hR (hM j hj) (hK j hj))
    _ = (A + B) * b * (1 + Real.log R) * ∑ d ∈ s.image (J - ·), e d := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (A + B) * b * (1 + Real.log R) * S := mul_le_mul_of_nonneg_left
      (he.sum_le_tsum _ (fun d _ => he₀ d)) (by positivity)
    _ = _ := by ring

/-- For the shells below a dyadic cutoff comparable to `√n`, a budget of
`n * log n ^ 2 / 2 ^ j` still gives the desired total logarithmic count
when the dimension on shell `j` is at most a constant times `2 ^ j / log n`. -/
theorem sum_log_choose_le_of_moderate_shells_at {A B U : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (J : ℕ) (M K : ℕ → ℕ) {n : ℝ},
      0 < n → 1 ≤ Real.log n → Real.sqrt n ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ J ≤ U * Real.sqrt n →
      (∀ j ∈ s, j ≤ J) →
      (∀ j ∈ s, (M j : ℝ) ≤ A * (2 : ℝ) ^ j / Real.log n) →
      (∀ j ∈ s, (K j : ℝ) ≤ B * n * Real.log n ^ 2 / (2 : ℝ) ^ j) →
      (∑ j ∈ s, Real.log ((M j + K j).choose (K j) : ℝ)) ≤ C * Real.sqrt (n / Real.log n) := by
  obtain ⟨C, hC, hsum⟩ := sum_log_choose_le_of_moderate_dyadic_bounds
    (A := U * A) (by positivity) hB
  refine ⟨7 * C, by positivity, ?_⟩
  intro s J M K n hn hL hJlo hJhi hs hM hK
  let L := Real.log n
  let b := Real.sqrt n / L
  let R := L ^ 3
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb : 0 < b := by dsimp only [b]; positivity
  have hR : 1 ≤ R := one_le_pow₀ hL
  have hscale (j : ℕ) (hj : j ∈ s) : (2 : ℝ) ^ j = 2 ^ J * (1 / 2) ^ (J - j) := by
    have hp : (2 : ℝ) ^ J = 2 ^ j * 2 ^ (J - j) := by
      rw [← pow_add, Nat.add_sub_of_le (hs j hj)]
    rw [hp, div_pow, one_pow]
    field_simp
  have hM' (j : ℕ) (hj : j ∈ s) : (M j : ℝ) ≤ (U * A) * b * (1 / 2) ^ (J - j) := by
    calc
      _ ≤ A * (2 : ℝ) ^ j / L := hM j hj
      _ = A * ((2 : ℝ) ^ J / L) * (1 / 2) ^ (J - j) := by rw [hscale j hj]; ring
      _ ≤ A * (U * Real.sqrt n / L) * (1 / 2) ^ (J - j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hJhi hL₀.le) hA.le) (by positivity)
      _ = _ := by dsimp only [b]; ring
  have hnJ : n ≤ Real.sqrt n * (2 : ℝ) ^ J := by
    calc
      n = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hJlo (Real.sqrt_nonneg n)
  have hK' (j : ℕ) (hj : j ∈ s) : (K j : ℝ) ≤ B * b * R / (1 / 2) ^ (J - j) := by
    calc
      _ ≤ B * n * L ^ 2 / (2 : ℝ) ^ j := hK j hj
      _ ≤ B * (Real.sqrt n * (2 : ℝ) ^ J) * L ^ 2 / (2 : ℝ) ^ j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnJ hB.le) (by positivity)) (by positivity)
      _ = _ := by
        rw [hscale j hj]
        dsimp only [b, R]
        field_simp
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by
    have h := Real.log_le_rpow_div hL₀.le (show 0 < (1 / 2 : ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    linarith only [h]
  have hlogR : 1 + Real.log R ≤ 7 * Real.sqrt L := by
    dsimp only [R]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [hlog, Real.one_le_sqrt.mpr hL]
  calc
    _ ≤ C * b * (1 + Real.log R) := hsum s J M K hb hR hs hM' hK'
    _ ≤ C * b * (7 * Real.sqrt L) := mul_le_mul_of_nonneg_left hlogR (by positivity)
    _ = 7 * C * Real.sqrt n * (Real.sqrt L / L) := by dsimp only [b]; ring
    _ = _ := by
      change _ = 7 * C * Real.sqrt (n / L)
      rw [Real.sqrt_div_self, Real.sqrt_div' _ hL₀.le]
      ring

/-- Specialize the moderate shell bound to cutoffs at most `8 * √n`. -/
theorem sum_log_choose_le_of_moderate_shells {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (J : ℕ) (M K : ℕ → ℕ) {n : ℝ},
      0 < n → 1 ≤ Real.log n → Real.sqrt n ≤ (2 : ℝ) ^ J → (2 : ℝ) ^ J ≤ 8 * Real.sqrt n →
      (∀ j ∈ s, j ≤ J) →
      (∀ j ∈ s, (M j : ℝ) ≤ A * (2 : ℝ) ^ j / Real.log n) →
      (∀ j ∈ s, (K j : ℝ) ≤ B * n * Real.log n ^ 2 / (2 : ℝ) ^ j) →
      (∑ j ∈ s, Real.log ((M j + K j).choose (K j) : ℝ)) ≤ C * Real.sqrt (n / Real.log n) :=
  sum_log_choose_le_of_moderate_shells_at (U := 8) hA hB (by norm_num)

end Erdos1163

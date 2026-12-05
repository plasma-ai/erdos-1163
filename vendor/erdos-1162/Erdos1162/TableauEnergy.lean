module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The energy of a tableau.

For real functions `c`, `n` and `r` on a finite linearly ordered set, the tableau energy is
`E(c, n, r) = ∑_i ∑_{j < i} (c i - c j) * n j * r i`. The exponent of the density form of the
tableau count splits into a diagonal part and a multiple of the energy. When `c` is a
nondecreasing function with values in `[0, 1]`, `n ≥ 0`, and `r i ≤ a * n i` off a set `Z` on
which `c` is constant `h` and `r i ≤ (a + b) * n i` on `Z`, the energy is at most
`(a + h * b) / 4 * (∑ i, n i) ^ 2`. -/

@[expose] public section

namespace Erdos1162

variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The tableau energy `E(c, n, r) = ∑_i ∑_{j < i} (c i - c j) * n j * r i`. -/
def tableauEnergy (c n r : J → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * r i

/-- The exponent `∑_i (C * c i * n i + ∑_{j<i} (C * c i - C * c j) * n j) * r i` is the diagonal
part `∑_i C * c i * n i * r i` plus `C` times the energy `E(c, n, r)`. -/
theorem sum_eq_sum_add_mul_tableauEnergy (C : ℝ) (c n r : J → ℝ) :
    ∑ i, (C * c i * n i + ∑ j ∈ Finset.univ.filter (· < i), (C * c i - C * c j) * n j) * r i =
      ∑ i, C * c i * n i * r i + C * tableauEnergy c n r := by
  rw [tableauEnergy, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- For `C ≥ 0`, bounds `X` on the diagonal part and `Y` on the energy bound the exponent
`∑_i (C * c i * n i + ∑_{j<i} (C * c i - C * c j) * n j) * r i` by `C * Y + X`. -/
theorem sum_le_mul_add_of_tableauEnergy_le {C X Y : ℝ} {c n r : J → ℝ} (hC : 0 ≤ C)
    (hX : ∑ i, C * c i * n i * r i ≤ X) (hY : tableauEnergy c n r ≤ Y) :
    ∑ i, (C * c i * n i + ∑ j ∈ Finset.univ.filter (· < i), (C * c i - C * c j) * n j) * r i ≤
      C * Y + X := by
  rw [sum_eq_sum_add_mul_tableauEnergy]
  linarith [mul_le_mul_of_nonneg_left hY hC]

/-- A product of two real numbers is at most a quarter of the square of their sum. -/
private theorem mul_le_sq_div_four (x y : ℝ) : x * y ≤ (x + y) ^ 2 / 4 := by
  nlinarith [sq_nonneg (x - y)]

omit [Fintype J] in
/-- For `c` with values in `[0, 1]` and `n ≥ 0`, on every finite set `s` of labels the sum
`∑_{i ∈ s} ∑_{j ∈ s, j < i} (c i - c j) * n j * n i` is at most `X * (N - X)`, where
`X = ∑_{i ∈ s} c i * n i` and `N = ∑_{i ∈ s} n i`. -/
private theorem sum_sum_sub_mul_le_mul_sub {c n : J → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i) (s : Finset J) :
    ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (c i - c j) * n j * n i ≤
      (∑ i ∈ s, c i * n i) * (∑ i ∈ s, n i - ∑ i ∈ s, c i * n i) := by
  -- Add the labels in increasing order.
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    -- The labels below `a` are those of `s`, and no label of `s` lies above `a`.
    have hfa : (insert a s).filter (· < a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hja⟩
        · exact absurd hja (lt_irrefl _)
        · exact hj
      · exact fun hj => ⟨Or.inr hj, ha j hj⟩
    have hrest : ∑ i ∈ s, ∑ j ∈ (insert a s).filter (· < i), (c i - c j) * n j * n i =
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (c i - c j) * n j * n i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (ha i hi).le)]
    -- The pairs with the new label `a` contribute `n a * (c a * N - X)`.
    have hnew : ∑ j ∈ s, (c a - c j) * n j * n a =
        n a * (c a * ∑ j ∈ s, n j - ∑ j ∈ s, c j * n j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hX : 0 ≤ ∑ i ∈ s, c i * n i := Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (hn i)
    rw [Finset.sum_insert has, Finset.sum_insert has, Finset.sum_insert has, hfa, hnew, hrest]
    nlinarith [mul_nonneg (mul_nonneg hX (hn a)) (sub_nonneg.2 (hc1 a)),
      mul_nonneg (mul_nonneg (hc0 a) (sub_nonneg.2 (hc1 a))) (mul_nonneg (hn a) (hn a))]

/-- For `c` with values in `[0, 1]` and `n ≥ 0`,
`∑_i ∑_{j<i} (c i - c j) * n j * n i ≤ (∑ i, n i) ^ 2 / 4`. -/
private theorem sum_sum_sub_mul_le {c n : J → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hn : ∀ i, 0 ≤ n i) :
    ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * n i ≤ (∑ i, n i) ^ 2 / 4 := by
  have h := sum_sum_sub_mul_le_mul_sub hc0 hc1 hn Finset.univ
  nlinarith [sq_nonneg (∑ i, n i - 2 * ∑ i, c i * n i)]

/-- For `c ≥ 0` constant `h ≥ 0` on `Z` and `n ≥ 0`,
`∑_i ∑_{j<i} (c i - c j) * n j * (n i * [i ∈ Z]) ≤ h * (∑ i, n i) ^ 2 / 4`. -/
private theorem sum_sum_sub_mul_indicator_le (Z : Finset J) {h : ℝ} (hh : 0 ≤ h) {c n : J → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hn : ∀ i, 0 ≤ n i) (hcZ : ∀ i ∈ Z, c i = h) :
    ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * (n i * if i ∈ Z then 1 else 0) ≤
      h * (∑ i, n i) ^ 2 / 4 := by
  have hz : ∀ i, 0 ≤ if i ∈ Z then n i else 0 := fun i => by
    split_ifs
    exacts [hn i, le_rfl]
  have hz' : ∀ i, 0 ≤ if i ∈ Z then 0 else n i := fun i => by
    split_ifs
    exacts [le_rfl, hn i]
  calc ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * (n i * if i ∈ Z then 1 else 0)
      ≤ ∑ i, ∑ j, h * ((if i ∈ Z then n i else 0) * if j ∈ Z then 0 else n j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (Finset.sum_le_sum fun j _ => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => mul_nonneg hh (mul_nonneg (hz i) (hz' j)))
        -- Only pairs of a label of `Z` and a label outside `Z` contribute.
        by_cases hi : i ∈ Z
        · by_cases hj : j ∈ Z
          · simp [hi, hj, hcZ i hi, hcZ j hj]
          · simp only [hi, hj, ite_true, ite_false, mul_one, hcZ i hi]
            nlinarith [mul_nonneg (hc0 j) (mul_nonneg (hn j) (hn i))]
        · simp [hi]
    _ = h * ((∑ i, if i ∈ Z then n i else 0) * ∑ j, if j ∈ Z then 0 else n j) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ h * ((∑ i, (if i ∈ Z then n i else 0)) + ∑ j, if j ∈ Z then 0 else n j) ^ 2 / 4 := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_sq_div_four _ _) hh
    _ = h * (∑ i, n i) ^ 2 / 4 := by
        rw [← Finset.sum_add_distrib]
        congr 3
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Let `Z` be a set of labels and `a, b, h ≥ 0`. Let `c` be nondecreasing with values in
`[0, 1]` and equal to `h` on `Z`, let `n ≥ 0`, and let `r i ≤ a * n i + b * n i * [i ∈ Z]` for
every `i`. Then `E(c, n, r) ≤ (a + h * b) / 4 * (∑ i, n i) ^ 2`. -/
theorem tableauEnergy_le (Z : Finset J) {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    {c n r : J → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i)
    (hc : Monotone c) (hcZ : ∀ i ∈ Z, c i = h)
    (hr : ∀ i, r i ≤ a * n i + b * n i * if i ∈ Z then 1 else 0) :
    tableauEnergy c n r ≤ (a + h * b) / 4 * (∑ i, n i) ^ 2 := by
  have hQ := sum_sum_sub_mul_le hc0 hc1 hn
  have hQZ := sum_sum_sub_mul_indicator_le Z hh hc0 hn hcZ
  calc tableauEnergy c n r
      ≤ ∑ i, ∑ j ∈ Finset.univ.filter (· < i),
          (c i - c j) * n j * (a * n i + b * n i * if i ∈ Z then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hji : j < i := (Finset.mem_filter.mp hj).2
        exact mul_le_mul_of_nonneg_left (hr i) (mul_nonneg (sub_nonneg.mpr (hc hji.le)) (hn j))
    _ = a * ∑ i, ∑ j ∈ Finset.univ.filter (· < i), (c i - c j) * n j * n i +
          b * ∑ i, ∑ j ∈ Finset.univ.filter (· < i),
            (c i - c j) * n j * (n i * if i ∈ Z then 1 else 0) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ a * ((∑ i, n i) ^ 2 / 4) + b * (h * (∑ i, n i) ^ 2 / 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hQ ha) (mul_le_mul_of_nonneg_left hQZ hb)
    _ = (a + h * b) / 4 * (∑ i, n i) ^ 2 := by ring

/-- If `c` is nondecreasing with values in `[0, 1]`, `n ≥ 0` and `r i ≤ n i / 4` for every `i`,
then `E(c, n, r) ≤ (∑ i, n i) ^ 2 / 16`. -/
theorem tableauEnergy_le_sq_div_sixteen {c n r : J → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i) (hc : Monotone c) (hr : ∀ i, r i ≤ n i / 4) :
    tableauEnergy c n r ≤ (∑ i, n i) ^ 2 / 16 := by
  have := tableauEnergy_le ∅ (a := 1 / 4) (b := 0) (h := 0) (by norm_num) le_rfl le_rfl hc0 hc1
    hn hc (by simp) fun i => (hr i).trans_eq (by simp; ring)
  linarith

/-- If `c` is nondecreasing with values in `[0, 1]` and equal to `2 / 3` on `Z`, `n ≥ 0` and
`r i ≤ 2 / 9 * n i + 1 / 9 * n i * [i ∈ Z]` for every `i`, then
`E(c, n, r) ≤ 2 / 27 * (∑ i, n i) ^ 2`. -/
theorem tableauEnergy_le_two_div_twentySeven_mul_sq (Z : Finset J) {c n r : J → ℝ}
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hn : ∀ i, 0 ≤ n i) (hc : Monotone c)
    (hcZ : ∀ i ∈ Z, c i = 2 / 3)
    (hr : ∀ i, r i ≤ 2 / 9 * n i + 1 / 9 * n i * if i ∈ Z then 1 else 0) :
    tableauEnergy c n r ≤ 2 / 27 * (∑ i, n i) ^ 2 := by
  have := tableauEnergy_le Z (by norm_num) (by norm_num) (by norm_num) hc0 hc1 hn hc hcZ hr
  linarith

end Erdos1162

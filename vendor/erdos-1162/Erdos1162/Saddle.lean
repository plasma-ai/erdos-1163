module

public import Erdos1162.Statement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The saddle equation and its asymptotics

Every positive rank `R` has a unique positive solution `r` of `R = r/2 + r²/3 + r⁴/96`
(`existsUnique_saddle`), so a solution `r_n` for `R = ⌊n/2⌋` exists at every degree `n ≥ 2`
(`exists_saddle_sequence`). For such a sequence, `r_n → ∞`, `r_n⁴ / n → 48`
(`tendsto_saddle_fourth_div_degree`) and `center n r_n / n → 3/8` (`tendsto_center_div_degree`).
-/

public section

open Filter
open scoped Topology

namespace Erdos1162

/-- Every positive rank has a positive solution of the saddle equation. -/
theorem exists_saddle {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ R = r / 2 + r ^ 2 / 3 + r ^ 4 / 96 := by
  let g (r : ℝ) := r / 2 + r ^ 2 / 3 + r ^ 4 / 96
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hlo : g 0 ≤ R := by simpa [g] using hR.le
  have hhi : R ≤ g (2 * R) := by
    dsimp [g]
    linarith [sq_nonneg (2 * R), sq_nonneg ((2 * R) ^ 2),
      show 0 ≤ (2 * R) ^ 4 by positivity]
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc (show 0 ≤ 2 * R by positivity)
    hg.continuousOn (show R ∈ Set.Icc (g 0) (g (2 * R)) from ⟨hlo, hhi⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hgr.symm⟩
  intro heq
  subst r
  exact (ne_of_gt hR) (by simpa [g] using hgr.symm)

/-- The saddle polynomial is strictly increasing on the nonnegative reals. -/
private theorem saddle_strictMonoOn :
    StrictMonoOn (fun r : ℝ => r / 2 + r ^ 2 / 3 + r ^ 4 / 96) (Set.Ici 0) := by
  intro a ha b _ hab
  have h₂ := pow_le_pow_left₀ ha hab.le 2
  have h₄ := pow_le_pow_left₀ ha hab.le 4
  linarith

/-- Each positive rank determines a unique positive saddle parameter. -/
theorem existsUnique_saddle {R : ℝ} (hR : 0 < R) :
    ∃! r : ℝ, 0 < r ∧ R = r / 2 + r ^ 2 / 3 + r ^ 4 / 96 := by
  obtain ⟨r, hr, heq⟩ := exists_saddle hR
  refine ⟨r, ⟨hr, heq⟩, ?_⟩
  intro s hs
  exact saddle_strictMonoOn.injOn hs.1.le hr.le (hs.2.symm.trans heq)

/-- The saddle hypotheses in the challenge are simultaneously satisfiable at every degree. -/
theorem exists_saddle_sequence :
    ∃ r : ℕ → ℝ, (∀ n ≥ 2, 0 < r n) ∧
      ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n) ^ 2 / 3 + (r n) ^ 4 / 96 := by
  have h (n : ℕ) : ∃ x : ℝ, 2 ≤ n →
      0 < x ∧ ((n / 2 : ℕ) : ℝ) = x / 2 + x ^ 2 / 3 + x ^ 4 / 96 := by
    by_cases hn : 2 ≤ n
    · have hR : 0 < n / 2 := by omega
      obtain ⟨x, hx⟩ := exists_saddle (R := ((n / 2 : ℕ) : ℝ)) (by exact_mod_cast hR)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun hle => (hn hle).elim⟩
  choose r hr using h
  exact ⟨r, fun n hn => (hr n hn).1, fun n hn => (hr n hn).2⟩

section

variable {r : ℕ → ℝ}
variable (hpos : ∀ n ≥ 2, 0 < r n)
variable (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n) ^ 2 / 3 + (r n) ^ 4 / 96)

include hpos hsaddle

/-- The positive saddle parameter tends to infinity with the degree. -/
theorem tendsto_saddle_atTop : Tendsto r atTop atTop := by
  have hRank : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hRank.eventually_gt_atTop (b / 2 + b ^ 2 / 3 + b ^ 4 / 96),
    eventually_ge_atTop 2] with n hRank hn
  by_contra! h
  exact (not_lt_of_ge ((saddle_strictMonoOn (hpos n hn).le
    (le_trans (hpos n hn).le h.le) h).le)) (by simpa [hsaddle n hn] using hRank)

/-- The fourth power of the saddle parameter is asymptotic to 96 times the rank. -/
theorem tendsto_saddle_fourth_div_rank :
    Tendsto (fun n => (r n) ^ 4 / (96 * ((n / 2 : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_saddle_atTop hpos hsaddle)
  have hDen : Tendsto (fun n => 48 * ((r n)⁻¹) ^ 3 + 32 * ((r n)⁻¹) ^ 2 + 1)
      atTop (𝓝 1) := by
    simpa using (((hInv.pow 3).const_mul 48).add ((hInv.pow 2).const_mul 32)).add_const 1
  apply (show Tendsto (fun n => (48 * ((r n)⁻¹) ^ 3 + 32 * ((r n)⁻¹) ^ 2 + 1)⁻¹)
      atTop (𝓝 1) by simpa using hDen.inv₀ (by norm_num)).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [hsaddle n hn]
  have hr := (hpos n hn).ne'
  rw [← inv_div]
  congr 1
  field_simp
  ring

omit hpos hsaddle in
/-- The rank divided by the degree tends to one half in either parity. -/
private theorem tendsto_rank_div_degree :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat (m := 2) (by decide)
  have h : Tendsto (fun n : ℕ => (1 - ((n % 2 : ℕ) : ℝ) / n) / 2) atTop (𝓝 (1 / 2)) := by
    simpa using (hmod.const_sub 1).div_const 2
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hdecomp : (n : ℝ) = (n % 2 : ℕ) + 2 * (n / 2 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n 2).symm
  field_simp
  linarith

/-- In terms of the degree, the fourth power of the parameter is asymptotic to 48n. -/
theorem tendsto_saddle_fourth_div_degree :
    Tendsto (fun n => (r n) ^ 4 / n) atTop (𝓝 48) := by
  have h := (tendsto_saddle_fourth_div_rank hpos hsaddle).mul
    (tendsto_rank_div_degree.const_mul 96)
  apply (show Tendsto _ _ (𝓝 (48 : ℝ)) by convert h using 1; norm_num).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hR : (↑(n / 2) : ℝ) ≠ 0 := by exact_mod_cast (show n / 2 ≠ 0 by omega)
  field_simp

/-- The center of the log order has linear growth with coefficient three eighths. -/
theorem tendsto_center_div_degree :
    Tendsto (fun n => center n (r n) / n) atTop (𝓝 (3 / 8)) := by
  have h₄ := tendsto_saddle_fourth_div_degree hpos hsaddle
  have hInv : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_saddle_atTop hpos hsaddle)
  have h := (((tendsto_rank_div_degree.const_mul 3).div_const 4).add
    ((h₄.mul (hInv.pow 2)).div_const 24)).sub ((h₄.mul (hInv.pow 3)).div_const 8)
  apply (show Tendsto _ _ (𝓝 (3 / 8 : ℝ)) by convert h using 1; norm_num).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hr := (hpos n hn).ne'
  unfold center
  field_simp

end

end Erdos1162

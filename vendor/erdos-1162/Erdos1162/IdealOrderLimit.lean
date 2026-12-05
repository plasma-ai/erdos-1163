module

public import Erdos1162.CdfPerturbation
import Erdos1162.ConditionedLimit
public import Erdos1162.DegreeNormalization
public import Erdos1162.Model
public import Erdos1162.OrderFormula
public import Erdos1162.SubspaceLaw
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Gaussian limit for the order in the ideal profile model

Defines `IdealSample`, the counts of dihedral, Klein four, cyclic and extraspecial orbits together
with a binary subspace dimension, the measure `idealOrderMeasure` (the degree-conditioned orbit
profile at a fixed odd marker with an independent dimension from the uniform binary subspace law),
and the order `idealOrder`. Under the degree constraint `⌊n/2⌋ = r/2 + r²/3 + r⁴/96` with `r → ∞`
and marker `s ≤ 1`, `idealOrder_cdf` shows that the standardized `log₂` order is asymptotically
standard normal.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

/-- A profile records the counts of the dihedral, Klein four, cyclic, and extraspecial
orbits. A sample also records the dimension of the binary subspace. -/
abbrev IdealSample := ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)

/-- The degree-conditioned orbit profile at a fixed odd marker, together with
an independent dimension drawn from the uniform binary subspace law. -/
noncomputable def idealOrderMeasure (r : ℝ≥0) (R s : ℕ) : Measure IdealSample :=
  (cond (profileMeasure r) {p | lightDegree s p.1 + 4 * p.2 = R}).prod (subspaceRankLaw R)

instance (r : ℝ≥0) (R s : ℕ) : IsFiniteMeasure (idealOrderMeasure r R s) := by
  unfold idealOrderMeasure
  infer_instance

/-- The subgroup order prescribed by the subspace dimension and the central kernels. -/
def idealOrder (s : ℕ) (x : IdealSample) : ℕ :=
  2 ^ (x.2 + x.1.1.1.1 + x.1.2) * 3 ^ s

theorem idealOrderMeasure_profile (r : ℝ≥0) (R s : ℕ) (u : Set (((ℕ × ℕ) × ℕ) × ℕ)) :
    (idealOrderMeasure r R s).real {x | x.1 ∈ u} = profileFraction r R s u := by
  have h : {x : IdealSample | x.1 ∈ u} = u ×ˢ Set.univ := by ext; simp
  rw [h, idealOrderMeasure, measureReal_prod_prod, probReal_univ, mul_one]
  rw [measureReal_def, cond_apply .of_discrete _ _, ENNReal.toReal_mul, ENNReal.toReal_inv,
    profileFraction, div_eq_inv_mul]
  have h' : {p | lightDegree s p.1 + 4 * p.2 = R} ∩ u =
      {p | p ∈ u ∧ lightDegree s p.1 + 4 * p.2 = R} := by
    ext p
    exact and_comm
  rw [h']
  rfl

private theorem idealOrderMeasure_rank_le (r : ℝ≥0) (R s : ℕ) (u : Set ℕ) :
    (idealOrderMeasure r R s).real {x | x.2 ∈ u} ≤ (subspaceRankLaw R).real u := by
  have h : {x : IdealSample | x.2 ∈ u} = Set.univ ×ˢ u := by ext; simp
  rw [h, idealOrderMeasure, measureReal_prod_prod]
  apply mul_le_of_le_one_left measureReal_nonneg measureReal_le_one

private theorem idealOrderMeasure_wrong_degree (r : ℝ≥0) (R s : ℕ) :
    (idealOrderMeasure r R s).real {x | lightDegree s x.1.1 + 4 * x.1.2 ≠ R} = 0 := by
  let u := {p : ((ℕ × ℕ) × ℕ) × ℕ | lightDegree s p.1 + 4 * p.2 ≠ R}
  change (idealOrderMeasure r R s).real {x | x.1 ∈ u} = 0
  rw [idealOrderMeasure_profile, profileFraction]
  dsimp only [u]
  simp

private theorem order_close_of_bounds {n s : ℕ} {r w : ℝ} (x : IdealSample) (hr : 0 < r)
    (hrank : lightDegree s x.1.1 + 4 * x.1.2 = n / 2) (hs : s ≤ 1)
    (hk : |(x.2 : ℝ) - ((n / 2 : ℕ) : ℝ) / 2| ≤ w)
    (ha : |(x.1.1.2 : ℝ) - r/2| ≤ w) (hm : |Real.logb 2 3 - 1/4| ≤ w) :
    |(Real.logb 2 (idealOrder s x) - center n r) / (r / Real.sqrt 24) -
      (((x.1.1.1.1 : ℝ) - x.1.1.1.2 - r^2/12) / (r / Real.sqrt 6))| ≤
      3 * w / (r / Real.sqrt 24) := by
  have hR : x.1.1.2 + 2 * x.1.1.1.2 + 2 * x.1.1.1.1 + 4 * x.1.2 + s = n / 2 := by
    unfold lightDegree at hrank
    omega
  rw [idealOrder, standardized_order_eq_fluctuation r hR, add_sub_cancel_left, abs_div,
    abs_of_pos (by positivity : 0 < r / Real.sqrt 24)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hmark : |(s : ℝ) * (Real.logb 2 3 - 1/4)| ≤ w := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ))]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans hm
  have h1 := abs_sub_le ((x.2 : ℝ) - ((n / 2 : ℕ) : ℝ)/2) 0 (((x.1.1.2 : ℝ) - r/2)/4)
  have h2 := abs_add_le ((x.2 : ℝ) - ((n / 2 : ℕ) : ℝ)/2 - ((x.1.1.2 : ℝ) - r/2)/4)
    ((s : ℝ) * (Real.logb 2 3 - 1/4))
  simp only [sub_zero, zero_sub, abs_neg, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)] at h1
  linarith [abs_nonneg ((x.1.1.2 : ℝ) - r/2)]

/-- The possible errors in the log order come from the two light deviations.
The bounded odd marker fits in the same window once the window is large enough. -/
private theorem order_perturbation_bound (n s : ℕ) (r : ℝ≥0) (w : ℝ)
    (hr : 0 < (r : ℝ)) (hs : s ≤ 1) (hm : |Real.logb 2 3 - 1/4| ≤ w) :
    (idealOrderMeasure r (n/2) s).real {x |
      3 * w / ((r : ℝ) / Real.sqrt 24) <
      |(Real.logb 2 (idealOrder s x) - center n r) / ((r : ℝ) / Real.sqrt 24) -
        pairFluctuation r x.1.1.1|} ≤
    profileFraction r (n/2) s {p | w < |(p.1.2 : ℝ) - r/2|} +
      (subspaceRankLaw (n/2)).real {k | w ≤ |(k : ℝ) - ((n/2 : ℕ) : ℝ)/2|} := by
  let μ := idealOrderMeasure r (n/2) s
  let D := {x : IdealSample | lightDegree s x.1.1 + 4 * x.1.2 ≠ n/2}
  let A := {p : ((ℕ × ℕ) × ℕ) × ℕ | w < |(p.1.2 : ℝ) - r/2|}
  let K := {k : ℕ | w ≤ |(k : ℝ) - ((n/2 : ℕ) : ℝ)/2|}
  have hin : {x : IdealSample | 3 * w / ((r : ℝ) / Real.sqrt 24) <
      |(Real.logb 2 (idealOrder s x) - center n r) / ((r : ℝ) / Real.sqrt 24) -
        pairFluctuation r x.1.1.1|} ⊆ (D ∪ {x | x.1 ∈ A}) ∪ {x | x.2 ∈ K} := by
    intro x hx
    by_cases hd : lightDegree s x.1.1 + 4 * x.1.2 = n/2
    · by_cases ha : x.1 ∈ A
      · exact Or.inl (Or.inr ha)
      · by_cases hk : x.2 ∈ K
        · exact Or.inr hk
        · exact False.elim ((not_lt_of_ge (order_close_of_bounds x hr hd hs
            (le_of_not_ge hk) (le_of_not_gt ha) hm)) hx)
    · exact Or.inl (Or.inl hd)
  calc
    _ ≤ μ.real ((D ∪ {x | x.1 ∈ A}) ∪ {x | x.2 ∈ K}) := measureReal_mono hin
    _ ≤ (μ.real D + μ.real {x | x.1 ∈ A}) + μ.real {x | x.2 ∈ K} :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    _ ≤ _ := by
      change (μ.real D + μ.real {x | x.1 ∈ A}) + μ.real {x | x.2 ∈ K} ≤
        profileFraction r (n/2) s A + (subspaceRankLaw (n/2)).real K
      rw [show μ.real D = 0 from idealOrderMeasure_wrong_degree _ _ _, zero_add,
        show μ.real {x | x.1 ∈ A} = _ from idealOrderMeasure_profile r (n/2) s A]
      exact add_le_add le_rfl (idealOrderMeasure_rank_le _ _ _ _)

/-- At either admissible marker, the full binary subspace and Poisson profile
model gives a standard normal limit for the standardized logarithmic order. -/
theorem idealOrder_cdf {r : ℕ → ℝ≥0} {s : ℕ → ℕ}
    (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hs : ∀ᶠ n in atTop, s n ≤ 1)
    (hR : ∀ᶠ n in atTop, ((n / 2 : ℕ) : ℝ) =
      (r n : ℝ)/2 + (r n : ℝ)^2/3 + (r n : ℝ)^4/96) (t : ℝ) :
    Tendsto (fun n => (idealOrderMeasure (r n) (n/2) (s n)).real
      {x | (Real.logb 2 (idealOrder (s n) x) - center n (r n)) /
        ((r n : ℝ) / Real.sqrt 24) ≤ t}) atTop
      (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  let μ (n : ℕ) := idealOrderMeasure (r n) (n/2) (s n)
  let X (n : ℕ) (x : IdealSample) := pairFluctuation (r n) x.1.1.1
  let Z (n : ℕ) (x : IdealSample) := (Real.logb 2 (idealOrder (s n) x) - center n (r n)) /
    ((r n : ℝ) / Real.sqrt 24)
  apply gaussian_cdf_of_small_perturbation μ X Z ?_ ?_ t
  · intro y
    apply (profileFluctuation_cdf hr hs hR y).congr
    intro n
    exact (idealOrderMeasure_profile (r n) (n/2) (s n)
      {p | pairFluctuation (r n) p.1.1 ≤ y}).symm
  · intro ε hε
    let c := ε / (3 * Real.sqrt 24)
    let w (n : ℕ) := c * (r n : ℝ)
    have hc : 0 < c := by dsimp [c]; positivity
    have hw : Tendsto w atTop atTop := hr.const_mul_atTop hc
    have hA := degree_light_count_tail_tendsto hr hs hR hc
    have hK := subspaceDimensionTail_tendsto (fun n => n/2) w hw
    refine squeeze_zero' (.of_forall (fun _ => measureReal_nonneg)) ?_ (by simpa using hA.add hK)
    filter_upwards [hs, hr.eventually_gt_atTop 0,
      hw.eventually_ge_atTop |Real.logb 2 3 - 1/4|] with n hsn hrn hmn
    have hbound := order_perturbation_bound n (s n) (r n) (w n) hrn hsn hmn
    have heq : 3 * w n / ((r n : ℝ) / Real.sqrt 24) = ε := by
      dsimp [w, c]
      field_simp [hrn.ne', ne_of_gt (by positivity : 0 < Real.sqrt 24)]
    rw [heq, subspaceRankLaw_tail] at hbound
    exact hbound

end Erdos1162

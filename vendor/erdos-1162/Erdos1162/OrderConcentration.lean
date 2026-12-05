module

public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.ConfigurationLaw
public import Erdos1162.CountingFormula
public import Erdos1162.CountTransfer
import Mathlib.Probability.CDF
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype

/-!
# Concentration of the logarithmic subgroup order per point

For every `0 < η < 1`, one can choose `t > 0` so that `(-t, t]` has standard normal mass
greater than `1 - η`. For this fixed `t`, both endpoints in log order per point tend to `3/8`.
-/

@[expose] public section

open Filter ProbabilityTheory
open scoped Topology

namespace Erdos1162

private theorem uniformFraction_le_add_of_cover {α : Type*} [Finite α]
    {A B C : Set α} (h : A ⊆ B ∪ C) :
    uniformFraction (· ∈ A) ≤ uniformFraction (· ∈ B) + uniformFraction (· ∈ C) := by
  unfold uniformFraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le B C)

/-- Every fixed standardized threshold corresponds to logarithmic order per point tending to 3/8. -/
private theorem tendsto_order_threshold_div_degree {r : ℕ → ℝ}
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) : Tendsto (fun n => (center n (r n) + t * (r n / Real.sqrt 24)) / n)
      atTop (𝓝 (3 / 8)) := by
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_saddle_atTop hpos hsaddle)
  have hscale := (tendsto_saddle_fourth_div_degree hpos hsaddle).mul (hinv.pow 3)
  have h := (tendsto_center_div_degree hpos hsaddle).add ((hscale.div_const (Real.sqrt 24)).const_mul t)
  apply (show Tendsto _ _ (𝓝 (3 / 8 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hr := (hpos n hn).ne'
  field_simp

private theorem configuration_order_concentration (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => uniformFraction (fun x : DegreeConfiguration n =>
      |Real.logb 2 (configurationOrder x) / n - 3 / 8| < ε)) atTop (𝓝 1) := by
  obtain ⟨r, hpos, hsaddle⟩ := exists_saddle_sequence
  let μ := gaussianReal 0 1
  let X (n : ℕ) (x : DegreeConfiguration n) := Real.logb 2 (configurationOrder x)
  let Z (n : ℕ) (x : DegreeConfiguration n) := (X n x - center n (r n)) / (r n / Real.sqrt 24)
  have hZ (t : ℝ) : Tendsto (fun n => uniformFraction (fun x => Z n x ≤ t))
      atTop (𝓝 (cdf μ t)) := by
    rw [cdf_eq_real]
    exact configuration_order_gaussian _ r hpos hsaddle t
  apply tendsto_order.2
  constructor
  · intro a ha
    have hmass := (tendsto_cdf_atTop μ).sub ((tendsto_cdf_atBot μ).comp tendsto_neg_atTop_atBot)
    rw [sub_zero] at hmass
    obtain ⟨t, ht⟩ := (hmass.eventually_const_lt ha).exists
    have hlow := (tendsto_order_threshold_div_degree hpos hsaddle (-t)).eventually_const_lt
      (show 3 / 8 - ε < (3 / 8 : ℝ) by linarith)
    have hhigh := (tendsto_order_threshold_div_degree hpos hsaddle t).eventually_lt_const
      (show (3 / 8 : ℝ) < 3 / 8 + ε by linarith)
    filter_upwards [((hZ t).sub (hZ (-t))).eventually_const_lt ht, hlow, hhigh,
      eventually_ge_atTop 2] with n hprob hlo hhi hn
    have hs : 0 < r n / Real.sqrt 24 := div_pos (hpos n hn) (by positivity)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hcover : {x | Z n x ≤ t} ⊆ {x | Z n x ≤ -t} ∪ {x | |X n x / n - 3 / 8| < ε} := by
      intro x hx
      by_cases hx' : Z n x ≤ -t
      · exact Or.inl hx'
      · right
        change |X n x / n - 3 / 8| < ε
        change (X n x - center n (r n)) / (r n / Real.sqrt 24) ≤ t at hx
        change ¬ (X n x - center n (r n)) / (r n / Real.sqrt 24) ≤ -t at hx'
        apply abs_lt.mpr
        have hl := (lt_div_iff₀ hs).mp (lt_of_not_ge hx')
        have hu := (div_le_iff₀ hs).mp hx
        have h₁ := (div_lt_div_iff_of_pos_right hn').2
          (show center n (r n) + -t * (r n / Real.sqrt 24) < X n x by linarith)
        have h₂ := (div_le_div_iff_of_pos_right hn').2
          (show X n x ≤ center n (r n) + t * (r n / Real.sqrt 24) by linarith)
        exact ⟨by linarith, by linarith⟩
    have hbound := uniformFraction_le_add_of_cover hcover
    change a < uniformFraction (fun x => Z n x ≤ t) - uniformFraction (fun x => Z n x ≤ -t) at hprob
    change uniformFraction (fun x => Z n x ≤ t) ≤ uniformFraction (fun x => Z n x ≤ -t) +
      uniformFraction (fun x => |X n x / n - 3 / 8| < ε) at hbound
    change a < uniformFraction (fun x => |X n x / n - 3 / 8| < ε)
    linarith
  · intro b hb
    apply Eventually.of_forall
    intro n
    apply lt_of_le_of_lt _ hb
    exact div_le_one_of_le₀ (by exact_mod_cast Finite.card_subtype_le _) (by positivity)

/-- Without an upper count hypothesis, at least (1 - δ) times the benchmark count of
actual subgroups have logarithmic order per point within ε of 3/8, eventually. -/
theorem subgroup_order_concentration_count_lower_proved (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1 - δ) * subgroupCountBenchmark n ≤
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
        |Real.logb 2 (Nat.card H) / n - 3 / 8| < ε} : ℝ) := by
  let E (n m : ℕ) := |Real.logb 2 m / n - 3 / 8| < ε
  have h := event_card_lower_of_partial_embedding (fun _ => ConfigurationFull) configurationEmbedding
    (fun n x => E n (configurationOrder x)) (fun n H => E n (Nat.card H))
    (fun n x hx => by
      change E n (Nat.card (configurationEmbedding n x))
      rw [card_configurationEmbedding]
      exact hx)
    configurationFull_failure_tendsto_degree (configuration_order_concentration ε hε) δ hδ
  simpa only [DegreeConfiguration, card_configuration_eq_benchmark] using h

/-- Under the counting asymptotic, the logarithmic order per point of a uniform
subgroup converges in probability to 3/8. -/
theorem subgroup_order_concentration_of_counting_asymptotic_proved
    (hcount : SubgroupCountingAsymptotic) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => fraction n (fun H =>
      |Real.logb 2 (Nat.card H) / n - 3 / 8| < ε)) atTop (𝓝 1) :=
  subgroup_order_limit_of_count_ratio (fun _ => ConfigurationFull) (fun _ => configurationOrder)
    configurationEmbedding (fun n x => (card_configurationEmbedding n x).symm)
    configurationFull_failure_tendsto_degree (configuration_count_ratio hcount)
    (fun n m => |Real.logb 2 m / n - 3 / 8| < ε) (configuration_order_concentration ε hε)

end Erdos1162

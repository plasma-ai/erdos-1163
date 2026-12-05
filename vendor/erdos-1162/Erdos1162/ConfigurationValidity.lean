module

public import Erdos1162.BinaryProjections
public import Erdos1162.ConfigurationCoordinates

/-!
# Full projection of labelled configurations

`configurationFull_failure_le` bounds the fraction of all rank-`R` labelled configurations that fail
to project fully onto some block by `80 (R + 1)(1/2)^⌊R/4⌋`. `configurationFull_failure_tendsto`
shows that this fraction tends to zero along every sequence of ranks tending to infinity and every
sequence of parity flags, including rank `⌊n/2⌋` with the parity of `n`.
-/

public section

open Filter Topology

namespace Erdos1162

/-- This bound holds after averaging over all profiles and labellings of the given degree. -/
theorem configurationFull_failure_le (R : ℕ) (ε : Bool) :
    uniformFraction (fun x : LabelledConfiguration R ε => ¬ ConfigurationFull x) ≤
      80 * ((R : ℝ) + 1) * (1 / 2 : ℝ) ^ (R / 4) := by
  classical
  change uniformFraction (fun x : LabelledConfiguration R ε =>
    ¬ ∀ i, x.2.2.map (configurationProjection x.1 i) = ⊤) ≤ _
  refine labelledConfiguration_probability_le ε R (fun p _ S =>
    ¬ ∀ i, S.map (configurationProjection p i) = ⊤) ?_
  intro p _
  simp only [not_forall]
  apply (uniformFraction_projection_failure_le R (ι := ProfileBlock ε p.val)
    (d := fun i => profileOrbitRank i.1) (fun i => profileOrbitRank_le_four i.1)
    (configurationProjection p) (configurationProjection_surjective p)).trans
  have hc : (Nat.card (ProfileBlock ε p.val) : ℝ) ≤ (R : ℝ) + 1 := by
    exact_mod_cast card_profileBlock_le p
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity)

/-- As the binary rank grows, the fraction of labelled configurations failing
a full projection tends to zero for either parity. -/
theorem configurationFull_failure_tendsto (rank : ℕ → ℕ) (parity : ℕ → Bool)
    (hrank : Tendsto rank atTop atTop) :
    Tendsto (fun n => uniformFraction (fun x : LabelledConfiguration (rank n) (parity n) =>
      ¬ ConfigurationFull x)) atTop (𝓝 0) := by
  have hquarter : Tendsto (fun R : ℕ => R / 4) atTop atTop := by
    exact tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun R hR => by omega⟩
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).comp (hquarter.comp hrank)
  have h := ((tendsto_rank_mul_half_pow_quarter.comp hrank).add hp).const_mul 80
  simp only [add_zero, mul_zero, Function.comp_apply] at h
  apply squeeze_zero (fun n => by unfold uniformFraction; positivity) _ h
  intro n
  simpa only [add_mul, one_mul, mul_add, mul_assoc] using configurationFull_failure_le (rank n) (parity n)

/-- Projection failures have vanishing probability along the actual symmetric-group degrees. -/
theorem configurationFull_failure_tendsto_degree :
    Tendsto (fun n : ℕ => uniformFraction (fun x : LabelledConfiguration (n / 2) (decide (n % 2 = 1)) =>
      ¬ ConfigurationFull x)) atTop (𝓝 0) :=
  configurationFull_failure_tendsto _ _ <|
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩

end Erdos1162

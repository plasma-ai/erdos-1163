module

public import Erdos1162.IdealOrderMixture
public import Erdos1162.LabelledProfiles
public import Erdos1162.Saddle

/-!
# Gaussian law for the order of labelled configurations

`configurationOrder` gives the full preimage order from the orbit kernels and binary subspace of a
labelled configuration. Put `R = ⌊n/2⌋` and suppose that for every `n ≥ 2`, `r = r(n) > 0` satisfies
`R = r/2 + r²/3 + r⁴/96`. For uniform rank-`R` labelled configurations with any sequence of parity
flags, `configuration_order_gaussian` gives a standard Gaussian limit for
`(log₂(configurationOrder) - (3R/4 + r²/24 - r/8)) / (r/√24)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Erdos1162

/-- The full preimage order specified by the orbit kernels and binary subspace. -/
noncomputable def configurationOrder {R : ℕ} {ε : Bool} (x : LabelledConfiguration R ε) : ℕ :=
  idealOrder x.1.val.2.toNat (x.1.val.1, Module.finrank (ZMod 2) x.2.2)

/-- The Gaussian limit for uniform finite labelled configurations, with both
possible odd-degree markers and all binary subspace dimensions included. -/
theorem configuration_order_gaussian (ε : ℕ → Bool) (r : ℕ → ℝ)
    (hpos : ∀ n ≥ 2, 0 < r n)
    (hsaddle : ∀ n ≥ 2, ((n / 2 : ℕ) : ℝ) = r n / 2 + (r n)^2 / 3 + (r n)^4 / 96)
    (t : ℝ) :
    Tendsto (fun n => uniformFraction (fun x : LabelledConfiguration (n / 2) (ε n) =>
      (Real.logb 2 (configurationOrder x) - center n (r n)) / (r n / Real.sqrt 24) ≤ t))
      atTop (𝓝 (((gaussianReal 0 1) (Set.Iic t)).toReal)) := by
  let ρ (n : ℕ) := (r n).toNNReal
  have hr : ∀ᶠ n in atTop, (ρ n : ℝ) = r n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Real.coe_toNNReal _ (hpos n hn).le
  have hρ : Tendsto (fun n => (ρ n : ℝ)) atTop atTop :=
    (tendsto_saddle_atTop hpos hsaddle).congr' (hr.mono fun _ h => h.symm)
  have heq : ∀ᶠ n in atTop, ((n / 2 : ℕ) : ℝ) =
      (ρ n : ℝ) / 2 + (ρ n : ℝ)^2 / 3 + (ρ n : ℝ)^4 / 96 := by
    filter_upwards [hr, eventually_ge_atTop 2] with n hn h
    simpa only [hn] using hsaddle n h
  apply (labelledProfile_order_cdf ε hρ heq t).congr'
  filter_upwards [hr, eventually_ge_atTop 2] with n hn h
  have hρpos : 0 < ρ n := by
    change (0 : ℝ) < (ρ n : ℝ)
    rw [hn]
    exact hpos n h
  let P (p : OrbitProfile) (S : Submodule (ZMod 2) (Fin (n / 2) → ZMod 2)) :=
    (Real.logb 2 (idealOrder p.2.toNat (p.1, Module.finrank (ZMod 2) S)) -
      center n (r n)) / (r n / Real.sqrt 24) ≤ t
  have hw := labelledConfiguration_probability (ρ n) hρpos (ε n) (n / 2) P
  rw [profile_conditional_expectation _ hρpos] at hw
  rw [hn]
  have hmem (p : ℕ → Prop) (k : ℕ) : (k ∈ {j | p j}) = p k := rfl
  simpa only [labelledProfileMean, subspaceRankLaw_real, configurationOrder, P, uniformFraction, hmem]
    using hw.symm

end Erdos1162

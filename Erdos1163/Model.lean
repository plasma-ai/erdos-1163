module

public import Erdos1162.BinaryOrderMarker
public import Erdos1162.ConditionedLimit
public import Erdos1162.ConfigurationEmbedding
public import Erdos1162.ConfigurationLocalLimit
public import Erdos1162.CountTransfer
public import Erdos1163.Statement
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Parity law in the labelled configuration model

In the finite labelled configuration model, the configuration order satisfies `goodOrder` (a power
of two in even degree, three times a power of two in odd degree) with probability one in even degree
(`configuration_model_even_probability`) and with probability tending to one in odd degree
(`configuration_model_odd_probability_tendsto_one`), so the probability tends to one as the degree
grows (`configuration_model_good_order_limit`). The odd case uses that the two marker sectors have
normalized rank masses with the same limit, while the prior marker odds grow like the positive
saddle parameter.
-/

@[expose] public section

open Erdos1162 Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Erdos1163

/-- In the finite model for even degree, the orbit profile has no ternary marker. -/
theorem configuration_model_even_probability (R : ℕ) :
    uniformFraction (fun x : DegreeConfiguration (2 * R) =>
      goodOrder (2 * R) (configurationOrder x)) = 1 := by
  have hparity : 2 * R % 2 = 0 := by omega
  have hevent : (fun x : DegreeConfiguration (2 * R) =>
      goodOrder (2 * R) (configurationOrder x)) = (fun _ => ¬False) := by
    funext x
    have hmarker : x.1.val.2 = false := by
      cases h : x.1.val.2
      · rfl
      · have himp := (mem_profileFiber.mp x.1.property).1 h
        simp [hparity] at himp
    have hgood : goodOrder (2 * R) (configurationOrder x) := by
      simpa [goodOrder, hparity] using (configurationOrder_is_two_power_iff x).2 hmarker
    exact propext (iff_of_true hgood (by simp))
  rw [hevent, uniformFraction_complement]
  simp [uniformFraction]

private theorem good_order_in_odd_configuration_iff (R : ℕ)
    (x : LabelledConfiguration R true) :
    goodOrder (2 * R + 1) (configurationOrder x) ↔
      oddOrderPart (configurationOrder x) = 3 := by
  have hparity : (2 * R + 1) % 2 ≠ 0 := by omega
  rw [configurationOrder, idealOrder_oddOrderPart]
  cases x.1.val.2 with
  | false =>
    simp only [Bool.toNat_false, pow_zero, show (1 : ℕ) ≠ 3 by decide, iff_false, goodOrder,
      ite_eq_right hparity, idealOrder, mul_one]
    rintro ⟨k, hk⟩
    have hd : 3 ∣ 2 ^ (Module.finrank (ZMod 2) x.2.2 + x.1.val.1.1.1.1 + x.1.val.1.2) :=
      hk ▸ dvd_mul_right 3 (2 ^ k)
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  | true =>
    refine iff_of_true ?_ (by simp)
    refine ⟨Module.finrank (ZMod 2) x.2.2 + x.1.val.1.1.1.1 + x.1.val.1.2, ?_⟩
    simp [idealOrder, mul_comm]

/-- In odd degree, the normalized rank masses of the two marker sectors have
the same limit. The prior marker odds grow like the positive saddle parameter. -/
theorem configuration_model_odd_probability_tendsto_one :
    Tendsto (fun R => uniformFraction (fun x : DegreeConfiguration (2 * R + 1) =>
      goodOrder (2 * R + 1) (configurationOrder x))) atTop (𝓝 1) := by
  obtain ⟨r, hpos, hsaddle⟩ := exists_saddle_sequence
  let ρ (R : ℕ) := (r (2 * R + 1)).toNNReal
  have hdegree : Tendsto (fun R : ℕ => 2 * R + 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun R hR => by omega
  have hreal : ∀ᶠ R in atTop, (ρ R : ℝ) = r (2 * R + 1) :=
    (eventually_ge_atTop 1).mono fun R hR => Real.coe_toNNReal _ (hpos _ (by omega)).le
  have hρ : Tendsto (fun R => (ρ R : ℝ)) atTop atTop :=
    ((tendsto_saddle_atTop hpos hsaddle).comp hdegree).congr' (hreal.mono fun _ h => h.symm)
  have hR : ∀ᶠ R : ℕ in atTop,
      (R : ℝ) = (ρ R : ℝ) / 2 + (ρ R : ℝ) ^ 2 / 3 + (ρ R : ℝ) ^ 4 / 96 := by
    filter_upwards [hreal, eventually_ge_atTop 1] with R he hR
    rw [he]
    simpa only [show (2 * R + 1) / 2 = R by omega] using hsaddle (2 * R + 1) (by omega)
  let modal (R : ℕ) :=
    (poissonMeasure ((ρ R) ^ 4 / 384)).real {⌊(ρ R : ℝ) ^ 4 / 384⌋₊}
  let D (s R : ℕ) := profileDegreeMass (ρ R) R s / modal R
  have hD (s : ℕ) (hs : s ≤ 1) : Tendsto (D s) atTop (𝓝 (1 / 4)) := by
    simpa only [D, modal, profileDegreeMass] using
      degree_mass_tendsto (R := fun R => R) (s := fun _ => s) hρ (.of_forall fun _ => hs) hR
  have hden : Tendsto (fun R => 1 + (ρ R : ℝ) / 6) atTop atTop := by
    exact tendsto_atTop_add_const_left _ 1 (hρ.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  have hfalse : Tendsto (fun R => markerMass true (ρ R) false) atTop (𝓝 0) := by
    simpa [markerMass, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  have htrue : Tendsto (fun R => markerMass true (ρ R) true) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hfalse
    rw [sub_zero] at h
    apply h.congr
    intro R
    have hm := markerMass_add true (ρ R)
    linarith only [hm]
  have hratio :
      Tendsto (fun R => markerMass true (ρ R) true * D 1 R /
        (markerMass true (ρ R) false * D 0 R + markerMass true (ρ R) true * D 1 R))
        atTop (𝓝 1) := by
    simpa only [Pi.div_def, one_mul, zero_mul, zero_add,
      div_self (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      (htrue.mul (hD 1 (by decide))).div
        ((hfalse.mul (hD 0 (by decide))).add (htrue.mul (hD 1 (by decide)))) (by norm_num)
  apply hratio.congr'
  filter_upwards [hρ.eventually_gt_atTop 0, eventually_ge_atTop 1] with R hr hR
  have hr' : 0 < ρ R := hr
  have hmodal : modal R ≠ 0 := (poissonMeasure_real_singleton_pos _
    (show 0 < (ρ R) ^ 4 / 384 by positivity)).ne'
  calc
    _ = sectorProbability (ρ R) R true true := by
      simp only [D, sectorProbability, Bool.toNat_false, Bool.toNat_true,
        ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ hmodal]
    _ = uniformFraction (fun x : LabelledConfiguration R true =>
          goodOrder (2 * R + 1) (configurationOrder x)) := by
      simpa only [good_order_in_odd_configuration_iff, Bool.toNat_true, pow_one] using
        (configuration_oddOrderPart_probability hr' R hR true true).symm
    _ = _ := by
      let prob (k : ℕ) (ε : Bool) := uniformFraction (fun x : LabelledConfiguration k ε =>
        goodOrder (2 * R + 1) (configurationOrder x))
      change prob R true = prob ((2 * R + 1) / 2) (decide ((2 * R + 1) % 2 = 1))
      rw [show (2 * R + 1) / 2 = R by omega]
      simp

/-- The finite configuration model has the required parity-dependent order
with probability tending to one as the degree grows. -/
theorem configuration_model_good_order_limit :
    Tendsto (fun n => uniformFraction (fun x : DegreeConfiguration n =>
      goodOrder n (configurationOrder x))) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp configuration_model_odd_probability_tendsto_one ε hε)
  filter_upwards [eventually_ge_atTop (2 * N)] with n hn
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hdegree : 2 * (n / 2) = n := by omega
    rw [← hdegree, configuration_model_even_probability, dist_self]
    exact hε
  · obtain ⟨R, rfl⟩ : ∃ R : ℕ, n = 2 * R + 1 := ⟨n / 2, by omega⟩
    exact hN R (by omega)

end Erdos1163

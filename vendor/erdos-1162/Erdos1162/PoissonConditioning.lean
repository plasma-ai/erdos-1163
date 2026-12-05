module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Poisson modes and the residue condition on the heavy rank

For a positive Poisson rate `r`, `poisson_mass_le_mode` gives a mode at `⌊r⌋`, and
`poisson_mass_relative_gap` bounds the relative loss at `k` by `(|k-r|+1)²/r`. The weight
`poissonDegreeWeight r R L` divides the probability of filling rank `R` from light rank `L` and a
Poisson count of weight four by the modal mass. `poissonDegreeWeight_residue_gap` compares this
weight with the indicator of `L ≡ R (mod 4)`, and `poissonDegreeWeight_integral_gap` controls the
error on each event by a light-rank second moment.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

private theorem poisson_mass_succ (r : ℝ≥0) (k : ℕ) :
    ((k : ℝ) + 1) * (poissonMeasure r).real {k + 1} =
      r * (poissonMeasure r).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add_one, pow_succ]
  have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  field_simp

/-- The point at the floor of the rate is a mode of the Poisson measure. -/
theorem poisson_mass_le_mode {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    (poissonMeasure r).real {k} ≤ (poissonMeasure r).real {⌊(r : ℝ)⌋₊} := by
  let m := ⌊(r : ℝ)⌋₊
  let p (i : ℕ) := (poissonMeasure r).real {i}
  have hpos (i : ℕ) : 0 < p i := poissonMeasure_real_singleton_pos i hr
  have hrec (i : ℕ) : ((i : ℝ) + 1) * p (i + 1) = r * p i := poisson_mass_succ r i
  have hm : (m : ℝ) ≤ r := Nat.floor_le r.2
  have hm' : (r : ℝ) < m + 1 := Nat.lt_floor_add_one _
  rcases le_total k m with h | h
  · have hmono : MonotoneOn p (Set.Iic m) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Iic
      intro i _ _ hi
      have hi' : ((i : ℝ) + 1) ≤ m := by exact_mod_cast (show i + 1 ≤ m from hi)
      have hprod := mul_le_mul_of_nonneg_right (hi'.trans hm) (hpos i).le
      rw [← hrec] at hprod
      exact le_of_mul_le_mul_left hprod (by positivity)
    exact hmono (show k ≤ m from h) (show m ≤ m from le_rfl) h
  · have hanti : AntitoneOn p (Set.Ici m) := by
      apply antitoneOn_nat_Ici_of_succ_le
      intro i hi
      have hi' : (m : ℝ) ≤ i := by exact_mod_cast hi
      have hprod := mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ i + 1 by linarith) (hpos i).le
      rw [← hrec] at hprod
      exact le_of_mul_le_mul_left hprod (by positivity)
    exact hanti (show m ≤ m from le_rfl) (show m ≤ k from h) h

/-- A global quadratic bound for the loss from the modal Poisson probability.
In a window of width little-o of the square root of the rate, the mass is
uniformly asymptotic to the modal mass. -/
theorem poisson_mass_relative_gap {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    1 - (poissonMeasure r).real {k} / (poissonMeasure r).real {⌊(r : ℝ)⌋₊} ≤
      (|(k : ℝ) - r| + 1) ^ 2 / r := by
  let m := ⌊(r : ℝ)⌋₊
  let p (i : ℕ) := (poissonMeasure r).real {i}
  let w (i : ℕ) := p i / p m
  let D := |(k : ℝ) - r| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hr' : (0 : ℝ) < r := hr
  have hp : 0 < p m := poissonMeasure_real_singleton_pos _ hr
  have hm : (m : ℝ) ≤ r := Nat.floor_le r.2
  have hm' : (r : ℝ) < m + 1 := Nat.lt_floor_add_one _
  have hw (i : ℕ) : 0 ≤ w i := div_nonneg (measureReal_nonneg) hp.le
  have hw' (i : ℕ) : w i ≤ 1 := (div_le_one hp).2 (poisson_mass_le_mode hr i)
  have hw_m : w m = 1 := div_self hp.ne'
  have hstep (i : ℕ) : dist (w i) (w (i + 1)) = w (i + 1) * |(i : ℝ) + 1 - r| / r := by
    have hrec := poisson_mass_succ r i
    change ((i : ℝ) + 1) * p (i + 1) = r * p i at hrec
    have hsub : w i - w (i + 1) = w (i + 1) * ((i : ℝ) + 1 - r) / r := by
      dsimp [w]
      field_simp
      linarith [hrec]
    rw [Real.dist_eq, hsub, abs_div, abs_mul, abs_of_nonneg (hw _), abs_of_pos hr']
  have hinterval (a b : ℕ) (hab : a ≤ b)
      (hin : ∀ i : ℕ, a ≤ i → i < b → |(i : ℝ) + 1 - r| ≤ D)
      (hwidth : (b : ℝ) - a ≤ D) : dist (w a) (w b) ≤ D ^ 2 / r := by
    calc
      dist (w a) (w b) ≤ ∑ _i ∈ Finset.Ico a b, D / (r : ℝ) := by
        apply dist_le_Ico_sum_of_dist_le hab
        intro i hai hib
        rw [hstep]
        apply div_le_div_of_nonneg_right _ hr'.le
        calc
          _ ≤ 1 * |(i : ℝ) + 1 - r| := mul_le_mul_of_nonneg_right (hw' _) (abs_nonneg _)
          _ ≤ _ := by simpa using hin i hai hib
      _ = ((b : ℝ) - a) * (D / r) := by simp [Nat.cast_sub hab]
      _ ≤ D * (D / r) := mul_le_mul_of_nonneg_right hwidth (div_nonneg hD hr'.le)
      _ = _ := by ring
  have hlow := neg_abs_le ((k : ℝ) - r)
  have hhigh := le_abs_self ((k : ℝ) - r)
  have hclose : dist (w m) (w k) ≤ D ^ 2 / r := by
    rcases le_total m k with h | h
    · apply hinterval m k h
      · intro i hi hi'
        have h₁ : (m : ℝ) ≤ i := by exact_mod_cast hi
        have h₂ : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi'
        dsimp [D]
        exact abs_le.2 ⟨by linarith [abs_nonneg ((k : ℝ) - r)], by linarith⟩
      · dsimp [D]; linarith
    · rw [dist_comm]
      apply hinterval k m h
      · intro i hi hi'
        have h₁ : (k : ℝ) ≤ i := by exact_mod_cast hi
        have h₂ : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi'
        dsimp [D]
        exact abs_le.2 ⟨by linarith, by linarith [abs_nonneg ((k : ℝ) - r)]⟩
      · dsimp [D]; linarith
  rw [Real.dist_eq, hw_m, abs_of_nonneg (sub_nonneg.2 (hw' k))] at hclose
  exact hclose

/-- Relative likelihood that the Poisson coordinate fills the remaining rank
when its contribution to that rank is four times its value. -/
@[expose] noncomputable def poissonDegreeWeight (r : ℝ≥0) (R L : ℕ) : ℝ :=
  if L ≤ R ∧ L % 4 = R % 4 then
    (poissonMeasure r).real {(R - L) / 4} / (poissonMeasure r).real {⌊(r : ℝ)⌋₊}
  else 0

theorem poissonDegreeWeight_mem_Icc {r : ℝ≥0} (hr : 0 < r) (R L : ℕ) :
    poissonDegreeWeight r R L ∈ Set.Icc (0 : ℝ) 1 := by
  unfold poissonDegreeWeight
  split
  · exact ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
      (div_le_one (poissonMeasure_real_singleton_pos _ hr)).2 (poisson_mass_le_mode hr _)⟩
  · simp

/-- Replacing the heavy coordinate by a residue constraint costs at most the
squared deviation of the light rank, up to the Poisson rate in the denominator.
This bound also covers proposed light ranks larger than the total rank. -/
theorem poissonDegreeWeight_residue_gap {r : ℝ≥0} (hr : 0 < r) (R L : ℕ) :
    |(if L % 4 = R % 4 then (1 : ℝ) else 0) - poissonDegreeWeight r R L| ≤
      (|((R : ℝ) - L) / 4 - r| + 1) ^ 2 / r := by
  have hr' : (0 : ℝ) < r := hr
  by_cases hres : L % 4 = R % 4
  · rw [if_pos hres, abs_of_nonneg (sub_nonneg.2 (poissonDegreeWeight_mem_Icc hr R L).2)]
    by_cases hle : L ≤ R
    · rw [poissonDegreeWeight, if_pos ⟨hle, hres⟩]
      have hnat : 4 * ((R - L) / 4) + L = R := by omega
      have hreal : (4 : ℝ) * ↑((R - L) / 4) + ↑L = ↑R := by exact_mod_cast hnat
      have heq : (↑((R - L) / 4) : ℝ) = (R - L) / 4 := by linarith
      simpa only [heq] using poisson_mass_relative_gap hr ((R - L) / 4)
    · rw [poissonDegreeWeight, if_neg (by simp [hle]), sub_zero]
      have hlt : (R : ℝ) < L := by exact_mod_cast (lt_of_not_ge hle)
      rw [abs_of_nonpos (show ((R : ℝ) - L) / 4 - r ≤ 0 by linarith), le_div_iff₀ hr']
      have hnonpos : 0 ≤ -(((R : ℝ) - L) / 4 - r) := by linarith
      nlinarith [sq_nonneg (-(((R : ℝ) - L) / 4 - r))]
  · rw [if_neg hres, poissonDegreeWeight, if_neg (by simp [hres]), sub_self, abs_zero]
    positivity

/-- The integrated error of replacing the heavy Poisson rank condition by a
congruence is controlled uniformly over events by a light-rank second moment. -/
theorem poissonDegreeWeight_integral_gap {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℝ≥0} (hr : 0 < r) (R : ℕ)
    {L : Ω → ℕ} (hL : Measurable L) (B : Set Ω)
    (h₂ : Integrable (fun x => ((L x : ℝ) - ((R : ℝ) - 4 * r)) ^ 2) μ) :
    |(∫ x in B, poissonDegreeWeight r R (L x) ∂μ) -
      μ.real (B ∩ {x | L x % 4 = R % 4})| ≤
      ((∫ x, ((L x : ℝ) - ((R : ℝ) - 4 * r)) ^ 2 ∂μ) / 8 + 2) / r := by
  classical
  let C := {x | L x % 4 = R % 4}
  let w := fun x => poissonDegreeWeight r R (L x)
  let v := C.indicator (fun _ => (1 : ℝ))
  let q := fun x => ((L x : ℝ) - ((R : ℝ) - 4 * r)) ^ 2
  let g := fun x => (q x / 8 + 2) / (r : ℝ)
  have hC : MeasurableSet C := hL (t := {k : ℕ | k % 4 = R % 4}) .of_discrete
  have hw : Integrable w μ := by
    have hm : Measurable w := (show Measurable (poissonDegreeWeight r R) from .of_discrete).comp hL
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      simpa only [w, Real.norm_eq_abs, abs_of_nonneg (poissonDegreeWeight_mem_Icc hr R (L x)).1]
        using (poissonDegreeWeight_mem_Icc hr R (L x)).2
  have hv : Integrable v μ := (integrable_const _).indicator hC
  have hg : Integrable g μ := ((h₂.div_const _).add (integrable_const _)).div_const _
  have hpoint (x : Ω) : |w x - v x| ≤ g x := by
    have h := poissonDegreeWeight_residue_gap hr R (L x)
    rw [abs_sub_comm] at h
    have hvx : v x = (if L x % 4 = R % 4 then (1 : ℝ) else 0) := by
      by_cases hx : L x % 4 = R % 4 <;> simp [v, C, hx]
    rw [hvx]
    apply h.trans
    apply div_le_div_of_nonneg_right _ r.2
    change (|((R : ℝ) - L x) / 4 - r| + 1) ^ 2 ≤ _ / 8 + 2
    dsimp [q]
    let z := ((R : ℝ) - (L x : ℝ)) / 4 - r
    have hz : (L x : ℝ) - ((R : ℝ) - 4 * r) = -4 * z := by dsimp [z]; ring
    rw [hz]
    change (|z| + 1) ^ 2 ≤ _ / 8 + 2
    nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
  have hvB : ∫ x in B, v x ∂μ = μ.real (B ∩ C) := by
    change (∫ x, C.indicator 1 x ∂μ.restrict B) = _
    rw [integral_indicator_one hC, measureReal_def, Measure.restrict_apply hC, Set.inter_comm]
    rfl
  rw [← hvB, ← integral_sub hw.integrableOn hv.integrableOn]
  calc
    _ ≤ ∫ x in B, |w x - v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x in B, g x ∂μ := integral_mono (hw.sub hv).abs.integrableOn hg.integrableOn hpoint
    _ ≤ ∫ x, g x ∂μ := setIntegral_le_integral hg (ae_of_all _ fun x => by dsimp [g, q]; positivity)
    _ = _ := by
      dsimp [g, q]
      rw [integral_div, integral_add (h₂.div_const _) (integrable_const _), integral_div]
      simp

end Erdos1162

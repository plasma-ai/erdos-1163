module

public import Erdos1162.IdealLocalLimit
public import Erdos1162.ConfigurationLaw
public import Mathlib.Data.Nat.Factorization.Basic
import Erdos1162.ConditionedLimit

/-!
# Odd order part and sector probabilities of configurations

For `r > 0` and `R ≥ 1`, `configuration_oddOrderPart_probability` identifies the probability that a
uniform labelled configuration has odd order part `3^s` with `sectorProbability r R ε s`.
`configuration_exponent_joint` factors the joint probability for this odd part and a specified
exponent of two through the ideal order measure. If `r → ∞` and eventually
`R = ⌊n/2⌋ = r/2 + r²/3 + r⁴/96`, then eventually every marker `s` allowed by the parity flag `ε`
has probability at least `1/(3r)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

/-- Probability of an odd marker under the labelled weights at the required degree. -/
noncomputable def sectorProbability (r : ℝ≥0) (R : ℕ) (ε s : Bool) : ℝ :=
  let w (t : Bool) := markerMass ε r t * profileDegreeMass r R t.toNat
  w s / (w false + w true)

/-- The part of an integer order left after dividing out its power of two. -/
def oddOrderPart (m : ℕ) : ℕ := m / 2 ^ (m.factorization 2)

@[simp] theorem idealOrder_factorization_two (s : ℕ) (x : IdealSample) :
    (idealOrder s x).factorization 2 = x.2 + x.1.1.1.1 + x.1.2 := by
  simp [idealOrder, Nat.factorization_mul (by positivity : 2 ^ (x.2+x.1.1.1.1+x.1.2) ≠ 0)
    (by positivity : 3^s ≠ 0), Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]

@[simp] theorem idealOrder_oddOrderPart (s : ℕ) (x : IdealSample) :
    oddOrderPart (idealOrder s x) = 3^s := by
  rw [oddOrderPart, idealOrder_factorization_two, idealOrder, Nat.mul_div_cancel_left _ (by positivity)]

private theorem configuration_marked_event {r : ℝ≥0} (hr : 0 < r) (R : ℕ) (ε s : Bool)
    (P : ℕ → Prop) :
    uniformFraction (fun x : LabelledConfiguration R ε => x.1.val.2 = s ∧ P (configurationOrder x)) =
      sectorProbability r R ε s * (idealOrderMeasure r R s.toNat).real {x | P (idealOrder s.toNat x)} := by
  classical
  let S := Submodule (ZMod 2) (Fin R → ZMod 2)
  let f (p : OrbitProfile) := (subspaceRankLaw R).real {k | P (idealOrder p.2.toNat (p.1,k))}
  let G (p : OrbitProfile) := if p.2 = s then f p else 0
  have hp (p : OrbitProfile) :
      uniformFraction (fun u : S => p.2 = s ∧ P (idealOrder p.2.toNat (p.1, Module.finrank (ZMod 2) u))) =
        G p := by
    by_cases he : p.2 = s
    · simp only [he, true_and, G, if_true, f, subspaceRankLaw_real, uniformFraction]
      rfl
    · simp [G, he, uniformFraction]
  have h := labelledConfiguration_probability r hr ε R
    (fun p (u : S) => p.2 = s ∧ P (idealOrder p.2.toNat (p.1, Module.finrank (ZMod 2) u)))
  rw [profile_conditional_expectation r hr] at h
  simp_rw [hp] at h
  change _ = labelledProfileMean R ε G at h
  rw [labelledProfileMean_eq_mixture r hr] at h
  rw [show uniformFraction (fun x : LabelledConfiguration R ε => x.1.val.2 = s ∧ P (configurationOrder x)) = _ from h,
    idealOrderMeasure_real_eq_profileDegreeMean, sectorProbability]
  cases s <;> simp [G, f, profileDegreeMean, Set.preimage] <;> ring

theorem configuration_oddOrderPart_probability {r : ℝ≥0} (hr : 0 < r) (R : ℕ) (hR : 1 ≤ R)
    (ε s : Bool) :
    uniformFraction (fun x : LabelledConfiguration R ε => oddOrderPart (configurationOrder x) = 3^s.toNat) =
      sectorProbability r R ε s := by
  have hm : 0 < profileDegreeMass r R s.toNat :=
    (profile_degree_mass_pos_iff hr _ _).2 (by cases s <;> simp_all)
  have he (x : LabelledConfiguration R ε) :
      oddOrderPart (configurationOrder x) = 3^s.toNat ↔ x.1.val.2 = s := by
    rw [configurationOrder, idealOrder_oddOrderPart]
    cases s <;> cases x.1.val.2 <;> decide
  simp_rw [he]
  unfold profileDegreeMass at hm
  have ht := configuration_marked_event hr R ε s (fun _ => True)
  simpa [idealOrderMeasure_real_eq_profileDegreeMean, profileDegreeMean, profileDegreeMass,
    div_self hm.ne'] using ht

theorem configuration_exponent_joint {r : ℝ≥0} (hr : 0 < r) (R : ℕ) (ε s : Bool) (h : ℤ) :
    uniformFraction (fun x : LabelledConfiguration R ε =>
      oddOrderPart (configurationOrder x) = 3^s.toNat ∧ ((configurationOrder x).factorization 2 : ℤ) = h) =
      sectorProbability r R ε s * (idealOrderMeasure r R s.toNat).real
        {x | (x.2 + x.1.1.1.1 + x.1.2 : ℤ) = h} := by
  have he (x : LabelledConfiguration R ε) :
      oddOrderPart (configurationOrder x) = 3^s.toNat ↔ x.1.val.2 = s := by
    rw [configurationOrder, idealOrder_oddOrderPart]
    cases s <;> cases x.1.val.2 <;> decide
  simp_rw [he]
  simpa using configuration_marked_event hr R ε s (fun m => (m.factorization 2 : ℤ) = h)

/-- Every admissible marker has probability at least a constant times 1/r,
including the rare power-of-two sector in odd degree. -/
theorem sectorProbability_lower {r : ℕ → ℝ≥0} (hr : Tendsto (fun n => (r n : ℝ)) atTop atTop)
    (hR : ∀ᶠ n in atTop, ((n/2 : ℕ) : ℝ) = (r n : ℝ)/2 + (r n : ℝ)^2/3 + (r n : ℝ)^4/96) :
    ∀ᶠ n in atTop, ∀ ε s : Bool, (s = true → ε = true) →
      1 ≤ 3 * (r n : ℝ) * sectorProbability (r n) (n/2) ε s := by
  have hD (s : Bool) := degree_mass_tendsto hr
    (s := fun _ => s.toNat) (.of_forall fun _ => by cases s <;> simp) hR
  filter_upwards [hr.eventually_gt_atTop 6, (hD false).eventually_const_lt (by norm_num : (1/8:ℝ)<1/4),
    (hD true).eventually_const_lt (by norm_num : (1/8:ℝ)<1/4),
    (hD false).eventually_lt_const (by norm_num : (1/4:ℝ)<3/8),
    (hD true).eventually_lt_const (by norm_num : (1/4:ℝ)<3/8)] with n hn hlo₀ hlo₁ hhi₀ hhi₁
  intro ε s hfit
  let M := (poissonMeasure ((r n)^4/384)).real {⌊(r n : ℝ)^4/384⌋₊}
  have hrn : 0 < r n := by change (0:ℝ) < r n; linarith
  have hM : 0 < M := poissonMeasure_real_singleton_pos _ (by positivity)
  let D (t : Bool) := profileDegreeMass (r n) (n/2) t.toNat
  change 1/8 < D false/M at hlo₀
  change 1/8 < D true/M at hlo₁
  change D false/M < 3/8 at hhi₀
  change D true/M < 3/8 at hhi₁
  have hlo (t) : M/8 < D t := by
    cases t <;> first | linarith only [(lt_div_iff₀ hM).mp hlo₀] | linarith only [(lt_div_iff₀ hM).mp hlo₁]
  have hhi (t) : D t < 3*M/8 := by
    cases t <;> first | linarith only [(div_lt_iff₀ hM).mp hhi₀] | linarith only [(div_lt_iff₀ hM).mp hhi₁]
  let m := markerMass ε (r n)
  have hm (t) : 0 ≤ m t := by dsimp [m, markerMass]; split <;> positivity
  have hms : 1 ≤ (r n : ℝ) * m s := by
    have hreal : (1:ℝ) ≤ r n := by linarith
    have hinv : 0 < 1 + (r n : ℝ)/6 := by positivity
    cases ε <;> cases s
    · simpa [m, markerMass] using hreal
    · exact Bool.noConfusion (hfit rfl)
    · simp only [m, markerMass, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false,
        Bool.toNat_false, pow_zero, if_true]
      rw [← mul_div_assoc, le_div_iff₀ hinv]
      linarith
    · simp only [m, markerMass, Bool.not_true, Bool.true_and, Bool.false_eq_true, if_false,
        Bool.toNat_true, pow_one, if_true]
      rw [← mul_div_assoc, le_div_iff₀ hinv]
      nlinarith [mul_nonneg (show 0 ≤ (r n : ℝ)-6 by linarith) (show 0 ≤ (r n : ℝ)+5 by linarith)]
  have hsum := markerMass_add ε (r n)
  change m false + m true = 1 at hsum
  have hbot : 0 < m false * D false + m true * D true := by
    have h0 : 0 < m false := by cases ε <;> simp [m, markerMass]; positivity
    exact add_pos_of_pos_of_nonneg (mul_pos h0 (by linarith [hlo false])) (mul_nonneg (hm _) (by linarith [hlo true]))
  change 1 ≤ 3 * (r n : ℝ) * (m s * D s / _)
  rw [← mul_div_assoc, le_div_iff₀ hbot, one_mul]
  have htop := add_le_add (mul_le_mul_of_nonneg_left (hhi false).le (hm false))
    (mul_le_mul_of_nonneg_left (hhi true).le (hm true))
  rw [← add_mul, hsum, one_mul] at htop
  apply htop.trans
  have hs := mul_le_mul_of_nonneg_right hms (show 0 ≤ D s by linarith [hlo s])
  linarith only [hs, hlo s]

end Erdos1162

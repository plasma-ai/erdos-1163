module

public import Erdos1162.ProfileWeights
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Poisson profile measure conditioned on rank

Under `profileMeasure r` the four even orbit counts are independent Poisson variables with rates
`r²/8`, `r²/24`, `r/2` and `r⁴/384` (`profileMeasure_real_singleton`). Conditioning on rank `R` and
marker `s` gives ratios of finite sums over `evenProfileFiber R s` (`profileFraction_eq_sum`), which
for `r > 0` equal the normalized labelled profile weights (`profileFraction_eq_weights`). For
`r > 0`, `labelledProfileMean_eq_mixture` writes the labelled profile mean as a mixture of the two
marker sectors, and for eventually positive parameters `labelledProfileMean_tendsto` passes a common
limit of both fixed-marker means to it for every sequence of parities.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Erdos1162

/-- The joint mass of an orbit profile factors in the order B, V, A, E. -/
theorem profileMeasure_real_singleton (r : ℝ≥0) (b v a e : ℕ) :
    (profileMeasure r).real {(((b, v), a), e)} =
      (poissonMeasure (r ^ 2 / 8)).real {b} *
      (poissonMeasure (r ^ 2 / 24)).real {v} *
      (poissonMeasure (r / 2)).real {a} *
      (poissonMeasure (r ^ 4 / 384)).real {e} := by
  simp only [profileMeasure, lightMeasure, pairMeasure, measureReal_def,
    ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]

/-- Integration at fixed rank and marker reduces to a finite sum of profile masses. -/
theorem setIntegral_profile_degree (r : ℝ≥0) (R s : ℕ) (f : EvenProfile → ℝ) :
    ∫ p in {p : EvenProfile | lightDegree s p.1 + 4 * p.2 = R}, f p ∂profileMeasure r =
      ∑ p ∈ evenProfileFiber R s, (profileMeasure r).real {p} * f p := by
  have hfib : {p : EvenProfile | lightDegree s p.1 + 4 * p.2 = R} =
      (evenProfileFiber R s : Set EvenProfile) := by
    ext p
    simp
  rw [hfib, setIntegral_finset _ .finset]
  simp

/-- A conditional probability is the ratio of two sums on the same finite rank fiber. -/
theorem profileFraction_eq_sum (r : ℝ≥0) (R s : ℕ) (u : Set EvenProfile) :
    profileFraction r R s u =
      (∑ p ∈ evenProfileFiber R s, u.indicator (fun p => (profileMeasure r).real {p}) p) /
        (∑ p ∈ evenProfileFiber R s, (profileMeasure r).real {p}) := by
  classical
  let S := evenProfileFiber R s
  have hfib : {p : EvenProfile | lightDegree s p.1 + 4 * p.2 = R} = (S : Set EvenProfile) := by
    ext p
    simp [S]
  have hu : {p : EvenProfile | p ∈ u ∧ lightDegree s p.1 + 4 * p.2 = R} =
      (S.filter (fun p => p ∈ u) : Set EvenProfile) := by
    ext p
    simp [S, and_comm]
  rw [profileFraction, hu, hfib, ← sum_measureReal_singleton, ← sum_measureReal_singleton,
    Finset.sum_filter]
  simp [S, Set.indicator_apply]

private theorem profile_degree_empty {R s : ℕ} (h : R < s) :
    {p : EvenProfile | lightDegree s p.1 + 4 * p.2 = R} = ∅ := by
  ext p
  simp [lightDegree]
  omega

/-- For a positive tilt, the rank event is possible precisely when the marker fits. -/
theorem profile_degree_mass_pos_iff {r : ℝ≥0} (hr : 0 < r) (R s : ℕ) :
    0 < (profileMeasure r).real {p | lightDegree s p.1 + 4 * p.2 = R} ↔ s ≤ R := by
  constructor
  · intro h
    by_contra! hlt
    simp [profile_degree_empty hlt] at h
  · intro hs
    let p : EvenProfile := (((0, 0), R - s), 0)
    have hp : ({p} : Set EvenProfile) ⊆ {q | lightDegree s q.1 + 4 * q.2 = R} := by
      simpa [p, lightDegree] using Nat.sub_add_cancel hs
    apply lt_of_lt_of_le _ (measureReal_mono hp)
    rw [show (profileMeasure r).real {p} = _ from profileMeasure_real_singleton r 0 0 (R - s) 0]
    apply mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_
    all_goals (apply poissonMeasure_real_singleton_pos; positivity)

/-- The probability of observing the required total rank at a fixed marker. -/
noncomputable def profileDegreeMass (r : ℝ≥0) (R s : ℕ) : ℝ :=
  (profileMeasure r).real {p | lightDegree s p.1 + 4 * p.2 = R}

/-- The conditional mean over the four Poisson coordinates at a fixed rank and marker. -/
noncomputable def profileDegreeMean (r : ℝ≥0) (R s : ℕ) (f : EvenProfile → ℝ) : ℝ :=
  (∫ p in {p | lightDegree s p.1 + 4 * p.2 = R}, f p ∂profileMeasure r) /
    profileDegreeMass r R s

/-- The expectation under the normalized labelled orbit weights. -/
noncomputable def labelledProfileMean (R : ℕ) (ε : Bool) (f : OrbitProfile → ℝ) : ℝ :=
  (∑ p ∈ profileFiber R ε, profileWeight p * f p) / ∑ p ∈ profileFiber R ε, profileWeight p

private theorem tiltedProfileMass_eq_joint (r : ℝ≥0) (ε : Bool) (p : OrbitProfile) :
    tiltedProfileMass r ε p = (profileMeasure r).real {p.1} * markerMass ε r p.2 := by
  rcases p with ⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩
  rw [tiltedProfileMass, profileMeasure_real_singleton]

/-- At a fixed marker, the degree-conditioned Poisson law has the normalized labelled weights. -/
theorem profileFraction_eq_weights (r : ℝ≥0) (hr : 0 < r) (R : ℕ) (s : Bool) (u : Set EvenProfile) :
    profileFraction r R s.toNat u =
      (∑ q ∈ evenProfileFiber R s.toNat, u.indicator (fun q => profileWeight (q, s)) q) /
        (∑ q ∈ evenProfileFiber R s.toNat, profileWeight (q, s)) := by
  classical
  have hs : 0 < markerMass true r s := by
    cases s <;> simp [markerMass] <;> positivity
  let c := profileTiltFactor r true R / markerMass true r s
  have hc : 0 < c := div_pos (profileTiltFactor_pos r hr true R) hs
  have hatom (q : EvenProfile) (hq : q ∈ evenProfileFiber R s.toNat) :
      (profileMeasure r).real {q} = c * profileWeight (q, s) := by
    have hp : (q, s) ∈ profileFiber R true := mem_profileFiber.2 ⟨fun _ => rfl,
      mem_evenProfileFiber.1 hq⟩
    have hm := tiltedProfileMass_eq (r := r) hp
    rw [tiltedProfileMass_eq_joint] at hm
    change (profileMeasure r).real {q} * markerMass true r s = _ at hm
    rw [show c * profileWeight (q, s) = (profileTiltFactor r true R * profileWeight (q, s)) /
      markerMass true r s by dsimp [c]; ring]
    exact (eq_div_iff hs.ne').2 hm
  have he (q : EvenProfile) (hq : q ∈ evenProfileFiber R s.toNat) :
      u.indicator (fun p => (profileMeasure r).real {p}) q =
        c * u.indicator (fun p => profileWeight (p, s)) q := by
    by_cases hq' : q ∈ u <;> simp [hq', hatom q hq]
  rw [profileFraction_eq_sum, Finset.sum_congr rfl he, Finset.sum_congr rfl hatom,
    ← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']

set_option backward.isDefEq.respectTransparency false in
private theorem sum_tilted_eq_integrals (r : ℝ≥0) (ε : Bool) (R : ℕ) (f : OrbitProfile → ℝ) :
    ∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p * f p =
      markerMass ε r false *
        (∫ q in {q | lightDegree 0 q.1 + 4 * q.2 = R}, f (q, false) ∂profileMeasure r) +
      markerMass ε r true *
        (∫ q in {q | lightDegree 1 q.1 + 4 * q.2 = R}, f (q, true) ∂profileMeasure r) := by
  classical
  rw [setIntegral_profile_degree, setIntegral_profile_degree]
  simp_rw [tiltedProfileMass_eq_joint, mul_assoc, mul_left_comm ((profileMeasure r).real _)]
  have hd : Disjoint (evenProfileFiber R 0 ×ˢ ({false} : Finset Bool))
      (evenProfileFiber R 1 ×ˢ ({true} : Finset Bool)) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨p, s⟩ h₀ h₁
    have hs₀ : s = false := Finset.mem_singleton.mp (Finset.mem_product.mp h₀).2
    have hs₁ : s = true := Finset.mem_singleton.mp (Finset.mem_product.mp h₁).2
    simp [hs₀] at hs₁
  cases ε
  · simp [profileFiber, markerMass, Finset.mul_sum]
  · unfold profileFiber
    simp only [ite_true]
    rw [Finset.sum_union hd]
    simp [markerMass, Finset.mul_sum]

private theorem markerMass_nonneg (ε : Bool) (r : ℝ≥0) (s : Bool) : 0 ≤ markerMass ε r s := by
  cases ε <;> cases s <;> simp [markerMass] <;> positivity

private theorem markerMass_false_pos (ε : Bool) (r : ℝ≥0) : 0 < markerMass ε r false := by
  cases ε <;> simp [markerMass]
  positivity

/-- The weights of the two marker sectors include their probabilities of meeting the rank. -/
theorem labelledProfileMean_eq_mixture (r : ℝ≥0) (hr : 0 < r) (R : ℕ)
    (ε : Bool) (f : OrbitProfile → ℝ) :
    let w (s : Bool) := markerMass ε r s * profileDegreeMass r R s.toNat
    let m (s : Bool) := profileDegreeMean r R s.toNat (fun q => f (q, s))
    labelledProfileMean R ε f = (w false * m false + w true * m true) / (w false + w true) := by
  have hi (s : Bool) :
      profileDegreeMass r R s.toNat * profileDegreeMean r R s.toNat (fun q => f (q, s)) =
        ∫ q in {q | lightDegree s.toNat q.1 + 4 * q.2 = R}, f (q, s) ∂profileMeasure r := by
    by_cases hs : s.toNat ≤ R
    · have hm : 0 < profileDegreeMass r R s.toNat := (profile_degree_mass_pos_iff hr _ _).2 hs
      rw [profileDegreeMean, mul_div_cancel₀ _ hm.ne']
    · simp [profileDegreeMass, profileDegreeMean, profile_degree_empty (lt_of_not_ge hs)]
  have den := sum_tilted_eq_integrals r ε R (fun _ => (1 : ℝ))
  simp at den
  dsimp only
  rw [labelledProfileMean, ← profile_conditional_expectation r hr, sum_tilted_eq_integrals, den,
    mul_assoc, hi, mul_assoc, hi]
  rfl

/-- If both fixed markers give the same limiting mean, the normalized orbit weights
give that limit for every sequence of parities. -/
theorem labelledProfileMean_tendsto {r : ℕ → ℝ≥0} {R : ℕ → ℕ} {ε : ℕ → Bool}
    {f : ℕ → OrbitProfile → ℝ} {a : ℝ} (hr : ∀ᶠ n in atTop, 0 < r n)
    (h : ∀ s : Bool, Tendsto (fun n => profileDegreeMean (r n) (R n) s.toNat
      (fun q => f n (q, s))) atTop (𝓝 a)) :
    Tendsto (fun n => labelledProfileMean (R n) (ε n) (f n)) atTop (𝓝 a) := by
  let m (s : Bool) (n : ℕ) := profileDegreeMean (r n) (R n) s.toNat (fun q => f n (q, s))
  have hb : ∀ᶠ n in atTop, labelledProfileMean (R n) (ε n) (f n) ∈
      Set.Icc (min (m false n) (m true n)) (max (m false n) (m true n)) := by
    filter_upwards [hr] with n hn
    let w (s : Bool) := markerMass (ε n) (r n) s * profileDegreeMass (r n) (R n) s.toNat
    have hw (s : Bool) : 0 ≤ w s := mul_nonneg (markerMass_nonneg _ _ _) measureReal_nonneg
    have hwpos : 0 < w false + w true := by
      have h₀ : 0 < w false := mul_pos (markerMass_false_pos _ _)
        ((profile_degree_mass_pos_iff hn _ _).2 (Nat.zero_le _))
      linarith [hw true]
    rw [labelledProfileMean_eq_mixture _ hn]
    change min _ _ ≤ (w false * m false n + w true * m true n) / (w false + w true) ∧
      (w false * m false n + w true * m true n) / (w false + w true) ≤ max _ _
    constructor
    · apply (le_div_iff₀ hwpos).2
      rw [mul_add, mul_comm _ (w false), mul_comm _ (w true)]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (hw false))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (hw true))
    · apply (div_le_iff₀ hwpos).2
      rw [mul_add, mul_comm _ (w false), mul_comm _ (w true)]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (hw false))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (hw true))
  have hlo := (h false).min (h true)
  have hhi := (h false).max (h true)
  simp only [min_self] at hlo
  simp only [max_self] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hb.mono fun _ x => x.1)
    (hb.mono fun _ x => x.2)

end Erdos1162

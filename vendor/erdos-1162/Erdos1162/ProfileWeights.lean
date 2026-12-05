module

public import Erdos1162.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Labelled weights and Poisson tilts of orbit profiles

An `OrbitProfile` records the dihedral, Klein, degree-two and degree-eight orbit counts with a
marker for an odd orbit carrying the natural symmetric group on three points, and `profileWeight`
multiplies the labelled orbit weights `(1/d)^k/k!` with a factor `1/6` for the marker. On each rank
fiber the tilted Poisson mass is a constant multiple of the profile weight (`tiltedProfileMass_eq`),
positive for a positive parameter `r`, so for `r > 0` every statistic has the same conditional
expectation under both (`profile_conditional_expectation`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Erdos1162

/-- Coordinates are the dihedral, Klein, degree-two and degree-eight orbit counts. -/
abbrev EvenProfile := ((ℕ × ℕ) × ℕ) × ℕ

/-- The Boolean marker records whether the odd orbit is a natural symmetric group on three points. -/
abbrev OrbitProfile := EvenProfile × Bool

def profileRank (p : OrbitProfile) : ℕ := lightDegree p.2.toNat p.1.1 + 4 * p.1.2

/-- All choices of the four even orbit counts consistent with the rank and marker. -/
def evenProfileFiber (R s : ℕ) : Finset EvenProfile :=
  let box := Finset.range (R + 1)
  (((box ×ˢ box) ×ˢ box) ×ˢ box).filter (fun q => lightDegree s q.1 + 4 * q.2 = R)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem mem_evenProfileFiber {R s : ℕ} {q : EvenProfile} :
    q ∈ evenProfileFiber R s ↔ lightDegree s q.1 + 4 * q.2 = R := by
  rcases q with ⟨⟨⟨b, v⟩, a⟩, e⟩
  unfold evenProfileFiber
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, lightDegree]
  omega

/-- All admissible profiles; the degree is odd when `ε` is true. -/
def profileFiber (R : ℕ) (ε : Bool) : Finset OrbitProfile :=
  ((evenProfileFiber R 0) ×ˢ {false}) ∪
    (if ε then (evenProfileFiber R 1) ×ˢ {true} else ∅)

@[simp] theorem mem_profileFiber {R : ℕ} {ε : Bool} {p : OrbitProfile} :
    p ∈ profileFiber R ε ↔ (p.2 = true → ε = true) ∧ profileRank p = R := by
  rcases p with ⟨q, s⟩
  cases ε <;> cases s <;> simp [profileFiber, profileRank]

/-- A labelled orbit contributes its reciprocal normalizer size, with a factorial for multiplicity. -/
noncomputable def orbitWeight (d k : ℕ) : ℝ := (1 / (d : ℝ)) ^ k / k.factorial

/-- Product of the five labelled orbit weights, omitting the factor `n!` common to all profiles. -/
noncomputable def profileWeight (p : OrbitProfile) : ℝ :=
  orbitWeight 8 p.1.1.1.1 * orbitWeight 24 p.1.1.1.2 *
    orbitWeight 2 p.1.1.2 * orbitWeight 384 p.1.2 * (1 / 6) ^ p.2.toNat

theorem profileWeight_pos (p : OrbitProfile) : 0 < profileWeight p := by
  unfold profileWeight orbitWeight
  positivity

/-- The all-degree-two profile gives a positive contribution in every rank and parity. -/
theorem profileWeight_sum_pos (R : ℕ) (ε : Bool) : 0 < ∑ p ∈ profileFiber R ε, profileWeight p := by
  apply Finset.sum_pos' (fun p _ => (profileWeight_pos p).le)
  refine ⟨((((0, 0), R), 0), false), ?_, profileWeight_pos _⟩
  simp [profileRank, lightDegree]

/-- The odds for the odd marker before imposing the rank are `r/6`. -/
noncomputable def markerMass (ε : Bool) (r : ℝ≥0) (s : Bool) : ℝ :=
  if s && !ε then 0 else ((r : ℝ) / 6) ^ s.toNat / (if ε then 1 + (r : ℝ) / 6 else 1)

theorem markerMass_add (ε : Bool) (r : ℝ≥0) :
    markerMass ε r false + markerMass ε r true = 1 := by
  cases ε <;> simp [markerMass]
  field_simp

/-- Joint point mass of four independent Poisson counts and their independent optional marker. -/
noncomputable def tiltedProfileMass (r : ℝ≥0) (ε : Bool) (p : OrbitProfile) : ℝ :=
  (poissonMeasure (r ^ 2 / 8)).real {p.1.1.1.1} *
    (poissonMeasure (r ^ 2 / 24)).real {p.1.1.1.2} *
    (poissonMeasure (r / 2)).real {p.1.1.2} *
    (poissonMeasure (r ^ 4 / 384)).real {p.1.2} *
    markerMass ε r p.2

private theorem poisson_tilt (r : ℝ) (d j k : ℕ) :
    Real.exp (-(r ^ j / d)) * (r ^ j / d) ^ k / k.factorial =
      Real.exp (-r ^ j / d) * r ^ (j * k) * orbitWeight d k := by
  rw [orbitWeight, div_pow, pow_mul, one_div, inv_pow, neg_div]
  ring

/-- The factor by which a fixed-rank Poisson probability differs from the labelled orbit weight. -/
noncomputable def profileTiltFactor (r : ℝ≥0) (ε : Bool) (R : ℕ) : ℝ :=
  Real.exp (-((r : ℝ) ^ 2 / 8 + (r : ℝ) ^ 2 / 24 + (r : ℝ) / 2 + (r : ℝ) ^ 4 / 384)) *
    (r : ℝ) ^ R / (if ε then 1 + (r : ℝ) / 6 else 1)

set_option backward.isDefEq.respectTransparency false in
/-- Conditioning makes the tilt constant over the entire profile fiber, including both odd markers. -/
theorem tiltedProfileMass_eq {r : ℝ≥0} {ε : Bool} {R : ℕ} {p : OrbitProfile}
    (hp : p ∈ profileFiber R ε) :
    tiltedProfileMass r ε p = profileTiltFactor r ε R * profileWeight p := by
  obtain ⟨hs, hR⟩ := mem_profileFiber.mp hp
  rcases p with ⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩
  unfold tiltedProfileMass profileWeight
  dsimp only
  simp only [poissonMeasure_real_singleton, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow]
  have ha := poisson_tilt (r : ℝ) 2 1 a
  norm_num only [Nat.cast_ofNat, pow_one, one_mul] at ha
  rw [ha]
  have hb := poisson_tilt (r : ℝ) 8 2 b
  have hv := poisson_tilt (r : ℝ) 24 2 v
  have he := poisson_tilt (r : ℝ) 384 4 e
  norm_num only [Nat.cast_ofNat] at hb hv he
  rw [hb, hv, he]
  have hpow : R = 2 * b + 2 * v + a + 4 * e + s.toNat := by
    simp [profileRank, lightDegree] at hR
    omega
  rw [profileTiltFactor, hpow]
  simp only [pow_add]
  rw [show -((r : ℝ) ^ 2 / 8 + (r : ℝ) ^ 2 / 24 + (r : ℝ) / 2 + (r : ℝ) ^ 4 / 384) =
    -(r : ℝ) ^ 2 / 8 + -(r : ℝ) ^ 2 / 24 + -(r : ℝ) / 2 + -(r : ℝ) ^ 4 / 384 by ring,
    Real.exp_add, Real.exp_add, Real.exp_add]
  cases ε <;> cases s <;> simp_all [markerMass] <;> ring

/-- The common tilt factor is positive at every positive parameter. -/
theorem profileTiltFactor_pos (r : ℝ≥0) (hr : 0 < r) (ε : Bool) (R : ℕ) :
    0 < profileTiltFactor r ε R := by
  have hr' : 0 < (r : ℝ) := hr
  cases ε <;> simp only [profileTiltFactor, Bool.false_eq_true, ↓reduceIte] <;> positivity

/-- Any statistic has the same conditional expectation under the tilted Poisson law
and the normalized labelled profile weights. -/
theorem profile_conditional_expectation (r : ℝ≥0) (hr : 0 < r) (ε : Bool) (R : ℕ)
    (f : OrbitProfile → ℝ) :
    (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p * f p) /
        (∑ p ∈ profileFiber R ε, tiltedProfileMass r ε p) =
      (∑ p ∈ profileFiber R ε, profileWeight p * f p) /
        (∑ p ∈ profileFiber R ε, profileWeight p) := by
  have hnum : ∀ p ∈ profileFiber R ε, tiltedProfileMass r ε p * f p =
      profileTiltFactor r ε R * (profileWeight p * f p) := by
    intro p hp
    rw [tiltedProfileMass_eq hp, mul_assoc]
  rw [Finset.sum_congr rfl hnum, ← Finset.mul_sum,
    Finset.sum_congr rfl (fun p hp => tiltedProfileMass_eq (r := r) hp), ← Finset.mul_sum,
    mul_div_mul_left _ _ (profileTiltFactor_pos r hr ε R).ne']

end Erdos1162

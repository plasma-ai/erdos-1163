module

public import Erdos1162.IdealOrderLimit
public import Erdos1162.DegreeMarginal
public import Erdos1162.LightMoments
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Profile mass at a fixed order exponent

On the exact rank fibre, `orderExponent_fibre` identifies exponent `h` with the equation
`2(b-v) = 4(h-k)-R+a+s`, where `b`, `v` and `a` count dihedral, Klein and cyclic orbits, `k` is the
subspace dimension and `s` is the marker. For `r > 0`, `s ≤ 1` and `R = r/2 + r²/3 + r⁴/96`,
`orderExponent_joint_error` bounds the absolute difference between the joint rank-and-order mass
divided by the modal heavy-coordinate mass and `orderResidueMass` by `(r²+3)/(r⁴/384)`, uniformly in
`k` and `h`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace Erdos1162

/-- Integrate a product event by first fixing the second coordinate. -/
theorem prod_event_real_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (X × Y)) (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real {x | (x, y) ∈ S} ∂ν := by
  rw [← integral_indicator_one hS]
  erw [integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hS)]
  congr with y
  exact integral_indicator_one (hS.preimage (measurable_id.prodMk measurable_const))

/-- Numerator of twice the orbit-count difference forced by an order exponent. -/
def orderDifferenceNumerator (R s k a : ℕ) (h : ℤ) : ℤ := 4 * (h - k) - R + a + s

/-- On the exact rank fibre, two times the dihedral-minus-Klein count determines
the exponent. The same equation alone forces the correct rank residue. -/
theorem orderExponent_fibre (R s k a b v e : ℕ) (h : ℤ) :
    ((k + b + e : ℤ) = h ∧ lightDegree s ((b, v), a) + 4 * e = R) ↔
    (2 * ((b : ℤ) - v) = orderDifferenceNumerator R s k a h ∧
      lightDegree s ((b, v), a) + 4 * e = R) := by
  simp only [lightDegree, orderDifferenceNumerator]
  omega

private theorem orderDifference_residue (R s k a b v : ℕ) (h : ℤ) :
    (2 * ((b : ℤ) - v) = orderDifferenceNumerator R s k a h ∧
      lightDegree s ((b, v), a) % 4 = R % 4) ↔
    ((a + s) % 2 = R % 2 ∧ (b : ℤ) - v = orderDifferenceNumerator R s k a h / 2) := by
  simp only [lightDegree, orderDifferenceNumerator]
  omega

/-- Probability of the required difference before imposing the exact degree. -/
noncomputable def orderResidueMass (r : ℝ≥0) (R s k : ℕ) (h : ℤ) : ℝ :=
  ∫ a : ℕ, if (a + s) % 2 = R % 2 then
    (pairMeasure r).real {p | (p.1 : ℤ) - p.2 = orderDifferenceNumerator R s k a h / 2}
    else 0 ∂poissonMeasure (r / 2)

/-- Dividing the rank-and-order mass by the modal heavy-coordinate mass
gives the residue model with a uniform error of order one over r squared. -/
theorem orderExponent_joint_error {r : ℝ≥0} (hr : 0 < r) (R s k : ℕ) (h : ℤ) (hs : s ≤ 1)
    (hR : (R : ℝ) = (r : ℝ)/2 + (r : ℝ)^2/3 + (r : ℝ)^4/96) :
    |(profileMeasure r).real {p | (k + p.1.1.1 + p.2 : ℤ) = h ∧ lightDegree s p.1 + 4*p.2 = R} /
      (poissonMeasure (r^4/384)).real {⌊(r : ℝ)^4/384⌋₊} - orderResidueMass r R s k h| ≤
      ((8 * (1 + (r : ℝ)^2))/8 + 2) / ((r : ℝ)^4/384) := by
  let U := {x : (ℕ × ℕ) × ℕ | 2 * ((x.1.1 : ℤ) - x.1.2) = orderDifferenceNumerator R s k x.2 h}
  have hmass : (lightMeasure r).real {x | x ∈ U ∧ lightDegree s x % 4 = R % 4} =
      orderResidueMass r R s k h := by
    unfold lightMeasure orderResidueMass
    rw [prod_event_real_right _ _ _ .of_discrete]
    congr with a
    have heq : {p : ℕ × ℕ | ((p,a) ∈ U ∧ lightDegree s (p,a) % 4 = R % 4)} =
        {p | (a+s)%2 = R%2 ∧ (p.1 : ℤ) - p.2 = orderDifferenceNumerator R s k a h / 2} := by
      ext p
      exact orderDifference_residue R s k a p.1 p.2 h
    change (pairMeasure r).real {p : ℕ × ℕ | ((p,a) ∈ U ∧ lightDegree s (p,a) % 4 = R % 4)} = _
    rw [heq]
    split_ifs with ha <;> simp [ha]
  have hmeas : {p : ((ℕ × ℕ) × ℕ) × ℕ | (k + p.1.1.1 + p.2 : ℤ) = h ∧ lightDegree s p.1 + 4*p.2 = R} =
      {p | p.1 ∈ U ∧ lightDegree s p.1 + 4*p.2 = R} := by
    ext p
    exact orderExponent_fibre R s k p.1.2 p.1.1.1 p.1.1.2 p.2 h
  let rate := r ^ 4 / 384
  have hrate : (rate : ℝ) = (r : ℝ)^4/384 := by simp [rate]
  have hp : 0 < rate := by dsimp [rate]; positivity
  have hm : (R : ℝ) - 4 * rate = (r : ℝ)/2 + (r : ℝ)^2/3 := by rw [hR, hrate]; ring
  have hi := lightDegree_sq_integrable r s
  rw [← hm] at hi
  have hb := degree_marginal_bound (lightMeasure r) (lightDegree s) U R hp .of_discrete .of_discrete hi
  rw [hmass, hm, hrate] at hb
  rw [hmeas]
  exact hb.trans (div_le_div_of_nonneg_right (by linarith [lightDegree_second_moment_bound r s hs]) (by positivity))

end Erdos1162

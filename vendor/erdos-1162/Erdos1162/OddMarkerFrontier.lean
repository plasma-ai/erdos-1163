module

public import Erdos1162.OddPositiveMarkerRow
public import Erdos1162.OddZeroDefectTripleRow
public import Erdos1162.OddCriticalOrbitCover

/-!
# Odd marker frontier at a bounded orbit cutoff

Assuming `EvenRemainderHasPolynomialForwardBounds` and the even polynomial forward bound for
`NativeBoundedBinaryError W`, `odd_noncanonical_marker_polynomial` gives every odd polynomial
forward bound for subgroups below orbit cutoff `W` that fit the native marker profile and lie
outside the configuration embedding. `OutsideNativeOddMarkerFrontier W n` consists of subgroups
below the same cutoff and outside the embedding that have no common fixed point and fail the marker
profile. Under the same even bounds, `odd_noncanonical_bounded_polynomial_of_outside_marker` reduces
the odd bound for all bounded noncanonical subgroups to this frontier.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

private theorem odd_critical_cover_forward_bound : OddFamilyPolynomialForwardBound
    (fun n H => HasOddCriticalOrbitCover H ∧ actualOrbitCount H 1 + actualOrbitCount H 3 = 1 ∧
      H ∉ Set.range (configurationEmbedding n)) := by
  intro k
  obtain ⟨C,hC,hrow⟩ := odd_noncanonical_orbit_cover_polynomial k
  refine ⟨C,hC,?_⟩
  filter_upwards [hrow] with n hrow
  intro hn
  exact (hrow hn).trans (le_mul_of_one_le_right
    (div_nonneg hC (by positivity))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _)))

/-- All odd marker profiles outside the canonical configuration embedding
are paid at the same strict cutoff as the even binary error. -/
theorem odd_noncanonical_marker_polynomial (W : ℕ)
    (hEven : EvenRemainderHasPolynomialForwardBounds)
    (hBinary : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H)) :
    OddFamilyPolynomialForwardBound
      (fun n H => HasOrbitCutoff W H ∧ FitsNativeMarkerProfile H ∧
        H ∉ Set.range (configurationEmbedding n)) := by
  have hpositive := odd_positive_marker_defect_polynomial hEven
  have hzero := native_odd_zeroDefect_binary_polynomial W hBinary
  apply (hpositive.union (hzero.union odd_critical_cover_forward_bound)).mono
  rintro n hn H ⟨hW,hfit,hrem⟩
  by_cases hdefect : HasNativePositiveMarkerDefect H
  · exact Or.inl hdefect
  apply Or.inr
  by_cases hcover : HasOddCriticalOrbitCover H
  · have hone : actualOrbitCount H 1 + actualOrbitCount H 3 = 1 := by
      rcases native_odd_zero_defect_marker_counts H hn hfit hdefect with h | h <;> omega
    exact Or.inr ⟨hcover,hone,hrem⟩
  · exact Or.inl ⟨hW,hfit,hdefect,hcover⟩

/-- The odd bounded noncanonical residue has neither a common fixed point
nor an orbit profile of binary actions and full symmetric triples. -/
def OutsideNativeOddMarkerFrontier (W n : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff W H ∧ H ∉ Set.range (configurationEmbedding n) ∧
    ¬ HasCommonFixedPoint H ∧ ¬ FitsNativeMarkerProfile H

/-- The remaining odd bounded-degree estimate reduces to the fixed-point-free
family outside the marker profiles. -/
theorem odd_noncanonical_bounded_polynomial_of_outside_marker (W : ℕ)
    (hEven : EvenRemainderHasPolynomialForwardBounds)
    (hBinary : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H))
    (houtside : OddFamilyPolynomialForwardBound (OutsideNativeOddMarkerFrontier W)) :
    OddFamilyPolynomialForwardBound
      (fun n H => HasOrbitCutoff W H ∧ H ∉ Set.range (configurationEmbedding n)) := by
  apply ((odd_noncanonical_marker_polynomial W hEven hBinary).union
    ((odd_nonbinary_fixed_point_polynomial hEven).union houtside)).mono
  rintro n _ H ⟨hW,hrem⟩
  by_cases hfit : FitsNativeMarkerProfile H
  · exact Or.inl ⟨hW,hfit,hrem⟩
  apply Or.inr
  by_cases hfix : HasCommonFixedPoint H
  · exact Or.inl ⟨hfix,fun hbin => hfit (fun o =>
      Or.inl ((hasBinaryOrbitFactors_iff_isPGroup H).mpr hbin o))⟩
  · exact Or.inr ⟨hW,hrem,hfix,hfit⟩

end Erdos1162

/-- info: 'Erdos1162.odd_noncanonical_marker_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_noncanonical_marker_polynomial

/-- info: 'Erdos1162.odd_noncanonical_bounded_polynomial_of_outside_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.odd_noncanonical_bounded_polynomial_of_outside_marker

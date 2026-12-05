module

public import Erdos1162.ActualOrbitCutoff
public import Erdos1162.BinaryNoncriticalOrbitCoverage
public import Erdos1162.CentralBinaryAxisEvenRow
public import Erdos1162.CyclicFourPacketEvenRow
public import Erdos1162.CyclicFourSmallProfileEvenRow
public import Erdos1162.OddZeroDefectSingletonRow
public import Erdos1162.ShortLocalAxisEvenRow

/-!
# Eight-point and wide orbits in the bounded noncritical binary family

`HasBoundedWideBinaryOrbit W H` requires a transitive binary orbit of width `16 ≤ w < W`. For a
permutation 2-group with no singleton orbits and all orbit sizes below `W`, failure of the
cyclic-four and even critical cover implies a noncritical eight-point orbit or a bounded wide binary
orbit. `native_bounded_binary_polynomial_of_marked_orbit_rows` derives the even polynomial forward
bound for the bounded noncritical binary family from bounds for the wide row and the eight-point
residue outside the short and central axes.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A marked binary transitive orbit of width at least sixteen and below
the given bound. -/
def HasBoundedWideBinaryOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : Fin W) (U : Subgroup (Perm (Fin w.val))) (u : Fin w.val ↪ Fin n),
    16 ≤ w.val ∧ IsPretransitive U (Fin w.val) ∧ IsPGroup 2 U ∧ InducesLocalAction H u U

/-- A bounded fixed-point-free binary subgroup outside the critical and
cyclic-four cover has an actual noncritical eight-point or wide binary orbit. -/
theorem native_bounded_binary_has_eight_or_wide_of_not_cover {n W : ℕ}
    {H : Subgroup (Perm (Fin n))} (hH : NativeBoundedBinaryError W H)
    (hcover : ¬ HasCyclicFourOrEvenCriticalOrbitCover H) :
    HasNoncriticalBinaryEightOrbit H ∨ HasBoundedWideBinaryOrbit W H := by
  rcases hH.2.1.hasNoncriticalEightOrWideOrbit_of_not_cover hcover with h8 | ⟨w,U,u,hw,ht,hb,hu⟩
  · exact Or.inl h8
  · let x : Fin w := ⟨0,by omega⟩
    have hW := induced_transitive_width_lt_cutoff u x hu ht hH.1
    exact Or.inr ⟨⟨w,hW⟩,U,u,hw,ht,hb,hu⟩

/-- The marked orbit rows suffice for the bounded binary family after the
known cyclic-four, short and central axis estimates. -/
theorem native_bounded_binary_polynomial_of_marked_orbit_rows (W : ℕ)
    (height : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H ∧
      HasNoncriticalBinaryEightOrbit H ∧ ¬ HasShortAxisEight H ∧ ¬ HasCentralBinaryAxisEight H))
    (hwide : EvenFamilyPolynomialForwardBound (fun _ H => HasBoundedWideBinaryOrbit W H)) :
    EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H) := by
  have hEight : EvenFamilyPolynomialForwardBound (fun _ H =>
      NativeBoundedBinaryError W H ∧ HasNoncriticalBinaryEightOrbit H) := by
    apply ((degree_eight_short_axis_even_polynomial.union central_binary_axis_eight_even_polynomial).union height).mono
    intro n _ H hH
    by_cases hs : HasShortAxisEight H ∨ HasCentralBinaryAxisEight H
    · exact Or.inl hs
    · exact Or.inr ⟨hH.1,hH.2,(not_or.mp hs).1,(not_or.mp hs).2⟩
  have hCyclic := large_cyclic_four_packet_even_polynomial.union
    small_cyclicFour_or_evenCritical_cover_even_polynomial
  apply ((hEight.union hwide).union hCyclic).mono
  intro n _ H hH
  by_cases hc : HasCyclicFourOrEvenCriticalOrbitCover H
  · apply Or.inr
    by_cases hLarge : HasLargeCyclicFourPacket H
    · exact Or.inl hLarge
    · exact Or.inr ⟨hc,hH.2.2,hLarge⟩
  · rcases native_bounded_binary_has_eight_or_wide_of_not_cover hH hc with h8 | hWide
    · exact Or.inl (Or.inl ⟨hH,h8⟩)
    · exact Or.inl (Or.inr hWide)

/-- info: 'Erdos1162.native_bounded_binary_polynomial_of_marked_orbit_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms native_bounded_binary_polynomial_of_marked_orbit_rows

end Erdos1162

module

public import Erdos1162.NineImprimitiveRecognition
public import Erdos1162.OddPositiveMarkerRow
import all Erdos1162.FiveActionDeletion
import all Erdos1162.NineSignlessDeletion
import all Erdos1162.NineMixedDeletion
import all Erdos1162.NineImprimitiveSignCases

/-!
# Odd-degree bound for imprimitive nine-point orbits

`nine_imprimitive_orbit_odd_polynomial` shows that subgroups with an imprimitive transitive
nine-point orbit (`HasNineImprimitiveOrbit`) satisfy every inverse polynomial forward bound in odd
degree, without assuming the even remainder bound.
-/

public section

set_option autoImplicit false

namespace Erdos1162

/-- Every imprimitive nine-point orbit satisfies the polynomial forward
bound in odd ambient degree without an even remainder premise. -/
theorem nine_imprimitive_orbit_odd_polynomial :
    OddFamilyPolynomialForwardBound (fun _ H => HasNineImprimitiveOrbit H) := by
  obtain ⟨_,hS,hSrow⟩ := nine_signless_orbit_forward_row
  obtain ⟨_,hM,hMrow⟩ := nine_mixed_orbit_forward_row
  obtain ⟨_,hD,hDrow⟩ := nine_diagonal_orbit_forward_row
  have hc : 0 < (1/256:ℝ) := by norm_num
  have h := ((exponential_average_odd_polynomial hS hc (hSrow.mono fun _ h _ => h)).union
    (exponential_average_odd_polynomial hM hc (hMrow.mono fun _ h _ => h))).union
      (exponential_average_odd_polynomial hD hc (hDrow.mono fun _ h _ => h))
  apply h.mono
  intro n hn H hH
  obtain ⟨U,⟨htrans,hU⟩,u,hu⟩ := hH
  let := htrans
  rcases nine_imprimitive_sign_cases U hU with hS | hM | hD
  · exact Or.inl (Or.inl ⟨U,hS,u,hu⟩)
  · exact Or.inl (Or.inr ⟨U,hM,u,hu⟩)
  · exact Or.inr ⟨U,hD,u,hu⟩

/-- info: 'Erdos1162.nine_imprimitive_orbit_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_imprimitive_orbit_odd_polynomial

end Erdos1162

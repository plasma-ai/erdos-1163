module

public import Erdos1162.OutsideEvenOrbitRecognition
public import Erdos1162.TransitiveSixEvenRecurrence

/-!
# Even forward bound for nonbinary six-point orbits

Subgroups whose orbits all have fewer than `W` points and which induce on a marked six-point orbit a
transitive group that is not a `2`-group and does not contain `A_6` satisfy the even polynomial
forward bound (`nonbinary_six_even_polynomial`). `nonbinary_six_even_polynomial_of_three_pairs`
derives it from the three-pair bound through the bound for all transitive six-point orbits.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- The outside-frontier marked six-point family follows from the transitive
six-point orbit row without an additional exterior restriction. -/
theorem nonbinary_six_even_polynomial_of_three_pairs
    (hpair : EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H))
    (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNonbinaryNonalternatingOrbit 6 H) := by
  apply (transitive_six_even_polynomial_of_three_pairs hpair).mono
  rintro n _ H ⟨_,U,u,hU,hu,_,_⟩
  exact ⟨U,hU,u,hu⟩

/-- The width-six outside-frontier row preserves the chosen orbit cutoff. -/
theorem nonbinary_six_even_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNonbinaryNonalternatingOrbit 6 H) :=
  nonbinary_six_even_polynomial_of_three_pairs evenFamilyPolynomialForwardBound_hasOriginalThreePairSixAction W

end Erdos1162

/-- info: 'Erdos1162.nonbinary_six_even_polynomial_of_three_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_six_even_polynomial_of_three_pairs

/-- info: 'Erdos1162.nonbinary_six_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_six_even_polynomial

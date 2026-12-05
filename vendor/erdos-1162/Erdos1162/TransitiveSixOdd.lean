module

public import Erdos1162.PrimitiveSixOdd
public import Erdos1162.ThreePairSixOdd
public import Erdos1162.TransitiveSixEven
public import Erdos1162.TwoTripleSixOdd

/-!
# Odd forward bound for transitive six-point orbits

If the even remainder has polynomial forward bounds, the subgroups with a transitive six-point orbit
satisfy the odd polynomial forward bound (`transitive_six_odd_polynomial`), combining the primitive,
three-pair and two-triple cases. `nonbinary_six_odd_polynomial` gives the same bound with an orbit
cutoff, for orbits whose group is not a `2`-group and does not contain `A_6`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- All actual six-point transitive orbits satisfy the odd polynomial
bound from the even noncanonical predecessor estimate. -/
theorem transitive_six_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    OddFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 6 H) :=
  (primitive_six_odd_polynomial.union
    ((three_pair_six_odd_polynomial heven).union (two_triple_six_odd_polynomial heven))).mono
      (fun _ _ _ h => transitive_six_actual_orbit_partition h)

/-- The odd width-six estimate can retain the outside-frontier cutoff. -/
theorem nonbinary_six_odd_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) (W : ℕ) :
    OddFamilyPolynomialForwardBound
      (fun _ H => HasOrbitCutoff W H ∧ HasNonbinaryNonalternatingOrbit 6 H) := by
  apply (transitive_six_odd_polynomial heven).mono
  rintro n _ H ⟨_,U,u,hU,hu,_,_⟩
  exact ⟨U,hU,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.transitive_six_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_six_odd_polynomial

/-- info: 'Erdos1162.nonbinary_six_odd_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_six_odd_polynomial

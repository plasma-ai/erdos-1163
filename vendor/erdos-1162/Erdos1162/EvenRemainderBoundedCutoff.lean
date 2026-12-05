module

public import Erdos1162.LargeTransitiveOrbitCount
public import Erdos1162.UnboundedRepeatedTripleRow
import Mathlib.Tactic.Ring

/-!
# Bounded orbit cutoff for the even remainder

There is a single cutoff `W` such that polynomial forward bounds for the noncritical binary family
and for `OutsideNativeEvenFrontier 5`, both restricted to groups whose orbits have fewer than `W`
points, give `EvenRemainderHasPolynomialForwardBounds` (`exists_even_noncanonical_orbitCutoff`). The
unconditional large transitive orbit recurrence handles the groups with larger orbits.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter

namespace Erdos1162

private theorem even_family_polynomial_of_orbitCutoff
    (W : ℕ) {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (hlarge : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H))
    (hbounded : EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ P n H)) :
    EvenFamilyPolynomialForwardBound P := by
  apply (hbounded.union hlarge).mono
  intro n _ H hH
  by_cases h : ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H
  · exact Or.inr h
  · exact Or.inl ⟨orbitCutoff_of_no_large_transitiveOrbit H h,hH⟩

/-- A single strict cutoff suffices for the remaining native even-degree
families. The unconditional large transitive recurrence handles larger orbits. -/
theorem exists_even_noncanonical_orbitCutoff :
    ∃ W : ℕ,
      (EvenFamilyPolynomialForwardBound
        (fun _ H => HasOrbitCutoff W H ∧ IsNativeNoncriticalBinary H) →
       EvenFamilyPolynomialForwardBound
        (fun n H => HasOrbitCutoff W H ∧ OutsideNativeEvenFrontier 5 n H) →
       EvenRemainderHasPolynomialForwardBounds) := by
  obtain ⟨W,hW⟩ := large_transitive_orbit_recurrence
  have hlarge : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 3) (c := 1/256)
      (by norm_num) (by norm_num)
    filter_upwards [hW] with n hn
    intro _
    simpa only [show -(1/256:ℝ)*n = -(n:ℝ)/256 by ring] using hn
  refine ⟨W,fun hbinary houtside => ?_⟩
  exact even_noncanonical_polynomial_of_binary_and_outside_frontier
    (even_family_polynomial_of_orbitCutoff W hlarge hbinary)
    (even_family_polynomial_of_orbitCutoff W hlarge houtside)

end Erdos1162

/-- info: 'Erdos1162.exists_even_noncanonical_orbitCutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_even_noncanonical_orbitCutoff

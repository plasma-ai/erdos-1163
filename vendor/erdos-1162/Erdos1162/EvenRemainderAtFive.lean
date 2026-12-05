module

public import Erdos1162.BoundedNaturalAlternatingEven
public import Erdos1162.EvenRemainderAssembly

/-!
# Even remainder with natural alternating cutoff five

Polynomial forward bounds for the noncritical binary family, the positive marker defect family and
`OutsideNativeEvenFrontier 5` imply `EvenRemainderHasPolynomialForwardBounds`
(`even_noncanonical_polynomial_of_outside_frontier`). The cutoff five excludes natural alternating
and symmetric orbits of width at least five from the outside-frontier family.
-/

@[expose] public section

namespace Erdos1162

/-- The even frontier with every natural alternating or symmetric orbit of
degree at least five removed. The remaining inputs use native subgroup ratios. -/
theorem even_noncanonical_polynomial_of_outside_frontier
    (hbinary : EvenFamilyPolynomialForwardBound (fun _ H => IsNativeNoncriticalBinary H))
    (hmarker : EvenFamilyPolynomialForwardBound (fun _ H => HasNativePositiveMarkerDefect H))
    (houtside : EvenFamilyPolynomialForwardBound (OutsideNativeEvenFrontier 5)) :
    EvenRemainderHasPolynomialForwardBounds := by
  obtain ⟨W,_,hW⟩ := exists_even_native_frontier_cutoff
  have hsmall : EvenFamilyPolynomialForwardBound (fun _ H =>
      ∃ w, 5 ≤ w ∧ w < W ∧ HasNaturalAlternatingAction w H) :=
    bounded_natural_alternating_even_polynomial W
  apply hW hbinary hmarker
  apply (hsmall.union houtside).mono
  rintro n _ H ⟨hcanon,hcritical,hfit,hfixed,hpacket,hlarge⟩
  by_cases ha : HasNativeNaturalAlternatingOrbit 5 n H
  · refine Or.inl ?_
    obtain ⟨w,hw,h⟩ := ha
    obtain ⟨hfive,hn⟩ := Finset.mem_Icc.mp hw
    refine ⟨w,hfive,lt_of_not_ge ?_,h⟩
    exact fun hW => hlarge ⟨w,Finset.mem_Icc.mpr ⟨hW,hn⟩,h⟩
  · exact Or.inr ⟨hcanon,hcritical,hfit,hfixed,hpacket,ha⟩

end Erdos1162

/-- info: 'Erdos1162.even_noncanonical_polynomial_of_outside_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1162.even_noncanonical_polynomial_of_outside_frontier

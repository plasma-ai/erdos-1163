module

public import Erdos1162.NineDiagonalComparison
public import Erdos1162.NineDiagonalMarkedComparison
public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.NineImprimitiveSignCases
import all Erdos1162.NineImprimitiveSignCases

/-!
# Forward rows for diagonal-sign nine-point orbits

`nine_diagonal_orbit_forward_row` shows that subgroups with a diagonal-sign nine-point orbit
(`HasNineDiagonalOrbit`) have family ratio eventually at most `K·2^(-n/256)/n` times the sum of all
subgroup ratios in smaller degrees, by comparing each local action with groups on three and five
labels. `nine_diagonal_orbit_even_polynomial` deduces every inverse polynomial forward bound in even
degree.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The actual diagonal-sign orbit family satisfies the exponential forward
row with literal three-label and five-label predecessors. -/
theorem nine_diagonal_orbit_forward_row :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasNineDiagonalOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  apply nine_diagonal_quotient_comparison_family_forward_row NineDiagonalLocalAction
  intro U hU
  obtain ⟨htrans,x,B,hB,hsize,hdiag,hreflection⟩ := hU
  let := htrans
  exact nine_diagonal_quotient_maps_le U hB hsize hdiag hreflection

/-- The diagonal-sign orbit family satisfies every polynomial forward bound
in even ambient degree. -/
theorem nine_diagonal_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineDiagonalOrbit H) := by
  obtain ⟨K,hK,h⟩ := nine_diagonal_orbit_forward_row
  exact EvenFamilyPolynomialForwardBound.of_exponential_average hK
    (by norm_num : 0 < (1/256:ℝ)) (h.mono fun _ h _ => h)

/-- info: 'Erdos1162.nine_diagonal_orbit_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_diagonal_orbit_even_polynomial

end Erdos1162

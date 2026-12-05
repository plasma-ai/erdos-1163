module

public import Erdos1162.EvenAdditivePredecessor
public import Erdos1162.ThreePairSymmetricProductCount
import Mathlib.Tactic.NormNum

/-!
# Even forward bound for the product of S_4 with a group of order two

`symmetric_four_binary_even_polynomial` gives the even polynomial forward bound for subgroups
inducing `U ≤ S_6` with `U ≅ S_4 × C₂`. Its binary character contribution is paid from the subgroup
count two labels above the exterior, below the preceding odd degree.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- The natural symmetric central product also satisfies the even polynomial
row. Its binary character contribution is paid from the count two labels above
the exterior, below the preceding odd degree. -/
theorem symmetric_four_binary_even_polynomial (U : Subgroup (Perm (Fin 6)))
    (e : U ≃* Perm (Fin 4) × Multiplicative (ZMod 2)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  obtain ⟨A,D,hA,hD,hcount⟩ := symmetric_four_binary_quotient_sum_le
  apply even_polynomial_of_additive_predecessor_quotient_comparison
    (by decide : 2 ≤ 6) U 2 (by decide) hA hD (a := 1/4) (by norm_num) (by norm_num)
  filter_upwards [] with b
  simpa only [orbit_quotient_maps_congr _ e,show (6:ℕ)-1=5 by decide] using hcount b

end Erdos1162

module

public import Erdos1162.AlternatingFourTernaryAxis
public import Erdos1162.ThreePairAlternatingProductEven
public import Erdos1162.ThreePairSixEven
public import Erdos1162.ThreePairSymmetricProductEven

/-! The even-degree polynomial row for actual three-pair actions on six points. -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- Subgroups inducing an actual system of three pairs satisfy every inverse
polynomial forward bound in even degree. The two central four-point products are
handled by the alternating and symmetric comparisons. -/
theorem evenFamilyPolynomialForwardBound_hasOriginalThreePairSixAction :
    EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H) := by
  obtain ⟨π, hπ, hnormal, hcomm⟩ := alternating_four_ternary_quotient
  have hthree : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    have hsame := Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 3) ≃ ZMod 3)
    rwa [Nat.card_zmod] at hsame
  apply three_pair_six_even_polynomial_of_central_products
  · rintro U ⟨e⟩
    exact alternating_four_binary_even_polynomial π hπ hthree hnormal hcomm U e
  · rintro U ⟨e⟩
    exact symmetric_four_binary_even_polynomial U e

end Erdos1162

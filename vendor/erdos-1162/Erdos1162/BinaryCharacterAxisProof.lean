module

public import Erdos1162.BinaryPermutationClassNumbers
public import Erdos1162.BinaryPermutationColouringWeight
public import Erdos1162.ClassNumberExtension

/-!
# Unconditional bound for eight-point binary character axes

`binary_permutation_class_square_bound` proves that the square of the number of conjugacy classes of
a permutation 2-group of degree `b` is at most `3^b`. `binary_character_axis_eight_even_polynomial`
gives the even polynomial forward bound for subgroups with a marked eight-point action whose
quotient by the actual local kernel is a 2-group with a unique central involution.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162

/-- Binary permutation groups satisfy a uniform squared class bound on
the original permutation labels. -/
theorem binary_permutation_class_square_bound : BinaryPermutationClassSquareBound := by
  apply binaryPermutationClassSquareBound
  · intro G _ _ N _
    exact card_conjClasses_le_mul_card_conjClasses_quotient N
  · intro I _ T hT
    exact BinaryColouringWeight.mass_le_three_pow_of_finite T hT

/-- The unique-central-involution axes have an unconditional polynomial
forward bound in even ambient degree. -/
theorem binary_character_axis_eight_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasBinaryCharacterAxisEight H) :=
  binary_character_axis_eight_even_polynomial_of_class_bound binary_permutation_class_square_bound

/-- info: 'Erdos1162.binary_character_axis_eight_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms binary_character_axis_eight_even_polynomial

end Erdos1162

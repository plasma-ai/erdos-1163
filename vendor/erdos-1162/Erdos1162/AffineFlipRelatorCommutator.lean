module

public import Erdos1162.BinaryRegularOuterCarry

/-! # Relators of the affine flip group in the commutator subgroup -/

public section

set_option autoImplicit false

namespace Erdos1162.RegularOuterCarry

/-- The letter sequence of each of the twenty-two relators of the affine flip group
evaluates, at any six elements of any group, into the commutator subgroup. -/
theorem evalSignedWord_relator_letters_mem_commutator {H : Type*} [Group H]
    (u : Fin 6 → H) (r : Fin 22) :
    ExtraspecialOuterCarry.evalSignedWord u (relator r).letters ∈ commutator H :=
  ExtraspecialOuterCarry.evalSignedWord_letters_mem_commutator u (relator r)

end Erdos1162.RegularOuterCarry

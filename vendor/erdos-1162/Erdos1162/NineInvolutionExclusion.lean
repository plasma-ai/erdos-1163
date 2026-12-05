module

public import Erdos1162.NineInvolutionIncidence
public import Erdos1162.NineInvolutionPair

/-!
# No four-point involutions in restricted transitive nine-point groups

`no_support_four_involution_of_transitive_nine` shows that a transitive subgroup of `S₉` with no
three-cycles and no elements of order five contains no involution moving exactly four points.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A transitive degree-nine group avoiding three-cycles and elements of order
five has no involution that moves exactly four points. -/
theorem no_support_four_involution_of_transitive_nine
    (M : Subgroup (Perm (Fin 9))) [IsPretransitive M (Fin 9)]
    (hthree : ∀ g ∈ M, ¬ g.IsThreeCycle) (hfive : ∀ g ∈ M, orderOf g ≠ 5) :
    ∀ g ∈ M, g ^ 2 = 1 → g.support.card ≠ 4 :=
  no_support_four_involution_of_pairing_bounds M
    (no_support_four_involution_pair_odd_intersection M hthree hfive)

/--
info: 'Erdos1162.no_support_four_involution_of_transitive_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_support_four_involution_of_transitive_nine

end Erdos1162

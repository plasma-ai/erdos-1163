module

public import Erdos1162.MinimalBlock
public import Erdos1162.OrbitDeletion

/-!
# Two-quartet local actions

`HasTwoQuartetLocalAction U` says that `U ≤ S_8` is transitive with a minimal block of four points,
two blocks, and a block component whose order is divisible by three. `HasTwoQuartetOrbit H` says
that `H` induces such an action on a marked orbit.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

/-- A literal transitive eight-point action with an original system of two
quartets and a component whose order is divisible by three. -/
def HasTwoQuartetLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ ht : IsPretransitive U (Fin 8), letI := ht
    ∃ (x : Fin 8) (B : Set (Fin 8)), IsMinimalBlock U x B ∧
      Nat.card B = 4 ∧ Nat.card (blockSystem U B) = 2 ∧
        3 ∣ Nat.card (inducedGroup (stabilizer U B) B)

/-- A marked physical orbit with a nonbinary two-quartet local action. -/
def HasTwoQuartetOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, HasTwoQuartetLocalAction U ∧ ∃ u, InducesLocalAction H u U

end Erdos1162

module

public import Erdos1162.CyclicBlockCoordinateExistence
import Mathlib.Tactic

/-!
# Numbered translation frames for transitive 2-groups

Defines `CyclicBlockCoordinates.relabelBlocks`, which transports a translation frame along a
relabelling of its blocks, keeping the fibre coordinate and conjugating the top action.
`exists_transitive_binary_frame_fin` shows that a transitive 2-group on `2b` points with `b > 0` has
a translation frame with blocks numbered by `Fin b` on which the top action is transitive.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1162

/-- Transport a translation frame along a relabelling `e` of its blocks. The
fibre coordinate is unchanged and the top action is conjugated by `e`. -/
def CyclicBlockCoordinates.relabelBlocks {p : ℕ} {X I J : Type*} {U : Subgroup (Perm X)}
    (F : CyclicBlockCoordinates U p I) (e : I ≃ J) : CyclicBlockCoordinates U p J :=
  F.reindex e

/-- A transitive `2`-group on `2 * b` points has a translation frame whose
blocks are numbered by `Fin b` and on which the top action is transitive. -/
theorem exists_transitive_binary_frame_fin {X : Type} [Finite X]
    (U : Subgroup (Perm X)) [IsPretransitive U X] (hU : IsPGroup 2 U)
    (b : ℕ) (hbpos : 0 < b) (hXcard : Nat.card X = 2 * b) :
    ∃ F : CyclicBlockCoordinates U 2 (Fin b), IsPretransitive F.blockPerm.range (Fin b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hX : 1 < Nat.card X := by omega
  obtain ⟨F, hF, -⟩ := exists_cyclicBlockCoordinates_of_isPGroup hX inferInstance hU (Fin b)
    (by rw [Nat.card_fin]; omega)
  exact ⟨F, hF⟩

end Erdos1162

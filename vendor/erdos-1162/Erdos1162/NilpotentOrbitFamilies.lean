module

public import Erdos1162.ActualOrbitCutoff
public import Mathlib.GroupTheory.Nilpotent

/-!
# Bounded nilpotent, binary and odd orbit families

Defines the families of subgroups of `S_b` whose orbits all lie below the cutoff `T`
(`HasOrbitCutoff T`): `BoundedNilpotentFamily T b` (nilpotent), `BoundedBinaryFamily T b` (2-groups)
and `BoundedOddNilpotentFamily T b` (nilpotent of odd order).
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Nilpotent permutation subgroups with all actual orbits below the cutoff. -/
abbrev BoundedNilpotentFamily (T b : ℕ) :=
  {K : Subgroup (Perm (Fin b)) // Group.IsNilpotent K ∧ HasOrbitCutoff T K}

/-- Binary permutation subgroups with all actual orbits below the cutoff. -/
abbrev BoundedBinaryFamily (T b : ℕ) :=
  {K : Subgroup (Perm (Fin b)) // IsPGroup 2 K ∧ HasOrbitCutoff T K}

/-- Odd-order nilpotent permutation subgroups with all actual orbits below the cutoff. -/
abbrev BoundedOddNilpotentFamily (T b : ℕ) :=
  {K : Subgroup (Perm (Fin b)) // Group.IsNilpotent K ∧ ¬ 2 ∣ Nat.card K ∧ HasOrbitCutoff T K}

end Erdos1162

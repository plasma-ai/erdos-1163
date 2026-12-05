module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Nilpotent subdirect subgroups of a product

Defines `OddSubdirectFamily F`, the nilpotent subgroups of the product `Π i, F i` that project onto
each factor.
-/

@[expose] public section

namespace Erdos1162

/-- The nilpotent subgroups of a product that project onto each factor. -/
abbrev OddSubdirectFamily {ι : Type*} (F : ι → Type*) [∀ i, Group (F i)] :=
  {S : Subgroup (∀ i, F i) //
    (∀ i, Function.Surjective (fun s : S => s.val i)) ∧ Group.IsNilpotent S}

end Erdos1162

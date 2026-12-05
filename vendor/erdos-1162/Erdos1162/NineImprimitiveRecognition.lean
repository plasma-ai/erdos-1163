module

public import Erdos1162.LargeOrbitRecurrence
public import Erdos1162.NineSignlessDeletion
public import Erdos1162.NineMixedDeletion
public import Erdos1162.NineDiagonalDeletion
public import Erdos1162.NineImprimitiveSignCases
import all Erdos1162.NineSignlessDeletion
import all Erdos1162.NineMixedDeletion
import all Erdos1162.NineImprimitiveSignCases

/-!
# Even-degree bound for imprimitive nine-point orbits

Defines `HasNineImprimitiveOrbit`: the subgroup has a transitive orbit of size nine on which it acts
imprimitively. `nine_imprimitive_orbit_even_polynomial` shows that such subgroups satisfy every
inverse polynomial forward bound in even degree, through the signless, mixed and diagonal sign
cases.
-/

public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- Imprimitive nine-point orbits on literal labelled supports. -/
abbrev HasNineImprimitiveOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasTransitiveOrbitWith 9 (fun U => ¬ IsPreprimitive U (Fin 9)) H

/-- Every imprimitive nine-point orbit satisfies every fixed polynomial
forward bound in even ambient degree. -/
theorem nine_imprimitive_orbit_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasNineImprimitiveOrbit H) := by
  have h := (nine_signless_orbit_even_polynomial.union nine_mixed_orbit_even_polynomial).union
    nine_diagonal_orbit_even_polynomial
  apply h.mono
  intro n hn H hH
  obtain ⟨U,⟨htrans,hU⟩,u,hu⟩ := hH
  let := htrans
  rcases nine_imprimitive_sign_cases U hU with hS | hM | hD
  · exact Or.inl (Or.inl ⟨U,hS,u,hu⟩)
  · exact Or.inl (Or.inr ⟨U,hM,u,hu⟩)
  · exact Or.inr ⟨U,hD,u,hu⟩

/-- info: 'Erdos1162.nine_imprimitive_orbit_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nine_imprimitive_orbit_even_polynomial

end Erdos1162

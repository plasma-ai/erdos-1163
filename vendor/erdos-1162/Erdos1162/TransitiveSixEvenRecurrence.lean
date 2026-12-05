module

public import Erdos1162.EvenRemainderAssembly
public import Erdos1162.PrimitiveSixEven
public import Erdos1162.ThreePairSixDeletion
public import Erdos1162.TwoTripleSixEven
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Even forward bound for transitive six-point orbits

A transitive six-point orbit is primitive, has three blocks of two points, or has two blocks of
three points (`transitive_six_actual_orbit_partition`). Combining the three cases,
`transitive_six_even_polynomial` gives the even polynomial forward bound for subgroups with a
transitive six-point orbit.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The original six-point action is primitive, has three pair blocks, or
has two triple blocks. -/
theorem transitive_six_actual_orbit_partition {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasTransitiveOrbit 6 H) :
    HasPrimitiveSixAction H ∨ HasOriginalThreePairSixAction H ∨ HasOriginalTwoTripleSixAction H := by
  obtain ⟨U,hU,u,hu⟩ := h
  by_cases hp : IsPreprimitive U (Fin 6)
  · exact Or.inl ⟨U,hp,u,hu⟩
  let : IsPretransitive U (Fin 6) := hU
  let x : Fin 6 := 0
  obtain ⟨D,hD⟩ := exists_isMinimalBlock hp x
  have hf := hD.two_le_card
  have ht := hD.two_le_card_blockSystem
  have hprod : Nat.card D * Nat.card (blockSystem U D) = 6 := by
    simpa only [Nat.card_fin] using hD.card_mul_card_blockSystem
  have hd : Nat.card D ∣ 6 := ⟨Nat.card (blockSystem U D),hprod.symm⟩
  have hm := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hcases : Nat.card D = 2 ∨
      (Nat.card D = 3 ∧ Nat.card (blockSystem U D) = 2) := by
    interval_cases Nat.card D <;> omega
  rcases hcases with h2 | ⟨h3,hb⟩
  · exact Or.inr (Or.inl ⟨U,⟨hU,x,D,hD,h2⟩,u,hu⟩)
  · exact Or.inr (Or.inr ⟨U,hU,⟨x,D,hD,h3,hb⟩,u,hu⟩)

/-- Combine the three original block cases for a six-point transitive orbit. -/
theorem transitive_six_even_polynomial_of_three_pairs
    (hpair : EvenFamilyPolynomialForwardBound (fun _ H => HasOriginalThreePairSixAction H)) :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 6 H) :=
  (primitive_six_even_polynomial.union (hpair.union two_triple_six_even_polynomial)).mono
    (fun _ _ _ h => transitive_six_actual_orbit_partition h)

/-- Every actual six-point transitive orbit has the polynomial forward
bound at even ambient degrees. -/
theorem transitive_six_even_polynomial :
    EvenFamilyPolynomialForwardBound (fun _ H => HasTransitiveOrbit 6 H) :=
  transitive_six_even_polynomial_of_three_pairs evenFamilyPolynomialForwardBound_hasOriginalThreePairSixAction

end Erdos1162

/-- info: 'Erdos1162.transitive_six_even_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.transitive_six_even_polynomial

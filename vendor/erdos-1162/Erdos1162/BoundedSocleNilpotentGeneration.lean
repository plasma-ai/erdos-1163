module

public import Erdos1162.BoundedOrbitNilpotentReduction
public import Erdos1162.BoundedOrbitSocleHeight

/-!
# Nilpotent generation from the bounded socle induction

Assume every finite soluble group of socle length at most `L`, with chief sections of order at most
`B` and abelian sections having at most `M` prime factors counted with multiplicity, is generated
over a nilpotent subgroup by at most `L (B! + 1) ⌊√M⌋` elements. Then
`nilpotentGeneration_of_bounded_socle_induction` gives the corresponding orbit-cutoff bound
`NilpotentGeneration C (2 (C!)² ((C!)! + 1))`.
-/

public section

namespace Erdos1162.BoundedOrbitCount

theorem nilpotentGeneration_of_bounded_socle_induction
    (h : ∀ (L B M : ℕ) (G : Type) [Group G] [Finite G] [Group.IsSolvable G],
      HasSocleLengthAtMost G L → HasChiefSectionsBoundedBy G B → HasAbelianSectionsWithAtMostPrimeFactors G M →
      ∃ (K : Subgroup G) (S : Finset G), Group.IsNilpotent K ∧
        S.card ≤ L*(B.factorial+1)*M.sqrt ∧ Subgroup.closure ((S : Set G) ∪ K) = ⊤)
    (C : ℕ) :
    NilpotentGeneration C ((C.factorial*(C.factorial.factorial+1))*(2*C.factorial)) := by
  apply nilpotentGeneration_of_section_generation
  intro b G hs hG hB M hM
  let : Group.IsSolvable G := hs
  exact h _ _ _ G (bounded_orbit_socle_height G hG) hB hM

end Erdos1162.BoundedOrbitCount

/-- info: 'Erdos1162.BoundedOrbitCount.nilpotentGeneration_of_bounded_socle_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BoundedOrbitCount.nilpotentGeneration_of_bounded_socle_induction

module

public import Erdos1162.ChiefSection
public import Erdos1162.AbelianSectionPrimeFactors
public import Erdos1162.BoundedOrbitCoarseCount

/-!
# Nilpotent generation from section bounds

`nilpotentGeneration_of_section_generation` assumes that a soluble permutation group with orbit
cutoff `C`, chief sections of order at most `C!` and abelian sections whose orders have at most `M`
prime factors counted with multiplicity is generated over a nilpotent subgroup by at most
`D · Nat.sqrt M` elements. It deduces `NilpotentGeneration C (2 D C!)`.
-/

public section

namespace Erdos1162.BoundedOrbitCount

/-- At fixed cutoff, chief-section order and the number of prime factors
in every abelian section follow from the same original orbit images. -/
theorem nilpotentGeneration_of_section_generation (C D : ℕ)
    (h : ∀ (b : ℕ) (G : Subgroup (Equiv.Perm (Fin b))), Group.IsSolvable G →
      HasOrbitCutoff C G → HasChiefSectionsBoundedBy G C.factorial →
      ∀ M : ℕ, HasAbelianSectionsWithAtMostPrimeFactors G M →
      ∃ (K : Subgroup G) (S : Finset G), Group.IsNilpotent K ∧
        S.card ≤ D * M.sqrt ∧ Subgroup.closure ((S : Set G) ∪ K) = ⊤) :
    NilpotentGeneration C (D * (2*C.factorial)) := by
  intro b G hs hC
  obtain ⟨K,S,hK,hS,hgen⟩ := h b G hs hC (hasChiefSectionsBoundedBy_of_hasOrbitCutoff hC) _
    (hasAbelianSectionsWithAtMostPrimeFactors_of_hasOrbitCutoff hC)
  refine ⟨K,S,hK,hS.trans ?_,hgen⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D (sqrt_factorial_mul_le C b)

end Erdos1162.BoundedOrbitCount

/-- info: 'Erdos1162.BoundedOrbitCount.nilpotentGeneration_of_section_generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BoundedOrbitCount.nilpotentGeneration_of_section_generation

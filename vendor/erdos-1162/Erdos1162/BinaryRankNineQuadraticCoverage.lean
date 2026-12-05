module

public import Erdos1162.TwoLayerChains
public import Erdos1162.BinaryFourQuadraticAntichain

/-!
# Quadratic shear coverage from five incomparable masks

For an antichain of at least five masks on four Boolean variables ordered by support inclusion,
there is a two-element support `Q` such that each mask in `quadraticShearFamily Q` has support
contained in that of some antichain member (`exists_allowed_below_of_five_le_card`). This covers the
empty support, every singleton and every two-element support other than `Q`.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1162.BinaryRankNineQuadraticCoverage

open AlgebraicNormalForm (digitSet quadraticShearFamily mem_quadraticShearFamily)
open BinaryFourQuadraticAntichain (quadraticMasks quadraticMasks_of_five_le_card)

private theorem exists_nonexcluded_quadratic_above : ∀ Q : Finset (Fin 4), Q.card = 2 →
    ∀ b : Fin 16, (digitSet b).card ≤ 1 → ∃ a : Fin 16, (digitSet a).card = 2 ∧
      digitSet a ≠ Q ∧ digitSet b ⊆ digitSet a := by decide +kernel

/-- Five incomparable attainable masks supply every allowed mask by deleting
variables from an attainable quadratic. -/
theorem exists_allowed_below_of_five_le_card (s : Finset (Fin 16))
    (hs : IsAntichain (fun a b => digitSet a ⊆ digitSet b) (s : Set (Fin 16)))
    (hcard : 5 ≤ s.card) :
    ∃ Q : Finset (Fin 4), Q.card = 2 ∧ ∀ b : Fin 16, digitSet b ∈ quadraticShearFamily Q →
      ∃ a ∈ s, digitSet b ⊆ digitSet a := by
  have hmiss := (quadraticMasks_of_five_le_card s hs hcard).2
  let d := quadraticMasks \ s
  have hex : ∃ Q : Finset (Fin 4), Q.card = 2 ∧ ∀ a ∈ d, digitSet a = Q := by
    by_cases h : d.Nonempty
    · obtain ⟨a, ha⟩ := h
      refine ⟨digitSet a, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2, fun b hb => ?_⟩
      have hba : b = a := Finset.card_le_one.mp hmiss b hb a ha
      rw [hba]
    · exact ⟨{0, 1}, by decide, fun a ha => False.elim (h ⟨a, ha⟩)⟩
  obtain ⟨Q, hQ, hj⟩ := hex
  have hquad (a : Fin 16) (ha : (digitSet a).card = 2) (hne : digitSet a ≠ Q) : a ∈ s := by
    by_contra hn
    exact hne (hj a (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hn⟩))
  refine ⟨Q, hQ, fun b hb => ?_⟩
  rcases mem_quadraticShearFamily.mp hb with hsmall | ⟨hq, hn⟩
  · obtain ⟨a, hqa, hna, hba⟩ := exists_nonexcluded_quadratic_above Q hQ b hsmall
    exact ⟨a, hquad a hqa hna, hba⟩
  · exact ⟨b, hquad b hq hn, fun _ h => h⟩

end Erdos1162.BinaryRankNineQuadraticCoverage

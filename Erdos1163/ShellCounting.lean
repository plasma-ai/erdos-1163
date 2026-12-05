module

public import Erdos1163.ShellMonotone
public import Erdos1163.ShellResidual
public import Mathlib.Data.Finset.Prod

/-!
# Counting mixed exponent lists on a shell

Defines `shellLists M K`, the exponent lists of length `M` that split as a weakly decreasing list
with entries at most `K` plus a remainder list of total at most `K`. There are at most
`choose (M + K) K ^ 2` such lists (`card_shellLists_le`), combining the counts of monotone and
residual lists.
-/

@[expose] public section

namespace Erdos1163

/-- Candidate prime-exponent lists in a shell, with a bounded decreasing
factorial part and a remainder of total multiplicity at most `K`. -/
noncomputable def shellLists (M K : ℕ) : Finset (Fin M → ℕ) := by
  classical
  exact ((monotoneLists M K) ×ˢ (residualLists M K)).image fun x => x.1 + x.2

theorem mem_shellLists {M K : ℕ} {v : Fin M → ℕ} :
    v ∈ shellLists M K ↔ ∃ u e : Fin M → ℕ, Antitone u ∧ (∀ i, u i ≤ K) ∧
      (∑ i, e i) ≤ K ∧ u + e = v := by
  classical
  constructor
  · intro hv
    obtain ⟨⟨u, e⟩, hmem, heq⟩ := Finset.mem_image.mp hv
    obtain ⟨hu, he⟩ := Finset.mem_product.mp hmem
    obtain ⟨hmono, hbound⟩ := mem_monotoneLists.mp hu
    exact ⟨u, e, hmono, hbound, mem_residualLists.mp he, heq⟩
  · rintro ⟨u, e, hmono, hbound, hsum, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨(u, e), Finset.mem_product.mpr
      ⟨mem_monotoneLists.mpr ⟨hmono, hbound⟩, mem_residualLists.mpr hsum⟩, rfl⟩

/-- There are at most `choose (M + K) K ^ 2` distinct lists of mixed exponents. -/
theorem card_shellLists_le (M K : ℕ) :
    (shellLists M K).card ≤ (M + K).choose K ^ 2 := by
  classical
  calc
    (shellLists M K).card ≤ ((monotoneLists M K) ×ˢ (residualLists M K)).card :=
      Finset.card_image_le
    _ = (monotoneLists M K).card * (residualLists M K).card := Finset.card_product ..
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul (card_monotoneLists_le M K) (card_residualLists_le M K)

end Erdos1163

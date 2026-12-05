module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Counting residual exponent lists

Defines `residualLists M K`, the exponent lists of length `M` with total at most `K`, and bounds
their number by the stars-and-bars count `choose (M + K) K` (`card_residualLists_le`). An extra
coordinate records the unused part of the budget.
-/

@[expose] public section

namespace Erdos1163

/-- Tuples of exponents with sum at most the budget. An extra coordinate holds
the unused part of the budget. -/
noncomputable def residualLists (M K : ℕ) : Finset (Fin M → ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin (M + 1))).finsuppAntidiag K).image
    (fun f i => f i.succ)

@[simp] theorem mem_residualLists {M K : ℕ} {x : Fin M → ℕ} :
    x ∈ residualLists M K ↔ ∑ i, x i ≤ K := by
  classical
  change _ ∈ Finset.image _ _ ↔ _
  constructor
  · rintro hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
    have hsum := (Finset.mem_finsuppAntidiag.mp hf).1
    rw [Fin.sum_univ_succ] at hsum
    exact hsum ▸ Nat.le_add_left _ _
  · intro hx
    let f := Finsupp.equivFunOnFinite.symm (Fin.cons (K - ∑ i, x i) x)
    refine Finset.mem_image.mpr ⟨f, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
    · rw [Fin.sum_univ_succ]
      simpa [f] using Nat.sub_add_cancel hx
    · funext i
      simp [f]

/-- The number of residual exponent lists is bounded by the stars-and-bars count. -/
theorem card_residualLists_le (M K : ℕ) :
    (residualLists M K).card ≤ (M + K).choose K := by
  classical
  unfold residualLists
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
  rw [show M + 1 + K - 1 = M + K by omega]

end Erdos1163

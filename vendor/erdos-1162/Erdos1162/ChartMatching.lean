module

import Erdos1162.NormalizerMap
public import Erdos1162.OrbitLabellings
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Matching orbit charts and copy multiplicities

A type-preserving matching of orbit copies forces equal multiplicities of each orbit type
(`multiplicities_eq_of_matching`). Matching every block by an allowed coordinate change carries all
its point charts (`pointCharts_subset_of_copy_match`), and a permutation conjugating a group onto
itself lies in its normalizer (`chart_mem_normalizer`).
-/

public section

namespace Erdos1162

private def copiesEquivFiber {ι : Type*} (m : ι → ℕ) (i : ι) :
    Fin (m i) ≃ {b : (j : ι) × Fin (m j) // b.1 = i} where
  toFun k := ⟨⟨i, k⟩, rfl⟩
  invFun k := k.2 ▸ k.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,k⟩, rfl⟩; rfl

/-- Matching orbits of like type also matches the number of copies of each type. -/
theorem multiplicities_eq_of_matching {ι : Type*} {m m' : ι → ℕ}
    (σ : ((i : ι) × Fin (m i)) ≃ ((i : ι) × Fin (m' i)))
    (hσ : ∀ b, (σ b).1 = b.1) : m = m' := by
  funext i
  let e := (copiesEquivFiber m i).trans ((σ.subtypeEquiv
    (p := fun b => b.1 = i) (q := fun b => b.1 = i) (fun b => by change b.1 = i ↔ (σ b).1 = i; rw [hσ])).trans
    (copiesEquivFiber m' i).symm)
  simpa using Nat.card_congr e

variable {ι : Type*} (m d : ι → ℕ) (N : ∀ i, Subgroup (Equiv.Perm (Fin (d i))))

/-- Matching every block by an allowed coordinate change transports all its charts. -/
theorem pointCharts_subset_of_copy_match {p q : Equiv.Perm (OrbitPositions m d)}
    (hmatch : ∀ i (j : Fin (m i)), ∃ k : Fin (m i), ∃ c : N i,
      ∀ x, p ⟨i,j,x⟩ = q ⟨i,k,(c : Equiv.Perm _) x⟩) (i : ι) :
    pointCharts m d N p i ⊆ pointCharts m d N q i := by
  rintro _ ⟨⟨j, a⟩, rfl⟩
  obtain ⟨k, c, hc⟩ := hmatch i j
  exact ⟨⟨k, c * a⟩, funext (fun x => (hc (a.val x)).symm)⟩

/-- A pair of charts for identical group actions differs by a normalizing permutation. -/
theorem chart_mem_normalizer {α : Type*} (P : Subgroup (Equiv.Perm α))
    (c : Equiv.Perm α) (hc : P.map c.permCongrHom.toMonoidHom = P) :
    c ∈ Subgroup.normalizer (P : Set _) := by
  exact (mem_normalizer_iff_map_conj _ _).mpr hc

end Erdos1162

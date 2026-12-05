module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Active coordinates of orbit grids

`ActiveOrbitCoordinates F` collects the coordinates lying in fibres with more than one point, and
`card_activeOrbitCoordinates` counts them as the sum of the fibre sizes above one. When the orbit
grids `L i × R i` have nonempty factors and total size `n`, `activeOrbitCoordinates_degree_add_le`
shows that the active coordinates of `L` and of `R` together number at most `n`.
-/

@[expose] public section

namespace Erdos1162

/-- The coordinates in fibres with more than one point. -/
abbrev ActiveOrbitCoordinates {I : Type} (F : I → Type) :=
  Σ i : {i : I // 1 < Nat.card (F i)}, F i.val

theorem card_activeOrbitCoordinates {I : Type} [Fintype I] (F : I → Type)
    [∀ i, Finite (F i)] :
    Nat.card (ActiveOrbitCoordinates F) =
      ∑ i, if 1 < Nat.card (F i) then Nat.card (F i) else 0 := by
  classical
  rw [Nat.card_sigma, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (fun i => 1 < Nat.card (F i)))
    (fun i => by simp) (fun i => Nat.card (F i))).symm

private theorem active_card_add_le_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (if 1 < a then a else 0) + (if 1 < b then b else 0) ≤ a * b := by
  by_cases hleft : 1 < a
  · by_cases hright : 1 < b
    · simpa only [ite_eq_left hleft, ite_eq_left hright] using add_le_mul hleft hright
    · have h : b = 1 := le_antisymm (Nat.le_of_not_lt hright) hb
      simp [h, hleft]
  · have h : a = 1 := le_antisymm (Nat.le_of_not_lt hleft) ha
    by_cases hright : 1 < b <;> simp [h, hright]

/-- Compressing singleton coordinates away leaves at most the total degree of the orbit grids. -/
theorem activeOrbitCoordinates_degree_add_le {I : Type} [Fintype I] (L R : I → Type)
    [∀ i, Finite (L i)] [∀ i, Finite (R i)] [∀ i, Nonempty (L i)] [∀ i, Nonempty (R i)]
    {n : ℕ} (h : (∑ i, Nat.card (L i) * Nat.card (R i)) = n) :
    Nat.card (ActiveOrbitCoordinates L) + Nat.card (ActiveOrbitCoordinates R) ≤ n := by
  rw [card_activeOrbitCoordinates L, card_activeOrbitCoordinates R, ← Finset.sum_add_distrib, ← h]
  exact Finset.sum_le_sum (fun i _ => active_card_add_le_mul (Nat.card_pos (α := L i))
    (Nat.card_pos (α := R i)))

/-- info: 'Erdos1162.activeOrbitCoordinates_degree_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activeOrbitCoordinates_degree_add_le

end Erdos1162

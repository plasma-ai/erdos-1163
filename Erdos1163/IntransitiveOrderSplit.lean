module

public import Erdos1162.InvariantSubset
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Subgroup

/-!
# Order splitting for intransitive permutation groups

An intransitive permutation group `H` on a finite set `X` has order `|P| |Q|` for permutation groups
`P` and `Q` on nonempty finite sets `Y` and `Z` with `|Y| + |Z| = |X|`
(`exists_intransitive_order_split`). In the proof `Y` is an orbit, `Z` its complement, `P` the image
of `H` on the orbit and `Q` the kernel acting on the complement.
-/

@[expose] public section

open Erdos1162

namespace Erdos1163

/-- For an intransitive action, split the points into one orbit and its
complement. The group order is the product of the orders of the orbit
image and the kernel acting on the complement. -/
theorem exists_intransitive_order_split {X : Type} [Finite X]
    (H : Subgroup (Equiv.Perm X)) (h : ¬ MulAction.IsPretransitive H X) :
    ∃ (Y Z : Type) (_ : Finite Y) (_ : Finite Z)
      (P : Subgroup (Equiv.Perm Y)) (Q : Subgroup (Equiv.Perm Z)),
      0 < Nat.card Y ∧ 0 < Nat.card Z ∧ Nat.card Y + Nat.card Z = Nat.card X ∧
      Nat.card H = Nat.card P * Nat.card Q := by
  obtain ⟨S, hS, hSc⟩ := exists_subMulAction_of_not_isPretransitive h
  let : Nonempty S := hS
  let : Nonempty ↥(Sᶜ) := hSc
  let ρ := MulAction.toPermHom (restrictionKernel H S) ↥(Sᶜ)
  have hρ : Function.Injective ρ := MulAction.toPerm_injective
  refine ⟨S, ↥(Sᶜ), inferInstance, inferInstance, inducedGroup H S, ρ.range,
    Nat.card_pos, Nat.card_pos, card_add_card_compl S, ?_⟩
  calc
    Nat.card H = Nat.card (restrictionKernel H S) * Nat.card (inducedGroup H S) :=
      (Subgroup.card_ker_mul_card_of_surjective (toInducedGroup_surjective (G := H) (Y := S))).symm
    _ = Nat.card (inducedGroup H S) * Nat.card ρ.range := by
      rw [Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv, mul_comm]

end Erdos1163

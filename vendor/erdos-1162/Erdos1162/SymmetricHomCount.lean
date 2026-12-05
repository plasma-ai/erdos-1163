module

public import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Closure

/-!
# Counting homomorphisms between symmetric groups

`card_monoidHom_perm_le_factorial_sq`: there are at most `(m!)²` homomorphisms from `S_n` to `S_m`,
since a homomorphism out of a symmetric group is determined by the images of two generators.
-/

public section

namespace Erdos1162

/-- A homomorphism out of a symmetric group is fixed by the images of two generators, so
there are at most `(m!)²` homomorphisms into `S_m`. -/
theorem card_monoidHom_perm_le_factorial_sq (n m : ℕ) :
    Nat.card (Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)) ≤ m.factorial ^ 2 := by
  have htarget : Nat.card (Equiv.Perm (Fin m)) = m.factorial := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rcases Nat.lt_or_ge n 2 with hsmall | hlarge
  · have hsub : Subsingleton (Equiv.Perm (Fin n)) := by
      rw [← Finite.card_le_one_iff_subsingleton, Nat.card_perm, Nat.card_eq_fintype_card,
        Fintype.card_fin, Nat.factorial_eq_one.mpr (by omega)]
    have hhom : Subsingleton (Equiv.Perm (Fin n) →* Equiv.Perm (Fin m)) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact (Finite.card_le_one_iff_subsingleton.mpr hhom).trans
      (Nat.one_le_pow _ _ (Nat.factorial_pos m))
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hgen := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := k))
      support_finRotate 0
    let evalGens : (Equiv.Perm (Fin (k + 2)) →* Equiv.Perm (Fin m)) →
        Equiv.Perm (Fin m) × Equiv.Perm (Fin m) := fun f =>
      ⟨f (finRotate _), f (Equiv.swap 0 (finRotate _ 0))⟩
    have hevalInj : Function.Injective evalGens := by
      intro f g hfg
      obtain ⟨hrot, hswap⟩ := Prod.mk.inj hfg
      refine MonoidHom.eq_of_eqOn_dense hgen ?_
      rintro x (rfl | rfl)
      · exact hrot
      · exact hswap
    calc Nat.card (Equiv.Perm (Fin (k + 2)) →* Equiv.Perm (Fin m))
        ≤ Nat.card (Equiv.Perm (Fin m) × Equiv.Perm (Fin m)) :=
          Nat.card_le_card_of_injective evalGens hevalInj
      _ = m.factorial ^ 2 := by rw [Nat.card_prod, htarget, sq]

end Erdos1162

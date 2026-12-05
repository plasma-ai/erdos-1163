module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Index of proper subgroups of alternating groups

For `m ≥ 5`, every proper subgroup of the alternating group on `Fin m` has index at least `m`
(`alternating_index_ge_degree`). A smaller index would give a faithful coset action on fewer than
`m` points, whose symmetric group has too small an order.
-/

@[expose] public section

namespace Erdos1163

/-- For `m ≥ 5`, every proper subgroup of the alternating group has index
at least `m`. A smaller index would give a faithful coset action on fewer
than `m` points, whose symmetric group has too small an order. -/
theorem alternating_index_ge_degree {m : ℕ} (hm : 5 ≤ m)
    (J : Subgroup (alternatingGroup (Fin m))) (hJ : J ≠ ⊤) : m ≤ J.index := by
  let A := alternatingGroup (Fin m)
  let _ : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simpa using hm)
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let f := MulAction.toPermHom A (A ⧸ J)
  have hker : f.ker = ⊥ := by
    change (MulAction.toPermHom A (A ⧸ J)).ker = ⊥
    rw [← J.normalCore_eq_ker]
    rcases J.normalCore_normal.eq_bot_or_eq_top with hb | ht
    · exact hb
    · exact (hJ (top_le_iff.mp (ht ▸ J.normalCore_le))).elim
  have hcard : Nat.card A ≤ J.index.factorial := by
    have h := Nat.card_le_card_of_injective f (f.ker_eq_bot_iff.mp hker)
    rwa [Nat.card_perm, ← J.index_eq_card] at h
  have hA : 2 * Nat.card A = m.factorial := by
    dsimp only [A]
    rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]
  by_contra! hsmall
  have horder : Nat.card A ≤ (m - 1).factorial :=
    hcard.trans (Nat.factorial_le (show J.index ≤ m - 1 by omega))
  have hlt : 2 * (m - 1).factorial < m.factorial := by
    rw [← Nat.mul_factorial_pred (by omega : m ≠ 0)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
  exact (not_lt_of_ge (Nat.mul_le_mul_left 2 horder)) (hA ▸ hlt)

end Erdos1163

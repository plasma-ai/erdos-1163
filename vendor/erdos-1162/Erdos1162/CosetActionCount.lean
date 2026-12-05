module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Finite.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting subgroups of given index by coset actions

`card_subgroups_index_eq_le_hom` bounds the number of subgroups of index `m` in a finite group `G`
by `|Hom(G, S_m)|`. For `m > 0`, the coset action with the identity coset labelled zero recovers the
subgroup as the stabilizer of zero. For `m = 0` there are no such subgroups.
-/

public section

namespace Erdos1162

/-- Label the identity coset by zero. Its stabilizer recovers the subgroup from the
permutation representation, so no choice of a marked point is needed in the count. -/
theorem card_subgroups_index_eq_le_hom {G : Type*} [Group G] [Finite G] (m : ℕ) :
    Nat.card {H : Subgroup G // H.index = m} ≤ Nat.card (G →* Equiv.Perm (Fin m)) := by
  classical
  let A := {H : Subgroup G // H.index = m}
  let base (H : A) : G ⧸ H.val := (1 : G)
  let zeroAt (H : A) : Fin m := ⟨0, by rw [← H.property]; exact Nat.card_pos (α := G ⧸ H.val)⟩
  let label (H : A) : (G ⧸ H.val) ≃ Fin m :=
    (Finite.equivFinOfCardEq H.property).setValue (base H) (zeroAt H)
  have hbase (H : A) : label H (base H) = zeroAt H := Equiv.setValue_eq ..
  let repr (H : A) : G →* Equiv.Perm (Fin m) :=
    (label H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H.val))
  have recover (H : A) (g : G) : g ∈ H.val ↔ repr H g (zeroAt H) = zeroAt H := by
    change g ∈ H.val ↔ label H (g • (label H).symm (zeroAt H)) = zeroAt H
    rw [← hbase H, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    change g ∈ H.val ↔ g ∈ MulAction.stabilizer G (base H)
    rw [show MulAction.stabilizer G (base H) = H.val from MulAction.stabilizer_quotient H.val]
  have hinj : Function.Injective repr := by
    intro H K h
    apply Subtype.ext
    ext g
    rw [recover H, recover K, h]
  let : Finite (G →* Equiv.Perm (Fin m)) := Finite.of_injective
    (fun f : G →* Equiv.Perm (Fin m) => (f : G → Equiv.Perm (Fin m))) DFunLike.coe_injective
  exact Nat.card_le_card_of_injective repr hinj

end Erdos1162

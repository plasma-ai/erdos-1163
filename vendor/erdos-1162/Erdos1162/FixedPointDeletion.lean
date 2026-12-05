module

public import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.SetLike.Fintype
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Subgroups with a fixed point

The subgroups of `S_{n+1}` fixing a given point are in bijection with the subgroups of `S_n`
(`card_subgroups_fixing_point`). Forgetting which point is fixed, the number of subgroups of
`S_{n+1}` with some fixed point is at most `n+1` times the number of subgroups of `S_n`
(`card_subgroups_with_fixed_point_le`).
-/

public section

namespace Erdos1162

/-- Marking a fixed point leaves a completely arbitrary subgroup on the other labels. -/
theorem card_subgroups_fixing_point {n : ℕ} (i : Fin (n + 1)) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin (n + 1))) // ∀ g ∈ H, g i = i} =
      Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  let f := (Equiv.Perm.ofSubtype : Equiv.Perm {j : Fin (n+1) // j ≠ i} →* Equiv.Perm (Fin (n+1)))
  have hfix (H : Subgroup (Equiv.Perm (Fin (n+1)))) :
      (∀ g ∈ H, g i = i) ↔ H ≤ f.range := by
    constructor
    · intro h g hg
      apply Equiv.Perm.mem_range_ofSubtype_iff.mpr
      rintro j hj rfl
      exact Equiv.Perm.mem_support.mp hj (h g hg)
    · intro h g hg
      by_contra hn
      exact Equiv.Perm.mem_range_ofSubtype_iff.mp (h hg) (Equiv.Perm.mem_support.mpr hn) rfl
  let e := MonoidHom.ofInjective (f := f) Equiv.Perm.ofSubtype_injective
  exact Nat.card_congr <| (Equiv.subtypeEquivRight hfix).trans
    ((Subgroup.MapSubtype.orderIso f.range).symm.toEquiv.trans <|
      (e.symm.mapSubgroup.toEquiv.trans (finSuccAboveEquiv i).symm.permCongrHom.mapSubgroup.toEquiv))

/-- Forgetting the marked fixed point gives an upper bound, allowing multiple fixed points. -/
theorem card_subgroups_with_fixed_point_le (n : ℕ) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin (n+1))) // ∃ i, ∀ g ∈ H, g i = i} ≤
      (n+1) * Nat.card (Subgroup (Equiv.Perm (Fin n))) := by
  classical
  let H := Subgroup (Equiv.Perm (Fin (n+1)))
  let F (i : Fin (n+1)) (K : H) := ∀ g ∈ K, g i = i
  let mark (K : {K : H // ∃ i, F i K}) : Σ i, {K : H // F i K} :=
    ⟨K.property.choose, K.val, K.property.choose_spec⟩
  have hinj : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun x : Σ i, {K : H // F i K} => x.2.val) h)
  have h := Nat.card_le_card_of_injective mark hinj
  simpa only [Nat.card_sigma, F, H, card_subgroups_fixing_point, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using h

end Erdos1162

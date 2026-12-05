module

public import Erdos1162.OrbitDeletion

/-!
# Orbit deletion by comparison of local actions

An isomorphism of local groups preserves the number of orbit quotient maps over a given exterior
(`orbit_quotient_maps_congr`). `HasLocalActionIn A H` says that `H` induces one of the local actions
in a finite set `A` on some labelled support. `card_compared_local_actions_le` shows that if each
`U ∈ A` is compared with a group on `v` labels at cost `D`, then the number of such subgroups of
`S_(b+w)` is at most `(b + w)_w · |A| D · |Sub(S_(b+v))|`, with `(b + w)_w` the falling factorial.
-/

@[expose] public section

open Equiv

namespace Erdos1162

universe u

/-- A faithful change of permutation representation preserves the number of
extensions over a given exterior. -/
theorem orbit_quotient_maps_congr {G : Type*} {U L : Type u} [Group G] [Group U] [Group L]
    (J : Subgroup G) (e : U ≃* L) :
    Nat.card (OrbitQuotientMap J U) = Nat.card (OrbitQuotientMap J L) := by
  rw [card_orbitQuotientMap_eq_fibre, card_orbitQuotientMap_eq_fibre]
  let change {A B : Type u} [Group A] [Group B] (f : A ≃* B) (X : OrbitFibre J A) : OrbitFibre J B := by
    let g := (MulEquiv.refl G).prodCongr f
    refine ⟨X.val.map g.toMonoidHom, ?_, ?_⟩
    · rw [Subgroup.map_map]
      exact X.property.1
    · rw [Subgroup.map_map]
      change X.val.map (f.toMonoidHom.comp (MonoidHom.snd G A)) = ⊤
      rw [← Subgroup.map_map, X.property.2, Subgroup.map_top_of_surjective _ f.surjective]
  apply Nat.card_congr
  have undo {A B : Type u} [Group A] [Group B] (f : A ≃* B) (X : OrbitFibre J A) :
      change f.symm (change f X) = X := by
    apply Subtype.ext
    let a := (MulEquiv.refl G).prodCongr f
    change (X.val.map a.toMonoidHom).map a.symm.toMonoidHom = X.val
    have ha : a.symm.toMonoidHom.comp a.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun x => a.symm_apply_apply x
    rw [Subgroup.map_map, ha, Subgroup.map_id]
  exact ⟨change e, change e.symm, undo e, undo e.symm⟩

/-- A subgroup induces one of the chosen local actions on some labelled support. -/
def HasLocalActionIn {n w : ℕ} (A : Finset (Subgroup (Perm (Fin w)))) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U ∈ A, ∃ u, InducesLocalAction H u U

/-- A pointwise comparison of literal quotient-map counts gives a recurrence
in degree b+v. One copy of the comparator suffices for the entire exterior sum. -/
theorem card_compared_local_actions_le {b w v D : ℕ} (A : Finset (Subgroup (Perm (Fin w))))
    (h : ∀ U ∈ A, ∃ L : Subgroup (Perm (Fin v)), ∀ J : Subgroup (Perm (Fin b)),
      Nat.card (OrbitQuotientMap J U) ≤ D * Nat.card (OrbitQuotientMap J L)) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // HasLocalActionIn A H} ≤
      (b+w).descFactorial w * (A.card*D) * Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let Rows (U : A) := {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u U.val}
  let mark (H : {H : Subgroup (Perm (Fin (b+w))) // HasLocalActionIn A H}) : Σ U : A, Rows U :=
    ⟨⟨H.property.choose,H.property.choose_spec.1⟩, H.val,H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun _ _ he => Subtype.ext (congrArg (fun s : Σ U : A, Rows U => s.2.val) he)
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : A, (b+w).descFactorial w * (D * Nat.card (Subgroup (Perm (Fin (b+v))))) := by
      apply Finset.sum_le_sum
      intro U _
      obtain ⟨L,hL⟩ := h U.val U.property
      apply (card_subgroups_with_local_action_le_sum b w U.val).trans
      apply Nat.mul_le_mul_left
      apply (Finset.sum_le_sum (fun J _ => hL J)).trans
      rw [← Finset.mul_sum]
      apply Nat.mul_le_mul_left
      have ht := orbitQuotientMap_tail_le b v 0 0 L
      rw [show b+(0+1)*v = b+v by omega] at ht
      simpa using ht
    _ = _ := by simp; ring

end Erdos1162

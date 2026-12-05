module

public import Erdos1162.OrbitDeletion

/-!
# Counting local actions over a short axis

`InducesLocalActionOverAxis H u U N` says that `H` induces `U` on the labelled support `u` and that
its local kernel contains `N`. If the kernel of a homomorphism `U → S_v` lies in `N`,
`card_local_actions_over_axis_le` bounds the number of subgroups of `S_{b+w}` admitting such a
support by `(b+w).descFactorial w` times the number of subgroups of `S_{b+v}`. The comparison degree
is smaller when `v < w`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv

namespace Erdos1162

/-- For a marked local action, the original axis contains every
permutation in the kernel of the chosen compression. -/
def InducesLocalActionOverAxis {n w : ℕ} (H : Subgroup (Perm (Fin n)))
    (u : Fin w ↪ Fin n) (U : Subgroup (Perm (Fin w))) (N : Subgroup U) : Prop :=
  InducesLocalAction H u U ∧ N ≤ localKernel H u U

private theorem card_fixed_support_over_axis_le {b w v : ℕ}
    (u : Fin w ↪ Fin (b+w)) (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (p : U →* Perm (Fin v)) (hp : p.ker ≤ N) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // InducesLocalActionOverAxis H u U N} ≤
      Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let G := Perm (Fin b)
  let E := inducedLocalActionEquiv u U
  let Src := {H : Subgroup (Perm (Fin (b+w))) // InducesLocalActionOverAxis H u U N}
  let pull (H : Src) := E.symm ⟨H.val, H.property.1⟩
  let proj : G × U →* G × Perm (Fin v) := (MonoidHom.id G).prodMap p
  let e : Fin b ⊕ Fin v ≃ Fin (b+v) := Fintype.equivFinOfCardEq (by simp)
  let coord : G × Perm (Fin v) →* Perm (Fin (b+v)) :=
    e.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin b) (Fin v))
  have hcoord : Function.Injective coord :=
    e.permCongrHom.injective.comp Perm.sumCongrHom_injective
  have hker (H : Src) : proj.ker ≤ (pull H).2.val := by
    have hAxis := inducedLocalActionEquiv_localKernel u U (pull H)
    have he : E (pull H) = ⟨H.val, H.property.1⟩ := E.apply_symm_apply _
    rw [he] at hAxis
    rintro ⟨g, a⟩ hga
    have h : (g, p a) = (1, 1) := hga
    have hg : g = 1 := congrArg Prod.fst h
    have ha : a ∈ p.ker := congrArg Prod.snd h
    have hl : a ∈ (pull H).2.val.goursatSnd :=
      hAxis ▸ H.property.2 (hp ha)
    rw [hg]
    exact Subgroup.mem_goursatSnd.mp hl
  let encode (H : Src) : Subgroup (Perm (Fin (b+v))) :=
    ((pull H).2.val.map proj).map coord
  have he : Function.Injective encode := by
    intro H H' hh
    have hm := Subgroup.map_injective hcoord hh
    have hs := congrArg (Subgroup.comap proj) hm
    rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq,
      sup_eq_left.mpr (hker H), sup_eq_left.mpr (hker H')] at hs
    have horig (H : Src) : (pull H).2.val.map (supportAction u U) = H.val := by
      rw [← inducedLocalActionEquiv_apply_subgroup]
      exact congrArg Subtype.val (E.apply_symm_apply _)
    apply Subtype.ext
    rw [← horig H, ← horig H', hs]
  exact Nat.card_le_card_of_injective encode he

/-- If the original axis contains the kernel of a permutation action on
v labels, the marked count has a predecessor in degree b+v. -/
theorem card_local_actions_over_axis_le (b w v : ℕ)
    (U : Subgroup (Perm (Fin w))) (N : Subgroup U)
    (p : U →* Perm (Fin v)) (hp : p.ker ≤ N) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) //
      ∃ u, InducesLocalActionOverAxis H u U N} ≤
      (b+w).descFactorial w * Nat.card (Subgroup (Perm (Fin (b+v)))) := by
  classical
  let Src := {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalActionOverAxis H u U N}
  let Rows (u : Fin w ↪ Fin (b+w)) :=
    {H : Subgroup (Perm (Fin (b+w))) // InducesLocalActionOverAxis H u U N}
  let mark (H : Src) : Σ u : Fin w ↪ Fin (b+w), Rows u :=
    ⟨H.property.choose, H.val, H.property.choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h => Subtype.ext
    (congrArg (fun x : Σ u : Fin w ↪ Fin (b+w), Rows u => x.2.val) h)
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Fin w ↪ Fin (b+w), Nat.card (Subgroup (Perm (Fin (b+v)))) :=
      Finset.sum_le_sum fun u _ => card_fixed_support_over_axis_le u U N p hp
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin]
      rfl

end Erdos1162

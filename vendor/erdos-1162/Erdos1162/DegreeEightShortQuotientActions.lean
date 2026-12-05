module

public import Erdos1162.DihedralBlock
public import Erdos1162.ElementaryBinaryActionChart
public import Erdos1162.ShortLocalAxisEvenRow

/-!
# Short quotient actions for degree-eight axes

If subgroups have indices summing to at most `v` and normal cores intersecting inside `N`, some
homomorphism to `S_v` has kernel in `N`. For a marked eight-point local group `U` with local kernel
`K`, such a cover with `v = 7` and `N = K` gives a short axis. Other sufficient conditions are a
normal `N ≤ K` with `U ⧸ N` dihedral of order eight, elementary abelian of order eight, or a product
`A × B` with `|A|+|B| ≤ 7`, or `|U| = 8` and `K ≠ 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Equiv
open scoped BigOperators

namespace Erdos1162

/-- A joint normal core is the kernel of the permutation action on the
disjoint union of the associated coset spaces. -/
theorem exists_perm_hom_with_kernel_le_of_coset_cover {G I : Type*} [Group G]
    [Finite G] [Fintype I] (N : Subgroup G) (S : I → Subgroup G)
    (hcore : (⨅ i, (S i).normalCore) ≤ N) {v : ℕ} (hsize : (∑ i, (S i).index) ≤ v) :
    ∃ p : G →* Perm (Fin v), p.ker ≤ N := by
  let B := Σ i : I, G ⧸ S i
  let F := MonoidHom.pi (fun i : I => MulAction.toPermHom G (G ⧸ S i))
  let σ := Perm.sigmaCongrRightHom (fun i : I => G ⧸ S i)
  let e := Finite.equivFin B
  have hB : Nat.card B ≤ v := by
    rw [Nat.card_sigma]
    simpa only [Subgroup.index_eq_card] using hsize
  let j : Fin (Nat.card B) ↪ Fin v := Fin.castLEEmb hB
  let coord := (Perm.viaEmbeddingHom j).comp (e.permCongrHom.toMonoidHom.comp σ)
  have hi : Function.Injective coord := (Perm.viaEmbeddingHom_injective j).comp
    (e.permCongrHom.injective.comp Perm.sigmaCongrRightHom_injective)
  let p := coord.comp F
  refine ⟨p, ?_⟩
  intro a ha
  apply hcore
  have he : coord (F a) = 1 := ha
  rw [← map_one coord] at he
  have he' := hi he
  rw [Subgroup.mem_iInf]
  intro i
  rw [Subgroup.normalCore_eq_ker]
  exact congrFun he' i

/-- A checked family of coset stabilizers on the original local group
provides a short comparison for its actual axis. -/
theorem hasShortAxisEight_of_coset_cover {n : ℕ} {I : Type*} [Fintype I]
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (S : I → Subgroup U)
    (hcore : (⨅ i, (S i).normalCore) ≤ localKernel H u U)
    (hsize : (∑ i, (S i).index) ≤ 7) : HasShortAxisEight H := by
  obtain ⟨p, hp⟩ := exists_perm_hom_with_kernel_le_of_coset_cover _ S hcore hsize
  exact ⟨U, u, hu, p, hp⟩

/-- A quotient isomorphic to the dihedral four-point group can be
represented on its original four comparator labels. -/
theorem hasShortAxisEight_of_dihedral_quotient {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (e : (U ⧸ N) ≃* dihedralBlock) : HasShortAxisEight H := by
  exact hasShortAxisEight_of_quotient_action H U u hu N hN (by decide : 4 ≤ 7)
    (dihedralBlock.subtype.comp e.toMonoidHom) (dihedralBlock.subtype_injective.comp e.injective)

/-- An actual elementary quotient of order eight has a faithful action
on the disjoint union of three two-point sets. -/
theorem hasShortAxisEight_of_elementary_order_eight_quotient {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hcard : Nat.card (U ⧸ N) = 8)
    (hpow : ∀ g : U ⧸ N, g^2 = 1) : HasShortAxisEight H := by
  let Q := U ⧸ N
  obtain ⟨_, c, _⟩ := elementaryBinary_action_chart (1 : Q) 3 hcard hpow
  let A := Multiplicative (Fin 3 → ZMod 2)
  let B := Multiplicative (ZMod 2)
  let proj (i : Fin 3) : A →* B :=
    { toFun := fun a => Multiplicative.ofAdd (a.toAdd i)
      map_one' := rfl
      map_mul' _ _ := rfl }
  let F := MonoidHom.pi (fun i : Fin 3 => (MulAction.toPermHom B B).comp (proj i))
  let perm := (Perm.sigmaCongrRightHom (fun _ : Fin 3 => B)).comp F
  have hp : Function.Injective perm := by
    intro a b h
    have h' := Perm.sigmaCongrRightHom_injective h
    apply Multiplicative.toAdd.injective
    funext i
    have hi : proj i a = proj i b :=
      MulAction.toPerm_injective (α := B) (β := B) (congrFun h' i)
    exact congrArg Multiplicative.toAdd hi
  let label : (Σ _ : Fin 3, B) ≃ Fin 6 := Fintype.equivFinOfCardEq (by simp [B, ZMod.card])
  let f := label.permCongrHom.toMonoidHom.comp (perm.comp c.toMonoidHom)
  exact hasShortAxisEight_of_quotient_action H U u hu N hN (by decide : 6 ≤ 7) f
    (label.permCongrHom.injective.comp (hp.comp c.injective))

/-- Regular actions on the two direct factors give a short faithful
quotient action when their orders sum to at most seven. -/
theorem hasShortAxisEight_of_product_quotient {n : ℕ} {A B : Type*}
    [Group A] [Group B] [Finite A] [Finite B]
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (e : (U ⧸ N) ≃* A × B)
    (hsize : Nat.card A + Nat.card B ≤ 7) : HasShortAxisEight H := by
  let p := (Perm.sumCongrHom A B).comp ((MulAction.toPermHom A A).prodMap (MulAction.toPermHom B B))
  have hp : Function.Injective p := Perm.sumCongrHom_injective.comp (Function.Injective.prodMap
    (MulAction.toPerm_injective (α := A) (β := A)) (MulAction.toPerm_injective (α := B) (β := B)))
  let l := Finite.equivFin (A ⊕ B)
  let f := l.permCongrHom.toMonoidHom.comp (p.comp e.toMonoidHom)
  have hl : Nat.card (A ⊕ B) ≤ 7 := by rwa [Nat.card_sum]
  exact hasShortAxisEight_of_quotient_action H U u hu N hN hl f
    (l.permCongrHom.injective.comp (hp.comp e.injective))

/-- A nontrivial axis of an order-eight local action passes to a quotient
of order at most four. -/
theorem hasShortAxisEight_of_nontrivial_axis_order_eight {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : N ≤ localKernel H u U) (hcard : Nat.card U = 8) (hn : N ≠ ⊥) : HasShortAxisEight H := by
  apply hasShortAxisEight_of_quotient_card_le H U u hu N hN
  suffices h : Nat.card (U ⧸ N) ≤ 4 from h.trans (by decide)
  have hmul := N.index_mul_card
  rw [Subgroup.index_eq_card, hcard] at hmul
  have hbig := N.one_lt_card_iff_ne_bot.mpr hn
  by_contra! h
  have hcontra := (Nat.mul_le_mul (show 5 ≤ Nat.card (U ⧸ N) by omega)
    (show 2 ≤ Nat.card N by omega)).trans_eq hmul
  omega

/-- info: 'Erdos1162.hasShortAxisEight_of_elementary_order_eight_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasShortAxisEight_of_elementary_order_eight_quotient

end Erdos1162

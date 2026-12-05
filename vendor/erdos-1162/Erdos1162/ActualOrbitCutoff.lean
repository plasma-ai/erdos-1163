module

public import Erdos1162.OrbitDeletion
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Orbit cutoffs from excluded transitive actions

`HasOrbitCutoff T H` means every orbit of `H` has fewer than `T` points, and
`HasTransitiveOrbit w H` means `H` induces a transitive action on a labelled support of size `w`.
Each actual orbit supplies such an action, so excluding all widths from `T` through `n` gives the
cutoff (`orbitCutoff_of_no_large_transitiveOrbit`). Conversely, `induced_transitive_width_lt_cutoff`
shows that a nonempty support carrying an induced transitive action has width below `C` when
`HasOrbitCutoff C H` holds.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- The orbit cutoff predicate for `(T, H)`: every orbit of `H` on `Fin n` has
fewer than `T` points. -/
def HasOrbitCutoff {n : ℕ} (T : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, Nat.card (orbit H x) < T

/-- The physical subgroup induces a transitive action on a chosen support. -/
def HasTransitiveOrbit {n : ℕ} (w : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U : Subgroup (Perm (Fin w)), IsPretransitive U (Fin w) ∧ ∃ u, InducesLocalAction H u U

/-- Relabelling one actual orbit gives a marked transitive action of its width. -/
theorem hasTransitiveOrbit_of_actual_orbit {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n) :
    HasTransitiveOrbit (Nat.card (orbit H x)) H := by
  let e := Finite.equivFin (orbit H x)
  let ρ : H →* Perm (Fin (Nat.card (orbit H x))) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H (orbit H x))
  let u := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have h (g : H) (i : Fin (Nat.card (orbit H x))) : g.val (u i) = u (ρ g i) := by
    change g.val (e.symm i).val = (e.symm (e (g • e.symm i))).val
    rw [e.symm_apply_apply]
    rfl
  have ht : IsPretransitive ρ.range (Fin (Nat.card (orbit H x))) := by
    constructor
    intro i j
    obtain ⟨g,hg⟩ := exists_smul_eq H (e.symm i) (e.symm j)
    refine ⟨ρ.rangeRestrict g,?_⟩
    change e (g • e.symm i) = j
    rw [hg,e.apply_symm_apply]
  refine ⟨ρ.range,ht,u,?_,?_⟩
  · intro g hg
    let k : H := ⟨g,hg⟩
    exact ⟨ρ.rangeRestrict k,h k⟩
  · intro p
    obtain ⟨g,rfl⟩ := ρ.rangeRestrict_surjective p
    exact ⟨g.val,g.property,h g⟩

/-- Excluding marked transitive actions from width T up to the ambient
degree bounds every actual orbit by the same strict cutoff. -/
theorem orbitCutoff_of_no_large_transitiveOrbit {n T : ℕ} (H : Subgroup (Perm (Fin n)))
    (h : ¬ ∃ w ∈ Finset.Icc T n, HasTransitiveOrbit w H) : HasOrbitCutoff T H := by
  intro x
  by_contra! hx
  have hw : Nat.card (orbit H x) ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : orbit H x → Fin n) Subtype.val_injective
  exact h ⟨Nat.card (orbit H x),Finset.mem_Icc.mpr ⟨hx,hw⟩,
    hasTransitiveOrbit_of_actual_orbit H x⟩

/-- The width of a marked transitive action is bounded by the ambient
cutoff, using the actual orbit of any point on its support. -/
theorem induced_transitive_width_lt_cutoff {C n w : ℕ} {H : Subgroup (Perm (Fin n))}
    {U : Subgroup (Perm (Fin w))} (u : Fin w ↪ Fin n) (i : Fin w)
    (hu : InducesLocalAction H u U) (ht : IsPretransitive U (Fin w))
    (hC : HasOrbitCutoff C H) : w < C := by
  let := ht
  let f (j : Fin w) : orbit H (u i) := ⟨u j,by
    obtain ⟨l,hl⟩ := exists_smul_eq U i j
    obtain ⟨g,hg,he⟩ := hu.2 l
    exact ⟨⟨g,hg⟩,(he i).trans (congrArg u hl)⟩⟩
  have hf : Function.Injective f := fun _ _ h => u.injective (congrArg Subtype.val h)
  have hle : w ≤ Nat.card (orbit H (u i)) := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hf
  exact hle.trans_lt (hC (u i))

end Erdos1162

/-- info: 'Erdos1162.orbitCutoff_of_no_large_transitiveOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.orbitCutoff_of_no_large_transitiveOrbit

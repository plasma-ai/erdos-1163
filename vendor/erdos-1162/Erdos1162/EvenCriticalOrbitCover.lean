module

public import Erdos1162.EvenCriticalOrbitRecognition
public import Erdos1162.OrbitDeletion

/-!
# Marked orbit covers by the even critical types

`HasEvenCriticalOrbitCover H` says that every point lies on a marked orbit whose local action is one
of the four even critical profile groups. Such a cover gives a chart of one of these types on each
orbit of `H` (`HasEvenCriticalOrbitCover.hasOrbitCharts`).
-/

@[expose] public section

open Equiv

namespace Erdos1162

/-- Every point lies on a marked orbit of one of the four even profile types. -/
def HasEvenCriticalOrbitCover {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
    i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

/-- A marked cover by the four transitive profile types yields a chart on
each actual orbit class. -/
theorem HasEvenCriticalOrbitCover.hasOrbitCharts {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasEvenCriticalOrbitCover H) : HasEvenCriticalOrbitCharts H := by
  let π := MulAction.orbitRel H (Fin n)
  change ∀ o : Quotient π, ∃ (i : Fin 6) (e : Fin (profileOrbitDegree i) ≃ OrbitBlock π o),
    i.val < 4 ∧ IsOrbitChart H (profileBlock i).group (fun x => (e x).val)
  intro o
  refine Quotient.inductionOn o ?_
  intro x
  obtain ⟨i, u, hi, ⟨a, rfl⟩, hu⟩ := h x
  let j (b : Fin (profileOrbitDegree i)) : OrbitBlock π (Quotient.mk π (u a)) := ⟨u b, by
    obtain ⟨p, hp⟩ := (profileBlock i).transitive a b
    obtain ⟨g, hg, hgu⟩ := hu.2 p
    apply Quotient.sound
    exact ⟨⟨g, hg⟩, (hgu a).trans (congrArg u hp)⟩⟩
  have hj : Function.Bijective j := by
    constructor
    · intro b c hbc
      exact u.injective (congrArg Subtype.val hbc)
    · intro y
      obtain ⟨g, hg⟩ := Quotient.exact y.property
      obtain ⟨p, hp⟩ := hu.1 g.val g.property
      exact ⟨p.val a, Subtype.ext ((hp a).symm.trans hg)⟩
  refine ⟨i, Equiv.ofBijective j hj, hi, ⟨u.injective, ?_, ?_⟩⟩
  · intro g
    exact hu.1 g.val g.property
  · intro p
    obtain ⟨g, hg, hgu⟩ := hu.2 p
    exact ⟨⟨g, hg⟩, hgu⟩

end Erdos1162

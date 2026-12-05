module

public import Erdos1162.CriticalCyclicFourOrbitChart
public import Erdos1162.CyclicFourCompleteSupports

/-!
# Cyclic-four and even critical orbit covers

`HasCyclicFourOrEvenCriticalOrbitCover H` says that every point lies in a regular cyclic-four
support or in an orbit carrying one of the four even critical orbit actions. In even degree,
numbering the regular cyclic-four supports leaves a normalized even critical profile on the
complement (`HasCyclicFourOrEvenCriticalOrbitCover.hasRealizedProfile`), and a cover outside the
purely critical family has at least one cyclic-four support
(`HasCyclicFourOrEvenCriticalOrbitCover.regularSupportCount_pos`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- Every point is covered by a regular cyclic-four orbit or one of the four
even critical orbit actions. -/
def HasCyclicFourOrEvenCriticalOrbitCover {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, (∃ S ∈ regularCyclicFourSupports H, x ∈ S) ∨
    ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin n),
      i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group

private theorem transported_profileChart {n r a : ℕ} (he : 2*r+4*a = n)
    (H : Subgroup (Perm (Fin n))) (u : Fin a × MulZMod4 ↪ Fin n)
    (hact : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z))
    (hfull : ∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z))
    (hcover : ∀ x : Fin n, x ∉ Set.range u →
      ∃ (i : Fin 6) (v : Fin (profileOrbitDegree i) ↪ Fin n),
        i.val < 4 ∧ x ∈ Set.range v ∧ InducesLocalAction H v (profileBlock i).group) :
    HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv he).symm H) := by
  subst n
  change HasRealizedMixedEvenCriticalProfile r a H
  exact exists_criticalCyclicFourProfileChart H u hact hfull hcover

/-- In even degree, numbering every regular cyclic-four support leaves a
normalized even critical profile on the complementary labels. -/
theorem HasCyclicFourOrEvenCriticalOrbitCover.hasRealizedProfile {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : HasCyclicFourOrEvenCriticalOrbitCover H) (hn : Even n) :
    let a := Nat.card (regularCyclicFourSupports H)
    let r := n/2 - 2*a
    ∃ he : 2*r+4*a = n,
      HasRealizedMixedEvenCriticalProfile r a ((subgroupDegreeEquiv he).symm H) := by
  let a := Nat.card (regularCyclicFourSupports H)
  let r := n/2 - 2*a
  have he : 2*r+4*a = n := (regularCyclicFourSupports_even_degree H hn).symm
  obtain ⟨u,hu,hact,hfull⟩ := exists_regularCyclicFourPacket_complete_charts H
  refine ⟨he,transported_profileChart he H u hact hfull ?_⟩
  intro x hx
  rcases h x with ⟨S,hS,hxS⟩ | hcrit
  · obtain ⟨i,hi⟩ := (hu S).mp hS
    rw [← hi] at hxS
    obtain ⟨z,hz⟩ := hxS
    exact False.elim (hx ⟨(i,z),hz⟩)
  · exact hcrit

/-- A mixed cover outside the purely critical family has a positive packet size. -/
theorem HasCyclicFourOrEvenCriticalOrbitCover.regularSupportCount_pos {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : HasCyclicFourOrEvenCriticalOrbitCover H)
    (hcrit : ¬ HasEvenCriticalOrbitCover H) : 0 < Nat.card (regularCyclicFourSupports H) := by
  by_contra hzero
  apply hcrit
  intro x
  rcases h x with ⟨S,hS,_⟩ | hx
  · let : Nonempty (regularCyclicFourSupports H) := ⟨⟨S,hS⟩⟩
    exact (hzero Nat.card_pos).elim
  · exact hx

/-- info: 'Erdos1162.HasCyclicFourOrEvenCriticalOrbitCover.hasRealizedProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HasCyclicFourOrEvenCriticalOrbitCover.hasRealizedProfile

end Erdos1162

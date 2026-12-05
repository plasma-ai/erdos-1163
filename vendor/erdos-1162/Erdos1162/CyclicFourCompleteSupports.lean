module

public import Erdos1162.CyclicFourPacketSupports

/-!
# Complete charts of regular cyclic-four supports

`exists_regularCyclicFourPacket_complete_charts` enumerates the `a` regular cyclic-four supports of
a permutation group `H` by one injective chart `Fin a × ℤ/4 ↪ X` that keeps the original labels, on
which `H` acts by translations in each block and every translation occurs. The marked support is the
union of the regular cyclic-four supports (`range_eq_sUnion_regularCyclicFourSupports`), these
supports use at most `n` labels in degree `n` (`regularCyclicFourSupports_degree_le`), and in even
degree their complement has even degree (`regularCyclicFourSupports_even_degree`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- The disjoint cyclic-four charts can enumerate every regular cyclic-four
support while retaining the original labels and all local translations. -/
theorem exists_regularCyclicFourPacket_complete_charts {X : Type*} [Finite X]
    (H : Subgroup (Perm X)) :
    ∃ u : Fin (Nat.card (regularCyclicFourSupports H)) × MulZMod4 ↪ X,
      (∀ S, S ∈ regularCyclicFourSupports H ↔ ∃ i, Set.range (fun z => u (i,z)) = S) ∧
      (∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) ∧
      (∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z)) := by
  let S := regularCyclicFourSupports H
  obtain ⟨u,hu,hact,hfull⟩ := exists_regularCyclicFourPacket_charts H S Set.Subset.rfl
    (a := Nat.card S) le_rfl
  let indexedSupport (i : Fin (Nat.card S)) : S := ⟨Set.range (fun z => u (i,z)),hu i⟩
  have hInjective : Function.Injective indexedSupport := by
    intro i j hij
    have he : Set.range (fun z => u (i,z)) = Set.range (fun z => u (j,z)) :=
      congrArg Subtype.val hij
    have hx : u (i,1) ∈ Set.range (fun z => u (j,z)) := by
      rw [← he]
      exact ⟨1,rfl⟩
    obtain ⟨z,hz⟩ := hx
    exact congrArg Prod.fst (u.injective hz.symm)
  have hSurjective : Function.Surjective indexedSupport :=
    ((Nat.bijective_iff_injective_and_card indexedSupport).2
      ⟨hInjective,Nat.card_fin _⟩).2
  refine ⟨u,fun B => ⟨?_,?_⟩,hact,hfull⟩
  · intro hB
    obtain ⟨i,hi⟩ := hSurjective ⟨B,hB⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact hu i

/-- The exact marked support is the union of all regular cyclic-four supports. -/
theorem range_eq_sUnion_regularCyclicFourSupports {X : Type*}
    {H : Subgroup (Perm X)} {a : ℕ} (u : Fin a × MulZMod4 ↪ X)
    (hu : ∀ S, S ∈ regularCyclicFourSupports H ↔ ∃ i, Set.range (fun z => u (i,z)) = S) :
    Set.range u = ⋃₀ regularCyclicFourSupports H := by
  ext x
  constructor
  · rintro ⟨⟨i,z⟩,rfl⟩
    exact ⟨_,(hu _).mpr ⟨i,rfl⟩,⟨z,rfl⟩⟩
  · rintro ⟨S,hS,hx⟩
    obtain ⟨i,rfl⟩ := (hu S).mp hS
    obtain ⟨z,rfl⟩ := hx
    exact ⟨(i,z),rfl⟩

/-- Each of the distinct regular cyclic-four supports uses four labels. -/
theorem regularCyclicFourSupports_degree_le {n : ℕ} (H : Subgroup (Perm (Fin n))) :
    4*Nat.card (regularCyclicFourSupports H) ≤ n := by
  obtain ⟨u,_,_,_⟩ := exists_regularCyclicFourPacket_complete_charts H
  simpa only [Nat.card_prod,Nat.card_fin,natCard_mulZMod4,Nat.mul_comm] using
    Nat.card_le_card_of_injective u u.injective

/-- In even degree the complement of the full regular cyclic-four support
has degree twice the remaining half-degree. -/
theorem regularCyclicFourSupports_even_degree {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hn : Even n) :
    n = 2*(n/2 - 2*Nat.card (regularCyclicFourSupports H)) +
      4*Nat.card (regularCyclicFourSupports H) := by
  have hle := regularCyclicFourSupports_degree_le H
  obtain ⟨k,hk⟩ := hn
  omega

/-- info: 'Erdos1162.exists_regularCyclicFourPacket_complete_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_regularCyclicFourPacket_complete_charts

/-- info: 'Erdos1162.regularCyclicFourSupports_even_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regularCyclicFourSupports_even_degree

end Erdos1162

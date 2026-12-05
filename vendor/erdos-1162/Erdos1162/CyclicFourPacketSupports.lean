module

public import Erdos1162.CyclicFourPacketCount
public import Erdos1162.DegreeTransport
public import Mathlib.Data.Nat.Log

/-!
# Regular cyclic-four supports and large packets

`HasLargeCyclicFourPacket H` requires a packet of at least `64 (Nat.log 2 n + 1)` blocks in degree
`n`. A regular cyclic-four support is a four-point orbit on which `H` acts by all translations of
`ℤ/4` in some chart. Distinct regular supports are disjoint, and
`hasLargeCyclicFourPacket_of_supports` shows that reaching this threshold in distinct regular
supports gives a large packet.
-/

@[expose] public section

set_option autoImplicit false

open Equiv

namespace Erdos1162

/-- A packet at least logarithmic in the ambient degree. -/
def HasLargeCyclicFourPacket {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ a, 64*(Nat.log 2 n+1) ≤ a ∧
    ∃ b, ∃ he : b+4*a = n, HasCyclicFourPacket b a ((subgroupDegreeEquiv he).symm H)

/-- Disjoint regular cyclic-four charts give a packet on the original labels. -/
theorem hasLargeCyclicFourPacket_of_charts {n a : ℕ} (H : Subgroup (Perm (Fin n)))
    (ha : 64*(Nat.log 2 n+1) ≤ a) (u : Fin a × MulZMod4 ↪ Fin n)
    (h : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) :
    HasLargeCyclicFourPacket H := by
  have hsize := Fintype.card_le_of_injective u u.injective
  rw [Fintype.card_congr (cyclicFourPacketLabels a),Fintype.card_fin,Fintype.card_fin] at hsize
  let b := n-4*a
  have he : b+4*a = n := Nat.sub_add_cancel hsize
  refine ⟨a,ha,b,he,?_⟩
  have transport {m : ℕ} (he : b+4*a = m) (H : Subgroup (Perm (Fin m)))
      (u : Fin a × MulZMod4 ↪ Fin m)
      (h : ∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) :
      HasCyclicFourPacket b a ((subgroupDegreeEquiv he).symm H) := by
    subst m
    change HasCyclicFourPacket b a H
    let e := cyclicFourPacketLabels a
    let v := e.symm.toEmbedding.trans u
    apply hasCyclicFourPacket_of_action H v
    intro g hg
    choose t ht using h g hg
    refine ⟨Multiplicative.ofAdd (fun i => (t i).toAdd),?_⟩
    intro j
    obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective j
    change g (v (cyclicFourPacketLabels a (i,z))) =
      v (cyclicFourPacketPerm a _ (cyclicFourPacketLabels a (i,z)))
    rw [cyclicFourPacketPerm_apply]
    simpa only [v,e,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,
      toAdd_ofAdd,ofAdd_toAdd] using ht i z
  exact transport he H u h

/-- A literal orbit support with the full regular cyclic-four action. The chart
records its actual labels, and every cyclic translation occurs. -/
def IsRegularCyclicFourSupport {X : Type*} (H : Subgroup (Perm X)) (S : Set X) : Prop :=
  ∃ e : MulZMod4 ↪ X, Set.range e = S ∧
    (∀ g ∈ H, ∃ t, ∀ z, g (e z) = e (t*z)) ∧
    (∀ t, ∃ g ∈ H, ∀ z, g (e z) = e (t*z))

/-- The set of distinct literal supports, irrespective of their charts. -/
def regularCyclicFourSupports {X : Type*} (H : Subgroup (Perm X)) : Set (Set X) :=
  {S | IsRegularCyclicFourSupport H S}

theorem IsRegularCyclicFourSupport.exists_orbit {X : Type*} {H : Subgroup (Perm X)} {S : Set X}
    (hS : IsRegularCyclicFourSupport H S) : ∃ x : X, MulAction.orbit H x = S := by
  obtain ⟨e,rfl,hmove,hfull⟩ := hS
  refine ⟨e 1,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨⟨g,hg⟩,he⟩ := MulAction.mem_orbit_iff.mp hy
    change g (e 1) = y at he
    obtain ⟨t,ht⟩ := hmove g hg
    exact ⟨t, by simpa only [mul_one] using (ht 1).symm.trans he⟩
  · rintro ⟨t,rfl⟩
    obtain ⟨g,hg,ht⟩ := hfull t
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨⟨g,hg⟩,?_⟩
    change g (e 1) = e t
    simpa only [mul_one] using ht 1

theorem IsRegularCyclicFourSupport.disjoint_of_ne {X : Type*} {H : Subgroup (Perm X)} {S T : Set X}
    (hS : IsRegularCyclicFourSupport H S) (hT : IsRegularCyclicFourSupport H T) (hne : S ≠ T) :
    Disjoint S T := by
  obtain ⟨x,rfl⟩ := hS.exists_orbit
  obtain ⟨y,rfl⟩ := hT.exists_orbit
  rw [Set.disjoint_left]
  intro z hz hz'
  exact hne ((MulAction.orbit_eq_iff.mpr hz).symm.trans (MulAction.orbit_eq_iff.mpr hz'))

/-- Choose a specified number of distinct regular cyclic-four supports and
retain their individual chart and their original labels. -/
theorem exists_regularCyclicFourPacket_charts {X : Type*} [Finite X] (H : Subgroup (Perm X))
    (S : Set (Set X)) (hS : S ⊆ regularCyclicFourSupports H) {a : ℕ} (ha : a ≤ Nat.card S) :
    ∃ u : Fin a × MulZMod4 ↪ X,
      (∀ i, Set.range (fun z => u (i,z)) ∈ S) ∧
      (∀ g ∈ H, ∀ i, ∃ t : MulZMod4, ∀ z, g (u (i,z)) = u (i,t*z)) ∧
      (∀ i t, ∃ g ∈ H, ∀ z, g (u (i,z)) = u (i,t*z)) := by
  classical
  let : Fintype S := Fintype.ofFinite _
  have hs : Fintype.card (Fin a) ≤ Fintype.card S := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact ha
  let f : Fin a ↪ S := Classical.choice (Function.Embedding.nonempty_iff_card_le.mpr hs)
  have hchart (i : Fin a) := hS (f i).property
  choose e he hact hfull using hchart
  let u : Fin a × MulZMod4 ↪ X := ⟨fun x => e x.1 x.2,by
    rintro ⟨i,z⟩ ⟨j,w⟩ hij
    change e i z = e j w at hij
    have heq : i = j := by
      by_contra hne
      have hne' : (f i).val ≠ (f j).val := fun h => hne (f.injective (Subtype.ext h))
      have hdis := IsRegularCyclicFourSupport.disjoint_of_ne (hS (f i).property) (hS (f j).property) hne'
      rw [← he i,← he j, Set.disjoint_left] at hdis
      exact hdis (Set.mem_range_self z) ⟨w,hij.symm⟩
    subst j
    exact Prod.ext rfl ((e i).injective hij)⟩
  refine ⟨u,fun i => ?_,fun g hg i => hact i g hg,fun i t => hfull i t⟩
  change Set.range (e i) ∈ S
  rw [he i]
  exact (f i).property

/-- Select enough distinct regular cyclic-four supports to form a large packet
on their original labels. -/
theorem hasLargeCyclicFourPacket_of_supports {n : ℕ} (H : Subgroup (Perm (Fin n))) (S : Set (Set (Fin n)))
    (hS : S ⊆ regularCyclicFourSupports H) (hcount : 64*(Nat.log 2 n+1) ≤ Nat.card S) :
    HasLargeCyclicFourPacket H := by
  obtain ⟨u,_,h⟩ := exists_regularCyclicFourPacket_charts H S hS hcount
  exact hasLargeCyclicFourPacket_of_charts H le_rfl u h.1

/-- The exact residual after deleting large packets has fewer than the
logarithmic threshold of distinct regular cyclic-four supports. -/
theorem regularCyclicFourSupports_card_lt_of_not_large {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (h : ¬ HasLargeCyclicFourPacket H) :
    Nat.card (regularCyclicFourSupports H) < 64*(Nat.log 2 n+1) := by
  by_contra! hcount
  exact h (hasLargeCyclicFourPacket_of_supports H (regularCyclicFourSupports H) Set.Subset.rfl hcount)

/-- info: 'Erdos1162.regularCyclicFourSupports_card_lt_of_not_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regularCyclicFourSupports_card_lt_of_not_large

end Erdos1162

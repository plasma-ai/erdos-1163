module

public import Erdos1162.CanonicalSubgroups

/-!
# Recovery of permutation groups from orbit presentations

With surjective local quotient maps and full quotient projections,
`blockProjection_realizeBlockLift` recovers the prescribed permutation group on each labelled block.
`OrbitPresentation.equivSubgroup` identifies subgroups of `Perm α` with labelled partitions equipped
with a subgroup of the product of block permutation groups acting transitively on every block. For
fixed surjective quotient maps, `FullBlockLift.realize_injective` shows that a realized full lift
determines its orbit partition, local groups and quotient subgroup.
-/

@[expose] public section

namespace Erdos1162

/-- Read the action on a labelled block from the subgroup on the whole point set. -/
def blockProjection {ι Ω : Type*} {τ : ι → Type*} (label : Sigma τ ≃ Ω)
    (K : Subgroup (Equiv.Perm Ω)) (i : ι) : Subgroup (Equiv.Perm (τ i)) :=
  (K.comap (labelledPermHom label)).map (Pi.evalMonoidHom (fun j => Equiv.Perm (τ j)) i)

/-- With full quotient projections the realized subgroup determines the entire
prescribed permutation group on each orbit. -/
theorem blockProjection_realizeBlockLift {ι Ω : Type*} {τ B : ι → Type*} [∀ i, Group (B i)]
    (P : ∀ i, Subgroup (Equiv.Perm (τ i))) (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (hq : ∀ i, Function.Surjective (q i)) (U : Subgroup (∀ i, B i)) (i : ι)
    (hfull : Function.Surjective (fun u : U => u.1 i)) :
    blockProjection label (realizeBlockLift P label q U) i = P i := by
  rw [blockProjection, realizeBlockLift, ← Subgroup.map_map,
    Subgroup.comap_map_eq_self_of_injective (labelledPermHom_injective label)]
  ext g
  constructor
  · rintro ⟨_, ⟨f, _, rfl⟩, rfl⟩
    exact (f i).2
  · intro hg
    obtain ⟨f, hf⟩ := full_projection_comap_piMap q hq U i hfull ⟨g, hg⟩
    refine ⟨_, ⟨f.1, f.2, rfl⟩, ?_⟩
    exact congrArg Subtype.val hf

/-- A block of a partition of the labelled point set. -/
abbrev OrbitBlock {α : Type*} (π : Setoid α) (i : Quotient π) :=
  {x : α // Quotient.mk π x = i}

/-- The labelling that identifies the disjoint union of the blocks with the point set. -/
def orbitBlockLabel {α : Type*} (π : Setoid α) : (Σ i, OrbitBlock π i) ≃ α :=
  Equiv.sigmaFiberEquiv (Quotient.mk π)

/-- A labelled partition together with a subgroup of the product of its block
permutation groups that acts transitively on every block. -/
structure OrbitPresentation (α : Type*) where
  partition : Setoid α
  action : Subgroup ((i : Quotient partition) → Equiv.Perm (OrbitBlock partition i))
  transitive : ∀ i (x y : OrbitBlock partition i), ∃ g : action, (g.1 i) x = y

namespace OrbitPresentation

variable {α : Type*}

/-- Realize the orbit actions on the original labelled points. -/
def realize (p : OrbitPresentation α) : Subgroup (Equiv.Perm α) :=
  p.action.map (labelledPermHom (orbitBlockLabel p.partition))

/-- The orbits of the realized subgroup recover precisely the given partition. -/
theorem orbitRel_realize (p : OrbitPresentation α) :
    MulAction.orbitRel p.realize α = p.partition := by
  ext x y
  rw [MulAction.orbitRel_apply, realize, mem_orbit_labelledBlock_iff _ _ p.transitive]
  change Quotient.mk p.partition y = Quotient.mk p.partition x ↔ p.partition.r x y
  rw [eq_comm, Quotient.eq]

/-- Presentations with different labelled partitions or different joint actions
give different subgroups of the symmetric group. -/
theorem realize_injective : Function.Injective (realize : OrbitPresentation α → _) := by
  rintro ⟨π, H, ht⟩ ⟨π', H', ht'⟩ he
  have hπ : π = π' := (orbitRel_realize ⟨π, H, ht⟩).symm.trans
    ((congrArg (fun K : Subgroup (Equiv.Perm α) => MulAction.orbitRel K α) he).trans
      (orbitRel_realize ⟨π', H', ht'⟩))
  subst π'
  obtain rfl : H = H' := Subgroup.map_injective (labelledPermHom_injective (orbitBlockLabel π)) he
  rfl

private def restrictToBlocks (π : Setoid α) (g : Equiv.Perm α)
    (h : ∀ x, Quotient.mk π (g x) = Quotient.mk π x) (i : Quotient π) :
    Equiv.Perm (OrbitBlock π i) :=
  g.subtypePerm fun x => by rw [h x]

private theorem labelledPermHom_restrictToBlocks (π : Setoid α) (g : Equiv.Perm α)
    (h : ∀ x, Quotient.mk π (g x) = Quotient.mk π x) :
    labelledPermHom (orbitBlockLabel π) (restrictToBlocks π g h) = g := by
  ext x
  rfl

private theorem orbit_class_fixed (K : Subgroup (Equiv.Perm α)) (g : K) (x : α) :
    Quotient.mk (MulAction.orbitRel K α) (g.1 x) = Quotient.mk (MulAction.orbitRel K α) x := by
  apply Quotient.sound
  exact ⟨g, rfl⟩

/-- Read the orbit partition and the joint action on its blocks from a subgroup. -/
def ofSubgroup (K : Subgroup (Equiv.Perm α)) : OrbitPresentation α where
  partition := MulAction.orbitRel K α
  action := K.comap (labelledPermHom (orbitBlockLabel (MulAction.orbitRel K α)))
  transitive := by
    intro i x y
    have hxy : MulAction.orbitRel K α y.1 x.1 :=
      Quotient.exact (y.2.trans x.2.symm)
    obtain ⟨g, hg⟩ := hxy
    let f := restrictToBlocks (MulAction.orbitRel K α) g.1 (orbit_class_fixed K g)
    have hf : labelledPermHom (orbitBlockLabel (MulAction.orbitRel K α)) f = g.1 :=
      labelledPermHom_restrictToBlocks _ _ _
    refine ⟨⟨f, ?_⟩, Subtype.ext hg⟩
    change labelledPermHom _ f ∈ K
    rw [hf]
    exact g.2

@[simp] theorem realize_ofSubgroup (K : Subgroup (Equiv.Perm α)) :
    (ofSubgroup K).realize = K := by
  ext g
  refine ⟨fun ⟨f, hf, hfg⟩ => hfg ▸ hf, fun hg => ?_⟩
  let h := orbit_class_fixed K ⟨g, hg⟩
  let f := restrictToBlocks (MulAction.orbitRel K α) g h
  have hf : labelledPermHom (orbitBlockLabel (MulAction.orbitRel K α)) f = g :=
    labelledPermHom_restrictToBlocks _ _ _
  refine ⟨f, ?_, hf⟩
  change labelledPermHom _ f ∈ K
  rwa [hf]

/-- Labelled orbit presentations parametrize all actual permutation subgroups.
Imposing conditions on the block actions therefore gives a family without overcount. -/
def equivSubgroup : OrbitPresentation α ≃ Subgroup (Equiv.Perm α) where
  toFun := realize
  invFun := ofSubgroup
  left_inv _ := realize_injective (realize_ofSubgroup _)
  right_inv := realize_ofSubgroup

end OrbitPresentation

/-- The permutation groups specified on the blocks of a labelled partition. -/
abbrev OrbitGroups {α : Type*} (π : Setoid α) :=
  (i : Quotient π) → Subgroup (Equiv.Perm (OrbitBlock π i))

/-- A full lift is specified by its labelled partition, the local permutation
groups, and a subgroup of the product of their specified quotients. -/
structure FullBlockLift (α : Type*) (B : (π : Setoid α) → OrbitGroups π → Quotient π → Type*)
    [∀ π P i, Group (B π P i)] where
  partition : Setoid α
  groups : OrbitGroups partition
  transitive : ∀ i (a b : OrbitBlock partition i), ∃ g : groups i, g.1 a = b
  subspace : Subgroup ((i : Quotient partition) → B partition groups i)
  full : ∀ i, Function.Surjective (fun u : subspace => u.1 i)

namespace FullBlockLift

variable {α : Type*} {B : (π : Setoid α) → OrbitGroups π → Quotient π → Type*}
    [∀ π P i, Group (B π P i)]
    (q : ∀ π (P : OrbitGroups π) i, P i →* B π P i)
    (hq : ∀ π P i, Function.Surjective (q π P i))

/-- Realize each valid lift on the original labelled set. -/
def realize (c : FullBlockLift α B) : Subgroup (Equiv.Perm α) :=
  realizeBlockLift c.groups (orbitBlockLabel c.partition) (q c.partition c.groups) c.subspace

include hq

/-- The orbits of the realized lift determine its labelled partition. -/
theorem orbitRel_realize (c : FullBlockLift α B) :
    MulAction.orbitRel (c.realize q) α = c.partition := by
  ext x y
  rw [MulAction.orbitRel_apply, realize, mem_orbit_realizeBlockLift_iff _ _ _ (hq _ _) _ c.full
    c.transitive]
  change Quotient.mk c.partition y = Quotient.mk c.partition x ↔ c.partition.r x y
  rw [eq_comm, Quotient.eq]

/-- A subgroup realized from a full lift determines the partition, local
groups and quotient subgroup even when all three vary. -/
theorem realize_injective : Function.Injective (realize (B := B) q) := by
  rintro ⟨π, P, ht, U, hf⟩ ⟨π', P', ht', U', hf'⟩ he
  have hπ : π = π' := (orbitRel_realize q hq ⟨π, P, ht, U, hf⟩).symm.trans
    ((congrArg (fun K : Subgroup (Equiv.Perm α) => MulAction.orbitRel K α) he).trans
      (orbitRel_realize q hq ⟨π', P', ht', U', hf'⟩))
  subst π'
  have hP : P = P' := by
    funext i
    have h := congrArg (fun K => blockProjection (orbitBlockLabel π) K i) he
    change blockProjection _ (realizeBlockLift _ _ _ _) _ =
      blockProjection _ (realizeBlockLift _ _ _ _) _ at h
    simpa only [blockProjection_realizeBlockLift _ _ _ (hq π P) _ i (hf i),
      blockProjection_realizeBlockLift _ _ _ (hq π P') _ i (hf' i)] using h
  subst P'
  obtain rfl : U = U' := realizeBlockLift_injective P (orbitBlockLabel π) (q π P) (hq π P) he
  rfl

end FullBlockLift

end Erdos1162

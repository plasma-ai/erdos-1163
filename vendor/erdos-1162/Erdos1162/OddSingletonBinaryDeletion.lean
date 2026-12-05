module

public import Erdos1162.EvenNativeFrontierPredicates

/-!
# Deletion of a unique fixed point from binary groups

`insertFixedSingleton` adds a common fixed point while preserving the actions on the retained
orbits. For a 2-group with a unique fixed point and a moving orbit outside the critical cover,
`delete_fixedSingleton_noncritical` gives a native noncritical binary predecessor, and
`card_singleton_noncriticalBinary_le` bounds the count at a fixed orbit cutoff by `b+1` times the
predecessor count in degree `b`. An odd zero-defect native marker profile with a singleton orbit
gives a 2-group with a unique fixed point.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1162

def fixedSingletonSupport {b : ℕ} (a : Fin (b+1)) : Fin 1 ↪ Fin (b+1) :=
  ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The complement chart used when the marked singleton is deleted. -/
noncomputable def fixedSingletonComplement {b : ℕ} (a : Fin (b+1)) : Fin b ↪ Fin (b+1) :=
  ⟨fun i => supportChart (fixedSingletonSupport a) (.inr i),
    fun _ _ h => Sum.inr.inj ((supportChart (fixedSingletonSupport a)).injective h)⟩

theorem fixedSingletonComplement_ne {b : ℕ} (a : Fin (b+1)) (j : Fin b) :
    fixedSingletonComplement a j ≠ a := by
  intro h
  have e : supportChart (fixedSingletonSupport a) (.inr j) =
      supportChart (fixedSingletonSupport a) (.inl 0) :=
    h.trans (supportChart_inl (fixedSingletonSupport a) 0).symm
  exact nomatch ((supportChart (fixedSingletonSupport a)).injective e)

theorem exists_fixedSingletonComplement {b : ℕ} (a x : Fin (b+1)) (hx : x ≠ a) :
    ∃ j, fixedSingletonComplement a j = x := by
  obtain ⟨i,hi⟩ := (supportChart (fixedSingletonSupport a)).surjective x
  rcases i with i | j
  · exact (hx (hi.symm.trans (supportChart_inl (fixedSingletonSupport a) i))).elim
  · exact ⟨j,hi⟩

/-- Insert a fixed singleton using the same chart as the original support action. -/
noncomputable def insertFixedSingleton {b : ℕ} (a : Fin (b+1)) : Perm (Fin b) →* Perm (Fin (b+1)) :=
  (supportAction (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1)))).comp
    ((MonoidHom.id (Perm (Fin b))).prod 1)

theorem insertFixedSingleton_injective {b : ℕ} (a : Fin (b+1)) :
    Function.Injective (insertFixedSingleton a) := by
  intro g h e
  have hip := supportAction_injective (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1)))
  exact congrArg Prod.fst (hip e)

theorem insertFixedSingleton_apply_complement {b : ℕ} (a : Fin (b+1)) (g : Perm (Fin b)) (i : Fin b) :
    insertFixedSingleton a g (fixedSingletonComplement a i) = fixedSingletonComplement a (g i) :=
  supportAction_apply_exterior (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1))) (g,1) i

/-- Restrict every permutation to the complement of the marked fixed point. -/
theorem map_comap_insertFixedSingleton_eq {b : ℕ} (a : Fin (b+1))
    (H : Subgroup (Perm (Fin (b+1)))) (ha : ∀ g : H, g.val a = a) :
    (H.comap (insertFixedSingleton a)).map (insertFixedSingleton a) = H := by
  apply Subgroup.map_comap_eq_self
  intro g hg
  obtain ⟨k,hk⟩ := exists_supportAction (fixedSingletonSupport a) (⊥ : Subgroup (Perm (Fin 1)))
    g 1 (by intro i; exact ha ⟨g,hg⟩)
  exact ⟨k,hk⟩

/-- Every marked local action on the complement is the same action before insertion. -/
theorem inducesLocalAction_insertFixedSingleton_iff {b w : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (u : Fin w ↪ Fin b) (L : Subgroup (Perm (Fin w))) :
    InducesLocalAction (J.map (insertFixedSingleton a)) (u.trans (fixedSingletonComplement a)) L ↔
      InducesLocalAction J u L := by
  let f := insertFixedSingleton a
  let e := fixedSingletonComplement a
  constructor
  · intro h
    constructor
    · intro g hg
      obtain ⟨l,hl⟩ := h.1 (f g) (Subgroup.mem_map_of_mem f hg)
      refine ⟨l,fun i => e.injective ?_⟩
      change ∀ i, f g (e (u i)) = e (u (l.val i)) at hl
      exact (insertFixedSingleton_apply_complement a g (u i)).symm.trans (hl i)
    · intro l
      obtain ⟨g,⟨j,hj,rfl⟩,hg⟩ := h.2 l
      refine ⟨j,hj,fun i => e.injective ?_⟩
      change ∀ i, f j (e (u i)) = e (u (l.val i)) at hg
      exact (insertFixedSingleton_apply_complement a j (u i)).symm.trans (hg i)
  · intro h
    constructor
    · rintro g ⟨j,hj,rfl⟩
      obtain ⟨l,hl⟩ := h.1 j hj
      refine ⟨l,fun i => ?_⟩
      exact (insertFixedSingleton_apply_complement a j (u i)).trans (congrArg e (hl i))
    · intro l
      obtain ⟨j,hj,hl⟩ := h.2 l
      exact ⟨f j, Subgroup.mem_map_of_mem f hj, fun i =>
        (insertFixedSingleton_apply_complement a j (u i)).trans (congrArg e (hl i))⟩

/-- The original and retained orbit contain the same points in the complement chart. -/
noncomputable def fixedSingletonOrbitEquiv {b : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (x : Fin b) :
    orbit J x ≃ orbit (J.map (insertFixedSingleton a)) (fixedSingletonComplement a x) := by
  let f := insertFixedSingleton a
  let e := fixedSingletonComplement a
  let lift (y : orbit J x) : orbit (J.map f) (e x) := ⟨e y.val, by
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
    refine mem_orbit_iff.mpr ⟨f.subgroupMap J g, ?_⟩
    change f g.val (e x) = e y.val
    exact (insertFixedSingleton_apply_complement a g.val x).trans (congrArg e hg)⟩
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro y z h
    exact Subtype.ext (e.injective (congrArg (fun p : orbit (J.map f) (e x) => p.val) h))
  · intro y
    obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
    obtain ⟨j,rfl⟩ := f.subgroupMap_surjective J g
    refine ⟨⟨j.val x, mem_orbit_iff.mpr ⟨j,rfl⟩⟩, Subtype.ext ?_⟩
    change e (j.val x) = y.val
    exact (insertFixedSingleton_apply_complement a j.val x).symm.trans hg

/-- Deleting the singleton preserves the complete action group on each retained orbit. -/
theorem map_fixedSingletonOrbitFactor {b : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (x : Fin b) :
    (transitiveConstituent J (Quotient.mk'' x)).map
        (fixedSingletonOrbitEquiv a J x).permCongrHom.toMonoidHom =
      transitiveConstituent (J.map (insertFixedSingleton a))
        (Quotient.mk'' (fixedSingletonComplement a x)) := by
  let f := insertFixedSingleton a
  let e := fixedSingletonOrbitEquiv a J x
  let K := J.map f
  let p := MulAction.toPermHom J (orbit J x)
  let q := MulAction.toPermHom K (orbit K (fixedSingletonComplement a x))
  have he (j : J) : e.permCongrHom (p j) = q (f.subgroupMap J j) := by
    apply Equiv.ext
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e ((p j) (e.symm (e z))) = (q (f.subgroupMap J j)) (e z)
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    change fixedSingletonComplement a (j.val z.val) = f j.val (fixedSingletonComplement a z.val)
    exact (insertFixedSingleton_apply_complement a j.val z.val).symm
  change p.range.map e.permCongrHom.toMonoidHom = q.range
  ext g
  constructor
  · rintro ⟨p₀,⟨j,rfl⟩,rfl⟩
    exact ⟨f.subgroupMap J j,(he j).symm⟩
  · rintro ⟨k,rfl⟩
    obtain ⟨j,rfl⟩ := f.subgroupMap_surjective J k
    exact ⟨p j,⟨j,rfl⟩,he j⟩

theorem orbitCutoff_delete_fixedSingleton {b T : ℕ} (a : Fin (b+1))
    (J : Subgroup (Perm (Fin b))) (h : HasOrbitCutoff T (J.map (insertFixedSingleton a))) :
    HasOrbitCutoff T J := by
  intro x
  rw [Nat.card_congr (fixedSingletonOrbitEquiv a J x)]
  exact h (fixedSingletonComplement a x)

/-- A moving point is outside the critical cover when no critical chart contains it. -/
def HasNoncriticalMovingOrbitOutside {b : ℕ} (a : Fin (b+1)) (H : Subgroup (Perm (Fin (b+1)))) : Prop :=
  ∃ x : Fin (b+1), x ≠ a ∧ ¬ ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin (b+1)),
    i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

/-- A unique fixed point and an uncovered moving orbit give an actual
fixed-point-free noncritical binary subgroup on the complement. -/
theorem delete_fixedSingleton_noncritical {b : ℕ} (H : Subgroup (Perm (Fin (b+1))))
    (a : Fin (b+1)) (hbinary : IsPGroup 2 H) (ha : ∀ g : H, g.val a = a)
    (hunique : ∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x)
    (hbad : HasNoncriticalMovingOrbitOutside a H) :
    ∃ J : Subgroup (Perm (Fin b)), IsNativeNoncriticalBinary J ∧ J.map (insertFixedSingleton a) = H := by
  let J := H.comap (insertFixedSingleton a)
  have hJ : J.map (insertFixedSingleton a) = H := map_comap_insertFixedSingleton_eq a H ha
  refine ⟨J, ?_, hJ⟩
  rw [← hJ] at hbinary hunique hbad
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hbinary.of_injective ((insertFixedSingleton a).subgroupMap J)
      ((insertFixedSingleton a).subgroupMap_injective J (insertFixedSingleton_injective a))
  · intro j
    obtain ⟨g,hg⟩ := hunique (fixedSingletonComplement a j) (fixedSingletonComplement_ne a j)
    obtain ⟨k,rfl⟩ := (insertFixedSingleton a).subgroupMap_surjective J g
    exact ⟨k, fun he => hg ((insertFixedSingleton_apply_complement a k.val j).trans
      (congrArg (fixedSingletonComplement a) he))⟩
  · intro hcover
    obtain ⟨x,hx,hnot⟩ := hbad
    obtain ⟨j,rfl⟩ := exists_fixedSingletonComplement a x hx
    obtain ⟨i,u,hi,⟨z,hz⟩,hu⟩ := hcover j
    exact hnot ⟨i,u.trans (fixedSingletonComplement a),hi,
      ⟨z,congrArg (fixedSingletonComplement a) hz⟩,
      (inducesLocalAction_insertFixedSingleton_iff a J u _).mpr hu⟩

/-- A subgroup obtained by inserting one singleton into a specified predecessor family. -/
def HasFixedSingletonPredecessor {b : ℕ} (P : Subgroup (Perm (Fin b)) → Prop)
    (H : Subgroup (Perm (Fin (b+1)))) : Prop :=
  ∃ a : Fin (b+1), ∃ J : Subgroup (Perm (Fin b)), P J ∧ J.map (insertFixedSingleton a) = H

/-- Only the position of the discarded singleton needs to be marked. -/
theorem card_hasFixedSingletonPredecessor_le (b : ℕ) (P : Subgroup (Perm (Fin b)) → Prop) :
    Nat.card {H // HasFixedSingletonPredecessor P H} ≤ (b+1) * Nat.card {J // P J} := by
  classical
  let A := {H // HasFixedSingletonPredecessor P H}
  let Code := Fin (b+1) × {J // P J}
  let decode (z : Code) := z.2.val.map (insertFixedSingleton z.1)
  have cover (H : A) : ∃ z : Code, decode z = H.val := by
    obtain ⟨a,J,hJ,he⟩ := H.property
    exact ⟨(a,⟨J,hJ⟩),he⟩
  have hinj : Function.Injective (fun H : A => (cover H).choose) := by
    intro H K h
    exact Subtype.ext ((cover H).choose_spec.symm.trans ((congrArg decode h).trans (cover K).choose_spec))
  simpa only [A,Code,Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

/-- Restricting to a strict orbit cutoff retains the same single-label count. -/
theorem card_singleton_noncriticalBinary_le (b T : ℕ) :
    Nat.card {H : Subgroup (Perm (Fin (b+1))) // HasOrbitCutoff T H ∧ IsPGroup 2 H ∧
      ∃ a : Fin (b+1), (∀ g : H, g.val a = a) ∧
        (∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x) ∧ HasNoncriticalMovingOrbitOutside a H} ≤
      (b+1) * Nat.card {J : Subgroup (Perm (Fin b)) // IsNativeNoncriticalBinary J ∧ HasOrbitCutoff T J} := by
  let P (J : Subgroup (Perm (Fin b))) := IsNativeNoncriticalBinary J ∧ HasOrbitCutoff T J
  let A := {H : Subgroup (Perm (Fin (b+1))) // HasOrbitCutoff T H ∧ IsPGroup 2 H ∧
      ∃ a : Fin (b+1), (∀ g : H, g.val a = a) ∧
        (∀ x : Fin (b+1), x ≠ a → ∃ g : H, g.val x ≠ x) ∧ HasNoncriticalMovingOrbitOutside a H}
  let f (H : A) : {H // HasFixedSingletonPredecessor P H} := ⟨H.val, by
    obtain ⟨hcut,hbin,a,ha,hu,hbad⟩ := H.property
    obtain ⟨J,hJ,he⟩ := delete_fixedSingleton_noncritical H.val a hbin ha hu hbad
    exact ⟨a,J,⟨hJ,orbitCutoff_delete_fixedSingleton a J (he.symm ▸ hcut)⟩,he⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg
    (fun H : {H // HasFixedSingletonPredecessor P H} => H.val) h)
  exact (Nat.card_le_card_of_injective f hf).trans (card_hasFixedSingletonPredecessor_le b P)

/-- A single actual singleton orbit gives a unique point fixed by the subgroup. -/
theorem exists_uniqueFixedPoint_of_actualOrbitCount_one {n : ℕ} (H : Subgroup (Perm (Fin n)))
    (hcount : actualOrbitCount H 1 = 1) :
    ∃ a : Fin n, (∀ g : H, g.val a = a) ∧ (∀ x : Fin n, x ≠ a → ∃ g : H, g.val x ≠ x) := by
  classical
  let A := {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 1}
  have hone : Nat.card A = 1 := hcount
  have hA := Nat.card_eq_one_iff_unique.mp hone
  let : Subsingleton A := hA.1
  obtain ⟨o⟩ := hA.2
  let a := o.val.out
  have horbit : o.val.orbit = orbit H a := orbitRel.Quotient.orbit_eq_orbit_out o.val Quotient.out_eq'
  have hord : Fintype.card (orbit H a) = 1 := by
    rw [← Nat.card_eq_fintype_card, ← horbit]
    exact o.property
  have ha : ∀ g : H, g.val a = a := mem_fixedPoints.mp (mem_fixedPoints_iff_card_orbit_eq_one.mpr hord)
  refine ⟨a,ha,?_⟩
  intro x hx
  by_contra! hfix
  have hcard : Nat.card (orbit H x) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact mem_fixedPoints_iff_card_orbit_eq_one.mp (mem_fixedPoints.mpr hfix)
  let o' : A := ⟨Quotient.mk'' x,hcard⟩
  have he : (Quotient.mk'' x : orbitRel.Quotient H (Fin n)) = o.val :=
    congrArg Subtype.val (Subsingleton.elim o' o)
  have hxorb : x ∈ orbit H a := by
    rw [← horbit]
    exact orbitRel.Quotient.mem_orbit.mpr he
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp hxorb
  exact hx (hg.symm.trans (ha g))

/-- An odd zero-defect marker profile with a singleton is binary and has exactly one fixed point. -/
theorem FitsNativeMarkerProfile.binary_uniqueFixedPoint_of_odd_zero_defect {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (hfit : FitsNativeMarkerProfile H) (hodd : Odd n)
    (hzero : ¬ HasNativePositiveMarkerDefect H) (hsingleton : 0 < actualOrbitCount H 1) :
    IsPGroup 2 H ∧ ∃ a : Fin n, (∀ g : H, g.val a = a) ∧
      (∀ x : Fin n, x ≠ a → ∃ g : H, g.val x ≠ x) := by
  have hsmall : ¬ 1 ≤ (actualOrbitCount H 3 + actualOrbitCount H 1 - n % 2) / 2 :=
    fun hp => hzero ⟨hfit,hp⟩
  have hparity := hfit.orbitCount_modEq
  change n % 2 = (actualOrbitCount H 3 + actualOrbitCount H 1) % 2 at hparity
  have hn : n % 2 = 1 := by obtain ⟨r,hr⟩ := hodd; omega
  have h1 : actualOrbitCount H 1 = 1 := by omega
  have h3 : actualOrbitCount H 3 = 0 := by omega
  refine ⟨(hasBinaryOrbitFactors_iff_isPGroup H).mp ?_,exists_uniqueFixedPoint_of_actualOrbitCount_one H h1⟩
  intro o
  rcases hfit o with hb | hm
  · exact hb
  · let : Nonempty {o : orbitRel.Quotient H (Fin n) // Nat.card o.orbit = 3} := ⟨⟨o,hm.1⟩⟩
    have hp : 0 < actualOrbitCount H 3 := Nat.card_pos
    omega

end Erdos1162

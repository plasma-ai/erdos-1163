module

public import Erdos1162.EvenNativeFrontierPredicates
public import Erdos1162.MarkedComparator
import all Erdos1162.EvenNativeFrontierPredicates

/-!
# Orbit geometry of odd zero-defect binary errors

Defines `HasEvenCriticalOrbitAt`, the odd critical orbit cover `HasOddCriticalOrbitCover` (also
allowing the singleton and the full symmetric triple), and `IsNativeOddZeroDefectBinaryError W`:
subgroups below the cutoff fitting the native marker profile with zero defect but outside that
cover. Local restrictions preserve orbits and critical actions
(`InducesLocalAction.actualOrbitEquiv`, `InducesLocalAction.evenCriticalOrbitAt_iff`), and for a
subgroup fitting the native marker profile, `exists_uncovered_binary_movingPoint` witnesses a
failure of the cover by a moving orbit of size other than three outside every even critical action.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162

/-- A point belongs to one of the four full even critical actions. -/
def HasEvenCriticalOrbitAt {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n) : Prop :=
  ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
    i.val < 4 ∧ x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

/-- The odd critical orbit cover allows the singleton and the full symmetric triple. -/
def HasOddCriticalOrbitCover {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∀ x : Fin n, ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
    x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group

/-- An odd zero-defect error outside the complete critical orbit profile. -/
def IsNativeOddZeroDefectBinaryError (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasOrbitCutoff W H ∧ FitsNativeMarkerProfile H ∧ ¬ HasNativePositiveMarkerDefect H ∧
    ¬ HasOddCriticalOrbitCover H

/-- A marked full restriction induces the original orbit on the complement chart. -/
noncomputable def InducesLocalAction.actualOrbitEquiv {n b : ℕ}
    {H : Subgroup (Perm (Fin n))} {J : Subgroup (Perm (Fin b))}
    {u : Fin b ↪ Fin n} (h : InducesLocalAction H u J) (x : Fin b) :
    orbit J x ≃ orbit H (u x) := by
  let f (y : orbit J x) : orbit H (u x) := ⟨u y.val, by
    obtain ⟨a,ha⟩ := mem_orbit_iff.mp y.property
    obtain ⟨g,hg,he⟩ := h.2 a
    exact mem_orbit_iff.mpr ⟨⟨g,hg⟩, (he x).trans (congrArg u ha)⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ e => Subtype.ext (u.injective (congrArg Subtype.val e)),?_⟩
  intro y
  obtain ⟨g,hg⟩ := mem_orbit_iff.mp y.property
  obtain ⟨a,ha⟩ := h.1 g.val g.property
  exact ⟨⟨a.val x,mem_orbit_iff.mpr ⟨a,rfl⟩⟩,Subtype.ext ((ha x).symm.trans hg)⟩

private theorem InducesLocalAction.pullback_marked_action {n b v : ℕ}
    {H : Subgroup (Perm (Fin n))} {J : Subgroup (Perm (Fin b))}
    {L : Subgroup (Perm (Fin v))} {u : Fin b ↪ Fin n} {a : Fin v ↪ Fin n}
    (hext : InducesLocalAction H u J) (hmark : InducesLocalAction H a L)
    (hv : ∃ z : Fin v, a z ∈ Set.range u)
    (htrans : ∀ x y : Fin v, ∃ g : L, g.val x = y) :
    ∃ j : Fin v ↪ Fin b, (∀ y, u (j y) = a y) ∧ InducesLocalAction J j L := by
  classical
  obtain ⟨z,j,hj⟩ := hv
  have hex (y : Fin v) : ∃ k : Fin b, u k = a y := by
    obtain ⟨g,hg⟩ := htrans z y
    obtain ⟨p,hp,hpg⟩ := hmark.2 g
    obtain ⟨q,hq⟩ := hext.1 p hp
    refine ⟨q.val j,?_⟩
    rw [← hq j,hj,hpg z,hg]
  choose k hk using hex
  let e : Fin v ↪ Fin b := ⟨k,fun x y h => a.injective ((hk x).symm.trans ((congrArg u h).trans (hk y)))⟩
  refine ⟨e,hk,?_⟩
  constructor
  · intro q hq
    obtain ⟨p,hp,hextp⟩ := hext.2 ⟨q,hq⟩
    obtain ⟨g,hpg⟩ := hmark.1 p hp
    refine ⟨g,fun y => u.injective ?_⟩
    change u (q (k y)) = u (k (g.val y))
    rw [← hextp (k y),hk y,hpg y,hk]
  · intro g
    obtain ⟨p,hp,hpg⟩ := hmark.2 g
    obtain ⟨q,hq⟩ := hext.1 p hp
    refine ⟨q.val,q.property,fun y => u.injective ?_⟩
    change u (q.val (k y)) = u (k (g.val y))
    rw [← hq (k y),hk y,hpg y,hk]

/-- A critical action at a retained point is exactly a critical action at
that point in the exterior restriction image. -/
theorem InducesLocalAction.evenCriticalOrbitAt_iff {n b : ℕ}
    {H : Subgroup (Perm (Fin n))} {J : Subgroup (Perm (Fin b))}
    {u : Fin b ↪ Fin n} (hext : InducesLocalAction H u J) (x : Fin b) :
    HasEvenCriticalOrbitAt H (u x) ↔ HasEvenCriticalOrbitAt J x := by
  constructor
  · rintro ⟨i,a,hi,⟨y,hy⟩,hmark⟩
    obtain ⟨j,hj,h⟩ := hext.pullback_marked_action hmark ⟨y,⟨x,hy.symm⟩⟩
      (profileBlock i).transitive
    exact ⟨i,j,hi,⟨y,u.injective ((hj y).trans hy)⟩,h⟩
  · rintro ⟨i,j,hi,⟨y,hy⟩,hmark⟩
    exact ⟨i,j.trans u,hi,⟨y,congrArg u hy⟩,hext.trans_support hmark⟩

/-- Take the original support of an orbit on which the restriction is the
entire symmetric group. -/
theorem exists_marked_full_orbit {n v : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hcard : Nat.card (orbit H x) = v)
    (hfull : (MulAction.toPermHom H (orbit H x)).range = ⊤) :
    ∃ u : Fin v ↪ Fin n, Set.range u = orbit H x ∧ InducesLocalAction H u (symmetricBlock v) := by
  let e : Fin v ≃ orbit H x := (Finite.equivFinOfCardEq hcard).symm
  let u := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ orbit H x))
  have hrange : Set.range u = orbit H x := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (e z).property
    · intro hy
      obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  have he (g : H) (y : Fin v) :
      g.val (u y) = u (e.symm.permCongrHom (MulAction.toPermHom H (orbit H x) g) y) := by
    change (g • e y).val = (e (e.symm (g • e y))).val
    rw [e.apply_symm_apply]
  refine ⟨u,hrange,?_⟩
  constructor
  · intro g hg
    exact ⟨⟨e.symm.permCongrHom (MulAction.toPermHom H (orbit H x) ⟨g,hg⟩),trivial⟩,
      he ⟨g,hg⟩⟩
  · intro a
    let p := e.permCongrHom a.val
    have hp : p ∈ (MulAction.toPermHom H (orbit H x)).range := by
      rw [hfull]
      trivial
    obtain ⟨g,hg⟩ := hp
    refine ⟨g.val,g.property,fun y => ?_⟩
    have heq := he g y
    rw [hg] at heq
    change g.val (u y) = u (e.permCongrHom.symm (e.permCongrHom a.val) y) at heq
    simpa only [MulEquiv.symm_apply_apply] using heq

/-- A three-point orbit of a marker profile necessarily has the full
symmetric restriction. -/
theorem FitsNativeMarkerProfile.full_three_orbit {n : ℕ}
    {H : Subgroup (Perm (Fin n))} (h : FitsNativeMarkerProfile H)
    (x : Fin n) (hx : Nat.card (orbit H x) = 3) :
    (MulAction.toPermHom H (orbit H x)).range = ⊤ := by
  let o : orbitRel.Quotient H (Fin n) := Quotient.mk'' x
  rcases h o with hbin | hfull
  · obtain ⟨k,hk⟩ := orbit_card_pow_two_of_binary o hbin
    change Nat.card (orbit H x) = 2^k at hk
    rw [hx] at hk
    cases k with
    | zero => simp at hk
    | succ k => rw [pow_succ] at hk; omega
  · exact hfull.2

private theorem oddCriticalChart_of_card_one {n : ℕ} (H : Subgroup (Perm (Fin n))) (x : Fin n)
    (hx : Nat.card (orbit H x) = 1) :
    ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
      x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group := by
  let e : orbit H x ≃ Fin 1 := Finite.equivFinOfCardEq hx
  let : Subsingleton (orbit H x) := e.injective.subsingleton
  have hfull : (MulAction.toPermHom H (orbit H x)).range = ⊤ := by
    exact top_unique fun _ _ => ⟨1,Subsingleton.elim _ _⟩
  obtain ⟨u,hrange,hu⟩ := exists_marked_full_orbit H x hx hfull
  exact ⟨5,u,hrange.symm ▸ mem_orbit_self x,hu⟩

private theorem oddCriticalChart_of_card_three {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : FitsNativeMarkerProfile H) (x : Fin n) (hx : Nat.card (orbit H x) = 3) :
    ∃ (i : Fin 6) (u : Fin (profileOrbitDegree i) ↪ Fin n),
      x ∈ Set.range u ∧ InducesLocalAction H u (profileBlock i).group := by
  obtain ⟨u,hrange,hu⟩ := exists_marked_full_orbit H x hx (h.full_three_orbit x hx)
  exact ⟨4,u,hrange.symm ▸ mem_orbit_self x,hu⟩

/-- Failure of the full odd critical orbit cover is witnessed by one of
the retained moving binary orbits. -/
theorem exists_uncovered_binary_movingPoint {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (hfit : FitsNativeMarkerProfile H) (hcrit : ¬ HasOddCriticalOrbitCover H) :
    ∃ x, 1 < Nat.card (orbit H x) ∧ Nat.card (orbit H x) ≠ 3 ∧ ¬ HasEvenCriticalOrbitAt H x := by
  classical
  unfold HasOddCriticalOrbitCover at hcrit
  obtain ⟨x,hx⟩ := not_forall.mp hcrit
  let : Nonempty (orbit H x) := ⟨⟨x,mem_orbit_self x⟩⟩
  have hp : 0 < Nat.card (orbit H x) := Nat.card_pos
  have h1 : Nat.card (orbit H x) ≠ 1 := fun h => hx (oddCriticalChart_of_card_one H x h)
  have h3 : Nat.card (orbit H x) ≠ 3 := fun h => hx (oddCriticalChart_of_card_three hfit x h)
  exact ⟨x,by omega,h3,fun he => hx (by
    obtain ⟨i,u,_,hxu,hu⟩ := he
    exact ⟨i,u,hxu,hu⟩)⟩

end Erdos1162

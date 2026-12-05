module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.InformationTheory.Hamming

/-!
# Colours of ordered pairs under a group action

Defines the colour `color G x y` of an ordered pair as its orbit under the diagonal action, with
`color_eq_iff`, invariance under `G` and, for a transitive action, the diagonal colour
characterizing equal pairs. `invariant_symmetric_connected` shows that under a primitive action
every invariant symmetric relation with an edge between distinct points connects all points.
-/

@[expose] public section

set_option autoImplicit false

open MulAction
open scoped Pointwise

namespace Erdos1162.BabaiOrbitals

variable {G X : Type*} [Group G] [MulAction G X]

/-- The color of an ordered pair is its orbit under the diagonal action. -/
abbrev Color (G X : Type*) [Group G] [MulAction G X] :=
  MulAction.orbitRel.Quotient G (X × X)

def color (G : Type*) [Group G] [MulAction G X] (x y : X) : Color G X :=
  Quotient.mk'' (x,y)

theorem color_eq_iff {x y u v : X} :
    color G x y = color G u v ↔ ∃ g : G, g • x = u ∧ g • y = v := by
  rw [eq_comm]
  unfold color
  rw [Quotient.eq'']
  change (∃ g : G, g • (x,y) = (u,v)) ↔ _
  simp only [Prod.smul_mk, Prod.mk.injEq]

@[simp] theorem color_smul (g : G) (x y : X) :
    color G (g • x) (g • y) = color G x y :=
  (color_eq_iff (G := G)).mpr ⟨g⁻¹, inv_smul_smul .., inv_smul_smul ..⟩

theorem color_eq_diag_iff [IsPretransitive G X] (a x y : X) :
    color G x y = color G a a ↔ x = y := by
  constructor
  · rintro h
    obtain ⟨g,hx,hy⟩ := (color_eq_iff (G := G)).mp h
    exact (MulAction.injective g) (hx.trans hy.symm)
  · rintro rfl
    obtain ⟨g,hg⟩ := exists_smul_eq G x a
    exact (color_eq_iff (G := G)).mpr ⟨g,hg,hg⟩

theorem card_subtype_smul (g : G) {P Q : X → Prop} (h : ∀ x, P (g • x) ↔ Q x) :
    Nat.card {x // P x} = Nat.card {x // Q x} :=
  (Nat.card_congr ((MulAction.toPerm g).subtypeEquiv (fun x => (h x).symm))).symm

private theorem smul_reach {R : X → X → Prop}
    (hR : ∀ (g : G) x y, R (g • x) (g • y) ↔ R x y)
    (g : G) {x y : X} :
    Relation.ReflTransGen R (g • x) (g • y) ↔ Relation.ReflTransGen R x y := by
  constructor
  · intro h
    have hi := h.lift (fun t => g⁻¹ • t) (fun u v hv => (hR g⁻¹ u v).2 hv)
    simpa only [Function.onFun,inv_smul_smul] using hi
  · intro h
    exact h.lift (fun t => g • t) (fun u v hv => (hR g u v).2 hv)

/-- Every nonempty invariant undirected graph in a primitive action is connected
provided it has an edge joining distinct vertices. -/
theorem invariant_symmetric_connected [IsPreprimitive G X] {R : X → X → Prop}
    (hsymm : Std.Symm R)
    (hR : ∀ (g : G) x y, R (g • x) (g • y) ↔ R x y)
    {a b : X} (hab : R a b) (hne : a ≠ b) (x y : X) :
    Relation.ReflTransGen R x y := by
  let : Std.Symm R := hsymm
  let B : Set X := {z | Relation.ReflTransGen R a z}
  have translate (g : G) :
      g • B = {z | Relation.ReflTransGen R (g • a) z} := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hz
      exact (smul_reach hR g).2 hu
    · intro hz
      refine Set.mem_smul_set.mpr ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
      apply (smul_reach hR g).1
      change Relation.ReflTransGen R (g • a) z at hz
      simpa only [smul_inv_smul] using hz
  have hB : IsBlock G B := by
    rw [isBlock_iff_smul_eq_smul_of_nonempty]
    intro g k h
    rw [translate g,translate k] at h ⊢
    obtain ⟨z,hgz,hkz⟩ := h
    have hgk := hgz.trans (symm hkz)
    ext t
    exact ⟨fun ht => (symm hgk).trans ht, hgk.trans⟩
  rcases hB.subsingleton_or_eq_univ with h | h
  · exact False.elim (hne (h (Relation.ReflTransGen.refl) (Relation.ReflTransGen.single hab)))
  · have hx : Relation.ReflTransGen R a x := by change x ∈ B; rw [h]; trivial
    have hy : Relation.ReflTransGen R a y := by change y ∈ B; rw [h]; trivial
    exact (symm hx).trans hy

end Erdos1162.BabaiOrbitals

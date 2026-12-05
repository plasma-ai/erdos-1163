module

public import Erdos1162.BabaiOrbitals
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Orbital graphs of permutation groups

For distinct points `a,b`, `orbitalGraph G a b` joins pairs in the orbital of `(a,b)` or its
transpose, and `G` acts transitively on edges by graph automorphisms. Under a primitive action the
graph is connected, and its complement is connected if the complement has an edge. Each orbital is
symmetric or disjoint from its transpose, transitivity gives equal in- and outdegrees for each
colour, and pairs of the same colour have equal row disparity.
-/

@[expose] public section

set_option autoImplicit false

open MulAction

namespace Erdos1162.BabaiOrbitals

variable {G X : Type*} [Group G] [MulAction G X]

abbrev orbital (G : Type*) [Group G] [MulAction G X] (a b : X) : X → X → Prop :=
  fun x y => color G x y = color G a b

/-- The undirected graph formed by one orbital and its transpose. -/
def orbitalGraph (G : Type*) [Group G] [MulAction G X] (a b : X) (hab : a ≠ b) :
    SimpleGraph X where
  Adj x y := orbital G a b x y ∨ orbital G a b y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    have h' := h.elim id id
    obtain ⟨g,hga,hgb⟩ := (color_eq_iff (G := G)).mp h'.symm
    exact hab ((MulAction.injective g) (hga.trans hgb.symm))⟩

theorem orbital_reverse_iff {a b x y : X} :
    orbital G a b y x ↔ orbital G b a x y := by
  rw [orbital,orbital,color_eq_iff,color_eq_iff]
  exact exists_congr fun _ => and_comm

theorem orbital_symmetric_or_disjoint (a b : X) :
    Std.Symm (orbital G a b) ∨ ∀ x y, orbital G a b x y → ¬ orbital G a b y x := by
  by_cases h : color G a b = color G b a
  · exact Or.inl ⟨fun _ _ hx => orbital_reverse_iff.mpr (hx.trans h)⟩
  · exact Or.inr fun _ _ hx hy => h (hx.symm.trans (orbital_reverse_iff.mp hy))

theorem orbitalGraph_adj_iff {a b : X} (hab : a ≠ b) (x y : X) :
    (orbitalGraph G a b hab).Adj x y ↔ orbital G a b x y ∨ orbital G a b y x := Iff.rfl

@[simp] theorem orbitalGraph_adj_smul {a b : X} (hab : a ≠ b) (g : G) (x y : X) :
    (orbitalGraph G a b hab).Adj (g • x) (g • y) ↔ (orbitalGraph G a b hab).Adj x y := by
  simp only [orbitalGraph_adj_iff,orbital,color_smul]

def orbitalGraphIso {a b : X} (hab : a ≠ b) (g : G) :
    orbitalGraph G a b hab ≃g orbitalGraph G a b hab where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := orbitalGraph_adj_smul hab g _ _

@[simp] theorem orbitalGraphIso_apply {a b : X} (hab : a ≠ b) (g : G) (x : X) :
    orbitalGraphIso hab g x = g • x := rfl

theorem orbitalGraph_move_edges {a b : X} (hab : a ≠ b) {x y u v : X}
    (hxy : (orbitalGraph G a b hab).Adj x y) (huv : (orbitalGraph G a b hab).Adj u v) :
    ∃ e : orbitalGraph G a b hab ≃g orbitalGraph G a b hab,
      (e x = u ∧ e y = v) ∨ (e x = v ∧ e y = u) := by
  suffices h : ∀ p q, (orbitalGraph G a b hab).Adj p q →
      ∃ g : G, (g • a = p ∧ g • b = q) ∨ (g • a = q ∧ g • b = p) by
    obtain ⟨g,hg⟩ := h x y hxy
    obtain ⟨k,hk⟩ := h u v huv
    refine ⟨orbitalGraphIso hab (k*g⁻¹),?_⟩
    rcases hg with ⟨hg₁,hg₂⟩ | ⟨hg₁,hg₂⟩ <;>
      rcases hk with ⟨hk₁,hk₂⟩ | ⟨hk₁,hk₂⟩ <;>
      simp only [orbitalGraphIso_apply,mul_smul,← hg₁,← hg₂,inv_smul_smul,hk₁,hk₂,
        true_and, true_or, or_true]
  intro p q hpq
  rcases hpq with h | h
  · obtain ⟨g,hg⟩ := (color_eq_iff (G := G)).mp h.symm
    exact ⟨g,Or.inl hg⟩
  · obtain ⟨g,hg⟩ := (color_eq_iff (G := G)).mp h.symm
    exact ⟨g,Or.inr hg⟩

theorem orbitalGraph_connected [IsPreprimitive G X] {a b : X} (hab : a ≠ b) :
    (orbitalGraph G a b hab).Connected := by
  let : Nonempty X := ⟨a⟩
  refine ⟨fun x y => (SimpleGraph.reachable_iff_reflTransGen _ _).mpr ?_⟩
  exact invariant_symmetric_connected (orbitalGraph G a b hab).symm
    (orbitalGraph_adj_smul hab) (Or.inl rfl) hab x y

theorem orbitalGraph_compl_connected [IsPreprimitive G X] {a b : X} (hab : a ≠ b)
    {x y : X} (hxy : (orbitalGraph G a b hab)ᶜ.Adj x y) :
    (orbitalGraph G a b hab)ᶜ.Connected := by
  let : Nonempty X := ⟨a⟩
  refine ⟨fun u v => (SimpleGraph.reachable_iff_reflTransGen _ _).mpr ?_⟩
  refine invariant_symmetric_connected (G := G) ((orbitalGraph G a b hab)ᶜ).symm ?_ hxy hxy.ne u v
  intro g u v
  simp only [SimpleGraph.compl_adj, orbitalGraph_adj_smul, (MulAction.injective g).ne_iff]

theorem outdegree_eq [IsPretransitive G X] (c : Color G X) (a b : X) :
    Nat.card {y : X // color G a y = c} = Nat.card {y : X // color G b y = c} := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G a b
  exact (card_subtype_smul g (fun y => by rw [color_smul])).symm

theorem indegree_eq [IsPretransitive G X] (c : Color G X) (a b : X) :
    Nat.card {x : X // color G x a = c} = Nat.card {x : X // color G x b = c} := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G a b
  exact (card_subtype_smul g (fun x => by rw [color_smul])).symm

theorem indegree_eq_outdegree [Finite X] [IsPretransitive G X] (c : Color G X) (a : X) :
    Nat.card {x : X // color G x a = c} = Nat.card {y : X // color G a y = c} := by
  classical
  let A := {p : X × X // color G p.1 p.2 = c}
  let L := {y : X // color G a y = c}
  let R := {x : X // color G x a = c}
  let l : A ≃ Σ x : X, {y : X // color G x y = c} :=
    { toFun := fun p => ⟨p.1.1,p.1.2,p.2⟩
      invFun := fun p => ⟨(p.1,p.2.1),p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let r : A ≃ Σ y : X, {x : X // color G x y = c} :=
    { toFun := fun p => ⟨p.1.2,p.1.1,p.2⟩
      invFun := fun p => ⟨(p.2.1,p.1),p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype X := Fintype.ofFinite X
  have hl : Nat.card A = Nat.card X * Nat.card L := by
    rw [Nat.card_congr l,Nat.card_sigma]
    simp only [outdegree_eq c _ a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    rfl
  have hr : Nat.card A = Nat.card X * Nat.card R := by
    rw [Nat.card_congr r,Nat.card_sigma]
    simp only [indegree_eq c _ a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    rfl
  let : Nonempty X := ⟨a⟩
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := X)) (hr.symm.trans hl)

theorem hammingDist_of_color_eq [Fintype X] [DecidableEq (Color G X)] {a b x y : X}
    (h : color G x y = color G a b) :
    hammingDist (color G x) (color G y) = hammingDist (color G a) (color G b) := by
  obtain ⟨g,rfl,rfl⟩ := (color_eq_iff (G := G)).mp h.symm
  have h := card_subtype_smul g (P := fun z => color G (g • a) z ≠ color G (g • b) z)
    (Q := fun z => color G a z ≠ color G b z) (fun z => by simp only [color_smul])
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,hammingDist] using h

end Erdos1162.BabaiOrbitals

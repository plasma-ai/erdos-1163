module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Babai's crossing bound for orbital relations

Let a group preserve a directed relation on `X` and a colouring of ordered pairs. If the symmetrized
relation is connected and the colour classes in each column are the orbits of the column vertex's
stabilizer, `babai_crossing_count` gives at least `|X| - 1` directed edges whose endpoints have
different colours in that column. If every outdegree is at most `d` and each edge's endpoint colours
disagree in at most `D` columns, `babai_orbital_disagreement_bound` gives `|X| - 1 ≤ d D`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1162

variable {G X C : Type*} [Group G] [MulAction G X] [Finite X]

/-- Babai's fixed-vertex crossing bound for a directed relation with connected
symmetrization. The color classes at the vertex are its stabilizer orbits. -/
theorem babai_crossing_count (R : X → X → Prop) (color : X → X → C)
    (hR : ∀ (g : G) x y, R x y → R (g • x) (g • y))
    (hcolor : ∀ (g : G) x y, color (g • x) (g • y) = color x y)
    (hclass : ∀ z x y, color x z = color y z → ∃ g : G, g • z = z ∧ g • x = y)
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => R u v ∨ R v u) x y) (z : X) :
    Nat.card X - 1 ≤ Nat.card {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z} := by
  classical
  let H : SimpleGraph X := {
    Adj u v := (R u v ∨ R v u) ∧ color u z ≠ color v z
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  have hmap (g : G) (hg : g • z = z) (u v : X) (h : H.Adj u v) :
      H.Adj (g • u) (g • v) := by
    have hu : color (g • u) z = color u z := by simpa only [hg] using hcolor g u z
    have hv : color (g • v) z = color v z := by simpa only [hg] using hcolor g v z
    exact ⟨h.1.imp (hR g u v) (hR g v u),by rw [hu,hv]; exact h.2⟩
  have hreach (x : X) : Relation.ReflTransGen H.Adj z x := by
    induction hconn z x with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      by_cases he : color u z = color v z
      · obtain ⟨g,hgz,hgu⟩ := hclass z u v he
        simpa only [Function.onFun,hgz,hgu] using
          Relation.ReflTransGen.lift (fun t => g • t) (hmap g hgz) z u ih
      · exact ih.tail ⟨huv,he⟩
  have hH : H.Connected := (SimpleGraph.connected_iff_exists_forall_reachable (G := H)).mpr
    ⟨z,fun x => (H.reachable_iff_reflTransGen z x).mpr (hreach x)⟩
  let toEdge (p : {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z}) : H.edgeSet :=
    ⟨s(p.val.1,p.val.2),(SimpleGraph.mem_edgeSet (G := H)).mpr ⟨Or.inl p.property.1,p.property.2⟩⟩
  have htoEdge : Function.Surjective toEdge := by
    rintro ⟨e,he⟩
    obtain ⟨⟨u,v⟩,rfl⟩ := Sym2.mk_surjective e
    have h : (R u v ∨ R v u) ∧ color u z ≠ color v z := (SimpleGraph.mem_edgeSet (G := H)).mp he
    rcases h with ⟨huv | hvu,hne⟩
    · exact ⟨⟨(u,v),huv,hne⟩,rfl⟩
    · exact ⟨⟨(v,u),hvu,Ne.symm hne⟩,Subtype.ext Sym2.eq_swap⟩
  have hcard := Nat.card_le_card_of_surjective toEdge htoEdge
  have hvertices := hH.card_vert_le_card_edgeSet_add_one
  omega

/-- Counting directed edges together with a vertex that distinguishes their
endpoints gives Babai's product bound. -/
theorem babai_crossing_double_count [Nonempty X] (R : X → X → Prop) (color : X → X → C)
    (d D : ℕ) (hout : ∀ x, Nat.card {y : X // R x y} ≤ d)
    (hdis : ∀ {x y}, R x y → Nat.card {z : X // color x z ≠ color y z} ≤ D)
    (hcross : ∀ z, Nat.card X - 1 ≤
      Nat.card {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z}) :
    Nat.card X - 1 ≤ d*D := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let Edge := {p : X × X // R p.1 p.2}
  let Disagreement (p : Edge) := {z : X // color p.val.1 z ≠ color p.val.2 z}
  let Crossing (z : X) := {p : X × X // R p.1 p.2 ∧ color p.1 z ≠ color p.2 z}
  let : Fintype Edge := Fintype.ofFinite Edge
  let orderEdges : Edge ≃ Σ x : X, {y : X // R x y} :=
    ⟨fun p => ⟨p.val.1,p.val.2,p.property⟩,fun p => ⟨(p.1,p.2.val),p.2.property⟩,
      by rintro ⟨⟨x,y⟩,h⟩; rfl,by rintro ⟨x,y,h⟩; rfl⟩
  let swapCount : (Σ p : Edge, Disagreement p) ≃ (Σ z : X, Crossing z) :=
    ⟨fun p => ⟨p.2.val,p.1.val,p.1.property,p.2.property⟩,
      fun p => ⟨⟨p.2.val,p.2.property.1⟩,p.1,p.2.property.2⟩,
      by rintro ⟨⟨⟨x,y⟩,h⟩,z,hz⟩; rfl,by rintro ⟨z,⟨x,y⟩,h,hz⟩; rfl⟩
  have hEdge : Nat.card Edge ≤ Nat.card X*d := by
    rw [Nat.card_congr orderEdges,Nat.card_sigma]
    calc
      _ ≤ ∑ _ : X, d := Finset.sum_le_sum fun x _ => hout x
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
  have hLow : Nat.card X*(Nat.card X-1) ≤ Nat.card (Σ z : X, Crossing z) := by
    rw [Nat.card_sigma]
    calc
      _ = ∑ _ : X, (Nat.card X-1) := by
        simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := Finset.sum_le_sum fun z _ => hcross z
  have hHigh : Nat.card (Σ p : Edge, Disagreement p) ≤ (Nat.card X*d)*D := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Edge, D := Finset.sum_le_sum fun p _ => hdis p.property
      _ = Nat.card Edge*D := by simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right D hEdge
  have h := hLow.trans ((Nat.card_congr swapCount.symm).le.trans hHigh)
  exact Nat.le_of_mul_le_mul_left (by simpa only [Nat.mul_assoc] using h) Nat.card_pos

/-- For a connected orbital relation, its outdegree times the number of
disagreements along an edge is at least the degree minus one. -/
theorem babai_orbital_disagreement_bound [Nonempty X] (R : X → X → Prop) (color : X → X → C)
    (hR : ∀ (g : G) x y, R x y → R (g • x) (g • y))
    (hcolor : ∀ (g : G) x y, color (g • x) (g • y) = color x y)
    (hclass : ∀ z x y, color x z = color y z → ∃ g : G, g • z = z ∧ g • x = y)
    (hconn : ∀ x y, Relation.ReflTransGen (fun u v => R u v ∨ R v u) x y)
    (d D : ℕ) (hout : ∀ x, Nat.card {y : X // R x y} ≤ d)
    (hdis : ∀ {x y}, R x y → Nat.card {z : X // color x z ≠ color y z} ≤ D) :
    Nat.card X - 1 ≤ d*D :=
  babai_crossing_double_count R color d D hout hdis (babai_crossing_count R color hR hcolor hclass hconn)

end Erdos1162

/-- info: 'Erdos1162.babai_crossing_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.babai_crossing_count

/-- info: 'Erdos1162.babai_orbital_disagreement_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.babai_orbital_disagreement_bound

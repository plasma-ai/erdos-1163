module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Erdos1162.BabaiDisparity
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith

/-!
# Babai's small-diameter case

In an edge-transitive graph with connected complement, every edge has a two-step path in the
complement. If all closed complement neighbourhoods have size at most `k`, then `|X| ≤ k²`, and
`valency_complement_budget` gives `|X| ≤ (|X|-ρ)²` for the specified regular relations of valency
`ρ`. For a connected graph of diameter at most two, this last inequality, at most `ρ` occurrences of
each colour per column and edge disparities at most `D` imply `|X| ≤ (2D)²`.
-/

@[expose] public section

set_option autoImplicit false

open Finset SimpleGraph

namespace Erdos1162.BabaiSmallDiameter

variable {X : Type*}

/-- The shortest complement walk joining endpoints of a graph edge supplies
a distance-two nonedge. Transporting that pair supplies every such nonedge. -/
theorem complement_twoStep_of_edge_orbit (G : SimpleGraph X) (hconn : Gᶜ.Connected)
    (hmove : ∀ a b x y, G.Adj a b → G.Adj x y →
      ∃ e : G ≃g G, (e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x)) :
    ∀ x y, G.Adj x y → ∃ z, Gᶜ.Adj x z ∧ Gᶜ.Adj z y := by
  classical
  intro x y hxy
  have hne : Gᶜ.dist x y ≠ 0 :=
    SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hxy.ne,hconn x y⟩
  have hone : Gᶜ.dist x y ≠ 1 := fun h =>
    ((SimpleGraph.compl_adj G x y).mp (SimpleGraph.dist_eq_one_iff_adj.mp h)).2 hxy
  obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist x y
  obtain ⟨a,c,b,hac,hcb,hab,habne⟩ := p.exists_adj_adj_not_adj_ne hp (by omega)
  have hab' : G.Adj a b := by
    by_contra hb
    exact hab ((SimpleGraph.compl_adj G a b).mpr ⟨habne,hb⟩)
  obtain ⟨e,he⟩ := hmove a b x y hab' hxy
  have hmap {u v : X} (h : Gᶜ.Adj u v) : Gᶜ.Adj (e u) (e v) := by
    obtain ⟨hn,ha⟩ := (SimpleGraph.compl_adj G u v).mp h
    exact (SimpleGraph.compl_adj G _ _).mpr ⟨fun h => hn (e.injective h),fun h => ha (e.map_adj_iff.mp h)⟩
  have h₁ := hmap hac
  have h₂ := hmap hcb
  refine ⟨e c,?_⟩
  rcases he with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact ⟨hx ▸ h₁,hy ▸ h₂⟩
  · exact ⟨hx ▸ h₂.symm,hy ▸ h₁.symm⟩

/-- Squaring the closed-neighborhood bound counts a two-step complement cover. -/
theorem card_le_closed_complement_sq [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
    (x : X) (k : ℕ) (hsize : ∀ z, (univ.filter fun u => ¬ G.Adj z u).card ≤ k)
    (hstep : ∀ u v, G.Adj u v → ∃ z, Gᶜ.Adj u z ∧ Gᶜ.Adj z v) :
    Fintype.card X ≤ k^2 := by
  classical
  let B (z : X) := univ.filter fun u => ¬G.Adj z u
  have hx : x ∈ B x := by simp [B]
  have hcover : univ ⊆ (B x).biUnion B := by
    intro y _
    by_cases hxy : G.Adj x y
    · obtain ⟨z,hxz,hzy⟩ := hstep x y hxy
      apply mem_biUnion.mpr
      exact ⟨z,mem_filter.mpr ⟨mem_univ _,((SimpleGraph.compl_adj G x z).mp hxz).2⟩,
        mem_filter.mpr ⟨mem_univ _,((SimpleGraph.compl_adj G z y).mp hzy).2⟩⟩
    · exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hxy⟩⟩
  calc
    Fintype.card X = (univ : Finset X).card := card_univ.symm
    _ ≤ ((B x).biUnion B).card := card_le_card hcover
    _ ≤ (B x).card*k := card_biUnion_le_card_mul _ _ _ (fun z _ => hsize z)
    _ ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (hsize x)

/-- The undirected graph obtained from a loopless directed relation. -/
def symmetrizedOrbital (R : X → X → Prop) (hirr : ∀ x, ¬ R x x) : SimpleGraph X where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x => fun h => h.elim (hirr x) (hirr x)⟩

/-- A directed orbital has at least the square root of the degree outside
each predecessor set. The complete symmetrization case uses the two
opposite directed orbitals. -/
theorem valency_complement_budget [Fintype X] (R : X → X → Prop) [DecidableRel R]
    (hirr : ∀ x, ¬ R x x) (ρ : ℕ)
    (hIn : ∀ x, (univ.filter fun y => R y x).card = ρ)
    (hOut : ∀ x, (univ.filter fun y => R x y).card = ρ)
    (hOrientation : Std.Symm R ∨ ∀ x y, R x y → ¬R y x)
    (hMissing : ∃ x y, x ≠ y ∧ ¬ R x y)
    (hconn : symmetrizedOrbital R hirr ≠ ⊤ → (symmetrizedOrbital R hirr)ᶜ.Connected)
    (hmove : ∀ a b x y, (symmetrizedOrbital R hirr).Adj a b → (symmetrizedOrbital R hirr).Adj x y →
      ∃ e : symmetrizedOrbital R hirr ≃g symmetrizedOrbital R hirr,
        (e a = x ∧ e b = y) ∨ (e a = y ∧ e b = x)) :
    Fintype.card X ≤ (Fintype.card X-ρ)^2 := by
  classical
  let G := symmetrizedOrbital R hirr
  let : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  let A (z : X) := univ.filter fun y => R y z
  let B (z : X) := univ.filter fun y => R z y
  obtain ⟨x,y,hxy,hmiss⟩ := hMissing
  by_cases hG : G = ⊤
  · have hanti : ∀ x y, R x y → ¬R y x := by
      rcases hOrientation with hs | ha
      · have he : G.Adj x y := by rw [hG]; exact (SimpleGraph.top_adj x y).mpr hxy
        exact (he.elim hmiss (fun h => hmiss (hs.symm _ _ h))).elim
      · exact ha
    have hd : Disjoint (A x) (B x) := Finset.disjoint_left.mpr fun u ha hb =>
      hanti u x (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hsub : A x ∪ B x ⊆ univ.erase x := by
      intro u hu
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro hux
      subst u
      exact (mem_union.mp hu).elim
        (fun hu => hirr x (mem_filter.mp hu).2)
        (fun hu => hirr x (mem_filter.mp hu).2)
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hd,card_erase_of_mem (mem_univ x),card_univ] at hc
    change (A x).card + (B x).card ≤ Fintype.card X-1 at hc
    have hk : 2*ρ ≤ Fintype.card X-1 := by
      simpa only [A,B,hIn,hOut,two_mul] using hc
    let n := Fintype.card X
    let k := n-ρ
    have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨x⟩
    have hnk : n ≤ 2*k-1 := by dsimp [k,n]; dsimp [n] at hn; omega
    have hkp : 1 ≤ k := by dsimp [k,n]; dsimp [n] at hn; omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change n ≤ k^2
    apply hnk.trans
    rw [hm, show 2*m.succ-1 = 2*m+1 by omega, Nat.succ_eq_add_one,pow_two]
    nlinarith only [Nat.zero_le (m*m)]
  · apply card_le_closed_complement_sq G x (Fintype.card X-ρ) _ (complement_twoStep_of_edge_orbit
      G (hconn hG) hmove)
    intro z
    let C := univ.filter fun u => ¬G.Adj z u
    have hd : Disjoint C (A z) := Finset.disjoint_left.mpr fun u hc ha =>
      (mem_filter.mp hc).2 (Or.inr (mem_filter.mp ha).2)
    have hc := card_le_card (subset_univ (C ∪ A z))
    rw [card_union_of_disjoint hd,card_univ,show (A z).card = ρ from hIn z] at hc
    change C.card ≤ Fintype.card X-ρ
    omega

/-- An orbital of diameter at most two has edge disparity at least half
the square root of the degree, expressed without rounding. -/
theorem card_le_disparity_square_of_small_diameter {C : Type*} [Fintype X] [DecidableEq C]
    (f : X → X → C) (G : SimpleGraph X) (hconn : G.Connected)
    (ρ D : ℕ) (hρ : ∀ z c, (univ.filter (fun y => f y z = c)).card ≤ ρ)
    (hsize : Fintype.card X ≤ (Fintype.card X-ρ)^2)
    (hD : ∀ a b, G.Adj a b → hammingDist (f a) (f b) ≤ D)
    (hdiam : ∀ a b, G.dist a b ≤ 2) : Fintype.card X ≤ (2*D)^2 := by
  have hp (a b : X) : ∃ p : G.Walk a b, p.length ≤ 2 := by
    obtain ⟨p,hp⟩ := hconn.exists_walk_length_eq_dist a b
    exact ⟨p,hp.trans_le (hdiam a b)⟩
  let x := Classical.choice hconn.nonempty
  exact hsize.trans (Nat.pow_le_pow_left (BabaiDisparity.deficit_le_of_short_walks f ρ D 2 hρ hD hp x) 2)

end Erdos1162.BabaiSmallDiameter

/-- info: 'Erdos1162.BabaiSmallDiameter.valency_complement_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BabaiSmallDiameter.valency_complement_budget

/-- info: 'Erdos1162.BabaiSmallDiameter.card_le_disparity_square_of_small_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.BabaiSmallDiameter.card_le_disparity_square_of_small_diameter

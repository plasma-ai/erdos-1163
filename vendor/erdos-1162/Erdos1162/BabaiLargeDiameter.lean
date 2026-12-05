module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.InformationTheory.Hamming

/-!
# Babai's large-diameter degree estimate

`BabaiRowAdjacency G col` means that equal colours in a column give the same adjacency to that
column's vertex. If this holds, every vertex has degree at least `d`, each edge has row disparity
exactly `D`, and a reachable pair has graph distance at least three, `babai_large_diameter_of_dist`
gives `2d ≤ 3D`. This is the degree estimate in Lemma 8.14 of Babai's exposition of Zemlyachenko's
argument.
-/

@[expose] public section

set_option autoImplicit false

open SimpleGraph

namespace Erdos1162

/-- The first three edges of a shortest walk of length at least three are
also a shortest walk. -/
private theorem babai_three_edges_of_dist_ge_three {X : Type*} (G : SimpleGraph X)
    {x w : X} (hr : G.Reachable x w) (hfar : 3 ≤ G.dist x w) :
    ∃ y z t : X, G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.dist x t = 3 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hp₃ : 3 ≤ p.length := hp.symm ▸ hfar
  refine ⟨p.getVert 1, p.getVert 2, p.getVert 3, ?_, ?_, ?_, ?_⟩
  · simpa only [p.getVert_zero] using p.adj_getVert_succ (i := 0) (by omega)
  · exact p.adj_getVert_succ (i := 1) (by omega)
  · exact p.adj_getVert_succ (i := 2) (by omega)
  · have ht := G.length_eq_dist_of_subwalk hp (p.isSubwalk_take 3)
    exact ht.symm.trans (by simp [Walk.take_length, inf_eq_left.mpr hp₃])

/-- If adjacency is decided by the row colour in a column, a colour at that
column which agrees in two rows gives the same adjacency in both rows. -/
def BabaiRowAdjacency {X K : Type*} (G : SimpleGraph X) (col : X → X → K) : Prop :=
  ∀ ⦃x y z : X⦄, col x z = col y z → G.Adj x z → G.Adj y z

/-- The symmetrization of a colour and its transpose has row-compatible adjacency. -/
theorem BabaiRowAdjacency.of_two_colours {X K : Type*} {G : SimpleGraph X} {col : X → X → K}
    (c c' : K) (h : ∀ x z, G.Adj x z ↔ col x z = c ∨ col x z = c') : BabaiRowAdjacency G col := by
  intro x y z he hx
  rw [h] at hx ⊢
  rwa [← he]

/-- The two end neighbourhoods of a three-edge geodesic give disjoint sets
of distinguishing columns. This is the degree estimate of Lemma 8.14 in
Babai's exposition of Zemlyachenko's argument. -/
private theorem babai_three_edge_degree_bound {X K : Type*} [Fintype X] [DecidableEq K]
    (G : SimpleGraph X) [DecidableRel G.Adj] (col : X → X → K) (D : ℕ) (hcol : BabaiRowAdjacency G col)
    (hedge : ∀ ⦃u v : X⦄, G.Adj u v → hammingDist (col u) (col v) = D)
    {x y z w : X} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hcommon : ∀ u : X, G.Adj x u → G.Adj w u → False) :
    G.degree x + G.degree w ≤ 3 * D := by
  classical
  have hd : Disjoint (G.neighborFinset x) (G.neighborFinset w) := by
    apply Finset.disjoint_left.mpr
    intro u hx hw
    exact hcommon u ((G.mem_neighborFinset x u).mp hx) ((G.mem_neighborFinset w u).mp hw)
  have hincl : G.neighborFinset x ∪ G.neighborFinset w ⊆ Finset.univ.filter (fun u => col x u ≠ col w u) := by
    intro u hu
    rw [Finset.mem_union] at hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ u, ?_⟩
    intro h
    rcases hu with hx | hw
    · have ha := (G.mem_neighborFinset x u).mp hx
      exact hcommon u ha (hcol h ha)
    · have ha := (G.mem_neighborFinset w u).mp hw
      exact hcommon u (hcol h.symm ha) ha
  have hlower : G.degree x + G.degree w ≤ hammingDist (col x) (col w) := by
    simpa only [Finset.card_union_of_disjoint hd, card_neighborFinset_eq_degree, hammingDist] using
      Finset.card_le_card hincl
  apply hlower.trans
  calc
    _ ≤ hammingDist (col x) (col y) + hammingDist (col y) (col w) := hammingDist_triangle _ _ _
    _ ≤ hammingDist (col x) (col y) + (hammingDist (col y) (col z) + hammingDist (col z) (col w)) :=
      Nat.add_le_add le_rfl (hammingDist_triangle _ _ _)
    _ = 3 * D := by
      rw [hedge hxy, hedge hyz, hedge hzw]
      omega

/-- A pair at distance at least three in a connected symmetric constituent
forces the row-distance bound for every lower degree bound of that constituent. -/
theorem babai_large_diameter_of_dist {X K : Type*} [Fintype X] [DecidableEq K]
    (G : SimpleGraph X) [DecidableRel G.Adj] (col : X → X → K) (d D : ℕ)
    (hcol : BabaiRowAdjacency G col)
    (hdegree : ∀ u : X, d ≤ G.degree u)
    (hedge : ∀ ⦃u v : X⦄, G.Adj u v → hammingDist (col u) (col v) = D)
    {x w : X} (hr : G.Reachable x w) (hfar : 3 ≤ G.dist x w) : 2 * d ≤ 3 * D := by
  obtain ⟨y, z, t, hxy, hyz, hzt, ht⟩ := babai_three_edges_of_dist_ge_three G hr hfar
  have hcommon (u : X) (hxu : G.Adj x u) (htu : G.Adj t u) : False := by
    let p : G.Walk x t := .cons hxu (.cons htu.symm .nil)
    have h := G.dist_le p
    simp [p, ht] at h
  exact (by omega : 2 * d ≤ d + d).trans
    ((Nat.add_le_add (hdegree x) (hdegree t)).trans
      (babai_three_edge_degree_bound G col D hcol hedge hxy hyz hzt hcommon))

end Erdos1162

module

public import Erdos1162.BabaiOrbitalGraph
public import Erdos1162.BabaiCrossing
public import Erdos1162.BabaiHitting
public import Erdos1162.BabaiSmallDiameter
public import Erdos1162.BabaiLargeDiameter

/-!
# Babai's order bound for uniprimitive groups

`babai_card_le_of_uniprimitive` proves Babai's elementary order bound for a faithful primitive
action on `n ≥ 3` points that is not doubly transitive: `|G| ≤ n^(8 (⌊√(n-1)⌋ + 1)(⌊log₂ n⌋ + 1))`.
The proof combines uniform column deficits and orbital disparities from the crossing, small-diameter
and large-diameter estimates with a row-separation hitting bound.
-/

@[expose] public section

set_option autoImplicit false

open MulAction
open Erdos1162.BabaiOrbitals

namespace Erdos1162

variable {G X : Type*} [Group G] [MulAction G X] [IsPreprimitive G X] [Fintype X]

private theorem column_deficit_square (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) (z : X) (c : Color G X) :
    Fintype.card X ≤ (Fintype.card X - Nat.card {x : X // color G x z = c})^2 := by
  classical
  refine Quotient.inductionOn c ?_
  rintro ⟨a,b⟩
  change Fintype.card X ≤ (Fintype.card X - Nat.card {x : X // color G x z = color G a b})^2
  by_cases hab : a = b
  · subst b
    have he := Equiv.subtypeEquivRight (fun x : X => color_eq_diag_iff (G := G) a x z)
    rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_subtype_eq]
    have h : 2 ≤ Fintype.card X-1 := by omega
    have hh : 2*(Fintype.card X-1) ≤ (Fintype.card X-1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h
    exact (by omega : Fintype.card X ≤ 2*(Fintype.card X-1)).trans hh
  let R := orbital G a b
  let ρ := Nat.card {x : X // R x z}
  have hirr (x : X) : ¬ R x x := by
    intro h
    exact hab ((color_eq_diag_iff (G := G) x a b).mp h.symm)
  have hin (x : X) : (Finset.univ.filter fun y => R y x).card = ρ := by
    simpa only [R,ρ,Nat.card_eq_fintype_card,Fintype.card_subtype] using
      indegree_eq (color G a b) x z
  have hout (x : X) : (Finset.univ.filter fun y => R x y).card = ρ := by
    simpa only [R,ρ,Nat.card_eq_fintype_card,Fintype.card_subtype] using
      (indegree_eq_outdegree (color G a b) x).symm.trans (indegree_eq (color G a b) x z)
  have hmiss : ∃ x y, x ≠ y ∧ ¬ R x y := by
    by_contra! h
    apply htwo
    rw [is_two_pretransitive_iff]
    intro x y u v hxy huv
    exact (color_eq_iff (G := G)).mp ((h x y hxy).trans (h u v huv).symm)
  change Fintype.card X ≤ (Fintype.card X-ρ)^2
  refine BabaiSmallDiameter.valency_complement_budget R hirr ρ hin hout
    (orbital_symmetric_or_disjoint a b) hmiss ?_ ?_
  · intro hnotTop
    have hex : ∃ u v, (orbitalGraph G a b hab)ᶜ.Adj u v := by
      by_contra! h
      apply hnotTop
      change orbitalGraph G a b hab = ⊤
      ext u v
      rw [SimpleGraph.top_adj]
      exact ⟨SimpleGraph.Adj.ne, fun hne => by
        by_contra hnadj
        exact h u v ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne,hnadj⟩)⟩
    obtain ⟨u,v,huv⟩ := hex
    exact orbitalGraph_compl_connected hab huv
  · intro u v x y huv hxy
    exact orbitalGraph_move_edges hab huv hxy

private theorem exists_uniform_column_deficit [DecidableEq (Color G X)] (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) (a : X) :
    ∃ ρ, (∀ z c, (Finset.univ.filter fun x : X => color G x z = c).card ≤ ρ) ∧
      Fintype.card X ≤ (Fintype.card X-ρ)^2 := by
  classical
  let : Fintype (Color G X) := Fintype.ofFinite _
  let I (c : Color G X) := Nat.card {x : X // color G x a = c}
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ I ⟨color G a a,Finset.mem_univ _⟩
  refine ⟨I c, ?_, column_deficit_square hn htwo a c⟩
  intro z c'
  have hi := (indegree_eq c' z a).le.trans (hc c' (Finset.mem_univ _))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hi

private theorem orbital_disparity_square [DecidableEq (Color G X)] (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) {a b : X} (hab : a ≠ b) :
    Fintype.card X ≤ (4*hammingDist (color G a) (color G b))^2 := by
  classical
  let : Nonempty X := ⟨a⟩
  let R := orbital G a b
  let D := hammingDist (color G a) (color G b)
  let d := Nat.card {y : X // R a y}
  let P := orbitalGraph G a b hab
  let : DecidableRel P.Adj := fun x y => Classical.propDecidable _
  have hP : P.Connected := orbitalGraph_connected hab
  have hEdge ⦃x y : X⦄ (h : P.Adj x y) : hammingDist (color G x) (color G y) = D := by
    rcases h with h | h
    · exact hammingDist_of_color_eq h
    · rw [hammingDist_comm]
      exact hammingDist_of_color_eq h
  have hcross : Fintype.card X-1 ≤ d*D := by
    have hr (g : G) (x y : X) (h : R x y) : R (g • x) (g • y) := by
      simpa only [R,orbital,color_smul] using h
    have hclass (z x y : X) (h : color G x z = color G y z) : ∃ g : G, g • z = z ∧ g • x = y := by
      obtain ⟨g,hx,hz⟩ := (color_eq_iff (G := G)).mp h
      exact ⟨g,hz,hx⟩
    have hconn (x y : X) : Relation.ReflTransGen (fun u v => R u v ∨ R v u) x y :=
      (SimpleGraph.reachable_iff_reflTransGen x y).mp (hP x y)
    have hout (x : X) : Nat.card {y : X // R x y} ≤ d := (outdegree_eq (color G a b) x a).le
    have hdis {x y : X} (h : R x y) : Nat.card {z : X // color G x z ≠ color G y z} ≤ D := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,hammingDist] using (hEdge (Or.inl h)).le
    simpa only [Nat.card_eq_fintype_card] using
      babai_orbital_disagreement_bound R (color G) hr (color_smul (G := G)) hclass hconn d D hout hdis
  have hpos : 0 < D := by
    by_contra! h
    have hD : D = 0 := by omega
    rw [hD,mul_zero] at hcross
    omega
  change Fintype.card X ≤ (4*D)^2
  by_cases hshort : ∀ x y, P.dist x y ≤ 2
  · obtain ⟨ρ,hρ,hsize⟩ := exists_uniform_column_deficit hn htwo a
    have hsmall := BabaiSmallDiameter.card_le_disparity_square_of_small_diameter
      (color G) P hP ρ D hρ hsize (fun _ _ h => (hEdge h).le) hshort
    exact hsmall.trans (Nat.pow_le_pow_left (by omega) 2)
  · push Not at hshort
    obtain ⟨x,y,hfar⟩ := hshort
    have hcol : BabaiRowAdjacency P (color G) :=
      BabaiRowAdjacency.of_two_colours (color G a b) (color G b a)
        (fun u v => or_congr Iff.rfl orbital_reverse_iff)
    have hdegree (u : X) : d ≤ P.degree u := by
      rw [← P.card_neighborFinset_eq_degree]
      apply le_trans _ (Finset.card_le_card (show (Finset.univ.filter (R u)) ⊆ P.neighborFinset u from ?_))
      · simpa only [R,d,Nat.card_eq_fintype_card,Fintype.card_subtype] using
          (outdegree_eq (color G a b) a u).le
      · intro v hv
        exact (P.mem_neighborFinset u v).mpr (Or.inl (Finset.mem_filter.mp hv).2)
    have hh := babai_large_diameter_of_dist P (color G) d D hcol hdegree hEdge
      (hP x y) (by omega : 3 ≤ P.dist x y)
    have h₁ := Nat.mul_le_mul_right D hh
    have h₂ := Nat.mul_le_mul_left 2 hcross
    rw [Nat.mul_sub,mul_one] at h₂
    have hN : 2*Fintype.card X ≤ 3*D*D+2 := by
      rw [Nat.mul_assoc 2 d D] at h₁
      omega
    have hD2 : 1 ≤ D*D := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc
      _ ≤ 2*Fintype.card X := by omega
      _ ≤ 3*D*D+2 := hN
      _ ≤ (4*D)^2 := by nlinarith only [hD2]

/-- Babai's elementary order bound for a primitive action that is not
doubly transitive, with a rounded binary logarithm for the exponent. -/
theorem babai_card_le_of_uniprimitive [Finite G] [FaithfulSMul G X] (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) :
    Nat.card G ≤ (Nat.card X)^(8*(Nat.sqrt (Nat.card X-1)+1)*(Nat.log 2 (Nat.card X)+1)) := by
  classical
  let t := Nat.sqrt (Nat.card X-1)+1
  have ht : Nat.card X ≤ t^2 := by
    have h := Nat.lt_succ_sqrt (Nat.card X-1)
    change Nat.card X-1 < t*t at h
    have hpos : 1 ≤ Nat.card X := by rw [Nat.card_eq_fintype_card]; omega
    rw [pow_two]
    omega
  let d := (t+3)/4
  have hldt : t ≤ 4*d := by dsimp [d]; omega
  apply BabaiHitting.card_group_le_of_sqrt_row_separation (color G) d
    (by simpa only [Nat.card_eq_fintype_card] using (show 1 < Fintype.card X by omega))
    (ht.trans (Nat.pow_le_pow_left hldt 2)) (color_smul (G := G))
  intro a b hab
  have h := orbital_disparity_square (G := G) hn htwo hab
  let D := hammingDist (color G a) (color G b)
  have hD : t ≤ 4*D := by
    by_contra! hlt
    have hs : (Nat.sqrt (Nat.card X-1))^2 ≤ Nat.card X-1 := by
      simpa only [pow_two] using Nat.sqrt_le' (Nat.card X-1)
    have hb : 4*D ≤ Nat.sqrt (Nat.card X-1) := by change 4*D < Nat.sqrt (Nat.card X-1)+1 at hlt; omega
    have ht' := (Nat.pow_le_pow_left hb 2).trans hs
    rw [← Nat.card_eq_fintype_card] at h
    have hh : Nat.card X ≤ Nat.card X-1 := h.trans ht'
    have : 3 ≤ Nat.card X := by simpa only [Nat.card_eq_fintype_card] using hn
    omega
  have hd : d ≤ D := by dsimp [d]; omega
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,D,hammingDist] using hd

end Erdos1162

/-- info: 'Erdos1162.babai_card_le_of_uniprimitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.babai_card_le_of_uniprimitive

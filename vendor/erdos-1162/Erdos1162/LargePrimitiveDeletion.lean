module

public import Erdos1162.LargeNaturalAlternatingDeletion
public import Erdos1162.LargeSmallOrderDeletion

/-!
# Recurrence for large primitive orbits from an order dichotomy

Defines `LargePrimitiveOrderDichotomy`: for all large `w`, every primitive `U ≤ S_w` has order at
most `largeOrbitOrderCutoff w` or contains `A_w`. Under it,
`large_primitive_orbit_recurrence_of_order_dichotomy` bounds, for all large `n`, the family ratio of
subgroups with a large primitive orbit by `2·2^{-n/256}/n` times the sum of earlier total ratios.
`large_transitive_recurrence_of_primitive_order_and_imprimitive_comparison` covers all large
transitive orbits, with factor `3`, when it also assumes a subquadratic census of imprimitive
transitive groups (`HasSubquadraticExponent`) and a comparison for them
(`LargeTransitiveComparisonFor`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- Every sufficiently large primitive group is small enough for local
deletion or contains the natural alternating group. -/
def LargePrimitiveOrderDichotomy : Prop :=
  ∀ᶠ w : ℕ in atTop, ∀ U : Subgroup (Perm (Fin w)),
    MulAction.IsPreprimitive U (Fin w) →
      Nat.card U ≤ largeOrbitOrderCutoff w ∨ alternatingGroup (Fin w) ≤ U

/-- The uniform primitive order dichotomy supplies the large primitive row
without a separate labelled census. -/
theorem large_primitive_orbit_recurrence_of_order_dichotomy
    (h : LargePrimitiveOrderDichotomy) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
      HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H) ≤
        2*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  classical
  obtain ⟨Wd,hd⟩ := eventually_atTop.mp h
  obtain ⟨Ws,hs⟩ := large_small_order_orbit_recurrence
  obtain ⟨Wa,ha⟩ := large_natural_alternating_orbit_recurrence
  let W := max Wd (max Ws Wa)
  refine ⟨W,?_⟩
  filter_upwards [hs,ha] with n hsn han
  let P (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Ws n,
    HasSmallLocalAction w (largeOrbitOrderCutoff w) H
  let Q (H : Subgroup (Perm (Fin n))) : Prop := ∃ w ∈ Finset.Icc Wa n,
    HasNaturalAlternatingAction w H
  have hle : subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n,
      HasTransitiveOrbitWith w (fun U => MulAction.IsPreprimitive U (Fin w)) H) ≤
        subgroupFamilyRatio n (fun H => P H ∨ Q H) := by
    apply familyRatio_mono
    rintro H ⟨w,hw,U,⟨_,hu⟩,u,hU⟩
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hw
    have hWd : Wd ≤ w := (le_max_left ..).trans hlo
    have hWs : Ws ≤ w := ((le_max_left Ws Wa).trans (le_max_right Wd _)).trans hlo
    have hWa : Wa ≤ w := ((le_max_right Ws Wa).trans (le_max_right Wd _)).trans hlo
    rcases hd w hWd U hu with hs | ha
    · exact Or.inl ⟨w,Finset.mem_Icc.mpr ⟨hWs,hhi⟩,U,hs,u,hU⟩
    · exact Or.inr ⟨w,Finset.mem_Icc.mpr ⟨hWa,hhi⟩,U,ha,u,hU⟩
  apply hle.trans
  rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
  apply (add_le_add ((familyRatio_mono n (fun _ h => h.2)).trans hsn)
    ((familyRatio_mono n (fun _ h => h.1.resolve_left h.2)).trans han)).trans_eq
  ring

/-- The primitive dichotomy and a uniform imprimitive census and comparison
supply the exact large-orbit row for the coarse-count bootstrap. -/
theorem large_transitive_recurrence_of_primitive_order_and_imprimitive_comparison
    (hp : LargePrimitiveOrderDichotomy)
    (hcount : HasSubquadraticExponent (fun w => Nat.card
      {U : Subgroup (Perm (Fin w)) // MulAction.IsPretransitive U (Fin w) ∧
        ¬MulAction.IsPreprimitive U (Fin w)}))
    (hcomp : LargeTransitiveComparisonFor (fun w U => ¬MulAction.IsPreprimitive U (Fin w))) :
    ∃ W : ℕ, ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) ≤
        3*(2:ℝ)^(-(n:ℝ)/256)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨Wp,hp⟩ := large_primitive_orbit_recurrence_of_order_dichotomy hp
  obtain ⟨Wi,hi⟩ := transitive_orbit_recurrence_for _ hcount hcomp
  refine ⟨max Wp Wi,?_⟩
  have h := transitive_orbit_recurrence_of_primitive_and_imprimitive Wp Wi 2 1 hp
    (by simpa only [one_mul] using hi)
  norm_num at h ⊢
  exact h

end Erdos1162

/-- info: 'Erdos1162.large_transitive_recurrence_of_primitive_order_and_imprimitive_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.large_transitive_recurrence_of_primitive_order_and_imprimitive_comparison

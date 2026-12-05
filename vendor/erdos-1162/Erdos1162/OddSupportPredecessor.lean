module

public import Erdos1162.OddNonbinaryFixedPointRow
public import Mathlib.GroupTheory.PGroup
import all Erdos1162.OddPrimitivePredecessor

/-!
# Safe predecessors for odd marked supports

Shows that local actions of a `p`-group are `p`-groups (`InducesLocalAction.isPGroup`) and defines
`SafeOddSupportPredecessor`: not a 2-group, or with a common fixed point. Subgroups with an odd
marked support are safe, `even_safe_odd_support_predecessor_polynomial` gives every even polynomial
forward bound for safe subgroups under `EvenRemainderHasPolynomialForwardBounds`, and
`card_odd_local_quotient_maps_sum_le_safe_predecessors` bounds the quotient maps to `L ≤ S_v` with
`v` odd, summed over `J ≤ S_b`, by the safe subgroups of degree `b+v`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- Every literal local action of a p-group is a p-group. -/
theorem InducesLocalAction.isPGroup {p n w : ℕ}
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin w))} {u : Fin w ↪ Fin n}
    (h : InducesLocalAction H u L) (hH : IsPGroup p H) : IsPGroup p L := by
  classical
  have hx (g : H) : ∃ l : L, ∀ i, g.val (u i) = u (l.val i) := h.1 g g.property
  let f : H →* L := {
    toFun := fun g => (hx g).choose
    map_one' := by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      exact u.injective ((hx 1).choose_spec i).symm
    map_mul' := fun g g' => by
      apply Subtype.ext
      apply Equiv.ext
      intro i
      apply u.injective
      exact ((hx (g*g')).choose_spec i).symm.trans
        ((congrArg g.val ((hx g').choose_spec i)).trans ((hx g).choose_spec _)) }
  apply hH.of_surjective f
  intro l
  obtain ⟨g,hg,he⟩ := h.2 l
  refine ⟨⟨g,hg⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact u.injective (((hx ⟨g,hg⟩).choose_spec i).symm.trans (he i))

/-- These preceding groups are outside the binary canonical family or
have a common fixed point. -/
def SafeOddSupportPredecessor {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ¬ IsPGroup 2 H ∨ HasCommonFixedPoint H

/-- On an invariant set of odd size a binary group fixes a point. -/
theorem safeOddSupportPredecessor_of_induced_odd_support {n w : ℕ} (hw : Odd w)
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin w))} {u : Fin w ↪ Fin n}
    (h : InducesLocalAction H u L) : SafeOddSupportPredecessor H := by
  by_cases hH : IsPGroup 2 H
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hnd : ¬ 2 ∣ Nat.card (Fin w) := by
      rw [Nat.card_fin]
      exact Nat.not_even_iff_odd.mpr hw |>.comp even_iff_two_dvd.mpr
    obtain ⟨i,hi⟩ := (h.isPGroup hH).nonempty_fixed_point_of_prime_not_dvd_card (Fin w) hnd
    refine Or.inr ⟨u i,fun g hg => ?_⟩
    obtain ⟨l,hl⟩ := h.1 g hg
    exact (hl i).trans (congrArg u (mem_fixedPoints.mp hi l))
  · exact Or.inl hH

/-- The even remainder estimate and the fixed-point estimate control all
predecessors with the odd-support mark. -/
theorem even_safe_odd_support_predecessor_polynomial
    (heven : EvenRemainderHasPolynomialForwardBounds) :
    EvenFamilyPolynomialForwardBound (fun _ H => SafeOddSupportPredecessor H) := by
  have hb : EvenFamilyPolynomialForwardBound (fun _ H => ¬ IsPGroup 2 H) := by
    apply (show EvenFamilyPolynomialForwardBound (fun n H =>
      H ∉ Set.range (configurationEmbedding n)) from heven).mono
    rintro n hn H hH ⟨x,rfl⟩
    exact hH (configurationEmbedding_isPGroup_of_even hn x)
  exact hb.union even_common_fixed_point_polynomial

/-- Pointing one odd support bounds its complete quotient weight by the
number of preceding groups with the retained mark. -/
theorem card_odd_local_quotient_maps_sum_le_safe_predecessors {b v : ℕ} (hv : Odd v)
    (L : Subgroup (Perm (Fin v))) :
    (∑ J : Subgroup (Perm (Fin b)), Nat.card (OrbitQuotientMap J L)) ≤
      Nat.card {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} := by
  classical
  let u : Fin v ↪ Fin (b+v) := Fin.castLEEmb (Nat.le_add_left _ _)
  rw [← card_inducesLocalAction u L]
  let mark (H : {H : Subgroup (Perm (Fin (b+v))) // InducesLocalAction H u L}) :
      {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} :=
    ⟨H.val,safeOddSupportPredecessor_of_induced_odd_support hv H.property⟩
  exact Nat.card_le_card_of_injective mark fun _ _ h =>
    Subtype.ext (congrArg
      (fun H : {H : Subgroup (Perm (Fin (b+v))) // SafeOddSupportPredecessor H} => H.val) h)

end Erdos1162

/-- info: 'Erdos1162.card_odd_local_quotient_maps_sum_le_safe_predecessors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.card_odd_local_quotient_maps_sum_le_safe_predecessors

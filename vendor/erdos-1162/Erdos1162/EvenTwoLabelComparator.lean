module

public import Erdos1162.OddComparatorFrontier
import all Erdos1162.OddComparatorFrontier
import all Erdos1162.EvenPrimitivePredecessor
import all Erdos1162.BoundedPrimitivePredecessor

/-!
# Even forward bounds from short comparators

If `U ≤ S_w` satisfies `|OrbitQuotientMap J U| ≤ D (b+1)^d |OrbitQuotientMap J C|` for some
`C ≤ S_v` with `v < w` and every permutation group `J` of degree `b`, then the marked orbits with
local action `U` satisfy the even-degree polynomial forward bound
(`even_short_comparator_polynomial`). So does the bounded menu of local actions with a two-label
comparator below a width cutoff (`even_bounded_two_label_comparator_polynomial`).
-/

public section

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- Short polynomial comparators transfer the even marked family to the preceding
degree. The parity saving pays for an arbitrary fixed polynomial. -/
theorem even_short_comparator_polynomial {v w D d : ℕ} (hv : v < w)
    (U : Subgroup (Perm (Fin w))) (C : Subgroup (Perm (Fin v)))
    (hcomp : ∀ b (J : Subgroup (Perm (Fin b))), Nat.card (OrbitQuotientMap J U) ≤
      D * (b+1)^d * Nat.card (OrbitQuotientMap J C)) :
    EvenFamilyPolynomialForwardBound (fun _ H => ∃ u, InducesLocalAction H u U) := by
  classical
  let i := Fin.castLEEmb (show v ≤ w-1 by omega)
  let f := (Perm.viaEmbeddingHom i).comp C.subtype
  have hf : Function.Injective f := (Perm.viaEmbeddingHom_injective i).comp C.subtype_injective
  have hpre := subgroupFamilyRatio_le_marked_predecessor_parity (D := D) (d := d)
    (show 0 < w by omega) U f.range (fun _ _ => True) (fun _ _ _ => trivial) (by
      intro b J
      exact (hcomp b J).trans (Nat.mul_le_mul_left _
        (orbitQuotientMap_card_le_of_surjective J (MonoidHom.ofInjective hf).symm.toMonoidHom
          (MonoidHom.ofInjective hf).symm.surjective)))
  let a (m : ℕ) := subgroupFamilyRatio m (fun _ => True)
  have ha (m : ℕ) : 0 ≤ a m := familyRatio_nonneg m _
  obtain ⟨K,hK,hrow⟩ := even_ambient_row_of_predecessor a _ ha (w+d+3) (64*(D:ℝ)) (by positivity) hpre
  intro k
  refine ⟨K*(2:ℝ)^k,by positivity,?_⟩
  filter_upwards [even_primitive_row_polynomial a _ ha k K hK hrow] with n hn he
  apply (hn he).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change 1+∑ m ∈ Finset.range n, a m ≤ 1+∑ m ∈ Finset.range (n+1), a m
  rw [Finset.sum_range_succ]
  linarith only [ha n]

theorem even_bounded_two_label_comparator_polynomial (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ => HasBoundedTwoLabelComparator W) := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasTwoLabelComparator U}
  let P (t : T) (n : ℕ) (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : EvenFamilyPolynomialForwardBound (P t) := by
    obtain ⟨v,hv,C,D,d,h⟩ := t.2.property
    exact even_short_comparator_polynomial (by omega) _ C h
  have hmenu (s : Finset T) : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ t ∈ s, P t n H) := by
    induction s using Finset.induction_on with
    | empty => exact (show EvenFamilyPolynomialForwardBound (fun _ => HasCommonFixedPoint) from even_common_fixed_point_polynomial).mono (by simp)
    | @insert t s ht ih =>
      apply ((hrow t).union ih).mono
      rintro n _ H ⟨a,ha,h⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Or.inl h
      · exact Or.inr ⟨a,ha,h⟩
  let : Fintype T := Fintype.ofFinite _
  apply (hmenu Finset.univ).mono
  rintro n _ H ⟨w,U,hU,u,hu⟩
  exact ⟨⟨w,U,hU⟩,Finset.mem_univ _,u,hu⟩

end Erdos1162

/-- info: 'Erdos1162.even_short_comparator_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_short_comparator_polynomial

/-- info: 'Erdos1162.even_bounded_two_label_comparator_polynomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.even_bounded_two_label_comparator_polynomial

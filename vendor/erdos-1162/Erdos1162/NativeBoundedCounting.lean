module

public import Erdos1162.CountingRemainderParity
public import Erdos1162.CyclicAxisOrbitDeletion
public import Erdos1162.CyclicFourPacketEvenRow
public import Erdos1162.CyclicFourProperAxis
public import Erdos1162.EvenTwoLabelComparator
public import Erdos1162.NaturalSymmetricFourOdd
public import Erdos1162.OddComparatorFrontier
public import Erdos1162.OddComparatorInstances
public import Erdos1162.OutsideEvenOrbitRecognition
public import Erdos1162.ShortLocalAxisEvenRow
public import Erdos1162.TransitiveSixOdd
import all Erdos1162.EvenRemainderBoundedCutoff
import all Erdos1162.OddComparatorFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction of the counting asymptotic to three bounded families

`OddFamilyPolynomialForwardBound.of_exponential_average` turns an exponential forward average into
every inverse-polynomial odd row. `outside_native_odd_frontier_has_marked_orbit` shows that a
subgroup outside the odd marker frontier, with no mixed packet and no bounded two-label comparator,
has a natural symmetric four-point action or a nonbinary nonalternating orbit of size `5 ≤ w < W`.
`exists_bounded_native_frontiers_for_subgroupCountingAsymptotic` reduces
`SubgroupCountingAsymptotic` to two even and one odd polynomial forward bounds at one cutoff `W`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- An exponential forward average supplies every inverse-polynomial odd row. -/
theorem OddFamilyPolynomialForwardBound.of_exponential_average
    {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P n) ≤
        C*(2:ℝ)^(-c*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    OddFamilyPolynomialForwardBound P := by
  intro k
  refine ⟨C * (2 : ℝ)^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,h,eventually_shifted_pow_le_mul_two_rpow 1 k hc]
    with n hn hrow hpoly
  intro _
  replace hpoly : ((n+1:ℕ):ℝ)^k*(2:ℝ)^(-c*n) ≤ ((1+1:ℕ):ℝ)^k*(2:ℝ)^(-(c/2)*n) := by
    have h := mul_le_mul_of_nonneg_right hpoly (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*n))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*n/2+-c*n = -(c/2)*n by ring] at h
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hhalf : (2:ℝ)^(-(c/2)*n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hc.le (by norm_num))) (Nat.cast_nonneg _))
  have hp : (2:ℝ)^(-c*n) ≤ (2:ℝ)^k/((n+1:ℕ):ℝ)^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    apply hpoly.trans
    simpa using mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (2:ℝ)^k by positivity)
  let S : ℝ := ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun m _ => familyRatio_nonneg m _)
  calc
    _ ≤ C * (2:ℝ)^(-c*n) / n * S := hrow
    _ ≤ C * ((2:ℝ)^k / ((n+1:ℕ):ℝ)^k) * (1+S) :=
      mul_le_mul ((div_le_self (by positivity) hnR).trans
        (mul_le_mul_of_nonneg_left hp hC)) (le_add_of_nonneg_left zero_le_one) hS (by positivity)
    _ = _ := by ring

/-- After the odd marker, mixed-packet and comparator counts, an actual
uncounted orbit is either natural symmetric on four points or is nonbinary
and nonalternating on at least five points. -/
theorem outside_native_odd_frontier_has_marked_orbit {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hH : OutsideNativeOddMarkerFrontier W n H) (hpacket : ¬ HasNativeMixedPacketOrbits H)
    (hcomp : ¬ HasBoundedTwoLabelComparator W H) :
    HasNaturalSymmetricFourAction H ∨
      ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H := by
  apply native_outside_profile_has_marked_orbit hH.1 hH.2.2.2 hpacket
  rintro ⟨w,hw,U,hU,u,hu⟩
  have h5 := (Finset.mem_Icc.mp hw).1
  let := natural_alternating_supergroup_isPreprimitive (by omega : 3 ≤ w) U hU
  let x : Fin w := ⟨0,by omega⟩
  have hlt := induced_transitive_width_lt_cutoff u x hu inferInstance hH.1
  exact hcomp ⟨⟨w,hlt⟩,U,hasTwoLabelComparator_of_alternating h5 U hU,u,hu⟩

/-- The exact count reduces to three bounded families at one cutoff. Both
even estimates exclude the counted cyclic and short eight-point axes. The
odd estimate uses the even remainder and excludes the counted four- and
six-point orbits. -/
theorem exists_bounded_native_frontiers_for_subgroupCountingAsymptotic :
    ∃ W : ℕ,
      (EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H ∧
        ¬ HasLargeCyclicFourPacket H ∧ ¬ HasCyclicFourProperAxis H ∧
        ¬ (∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H) ∧ ¬ HasShortAxisEight H) →
       EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideNativeEvenFrontier 5 n H ∧
        ¬ (∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H) ∧ ¬ HasShortAxisEight H ∧
        ¬ HasBoundedTwoLabelComparator W H) →
       (EvenRemainderHasPolynomialForwardBounds → OddFamilyPolynomialForwardBound
         (fun n H => OutsideNativeOddMarkerFrontier W n H ∧ ¬ HasNativeMixedPacketOrbits H ∧
           ¬ HasBoundedNonabelianPrimitiveAction W H ∧ ¬ HasBoundedTwoLabelComparator W H ∧
           ¬ HasNaturalSymmetricFourAction H ∧ ¬ HasTransitiveOrbit 6 H)) →
       SubgroupCountingAsymptotic) := by
  obtain ⟨W,hW⟩ := large_transitive_orbit_recurrence
  have hlargeEven : EvenFamilyPolynomialForwardBound
      (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) := by
    apply EvenFamilyPolynomialForwardBound.of_exponential_average (C := 3) (c := 1/256)
      (by norm_num) (by norm_num)
    filter_upwards [hW] with n hrow
    intro _
    simpa only [show -(1/256:ℝ)*n = -(n:ℝ)/256 by ring] using hrow
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicAxisTransitiveOrbit w H
  have hcyclic : EvenFamilyPolynomialForwardBound P :=
    bounded_cyclic_axis_transitive_orbit_even_polynomial W
  have hcommon := hcyclic.union degree_eight_short_axis_even_polynomial
  refine ⟨W,fun hbinary houtsideEven houtsideOdd => ?_⟩
  have hbin : EvenFamilyPolynomialForwardBound (fun _ H => NativeBoundedBinaryError W H) := by
    apply ((hcommon.union (large_cyclic_four_packet_even_polynomial.union
      cyclic_four_proper_axis_even_polynomial)).union hbinary).mono
    intro n _ H hH
    by_cases h : P n H ∨ HasShortAxisEight H
    · exact Or.inl (Or.inl h)
    by_cases hlarge : HasLargeCyclicFourPacket H
    · exact Or.inl (Or.inr (Or.inl hlarge))
    by_cases hproper : HasCyclicFourProperAxis H
    · exact Or.inl (Or.inr (Or.inr hproper))
    · exact Or.inr ⟨hH,hlarge,hproper,(not_or.mp h).1,(not_or.mp h).2⟩
  have hout : EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideNativeEvenFrontier 5 n H) := by
    apply ((hcommon.union (even_bounded_two_label_comparator_polynomial W)).union houtsideEven).mono
    intro n _ H hH
    by_cases h : P n H ∨ HasShortAxisEight H
    · exact Or.inl (Or.inl h)
    by_cases hcomp : HasBoundedTwoLabelComparator W H
    · exact Or.inl (Or.inr hcomp)
    · exact Or.inr ⟨hH.1,hH.2,(not_or.mp h).1,(not_or.mp h).2,hcomp⟩
  have heven : EvenRemainderHasPolynomialForwardBounds :=
    even_noncanonical_polynomial_of_binary_and_outside_frontier
      (even_family_polynomial_of_orbitCutoff W hlargeEven hbin)
      (even_family_polynomial_of_orbitCutoff W hlargeEven hout)
  have hmixed : OddFamilyPolynomialForwardBound (fun _ H => HasNativeMixedPacketOrbits H) := by
    apply OddFamilyPolynomialForwardBound.of_exponential_average (C := 4) (c := 1/320)
      (by norm_num) (by norm_num)
    simpa only [show ∀ n : ℕ, -(1/320:ℝ)*n = -(n:ℝ)/320 by intro n; ring] using mixed_packet_recurrence
  have houtOdd : OddFamilyPolynomialForwardBound (OutsideNativeOddMarkerFrontier W) := by
    apply odd_outside_marker_of_comparator_residue W heven
    apply ((hmixed.union (natural_symmetric_four_odd_polynomial heven)).union
      ((transitive_six_odd_polynomial heven).union (houtsideOdd heven))).mono
    rintro n _ H ⟨hH,hprim,hcomp⟩
    by_cases hm : HasNativeMixedPacketOrbits H
    · exact Or.inl (Or.inl hm)
    by_cases hS4 : HasNaturalSymmetricFourAction H
    · exact Or.inl (Or.inr hS4)
    by_cases hSix : HasTransitiveOrbit 6 H
    · exact Or.inr (Or.inl hSix)
    · exact Or.inr (Or.inr ⟨hH,hm,hprim,hcomp,hS4,hSix⟩)
  have hlargeOdd : OddFamilyPolynomialForwardBound (fun n H => ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H) := by
    apply OddFamilyPolynomialForwardBound.of_exponential_average (C := 3) (c := 1/256)
      (by norm_num) (by norm_num)
    simpa only [show ∀ n : ℕ, -(1/256:ℝ)*n = -(n:ℝ)/256 by intro n; ring] using hW
  have hoddBounded := odd_noncanonical_bounded_polynomial_of_outside_marker W heven hbin houtOdd
  have hodd : OddFamilyPolynomialForwardBound (fun n H => H ∉ Set.range (configurationEmbedding n)) := by
    apply (hoddBounded.union hlargeOdd).mono
    intro n _ H hH
    by_cases h : ∃ w ∈ Finset.Icc W n, HasTransitiveOrbit w H
    · exact Or.inr h
    · exact Or.inl ⟨orbitCutoff_of_no_large_transitiveOrbit H h,hH⟩
  apply subgroupCountingAsymptotic_of_parity_forward_bounds heven
  obtain ⟨C,hC,hrow⟩ := hodd 2
  refine ⟨C,hC,hrow.mono fun n hrow hn => ?_⟩
  have hm := familyRatio_mono n
    (P := fun H => H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H)
    (Q := fun H => H ∉ Set.range (configurationEmbedding n)) (fun H h hH => by
      obtain ⟨x,rfl⟩ := hH
      exact h.1 ⟨x.val,(configurationEmbedding_eq_realization n x).symm⟩)
  apply (hm.trans (hrow hn)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_range_succ]
  linarith [familyRatio_nonneg n (fun _ => True)]

end Erdos1162

/-- info: 'Erdos1162.outside_native_odd_frontier_has_marked_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.outside_native_odd_frontier_has_marked_orbit

/-- info: 'Erdos1162.exists_bounded_native_frontiers_for_subgroupCountingAsymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_bounded_native_frontiers_for_subgroupCountingAsymptotic

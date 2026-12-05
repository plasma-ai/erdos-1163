module

public import Erdos1162.AffineMinimalBlockOrderDeletion
public import Erdos1162.AffineSixtyFourBlockDeletion
public import Erdos1162.AffineSixteenBlockForward
public import Erdos1162.AffineThirtyTwoBlockDeletion
public import Erdos1162.BoundedBinaryOrbitAssembly
public import Erdos1162.DegreeEightAxisResidualReduction
public import Erdos1162.EightAffineBlockForward
public import Erdos1162.NativeBoundedCounting
public import Erdos1162.NonbinaryEightForwardComparison
public import Erdos1162.OddAffineBlockDeletion
public import Erdos1162.QuartetBinaryPowerDeletion
public import Erdos1162.QuartetLargeOddPowerDeletion
public import Erdos1162.QuartetTwelveDivisorDeletion
public import Erdos1162.SmallEvenAffineOriginalBlock
public import Erdos1162.SmallTransitiveOrbitForwardBounds
public import Erdos1162.TwoQuartetDeletion
public import Erdos1162.WideResidualMarkedAction
public import Erdos1162.WideTripleBlockForward
import all Erdos1162.OutsideEvenOrbitRecognition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting asymptotic for all subgroups

Defines the original block families `HasComparedAffineBlockOrbit` and `HasComparedWideBlockOrbit`,
which have direct comparisons in both ambient parities. Combining the bounded binary and nonbinary
estimates at a common orbit cutoff, `native_subgroup_count_asymptotic` proves
`SubgroupCountingAsymptotic`, the counting asymptotic for all subgroups of the symmetric group.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

/-- The affine original block families with direct counts in both parities. -/
def HasComparedAffineBlockOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasBoundedOddAffineBlockAction W H ∨ HasBoundedEightAffineBlockAction W H ∨
    HasBoundedSixteenAffineBlockAction W H ∨ HasBoundedAffineThirtyTwoOriginalBlockAction W H ∨
    HasBoundedSixtyFourAffineBlockAction W H ∨ HasBoundedLargeEvenAffineMinimalBlockAction W H

/-- The wide block families with direct comparisons in both ambient parities. -/
def HasComparedWideBlockOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  HasBoundedWidePairOrbit W H ∨ HasBoundedWideTripleBlockAction W H ∨
    HasBoundedTwelveDivisorQuartetOrbit W H ∨ (HasOrbitCutoff W H ∧ HasQuartetLargeOddPowerOrbit H) ∨
    (HasOrbitCutoff W H ∧ HasQuartetBinaryPowerOrbit H) ∨ HasComparedAffineBlockOrbit W H

private def HasCountedNonbinaryOrbit (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  (∃ w ∈ smallTransitiveOrbitWidths, HasTransitiveOrbit w H) ∨ HasAlternatingFourPairOrbit H ∨
    HasBoundedEvenPrimitiveAction W H ∨ HasBoundedOddPrimitiveAffineAction W H ∨
    HasBoundedNonabelianPrimitiveAction W H ∨ HasBoundedNonabelianMinimalBlockAction W H ∨
    HasBoundedSemisimpleCoverAction W H ∨ HasComparedWideBlockOrbit W H ∨
    HasTwoQuartetOrbit H ∨ HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H

private theorem nonbinary_orbit_cases {n W : ℕ} {H : Subgroup (Perm (Fin n))}
    (hcut : HasOrbitCutoff W H) (hmark : ∃ w : ℕ, 5 ≤ w ∧ w < W ∧ HasNonbinaryNonalternatingOrbit w H) :
    HasCountedNonbinaryOrbit W H := by
  obtain ⟨w,h5,hW,hmark⟩ := hmark
  by_contra hknown
  simp only [HasCountedNonbinaryOrbit,not_or] at hknown
  obtain ⟨hsmall,hpair,heven,hodd,hprim,hblock,hstrict,hcompared,hq2,hq3,hq4,hq6⟩ := hknown
  by_cases h8 : w = 8
  · subst w
    rcases nonbinary_eight_orbit_cases hmark with ⟨U,hp,u,hu⟩ | hp | ht
    · exact heven ⟨8,hW,by decide +kernel,by decide +kernel,U,hp,u,hu⟩
    · exact hpair hp
    · exact hq2 ht
  by_cases hw : 12 ≤ w
  · obtain ⟨U,u,ht,hwW,hu,_,_,_,_,B,hB,hcases⟩ := wide_nonbinary_mark_after_counted_rows hw hcut hmark
      hstrict heven hodd hprim hblock (fun h => h.elim hq3 (fun h => h.elim hq4 hq6))
    let := ht
    simp only [HasComparedWideBlockOrbit,not_or] at hcompared
    obtain ⟨hwidePair,htriple,htwelve,hoddPower,hbinaryPower,hAffine⟩ := hcompared
    simp only [HasComparedAffineBlockOrbit,not_or] at hAffine
    obtain ⟨hOddAffine,hEight,hSixteen,hThirtyTwo,hSixtyFour,hLargeEven⟩ := hAffine
    rcases hcases with h | h | ⟨M,p,d,hM,hm,hmin,hc,hp,hpd,hf⟩ | ⟨hf,h | h | h⟩
    · exact hwidePair (has_bounded_wide_pair_orbit_of_induced _ hB h (by omega) hwW u hu)
    · exact htriple (hasBoundedWideTripleBlockAction_of_minimal_block hu hcut hw hB h)
    · rcases Nat.even_or_odd (Nat.card B) with hEven | hOdd
      · by_cases hsize : 128 ≤ Nat.card B
        · exact hLargeEven ⟨w,hwW,U,⟨ht,_,B,hB,M,hsize,hEven,hM,hm,hc,hmin⟩,u,hu⟩
        · rcases small_even_affine_original_fibre_cases hp hpd hf hEven (by omega) with h | h | h | h
          · exact hEight ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hm,hc,hmin⟩,u,hu⟩
          · exact hSixteen ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hm,hc,hmin⟩,u,hu⟩
          · exact hThirtyTwo ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hc,hm,hmin⟩,u,hu⟩
          · exact hSixtyFour ⟨w,hwW,U,⟨ht,_,B,hB,h,M,hM,hm,hc,hmin⟩,u,hu⟩
      · exact hOddAffine ⟨w,hwW,U,⟨ht,_,B,hB,hOdd,hf,M,hM,hc,hm⟩,u,hu⟩
    · exact hoddPower ⟨hcut,w,U,u,⟨ht,_,B,hB,hf,h⟩,hu⟩
    · exact hbinaryPower ⟨hcut,w,U,⟨ht,_,B,hB,hf,h⟩,u,hu⟩
    · exact htwelve ⟨w,hwW,U,⟨ht,_,B,hB,hf,h⟩,u,hu⟩
  have hm : w ∈ smallTransitiveOrbitWidths := by
    simp only [smallTransitiveOrbitWidths,Finset.mem_insert,Finset.mem_singleton]
    omega
  obtain ⟨U,u,ht,hu,_,_⟩ := hmark
  exact hsmall ⟨w,hm,U,ht,u,hu⟩

private theorem both_parities_of_forward_row {P : (n : ℕ) → Subgroup (Perm (Fin n)) → Prop}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n (P n) ≤
      C*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True)) :
    EvenFamilyPolynomialForwardBound P ∧ OddFamilyPolynomialForwardBound P := by
  obtain ⟨C,hC,hrow⟩ := h
  exact ⟨EvenFamilyPolynomialForwardBound.of_exponential_average hC (by norm_num)
    (hrow.mono fun _ h _ => h),OddFamilyPolynomialForwardBound.of_exponential_average hC (by norm_num) hrow⟩

private theorem counted_nonbinary_orbit_polynomials (W : ℕ) :
    EvenFamilyPolynomialForwardBound (fun _ => HasCountedNonbinaryOrbit W) ∧
      (EvenRemainderHasPolynomialForwardBounds →
        OddFamilyPolynomialForwardBound (fun _ => HasCountedNonbinaryOrbit W)) := by
  have hpair := both_parities_of_forward_row (alternating_four_pair_forward_row ordinary_coarse_count)
  have hpe := both_parities_of_forward_row (bounded_even_primitive_forward_row W ordinary_coarse_count)
  have hpa := both_parities_of_forward_row (bounded_odd_primitive_affine_forward_row W)
  have hblock := both_parities_of_forward_row (bounded_nonabelian_minimal_block_forward_row W ordinary_coarse_count)
  have hstrict := both_parities_of_forward_row (bounded_semisimple_cover_forward_row W ordinary_coarse_count)
  have hwidePair := both_parities_of_forward_row (bounded_wide_pair_orbit_forward_row W ordinary_coarse_count)
  have htriple := bounded_wide_triple_block_polynomial W ordinary_coarse_count
  have htwelve := both_parities_of_forward_row (bounded_twelve_divisor_quartet_forward_row W)
  have hoddPower := bounded_quartet_large_odd_power_forward_bounds W
  have hbinaryPower := both_parities_of_forward_row
    (bounded_quartet_binary_power_forward_row W ordinary_coarse_count)
  have hOddAffine := both_parities_of_forward_row (bounded_odd_affine_block_forward_row W ordinary_coarse_count)
  have hEight := both_parities_of_forward_row (bounded_eight_affine_block_forward_row W)
  have hSixteen := both_parities_of_forward_row (bounded_sixteen_affine_block_forward_row W)
  have hThirtyTwo := both_parities_of_forward_row
    (bounded_affine_thirty_two_original_block_forward_row W ordinary_coarse_count)
  have hSixtyFour := both_parities_of_forward_row (bounded_sixty_four_affine_block_forward_row W)
  have hlargeEven := both_parities_of_forward_row
    (bounded_large_even_affine_minimal_block_forward_row W ordinary_coarse_count)
  have hAffine : EvenFamilyPolynomialForwardBound (fun _ => HasComparedAffineBlockOrbit W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasComparedAffineBlockOrbit W) :=
    ⟨hOddAffine.1.union (hEight.1.union (hSixteen.1.union (hThirtyTwo.1.union
      (hSixtyFour.1.union hlargeEven.1)))),
      hOddAffine.2.union (hEight.2.union (hSixteen.2.union (hThirtyTwo.2.union
        (hSixtyFour.2.union hlargeEven.2))))⟩
  have hcompared : EvenFamilyPolynomialForwardBound (fun _ => HasComparedWideBlockOrbit W) ∧
      OddFamilyPolynomialForwardBound (fun _ => HasComparedWideBlockOrbit W) :=
    ⟨hwidePair.1.union (htriple.1.union (htwelve.1.union (hoddPower.1.union
      (hbinaryPower.1.union hAffine.1)))),
      hwidePair.2.union (htriple.2.union (htwelve.2.union (hoddPower.2.union
        (hbinaryPower.2.union hAffine.2))))⟩
  have hTwoQuartet := both_parities_of_forward_row (two_quartet_forward_row ordinary_coarse_count)
  have hquartet := both_parities_of_forward_row (residual_quartet_recurrence ordinary_coarse_count)
  have hpEven : EvenFamilyPolynomialForwardBound (fun _ => HasBoundedNonabelianPrimitiveAction W) := by
    intro k
    obtain ⟨C,hC,hrow⟩ := bounded_nonabelian_primitive_even_forward_row W k
    refine ⟨C,hC,hrow.mono fun n hn he => (hn he).trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold evenForwardSum
    rw [Finset.sum_range_succ]
    linarith [familyRatio_nonneg n (fun _ => True)]
  constructor
  · exact small_transitive_orbit_polynomial.1.union (hpair.1.union (hpe.1.union
      (hpa.1.union (hpEven.union (hblock.1.union
        (hstrict.1.union (hcompared.1.union (hTwoQuartet.1.union hquartet.1))))))))
  · intro heven
    have hpOdd : OddFamilyPolynomialForwardBound (fun _ => HasBoundedNonabelianPrimitiveAction W) := by
      intro k
      obtain ⟨C,hC,hrow⟩ := bounded_nonabelian_primitive_forward_row W k heven
      exact ⟨C,hC,hrow.mono fun _ hn _ => hn⟩
    exact (small_transitive_orbit_polynomial.2 heven).union (hpair.2.union (hpe.2.union
      (hpa.2.union (hpOdd.union (hblock.2.union
        (hstrict.2.union (hcompared.2.union (hTwoQuartet.2.union hquartet.2))))))))

/-- The bounded binary and nonbinary estimates at the common orbit cutoff
give the counting asymptotic for all subgroups. -/
theorem native_subgroup_count_asymptotic : SubgroupCountingAsymptotic := by
  obtain ⟨W,hcount⟩ := exists_bounded_native_frontiers_for_subgroupCountingAsymptotic
  have hbin := native_bounded_binary_polynomial_of_eight_residue W
    (noncritical_binary_eight_even_polynomial.mono (fun _ _ _ h => h.2.1)) ordinary_coarse_count
  refine hcount (hbin.mono (fun _ _ _ h => h.1)) ?_ ?_
  · apply (evenPolynomialBound_naturalSymmetricFour.union (counted_nonbinary_orbit_polynomials W).1).mono
    intro n _ H h
    rcases outside_native_even_frontier_has_marked_orbit h.1 h.2.1 with h4 | hm
    · exact Or.inl h4
    · exact Or.inr (nonbinary_orbit_cases h.1 hm)
  · intro hEven
    apply ((natural_symmetric_four_odd_polynomial hEven).union
      ((counted_nonbinary_orbit_polynomials W).2 hEven)).mono
    intro n _ H h
    rcases outside_native_odd_frontier_has_marked_orbit h.1 h.2.1 h.2.2.2.1 with h4 | hm
    · exact Or.inl h4
    · exact Or.inr (nonbinary_orbit_cases h.1.1 hm)

end Erdos1162

/-- info: 'Erdos1162.native_subgroup_count_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.native_subgroup_count_asymptotic

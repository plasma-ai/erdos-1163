module

public import Erdos1162.CyclicOrbitDeletion
public import Erdos1162.EvenRemainderBoundedCutoff
public import Erdos1162.RemainingRecurrence
import all Erdos1162.OddPrimitivePredecessor
import Mathlib.Tactic.Positivity

/-!
# Counting asymptotic from forward bounds in both parities

`subgroupCountingAsymptotic_of_parity_forward_bounds` assumes the even forward bounds and an
eventual odd-degree bound `C (1 + ∑_{m ≤ n} totalRatio m)/(n + 1)²` on the family ratio outside the
configuration realizations and negligible cases. These imply the subgroup counting asymptotic. If
the even bounds imply that odd recurrence,
`exists_bounded_even_inputs_for_subgroupCountingAsymptotic` gives a cutoff `W` at which it suffices
to bound the bounded noncritical binary and remaining even frontier families after excluding groups
with a cyclic transitive orbit of width `6 ≤ w < W`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators Topology

namespace Erdos1162

/-- Inverse-square recurrence coefficients in both parities imply the exact
counting asymptotic even if the recurrence includes the current degree. -/
theorem subgroupCountingAsymptotic_of_parity_forward_bounds
    (heven : EvenRemainderHasPolynomialForwardBounds)
    (hodd : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
      subgroupFamilyRatio n (fun H =>
        H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) ≤
        C/((n+1:ℕ):ℝ)^2 * (1+∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True))) :
    SubgroupCountingAsymptotic := by
  obtain ⟨A,hA,he⟩ := heven 2
  obtain ⟨B,hB,ho⟩ := hodd
  let c (n : ℕ) := (A+B)/((n+1:ℕ):ℝ)^2
  have hc (n : ℕ) : 0 ≤ c n := div_nonneg (add_nonneg hA hB) (by positivity)
  have hdeg : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  apply subgroupCountingAsymptotic_iff_remaining.mpr
  refine remainingSubgroupsNegligible_of_weighted_recurrence (scalar := c) (kernel := fun n _ => c n)
    (Eventually.of_forall fun n _ _ => hc n) ?_ ?_ ?_
  · filter_upwards [he,ho] with n he ho
    let a (m : ℕ) := subgroupFamilyRatio m (fun _ => True)
    have hsum : 0 ≤ 1+∑ m ∈ Finset.range (n+1), a m :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => familyRatio_nonneg m _)
    rw [← Finset.mul_sum, ← mul_one_add]
    rcases Nat.even_or_odd n with hn | hn
    · have hm := familyRatio_mono n
        (P := fun H => H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H)
        (Q := fun H => H ∉ Set.range (configurationEmbedding n)) (fun H h hH => by
          obtain ⟨x,rfl⟩ := hH
          exact h.1 ⟨x.val,(configurationEmbedding_eq_realization n x).symm⟩)
      exact (hm.trans (he hn)).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity)) hsum)
    · exact (ho hn).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity)) hsum)
  · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hdeg)
  · have hs (n : ℕ) : (∑ _ ∈ Finset.range (n+1), c n) = (A+B)/((n+1:ℕ):ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [c]
      field_simp
    have hlim : Tendsto (fun n : ℕ => (A+B)/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdeg
    simpa only [hs] using hlim

/-- The even inputs can both omit all bounded transitive cyclic orbits of
width at least six. The odd recurrence can use the resulting even bound. -/
theorem exists_bounded_even_inputs_for_subgroupCountingAsymptotic
    (hodd : EvenRemainderHasPolynomialForwardBounds →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Odd n →
        subgroupFamilyRatio n (fun H =>
          H ∉ Set.range (configurationRealization n) ∧ ¬negligibleSubgroupCases n H) ≤
          C/((n+1:ℕ):ℝ)^2 * (1+∑ m ∈ Finset.range (n+1), subgroupFamilyRatio m (fun _ => True))) :
    ∃ W : ℕ,
      (EvenFamilyPolynomialForwardBound (fun _ H => HasOrbitCutoff W H ∧ IsNativeNoncriticalBinary H ∧
        ¬ ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H) →
       EvenFamilyPolynomialForwardBound (fun n H => HasOrbitCutoff W H ∧ OutsideNativeEvenFrontier 5 n H ∧
        ¬ ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H) →
       SubgroupCountingAsymptotic) := by
  obtain ⟨W,hW⟩ := exists_even_noncanonical_orbitCutoff
  let P (n : ℕ) (H : Subgroup (Perm (Fin n))) :=
    ∃ w, 6 ≤ w ∧ w < W ∧ HasCyclicTransitiveOrbit w H
  have hcyclic : EvenFamilyPolynomialForwardBound P := bounded_cyclic_transitive_orbit_even_polynomial W
  refine ⟨W,fun hbinary houtside => ?_⟩
  have heven : EvenRemainderHasPolynomialForwardBounds := by
    apply hW
    · apply (hbinary.union hcyclic).mono
      intro n _ H hH
      by_cases h : P n H
      · exact Or.inr h
      · exact Or.inl ⟨hH.1,hH.2,h⟩
    · apply (houtside.union hcyclic).mono
      intro n _ H hH
      by_cases h : P n H
      · exact Or.inr h
      · exact Or.inl ⟨hH.1,hH.2,h⟩
  exact subgroupCountingAsymptotic_of_parity_forward_bounds heven (hodd heven)

end Erdos1162

/-- info: 'Erdos1162.subgroupCountingAsymptotic_of_parity_forward_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.subgroupCountingAsymptotic_of_parity_forward_bounds

/-- info: 'Erdos1162.exists_bounded_even_inputs_for_subgroupCountingAsymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.exists_bounded_even_inputs_for_subgroupCountingAsymptotic

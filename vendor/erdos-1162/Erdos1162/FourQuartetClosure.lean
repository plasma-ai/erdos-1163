module

public import Erdos1162.FourQuartetCharacterCases
public import Erdos1162.FourQuartetCommonTypeCapacity
public import Erdos1162.FourQuartetCommonTypeQuotient
public import Erdos1162.FourQuartetTernaryCapacity
public import Erdos1162.QuartetMultipleCubicTypes
public import Erdos1162.FourQuartetDeletion

/-!
# Recurrence for four-quartet orbits

Every four-quartet local action (a transitive sixteen-point group with four minimal blocks of four
points) satisfies `FourQuartetCharacterComparison`, with separate budgets for the trivial,
single-type and multiple-type cubic cores (`four_quartet_character_comparison`). Assuming the coarse
count `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually for every `δ > 0`, `four_quartet_recurrence` bounds,
for all large `n`, the family ratio of `HasFourQuartetOrbit` by `K·2^{-n/256}/n` times the sum of
earlier total ratios, in both parities.
-/

public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

open WreathProduct

/-- Each actual four-quartet local action has a faithful smaller comparator,
with separate budgets for the trivial, single-type and multiple-type cores. -/
theorem four_quartet_character_comparison (U : Subgroup (Perm (Fin 16)))
    (hU : FourQuartetLocalAction U) : FourQuartetCharacterComparison U := by
  classical
  obtain ⟨h,x,B,hB,hsize,hs⟩ := hU
  let := h
  let ρ := quartetPairingWreath U hB hsize
  let f := (quartetPairing (inducedGroup (stabilizer U B) B) hsize).range.subtype
  let N := quartetCubicCore ρ f
  by_cases hN : N = ⊥
  · obtain ⟨V,D,hcomp⟩ := four_quartet_character_count_of_trivial_cubic_core U hB hsize hs hN
    refine ⟨4,4,0,V,D,Or.inl ⟨rfl,rfl,rfl⟩,fun b M₂ M₃ J hchar => ?_⟩
    simpa only [pow_zero,mul_one] using hcomp b M₂ J (fun F hle hi => (hchar F hle hi).1)
  have hternary := four_quartet_ternary_ambient_dual_uniform U hB hsize hs
  by_cases htypes : ∃ i j : blockSystem U B, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker
  · have hbinary := quartet_translation_dual_uniform_of_multiple_cubic_types U hB hsize hs htypes
    have hl : 2 * Nat.card (blockSystem U B) = 8 := by rw [hs]
    obtain ⟨V,D,hcomp⟩ := quartet_character_count_of_dual_bounds U hB hsize hl hbinary hternary
    exact ⟨8,2,1,V,D,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),hcomp⟩
  · have hsame (i : blockSystem U B) : (quartetCubicCoordinate ρ f i).ker =
        (quartetCubicCoordinate ρ f (blockSystem.baseBlock U B)).ker := by
      by_contra hn
      exact htypes ⟨i,(blockSystem.baseBlock U B),hn⟩
    have hc : Nat.card N = 3 := quartet_cubic_core_card_eq_three_of_same_kernels ρ f
      (quartetPairingWreath_injective U hB hsize) Subtype.val_injective
      (quartetPairingWreath_top_transitive U hB hsize) hN (blockSystem.baseBlock U B) hsame
    have hbinary := four_quartet_common_type_translation_dual_uniform U hB hsize hs hc
    obtain ⟨q,hq⟩ := four_quartet_common_type_quotient_embedding U hB hsize hs hc
    obtain ⟨V,D,hcomp⟩ := quartet_character_count_of_dual_bounds_of_embedding U hB hsize q hq hbinary hternary
    exact ⟨6,3,1,V,D,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),hcomp⟩

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The four-quartet row for both ambient parities, using the ordinary
coarse subgroup estimate to bound high-character exteriors. -/
theorem four_quartet_recurrence
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasFourQuartetOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m :=
  four_quartet_recurrence_of_comparison four_quartet_character_comparison hcoarse

/-- info: 'Erdos1162.four_quartet_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms four_quartet_recurrence

end Erdos1162

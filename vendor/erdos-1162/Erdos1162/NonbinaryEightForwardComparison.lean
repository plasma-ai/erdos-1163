module

public import Erdos1162.BoundedEvenPrimitiveDeletion
public import Erdos1162.FourPairDeletion
public import Erdos1162.TwoQuartetOrbit
public import Erdos1162.NonbinaryEightBlockImages
import all Erdos1162.OutsideEvenOrbitRecognition

/-!
# Forward comparison for nonbinary eight-point orbits

`nonbinary_eight_orbit_cases` covers nonbinary eight-point orbits whose action does not contain `A₈`
by primitive actions, four pairs with top containing `A₄`, or two quartets with component order
divisible by three. Assume that for every `δ > 0` the subgroup count of `S_n` is eventually at most
`2^((1/16+δ)n²)` and that the two-quartet family satisfies the exponential forward bound. Then
`nonbinary_eight_forward_row_of_two_quartets` eventually bounds the whole family ratio by
`K·2^(-n/256)/n` times the sum of the total ratios in smaller degrees.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The physical width-eight family splits into primitive actions, four
pairs with alternating top, and two quartets. -/
theorem nonbinary_eight_orbit_cases {n : ℕ} {H : Subgroup (Perm (Fin n))}
    (h : HasNonbinaryNonalternatingOrbit 8 H) :
    (∃ U : Subgroup (Perm (Fin 8)), IsPreprimitive U (Fin 8) ∧ ∃ u, InducesLocalAction H u U) ∨
      HasAlternatingFourPairOrbit H ∨ HasTwoQuartetOrbit H := by
  obtain ⟨U,u,ht,hu,hn,_⟩ := h
  let := ht
  by_cases hp : IsPreprimitive U (Fin 8)
  · exact Or.inl ⟨U,hp,u,hu⟩
  obtain ⟨B,hB,h | h⟩ := nonbinary_eight_imprimitive_block_images U hn hp
  · obtain ⟨hf,e,he⟩ := h
    exact Or.inr (Or.inl ⟨U,⟨ht,B,hB,hf,e,he.elim (fun h => h.ge) (fun h => h ▸ le_top)⟩,u,hu⟩)
  · obtain ⟨hs,e,he⟩ := h
    refine Or.inr (Or.inr ⟨U,⟨ht,0,B,hB,(Nat.card_congr e).trans (Nat.card_fin 4),hs,?_⟩,u,hu⟩)
    rw [← card_numberedGroup (G := inducedGroup (stabilizer U B) B) (e := e)]
    rcases he with he | he
    · rw [he,nat_card_alternatingGroup,Nat.card_fin]
      decide
    · rw [he,Subgroup.card_top,Nat.card_perm,Nat.card_fin]
      decide

/-- The two-quartet row completes the width-eight comparison in either ambient parity. -/
theorem nonbinary_eight_forward_row_of_two_quartets
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2))
    (hTwo : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasNonbinaryNonalternatingOrbit 8) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨A,hA,ha⟩ := primitive_eight_forward_row hcoarse
  obtain ⟨B,hB,hb⟩ := alternating_four_pair_forward_row hcoarse
  obtain ⟨C,hC,hc⟩ := hTwo
  refine ⟨A+(B+C),add_nonneg hA (add_nonneg hB hC),?_⟩
  filter_upwards [ha,hb,hc] with n ha hb hc
  let P (H : Subgroup (Perm (Fin n))) := ∃ U : Subgroup (Perm (Fin 8)),
    IsPreprimitive U (Fin 8) ∧ ∃ u, InducesLocalAction H u U
  let Q (H : Subgroup (Perm (Fin n))) := HasAlternatingFourPairOrbit H
  let R (H : Subgroup (Perm (Fin n))) := HasTwoQuartetOrbit H
  have hQR : subgroupFamilyRatio n (fun H => Q H ∨ R H) ≤
      subgroupFamilyRatio n Q + subgroupFamilyRatio n R := by
    rw [← familyRatio_split n (fun H => Q H ∨ R H) Q]
    exact add_le_add (familyRatio_mono n (fun _ h => h.2))
      (familyRatio_mono n (fun _ h => h.1.resolve_left h.2))
  apply (familyRatio_mono n fun _ h => nonbinary_eight_orbit_cases h).trans
  rw [← familyRatio_split n (fun H => P H ∨ Q H ∨ R H) P]
  apply (add_le_add ((familyRatio_mono n (fun _ h => h.2)).trans ha)
    (((familyRatio_mono n (fun _ h => h.1.resolve_left h.2)).trans hQR).trans
      (add_le_add hb hc))).trans_eq
  ring

end Erdos1162

/-- info: 'Erdos1162.nonbinary_eight_forward_row_of_two_quartets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.nonbinary_eight_forward_row_of_two_quartets

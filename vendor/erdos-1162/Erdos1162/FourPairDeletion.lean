module

public import Erdos1162.FourPairColdComparison
public import Erdos1162.MarkedExteriorHotTail
public import Erdos1162.BinaryCharacterHotTail

/-!
# Forward row for alternating four-pair orbits

Defines `HasAlternatingFourPairOrbit` using transitive eight-point actions with a minimal block of
size two whose action on the four translates contains `A₄`. Assume that for every `δ > 0`,
`|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` for all sufficiently large `n`. Then
`alternating_four_pair_forward_row` gives a constant `K` such that, for all sufficiently large `n`,
the family ratio is at most `K·2^{-n/256}/n` times the sum of earlier total ratios.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- The minimal blocks are four pairs, and the image on the pairs
contains their alternating group. -/
def AlternatingFourPairLocalAction (U : Subgroup (Perm (Fin 8))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin 8)), let := ht
    ∃ B : Set (Fin 8), IsMinimalBlock U (0 : Fin 8) B ∧
      Nat.card B = 2 ∧ ∃ e : blockSystem U B ≃ Fin 4,
        alternatingGroup (Fin 4) ≤ numberedGroup (inducedGroup U (blockSystem U B)) e

def HasAlternatingFourPairOrbit {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ U, AlternatingFourPairLocalAction U ∧ ∃ u, InducesLocalAction H u U

/-- The cold exteriors retain the four-label top. The binary hot-tail estimate
controls all remaining exteriors at the same forward rate. -/
theorem alternating_four_pair_local_forward_row (U : Subgroup (Perm (Fin 8)))
    (hU : AlternatingFourPairLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  obtain ⟨ht,B,hB,hf,e,ha⟩ := hU
  let := ht
  have hc := four_pair_kernel_character_comparison U hB hf e ha
  obtain ⟨v,hv,K,hK,hcold⟩ := four_pair_cold_marked_comparison U hc
  let Hot (b : ℕ) := @BinaryCharacterHotExterior (Nat.card U) b
  apply local_action_forward_row_of_cold_hot hv U Hot
    (binary_character_hot_exterior_card_eventually (Nat.card U) hcoarse)
  refine ⟨K,hK,hcold.mono fun b hb => (familyRatio_mono _ ?_).trans hb⟩
  rintro H ⟨u,hu,hn⟩
  refine ⟨u,hu,fun F hf hi => le_of_not_gt (fun h => hn ⟨F,hf,hi,h⟩)⟩

/-- All nonbinary four-pair marks contribute one exponential earlier-degree
row, without any condition on the order of the flip kernel. -/
theorem alternating_four_pair_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, subgroupFamilyRatio n HasAlternatingFourPairOrbit ≤
      K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 8)) // AlternatingFourPairLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => alternating_four_pair_local_forward_row t.val t.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasAlternatingFourPairOrbit H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨U,hU,u,hu⟩ := H.property
    exact ⟨⟨U,hU⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos _).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

end Erdos1162

/-- info: 'Erdos1162.alternating_four_pair_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.alternating_four_pair_forward_row

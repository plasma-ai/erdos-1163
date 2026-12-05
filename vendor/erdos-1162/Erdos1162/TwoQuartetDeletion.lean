module

public import Erdos1162.EightWeightedBinaryDeletion
public import Erdos1162.TwoQuartetCommonTypeComparison
public import Erdos1162.TwoQuartetFiveLabel
public import Erdos1162.TwoQuartetRecognition

/-!
# Forward row for two quartet blocks

Assume that for every `δ > 0` the number of subgroups of `S_n` is eventually at most
`2^((1/16 + δ) n²)`. Then `common_cubic_two_quartet_forward_row` gives the forward row for orbits in
the common-cubic two-quartet case, and `two_quartet_forward_row` extends it to `HasTwoQuartetOrbit`,
a marked transitive eight-point orbit with two minimal blocks of four points and component order
divisible by three: for all large `n`, its family ratio is at most `K 2^(-n/256) / n` times the sum
of the total ratios below `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem common_cubic_two_quartet_local_action_forward_row (U : Subgroup (Perm (Fin 8)))
    (hU : HasCommonCubicTwoQuartetLocalAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨ht,x,B,hB,hsize,hblocks,hthree,_,hN,hsame⟩ := hU
  let := ht
  obtain ⟨f,hf⟩ := two_quartet_common_cubic_quotient_has_faithful_five_label_action
    U hB hsize hblocks hthree hsame
  obtain ⟨V,D,hcount⟩ := two_quartet_common_type_cold_quotient_maps_le U hB hsize hblocks hN f hf
  exact eight_weighted_binary_cold_forward_row U V D (Nat.cast_nonneg _) hcount hcoarse

/-- The common-cubic subfamily has an exponential forward row over all
physical marks on both ambient parities. -/
theorem common_cubic_two_quartet_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasCommonCubicTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := {U : Subgroup (Perm (Fin 8)) // HasCommonCubicTwoQuartetLocalAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.val
  choose K hK hrow using fun t : T => common_cubic_two_quartet_local_action_forward_row t.val t.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasCommonCubicTwoQuartetOrbit H}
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

/-- The two-quartet branch of nonbinary width eight has the standard
forward recurrence in both ambient parities. -/
theorem two_quartet_forward_row
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n HasTwoQuartetOrbit ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m :=
  two_quartet_forward_row_of_common_cubic (common_cubic_two_quartet_forward_row hcoarse)

/-- info: 'Erdos1162.two_quartet_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_quartet_forward_row

end Erdos1162

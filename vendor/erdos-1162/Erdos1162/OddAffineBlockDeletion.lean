module

public import Erdos1162.BoundedSemisimpleCover
public import Erdos1162.ComparedOrbitDeletion
public import Erdos1162.OddAffineBlockComparison
public import Erdos1162.StrictWidthQuotientComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Forward rows for odd affine block orbits

Let `U` be transitive with a minimal block of odd size at least five whose component has a
nontrivial abelian normal subgroup. Assume that for every `δ > 0` the subgroup count of `S_n` is
eventually at most `2^((1/16+δ)n²)`. Then `odd_affine_block_local_forward_row` eventually bounds the
family ratio for subgroups inducing `U` by `K·2^(-n/256)/n` times the sum of the total ratios in
smaller degrees, and `bounded_odd_affine_block_forward_row` gives the same form of bound for the
family `HasBoundedOddAffineBlockAction W` of widths below `W`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators IsMulCommutative Pointwise

namespace Erdos1162

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

/-- A marked orbit with an odd affine fibre of degree at least five has an
exponential forward row under the ordinary coarse subgroup bound. -/
theorem odd_affine_block_local_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) [IsPretransitive U (Fin w)] {x : Fin w}
    {B : Set (Fin w)} (hB : IsMinimalBlock U x B) (hOdd : Odd (Nat.card B))
    (hr : 5 ≤ Nat.card B)
    (N : Subgroup (inducedGroup (stabilizer U B) B)) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  obtain ⟨v,L,D,η,hD,hgap,hcount⟩ := odd_affine_block_comparison U hB hOdd hr N hN
  obtain ⟨K,hK,hrow⟩ := strict_width_quotient_comparison_recurrence w v 0 U L D η hD
    (by linarith) (.of_forall fun b J => by simpa only [pow_zero,mul_one] using hcount b J) hcoarse
  refine ⟨K,hK,forward_row_of_strict_quotient_recurrence (Nat.zero_lt_of_lt x.isLt) U hK ?_⟩
  filter_upwards [hrow] with b hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos _).le)
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hrate : (1/64:ℝ) ≤ (((w/2:ℕ):ℝ)/4-η-(v:ℝ)/8)/6 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg (α := ℝ) b)]

/-- The original minimal fibre is an affine block of odd degree at least five. -/
def HasOddAffineBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (ht : IsPretransitive U (Fin w)) (x : Fin w),
    letI := ht
    ∃ B : Set (Fin w), IsMinimalBlock U x B ∧
      Odd (Nat.card B) ∧ 5 ≤ Nat.card B ∧
      ∃ N : Subgroup (inducedGroup (stabilizer U B) B), N.Normal ∧ IsMulCommutative N ∧ N ≠ ⊥

/-- The affine block occurs on an actual marked orbit below the given cutoff. -/
def HasBoundedOddAffineBlockAction (W : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < W ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasOddAffineBlockAction U ∧ ∃ u, InducesLocalAction H u U

/-- The same comparison sums over all actual marked actions below the cutoff. -/
theorem bounded_odd_affine_block_forward_row (W : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedOddAffineBlockAction W) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
  classical
  let T := Σ w : Fin W, {U : Subgroup (Perm (Fin w.val)) // HasOddAffineBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  have hrow (t : T) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (P t) ≤ K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n,totalRatio m := by
    obtain ⟨ht,x,B,hB,hOdd,hr,N,hN,hComm,hNne⟩ := t.2.property
    let := ht
    let := hN
    let := hComm
    exact odd_affine_block_local_forward_row t.2.val hB hOdd hr N hNne hcoarse
  choose K hK hrows using hrow
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrows] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedOddAffineBlockAction W H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ h =>
    Subtype.ext (congrArg (fun t : Σ t : T, Rows t => t.2.val) h)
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

/-- info: 'Erdos1162.bounded_odd_affine_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.bounded_odd_affine_block_forward_row

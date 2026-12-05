module

public import Erdos1162.MinimalBlockDeletion

/-!
# Forward rows for nonabelian minimal block components

`HasNonabelianMinimalBlockAction U` says that a transitive local group has a minimal block whose
induced primitive component has a nonabelian minimal normal subgroup, and
`HasBoundedNonabelianMinimalBlockAction c` marks such an action of width below `c`. Assuming the
coarse count `|Sub(S_n)| ≤ 2^((1/16 + δ) n²)` for every `δ > 0` and all large `n`,
`bounded_nonabelian_minimal_block_forward_row` bounds the family ratio of this family by
`K 2^(-n/256) / n` times the sum of the total ratios in degrees below `n`, for all large `n`.
-/

@[expose] public section

set_option autoImplicit false

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The marked local group has an original minimal block whose primitive
component admits a nonabelian minimal normal subgroup. -/
def HasNonabelianMinimalBlockAction {w : ℕ} (U : Subgroup (Perm (Fin w))) : Prop :=
  ∃ (h : IsPretransitive U (Fin w)) (x : Fin w),
    letI := h
    ∃ (B : Set (Fin w)) (_hB : IsMinimalBlock U x B) (M : Subgroup (inducedGroup (stabilizer U B) B)), M.Normal ∧
      (∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ M → K = ⊥ ∨ K = M) ∧ ¬ IsMulCommutative M

/-- The subgroup has a marked action below the cutoff with a nonabelian
minimal block component. -/
def HasBoundedNonabelianMinimalBlockAction (c : ℕ) {n : ℕ} (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (w : ℕ), w < c ∧ ∃ U : Subgroup (Perm (Fin w)),
    HasNonabelianMinimalBlockAction U ∧ ∃ u, InducesLocalAction H u U

local notation "totalRatio" => fun n : ℕ => subgroupFamilyRatio n (fun _ => True)

private theorem fixed_nonabelian_minimal_block_forward_row {w : ℕ}
    (U : Subgroup (Perm (Fin w))) (hU : HasNonabelianMinimalBlockAction U)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  have hw : 2 ≤ w := by
    obtain ⟨h,x,B,hB,M,hM,hmin,hnc⟩ := hU
    let := h
    have hp : 0 < Nat.card (blockSystem U B) := (by decide : 0 < 2).trans_le hB.two_le_card_blockSystem
    have h := hB.two_le_card.trans (Nat.le_mul_of_pos_right (Nat.card B) hp)
    rw [hB.card_mul_card_blockSystem,Nat.card_fin] at h
    exact h
  obtain ⟨v,hv⟩ : ∃ v : ℕ, w = v+2 := ⟨w-2,by omega⟩
  subst w
  obtain ⟨h,x,B,hB,M,hM,hmin,hnc⟩ := hU
  let := h
  let := hM
  exact original_minimal_block_nonaffine_forward_row U hB M hmin hnc hcoarse

/-- Both possible compression kernels in the nonabelian component row
are accounted for when summing the fixed local counts below a cutoff. -/
theorem bounded_nonabelian_minimal_block_forward_row (c : ℕ)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (HasBoundedNonabelianMinimalBlockAction c) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n * ∑ m ∈ Finset.range n, totalRatio m := by
  classical
  let T := Σ w : Fin c, {U : Subgroup (Perm (Fin w.val)) // HasNonabelianMinimalBlockAction U}
  let : Fintype T := Fintype.ofFinite _
  let P (t : T) {n : ℕ} (H : Subgroup (Perm (Fin n))) := ∃ u, InducesLocalAction H u t.2.val
  choose K hK hrow using fun t : T => fixed_nonabelian_minimal_block_forward_row t.2.val t.2.property hcoarse
  refine ⟨∑ t, K t,Finset.sum_nonneg (fun t _ => hK t),?_⟩
  filter_upwards [Filter.eventually_all.mpr hrow] with n hn
  let Src := {H : Subgroup (Perm (Fin n)) // HasBoundedNonabelianMinimalBlockAction c H}
  let Rows (t : T) := {H : Subgroup (Perm (Fin n)) // P t H}
  have hmark (H : Src) : ∃ t : T, P t H.val := by
    obtain ⟨w,hw,U,hU,u,hu⟩ := H.property
    exact ⟨⟨⟨w,hw⟩,⟨U,hU⟩⟩,u,hu⟩
  let mark (H : Src) : Σ t : T, Rows t := ⟨(hmark H).choose,H.val,(hmark H).choose_spec⟩
  have hi : Function.Injective mark := fun _ _ he =>
    Subtype.ext (congrArg (fun x : Σ t : T, Rows t => x.2.val) he)
  have hcount := Nat.card_le_card_of_injective mark hi
  rw [Nat.card_sigma] at hcount
  have hreal : (Nat.card Src:ℝ) ≤ ∑ t, (Nat.card (Rows t):ℝ) := by exact_mod_cast hcount
  rw [subgroupFamilyRatio]
  apply (div_le_div_of_nonneg_right hreal (subgroupCountBenchmark_pos n).le).trans
  rw [Finset.sum_div]
  simp only [subgroupFamilyRatio] at hn
  apply (Finset.sum_le_sum (fun t _ => hn t)).trans_eq
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.sum_mul]
  rfl

/-- info: 'Erdos1162.bounded_nonabelian_minimal_block_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bounded_nonabelian_minimal_block_forward_row

end Erdos1162

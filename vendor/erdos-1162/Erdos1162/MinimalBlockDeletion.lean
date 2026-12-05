module

public import Erdos1162.MinimalBlock
public import Erdos1162.NonaffineBlockDeletion

/-!
# Forward row for nonaffine minimal blocks

For a transitive `U` on `v + 2` points with a minimal block on which the block stabilizer induces a
group with a noncommutative minimal normal subgroup, `original_minimal_block_nonaffine_forward_row`
shows, under the coarse count `|Sub(S_n)| ≤ 2^{(1/16+δ)n²}` eventually for every `δ > 0`, that for
all large `n` the subgroups inducing `U` have family ratio at most `K·2^{-n/256}/n` times the sum of
earlier total ratios.
-/

public section

open Equiv Filter MulAction
open scoped BigOperators Pointwise

namespace Erdos1162

/-- The actual primitive image of the stabilizer of a minimal block gives
the forward deletion row when it has a nonabelian minimal normal subgroup. -/
theorem original_minimal_block_nonaffine_forward_row {v : ℕ}
    (U : Subgroup (Perm (Fin (v+2)))) [IsPretransitive U (Fin (v+2))]
    {x : Fin (v+2)} {B : Set (Fin (v+2))} (hB : IsMinimalBlock U x B)
    (S : Subgroup (inducedGroup (stabilizer U B) B)) [S.Normal]
    (hmin : ∀ K : Subgroup (inducedGroup (stabilizer U B) B), K.Normal → K ≤ S → K = ⊥ ∨ K = S)
    (hnc : ¬ IsMulCommutative S)
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => ∃ u, InducesLocalAction H u U) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  let C := hB.canonicalLabelling
  have he : C.blockMap ⁻¹' {C.baseLabel} = B := C.baseBlock_eq_preimage.symm
  have h := nonaffine_original_block_forward_row U C.blockMap (map_smul C.blockMap) C.baseLabel
    (he.symm ▸ hB.two_le_card) hB.two_le_card_blockSystem
  rw [he] at h
  exact h S hB.isPreprimitive_inducedGroup hmin hnc hcoarse

/-- info: 'Erdos1162.original_minimal_block_nonaffine_forward_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms original_minimal_block_nonaffine_forward_row

end Erdos1162

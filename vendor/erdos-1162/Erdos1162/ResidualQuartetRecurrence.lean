module

public import Erdos1162.FourQuartetClosure
public import Erdos1162.SixQuartetDeletion
public import Erdos1162.ThreeQuartetDeletion
import Mathlib.Tactic.Ring

/-!
# Forward row for three, four and six quartet blocks

Combines `three_quartet_recurrence`, `four_quartet_recurrence` and `six_quartet_recurrence` into
`residual_quartet_recurrence`. Assuming that for every `δ > 0` the number of subgroups of `S_n` is
eventually at most `2^((1/16 + δ) n²)`, it gives `K ≥ 0` such that, for all large `n`, the subgroups
of `S_n` with a marked orbit of three, four or six minimal blocks of four points have family ratio
at most `K 2^(-n/256) / n` times the sum of the total ratios in degrees below `n`.
-/

public section

set_option autoImplicit false

open Equiv Filter
open scoped BigOperators

namespace Erdos1162

/-- One forward bound for the three remaining minimal quartet widths,
with the same benchmark and original ambient labels throughout. -/
theorem residual_quartet_recurrence
    (hcoarse : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))):ℝ) ≤ (2:ℝ)^((1/16+δ)*(n:ℝ)^2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      subgroupFamilyRatio n (fun H => HasThreeQuartetOrbit H ∨ HasFourQuartetOrbit H ∨
        HasSixQuartetOrbit H) ≤
        K*(2:ℝ)^(-(1/256:ℝ)*n)/n *
          ∑ m ∈ Finset.range n, subgroupFamilyRatio m (fun _ => True) := by
  obtain ⟨K₃,hK₃,h₃⟩ := three_quartet_recurrence
  obtain ⟨K₄,hK₄,h₄⟩ := four_quartet_recurrence hcoarse
  obtain ⟨K₆,hK₆,h₆⟩ := six_quartet_recurrence
  refine ⟨K₃+(K₄+K₆),add_nonneg hK₃ (add_nonneg hK₄ hK₆),?_⟩
  filter_upwards [h₃,h₄,h₆] with n hn₃ hn₄ hn₆
  have hu (P Q : Subgroup (Perm (Fin n)) → Prop) :
      subgroupFamilyRatio n (fun H => P H ∨ Q H) ≤
        subgroupFamilyRatio n P + subgroupFamilyRatio n Q := by
    rw [← familyRatio_split n (fun H => P H ∨ Q H) P]
    exact add_le_add (familyRatio_mono n fun _ h => h.2)
      (familyRatio_mono n fun _ h => h.1.resolve_left h.2)
  refine ((hu HasThreeQuartetOrbit (fun H => HasFourQuartetOrbit H ∨ HasSixQuartetOrbit H)).trans
    (add_le_add hn₃ ((hu HasFourQuartetOrbit HasSixQuartetOrbit).trans
      (add_le_add hn₄ hn₆)))).trans_eq ?_
  ring

end Erdos1162

/-- info: 'Erdos1162.residual_quartet_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1162.residual_quartet_recurrence

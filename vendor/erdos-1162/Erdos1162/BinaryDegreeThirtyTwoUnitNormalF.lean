module

public import Erdos1162.BinaryDegreeThirtyTwoHeadFourTopFiveNormalF
public import Erdos1162.BinaryDegreeThirtyTwoHeadThreeTopSixNormalF
public import Erdos1162.BinaryElementaryTopNormalF32
public import Erdos1162.QuotientLogarithmBounds
import Mathlib.Tactic.NormNum

/-!
# Coefficient-one Normal-F for degree-thirty-two excess one

`degreeThirtyTwo_excess_one_normalF` gives `HasUnitWitness N` for every nonabelian rank-preserving
quotient of a transitive 2-group of degree 32 with excess one. The file defines
`ExcessTwoQuotientLogBoundAtDegreeThirtyTwo`, the five-quarters bound under excess two, and shows
that it implies `QuotientLogBoundAtDegree 32` (`normalFTarget_degree_thirty_two_of_excess_two`).
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1162.BinaryNormalF

/-- The coefficient-one Normal-F bound holds for all original excess-one
binary actions on thirty-two points and their rank-preserving quotients. -/
theorem degreeThirtyTwo_excess_one_normalF
    (G : Subgroup (Perm (Fin 32))) (hG : IsPGroup 2 G)
    (htrans : ∀ x y : Fin 32, ∃ g : G, g.val x = y) (hexcess : HasExcess G 32 1)
    (N : Subgroup G) [N.Normal] (hquot : Group.rank (G ⧸ N) = Group.rank G)
    (hnonab : ¬ ∀ a b : G ⧸ N, a*b=b*a) : HasUnitWitness N :=
  hasUnitWitness_of_excess_one degreeThirtyTwo_elementary_rank_nine_normalF
    degreeThirtyTwo_head_four_top_six_normalF degreeThirtyTwo_head_three_top_six_normalF
    degreeThirtyTwo_head_four_top_five_normalF excessClassificationAtDegree_thirtyTwo
    G hG ⟨htrans⟩ hexcess N hquot hnonab

/-- The coefficient-five-quarters quotient bound under excess two at degree thirty-two. -/
def ExcessTwoQuotientLogBoundAtDegreeThirtyTwo : Prop :=
  ∀ (G : Subgroup (Perm (Fin 32))), IsPGroup 2 G →
    (∀ x y : Fin 32, ∃ g : G, g.val x = y) → HasExcess G 32 2 →
    ∀ (N : Subgroup G) [N.Normal], (¬ ∀ a b : G ⧸ N, a*b=b*a) →
      HasQuotientLogBound (G ⧸ N) (5/4) 16 8

/-- The degree-thirty-two Normal-F target follows from its excess-two case. -/
theorem normalFTarget_degree_thirty_two_of_excess_two
    (hTwo : ExcessTwoQuotientLogBoundAtDegreeThirtyTwo) : QuotientLogBoundAtDegree 32 := by
  intro G hG htrans i hi hexcess N hN hnonab hquot
  let : N.Normal := hN
  have hHalf : ((32 : ℕ) : ℝ)/2 = 16 := by norm_num
  have hQuarter : ((32 : ℕ) : ℝ)/4 = 8 := by norm_num
  rcases hi with rfl | rfl
  · have h := degreeThirtyTwo_excess_one_normalF G hG htrans hexcess N (hquot rfl) hnonab
    rw [HasUnitWitness] at h
    obtain ⟨V,hV,hC,hZ⟩ := h
    exact ⟨V,1,hV,Or.inr (Or.inl ⟨rfl,rfl⟩),by rw [hHalf,one_mul]; exact hC,by rw [hQuarter]; exact hZ⟩
  · obtain ⟨V,hV,hC,hZ⟩ := hTwo G hG htrans hexcess N hnonab
    exact ⟨V,5/4,hV,Or.inr (Or.inr ⟨rfl,rfl⟩),by rw [hHalf]; exact hC,by rw [hQuarter]; exact hZ⟩

/-- info: 'Erdos1162.BinaryNormalF.degreeThirtyTwo_excess_one_normalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms degreeThirtyTwo_excess_one_normalF

end Erdos1162.BinaryNormalF

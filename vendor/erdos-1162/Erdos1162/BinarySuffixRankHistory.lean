module

public import Erdos1162.BinarySuffixRank
public import Erdos1162.BinaryPositiveHistory
import Mathlib.Tactic

/-!
# Suffix rank budgets for literal normal word histories

For a chain system of transitive 2-groups of positive degrees with normal initial terms,
`literalSuffixRankBudget_of_prices` derives the rank budget for each literal suffix image from the
proper-normal price on the later factors modulo their current tail normals.
`literalSuffixRankBudget_three` gives this budget with coefficient `3`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Erdos1162.ActualNormalWordHistory

open BinaryPositiveEpimorphism

/-- Build the adapted tail and rank estimate for every literal suffix image
using the proper-normal price on its original physical actions. -/
theorem literalSuffixRankBudget_of_prices {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (hpos : ∀ i, 0 < n i)
    (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) (e : ℝ)
    (hprice :
      let Ns := currentTailNormals (fun i => ↥(U i)) R hR
      let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
      let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
      DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) e) :
    LiteralSuffixRankBudget n U R hR e := by
  classical
  let F := fun i => ↥(U i)
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
  let β := coordinateQuotientHom Ns
  let q (i : Fin t) := QuotientGroup.mk' (Ns i).val
  have hq (i : Fin t) : Function.Surjective (q i) := QuotientGroup.mk'_surjective (Ns i).val
  intro J
  let A := J.val.map β
  have hfull (i : Fin t) : Function.Surjective (fun a : A => a.val i) := by
    intro y
    obtain ⟨x,rfl⟩ := hq i y
    obtain ⟨v,hv⟩ := J.property.choose i x
    refine ⟨⟨β v.val,Subgroup.mem_map_of_mem β v.property⟩,?_⟩
    change coordinateQuotientHom Ns v.val i = q i x
    rw [coordinateQuotientHom_apply]
    exact congrArg (q i) hv
  exact exists_tail_rank_budget W (fun i => n i.succ) (fun i => hpos i.succ)
    (fun i => U i.succ) (fun i => hU i.succ) (fun i => htrans i.succ) q hq A hfull e hprice

/-- For coefficient three the proper-normal classification is unnecessary. -/
theorem literalSuffixRankBudget_three {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (hpos : ∀ i, 0 < n i)
    (hU : ∀ i, IsPGroup 2 (U i)) (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) :
    LiteralSuffixRankBudget n U R hR 3 := by
  apply literalSuffixRankBudget_of_prices n U R hR hpos hU htrans 3
  let Ns := currentTailNormals (fun i => ↥(U i)) R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
  change DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) 3
  exact dependentProperPrice_three W (fun i => n i.succ) (fun i => hpos i.succ)
    (fun i => U i.succ) (fun i => hU i.succ) (fun i => htrans i.succ)

/-- info: 'Erdos1162.ActualNormalWordHistory.literalSuffixRankBudget_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms literalSuffixRankBudget_three

end Erdos1162.ActualNormalWordHistory

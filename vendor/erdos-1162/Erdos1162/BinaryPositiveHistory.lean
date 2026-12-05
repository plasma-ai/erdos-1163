module

public import Erdos1162.DerivedSuffixNormalBudget
public import Erdos1162.ActualFixedHistoryCount
public import Erdos1162.PermutationSylow
import Mathlib.Tactic.Ring

/-!
# Fixed-history positive input from bounded epimorphism counts

For a chain system with normal initial terms on transitive 2-groups of degrees `n i ≤ C` with
`∑ i, n i ≤ B`, assume a normal subgroup `F` of the first quotient and a real `e` satisfy
`e * centralizerLog F + commutatorLog F ≤ (n 0)/2` and `centralizerLog F ≤ (n 0)/4`. Assuming
`LiteralSuffixRankBudget` for the same `e` gives the positive epimorphism bound with factor
`surjCountFactor C B` (`positiveEpiBound_of_literalSuffixBudgets`). The factor can be enlarged to
`(B+2)^(surjCountExponent C)` (`positiveEpiBound_polynomial`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Classical BigOperators

namespace Erdos1162.ActualNormalWordHistory

open BinaryPositiveEpimorphism

/-- Each literal suffix image has a full projected tail with the required
ordinary rank bound. Its remaining normal-generator bound is derived below. -/
def LiteralSuffixRankBudget {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (e : ℝ) : Prop :=
  let F := fun i => ↥(U i)
  let Ns := currentTailNormals F R hR
  let (i : Fin t) : (Ns i).val.Normal := (Ns i).property
  let W := fun i : Fin t => (TailFactors F i) ⧸ (Ns i).val
  ∀ J : canonicalFibre (TailFactors F) (suffixChainSystem F R),
    let A := J.val.map (coordinateQuotientHom Ns)
    ∃ T : Finset (Fin t), Function.Surjective (finsetRestrictHom W A T) ∧
      let b₃ := dependentWidth W (fun i : Fin t => n i.succ) T
      let b₄ := (∑ i : Fin t, n i.succ) - b₃
      (Group.rank A : ℝ) ≤ e * (b₃ : ℝ) / 4 + (b₄ : ℝ) / 2

private theorem card_binary_quotient_le_pow {m : ℕ} (P : Subgroup (Equiv.Perm (Fin m)))
    (hP : IsPGroup 2 P) (N : Subgroup P) [N.Normal] : Nat.card (P ⧸ N) ≤ 2 ^ m := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T, hT⟩ := hP.exists_le_sylow
  exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)).trans
    ((Subgroup.card_le_of_le hT).trans (card_permutation_sylow_le_two_pow m 2 T))

/-- The genuine bounded-target epimorphism estimate supplies the fixed-history
positive input for every literal normalized suffix. -/
theorem positiveEpiBound_of_literalSuffixBudgets {t : ℕ} (n : Fin (t+1) → ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (R : ChainSystem (fun i => ↥(U i)))
    (hR : ∀ i, (R.chain i 0).Normal) (C B : ℕ)
    (hcut : ∀ i, n i ≤ C) (hU : ∀ i, IsPGroup 2 (U i))
    (htrans : ∀ i, MulAction.IsPretransitive (U i) (Fin (n i))) (hB : (∑ i, n i) ≤ B) :
    let : (R.chain 0 0).Normal := hR 0
    ∀ (QF : Subgroup (U 0 ⧸ R.chain 0 0)) [QF.Normal] (e : ℝ),
      e * centralizerLog QF + commutatorLog QF ≤ (n 0 : ℝ) / 2 →
      centralizerLog QF ≤ (n 0 : ℝ) / 4 → LiteralSuffixRankBudget n U R hR e →
      PositiveEpiBound (fun i => ↥(U i)) n R hR (surjCountFactor C B) := by
  dsimp only
  intro QF _ e hexcess hzcap hsuffix
  let F := fun i => ↥(U i)
  let N₀ := R.chain 0 0
  let : N₀.Normal := hR 0
  let Ns := currentTailNormals F R hR
  let (i : Fin t) : (Ns i).val.Normal := (Ns i).property
  let W := fun i : Fin t => (TailFactors F i) ⧸ (Ns i).val
  let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
  let β := coordinateQuotientHom Ns
  change ∀ J : S, (Nat.card {f : J.val.map β →* U 0 ⧸ N₀ // Function.Surjective f} : ℝ) ≤
    surjCountFactor C B * (2 : ℝ) ^ (quadraticCost n - quadraticCost (fun i : Fin t => n i.succ))
  intro J
  let A := J.val.map β
  obtain ⟨T, hT, hsource⟩ := hsuffix J
  let b₃ := dependentWidth W (fun i : Fin t => n i.succ) T
  let total := ∑ i : Fin t, n i.succ
  let b₄ := total - b₃
  let d := b₃ / 4
  have hb : b₃ ≤ total := dependentWidth_le_total W _ T
  have hwidth : (b₃ : ℝ) + (b₄ : ℝ) = ∑ i : Fin t, (n i.succ : ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hb
  have hnormal : (d : ℝ) ≤ (b₃ : ℝ) / 4 := Nat.cast_div_le
  let q (i : Fin t) := QuotientGroup.mk' (Ns i).val
  have hq (i : Fin t) : Function.Surjective (q i) := QuotientGroup.mk'_surjective (Ns i).val
  have hfull (i : Fin t) : Function.Surjective (fun a : A => a.val i) := by
    intro y
    obtain ⟨x, rfl⟩ := hq i y
    obtain ⟨v, hv⟩ := J.property.choose i x
    refine ⟨⟨β v.val, Subgroup.mem_map_of_mem β v.property⟩, ?_⟩
    change β v.val i = q i x
    rw [coordinateQuotientHom_apply]
    exact congrArg (q i) hv
  have hd (N : Subgroup A) (hN : N.Normal)
      (hker : N ≤ commutator A ⊓ (finsetRestrictHom W A T).ker) : normalGenerationNumber N ≤ d := by
    let : N.Normal := hN
    exact derived_tail_normalGen_le_quarter W (fun i : Fin t => n i.succ) (fun i => U i.succ)
      (fun i => hU i.succ) (fun i => htrans i.succ) q hq A hfull T N hker
  have hW (i : Fin t) : IsPGroup 2 (W i) := (hU i.succ).to_quotient (Ns i).val
  have horder (i : Fin t) : Nat.card (W i) ≤ 2 ^ n i.succ :=
    card_binary_quotient_le_pow (U i.succ) (hU i.succ) (Ns i).val
  have hQ : IsPGroup 2 (U 0 ⧸ N₀) := (hU 0).to_quotient N₀
  have hQcard : Nat.card (U 0 ⧸ N₀) ≤ 2 ^ C :=
    (card_binary_quotient_le_pow (U 0) (hU 0) N₀).trans (Nat.pow_le_pow_right (by decide) (hcut 0))
  have hBTail : (∑ i : Fin t, n i.succ) ≤ B := by
    rw [Fin.sum_univ_succ] at hB
    omega
  have hc := card_surjective_subgroup_le_reserve W (fun i : Fin t => n i.succ) hW horder
    A T hT hQ QF C B d hBTail (fun i => hcut i.succ) hQcard hd
    (Nat.cast_nonneg b₃) (Nat.cast_nonneg b₄) hwidth hexcess hzcap hsource hnormal
  have he : quadraticCost n - quadraticCost (fun i : Fin t => n i.succ) =
      (((∑ i : Fin t, (n i.succ : ℝ)) + (n 0 : ℝ)) ^ 2 / 16) -
        (∑ i : Fin t, (n i.succ : ℝ)) ^ 2 / 16 := by
    unfold quadraticCost
    rw [Fin.sum_univ_succ]
    push_cast
    ring
  rwa [he]

/-- Put the local positive bound into the polynomial form of the canonical
history endpoint. -/
theorem positiveEpiBound_polynomial {t : ℕ} (F : Fin (t+1) → Type)
    [∀ i, Group (F i)] [∀ i, Finite (F i)]
    (n : Fin (t+1) → ℕ) (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) (C B : ℕ)
    (hE : PositiveEpiBound F n R hR (surjCountFactor C B)) :
    PositiveEpiBound F n R hR (((B : ℝ) + 2) ^ (surjCountExponent C : ℝ)) := by
  intro J
  exact (hE J).trans (mul_le_mul_of_nonneg_right (surjCountFactor_le_rpow C B) (by positivity))

end Erdos1162.ActualNormalWordHistory

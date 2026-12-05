module

public import Erdos1162.CanonicalBinaryHistoryClosure
public import Erdos1162.PriorityQuotientBounds
public import Erdos1162.BinaryPositiveSmallDegrees
public import Erdos1162.BinarySuffixRankHistory
public import Erdos1162.BinaryFiveQuarterSourceRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Binary local word counts from the excess classifications

Defines `DegreeSixteenExcessTwoProperPrice`: in a transitive 2-group of degree sixteen with excess
two, every proper normal subgroup has normal generation number at most five. From the excess
classification and the quotient log bound at every degree above two together with this price,
`binary_chosen_local_count_of_classifications` gives `BinaryChosenLocalCount` and
`canonical_binary_fixed_word_of_classifications` gives `CanonicalBinaryFixedWordBound`.
`canonical_binary_fixed_word_of_remaining_cells` reduces the hypotheses to degrees sixteen and
thirty-two and the quarter bound in degrees at least 64.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Equiv
open scoped Classical BigOperators

namespace Erdos1162.BinaryChosenLocalClassification

open BinaryNormalF BinaryPositiveEpimorphism ActualNormalWordHistory

/-- The additional proper-normal price needed at the degree-sixteen
excess-two cell. -/
def DegreeSixteenExcessTwoProperPrice : Prop :=
  ∀ (G : Subgroup (Perm (Fin 16))), IsPGroup 2 G →
    (∀ x y : Fin 16, ∃ g : G, g.val x = y) → HasExcess G 16 2 →
    ∀ M : Subgroup G, M.Normal → M ≠ ⊤ → normalGenerationNumber M ≤ 5

private theorem proper_normal_quarter_of_no_excess_two
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    {n : ℕ} (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (hno : ¬ HasExcess G n 2)
    (M : Subgroup G) [M.Normal] (hproper : M ≠ ⊤) :
    (normalGenerationNumber M : ℝ) ≤ (n : ℝ) / 4 := by
  by_cases hn : 2 < n
  · by_contra! hhigh
    obtain ⟨i, hi, hE, _, hwhole, _⟩ := hprofile n hn G hG
      (fun x y => MulAction.exists_smul_eq G x y) ⟨M, inferInstance, hhigh⟩
    have hOne : i = 1 := hi.resolve_right fun ht => hno (ht ▸ hE)
    exact hproper (hwhole hOne M inferInstance hhigh)
  · exact smallBinary_proper_normal_price_quarter (by omega) G hG M hproper (fun _ => hno)

private theorem proper_normal_price_sixteen
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) {n : ℕ} (hn : n = 16)
    (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (M : Subgroup G) [M.Normal] (hproper : M ≠ ⊤) :
    normalGenerationNumber M ≤ 5 := by
  subst n
  by_cases hEx : HasExcess G 16 2
  · exact hproper16 G hG (fun x y => MulAction.exists_smul_eq G x y) hEx M inferInstance hproper
  · have h := proper_normal_quarter_of_no_excess_two hprofile G hG hEx M hproper
    norm_num at h
    omega

private theorem normal_price_quarter_add_two
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    {n : ℕ} (hn : 2 < n) (G : Subgroup (Perm (Fin n))) (hG : IsPGroup 2 G)
    [MulAction.IsPretransitive G (Fin n)] (M : Subgroup G) [M.Normal] :
    (normalGenerationNumber M : ℝ) ≤ (n : ℝ) / 4 + 2 := by
  by_cases hhigh : (n : ℝ) / 4 < normalGenerationNumber M
  · obtain ⟨i, hi, hE, _, _, _⟩ := hprofile n hn G hG
      (fun x y => MulAction.exists_smul_eq G x y) ⟨M, inferInstance, hhigh⟩
    have h := hE.2 M inferInstance
    rcases hi with rfl | rfl <;> norm_num at h <;> linarith
  · linarith only [le_of_not_gt hhigh]

/-- The exact original excess profile, the normal-target packets and one
proper-normal price give the local word-count dichotomy. -/
theorem binary_chosen_local_count_of_classifications (C : ℕ)
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (hNormalF : ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) :
    BinaryChosenLocalCount C (surjCountExponent C : ℝ) := by
  intro B t n U R hR hchosen hpos hcut hU htrans hB
  let F := fun i => ↥(U i)
  let hR₀ (i : Fin (t+1)) := hR i 0
  let N := currentNormals F R hR₀
  let (i : Fin (t+1)) : (N i).val.Normal := (N i).property
  let Ns := currentTailNormals F R hR₀
  let (i : Fin t) : (Ns i).val.Normal := (Ns i).property
  let W := fun i : Fin t => U i.succ ⧸ (Ns i).val
  let p := Erdos1162.priority (n 0) (U 0) (N 0)
  have hmax (i : Fin (t+1)) : Erdos1162.priority (n i) (U i) (N i) ≤ p := by
    exact hchosen.maximal 0 i (Nat.zero_le _)
  have hThree : p ≤ 3 := priority_le_three (N 0).val
  have hpre (i : Fin (t+1)) : MulAction.IsPretransitive (U i) (Fin (n i)) := ⟨htrans i⟩
  have finish (e : ℝ) (hs : LiteralSuffixRankBudget n U R hR₀ e)
      (hT : HasQuotientLogBound (U 0 ⧸ (N 0).val) e ((n 0 : ℝ) / 2) ((n 0 : ℝ) / 4)) :
      PositiveEpiBound F n R hR₀ (((B : ℝ) + 2) ^ (surjCountExponent C : ℝ)) := by
    obtain ⟨QF, hQF, hc, hz⟩ := hT
    let : QF.Normal := hQF
    have hE := positiveEpiBound_of_literalSuffixBudgets n U R hR₀ C B hcut hU hpre hB
      QF e (by simpa only [add_comm] using hc) hz hs
    exact positiveEpiBound_polynomial F n R hR₀ C B hE
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hcases with hzero | hone | htwo | hthree
  · left
    intro i M hM
    have hp : Erdos1162.priority (n i.val) (U i.val) (N i.val) = 0 := by
      have h := hmax i.val
      omega
    let : M.Normal := hM
    exact normalGenerationNumber_le_of_priority_zero (hU i.val) (htrans i.val) (hprofile (n i.val))
      (N i.val).val hp (fun h => i.property h.is_comm.comm) M
  · right
    have hT := quotientLogBound_of_priority_one (hU 0) (htrans 0) (hprofile (n 0))
      (hNormalF (n 0)) (N 0).val hone
    apply finish 1 ?_ hT
    apply literalSuffixRankBudget_of_prices n U R hR₀ hpos hU hpre 1
    change DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) 1
    intro i hna M hM hproper
    let : M.Normal := hM
    let : MulAction.IsPretransitive (U i.succ) (Fin (n i.succ)) := hpre i.succ
    have hno : ¬ HasExcess (U i.succ) (n i.succ) 2 := by
      intro hE
      have hQ : ¬ IsMulCommutative (U i.succ ⧸ (N i.succ).val) := fun h => hna h.is_comm.comm
      have hp : 2 ≤ Erdos1162.priority (n i.succ) (U i.succ) (N i.succ) := by
        by_cases h8 : n i.succ = 8
        · rw [(priority_eq_three_iff (N i.succ).val).mpr ⟨hQ, h8, hE⟩]
          decide
        · rw [(priority_eq_two_iff (N i.succ).val).mpr ⟨hQ, h8, hE⟩]
      have h := hmax i.succ
      omega
    simpa only [one_mul] using proper_normal_quarter_of_no_excess_two hprofile (U i.succ)
      (hU i.succ) hno M hproper
  · right
    have hT := quotientLogBound_of_priority_two (hU 0) (htrans 0) (hNormalF (n 0)) (N 0).val htwo
    apply finish (5/4) ?_ hT
    apply literalSuffixRankBudget_of_prices n U R hR₀ hpos hU hpre (5/4)
    change DependentProperPrice W (fun i => n i.succ) (fun i => U i.succ) (5/4)
    apply dependentProperPrice_fiveQuarters W (fun i => n i.succ) (fun i => U i.succ)
      (fun i => hpos i.succ) (fun i => hU i.succ) (fun i => hpre i.succ)
    · intro i hna hE
      have hp : Erdos1162.priority (n i.succ) (U i.succ) (N i.succ) = 3 :=
        (priority_eq_three_iff (N i.succ).val).mpr ⟨fun h => hna h.is_comm.comm, hE.2, hE.1⟩
      have h := hmax i.succ
      omega
    · intro i hi M hM hproper
      let : M.Normal := hM
      let : MulAction.IsPretransitive (U i.succ) (Fin (n i.succ)) := hpre i.succ
      exact proper_normal_price_sixteen hprofile hproper16 hi (U i.succ) (hU i.succ) M hproper
    · intro i hi M hM
      let : M.Normal := hM
      let : MulAction.IsPretransitive (U i.succ) (Fin (n i.succ)) := hpre i.succ
      exact normal_price_quarter_add_two hprofile (by omega) (U i.succ) (hU i.succ) M
  · right
    have htrans' (x y : Fin (n 0)) : ∃ g ∈ U 0, g x = y := by
      obtain ⟨g, hg⟩ := htrans 0 x y
      exact ⟨g.val, g.property, hg⟩
    obtain ⟨hc, hz⟩ := commutatorLog_add_three_mul_centralizerLog_le_of_priority_eq_three
      (hU 0) htrans' (N 0).val hthree
    exact finish 3 (literalSuffixRankBudget_three n U R hR₀ hpos hU hpre) ⟨⊤, inferInstance, hc, hz⟩

/-- The bounded canonical word count with only the original classification
claims and the degree-sixteen proper-normal cell as premises. -/
theorem canonical_binary_fixed_word_of_classifications (C : ℕ)
    (hprofile : ∀ n : ℕ, 2 < n → ExcessClassificationAtDegree n)
    (hNormalF : ∀ n : ℕ, 2 < n → QuotientLogBoundAtDegree n)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) :=
  canonical_binary_fixed_word_of_local_count (Nat.cast_nonneg _) <|
    binary_chosen_local_count_of_classifications C hprofile hNormalF hproper16

/-- The degree-four and degree-eight cases are covered by the checked
classification tables. The large-degree input is the quarter bound. -/
theorem canonical_binary_fixed_word_of_remaining_cells (C : ℕ)
    (h16 : ExcessClassificationAtDegree 16) (h32 : ExcessClassificationAtDegree 32)
    (hlarge : ∀ n : ℕ, 64 ≤ n → ∀ (G : Subgroup (Perm (Fin n))), IsPGroup 2 G →
      (∀ x y : Fin n, ∃ g : G, g.val x = y) →
      ∀ N : Subgroup G, N.Normal → normalGenerationNumber N ≤ n/4)
    (hF16 : QuotientLogBoundAtDegree 16) (hF32 : QuotientLogBoundAtDegree 32)
    (hproper16 : DegreeSixteenExcessTwoProperPrice) :
    CanonicalBinaryFixedWordBound C
      ((surjCountExponent C : ℝ) + (3+2^(2^C)+C^2 : ℕ) + ((2^C.factorial : ℕ)+1)) := by
  have hprofile := excessProfile_of_remaining_degrees h16 h32 hlarge
  intro t
  exact @canonical_binary_fixed_word_of_classifications C hprofile
    (normalFTarget_of_remaining_cells hprofile hF16 hF32) hproper16 t

end Erdos1162.BinaryChosenLocalClassification

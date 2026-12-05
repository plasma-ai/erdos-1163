module

public import Erdos1162.ActualNormalWordStep
public import Erdos1162.BinaryQuotientCaseIWord
import Mathlib.Tactic

/-!
# Terminal Case I for a fixed normal word history

A canonical fibre with normal initial chain terms embeds in the subdirect subgroups of the product
of the current coordinate quotients. Suppose the columns are permutation 2-groups of degrees
`0 < n i ≤ C`, and every normal subgroup of each nonabelian quotient column has normal generation
number at most `n i / 4`, as required by `TerminalCaseI`. With `b = Σ i, n i`, `card_history_caseI`
bounds the fibre size by `2^(b²/16 + (3 + 2^(2^C) + C²) b log₂(b+2))`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory


variable {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

/-- The current normal chains determine all coordinate quotients, including the head. -/
def currentNormals (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) :
    ∀ i, {N : Subgroup (F i) // N.Normal} := fun i => ⟨R.chain i 0,hR i⟩

/-- The original subgroup is recovered from its current quotient image
because the entire coordinate kernel lies in every member of the fibre. -/
theorem card_fibre_le_quotient_word (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) :
    let : ∀ i, (R.chain i 0).Normal := hR
    Nat.card (canonicalFibre F R) ≤ Nat.card (SubdirectFamily (fun i => F i ⧸ R.chain i 0)) := by
  classical
  let N := currentNormals F R hR
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  let Q := fun i => F i ⧸ (N i).val
  let P : (∀ i, F i) →* (∀ i, Q i) := coordinateQuotientHom N
  let code (J : canonicalFibre F R) : SubdirectFamily Q := by
    refine ⟨J.val.map P,?_⟩
    intro i y
    obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective (N i).val y
    obtain ⟨g,hg⟩ := J.property.choose i x
    refine ⟨⟨P g.val,Subgroup.mem_map_of_mem P g.property⟩,?_⟩
    change P g.val i = y
    change (coordinateQuotientHom N) g.val i = y
    rw [coordinateQuotientHom_apply]
    change g.val i = x at hg
    rw [hg,hx]
  have hker (J : canonicalFibre F R) : P.ker ≤ J.val := by
    intro x hx
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    let H : SubdirectFamily F := ⟨J.val,J.property.choose⟩
    have hH : historyChainSystem F H 1 = R := J.property.choose_spec
    apply (mem_isolated_full F H i (x i)).mp
    change x i ∈ (historyChainSystem F H 1).chain i 0
    rw [hH]
    have he : P x i = 1 := congrFun (MonoidHom.mem_ker.mp hx) i
    change (coordinateQuotientHom N) x i = 1 at he
    rw [coordinateQuotientHom_apply] at he
    exact (QuotientGroup.eq_one_iff (x i)).mp he
  apply Nat.card_le_card_of_injective code
  intro J K h
  exact Subtype.ext (Subgroup.map_injective_of_ker_le P (hker J) (hker K) (congrArg Subtype.val h))

/-- The terminal condition at the current quotient word. -/
def TerminalCaseI (n : Fin (t+1) → ℕ) (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) : Prop :=
  let : ∀ i, (R.chain i 0).Normal := hR
  let Q := fun i => F i ⧸ R.chain i 0
  ∀ (i : AbelianQuotientWord.NonabelianIndex Q) (N : Subgroup (Q i.val)), N.Normal →
    (normalGenerationNumber N : ℝ) ≤ (n i.val : ℝ) / 4

/-- The established terminal Case I count applies to the injective quotient image of the fibre. -/
theorem card_history_caseI (n : Fin (t+1) → ℕ) (C : ℕ)
    (U : ∀ i, Subgroup (Equiv.Perm (Fin (n i)))) (hU : ∀ i, IsPGroup 2 (U i))
    (hpos : ∀ i, 0 < n i) (hcut : ∀ i, n i ≤ C)
    (R : ChainSystem (fun i => ↥(U i))) (hR : ∀ i, (R.chain i 0).Normal)
    (hI : TerminalCaseI (fun i => ↥(U i)) n R hR) :
    let b := ∑ i, n i
    (Nat.card (canonicalFibre (fun i => ↥(U i)) R) : ℝ) ≤
      (2 : ℝ)^((b : ℝ)^2/16 + ((3+2^(2^C)+C^2 : ℕ) : ℝ)*b*Real.logb 2 ((b : ℝ)+2)) := by
  let F := fun i => ↥(U i)
  let : ∀ i, (R.chain i 0).Normal := hR
  let Q := fun i => F i ⧸ R.chain i 0
  have hb : 1 ≤ ∑ i, n i := by rw [Fin.sum_univ_succ]; have := hpos 0; omega
  have hf := card_fibre_le_quotient_word F R hR
  have hreal : (Nat.card (canonicalFibre F R) : ℝ) ≤ Nat.card (SubdirectFamily Q) := by
    exact_mod_cast hf
  exact hreal.trans (AbelianQuotientWord.card_subdirect_caseI Q n C U hU
    (fun i => QuotientGroup.mk' (R.chain i 0))
    (fun i => QuotientGroup.mk'_surjective _) hpos hcut hI hb rfl)

end Erdos1162.ActualNormalWordHistory

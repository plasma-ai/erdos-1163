module

public import Erdos1162.ActualNormalWordTail

/-!
# One deletion step of a normal word history

`canonicalFibre F R` consists of the subdirect subgroups with history `R` in the original coordinate
order. When the initial chain terms are normal, `currentTailNormals` gives the normal subgroups used
to quotient the tail factors. `card_history_step` bounds the fibre size by summing, over subgroups
`J` in the suffix fibre, the number of epimorphisms from the image of `J` in the product of those
quotients onto `F 0 / R.chain 0 0`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory


section Fibre

variable {t : ℕ} (F : Fin t → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

/-- All raw subdirect subgroups with this one actual normal history. -/
def canonicalFibre (R : ChainSystem F) : Set (Subgroup (∀ i, F i)) :=
  {J | ∃ h : ∀ i, Function.Surjective (fun s : J => s.val i), historyChainSystem F ⟨J,h⟩ 1 = R}

/-- The same fibre with subdirectness packaged before the history equation. -/
def canonicalFibreEquiv (R : ChainSystem F) :
    {J : SubdirectFamily F // historyChainSystem F J 1 = R} ≃ canonicalFibre F R where
  toFun J := ⟨J.val.val,⟨J.val.property,J.property⟩⟩
  invFun J := ⟨⟨J.val,J.property.choose⟩,J.property.choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Fibre

variable {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)] [∀ i, Finite (F i)]

/-- The current retained columns supply the literal coordinate quotients. -/
def currentTailNormals (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) :
    ∀ i : Fin t, {N : Subgroup (TailFactors F i) // N.Normal} :=
  fun i => ⟨R.chain i.succ 0,hR i.succ⟩

/-- In one fixed history the residual source of each epimorphism is the
actual image of that raw suffix in the product of its current quotients. -/
theorem card_history_step (R : ChainSystem F) (hR : ∀ i, (R.chain i 0).Normal) :
    let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
    let : Fintype S := Fintype.ofFinite _
    let : (R.chain 0 0).Normal := hR 0
    let Ns := currentTailNormals F R hR
    let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
    Nat.card (canonicalFibre F R) ≤
      ∑ J : S, Nat.card
        {f : J.val.map (coordinateQuotientHom Ns) →* F 0 ⧸ R.chain 0 0 // Function.Surjective f} := by
  classical
  let S := canonicalFibre (TailFactors F) (suffixChainSystem F R)
  let : Fintype S := Fintype.ofFinite _
  let N := R.chain 0 0
  let : N.Normal := hR 0
  let Ns := currentTailNormals F R hR
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let stage (J : canonicalFibre F R) : CanonicalBinaryNormalStage F S N := by
    let H : SubdirectFamily F := ⟨J.val,J.property.choose⟩
    have hH : historyChainSystem F H 1 = R := J.property.choose_spec
    refine ⟨H,?_ ,?_⟩
    · rw [Subgroup.map_map]
      change (tail F H).val ∈ S
      exact ⟨(tail F H).property,(historyChainSystem_tail F H).trans (congrArg (suffixChainSystem F) hH)⟩
    · exact (head_denominator F H).trans (congrArg (fun h : ChainSystem F => h.chain 0 0) hH)
  let packet (J : canonicalFibre F R) :
      {S' : CanonicalBinaryNormalStage F S N //
        ∀ i (x : F i.succ), x ∈ (Ns i).val →
          (Pi.mulSingle i x,1) ∈ (canonicalNormalStageToWordStep F S').val} := by
    refine ⟨stage J,?_⟩
    intro i x hx
    let H : SubdirectFamily F := ⟨J.val,J.property.choose⟩
    have hH : historyChainSystem F H 1 = R := J.property.choose_spec
    have hx' : x ∈ (historyChainSystem F H 1).chain i.succ 0 := by rwa [hH]
    rw [canonicalNormalStageToWordStep_val]
    exact tail_denominator_lift F H i x hx'
  have hp : Function.Injective packet := by
    intro J K h
    exact Subtype.ext (congrArg (fun P => P.val.val.val) h)
  exact (Nat.card_le_card_of_injective packet hp).trans
    (card_canonicalBinaryNormalStage_quotient_images F S Ns N)

/-- info: 'Erdos1162.ActualNormalWordHistory.card_history_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_history_step

end Erdos1162.ActualNormalWordHistory

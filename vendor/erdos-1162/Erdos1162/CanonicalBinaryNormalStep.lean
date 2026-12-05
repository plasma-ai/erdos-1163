module

public import Erdos1162.CanonicalBinaryWordCount
public import Erdos1162.FixedNormalWordImage
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Fixed-normal steps of canonical binary words

`wordTailHead` splits off the first factor of a word. For a fixed head denominator `N` and
prescribed suffix family, `card_canonicalBinaryNormalStage` bounds the number of subdirect stages by
the sum over suffixes `J` of the numbers of surjections `J → F 0 ⧸ N`.
`card_canonicalBinaryNormalStage_image` uses the image of `J` under a suffix map when the stage
contains its kernel on `J` with trivial head coordinate, and
`card_canonicalBinaryNormalStage_quotient_images` specializes to stages containing the specified
isolated coordinate denominators.
-/

public section

open scoped BigOperators

namespace Erdos1162

variable {t : ℕ} (F : Fin (t+1) → Type*) [∀ i, Group (F i)]

/-- Split a canonical word into its remaining product and its first factor. -/
def wordTailHead : (∀ i, F i) ≃* ((∀ i : Fin t, F i.succ) × F 0) where
  toEquiv := (Fin.consEquiv F).symm.trans (Equiv.prodComm _ _)
  map_mul' _ _ := rfl

@[simp] theorem wordTailHead_fst_apply (a : ∀ i, F i) (j : Fin t) :
    (wordTailHead F a).1 j = a j.succ := by
  unfold wordTailHead
  rfl

@[simp] theorem wordTailHead_snd (a : ∀ i, F i) : (wordTailHead F a).2 = a 0 := by
  unfold wordTailHead
  rfl

/-- A subdirect subgroup of a canonical word whose suffix lies in the prescribed
history family and whose first normal denominator is fixed. -/
abbrev CanonicalBinaryNormalStage (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ)))
    (N : Subgroup (F 0)) :=
  {S : SubdirectFamily F //
    let H := S.val.map (wordTailHead F).toMonoidHom
    H.map (MonoidHom.fst (∀ i : Fin t, F i.succ) (F 0)) ∈ suffixes ∧ H.goursatSnd = N}

/-- Carry the actual head and suffix of a canonical stage to the product used by Goursat's lemma. -/
def canonicalNormalStageToWordStep
    {suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))} {N : Subgroup (F 0)}
    (S : CanonicalBinaryNormalStage F suffixes N) : FixedNormalWordStep suffixes N := by
  let e := wordTailHead F
  refine ⟨S.val.val.map e.toMonoidHom,S.property.1,?_,S.property.2⟩
  apply top_unique
  intro y _
  obtain ⟨x,hx⟩ := S.val.property 0 y
  exact ⟨e x.val,⟨x.val,x.property,rfl⟩,hx⟩

@[simp] theorem canonicalNormalStageToWordStep_val
    {suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))} {N : Subgroup (F 0)}
    (S : CanonicalBinaryNormalStage F suffixes N) :
    (canonicalNormalStageToWordStep F S).val = S.val.val.map (wordTailHead F).toMonoidHom := by
  unfold canonicalNormalStageToWordStep
  rfl

theorem canonicalNormalStageToWordStep_injective
    {suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))} {N : Subgroup (F 0)} :
    Function.Injective (canonicalNormalStageToWordStep F (suffixes := suffixes) (N := N)) := by
  intro S T h
  exact Subtype.ext (Subtype.ext (Subgroup.map_injective (wordTailHead F).injective
    (congrArg Subtype.val h)))

/-- A fixed-normal step of a canonical unmarked word is bounded by the sum of the
surjection counts from its actual suffix subgroups to its literal first quotient. -/
theorem card_canonicalBinaryNormalStage [∀ i, Finite (F i)]
    (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))) [Fintype suffixes]
    (N : Subgroup (F 0)) [N.Normal] :
    Nat.card (CanonicalBinaryNormalStage F suffixes N) ≤
      ∑ J : suffixes, Nat.card {f : J.val →* F 0 ⧸ N // Function.Surjective f} := by
  rw [← card_fixedNormalWordStep suffixes N]
  exact Nat.card_le_card_of_injective (canonicalNormalStageToWordStep F)
    (canonicalNormalStageToWordStep_injective F)

/-- When the current normal denominators kill part of the suffix, the fixed
history sum counts from each actual quotient image of the original suffix. -/
theorem card_canonicalBinaryNormalStage_image [∀ i, Finite (F i)]
    (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))) [Fintype suffixes]
    {Q : Type*} [Group Q] (P : (∀ i : Fin t, F i.succ) →* Q) (N : Subgroup (F 0)) [N.Normal] :
    Nat.card {S : CanonicalBinaryNormalStage F suffixes N //
      containsSuffixKernel P (canonicalNormalStageToWordStep F S).val} ≤
      ∑ J : suffixes, Nat.card {f : J.val.map P →* F 0 ⧸ N // Function.Surjective f} := by
  let : ∀ J : suffixes, Finite (J.val.map P) := fun J =>
    Finite.of_surjective _ (suffixImageHom_surjective P J.val)
  let : ∀ J : suffixes, Finite (J.val.map P →* F 0 ⧸ N) := fun J =>
    Finite.of_injective (fun f : J.val.map P →* F 0 ⧸ N => (f : J.val.map P → F 0 ⧸ N))
      DFunLike.coe_injective
  let : ∀ J : suffixes, Finite {f : J.val.map P →* F 0 ⧸ N // Function.Surjective f} := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  let f (S : {S : CanonicalBinaryNormalStage F suffixes N //
      containsSuffixKernel P (canonicalNormalStageToWordStep F S).val}) :
      {S : FixedNormalWordStep suffixes N // containsSuffixKernel P S.val} :=
    ⟨canonicalNormalStageToWordStep F S.val,S.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (canonicalNormalStageToWordStep_injective F (congrArg Subtype.val h))
  calc
    _ ≤ Nat.card {S : FixedNormalWordStep suffixes N // containsSuffixKernel P S.val} :=
      Nat.card_le_card_of_injective f hf
    _ = _ := by rw [Nat.card_congr (fixedNormalWordImageEquiv suffixes P N),Nat.card_sigma]

/-- A fixed-history step with specified original coordinate denominators counts
from the image of each raw suffix in the product of its current quotients. -/
theorem card_canonicalBinaryNormalStage_quotient_images [∀ i, Finite (F i)]
    (suffixes : Set (Subgroup (∀ i : Fin t, F i.succ))) [Fintype suffixes]
    (Ns : ∀ i : Fin t, {M : Subgroup (F i.succ) // M.Normal})
    (N : Subgroup (F 0)) [N.Normal] :
    let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
    Nat.card {S : CanonicalBinaryNormalStage F suffixes N //
      ∀ i (x : F i.succ), x ∈ (Ns i).val →
        (Pi.mulSingle i x,1) ∈ (canonicalNormalStageToWordStep F S).val} ≤
      ∑ J : suffixes, Nat.card
        {f : J.val.map (coordinateQuotientHom Ns) →* F 0 ⧸ N // Function.Surjective f} := by
  let : ∀ i, (Ns i).val.Normal := fun i => (Ns i).property
  let P := coordinateQuotientHom Ns
  let f (S : {S : CanonicalBinaryNormalStage F suffixes N //
      ∀ i (x : F i.succ), x ∈ (Ns i).val →
        (Pi.mulSingle i x,1) ∈ (canonicalNormalStageToWordStep F S).val}) :
      {S : CanonicalBinaryNormalStage F suffixes N //
        containsSuffixKernel P (canonicalNormalStageToWordStep F S).val} :=
    ⟨S.val, containsSuffixKernel_of_coordinate Ns _ S.property⟩
  have hf : Function.Injective f := by
    intro S T h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  exact (Nat.card_le_card_of_injective f hf).trans
    (card_canonicalBinaryNormalStage_image F suffixes P N)

/-- info: 'Erdos1162.card_canonicalBinaryNormalStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_canonicalBinaryNormalStage

/-- info: 'Erdos1162.card_canonicalBinaryNormalStage_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_canonicalBinaryNormalStage_image

/-- info: 'Erdos1162.card_canonicalBinaryNormalStage_quotient_images' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_canonicalBinaryNormalStage_quotient_images

end Erdos1162

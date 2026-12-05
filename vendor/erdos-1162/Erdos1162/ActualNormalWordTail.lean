module

public import Erdos1162.ActualNormalWordHistory
public import Erdos1162.CanonicalBinaryNormalStep
import Mathlib.Tactic

/-!
# Deleting the first column of a subdirect word

Projecting a subdirect subgroup onto its tail factors deletes the first chain and the first term of
each remaining chain in the original coordinate order (`historyChainSystem_tail`).
`head_denominator` identifies the head Goursat denominator with the initial head history term. For
each element of a current tail denominator, `tail_denominator_lift` places the tuple supported in
that coordinate, with identity head, in the head-tail image.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace Erdos1162.ActualNormalWordHistory


variable {t : ℕ} (F : Fin (t+1) → Type) [∀ i, Group (F i)]

/-- The deleted first coordinate is omitted from the raw product. -/
abbrev TailFactors := fun j : Fin t => F j.succ

def tailProjection : (∀ i, F i) →* (∀ j, TailFactors F j) :=
  (MonoidHom.fst (∀ j, TailFactors F j) (F 0)).comp (wordTailHead F).toMonoidHom

@[simp] theorem tailProjection_apply (a : ∀ i, F i) (j : Fin t) :
    tailProjection F a j = a j.succ := wordTailHead_fst_apply F a j

/-- Projection retains the original suffix subgroup and its coordinate surjections. -/
def tail (H : SubdirectFamily F) : SubdirectFamily (TailFactors F) := by
  refine ⟨H.val.map (tailProjection F), fun j y => ?_⟩
  obtain ⟨a,ha⟩ := H.property j.succ y
  refine ⟨⟨tailProjection F a.val, Subgroup.mem_map_of_mem _ a.property⟩, ?_⟩
  exact (tailProjection_apply F a.val j).trans ha

private theorem laterLabels_succ_succ (m : ℕ) (j : Fin t) :
    j.succ ∈ laterLabels (1 : Equiv.Perm (Fin (t+1))) (m+1) ↔
      j ∈ laterLabels (1 : Equiv.Perm (Fin t)) m := by
  rw [mem_laterLabels,mem_laterLabels]
  change m+1 ≤ j.val+1 ↔ m ≤ j.val
  omega

/-- Raw projection deletes the first chain and the first term of each remaining chain of the
actual history. -/
theorem isolated_tail (H : SubdirectFamily F) (m : ℕ) (i : Fin t) :
    isolated (TailFactors F) (tail F H) (laterLabels 1 m) i =
      isolated F H (laterLabels 1 (m+1)) i.succ := by
  ext x
  rw [mem_isolated,mem_isolated]
  constructor
  · rintro ⟨a,ha,hzero⟩
    obtain ⟨b,hb,hb'⟩ := Subgroup.mem_map.mp a.property
    refine ⟨⟨b,hb⟩,?_ ,?_⟩
    · simpa only [tailProjection_apply] using (congrFun hb' i).trans ha
    · intro j hj hji
      cases j using Fin.cases with
      | zero =>
        rw [mem_laterLabels] at hj
        change m+1 ≤ 0 at hj
        omega
      | succ j =>
        simpa only [tailProjection_apply] using (congrFun hb' j).trans
          (hzero j ((laterLabels_succ_succ m j).mp hj) (fun h => hji (congrArg Fin.succ h)))
  · rintro ⟨b,hb,hzero⟩
    refine ⟨⟨tailProjection F b.val,Subgroup.mem_map_of_mem _ b.property⟩,
      (tailProjection_apply F b.val i).trans hb,?_⟩
    intro j hj hji
    exact (tailProjection_apply F b.val j).trans
      (hzero j.succ ((laterLabels_succ_succ m j).mpr hj) (fun h => hji (Fin.succ_injective _ h)))

variable [∀ i, Finite (F i)]

/-- The chain system predetermined by the original chains after deleting the first chain and
the first term of each remaining chain. -/
def suffixChainSystem (R : ChainSystem F) : ChainSystem (TailFactors F) :=
  ⟨fun i m => R.chain i.succ m.succ,
    fun i _ _ h => R.monotone_chain i.succ (Fin.succ_le_succ_iff.mpr h)⟩

omit [∀ i, Finite (F i)] in
theorem historyChainSystem_tail (H : SubdirectFamily F) :
    historyChainSystem (TailFactors F) (tail F H) 1 =
      suffixChainSystem F (historyChainSystem F H 1) := by
  apply ChainSystem.ext
  intro i m
  exact isolated_tail F H m.val i

omit [∀ i, Finite (F i)] in
/-- At the first step the retained coordinates are all original coordinates. -/
theorem mem_isolated_full (H : SubdirectFamily F) (i : Fin (t+1)) (x : F i) :
    x ∈ isolated F H (laterLabels 1 0) i ↔ Pi.mulSingle i x ∈ H.val := by
  rw [mem_isolated]
  constructor
  · rintro ⟨a,ha,hzero⟩
    have he : a.val = Pi.mulSingle i x := by
      funext j
      by_cases hji : j = i
      · subst j
        simpa only [Pi.mulSingle_eq_same] using ha
      · rw [Pi.mulSingle_eq_of_ne hji]
        exact hzero j (by simp) hji
    exact he ▸ a.property
  · intro hx
    refine ⟨⟨Pi.mulSingle i x,hx⟩,Pi.mulSingle_eq_same _ _ ,?_⟩
    intro j _ hji
    exact Pi.mulSingle_eq_of_ne hji _

omit [∀ i, Finite (F i)] in
/-- The first literal quotient has the same denominator as the Goursat step. -/
theorem head_denominator (H : SubdirectFamily F) :
    (H.val.map (wordTailHead F).toMonoidHom).goursatSnd = (historyChainSystem F H 1).chain 0 0 := by
  ext x
  rw [Subgroup.mem_goursatSnd]
  change (1,x) ∈ H.val.map (wordTailHead F).toMonoidHom ↔
    x ∈ isolated F H (laterLabels 1 0) 0
  rw [mem_isolated_full]
  have hm : wordTailHead F (Pi.mulSingle (0 : Fin (t+1)) x) = (1,x) := by
    apply Prod.ext
    · funext i
      rw [wordTailHead_fst_apply]
      exact Pi.mulSingle_eq_of_ne i.succ_ne_zero x
    · rw [wordTailHead_snd,Pi.mulSingle_eq_same]
  rw [← hm]
  exact Subgroup.mem_map_iff_mem (wordTailHead F).injective

omit [∀ i, Finite (F i)] in
/-- Every current tail denominator supplies an actual coordinate kernel lift. -/
theorem tail_denominator_lift (H : SubdirectFamily F) (i : Fin t) (x : TailFactors F i)
    (hx : x ∈ (historyChainSystem F H 1).chain i.succ 0) :
    (Pi.mulSingle i x,1) ∈ H.val.map (wordTailHead F).toMonoidHom := by
  have hx' := (mem_isolated_full F H i.succ x).mp hx
  refine Subgroup.mem_map.mpr ⟨_,hx',?_⟩
  apply Prod.ext
  · funext j
    change (wordTailHead F (Pi.mulSingle i.succ x)).1 j = _
    rw [wordTailHead_fst_apply]
    change Pi.mulSingle i.succ x j.succ = Pi.mulSingle i x j
    by_cases hji : j = i
    · subst j
      simp
    · rw [Pi.mulSingle_eq_of_ne (fun h => hji (Fin.succ_injective _ h)),Pi.mulSingle_eq_of_ne hji]
  · change (wordTailHead F (Pi.mulSingle i.succ x)).2 = _
    rw [wordTailHead_snd]
    exact Pi.mulSingle_eq_of_ne i.succ_ne_zero.symm x

end Erdos1162.ActualNormalWordHistory

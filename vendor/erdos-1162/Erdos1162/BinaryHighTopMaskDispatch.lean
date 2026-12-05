module

public import Erdos1162.ExceptionalMaskTransport
public import Erdos1162.FastMaskComplete
public import Erdos1162.SectionCoverageBooleanData
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Dispatch of large eight-point tops to retained mask rows

Lists the large transitive tree-word rows retained by exponent-two abelianization (`largeTopMasks`)
and rules out the other large rows of the last two census layers by intransitivity or by a checked
character to `ZMod 4`. Every transitive 2-subgroup of `S_8` of order more than `32` whose
abelianization has exponent two is conjugate to a retained row containing the extraspecial action
`finBlock` (`large_top_mask_dispatch`).
-/

@[expose] public section

open Equiv

namespace Erdos1162.TreeSylowEight

/-- The large transitive rows retained by exponent-two abelianization. -/
def largeTopMasks : List Mask := [
  259512229402444357352478392854987422915,
  260215927645423530883757052741940396995,
  338953159128644469015403805423079260415,
  340282366920938463463374607431768211455]

private theorem fastMasks4_card_le_thirtyTwo :
    ∀ m ∈ fastMasks4, (maskRow m).card ≤ 32 := by
  apply all_decide_sound
  decide +kernel

private theorem fastMasks5_card_le_thirtyTwo :
    ∀ m ∈ fastMasks5, (maskRow m).card ≤ 32 := by
  apply all_decide_sound
  decide +kernel

private theorem large_top_in_last_layers {m : Mask} (hm : m ∈ fastMasks)
    (hcard : 32 < (maskRow m).card) : m ∈ fastMasks6 ++ fastMasks7 := by
  obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_lt_of_ge ((fastMasks0_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge ((fastMasks1_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge ((fastMasks2_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge ((fastMasks3_card_le_eight m hml).trans (by decide)) hcard).elim
  · exact (not_lt_of_ge (fastMasks4_card_le_thirtyTwo m hml) hcard).elim
  · exact (not_lt_of_ge (fastMasks5_card_le_thirtyTwo m hml) hcard).elim
  · exact List.mem_append_left _ hml
  · exact List.mem_append_right _ hml

/-- The two masks encode the low and high bits of a cyclic character. -/
private structure QuarterCertificate where
  ambient : Mask
  low : Mask
  high : Mask
  witness : Element

private def quarterCertificate (i : Fin 3) : QuarterCertificate :=
  ![⟨113870524904410819303781803146819054165,
      886138528195996298647201339125967360, 52715614913667252161630699520, ⟨9⟩⟩,
    ⟨140116268732151132014330720707198675305,
      53377626183676621719745036459885209640, 128106302840823892127388087503724503136, ⟨3⟩⟩,
    ⟨140350834813144189858090274002849666665,
      53846758345662737407264143051187192360, 128356506617735299190909627748722970720, ⟨3⟩⟩] i

private def QuarterCertificate.value (r : QuarterCertificate) (g : Element) :
    Multiplicative (ZMod 4) :=
  Multiplicative.ofAdd ((if maskHas r.low g then 1 else 0) + if maskHas r.high g then 2 else 0)

private def QuarterCertificate.checked (r : QuarterCertificate) : Prop :=
  r.value 1 = 1 ∧
    (∀ g h : Element, maskHas r.ambient g → maskHas r.ambient h →
      r.value (g * h) = r.value g * r.value h) ∧
    maskHas r.ambient r.witness ∧ r.value r.witness ^ 2 ≠ 1

private instance (r : QuarterCertificate) : Decidable r.checked := by
  unfold QuarterCertificate.checked
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem quarterCertificates_valid : ∀ i : Fin 3, (quarterCertificate i).checked := by
  decide +kernel

private theorem no_quarter_certificate {H : Subgroup Element} (r : QuarterCertificate)
    (hr : r.checked) (hm : IndexTwoCensus.members H = maskRow r.ambient)
    (habel : ∀ a : Abelianization H, a ^ 2 = 1) : False := by
  have hmem (g : Element) : g ∈ H ↔ maskHas r.ambient g := by
    rw [← IndexTwoCensus.mem_members, hm, mem_maskRow]
  let f : H →* Multiplicative (ZMod 4) :=
    { toFun g := r.value g.val
      map_one' := hr.1
      map_mul' g h := hr.2.1 g.val h.val ((hmem _).mp g.property) ((hmem _).mp h.property) }
  let w : H := ⟨r.witness, (hmem _).mpr hr.2.2.1⟩
  have hw := congrArg (Abelianization.lift f) (habel (Abelianization.of w))
  rw [map_pow, Abelianization.lift_apply_of, map_one] at hw
  exact hr.2.2.2 hw

private theorem large_layers_checked :
    ∀ m ∈ fastMasks6 ++ fastMasks7,
      m ∈ largeTopMasks ∨ ¬ TransitiveMask m ∨ ∃ i : Fin 3, (quarterCertificate i).ambient = m := by
  apply all_decide_sound
  decide +kernel

private theorem extraspecial_mask_contained :
    ∀ m ∈ largeTopMasks, m &&& exceptionalSectionMask = exceptionalSectionMask := by
  apply all_decide_sound
  decide +kernel

private theorem extraspecial_le_large_top {H : Subgroup Element} {m : Mask}
    (hm : IndexTwoCensus.members H = maskRow m) (hlarge : m ∈ largeTopMasks) :
    ExtraspecialBlock.finBlock ≤ H.map elementPermutation := by
  intro p hp
  obtain ⟨w,hw,rfl⟩ := ExtraspecialBlock.mem_finBlock_iff_exists_masked_word.mp hp
  let x : Element := ⟨w⟩
  have hmask : maskHas exceptionalSectionMask x := by
    change (BitVec.ofNat 128 259199474627786946894132321794119434435).getLsbD w.val = true
    rw [BitVec.getLsbD_ofNat]
    simpa only [w.isLt, decide_true, Bool.true_and, ExtraspecialBlock.blockWordMask] using hw
  have hg : maskHas (m &&& exceptionalSectionMask) x :=
    (extraspecial_mask_contained _ hlarge).symm ▸ hmask
  have hx : x ∈ H := by
    rw [← IndexTwoCensus.mem_members, hm, mem_maskRow]
    have hh : maskHas m x ∧ maskHas exceptionalSectionMask x := by
      simpa only [maskHas, BitVec.getLsbD_and, Bool.and_eq_true] using hg
    exact hh.1
  exact Subgroup.mem_map.mpr ⟨x,hx,rfl⟩

/-- Every large binary transitive eight-point action with exponent-two
abelianization is conjugate to a retained row containing the extraspecial action. -/
theorem large_top_mask_dispatch (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K)
    [MulAction.IsPretransitive K (Fin 8)] (hcard : 32 < Nat.card K)
    (habel : ∀ a : Abelianization K, a ^ 2 = 1) :
    ∃ (p : Perm (Fin 8)) (H : Subgroup Element) (m : Mask),
      K.map (MulAut.conj p).toMonoidHom = H.map elementPermutation ∧
      IndexTwoCensus.members H = maskRow m ∧ m ∈ largeTopMasks ∧
      ExtraspecialBlock.finBlock ≤ H.map elementPermutation := by
  classical
  obtain ⟨p,H,e,he,htrans⟩ := transport_ambient K hK
  obtain ⟨m,hm,hmask⟩ := fast_census_complete H
  have hcardH : (maskRow m).card = Nat.card H := by
    rw [← hmask, Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype (IndexTwoCensus.members H)
      (fun _ => IndexTwoCensus.mem_members)).symm
  have hml : m ∈ fastMasks6 ++ fastMasks7 := by
    apply large_top_in_last_layers hm
    rwa [hcardH, ← Nat.card_congr e.toEquiv]
  have hok : m ∈ largeTopMasks := by
    rcases large_layers_checked m hml with h | h | ⟨i,hi⟩
    · exact h
    · exact (h (transitiveMask_of_reachesAllLeaves hmask.symm htrans)).elim
    · have habelH (a : Abelianization H) : a ^ 2 = 1 := by
        obtain ⟨b,rfl⟩ := e.abelianizationCongr.surjective a
        rw [← map_pow, habel, map_one]
      exact (no_quarter_certificate _ (quarterCertificates_valid i) (hi.symm ▸ hmask)
        habelH).elim
  exact ⟨p,H,m,(map_eq_conj_of_transport e he).symm,hmask,hok,
    extraspecial_le_large_top hmask hok⟩

end Erdos1162.TreeSylowEight

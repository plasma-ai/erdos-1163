module

public import Erdos1162.CentralBinaryAxisEvenRow
public import Erdos1162.DegreeEightPacketBounds
import all Erdos1162.DegreeEightCosetMaskCount

/-!
# Central coset rows for degree-eight axes

For matching masks, `centralCosetCheck_core` gives an index-four stabilizer whose normal core
contains the axis and has order at most twice the order of the axis. If a local group and its normal
axis match a row of `centralCosetRows`, the quotient by the axis maps onto a permutation group on
four labels with kernel of order at most two (`centralCosetRows_sound`). A marked eight-point orbit
whose local kernel supplies that axis gives `HasCentralBinaryAxisEight`
(`centralCosetRows_hasCentralAxisEight`).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv

namespace Erdos1162.TreeSylowEight

/-- A stabilizer has index four, its exact core is the enlargement of the
axis, and the enlargement is at most twice the size of the axis. -/
def centralCosetCheck (gm nm mm sm : Mask) : Bool :=
  maskSubgroupCheck sm && maskLe sm gm && maskLe mm sm && maskLe nm mm &&
    (packetElements sm).all (fun x =>
      maskHas mm x == (packetElements gm).all (fun y => maskHas sm (y*x*y⁻¹))) &&
    decide ((maskRow mm).card ≤ 2 * (maskRow nm).card) &&
    decide ((maskRow gm).card / (maskRow sm).card = 4)

/-- Recover the actual index-four stabilizer and the exact normal core. -/
theorem centralCosetCheck_core {G : Subgroup Element} (N : Subgroup G)
    {gm nm mm sm : Mask} (hg : Matches gm G) (hn : Matches nm (N.map G.subtype))
    (hc : centralCosetCheck gm nm mm sm = true) :
    ∃ S : Subgroup G, Matches mm (S.normalCore.map G.subtype) ∧ S.index = 4 ∧
      N ≤ S.normalCore ∧ Nat.card S.normalCore ≤ 2 * Nat.card N := by
  simp only [centralCosetCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hS, hSG⟩, hmS⟩, hnm⟩, hcheck⟩, hsize⟩, hindex⟩ := hc
  let S := maskSubgroup sm hS
  let T := S.comap G.subtype
  have hs : Matches sm S := maskSubgroup_matches sm hS
  have hSG' : S ≤ G := maskLe_matches hs hg hSG
  have hrow (x : G) (hx : x ∈ T) :
      maskHas mm x.val = (packetElements gm).all (fun y => maskHas sm (y*x.val*y⁻¹)) :=
    beq_iff_eq.mp (List.all_eq_true.mp hcheck x.val
      ((mem_packetElements sm x.val).mpr ((hs _).mpr hx)))
  have hcore (x : G) : maskHas mm x.val ↔ x ∈ T.normalCore := by
    constructor
    · intro hx
      have hxT : x ∈ T := (hs _).mp (maskLe_sound hmS hx)
      have hconj : (packetElements gm).all (fun y => maskHas sm (y*x.val*y⁻¹)) = true :=
        (hrow x hxT).symm.trans hx
      intro y
      exact (hs _).mp (List.all_eq_true.mp hconj y.val
        ((mem_packetElements gm y.val).mpr ((hg _).mpr y.property)))
    · intro hx
      have hconj : (packetElements gm).all (fun y => maskHas sm (y*x.val*y⁻¹)) = true := by
        apply List.all_eq_true.mpr
        intro y hy
        let a : G := ⟨y, (hg _).mp ((mem_packetElements gm y).mp hy)⟩
        exact (hs _).mpr (hx a)
      exact (hrow x (T.normalCore_le hx)).trans hconj
  have hm : Matches mm (T.normalCore.map G.subtype) := by
    intro x
    constructor
    · intro hx
      let y : G := ⟨x, hSG' ((hs _).mp (maskLe_sound hmS hx))⟩
      exact ⟨y, (hcore y).mp hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hcore y).mpr hy
  refine ⟨T, hm, (index_comap_eq_mask_div hg hs hSG').trans hindex, ?_, ?_⟩
  · intro x hx
    apply (hcore x).mp
    exact maskLe_sound hnm ((hn _).mpr (N.mem_map_of_mem G.subtype hx))
  · rwa [matches_card hm, T.normalCore.card_map_of_injective G.subtype_injective,
      matches_card hn, N.card_map_of_injective G.subtype_injective] at hsize

/-- Descend the actual four-point coset action through the original axis.
The same kernel bound survives changing the source by a group isomorphism. -/
private theorem centralQuotient_of_coset {U : Type} [Group U] [Finite U]
    {G : Subgroup Element} (e : U ≃* G) (N : Subgroup U) [N.Normal]
    (S : Subgroup G) (hindex : S.index = 4)
    (haxis : N.map e.toMonoidHom ≤ S.normalCore)
    (hsize : Nat.card S.normalCore ≤ 2 * Nat.card (N.map e.toMonoidHom)) :
    HasFourLabelCentralQuotient (U ⧸ N) := by
  let label := (Finite.equivFin (G ⧸ S)).trans (finCongr ((Subgroup.index_eq_card S).symm.trans hindex))
  let f := label.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ S))
  have hf : f.ker = S.normalCore := by
    dsimp only [f]
    rw [MonoidHom.ker_comp_of_injective _ _ label.permCongrHom.injective,
      ← Subgroup.normalCore_eq_ker]
  let p := f.comp e.toMonoidHom
  have hp : p.ker = S.normalCore.map e.symm.toMonoidHom := by
    have h := MonoidHom.ker_comp_mulEquiv f e
    change (f.comp e.toMonoidHom).ker = f.ker.map e.symm.toMonoidHom at h
    rwa [hf] at h
  have hNp : N ≤ p.ker := by
    intro x hx
    rw [hp]
    exact ⟨e x, haxis (N.mem_map_of_mem e.toMonoidHom hx), e.symm_apply_apply x⟩
  have hpCard : Nat.card p.ker ≤ 2 * Nat.card N := by
    rw [hp, S.normalCore.card_map_of_injective e.symm.injective]
    have hcardN : Nat.card (N.map e.toMonoidHom) = Nat.card N :=
      Subgroup.card_map_of_injective (K := N) (f := e.toMonoidHom) e.injective
    simpa only [hcardN] using hsize
  let q := QuotientGroup.lift N p hNp
  have hqCard : Nat.card q.ker * Nat.card N = Nat.card p.ker := by
    have h := (QuotientGroup.mk' N).ker.relIndex_mul_card (K := p.ker)
    rw [Subgroup.relIndex_ker, QuotientGroup.ker_mk', inf_eq_left.mpr hNp] at h
    simpa only [q, QuotientGroup.ker_lift] using h
  have hkernel : Nat.card q.ker ≤ 2 :=
    Nat.le_of_mul_le_mul_right (hqCard.trans_le hpCard) (Nat.card_pos (α := N))
  refine ⟨q.range, q.rangeRestrict, q.rangeRestrict_surjective, ?_⟩
  simpa only [MonoidHom.ker_rangeRestrict] using hkernel

/-- The source, axis, normal core, and stabilizer masks for the residual
eight-point axes with a small kernel over a four-point action. -/
def centralCosetRows : List (Mask × Mask × Mask × Mask) :=
[
  (1329228154396285637816213575055704065, 1, 1329227995784915872903807060280344577, 1329227995784915872903807060280344577),
  (1329238137067098395927954361222692865, 1, 1329227995784915872903807060280344577, 1329227995784915872903807060280344577),
  (1371101031726976075570015147876419585, 1, 1329227995784915872903807060280344577, 1329227995784925317637335749524193281),
  (1412477155984005239706082888122896385, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (1412953942478099920762061462425309185, 1, 1329227995784915872903807060280344577, 1329227995939658377814620332131090433),
  (1495706174898938701301939868760285185, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (3988657543016629815536144829285138435, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (4050235191345198725203904916502612995, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075168425355024794037298135041),
  (4236914240279146157155780048290066435, 1, 1329227995784915872903807060280344577, 1329227995785520335849643171886661633),
  (4988499503946589572771001576225554435, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075015505683540904800457588737),
  (6646146317342154977603769604746772485, 1, 1073741825, 1342177285),
  (22596881316052096164145836422928007185, 1, 5070602400912917605986812821505, 5070602400912919892970998595585),
  (86399824875898641093384605432000020545, 1, 1073741825, 1090519105),
  (86608328059033922603608154638618470465, 1329227995784915872903807060280344577, 1329227995862287125359213696205717505, 1329233066464692760643584028714205185),
  (87077460221020038291127261229920453185, 1329227995784915872903807060280344577, 1329227995786124798723422788966678529, 1329233066388827943113946832656400385),
  (112984393110505476621760991029152972885, 1, 1329227995784915872903807060280344577, 1329228154241240901432482247401799681),
  (113870524904410819303781803146819054165, 1329228075013078387168144653841072129, 1329228075014292035354524727149330433, 1339653234169539050632727095844930049),
  (139568947876373230652655188653312573545, 1, 65, 105),
  (139568947876500663712225096350679695465, 1329227995784915872903807060280344577, 86399819726019531738747458918222397505, 86399819726019838692587141318647480385),
  (139568947876555277880612199649551319145, 1329227995784915872903807060280344577, 86399819726019531738747458918222397505, 86399819726020145646426823719072563265),
  (139568951441640543794550380363545313385, 1, 65, 105),
  (140116268732151132014330720707198675305, 1329228075013078387168144653841072129, 86399824875850095165929402499669688385, 86399824875898641093384605432000020545),
  (140350834813144189858090274002849666665, 1329228075013078387168144653841072129, 86399824875850095165929402499669688385, 86399824875898641093384605432000020545),
  (171470898245305884702344346232205869185, 1, 1329227995784915872903807060280344577, 1329227995787333724543038517653012481),
  (171595026580938773238447340820273043585, 1, 1329227995784915872903807060280344577, 1329227995784915946979013731270262785),
  (171658074537847838659917626931157410945, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075015505683540904800457588737),
  (171814451928966824064914367969218413185, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075168425355024794037298135041),
  (259199474627623104388971011897504563395, 1329227995784915872903807060280344577, 1329228075013078387168144653841072129, 1329228075017932979913664947074105345)
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem centralCosetRows_checked :
    centralCosetRows.all (fun row => centralCosetCheck row.1 row.2.1
      row.2.2.1 row.2.2.2) = true := by
  decide +kernel

/-- A recorded axis has the required four-label quotient comparison on
its original source, including the kernel of order at most two. -/
theorem centralCosetRows_sound {U : Type} [Group U] [Finite U] {G : Subgroup Element}
    (e : U ≃* G) (N : Subgroup U) [N.Normal] {row : Mask × Mask × Mask × Mask}
    (hr : row ∈ centralCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) :
    HasFourLabelCentralQuotient (U ⧸ N) := by
  have hc := List.all_eq_true.mp centralCosetRows_checked row hr
  obtain ⟨S, _, hindex, haxis, hsize⟩ := centralCosetCheck_core (N.map e.toMonoidHom) hg hn hc
  exact centralQuotient_of_coset e N S hindex haxis hsize

/-- Transport a checked axis to the actual eight-point orbit of the original
permutation subgroup. -/
theorem centralCosetRows_hasCentralAxisEight {n : ℕ}
    (H : Subgroup (Perm (Fin n))) (U : Subgroup (Perm (Fin 8))) (u : Fin 8 ↪ Fin n)
    (hu : InducesLocalAction H u U) (N : Subgroup U) [N.Normal]
    (hN : localKernel H u U = N) {G : Subgroup Element} (e : U ≃* G)
    {row : Mask × Mask × Mask × Mask} (hr : row ∈ centralCosetRows) (hg : Matches row.1 G)
    (hn : Matches row.2.1 ((N.map e.toMonoidHom).map G.subtype)) :
    HasCentralBinaryAxisEight H :=
  ⟨U, u, hu, ⟨N, inferInstance⟩, hN, centralCosetRows_sound e N hr hg hn⟩

/-- info: 'Erdos1162.TreeSylowEight.centralCosetRows_hasCentralAxisEight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms centralCosetRows_hasCentralAxisEight

end Erdos1162.TreeSylowEight

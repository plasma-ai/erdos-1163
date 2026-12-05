module

public import Erdos1162.FastMaskData
public import Erdos1162.SectionCoverageFast
public import Erdos1162.RankCertificateData

/-!
# Section coverage table for the binary-tree Sylow group

Lists the large section masks, the leaf-transitive ambient masks and 85 section blocks for the
subgroup census `fastMasks`, each checked by evaluation in the kernel.
`normalGen_le_three_or_exceptionalMask_of_members` applies `section_coverage`: a normal subgroup `N`
of a subgroup `G` that reaches every leaf, with the masks of both `G` and `N` in the census, has
`normalGenerationNumber N ≤ 3`, unless both masks equal `exceptionalSectionMask`.
-/

@[expose] public section

namespace Erdos1162.TreeSylowEight

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000


def largeSectionMasks : List Mask :=
  [fastMasks4, fastMasks5, fastMasks6, fastMasks7].flatten

def transitiveSectionMasks : List Mask := [
  1329228154319216616833724994933489665,
  1329228154396285637816213575055704065,
  1329233066390339100406480617145892865,
  1329233066397139308114797905559158785,
  1329233066426040190983231123104989185,
  1329233066542068735465755009261502465,
  1329238136992437781851168549229297665,
  1329238137067098395927954361222692865,
  1329390265042636653005647610848477185,
  1329877032892535105980704770106589185,
  1370766370730566338989111034758825985,
  1370928719139380612372800598765471745,
  1371101031726976075570015147876419585,
  1412477155984005239706082888122896385,
  1412953942478099920762061462425309185,
  1495381497734212667060461582776541185,
  1495706174898938701301939868760285185,
  1496030614147063435384185466285727745,
  3987683987355654313130175348250509315,
  3987683987586861376077641088617152515,
  3987684225272255613289408036708810755,
  3987699199161950357464239144500723715,
  3987699199166483829341840497969201155,
  3987699199394078281930752086142615555,
  3988657543016629815536144829285138435,
  4050235191345198725203904916502612995,
  4236914240279146157155780048290066435,
  4237888033856722959720982217782996995,
  4988499503946589572771001576225554435,
  5316917053745086719084157785325174785,
  5316917053780787809728396314997161985,
  6646146317219326225412928430176993285,
  6646146317342154977603769604746772485,
  21267648249473872990920982019843293185,
  21267648249481579892993997085998055425,
  22596881315871465646218128813266567185,
  22596881316052096164145836422928007185,
  79753679747094952374228423616820674755,
  86399819726020145646426823719072563265,
  86399819726176692095297503647445811265,
  86399822895146032309320962660651499585,
  86399824875898641093384605432000020545,
  86399824876007869430158812029743267905,
  86399830025680658593111346081116979265,
  86399830025759852679065733246578851905,
  86399830025838125903501073210765475905,
  86608328059033922603608154638618470465,
  87077460221020038291127261229920453185,
  87729050574018298125167419346487607425,
  112984386376317983100976908038895042645,
  112984393110505476621760991029152972885,
  113870524904410819303781803146819054165,
  139568939557416166654899741329436180585,
  139568947876373230652655188653312573545,
  139568947876500663712225096350679695465,
  139568947876555277880612199649551319145,
  139568951441640543794550380363545313385,
  140116268732151132014330720707198675305,
  140350834813144189858090274002849666665,
  171470411456254459280797557521211457665,
  171470411456333936708685748869462491265,
  171470416685312873546037391951172468865,
  171470416685393271835444630500698751105,
  171470416685469136652974267696756555905,
  171470421676767212724991745183843352705,
  171470898245305884702344346232205869185,
  171595026580938773238447340820273043585,
  171595523590343997248411934497397282945,
  171658074537847838659917626931157410945,
  171814451928966824064914367969218413185,
  199384199367737380935571059042051686505,
  255211776141441797768703006697158868995,
  259199459178058595216242376754667192515,
  259199459178059516077761423955942441155,
  259199459178294335751067443848502313155,
  259199463931748346072102632368310845635,
  259199474627550285497788207499009065155,
  259199474627623104388971011897504563395,
  259199474627786946894132321794119434435,
  259512229402444357352478392854987422915,
  260215927645423530883757052741940396995,
  338953138925153547590470800371487867135,
  338953159128334988727876886729473392895,
  338953159128644469015403805423079260415,
  340282366920938463463374607431768211455]

theorem fastMasks0_card_le_eight :
    ∀ m ∈ fastMasks0, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks1_card_le_eight :
    ∀ m ∈ fastMasks1, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks2_card_le_eight :
    ∀ m ∈ fastMasks2, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks3_card_le_eight :
    ∀ m ∈ fastMasks3, (maskRow m).card ≤ 8 := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks0_transitive_covered :
    ∀ m ∈ fastMasks0, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks1_transitive_covered :
    ∀ m ∈ fastMasks1, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks2_transitive_covered :
    ∀ m ∈ fastMasks2, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks3_transitive_covered :
    ∀ m ∈ fastMasks3, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks4_transitive_covered :
    ∀ m ∈ fastMasks4, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks5_transitive_covered :
    ∀ m ∈ fastMasks5, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks6_transitive_covered :
    ∀ m ∈ fastMasks6, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks7_transitive_covered :
    ∀ m ∈ fastMasks7, TransitiveMask m → m ∈ transitiveSectionMasks := by
  apply all_decide_sound
  decide +kernel

theorem fastMasks_large_covered :
    ∀ m ∈ fastMasks, m ∈ largeSectionMasks ∨ (maskRow m).card ≤ 8 := by
  intro m hm
  obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (fastMasks0_card_le_eight m hml)
  · exact Or.inr (fastMasks1_card_le_eight m hml)
  · exact Or.inr (fastMasks2_card_le_eight m hml)
  · exact Or.inr (fastMasks3_card_le_eight m hml)
  all_goals
    left
    exact List.mem_flatten.mpr ⟨_, by simp, hml⟩

theorem fastMasks_transitive_covered :
    ∀ m ∈ fastMasks, TransitiveMask m → m ∈ transitiveSectionMasks := by
  intro m hm ht
  obtain ⟨layer, hl, hml⟩ := List.mem_flatten.mp hm
  simp only [fastMaskLayers, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fastMasks0_transitive_covered m hml ht
  · exact fastMasks1_transitive_covered m hml ht
  · exact fastMasks2_transitive_covered m hml ht
  · exact fastMasks3_transitive_covered m hml ht
  · exact fastMasks4_transitive_covered m hml ht
  · exact fastMasks5_transitive_covered m hml ht
  · exact fastMasks6_transitive_covered m hml ht
  · exact fastMasks7_transitive_covered m hml ht

def sectionBlock0 : SectionBlock := ⟨1329228154319216616833724994933489665, []⟩

theorem sectionBlock0_checked : sectionBlock0.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock1 : SectionBlock := ⟨1329228154396285637816213575055704065, []⟩

theorem sectionBlock1_checked : sectionBlock1.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock2 : SectionBlock := ⟨1329233066390339100406480617145892865, []⟩

theorem sectionBlock2_checked : sectionBlock2.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock3 : SectionBlock := ⟨1329233066397139308114797905559158785, []⟩

theorem sectionBlock3_checked : sectionBlock3.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock4 : SectionBlock := ⟨1329233066426040190983231123104989185, []⟩

theorem sectionBlock4_checked : sectionBlock4.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock5 : SectionBlock := ⟨1329233066542068735465755009261502465, []⟩

theorem sectionBlock5_checked : sectionBlock5.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock6 : SectionBlock := ⟨1329238136992437781851168549229297665, []⟩

theorem sectionBlock6_checked : sectionBlock6.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock7 : SectionBlock := ⟨1329238137067098395927954361222692865, []⟩

theorem sectionBlock7_checked : sectionBlock7.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock8 : SectionBlock := ⟨1329390265042636653005647610848477185, []⟩

theorem sectionBlock8_checked : sectionBlock8.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock9 : SectionBlock := ⟨1329877032892535105980704770106589185, []⟩

theorem sectionBlock9_checked : sectionBlock9.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock10 : SectionBlock := ⟨1370766370730566338989111034758825985, []⟩

theorem sectionBlock10_checked : sectionBlock10.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock11 : SectionBlock := ⟨1370928719139380612372800598765471745, [
  (1370928719139380612372800598765471745, .rank rankRow0 rankRow0_checked)]⟩

theorem sectionBlock11_checked : sectionBlock11.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock12 : SectionBlock := ⟨1371101031726976075570015147876419585, [
  (1371101031726976075570015147876419585, .rank rankRow1 rankRow1_checked)]⟩

theorem sectionBlock12_checked : sectionBlock12.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock13 : SectionBlock := ⟨1412477155984005239706082888122896385, [
  (1412477155984005239706082888122896385, .rank rankRow2 rankRow2_checked)]⟩

theorem sectionBlock13_checked : sectionBlock13.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock14 : SectionBlock := ⟨1412953942478099920762061462425309185, [
  (1412953942478099920762061462425309185, .rank rankRow3 rankRow3_checked)]⟩

theorem sectionBlock14_checked : sectionBlock14.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock15 : SectionBlock := ⟨1495381497734212667060461582776541185, []⟩

theorem sectionBlock15_checked : sectionBlock15.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock16 : SectionBlock := ⟨1495706174898938701301939868760285185, [
  (1495706174898938701301939868760285185, .rank rankRow4 rankRow4_checked)]⟩

theorem sectionBlock16_checked : sectionBlock16.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock17 : SectionBlock := ⟨1496030614147063435384185466285727745, [
  (1496030614147063435384185466285727745, .rank rankRow5 rankRow5_checked)]⟩

theorem sectionBlock17_checked : sectionBlock17.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock18 : SectionBlock := ⟨3987683987355654313130175348250509315, []⟩

theorem sectionBlock18_checked : sectionBlock18.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock19 : SectionBlock := ⟨3987683987586861376077641088617152515, []⟩

theorem sectionBlock19_checked : sectionBlock19.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock20 : SectionBlock := ⟨3987684225272255613289408036708810755, [
  (3987684225272255613289408036708810755, .rank rankRow6 rankRow6_checked)]⟩

theorem sectionBlock20_checked : sectionBlock20.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock21 : SectionBlock := ⟨3987699199161950357464239144500723715, []⟩

theorem sectionBlock21_checked : sectionBlock21.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock22 : SectionBlock := ⟨3987699199166483829341840497969201155, [
  (3987699199166483829341840497969201155, .rank rankRow7 rankRow7_checked)]⟩

theorem sectionBlock22_checked : sectionBlock22.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock23 : SectionBlock := ⟨3987699199394078281930752086142615555, [
  (3987699199394078281930752086142615555, .rank rankRow8 rankRow8_checked)]⟩

theorem sectionBlock23_checked : sectionBlock23.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock24 : SectionBlock := ⟨3988657543016629815536144829285138435, [
  (3988657543016629815536144829285138435, .rank rankRow9 rankRow9_checked)]⟩

theorem sectionBlock24_checked : sectionBlock24.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock25 : SectionBlock := ⟨4050235191345198725203904916502612995, [
  (1350078397115066241734634972167537665, .rank rankRow10 rankRow10_checked),
  (1370928719139380612372800598765471745, .rank rankRow11 rankRow11_checked),
  (3987684225272255613289408036708810755, .rank rankRow12 rankRow12_checked),
  (4050235191345198725203904916502612995, .rank rankRow13 rankRow13_checked)]⟩

theorem sectionBlock25_checked : sectionBlock25.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock26 : SectionBlock := ⟨4236914240279146157155780048290066435, [
  (4236914240279146157155780048290066435, .rank rankRow14 rankRow14_checked)]⟩

theorem sectionBlock26_checked : sectionBlock26.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock27 : SectionBlock := ⟨4237888033856722959720982217782996995, [
  (1412629344618907653240327405927665665, .rank rankRow15 rankRow15_checked),
  (1412953942478099920762061462425309185, .rank rankRow16 rankRow16_checked),
  (1495706174898938701301939868760285185, .rank rankRow17 rankRow17_checked),
  (1496030614147063435384185466285727745, .rank rankRow18 rankRow18_checked),
  (3987684225272255613289408036708810755, .rank rankRow19 rankRow19_checked),
  (3988657543016629815536144829285138435, .rank rankRow20 rankRow20_checked),
  (4236914240279146157155780048290066435, .rank rankRow21 rankRow21_checked),
  (4237888033856722959720982217782996995, .rank rankRow22 rankRow22_checked)]⟩

theorem sectionBlock27_checked : sectionBlock27.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock28 : SectionBlock := ⟨4988499503946589572771001576225554435, [
  (1662833167982196524257000525408518145, .rank rankRow23 rankRow23_checked),
  (1996438260950101013159476323667705857, .rank rankRow24 rankRow24_checked),
  (3987684225042876106063574181447991299, .rank rankRow25 rankRow25_checked),
  (4988499503946589572771001576225554435, .rank rankRow26 rankRow26_checked)]⟩

theorem sectionBlock28_checked : sectionBlock28.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock29 : SectionBlock := ⟨5316917053745086719084157785325174785, []⟩

theorem sectionBlock29_checked : sectionBlock29.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock30 : SectionBlock := ⟨5316917053780787809728396314997161985, []⟩

theorem sectionBlock30_checked : sectionBlock30.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock31 : SectionBlock := ⟨6646146317219326225412928430176993285, [
  (6646146317219326225412928430176993285, .rank rankRow27 rankRow27_checked)]⟩

theorem sectionBlock31_checked : sectionBlock31.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock32 : SectionBlock := ⟨6646146317342154977603769604746772485, [
  (6646146317342154977603769604746772485, .rank rankRow28 rankRow28_checked)]⟩

theorem sectionBlock32_checked : sectionBlock32.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock33 : SectionBlock := ⟨21267648249473872990920982019843293185, []⟩

theorem sectionBlock33_checked : sectionBlock33.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock34 : SectionBlock := ⟨21267648249481579892993997085998055425, []⟩

theorem sectionBlock34_checked : sectionBlock34.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock35 : SectionBlock := ⟨22596881315871465646218128813266567185, [
  (22596881315871465646218128813266567185, .rank rankRow29 rankRow29_checked)]⟩

theorem sectionBlock35_checked : sectionBlock35.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock36 : SectionBlock := ⟨22596881316052096164145836422928007185, [
  (22596881316052096164145836422928007185, .rank rankRow30 rankRow30_checked)]⟩

theorem sectionBlock36_checked : sectionBlock36.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock37 : SectionBlock := ⟨79753679747094952374228423616820674755, []⟩

theorem sectionBlock37_checked : sectionBlock37.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock38 : SectionBlock := ⟨86399819726020145646426823719072563265, []⟩

theorem sectionBlock38_checked : sectionBlock38.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock39 : SectionBlock := ⟨86399819726176692095297503647445811265, []⟩

theorem sectionBlock39_checked : sectionBlock39.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock40 : SectionBlock := ⟨86399822895146032309320962660651499585, []⟩

theorem sectionBlock40_checked : sectionBlock40.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock41 : SectionBlock := ⟨86399824875898641093384605432000020545, [
  (86399824875898641093384605432000020545, .rank rankRow31 rankRow31_checked)]⟩

theorem sectionBlock41_checked : sectionBlock41.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock42 : SectionBlock := ⟨86399824876007869430158812029743267905, [
  (86399824876007869430158812029743267905, .rank rankRow32 rankRow32_checked)]⟩

theorem sectionBlock42_checked : sectionBlock42.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock43 : SectionBlock := ⟨86399830025680658593111346081116979265, []⟩

theorem sectionBlock43_checked : sectionBlock43.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock44 : SectionBlock := ⟨86399830025759852679065733246578851905, [
  (86399830025759852679065733246578851905, .rank rankRow33 rankRow33_checked)]⟩

theorem sectionBlock44_checked : sectionBlock44.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock45 : SectionBlock := ⟨86399830025838125903501073210765475905, [
  (86399830025838125903501073210765475905, .rank rankRow34 rankRow34_checked)]⟩

theorem sectionBlock45_checked : sectionBlock45.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock46 : SectionBlock := ⟨86608328059033922603608154638618470465, [
  (1370928719139380612372800598765471745, .rank rankRow35 rankRow35_checked),
  (1496030614147063435384185466285727745, .rank rankRow36 rankRow36_checked),
  (86399824875928982298044107264706478145, .rank rankRow37 rankRow37_checked),
  (86608328059033922603608154638618470465, .rank rankRow38 rankRow38_checked)]⟩

theorem sectionBlock46_checked : sectionBlock46.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock47 : SectionBlock := ⟨87077460221020038291127261229920453185, [
  (1339653234169539050632727095844930049, .rank rankRow39 rankRow39_checked),
  (1996438260950101013159476323667705857, .rank rankRow40 rankRow40_checked),
  (86399824875928982298044107264706478145, .rank rankRow41 rankRow41_checked),
  (87077460221020038291127261229920453185, .rank rankRow42 rankRow42_checked)]⟩

theorem sectionBlock47_checked : sectionBlock47.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock48 : SectionBlock := ⟨87729050574018298125167419346487607425, []⟩

theorem sectionBlock48_checked : sectionBlock48.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock49 : SectionBlock := ⟨112984386376317983100976908038895042645, [
  (6646146317219326225412928430176993285, .rank rankRow43 rankRow43_checked),
  (6646146317342154977603769604746772485, .rank rankRow44 rankRow44_checked),
  (22596881315871465646218128813266567185, .rank rankRow45 rankRow45_checked),
  (22596881316052096164145836422928007185, .rank rankRow46 rankRow46_checked),
  (86399824875898641093384605432000020545, .rank rankRow47 rankRow47_checked),
  (86399824876007869430158812029743267905, .rank rankRow48 rankRow48_checked),
  (112984386376111662909292295576491130965, .rank rankRow49 rankRow49_checked),
  (112984386376317983100976908038895042645, .rank rankRow50 rankRow50_checked)]⟩

theorem sectionBlock49_checked : sectionBlock49.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock50 : SectionBlock := ⟨112984393110505476621760991029152972885, [
  (112984393110505476621760991029152972885, .rank rankRow51 rankRow51_checked)]⟩

theorem sectionBlock50_checked : sectionBlock50.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock51 : SectionBlock := ⟨113870524904410819303781803146819054165, [
  (1339653234169539050632727095844930049, .nonnormal ⟨2⟩ ⟨9⟩),
  (1370928719139380612372800598765471745, .nonnormal ⟨2⟩ ⟨11⟩),
  (1496030614147063435384185466285727745, .nonnormal ⟨2⟩ ⟨13⟩),
  (1996438260950101013159476323667705857, .nonnormal ⟨2⟩ ⟨15⟩),
  (6646140375071460176772623635746652165, .nonnormal ⟨9⟩ ⟨2⟩),
  (6646140375162483790751129133866024965, .nonnormal ⟨9⟩ ⟨2⟩),
  (22596877275242964601026920361538617361, .nonnormal ⟨9⟩ ⟨4⟩),
  (22596877275304860658532304100259790865, .nonnormal ⟨9⟩ ⟨4⟩),
  (86399824875874368129657003965834854465, .rank rankRow52 rankRow52_checked),
  (86399824875928982298044107264706478145, .rank rankRow53 rankRow53_checked),
  (112984386376111662909292295576491130965, .rank rankRow56 rankRow56_checked),
  (86608328059033922603608154638618470465, .rank rankRow54 rankRow54_checked),
  (87077460221020038291127261229920453185, .rank rankRow55 rankRow55_checked),
  (112984386376214823005134601807693086805, .rank rankRow57 rankRow57_checked),
  (113870524904410819303781803146819054165, .rank rankRow58 rankRow58_checked)]⟩

theorem sectionBlock51_checked : sectionBlock51.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock52 : SectionBlock := ⟨139568939557416166654899741329436180585, []⟩

theorem sectionBlock52_checked : sectionBlock52.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock53 : SectionBlock := ⟨139568947876373230652655188653312573545, [
  (139568947876373230652655188653312573545, .rank rankRow59 rankRow59_checked)]⟩

theorem sectionBlock53_checked : sectionBlock53.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock54 : SectionBlock := ⟨139568947876500663712225096350679695465, [
  (86399824875898641093384605432000020545, .rank rankRow60 rankRow60_checked),
  (86399824875928982298044107264706478145, .rank rankRow61 rankRow61_checked),
  (139568947876373230652655188653312573545, .rank rankRow62 rankRow62_checked),
  (139568947876500663712225096350679695465, .rank rankRow63 rankRow63_checked)]⟩

theorem sectionBlock54_checked : sectionBlock54.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock55 : SectionBlock := ⟨139568947876555277880612199649551319145, [
  (86399824875874368129657003965834854465, .rank rankRow64 rankRow64_checked),
  (86399824876007869430158812029743267905, .rank rankRow65 rankRow65_checked),
  (139568947876373230652655188653312573545, .rank rankRow66 rankRow66_checked),
  (139568947876555277880612199649551319145, .rank rankRow67 rankRow67_checked)]⟩

theorem sectionBlock55_checked : sectionBlock55.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock56 : SectionBlock := ⟨139568951441640543794550380363545313385, [
  (139568951441640543794550380363545313385, .rank rankRow68 rankRow68_checked)]⟩

theorem sectionBlock56_checked : sectionBlock56.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock57 : SectionBlock := ⟨140116268732151132014330720707198675305, [
  (1334440654591915542993625911497130241, .rank rankRow69 rankRow69_checked),
  (1334440674165932164164815198252761345, .nonnormal ⟨3⟩ ⟨8⟩),
  (1370928719139380612372800598765471745, .nonnormal ⟨3⟩ ⟨11⟩),
  (1496030614147063435384185466285727745, .nonnormal ⟨3⟩ ⟨13⟩),
  (1662833148561099574569700475493433345, .nonnormal ⟨3⟩ ⟨14⟩),
  (1662833167982196524257000525408518145, .rank rankRow70 rankRow70_checked),
  (86399824875898641093384605432000020545, .nonnormal ⟨8⟩ ⟨43⟩),
  (86399824875928982298044107264706478145, .rank rankRow71 rankRow71_checked),
  (86399824895966622008038940649539502145, .nonnormal ⟨3⟩ ⟨32⟩),
  (86738642528279096320361441332406862145, .nonnormal ⟨3⟩ ⟨8⟩),
  (139568947876373230652655188653312573545, .nonnormal ⟨8⟩ ⟨3⟩),
  (86608328059033922603608154638618470465, .rank rankRow72 rankRow72_checked),
  (86738642548474510294585684247313465665, .rank rankRow73 rankRow73_checked),
  (139568947876500663712225096350679695465, .rank rankRow74 rankRow74_checked),
  (140116268732151132014330720707198675305, .rank rankRow75 rankRow75_checked)]⟩

theorem sectionBlock57_checked : sectionBlock57.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock58 : SectionBlock := ⟨140350834813144189858090274002849666665, [
  (1339653234169539050632727095844930049, .nonnormal ⟨3⟩ ⟨9⟩),
  (1350078393324786065910929464540529665, .nonnormal ⟨3⟩ ⟨10⟩),
  (1350078397115066241734634972167537665, .rank rankRow76 rankRow76_checked),
  (1412629344618907653240327405927665665, .rank rankRow77 rankRow77_checked),
  (1412629348256268157580143676714127361, .nonnormal ⟨3⟩ ⟨12⟩),
  (1996438260950101013159476323667705857, .nonnormal ⟨3⟩ ⟨15⟩),
  (86399824875898641093384605432000020545, .nonnormal ⟨9⟩ ⟨43⟩),
  (86399824875928982298044107264706478145, .rank rankRow78 rankRow78_checked),
  (86399824882039795732732337315014246465, .nonnormal ⟨3⟩ ⟨34⟩),
  (86504076461212864751908491371281126465, .nonnormal ⟨3⟩ ⟨10⟩),
  (139568947876373230652655188653312573545, .nonnormal ⟨9⟩ ⟨3⟩),
  (86504076467481452450826130951662474305, .rank rankRow79 rankRow79_checked),
  (87077460221020038291127261229920453185, .rank rankRow80 rankRow80_checked),
  (139568947876500663712225096350679695465, .rank rankRow81 rankRow81_checked),
  (140350834813144189858090274002849666665, .rank rankRow82 rankRow82_checked)]⟩

theorem sectionBlock58_checked : sectionBlock58.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock59 : SectionBlock := ⟨171470411456254459280797557521211457665, []⟩

theorem sectionBlock59_checked : sectionBlock59.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock60 : SectionBlock := ⟨171470411456333936708685748869462491265, []⟩

theorem sectionBlock60_checked : sectionBlock60.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock61 : SectionBlock := ⟨171470416685312873546037391951172468865, []⟩

theorem sectionBlock61_checked : sectionBlock61.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock62 : SectionBlock := ⟨171470416685393271835444630500698751105, [
  (171470416685393271835444630500698751105, .rank rankRow83 rankRow83_checked)]⟩

theorem sectionBlock62_checked : sectionBlock62.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock63 : SectionBlock := ⟨171470416685469136652974267696756555905, [
  (171470416685469136652974267696756555905, .rank rankRow84 rankRow84_checked)]⟩

theorem sectionBlock63_checked : sectionBlock63.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock64 : SectionBlock := ⟨171470421676767212724991745183843352705, [
  (171470421676767212724991745183843352705, .rank rankRow85 rankRow85_checked)]⟩

theorem sectionBlock64_checked : sectionBlock64.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock65 : SectionBlock := ⟨171470898245305884702344346232205869185, [
  (171470898245305884702344346232205869185, .rank rankRow86 rankRow86_checked)]⟩

theorem sectionBlock65_checked : sectionBlock65.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock66 : SectionBlock := ⟨171595026580938773238447340820273043585, [
  (171595026580938773238447340820273043585, .rank rankRow87 rankRow87_checked)]⟩

theorem sectionBlock66_checked : sectionBlock66.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock67 : SectionBlock := ⟨171595523590343997248411934497397282945, [
  (1370928719139380612372800598765471745, .rank rankRow88 rankRow88_checked),
  (1371101031726976075570015147876419585, .rank rankRow89 rankRow89_checked),
  (1412477155984005239706082888122896385, .rank rankRow90 rankRow90_checked),
  (1412629344618907653240327405927665665, .rank rankRow91 rankRow91_checked),
  (171470421676767212724991745183843352705, .rank rankRow92 rankRow92_checked),
  (171470898245305884702344346232205869185, .rank rankRow93 rankRow93_checked),
  (171595026580938773238447340820273043585, .rank rankRow94 rankRow94_checked),
  (171595523590343997248411934497397282945, .rank rankRow95 rankRow95_checked)]⟩

theorem sectionBlock67_checked : sectionBlock67.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock68 : SectionBlock := ⟨171658074537847838659917626931157410945, [
  (1350078397115066241734634972167537665, .rank rankRow96 rankRow96_checked),
  (1496030614147063435384185466285727745, .rank rankRow97 rankRow97_checked),
  (171470421676767212724991745183843352705, .rank rankRow98 rankRow98_checked),
  (171658074537847838659917626931157410945, .rank rankRow99 rankRow99_checked)]⟩

theorem sectionBlock68_checked : sectionBlock68.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock69 : SectionBlock := ⟨171814451928966824064914367969218413185, [
  (1339653234169539050632727095844930049, .rank rankRow100 rankRow100_checked),
  (1662833167982196524257000525408518145, .rank rankRow101 rankRow101_checked),
  (171470421676843672560733689802263625857, .rank rankRow102 rankRow102_checked),
  (171814451928966824064914367969218413185, .rank rankRow103 rankRow103_checked)]⟩

theorem sectionBlock69_checked : sectionBlock69.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock70 : SectionBlock := ⟨199384199367737380935571059042051686505, []⟩

theorem sectionBlock70_checked : sectionBlock70.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock71 : SectionBlock := ⟨255211776141441797768703006697158868995, []⟩

theorem sectionBlock71_checked : sectionBlock71.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock72 : SectionBlock := ⟨259199459178058595216242376754667192515, []⟩

theorem sectionBlock72_checked : sectionBlock72.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock73 : SectionBlock := ⟨259199459178059516077761423955942441155, [
  (259199459178059516077761423955942441155, .rank rankRow104 rankRow104_checked)]⟩

theorem sectionBlock73_checked : sectionBlock73.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock74 : SectionBlock := ⟨259199459178294335751067443848502313155, [
  (259199459178294335751067443848502313155, .rank rankRow105 rankRow105_checked)]⟩

theorem sectionBlock74_checked : sectionBlock74.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock75 : SectionBlock := ⟨259199463931748346072102632368310845635, [
  (259199463931748346072102632368310845635, .rank rankRow106 rankRow106_checked)]⟩

theorem sectionBlock75_checked : sectionBlock75.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock76 : SectionBlock := ⟨259199474627550285497788207499009065155, [
  (259199474627550285497788207499009065155, .rank rankRow107 rankRow107_checked)]⟩

theorem sectionBlock76_checked : sectionBlock76.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock77 : SectionBlock := ⟨259199474627623104388971011897504563395, [
  (86399824875874368129657003965834854465, .rank rankRow108 rankRow108_checked),
  (86399824875898641093384605432000020545, .rank rankRow109 rankRow109_checked),
  (259199474627550285497788207499009065155, .rank rankRow110 rankRow110_checked),
  (259199474627623104388971011897504563395, .rank rankRow111 rankRow111_checked)]⟩

theorem sectionBlock77_checked : sectionBlock77.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock78 : SectionBlock := ⟨259199474627786946894132321794119434435, [
  (3987684225042876106063574181447991299, .rank rankRow112 rankRow112_checked),
  (3987684225272255613289408036708810755, .rank rankRow113 rankRow113_checked),
  (3987699199166483829341840497969201155, .rank rankRow114 rankRow114_checked),
  (3987699199394078281930752086142615555, .rank rankRow115 rankRow115_checked),
  (86399824875928982298044107264706478145, .rank rankRow116 rankRow116_checked),
  (86399824876007869430158812029743267905, .rank rankRow117 rankRow117_checked),
  (86399830025759852679065733246578851905, .rank rankRow118 rankRow118_checked),
  (86399830025838125903501073210765475905, .rank rankRow119 rankRow119_checked),
  (171470416685393271835444630500698751105, .rank rankRow120 rankRow120_checked),
  (171470416685469136652974267696756555905, .rank rankRow121 rankRow121_checked),
  (171470421676767212724991745183843352705, .rank rankRow122 rankRow122_checked),
  (171470421676843672560733689802263625857, .rank rankRow123 rankRow123_checked),
  (259199459178059516077761423955942441155, .rank rankRow124 rankRow124_checked),
  (259199459178294335751067443848502313155, .rank rankRow125 rankRow125_checked),
  (259199474627550285497788207499009065155, .rank rankRow126 rankRow126_checked),
  (259199474627786946894132321794119434435, .exception)]⟩

theorem sectionBlock78_checked : sectionBlock78.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock79 : SectionBlock := ⟨259512229402444357352478392854987422915, [
  (1350078393324786065910929464540529665, .nonnormal ⟨1⟩ ⟨10⟩),
  (1350078397115066241734634972167537665, .rank rankRow127 rankRow127_checked),
  (1370928719139380612372800598765471745, .rank rankRow128 rankRow128_checked),
  (1371101031726976075570015147876419585, .nonnormal ⟨1⟩ ⟨11⟩),
  (1412477155984005239706082888122896385, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629344618907653240327405927665665, .rank rankRow129 rankRow129_checked),
  (1412629348256268157580143676714127361, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412953942478099920762061462425309185, .nonnormal ⟨6⟩ ⟨12⟩),
  (1495706174898938701301939868760285185, .nonnormal ⟨6⟩ ⟨13⟩),
  (1496030614147063435384185466285727745, .rank rankRow130 rankRow130_checked),
  (3987684225042876106063574181447991299, .nonnormal ⟨10⟩ ⟨1⟩),
  (3987684225272255613289408036708810755, .rank rankRow131 rankRow131_checked),
  (3987699199166483829341840497969201155, .nonnormal ⟨10⟩ ⟨30⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨10⟩ ⟨1⟩),
  (3988657543016629815536144829285138435, .nonnormal ⟨6⟩ ⟨20⟩),
  (4236914240279146157155780048290066435, .nonnormal ⟨6⟩ ⟨12⟩),
  (86399824875928982298044107264706478145, .rank rankRow134 rankRow134_checked),
  (86399824876007869430158812029743267905, .nonnormal ⟨10⟩ ⟨41⟩),
  (86399824882039795732732337315014246465, .nonnormal ⟨1⟩ ⟨34⟩),
  (86399830025759852679065733246578851905, .nonnormal ⟨10⟩ ⟨6⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨10⟩ ⟨6⟩),
  (86504076461212864751908491371281126465, .nonnormal ⟨1⟩ ⟨10⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨10⟩ ⟨25⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨10⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .rank rankRow137 rankRow137_checked),
  (171470421676843672560733689802263625857, .nonnormal ⟨10⟩ ⟨7⟩),
  (171470898245305884702344346232205869185, .nonnormal ⟨1⟩ ⟨19⟩),
  (171595026580938773238447340820273043585, .nonnormal ⟨1⟩ ⟨11⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨10⟩ ⟨6⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨10⟩ ⟨1⟩),
  (259199474627550285497788207499009065155, .nonnormal ⟨10⟩ ⟨1⟩),
  (4050235191345198725203904916502612995, .rank rankRow132 rankRow132_checked),
  (4237888033856722959720982217782996995, .rank rankRow133 rankRow133_checked),
  (86504076467481452450826130951662474305, .rank rankRow135 rankRow135_checked),
  (86608328059033922603608154638618470465, .rank rankRow136 rankRow136_checked),
  (171595523590343997248411934497397282945, .rank rankRow138 rankRow138_checked),
  (171658074537847838659917626931157410945, .rank rankRow139 rankRow139_checked),
  (259199474627786946894132321794119434435, .rank rankRow140 rankRow140_checked),
  (259512229402444357352478392854987422915, .rank rankRow141 rankRow141_checked)]⟩

theorem sectionBlock79_checked : sectionBlock79.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock80 : SectionBlock := ⟨260215927645423530883757052741940396995, [
  (1334440654591915542993625911497130241, .rank rankRow142 rankRow142_checked),
  (1334440674165932164164815198252761345, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334461016229686449813953464678613249, .nonnormal ⟨6⟩ ⟨8⟩),
  (1337026622046348443110363411303629057, .nonnormal ⟨1⟩ ⟨8⟩),
  (1339633030988102617074603419028750849, .nonnormal ⟨6⟩ ⟨9⟩),
  (1339653234169539050632727095844930049, .rank rankRow143 rankRow143_checked),
  (1662833148561099574569700475493433345, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833167982196524257000525408518145, .rank rankRow144 rankRow144_checked),
  (1993872417756013894366882674614829057, .nonnormal ⟨1⟩ ⟨15⟩),
  (1996438260950101013159476323667705857, .rank rankRow145 rankRow145_checked),
  (3987684225042876106063574181447991299, .rank rankRow146 rankRow146_checked),
  (3987684225272255613289408036708810755, .nonnormal ⟨8⟩ ⟨1⟩),
  (3987699199166483829341840497969201155, .nonnormal ⟨8⟩ ⟨30⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨8⟩ ⟨1⟩),
  (3987744834587185406737945211896528899, .nonnormal ⟨6⟩ ⟨16⟩),
  (4003260878862433908519895074946941699, .nonnormal ⟨6⟩ ⟨8⟩),
  (86399824875928982298044107264706478145, .rank rankRow149 rankRow149_checked),
  (86399824876007869430158812029743267905, .nonnormal ⟨8⟩ ⟨41⟩),
  (86399824895966622008038940649539502145, .nonnormal ⟨1⟩ ⟨32⟩),
  (86399830025759852679065733246578851905, .nonnormal ⟨8⟩ ⟨6⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨8⟩ ⟨6⟩),
  (86738642528279096320361441332406862145, .nonnormal ⟨1⟩ ⟨8⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨8⟩ ⟨25⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .nonnormal ⟨8⟩ ⟨7⟩),
  (171470421676843672560733689802263625857, .rank rankRow152 rankRow152_checked),
  (171473027927017194122341914847364579457, .nonnormal ⟨1⟩ ⟨16⟩),
  (172140217751005751942909560398286979457, .nonnormal ⟨1⟩ ⟨8⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨8⟩ ⟨1⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨8⟩ ⟨6⟩),
  (259199474627550285497788207499009065155, .nonnormal ⟨8⟩ ⟨1⟩),
  (4003321963775746628980877734491390723, .rank rankRow147 rankRow147_checked),
  (4988499503946589572771001576225554435, .rank rankRow148 rankRow148_checked),
  (86738642548474510294585684247313465665, .rank rankRow150 rankRow150_checked),
  (87077460221020038291127261229920453185, .rank rankRow151 rankRow151_checked),
  (171814451928966824064914367969218413185, .rank rankRow153 rankRow153_checked),
  (172142844442357105046177742583129801089, .rank rankRow154 rankRow154_checked),
  (259199474627786946894132321794119434435, .rank rankRow155 rankRow155_checked),
  (260215927645423530883757052741940396995, .rank rankRow156 rankRow156_checked)]⟩

theorem sectionBlock80_checked : sectionBlock80.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock81 : SectionBlock := ⟨338953138925153547590470800371487867135, [
  (338953138925153547590470800371487867135, .rank rankRow157 rankRow157_checked)]⟩

theorem sectionBlock81_checked : sectionBlock81.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock82 : SectionBlock := ⟨338953159128334988727876886729473392895, [
  (112984386376111662909292295576491130965, .rank rankRow158 rankRow158_checked),
  (112984393110505476621760991029152972885, .rank rankRow159 rankRow159_checked),
  (139568947876373230652655188653312573545, .rank rankRow160 rankRow160_checked),
  (139568951441640543794550380363545313385, .rank rankRow161 rankRow161_checked),
  (259199463931748346072102632368310845635, .rank rankRow162 rankRow162_checked),
  (259199474627550285497788207499009065155, .rank rankRow163 rankRow163_checked),
  (338953138925153547590470800371487867135, .rank rankRow164 rankRow164_checked),
  (338953159128334988727876886729473392895, .rank rankRow165 rankRow165_checked)]⟩

theorem sectionBlock82_checked : sectionBlock82.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock83 : SectionBlock := ⟨338953159128644469015403805423079260415, [
  (3987684225042876106063574181447991299, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225272255613289408036708810755, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199166483829341840497969201155, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨2⟩ ⟨1⟩),
  (6646140375071460176772623635746652165, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375162483790751129133866024965, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317219326225412928430176993285, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317342154977603769604746772485, .nonnormal ⟨1⟩ ⟨2⟩),
  (22596877275242964601026920361538617361, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877275304860658532304100259790865, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315871465646218128813266567185, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881316052096164145836422928007185, .nonnormal ⟨1⟩ ⟨4⟩),
  (86399824875874368129657003965834854465, .rank rankRow166 rankRow166_checked),
  (86399824875898641093384605432000020545, .rank rankRow167 rankRow167_checked),
  (86399824875928982298044107264706478145, .rank rankRow168 rankRow168_checked),
  (86399824876007869430158812029743267905, .rank rankRow169 rankRow169_checked),
  (86399830025759852679065733246578851905, .nonnormal ⟨2⟩ ⟨40⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨2⟩ ⟨41⟩),
  (112984386376111662909292295576491130965, .rank rankRow170 rankRow170_checked),
  (112984393110505476621760991029152972885, .nonnormal ⟨40⟩ ⟨2⟩),
  (139568947876373230652655188653312573545, .rank rankRow173 rankRow173_checked),
  (139568951441640543794550380363545313385, .nonnormal ⟨40⟩ ⟨3⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676843672560733689802263625857, .nonnormal ⟨2⟩ ⟨7⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨2⟩ ⟨48⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨2⟩ ⟨40⟩),
  (259199463931748346072102632368310845635, .nonnormal ⟨40⟩ ⟨26⟩),
  (259199474627550285497788207499009065155, .rank rankRow176 rankRow176_checked),
  (338953138925153547590470800371487867135, .nonnormal ⟨40⟩ ⟨2⟩),
  (112984386376214823005134601807693086805, .rank rankRow171 rankRow171_checked),
  (112984386376317983100976908038895042645, .rank rankRow172 rankRow172_checked),
  (139568947876500663712225096350679695465, .rank rankRow174 rankRow174_checked),
  (139568947876555277880612199649551319145, .rank rankRow175 rankRow175_checked),
  (259199474627623104388971011897504563395, .rank rankRow177 rankRow177_checked),
  (259199474627786946894132321794119434435, .rank rankRow178 rankRow178_checked),
  (338953159128334988727876886729473392895, .rank rankRow179 rankRow179_checked),
  (338953159128644469015403805423079260415, .rank rankRow180 rankRow180_checked)]⟩

theorem sectionBlock83_checked : sectionBlock83.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def sectionBlock84 : SectionBlock := ⟨340282366920938463463374607431768211455, [
  (1431655765, .nonnormal ⟨1⟩ ⟨8⟩),
  (361700864190383365, .nonnormal ⟨1⟩ ⟨2⟩),
  (1553493382270933206355477765, .nonnormal ⟨1⟩ ⟨2⟩),
  (6734393815280441942081619886165, .nonnormal ⟨1⟩ ⟨32⟩),
  (6760700039553407921786066042965, .nonnormal ⟨1⟩ ⟨56⟩),
  (346147842105414715822995262148881, .nonnormal ⟨1⟩ ⟨4⟩),
  (346153123821728017025231059161361, .nonnormal ⟨1⟩ ⟨4⟩),
  (26062896346760637785547703750492165, .nonnormal ⟨1⟩ ⟨2⟩),
  (26062897888117537836630802599772165, .nonnormal ⟨1⟩ ⟨2⟩),
  (88270393494406864711640624495919121, .nonnormal ⟨1⟩ ⟨4⟩),
  (88270398735180260596830270477369361, .nonnormal ⟨1⟩ ⟨4⟩),
  (443069237791770740411127705769082965, .nonnormal ⟨1⟩ ⟨24⟩),
  (1334440654591915542993625911497130241, .rank rankRow181 rankRow181_checked),
  (1334440655524011572573206353723588865, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334440659252395690891528122629423361, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334440674165932164164815198252761345, .nonnormal ⟨1⟩ ⟨8⟩),
  (1334461016229686449813953464678613249, .nonnormal ⟨2⟩ ⟨8⟩),
  (1337026622046348443110363411303629057, .nonnormal ⟨1⟩ ⟨8⟩),
  (1339633030988102617074603419028750849, .nonnormal ⟨2⟩ ⟨9⟩),
  (1339653234169539050632727095844930049, .nonnormal ⟨2⟩ ⟨9⟩),
  (1350078392399971925449629462163620865, .nonnormal ⟨1⟩ ⟨10⟩),
  (1350078393324786065910929464540529665, .nonnormal ⟨1⟩ ⟨10⟩),
  (1350078397115066241734634972167537665, .rank rankRow182 rankRow182_checked),
  (1350078411912092489115435010198078465, .nonnormal ⟨1⟩ ⟨10⟩),
  (1370928719139380612372800598765471745, .nonnormal ⟨2⟩ ⟨11⟩),
  (1371101031726976075570015147876419585, .nonnormal ⟨1⟩ ⟨11⟩),
  (1412477155984005239706082888122896385, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629343632197455273643664829583361, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629344618907653240327405927665665, .rank rankRow183 rankRow183_checked),
  (1412629348256268157580143676714127361, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412629363115190462466327453465841665, .nonnormal ⟨1⟩ ⟨12⟩),
  (1412953942478099920762061462425309185, .nonnormal ⟨2⟩ ⟨12⟩),
  (1495706174898938701301939868760285185, .nonnormal ⟨2⟩ ⟨13⟩),
  (1496030614147063435384185466285727745, .nonnormal ⟨2⟩ ⟨13⟩),
  (1662833148561099574569700475493433345, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833149431299546643897178998718465, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833153130556108489097188506353665, .nonnormal ⟨1⟩ ⟨14⟩),
  (1662833167982196524257000525408518145, .rank rankRow184 rankRow184_checked),
  (1993872417756013894366882674614829057, .nonnormal ⟨1⟩ ⟨15⟩),
  (1996438260950101013159476323667705857, .nonnormal ⟨2⟩ ⟨15⟩),
  (3987684225042876106063574181447991299, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987684225272255613289408036708810755, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199166483829341840497969201155, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987699199394078281930752086142615555, .nonnormal ⟨2⟩ ⟨1⟩),
  (3987744834587185406737945211896528899, .nonnormal ⟨2⟩ ⟨1⟩),
  (3988657543016629815536144829285138435, .nonnormal ⟨2⟩ ⟨1⟩),
  (4003260878862433908519895074946941699, .nonnormal ⟨2⟩ ⟨1⟩),
  (4236914240279146157155780048290066435, .nonnormal ⟨2⟩ ⟨1⟩),
  (5322124879634791649272525164428657665, .nonnormal ⟨1⟩ ⟨10⟩),
  (5322124880559605789303175023738225665, .nonnormal ⟨1⟩ ⟨10⟩),
  (5337762617435566142611943722175234305, .nonnormal ⟨1⟩ ⟨8⟩),
  (5337762618367662171757483127474290945, .nonnormal ⟨1⟩ ⟨16⟩),
  (6646140375071460176772623635746652165, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140375162483790751129133866024965, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140376612817077541456973041500165, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646140399824194203052462530583592965, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317219326225412928430176993285, .nonnormal ⟨1⟩ ⟨2⟩),
  (6646146317342154977603769604746772485, .nonnormal ⟨1⟩ ⟨2⟩),
  (6672203271406084332335495487108220165, .nonnormal ⟨1⟩ ⟨2⟩),
  (7063146716516470279757078755651112965, .nonnormal ⟨1⟩ ⟨2⟩),
  (21273164827527842575606693757062287361, .nonnormal ⟨1⟩ ⟨12⟩),
  (21273164832152054395505390503516508161, .nonnormal ⟨1⟩ ⟨12⟩),
  (21350745044243747163177109968313647361, .nonnormal ⟨1⟩ ⟨8⟩),
  (21350745048904085086678170764605128961, .nonnormal ⟨1⟩ ⟨20⟩),
  (22596877275242964601026920361538617361, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877275304860658532304100259790865, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877280483578063640953708341100561, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596877296267314508988437487469723665, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881315871465646218128813266567185, .nonnormal ⟨1⟩ ⟨4⟩),
  (22596881316052096164145836422928007185, .nonnormal ⟨1⟩ ⟨4⟩),
  (22685491122780686729940684656167948561, .nonnormal ⟨1⟩ ⟨4⟩),
  (22951332665455749174187361278777115665, .nonnormal ⟨1⟩ ⟨4⟩),
  (26584565071718582282164503111847116865, .nonnormal ⟨1⟩ ⟨26⟩),
  (26584565085645406897264139425965670465, .nonnormal ⟨1⟩ ⟨26⟩),
  (26688813085624337329341981949190816065, .nonnormal ⟨1⟩ ⟨8⟩),
  (26923379152690568897794931910310630465, .nonnormal ⟨1⟩ ⟨10⟩),
  (86399824875874368129657003965834854465, .rank rankRow185 rankRow185_checked),
  (86399824875898641093384605432000020545, .nonnormal ⟨8⟩ ⟨43⟩),
  (86399824875928982298044107264706478145, .rank rankRow186 rankRow186_checked),
  (86399824876007869430158812029743267905, .nonnormal ⟨8⟩ ⟨41⟩),
  (86399824882039795732732337315014246465, .nonnormal ⟨1⟩ ⟨34⟩),
  (86399824895966622008038940649539502145, .nonnormal ⟨1⟩ ⟨32⟩),
  (86399830025759852679065733246578851905, .nonnormal ⟨2⟩ ⟨40⟩),
  (86399830025838125903501073210765475905, .nonnormal ⟨2⟩ ⟨41⟩),
  (86504076461212864751908491371281126465, .nonnormal ⟨1⟩ ⟨10⟩),
  (86738642528279096320361441332406862145, .nonnormal ⟨1⟩ ⟨8⟩),
  (90387505065514288522519061761724776465, .nonnormal ⟨1⟩ ⟨4⟩),
  (90387505081298023086298649584392470545, .nonnormal ⟨1⟩ ⟨4⟩),
  (90476122948447684475516062001210344465, .nonnormal ⟨1⟩ ⟨4⟩),
  (90741964491122746919762738623812800785, .nonnormal ⟨1⟩ ⟨4⟩),
  (106338240060481508928832792345664552965, .nonnormal ⟨1⟩ ⟨2⟩),
  (106338240083692883287332186202528808965, .nonnormal ⟨1⟩ ⟨2⟩),
  (106364308897386963369946344523935272965, .nonnormal ⟨1⟩ ⟨2⟩),
  (106755252342497349317367927792468296965, .nonnormal ⟨1⟩ ⟨2⟩),
  (112984386376111662909292295576491130965, .rank rankRow191 rankRow191_checked),
  (112984393110505476621760991029152972885, .nonnormal ⟨8⟩ ⟨2⟩),
  (139568947876373230652655188653312573545, .nonnormal ⟨8⟩ ⟨3⟩),
  (139568951441640543794550380363545313385, .nonnormal ⟨8⟩ ⟨3⟩),
  (171470416685393271835444630500698751105, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470416685469136652974267696756555905, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676767212724991745183843352705, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470421676843672560733689802263625857, .nonnormal ⟨2⟩ ⟨7⟩),
  (171470898245305884702344346232205869185, .nonnormal ⟨1⟩ ⟨19⟩),
  (171473027927017194122341914847364579457, .nonnormal ⟨1⟩ ⟨16⟩),
  (171595026580938773238447340820273043585, .nonnormal ⟨1⟩ ⟨11⟩),
  (172140217751005751942909560398286979457, .nonnormal ⟨1⟩ ⟨8⟩),
  (259199459178059516077761423955942441155, .nonnormal ⟨2⟩ ⟨48⟩),
  (259199459178294335751067443848502313155, .nonnormal ⟨2⟩ ⟨40⟩),
  (259199463931748346072102632368310845635, .nonnormal ⟨8⟩ ⟨1⟩),
  (259199474627550285497788207499009065155, .nonnormal ⟨8⟩ ⟨1⟩),
  (338953138925153547590470800371487867135, .nonnormal ⟨8⟩ ⟨1⟩),
  (4003321963775746628980877734491390723, .nonnormal ⟨2⟩ ⟨1⟩),
  (4050235191345198725203904916502612995, .nonnormal ⟨2⟩ ⟨1⟩),
  (4237888033856722959720982217782996995, .nonnormal ⟨2⟩ ⟨1⟩),
  (4988499503946589572771001576225554435, .nonnormal ⟨2⟩ ⟨1⟩),
  (6672203272959577714968129557485651205, .nonnormal ⟨1⟩ ⟨2⟩),
  (6672203296261978454457640613147116805, .nonnormal ⟨1⟩ ⟨2⟩),
  (7063146718160987276368218324147916805, .nonnormal ⟨1⟩ ⟨2⟩),
  (7063146741281340787900718383570636805, .nonnormal ⟨1⟩ ⟨2⟩),
  (22685491128062564230891640495451214097, .nonnormal ⟨1⟩ ⟨4⟩),
  (22685491143908196733744508013301010705, .nonnormal ⟨1⟩ ⟨4⟩),
  (22951332670799522732643700856781554705, .nonnormal ⟨1⟩ ⟨4⟩),
  (22951332686521363120485800897189004305, .nonnormal ⟨1⟩ ⟨4⟩),
  (86504076467481452450826130951662474305, .rank rankRow187 rankRow187_checked),
  (86504076481353664557745630987316106305, .nonnormal ⟨1⟩ ⟨10⟩),
  (86608328059033922603608154638618470465, .rank rankRow188 rankRow188_checked),
  (86738642534493069850891977613916586305, .nonnormal ⟨1⟩ ⟨8⟩),
  (86738642548474510294585684247313465665, .rank rankRow189 rankRow189_checked),
  (87077460221020038291127261229920453185, .rank rankRow190 rankRow190_checked),
  (112984386376214823005134601807693086805, .rank rankRow192 rankRow192_checked),
  (112984386376317983100976908038895042645, .nonnormal ⟨8⟩ ⟨41⟩),
  (112984386402417890318204768541705502805, .nonnormal ⟨1⟩ ⟨32⟩),
  (113427455613903433649703423280839742805, .nonnormal ⟨1⟩ ⟨8⟩),
  (139568947876500663712225096350679695465, .rank rankRow195 rankRow195_checked),
  (139568947876555277880612199649551319145, .nonnormal ⟨8⟩ ⟨3⟩),
  (171595523590343997248411934497397282945, .nonnormal ⟨2⟩ ⟨7⟩),
  (171658074537847838659917626931157410945, .nonnormal ⟨2⟩ ⟨7⟩),
  (171814451928966824064914367969218413185, .nonnormal ⟨2⟩ ⟨7⟩),
  (172142844442357105046177742583129801089, .nonnormal ⟨2⟩ ⟨7⟩),
  (259199474627623104388971011897504563395, .nonnormal ⟨8⟩ ⟨1⟩),
  (259199474627786946894132321794119434435, .rank rankRow198 rankRow198_checked),
  (338953159128334988727876886729473392895, .nonnormal ⟨8⟩ ⟨1⟩),
  (113427455640312821154458202477256070485, .rank rankRow193 rankRow193_checked),
  (113870524904410819303781803146819054165, .rank rankRow194 rankRow194_checked),
  (140116268732151132014330720707198675305, .rank rankRow196 rankRow196_checked),
  (140350834813144189858090274002849666665, .rank rankRow197 rankRow197_checked),
  (259512229402444357352478392854987422915, .rank rankRow199 rankRow199_checked),
  (260215927645423530883757052741940396995, .rank rankRow200 rankRow200_checked),
  (338953159128644469015403805423079260415, .rank rankRow201 rankRow201_checked),
  (340282366920938463463374607431768211455, .rank rankRow202 rankRow202_checked)]⟩

theorem sectionBlock84_checked : sectionBlock84.checked largeSectionMasks := by
  apply SectionBlock.check_sound
  decide +kernel

def checkedSectionBlocks : List {block : SectionBlock // block.checked largeSectionMasks} :=
  [⟨sectionBlock0, sectionBlock0_checked⟩,
  ⟨sectionBlock1, sectionBlock1_checked⟩,
  ⟨sectionBlock2, sectionBlock2_checked⟩,
  ⟨sectionBlock3, sectionBlock3_checked⟩,
  ⟨sectionBlock4, sectionBlock4_checked⟩,
  ⟨sectionBlock5, sectionBlock5_checked⟩,
  ⟨sectionBlock6, sectionBlock6_checked⟩,
  ⟨sectionBlock7, sectionBlock7_checked⟩,
  ⟨sectionBlock8, sectionBlock8_checked⟩,
  ⟨sectionBlock9, sectionBlock9_checked⟩,
  ⟨sectionBlock10, sectionBlock10_checked⟩,
  ⟨sectionBlock11, sectionBlock11_checked⟩,
  ⟨sectionBlock12, sectionBlock12_checked⟩,
  ⟨sectionBlock13, sectionBlock13_checked⟩,
  ⟨sectionBlock14, sectionBlock14_checked⟩,
  ⟨sectionBlock15, sectionBlock15_checked⟩,
  ⟨sectionBlock16, sectionBlock16_checked⟩,
  ⟨sectionBlock17, sectionBlock17_checked⟩,
  ⟨sectionBlock18, sectionBlock18_checked⟩,
  ⟨sectionBlock19, sectionBlock19_checked⟩,
  ⟨sectionBlock20, sectionBlock20_checked⟩,
  ⟨sectionBlock21, sectionBlock21_checked⟩,
  ⟨sectionBlock22, sectionBlock22_checked⟩,
  ⟨sectionBlock23, sectionBlock23_checked⟩,
  ⟨sectionBlock24, sectionBlock24_checked⟩,
  ⟨sectionBlock25, sectionBlock25_checked⟩,
  ⟨sectionBlock26, sectionBlock26_checked⟩,
  ⟨sectionBlock27, sectionBlock27_checked⟩,
  ⟨sectionBlock28, sectionBlock28_checked⟩,
  ⟨sectionBlock29, sectionBlock29_checked⟩,
  ⟨sectionBlock30, sectionBlock30_checked⟩,
  ⟨sectionBlock31, sectionBlock31_checked⟩,
  ⟨sectionBlock32, sectionBlock32_checked⟩,
  ⟨sectionBlock33, sectionBlock33_checked⟩,
  ⟨sectionBlock34, sectionBlock34_checked⟩,
  ⟨sectionBlock35, sectionBlock35_checked⟩,
  ⟨sectionBlock36, sectionBlock36_checked⟩,
  ⟨sectionBlock37, sectionBlock37_checked⟩,
  ⟨sectionBlock38, sectionBlock38_checked⟩,
  ⟨sectionBlock39, sectionBlock39_checked⟩,
  ⟨sectionBlock40, sectionBlock40_checked⟩,
  ⟨sectionBlock41, sectionBlock41_checked⟩,
  ⟨sectionBlock42, sectionBlock42_checked⟩,
  ⟨sectionBlock43, sectionBlock43_checked⟩,
  ⟨sectionBlock44, sectionBlock44_checked⟩,
  ⟨sectionBlock45, sectionBlock45_checked⟩,
  ⟨sectionBlock46, sectionBlock46_checked⟩,
  ⟨sectionBlock47, sectionBlock47_checked⟩,
  ⟨sectionBlock48, sectionBlock48_checked⟩,
  ⟨sectionBlock49, sectionBlock49_checked⟩,
  ⟨sectionBlock50, sectionBlock50_checked⟩,
  ⟨sectionBlock51, sectionBlock51_checked⟩,
  ⟨sectionBlock52, sectionBlock52_checked⟩,
  ⟨sectionBlock53, sectionBlock53_checked⟩,
  ⟨sectionBlock54, sectionBlock54_checked⟩,
  ⟨sectionBlock55, sectionBlock55_checked⟩,
  ⟨sectionBlock56, sectionBlock56_checked⟩,
  ⟨sectionBlock57, sectionBlock57_checked⟩,
  ⟨sectionBlock58, sectionBlock58_checked⟩,
  ⟨sectionBlock59, sectionBlock59_checked⟩,
  ⟨sectionBlock60, sectionBlock60_checked⟩,
  ⟨sectionBlock61, sectionBlock61_checked⟩,
  ⟨sectionBlock62, sectionBlock62_checked⟩,
  ⟨sectionBlock63, sectionBlock63_checked⟩,
  ⟨sectionBlock64, sectionBlock64_checked⟩,
  ⟨sectionBlock65, sectionBlock65_checked⟩,
  ⟨sectionBlock66, sectionBlock66_checked⟩,
  ⟨sectionBlock67, sectionBlock67_checked⟩,
  ⟨sectionBlock68, sectionBlock68_checked⟩,
  ⟨sectionBlock69, sectionBlock69_checked⟩,
  ⟨sectionBlock70, sectionBlock70_checked⟩,
  ⟨sectionBlock71, sectionBlock71_checked⟩,
  ⟨sectionBlock72, sectionBlock72_checked⟩,
  ⟨sectionBlock73, sectionBlock73_checked⟩,
  ⟨sectionBlock74, sectionBlock74_checked⟩,
  ⟨sectionBlock75, sectionBlock75_checked⟩,
  ⟨sectionBlock76, sectionBlock76_checked⟩,
  ⟨sectionBlock77, sectionBlock77_checked⟩,
  ⟨sectionBlock78, sectionBlock78_checked⟩,
  ⟨sectionBlock79, sectionBlock79_checked⟩,
  ⟨sectionBlock80, sectionBlock80_checked⟩,
  ⟨sectionBlock81, sectionBlock81_checked⟩,
  ⟨sectionBlock82, sectionBlock82_checked⟩,
  ⟨sectionBlock83, sectionBlock83_checked⟩,
  ⟨sectionBlock84, sectionBlock84_checked⟩]

def sectionBlocks : List SectionBlock := checkedSectionBlocks.map Subtype.val

theorem sectionBlock_ambient_exact :
    sectionBlocks.map SectionBlock.ambient = transitiveSectionMasks := by
  decide +kernel

theorem sectionBlock_checked (block : SectionBlock) (hb : block ∈ sectionBlocks) :
    block.checked largeSectionMasks := by
  obtain ⟨⟨_, hc⟩, _, rfl⟩ := List.mem_map.mp hb
  exact hc

theorem normalGen_le_three_or_exceptionalMask_of_members
    {G : Subgroup Element} (N : Subgroup G) [N.Normal]
    (hG : ReachesAllLeaves G) {gm nm : Mask}
    (hgm : maskRow gm = IndexTwoCensus.members G)
    (hnm : maskRow nm = IndexTwoCensus.members (N.map G.subtype))
    (hgm_mem : gm ∈ fastMasks) (hnm_mem : nm ∈ fastMasks) :
    normalGenerationNumber N ≤ 3 ∨ (gm = exceptionalSectionMask ∧ nm = exceptionalSectionMask) :=
  section_coverage fastMasks_large_covered
    (fun m hm ht => sectionBlock_ambient_exact ▸ fastMasks_transitive_covered m hm ht)
    sectionBlock_checked N hG hgm hnm hgm_mem hnm_mem

/-- info: 'Erdos1162.TreeSylowEight.normalGen_le_three_or_exceptionalMask_of_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normalGen_le_three_or_exceptionalMask_of_members

end Erdos1162.TreeSylowEight
